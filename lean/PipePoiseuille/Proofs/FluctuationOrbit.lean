-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ForceJets
public import PipePoiseuille.Proofs.ForcedCutoff
public import PipePoiseuille.Proofs.ProjectedEquation
public import PipePoiseuille.Proofs.ConvectionSplit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity and time differentiability of the physical fluctuation on [0, T]

Shows that for a strong perturbed Navier--Stokes solution `u` on `[0, Tmax)`,
its exponentially weighted axial fluctuation `fluctuation Lz μ t (u t)` lies in
`D(L_ν) ∩ H` for every `t ∈ (0, Tmax)`, forms a continuous `L²`-valued curve
on `[0, T]` differentiable on `(0, T)`, and satisfies the forced linear equation
with the projected weighted convection as source.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

section RealToComplex

/-- Isometric real-linear embedding of ℝ³ into ℂ³. -/
def realToComplexCLM : Space3 →L[ℝ] Space3C :=
  ({ toFun := realToComplex
     map_add' := fun x y => by ext c; fin_cases c <;> simp [realToComplex, mkSpace3C]
     map_smul' := fun a x => by ext c; fin_cases c <;> simp [realToComplex, mkSpace3C, Complex.real_smul] } :
    Space3 →ₗ[ℝ] Space3C).toContinuousLinearMap

lemma realToComplexCLM_apply (x : Space3) : realToComplexCLM x = realToComplex x := rfl

lemma realToComplexCLM_norm (x : Space3) : ‖realToComplexCLM x‖ = ‖x‖ := realToComplex_norm x

lemma real_to_complex_weak {Lz : ℝ} {i : Fin 3} {f g : Space3 → Space3}
    (h : HasWeakDerivPipe Lz i f g) :
    HasWeakDerivPipe Lz i (fun x => realToComplex (f x)) (fun x => realToComplex (g x)) := by
  have hm₁ : MemLp (fun x => realToComplex (f x)) 2 (pipeMeasure Lz) :=
    realToComplexCLM.comp_memLp' h.1
  have hm₂ : MemLp (fun x => realToComplex (g x)) 2 (pipeMeasure Lz) :=
    realToComplexCLM.comp_memLp' h.2.1
  refine ⟨hm₁, hm₂, fun φ hφ => ?_⟩
  have h₁ : Integrable (fun x => partial3 i φ x • f x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz).smul h.1)
  have h₂ : Integrable (fun x => φ x • g x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ.1.1.continuous Lz).smul h.2.1)
  have e₁ : ∫ x in PipeFund Lz, partial3 i φ x • realToComplex (f x) =
      realToComplexCLM (∫ x in PipeFund Lz, partial3 i φ x • f x) := by
    erw [← realToComplexCLM.integral_comp_comm h₁]
    exact integral_congr_ae (ae_of_all _ fun x => (realToComplexCLM.map_smul _ _).symm)
  have e₂ : ∫ x in PipeFund Lz, φ x • realToComplex (g x) =
      realToComplexCLM (∫ x in PipeFund Lz, φ x • g x) := by
    erw [← realToComplexCLM.integral_comp_comm h₂]
    exact integral_congr_ae (ae_of_all _ fun x => (realToComplexCLM.map_smul _ _).symm)
  rw [e₁, e₂, h.2.2 φ hφ, map_neg]

lemma real_inner_integrable {Lz : ℝ} {f g : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    Integrable (fun x => inner ℝ (f x) (g x)) (pipeMeasure Lz) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂]

lemma real_to_complex_normL2 {Lz : ℝ} {f : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (fun x => realToComplex (f x)) = normL2Pipe Lz f := by
  unfold normL2Pipe normLpPipe
  congr 1
  exact eLpNorm_congr_norm_ae (realToComplexCLM.comp_memLp' hf).aestronglyMeasurable
    hf.aestronglyMeasurable (ae_of_all _ fun x => realToComplex_norm (f x))

end RealToComplex

section AxialMeanL2

variable {Lz : ℝ}

/-- Cauchy--Schwarz for the average of a real-valued L² function on (0, Lz). -/
lemma sq_avg_le_avg_sq (hL : 0 < Lz) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 Lz))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (Ioo 0 Lz)) :
    (Lz⁻¹ * ∫ z in Ioo 0 Lz, g z) ^ 2 ≤ Lz⁻¹ * ∫ z in Ioo 0 Lz, g z ^ 2 := by
  set a := Lz⁻¹ * ∫ z in Ioo 0 Lz, g z
  have h1 : IntegrableOn (fun z => (g z - a) ^ 2) (Ioo 0 Lz) := by
    have he : (fun z => (g z - a) ^ 2) = fun z => g z ^ 2 - (2 * a) * g z + a ^ 2 := by
      funext z; ring
    rw [he]
    exact (hg2.sub (hg.const_mul (2 * a))).add (integrableOn_const (by simp))
  have hnn : 0 ≤ ∫ z in Ioo 0 Lz, (g z - a) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hexp : ∫ z in Ioo 0 Lz, (g z - a) ^ 2 =
      (∫ z in Ioo 0 Lz, g z ^ 2) - 2 * a * (∫ z in Ioo 0 Lz, g z) + Lz * a ^ 2 := by
    have he : (fun z => (g z - a) ^ 2) = fun z => (g z ^ 2 - (2 * a) * g z) + a ^ 2 := by
      funext z; ring
    rw [he]
    have hi1 : IntegrableOn (fun z => g z ^ 2 - (2 * a) * g z) (Ioo 0 Lz) :=
      hg2.sub (hg.const_mul (2 * a))
    have hi2 : IntegrableOn (fun _ : ℝ => a ^ 2) (Ioo 0 Lz) := integrableOn_const (by simp)
    rw [integral_add hi1 hi2, integral_sub hg2 (hg.const_mul (2 * a)), integral_const_mul,
      setIntegral_const]
    simp only [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
  rw [hexp] at hnn
  have hga : ∫ z in Ioo 0 Lz, g z = Lz * a := by
    dsimp only [a]; field_simp [hL.ne']
  rw [hga] at hnn
  have hle : Lz * a ^ 2 ≤ ∫ z in Ioo 0 Lz, g z ^ 2 := by linarith only [hnn]
  have hinv := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hL.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at hinv

/-- The axial mean of an L² real vector field is in L². -/
lemma axialMeanR_memLp (hL : 0 < Lz) {f : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) :
    MemLp (axialMeanR Lz f) 2 (pipeMeasure Lz) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hp := pipe_preserving Lz
  have hsq_pipe : Integrable (fun x => ‖f x‖ ^ 2) (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hfi_pipe : Integrable f (pipeMeasure Lz) := hf.integrable (by norm_num)
  have hsq : Integrable (fun p => ‖f (assemble p)‖ ^ 2)
      ((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))) :=
    (hp.integrable_comp hsq_pipe.aestronglyMeasurable).mpr hsq_pipe
  have hfi : Integrable (f ∘ assemble)
      ((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))) :=
    (hp.integrable_comp hfi_pipe.aestronglyMeasurable).mpr hfi_pipe
  let g : Horizontal → Space3 := fun y => Lz⁻¹ • ∫ z in Ioo 0 Lz, f (assemble (y, z))
  have hg_meas : AEStronglyMeasurable g (volume.restrict splitDisk) :=
    hfi.integral_prod_left.aestronglyMeasurable.const_smul Lz⁻¹
  have hcomp_eq : axialMeanR Lz f ∘ assemble = fun p => g p.1 := by
    funext ⟨y, z⟩
    change Lz⁻¹ • ∫ s in Ioo 0 Lz, f (mkSpace3 (assemble (y, z) 0) (assemble (y, z) 1) s) =
      Lz⁻¹ • ∫ s in Ioo 0 Lz, f (assemble (y, s))
    simp only [assemble_point]
    rfl
  have hcomp_meas : AEStronglyMeasurable (axialMeanR Lz f ∘ assemble)
      ((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))) := by
    rw [hcomp_eq]
    exact hg_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hg_sq_le : ∀ᵐ y ∂volume.restrict splitDisk,
      ‖g y‖ ^ 2 ≤ Lz⁻¹ * ∫ z in Ioo 0 Lz, ‖f (assemble (y, z))‖ ^ 2 := by
    filter_upwards [hfi.prod_right_ae, hsq.prod_right_ae] with y h₁ h₂
    have hnorm : ‖g y‖ ≤ Lz⁻¹ * ∫ z in Ioo 0 Lz, ‖f (assemble (y, z))‖ := by
      dsimp only [g]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hL.le)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (sq_avg_le_avg_sq hL h₁.norm h₂)
  have hg_sq_int : Integrable (fun y => ‖g y‖ ^ 2) (volume.restrict splitDisk) :=
    (hsq.integral_prod_left.const_mul Lz⁻¹).mono' (hg_meas.norm.pow 2)
      (hg_sq_le.mono fun y hy => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hy)
  have hprod_sq : Integrable (fun p : Horizontal × ℝ => ‖(axialMeanR Lz f ∘ assemble) p‖ ^ 2)
      ((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))) := by
    rw [hcomp_eq]
    exact (hg_sq_int.mul_prod (integrable_const (1 : ℝ))).congr
      (ae_of_all _ fun p => by simp)
  have hae_meas : AEStronglyMeasurable (axialMeanR Lz f) (pipeMeasure Lz) := by
    have h1 := hcomp_meas.comp_quasiMeasurePreserving ((hp.symm assemble).quasiMeasurePreserving)
    exact h1.congr (ae_of_all _ fun x => by simp [Function.comp_apply])
  have hsq_mean : Integrable (fun x => ‖axialMeanR Lz f x‖ ^ 2) (pipeMeasure Lz) :=
    (hp.integrable_comp (hae_meas.norm.pow 2)).mp hprod_sq
  exact (memLp_two_iff_integrable_sq_norm hae_meas).mpr hsq_mean

lemma nonZeroAxialR_memLp (hL : 0 < Lz) {f : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) :
    MemLp (nonZeroAxialR Lz f) 2 (pipeMeasure Lz) :=
  hf.sub (axialMeanR_memLp hL hf)

lemma nonZeroAxialR_normL2_le (hL : 0 < Lz) {f : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (nonZeroAxialR Lz f) ≤ normL2Pipe Lz f := by
  have hq := nonZeroAxialR_memLp hL hf
  have h := projection_comparison (mean_orthogonal hL) (p := hf.toLp f) (q := hq.toLp _)
    (hf.coeFn_toLp.and hq.coeFn_toLp)
  rwa [pipe_norm_ae hq.coeFn_toLp, pipe_norm_ae hf.coeFn_toLp] at h

lemma pipe_slice_ae_real {f : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) :
    ∀ᵐ x ∂pipeMeasure Lz, IntegrableOn (fun z => f (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hi := hf.integrable (by norm_num)
  have hp := pipe_preserving Lz
  have hh := ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi).prod_right_ae
  have hx : ∀ᵐ p ∂(volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)),
      IntegrableOn (fun z => f (mkSpace3 (assemble p 0) (assemble p 1) z)) (Ioo 0 Lz) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with p h
    rcases p with ⟨x, z⟩
    rw [assemble_point]
    exact h.congr (ae_of_all _ fun y => by
      simp only [Function.comp_apply, assemble_point, mkSpace3, WithLp.equiv_symm_apply,
        PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one])
  simpa only [MeasurableEquiv.apply_symm_apply] using (hp.symm assemble).quasiMeasurePreserving.ae hx

lemma nonZeroAxialR_sub_ae {f g : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz))
    (hg : MemLp g 2 (pipeMeasure Lz)) :
    ∀ᵐ x ∂pipeMeasure Lz, nonZeroAxialR Lz (fun y => f y - g y) x =
      nonZeroAxialR Lz f x - nonZeroAxialR Lz g x := by
  filter_upwards [pipe_slice_ae_real hf, pipe_slice_ae_real hg] with x h₁ h₂
  unfold nonZeroAxialR axialMeanR
  rw [integral_sub h₁ h₂, smul_sub]
  module

lemma axialMeanC_nonZeroAxialR (hL : 0 < Lz) {f : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) :
    ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (fun y => realToComplex (nonZeroAxialR Lz f y)) x = 0 := by
  filter_upwards [pipe_slice_ae_real hf] with x hx
  unfold axialMeanC nonZeroAxialR axialMeanR
  let b : Space3 := Lz⁻¹ • ∫ s in Ioo 0 Lz, f (mkSpace3 (x 0) (x 1) s)
  have hint : IntegrableOn (fun z => f (mkSpace3 (x 0) (x 1) z) - b) (Ioo 0 Lz) :=
    hx.sub (integrableOn_const (by simp))
  have h1 : (∫ z in Ioo 0 Lz, realToComplex (f (mkSpace3 (x 0) (x 1) z) -
      Lz⁻¹ • ∫ s in Ioo 0 Lz, f (mkSpace3 (mkSpace3 (x 0) (x 1) z 0) (mkSpace3 (x 0) (x 1) z 1) s))) =
      realToComplexCLM (∫ z in Ioo 0 Lz, (f (mkSpace3 (x 0) (x 1) z) - b)) := by
    erw [← realToComplexCLM.integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    rfl
  rw [h1, integral_sub hx (integrableOn_const (by simp)), setIntegral_const]
  simp only [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
  dsimp only [b]
  rw [smul_inv_smul₀ hL.ne', sub_self, map_zero, smul_zero]

/-- Axial complement preserves smooth compactly supported periodic pipe test functions. -/
lemma nonZeroAxialR_test_smooth {φ : Space3 → Space3}
    (hφ : IsSmoothPeriodicPipeTest Lz φ) :
    IsSmoothPeriodicPipeTest Lz (nonZeroAxialR Lz φ) := by
  obtain ⟨⟨hc, hper⟩, r, hr, hwall⟩ := hφ
  let g : Space3 × ℝ → Space3 := fun p => φ (horizontalPart p.1 + p.2 • basis3 2)
  have hg : ContDiff ℝ ∞ g := hc.comp (by fun_prop)
  have he (x : Space3) (z : ℝ) : horizontalPart x + z • basis3 2 = mkSpace3 (x 0) (x 1) z := by
    ext i; fin_cases i <;> simp [horizontalPart, mkSpace3, basis3]
  have hmean_smooth : ContDiff ℝ ∞ (axialMeanR Lz φ) := by
    have h1 := smooth_axial_integral isOpen_univ Lz (f := g) hg.contDiffOn
    rw [contDiffOn_univ] at h1
    have hfun : axialMeanR Lz φ = fun x => Lz⁻¹ • ∫ z in Ioo 0 Lz, g (x, z) := by
      funext x
      unfold axialMeanR
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      simp only [g, he]
    rw [hfun]
    exact (contDiff_const (c := Lz⁻¹)).smul h1
  refine ⟨⟨hc.sub hmean_smooth, fun x => ?_⟩, r, hr, fun x hx => ?_⟩
  · unfold nonZeroAxialR
    rw [hper x]
    change φ x - axialMeanR Lz φ (shiftZ Lz x) = φ x - axialMeanR Lz φ x
    have : axialMeanR Lz φ (shiftZ Lz x) = axialMeanR Lz φ x := by
      simp [axialMeanR, shiftZ, mkSpace3]
    rw [this]
  · unfold nonZeroAxialR axialMeanR
    rw [hwall x hx]
    have h0 : ∀ z, φ (mkSpace3 (x 0) (x 1) z) = 0 := fun z => hwall _ (by
      change rad3 (mkSpace3 (x 0) (x 1) z) ≥ r
      simpa [rad3, radSq3, mkSpace3] using hx)
    simp [h0]

end AxialMeanL2

section FluctuationRegularity

variable {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}

/-- Scalar axial mean on the periodic pipe. -/
def axialMeanScalar (Lz : ℝ) (p : Space3 → ℝ) (x : Space3) : ℝ :=
  Lz⁻¹ * ∫ z in Ioo 0 Lz, p (mkSpace3 (x 0) (x 1) z)

def nonZeroAxialScalar (Lz : ℝ) (p : Space3 → ℝ) (x : Space3) : ℝ :=
  p x - axialMeanScalar Lz p x

lemma meanScalar_continuous (Lz : ℝ) {p : Space3 → ℝ} (hp : ContinuousOn p closedPipe) :
    ContinuousOn (axialMeanScalar Lz p) closedPipe := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hg : Continuous (fun q : closedPipe × ℝ => p (mkSpace3 (q.1.val 0) (q.1.val 1) q.2)) := by
    refine hp.comp_continuous ?_ fun q => q.1.property
    have he : (fun q : closedPipe × ℝ => mkSpace3 (q.1.val 0) (q.1.val 1) q.2) =
        fun q => (q.1.val 0) • basis3 0 + (q.1.val 1) • basis3 1 + q.2 • basis3 2 := by
      funext q; ext c; fin_cases c <;> simp [mkSpace3, basis3]
    rw [he]; fun_prop
  have : LocallyCompactSpace closedPipe := (closed_rad : IsClosed closedPipe).locallyCompactSpace
  have hi := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (x : closedPipe) (z : ℝ) => p (mkSpace3 (x.val 0) (x.val 1) z)) hg
    (isCompact_Icc (a := (0 : ℝ)) (b := Lz))
  refine ((continuous_const (y := Lz⁻¹)).mul hi).congr fun x => ?_
  change Lz⁻¹ * (∫ z in Icc 0 Lz, p (mkSpace3 (x.val 0) (x.val 1) z)) =
    Lz⁻¹ * ∫ z in Ioo 0 Lz, p (mkSpace3 (x.val 0) (x.val 1) z)
  rw [← integral_Icc_eq_integral_Ioo]

lemma meanScalar_smooth_open (Lz : ℝ) {p : Space3 → ℝ} (hp : ContDiffOn ℝ ∞ p PipeOpen) :
    ContDiffOn ℝ ∞ (axialMeanScalar Lz p) PipeOpen := by
  let g : Space3 × ℝ → ℝ := fun q => p (horizontalPart q.1 + q.2 • basis3 2)
  have he (x : Space3) (z : ℝ) : horizontalPart x + z • basis3 2 = mkSpace3 (x 0) (x 1) z := by
    ext i; fin_cases i <;> simp [horizontalPart, mkSpace3, basis3]
  have hmap : MapsTo (fun q : Space3 × ℝ => horizontalPart q.1 + q.2 • basis3 2)
      (PipeOpen ×ˢ univ) PipeOpen := by
    intro q hq; dsimp only; rw [he]; exact hq.1
  have hg : ContDiffOn ℝ ∞ g (PipeOpen ×ˢ univ) :=
    hp.comp (by fun_prop : ContDiff ℝ ∞ (fun q : Space3 × ℝ => horizontalPart q.1 + q.2 • basis3 2)).contDiffOn hmap
  have h1 := smooth_axial_integral pipeOpen_isOpen Lz hg
  refine ((contDiffOn_const (c := Lz⁻¹)).mul h1).congr fun x _ => ?_
  unfold axialMeanScalar
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [g, he]

lemma nonZeroAxialScalar_partial (hL : 0 < Lz) {p : Space3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p PipeOpen) (hper : IsAxialPeriodic Lz p)
    {x : Space3} (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i (nonZeroAxialScalar Lz p) x =
      nonZeroAxialR Lz (grad3R p) x i := by
  let vec : Space3 → Space3 := fun y => mkSpace3 (p y) 0 0
  have hv : ContDiffOn ℝ ∞ vec PipeOpen := by
    have he : vec = fun y => p y • basis3 0 := by
      funext y; ext c; fin_cases c <;> simp [vec, mkSpace3, basis3]
    rw [he]
    exact hp.smul contDiffOn_const
  have hvp : IsAxialPeriodic Lz vec := fun y => by
    simp only [vec, hper y]
  have hpc := partial_complement hL hv hvp hx i
  have h0 : partial3 i (nonZeroAxialScalar Lz p) x = partial3 i (nonZeroAxialR Lz vec) x 0 := by
    have he : nonZeroAxialScalar Lz p = fun y => nonZeroAxialR Lz vec y 0 := by
      funext y
      unfold nonZeroAxialScalar axialMeanScalar nonZeroAxialR axialMeanR
      let proj0 : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0
      change p y - Lz⁻¹ * ∫ z in Ioo 0 Lz, p (mkSpace3 (y 0) (y 1) z) =
        proj0 (vec y - Lz⁻¹ • ∫ z in Ioo 0 Lz, vec (mkSpace3 (y 0) (y 1) z))
      rw [map_sub, map_smul]
      by_cases hi : IntegrableOn (fun z => vec (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz)
      · rw [← proj0.integral_comp_comm hi]
        simp [proj0, vec, mkSpace3, smul_eq_mul]
      · have hi' : ¬IntegrableOn (fun z => p (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz) := by
          intro h; apply hi
          have he2 : (fun z => vec (mkSpace3 (y 0) (y 1) z)) =
              fun z => p (mkSpace3 (y 0) (y 1) z) • basis3 0 := by
            funext z; ext c; fin_cases c <;> simp [vec, mkSpace3, basis3]
          rw [he2]; exact h.smul_const (basis3 0)
        rw [integral_undef hi, integral_undef hi']
        simp [proj0, vec, mkSpace3]
    rw [he]
    have hd := ((hv.sub ((JointSmooth.mean (T := 1) (u := fun _ => vec)
      (hv.comp contDiffOn_snd fun q hq => hq.2) Lz).spatial (t := 1 / 2) (by norm_num))).differentiableOn
      (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hx)
    let proj0 : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0
    change fderiv ℝ (fun y => proj0 (nonZeroAxialR Lz vec y)) x (basis3 i) = _
    rw [show fderiv ℝ (fun y => proj0 (nonZeroAxialR Lz vec y)) x = _ from
      (proj0.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  rw [h0, hpc]
  have hpi : ∀ y ∈ PipeOpen, partial3 i vec y = partial3 i p y • basis3 0 := fun y hy => by
    have he : vec = fun z => p z • basis3 0 := by
      funext z; ext c; fin_cases c <;> simp [vec, mkSpace3, basis3]
    rw [he]
    have hd := (hp.differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hy)
    unfold partial3
    rw [show fderiv ℝ (fun z => p z • basis3 0) y = _ from
      (hd.hasFDerivAt.smul_const (basis3 0)).fderiv]
    rfl
  have hpi0 : partial3 i vec x 0 = grad3R p x i := by
    rw [hpi x hx]; simp [grad3R, basis3]
  unfold nonZeroAxialR axialMeanR
  simp only [PiLp.sub_apply, PiLp.smul_apply, hpi0]
  congr 1
  have hi_v : IntegrableOn (fun z => partial3 i vec (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) :=
    axial_integrable Lz hx (partial3_smooth hv i).continuousOn
  have hi_g : IntegrableOn (fun z => grad3R p (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) :=
    axial_integrable Lz hx (grad_continuous hp)
  let proj0 : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0
  let proji : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  change Lz⁻¹ • proj0 (∫ z in Ioo 0 Lz, partial3 i vec (mkSpace3 (x 0) (x 1) z)) =
    Lz⁻¹ • proji (∫ z in Ioo 0 Lz, grad3R p (mkSpace3 (x 0) (x 1) z))
  rw [← proj0.integral_comp_comm hi_v, ← proji.integral_comp_comm hi_g]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  have hz : mkSpace3 (x 0) (x 1) z ∈ PipeOpen := hx
  rw [hpi _ hz]
  simp [proj0, proji, grad3R, basis3]

/-- Smoothness and solenoidal/Sobolev membership of `realToComplex ∘ fluctuation` at positive times. -/
lemma fluctuation_solenoidal (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : IsSolenoidalPipeR Lz v) (c : ℝ) :
    IsSolenoidalPipeC Lz (fun x => realToComplex (c • nonZeroAxialR Lz v x)) := by
  have hm := (nonZeroAxialR_memLp hL hv.1).const_smul c
  refine ⟨realToComplexCLM.comp_memLp' hm, fun φ hφ => ?_⟩
  -- Decompose φ into real and imaginary parts; for any smooth periodic scalar ψ,
  -- ∫ inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ x) = 0.
  have hreal (ψ : Space3 → ℝ) (hψ : IsSmoothPeriodicPipe Lz ψ) :
      ∫ x in PipeFund Lz, inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ x) = 0 := by
    let ψ₀ := axialMeanScalar Lz ψ
    let ψ₁ := nonZeroAxialScalar Lz ψ
    have hψ₀_smooth : ContDiff ℝ ∞ ψ₀ := by
      let g : Space3 × ℝ → ℝ := fun q => ψ (horizontalPart q.1 + q.2 • basis3 2)
      have he (x : Space3) (z : ℝ) : horizontalPart x + z • basis3 2 = mkSpace3 (x 0) (x 1) z := by
        ext i; fin_cases i <;> simp [horizontalPart, mkSpace3, basis3]
      have h1 := smooth_axial_integral isOpen_univ Lz (f := g) (hψ.1.comp (by fun_prop)).contDiffOn
      rw [contDiffOn_univ] at h1
      have hfun : ψ₀ = fun x => Lz⁻¹ * ∫ z in Ioo 0 Lz, g (x, z) := by
        funext x; unfold ψ₀ axialMeanScalar; congr 1
        apply integral_congr_ae; filter_upwards with z; simp only [g, he]
      rw [hfun]
      exact contDiff_const.mul h1
    have hψ₁ : IsSmoothPeriodicPipe Lz ψ₁ := by
      refine ⟨hψ.1.sub hψ₀_smooth, fun x => ?_⟩
      unfold ψ₁ nonZeroAxialScalar
      rw [hψ.2 x]
      have : axialMeanScalar Lz ψ (shiftZ Lz x) = axialMeanScalar Lz ψ x := by
        simp [axialMeanScalar, shiftZ, mkSpace3]
      rw [this]
    have hgrad_split : ∀ x ∈ PipeOpen, grad3R ψ x = grad3R ψ₀ x + grad3R ψ₁ x := fun x _ => by
      have he : ψ = ψ₀ + ψ₁ := by
        funext y; simp only [Pi.add_apply, ψ₁, ψ₀, nonZeroAxialScalar]; ring
      rw [he]
      ext i
      change partial3 i (ψ₀ + ψ₁) x = partial3 i ψ₀ x + partial3 i ψ₁ x
      unfold partial3
      rw [fderiv_add (hψ₀_smooth.differentiable (by simp) x) (hψ₁.1.differentiable (by simp) x)]
      rfl
    have hgrad_inv (x : Space3) (z : ℝ) : grad3R ψ₀ (mkSpace3 (x 0) (x 1) z) = grad3R ψ₀ x := by
      have hshift : (fun y => ψ₀ (y + mkSpace3 0 0 (z - x 2))) = ψ₀ := by
        funext y; simp [ψ₀, axialMeanScalar, mkSpace3]
      ext i
      change partial3 i ψ₀ (mkSpace3 (x 0) (x 1) z) = partial3 i ψ₀ x
      have hx' : x + mkSpace3 0 0 (z - x 2) = mkSpace3 (x 0) (x 1) z := by
        ext j; fin_cases j <;> simp [mkSpace3]
      rw [← hx']
      unfold partial3
      rw [← fderiv_comp_add_right, hshift]
    have hg₀_mem : MemLp (grad3R ψ₀) 2 (pipeMeasure Lz) :=
      pipe_continuous_l2 ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun i => test_partial_continuous hψ₀_smooth i)) Lz
    have hg₁_mem : MemLp (grad3R ψ₁) 2 (pipeMeasure Lz) :=
      pipe_continuous_l2 ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun i => test_partial_continuous hψ₁.1 i)) Lz
    have h₁ : ∫ x in PipeFund Lz, inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ₀ x) = 0 := by
      -- nonZeroAxialR has zero axial integral while grad3R ψ₀ is z-independent
      have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
      have hp := pipe_preserving Lz
      have hf_int : Integrable (fun x => inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ₀ x)) (pipeMeasure Lz) :=
        real_inner_integrable (nonZeroAxialR_memLp hL hv.1) hg₀_mem
      have hfi := (hp.integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
      have hvi := (hp.integrable_comp (hv.1.integrable (by norm_num)).aestronglyMeasurable).mpr
        (hv.1.integrable (by norm_num))
      change ∫ x, inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ₀ x) ∂pipeMeasure Lz = 0
      rw [← hp.integral_comp assemble.measurableEmbedding]
      change (∫ p, _ ∂_) = 0
      erw [integral_prod _ hfi]
      apply integral_eq_zero_of_ae
      filter_upwards [hvi.prod_right_ae] with y hy
      have hy' : IntegrableOn (fun z => v (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz) := by
        simpa only [IntegrableOn, Function.comp_apply, assemble_point] using hy
      let b : Space3 := Lz⁻¹ • ∫ z in Ioo 0 Lz, v (mkSpace3 (y 0) (y 1) z)
      let c₀ : Space3 := grad3R ψ₀ (mkSpace3 (y 0) (y 1) 0)
      have heq : (fun z => inner ℝ (nonZeroAxialR Lz v (assemble (y, z))) (grad3R ψ₀ (assemble (y, z)))) =
          fun z => inner ℝ c₀ (v (mkSpace3 (y 0) (y 1) z) - b) := by
        funext z
        rw [assemble_point, real_inner_comm]
        rw [show grad3R ψ₀ (mkSpace3 (y 0) (y 1) z) = c₀ from by
          simpa [c₀, mkSpace3] using hgrad_inv (mkSpace3 (y 0) (y 1) 0) z]
        rfl
      change ∫ z in Ioo 0 Lz, inner ℝ (nonZeroAxialR Lz v (assemble (y, z))) (grad3R ψ₀ (assemble (y, z))) = 0
      rw [heq]
      have hsub := hy'.sub (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => b) (Ioo 0 Lz))
      erw [integral_inner hsub c₀]
      erw [integral_sub hy' (integrableOn_const (by simp)), setIntegral_const]
      simp only [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
      dsimp only [b]
      rw [smul_inv_smul₀ hL.ne', sub_self, inner_zero_right]
    have h₂ : ∫ x in PipeFund Lz, inner ℝ (axialMeanR Lz v x) (grad3R ψ₁ x) = 0 := by
      -- axialMeanR is z-independent while grad3R ψ₁ = nonZeroAxialR (grad3R ψ) has zero axial integral
      have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
      have hp := pipe_preserving Lz
      have hf_int : Integrable (fun x => inner ℝ (axialMeanR Lz v x) (grad3R ψ₁ x)) (pipeMeasure Lz) :=
        real_inner_integrable (axialMeanR_memLp hL hv.1) hg₁_mem
      have hfi := (hp.integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
      change ∫ x, inner ℝ (axialMeanR Lz v x) (grad3R ψ₁ x) ∂pipeMeasure Lz = 0
      rw [← hp.integral_comp assemble.measurableEmbedding]
      change (∫ p, _ ∂_) = 0
      erw [integral_prod _ hfi]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (isOpen_lt (by fun_prop : Continuous fun y : Horizontal => y 0 ^ 2 + y 1 ^ 2) continuous_const).measurableSet] with y hy
      have hy_open : mkSpace3 (y 0) (y 1) 0 ∈ PipeOpen := hy
      have hgi : IntegrableOn (fun z => grad3R ψ (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz) :=
        axial_integrable Lz hy_open (grad_continuous hψ.1.contDiffOn)
      let b : Space3 := Lz⁻¹ • ∫ z in Ioo 0 Lz, grad3R ψ (mkSpace3 (y 0) (y 1) z)
      let a₀ : Space3 := axialMeanR Lz v (mkSpace3 (y 0) (y 1) 0)
      have heq : ∀ z, inner ℝ (axialMeanR Lz v (assemble (y, z))) (grad3R ψ₁ (assemble (y, z))) =
          inner ℝ a₀ (grad3R ψ (mkSpace3 (y 0) (y 1) z) - b) := fun z => by
        have hz_open : assemble (y, z) ∈ PipeOpen := by rw [assemble_point]; exact hy
        have hgz : grad3R ψ₁ (assemble (y, z)) = grad3R ψ (mkSpace3 (y 0) (y 1) z) - b := by
          ext i
          change partial3 i (nonZeroAxialScalar Lz ψ) (assemble (y, z)) = _
          rw [nonZeroAxialScalar_partial hL hψ.1.contDiffOn hψ.2 hz_open i, assemble_point]
          rfl
        have ha : axialMeanR Lz v (assemble (y, z)) = a₀ := by
          simp [a₀, assemble_point, axialMeanR, mkSpace3]
        rw [ha, hgz]
      change ∫ z in Ioo 0 Lz, inner ℝ (axialMeanR Lz v (assemble (y, z))) (grad3R ψ₁ (assemble (y, z))) = 0
      simp_rw [heq]
      have hsub := hgi.sub (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => b) (Ioo 0 Lz))
      erw [integral_inner hsub a₀]
      erw [integral_sub hgi (integrableOn_const (by simp)), setIntegral_const]
      simp only [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
      dsimp only [b]
      rw [smul_inv_smul₀ hL.ne', sub_self, inner_zero_right]
    have h₃ : ∫ x in PipeFund Lz, inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ₁ x) = 0 := by
      have hi₁ := real_inner_integrable hv.1 hg₁_mem
      have hi₂ := real_inner_integrable (axialMeanR_memLp hL hv.1) hg₁_mem
      have hs : ∫ x in PipeFund Lz, inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ₁ x) =
          (∫ x in PipeFund Lz, inner ℝ (v x) (grad3R ψ₁ x)) -
          (∫ x in PipeFund Lz, inner ℝ (axialMeanR Lz v x) (grad3R ψ₁ x)) := by
        erw [← integral_sub hi₁ hi₂]
        exact integral_congr_ae (ae_of_all _ fun x => inner_sub_left _ _ _)
      rw [hs, hv.2 ψ₁ hψ₁, h₂, sub_self]
    have hsplit_int : ∫ x in PipeFund Lz, inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ x) =
        (∫ x in PipeFund Lz, inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ₀ x)) +
        (∫ x in PipeFund Lz, inner ℝ (nonZeroAxialR Lz v x) (grad3R ψ₁ x)) := by
      erw [← integral_add (real_inner_integrable (nonZeroAxialR_memLp hL hv.1) hg₀_mem)
        (real_inner_integrable (nonZeroAxialR_memLp hL hv.1) hg₁_mem)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
      rw [hgrad_split x hx.1, inner_add_right]
    rw [hsplit_int, h₁, h₃, add_zero]
  -- Now apply hreal to Re φ and Im φ
  let φ_re : Space3 → ℝ := fun x => (φ x).re
  let φ_im : Space3 → ℝ := fun x => (φ x).im
  have hre : IsSmoothPeriodicPipe Lz φ_re :=
    ⟨Complex.reCLM.contDiff.comp hφ.1, fun x => congrArg Complex.re (hφ.2 x)⟩
  have him : IsSmoothPeriodicPipe Lz φ_im :=
    ⟨Complex.imCLM.contDiff.comp hφ.1, fun x => congrArg Complex.im (hφ.2 x)⟩
  have hpoint (x : Space3) :
      inner ℂ (realToComplex (c • nonZeroAxialR Lz v x)) (grad3C φ x) =
      ((c * inner ℝ (nonZeroAxialR Lz v x) (grad3R φ_re x) : ℝ) : ℂ) +
      ((c * inner ℝ (nonZeroAxialR Lz v x) (grad3R φ_im x) : ℝ) : ℂ) * Complex.I := by
    have hgrad_re (i : Fin 3) : (partial3 i φ x).re = partial3 i φ_re x := by
      change Complex.reCLM (fderiv ℝ φ x (basis3 i)) = fderiv ℝ (fun y => Complex.reCLM (φ y)) x (basis3 i)
      rw [show fderiv ℝ (fun y => Complex.reCLM (φ y)) x = _ from
        (Complex.reCLM.hasFDerivAt.comp x (hφ.1.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    have hgrad_im (i : Fin 3) : (partial3 i φ x).im = partial3 i φ_im x := by
      change Complex.imCLM (fderiv ℝ φ x (basis3 i)) = fderiv ℝ (fun y => Complex.imCLM (φ y)) x (basis3 i)
      rw [show fderiv ℝ (fun y => Complex.imCLM (φ y)) x = _ from
        (Complex.imCLM.hasFDerivAt.comp x (hφ.1.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    apply Complex.ext
    · simp only [realToComplex, mkSpace3C, grad3C, grad3R, RCLike.inner_apply,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.conj_re, Complex.conj_im, PiLp.smul_apply, smul_eq_mul,
        WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, conj_trivial, hgrad_re]
      ring
    · simp only [realToComplex, mkSpace3C, grad3C, grad3R, RCLike.inner_apply,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.conj_re, Complex.conj_im, PiLp.smul_apply, smul_eq_mul,
        WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, conj_trivial, hgrad_im]
      ring
  have hi_re : Integrable (fun x => ((c * inner ℝ (nonZeroAxialR Lz v x) (grad3R φ_re x) : ℝ) : ℂ)) (pipeMeasure Lz) := by
    have h0 : Integrable (fun x => inner ℝ (nonZeroAxialR Lz v x) (grad3R φ_re x)) (pipeMeasure Lz) :=
      real_inner_integrable (nonZeroAxialR_memLp hL hv.1)
        (pipe_continuous_l2 ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun i => test_partial_continuous hre.1 i)) Lz)
    exact Complex.ofRealCLM.integrable_comp (h0.const_mul c)
  have hi_im : Integrable (fun x => ((c * inner ℝ (nonZeroAxialR Lz v x) (grad3R φ_im x) : ℝ) : ℂ) * Complex.I) (pipeMeasure Lz) := by
    have h0 : Integrable (fun x => inner ℝ (nonZeroAxialR Lz v x) (grad3R φ_im x)) (pipeMeasure Lz) :=
      real_inner_integrable (nonZeroAxialR_memLp hL hv.1)
        (pipe_continuous_l2 ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun i => test_partial_continuous him.1 i)) Lz)
    exact (Complex.ofRealCLM.integrable_comp (h0.const_mul c)).mul_const Complex.I
  change ∫ x, inner ℂ (realToComplex (c • nonZeroAxialR Lz v x)) (grad3C φ x) ∂pipeMeasure Lz = 0
  simp_rw [hpoint]
  rw [integral_add hi_re hi_im, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_const_mul, integral_const_mul]
  change ((c * ∫ x in PipeFund Lz, inner ℝ (nonZeroAxialR Lz v x) (grad3R φ_re x) : ℝ) : ℂ) +
    ((c * ∫ x in PipeFund Lz, inner ℝ (nonZeroAxialR Lz v x) (grad3R φ_im x) : ℝ) : ℂ) * Complex.I = 0
  rw [hreal φ_re hre, hreal φ_im him]
  simp

/-- At any positive time `t ∈ (0, Tmax)` of a strong NS solution, the weighted fluctuation
lies in `D(L_ν) ∩ H`, has classical derivatives matching weak derivatives, and satisfies
the weighted forced linear PDE with pressure `exp(μ t) (P t - P₀(P t))`. -/
theorem fluctuation_at_positive_time (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let v := fluctuation Lz μ t (u t)
    let vc := fun x => realToComplex (v x)
    InDomainLnu Lz vc ∧ InHPipeC Lz vc ∧
    (∀ i : Fin 3, ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i vc x = realToComplex (partial3 i v x)) ∧
    (∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz vc x = realToComplex (lap3R v x)) ∧
    ∃ q : Space3 → ℂ, InH1Pipe Lz q ∧ IsAxialPeriodic Lz q ∧
      ∀ᵐ x ∂pipeMeasure Lz,
        realToComplex (deriv (fun s => fluctuation Lz μ s (u s) x) t) - (ν : ℂ) • weakLapPipe Lz vc x +
          (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 vc x + mkSpace3C 0 0 (-2 * WfieldC vc x) +
          weakGradPipeC Lz q x = μ • vc x - realToComplex (nonZeroAxialR Lz (weightedConvection μ t (u t)) x) := by
  obtain ⟨_, hH10, _, _, _, hreg, hjoint, _⟩ := id hs
  have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hjoint.1.comp (f := fun x : Space3 => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun x hx => ⟨ht, hx⟩)
  have hu_per : IsAxialPeriodic Lz (u t) := (hreg t ht.1 ht.2).2.1
  have hu_open : ContDiffOn ℝ ∞ (u t) PipeOpen := (hreg t ht.1 ht.2).1
  have hP_sm : ContDiffOn ℝ ∞ (P t) closedPipe := (hjoint.2 t ht).2.2
  have hP_per : IsAxialPeriodic Lz (P t) := (hreg t ht.1 ht.2).2.2.2.1
  have hP_open : ContDiffOn ℝ ∞ (P t) PipeOpen := (hreg t ht.1 ht.2).2.2.1
  set c := Real.exp (μ * t)
  set v := fluctuation Lz μ t (u t)
  set vc : Space3 → Space3C := fun x => realToComplex (v x)
  have hvc_eq : vc = (c : ℂ) • fun x => realToComplex (nonZeroAxialR Lz (u t) x) := by
    funext x
    change realToComplex (c • nonZeroAxialR Lz (u t) x) = (c : ℂ) • realToComplex (nonZeroAxialR Lz (u t) x)
    rw [← realToComplexCLM_apply, realToComplexCLM.map_smul, Complex.coe_smul]; rfl
  -- Weak first and second derivatives via `complement_weak`
  have hw1 (i : Fin 3) : HasWeakDerivPipe Lz i vc (fun x => realToComplex (partial3 i v x)) := by
    have h1 := (complement_weak hL hu_per hu_sm (fun _ _ => rfl) (a := none) (b := some (i, none)) rfl hu_per).smul (c : ℂ)
    refine weak_congr h1 (ae_of_all _ fun x => (congrFun hvc_eq x).symm) ?_
    filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
    change (c : ℂ) • realToComplex (partial3 i (nonZeroAxialR Lz (u t)) x) = realToComplex (partial3 i v x)
    rw [show partial3 i v x = c • partial3 i (nonZeroAxialR Lz (u t)) x from by
      rw [fluctuation_partial hL hu_open hu_per hx.1 i, partial_complement hL hu_open hu_per hx.1 i]
      rfl]
    rw [Complex.coe_smul, ← realToComplexCLM_apply, ← realToComplexCLM.map_smul]; rfl
  have hw2 (i j : Fin 3) : HasWeakDerivPipe Lz i (fun x => realToComplex (partial3 j v x))
      (fun x => realToComplex (partial3 i (partial3 j v) x)) := by
    have h1 := (complement_weak hL hu_per hu_sm (fun _ _ => rfl) (a := some (j, none))
      (b := some (i, some j)) rfl (partial3_periodic hu_per j)).smul (c : ℂ)
    refine weak_congr h1 ?_ ?_
    · filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
      change (c : ℂ) • realToComplex (partial3 j (nonZeroAxialR Lz (u t)) x) = realToComplex (partial3 j v x)
      rw [show partial3 j v x = c • partial3 j (nonZeroAxialR Lz (u t)) x from by
        rw [fluctuation_partial hL hu_open hu_per hx.1 j, partial_complement hL hu_open hu_per hx.1 j]; rfl]
      rw [Complex.coe_smul, ← realToComplexCLM_apply, ← realToComplexCLM.map_smul]; rfl
    · filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
      change (c : ℂ) • realToComplex (partial3 i (partial3 j (nonZeroAxialR Lz (u t))) x) =
        realToComplex (partial3 i (partial3 j v) x)
      have hhe : (fun y => fderiv ℝ v y (basis3 j)) =ᶠ[𝓝 x]
          fun y => c • fderiv ℝ (nonZeroAxialR Lz (u t)) y (basis3 j) := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
        change partial3 j v y = c • partial3 j (nonZeroAxialR Lz (u t)) y
        rw [fluctuation_partial hL hu_open hu_per hy j, partial_complement hL hu_open hu_per hy j]; rfl
      have hd_eq : partial3 i (partial3 j v) x = c • partial3 i (partial3 j (nonZeroAxialR Lz (u t))) x := by
        unfold partial3
        rw [hhe.fderiv_eq]
        have hd : DifferentiableAt ℝ (fun y => fderiv ℝ (nonZeroAxialR Lz (u t)) y (basis3 j)) x :=
          ((partial3_smooth (hu_open.sub ((JointSmooth.mean (T := 1) (u := fun _ => u t)
            (hu_open.comp contDiffOn_snd fun q hq => hq.2) Lz).spatial (t := 1 / 2) (by norm_num))) j).differentiableOn
            (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hx.1)
        rw [fderiv_fun_const_smul hd c]; rfl
      rw [hd_eq, Complex.coe_smul, ← realToComplexCLM_apply, ← realToComplexCLM.map_smul]; rfl
  have hH1 : InH1Pipe Lz vc := ⟨(hw1 0).1, fun i => ⟨_, hw1 i⟩⟩
  have hwd1 (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i vc x = realToComplex (partial3 i v x) :=
    weak_unique hL (hH1.weak i) (hw1 i)
  have hH2 : InH2Pipe Lz vc := ⟨hH1, fun j =>
    ⟨(hw2 0 j).1.ae_eq ((hwd1 j).mono fun _ h => h.symm), fun i =>
      ⟨_, weak_congr (hw2 i j) ((hwd1 j).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl)⟩⟩⟩
  have hlap : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz vc x = realToComplex (lap3R v x) := by
    have he2 (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
        weakDerivPipe Lz i (weakDerivPipe Lz i vc) x = realToComplex (partial3 i (partial3 i v) x) :=
      weak_unique hL ((hH2.2 i).weak i)
        (weak_congr (hw2 i i) ((hwd1 i).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
    filter_upwards [ae_all_iff.mpr he2, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hx'
    unfold weakLapPipe
    have hlv := lap_vector (fluctuation_diff μ t Lz hu_open)
      (fun i => (fluctuation_diff μ t Lz (partial3_smooth hu_open i)).congr
        (fun y hy => fluctuation_partial hL hu_open hu_per hy i)) hx'.1
    rw [hlv, ← realToComplexCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => hx i
  -- Solenoidal and mean-free
  have hsolC : IsSolenoidalPipeC Lz vc := fluctuation_solenoidal hL (hH10 t ht.1.le ht.2).2 c
  have hmeanC : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz vc x = 0 := by
    have h0 := axialMeanC_nonZeroAxialR hL (hH10 t ht.1.le ht.2).1.1.1
    have hmc : MemLp (fun x => realToComplex (nonZeroAxialR Lz (u t) x)) 2 (pipeMeasure Lz) :=
      realToComplexCLM.comp_memLp' (nonZeroAxialR_memLp hL (hH10 t ht.1.le ht.2).1.1.1)
    filter_upwards [h0, axial_mix hmc hmc (c : ℂ) 0] with x hx hm
    rw [hvc_eq]
    simpa only [zero_smul, add_zero, hx, smul_zero] using hm
  -- Zero wall trace `InH10Pipe Lz vc`
  have hH10C : InH10Pipe Lz vc := by
    refine ⟨hH1, fun ε hε => ?_⟩
    have hc_pos : 0 < c := Real.exp_pos _
    obtain ⟨φ, hφ_test, hφ_close⟩ := (hH10 t ht.1.le ht.2).1.2 (ε / c) (div_pos hε hc_pos)
    let ψR : Space3 → Space3 := fluctuation Lz μ t φ
    let ψC : Space3 → Space3C := fun x => realToComplex (ψR x)
    have hψR_test : IsSmoothPeriodicPipeTest Lz ψR := by
      obtain ⟨⟨hc', hp'⟩, r, hr, hw'⟩ := nonZeroAxialR_test_smooth hφ_test
      exact ⟨⟨(contDiff_const (c := c)).smul hc', fun x => by change c • _ = c • _; rw [hp' x]⟩,
        r, hr, fun x hx => by change c • _ = 0; rw [hw' x hx, smul_zero]⟩
    have hψC_test : IsSmoothPeriodicPipeTest Lz ψC := by
      obtain ⟨⟨hc', hp'⟩, r, hr, hw'⟩ := hψR_test
      exact ⟨⟨realToComplexCLM.contDiff.comp hc', fun x => congrArg realToComplex (hp' x)⟩,
        r, hr, fun x hx => by change realToComplex (ψR x) = 0; rw [hw' x hx]; exact realToComplexCLM.map_zero⟩
    refine ⟨ψC, hψC_test, ?_⟩
    let w : Space3 → Space3 := fun x => u t x - φ x
    have hw_sm : ContDiffOn ℝ ∞ w closedPipe := hu_sm.sub hφ_test.1.1.contDiffOn
    have hw_open : ContDiffOn ℝ ∞ w PipeOpen := hu_open.sub hφ_test.1.1.contDiffOn
    have hw_per : IsAxialPeriodic Lz w := fun x => by
      change u t (shiftZ Lz x) - φ (shiftZ Lz x) = u t x - φ x
      rw [hu_per x, hφ_test.1.2 x]
    have hdiff_ae : ∀ᵐ x ∂pipeMeasure Lz, vc x - ψC x =
        realToComplex (c • nonZeroAxialR Lz w x) := by
      filter_upwards [nonZeroAxialR_sub_ae (hH10 t ht.1.le ht.2).1.1.1
        (pipe_continuous_l2 hφ_test.1.1.continuous Lz)] with x hx
      change realToComplex (c • nonZeroAxialR Lz (u t) x) - realToComplex (c • nonZeroAxialR Lz φ x) =
        realToComplex (c • nonZeroAxialR Lz w x)
      rw [hx, smul_sub, ← realToComplexCLM_apply, ← realToComplexCLM_apply, ← realToComplexCLM_apply,
        map_sub]
    have hL2_le : normL2Pipe Lz (fun x => vc x - ψC x) ≤ c * normL2Pipe Lz w := by
      have hw_mem : MemLp w 2 (pipeMeasure Lz) :=
        (hH10 t ht.1.le ht.2).1.1.1.sub (pipe_continuous_l2 hφ_test.1.1.continuous Lz)
      have hmc_w : MemLp (fun x => c • nonZeroAxialR Lz w x) 2 (pipeMeasure Lz) :=
        (nonZeroAxialR_memLp hL hw_mem).const_smul c
      rw [norm_congr hdiff_ae, real_to_complex_normL2 hmc_w]
      have hsc : normL2Pipe Lz (fun x => c • nonZeroAxialR Lz w x) = c * normL2Pipe Lz (nonZeroAxialR Lz w) := by
        unfold normL2Pipe normLpPipe
        change (eLpNorm (c • nonZeroAxialR Lz w) 2 (pipeMeasure Lz)).toReal = _
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hc_pos.le,
          ENNReal.toReal_ofReal hc_pos.le]
      rw [hsc]
      exact mul_le_mul_of_nonneg_left (nonZeroAxialR_normL2_le hL hw_mem) hc_pos.le
    have hgrad_le (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i (fun x => vc x - ψC x)) ≤
        c * normL2Pipe Lz (weakDerivPipe Lz i w) := by
      have hw_comp := (complement_weak hL hw_per hw_sm (fun _ _ => rfl) (a := none)
        (b := some (i, none)) rfl hw_per).smul (c : ℂ)
      have hw_diff : HasWeakDerivPipe Lz i (fun x => vc x - ψC x)
          (fun x => realToComplex (c • nonZeroAxialR Lz (partial3 i w) x)) := by
        refine weak_congr hw_comp ?_ ?_
        · filter_upwards [hdiff_ae] with x hx
          rw [hx]
          change (c : ℂ) • realToComplex (nonZeroAxialR Lz w x) = realToComplex (c • nonZeroAxialR Lz w x)
          rw [Complex.coe_smul, ← realToComplexCLM_apply, ← realToComplexCLM.map_smul]; rfl
        · filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
          change (c : ℂ) • realToComplex (partial3 i (nonZeroAxialR Lz w) x) = _
          rw [partial_complement hL hw_open hw_per hx.1 i, Complex.coe_smul,
            ← realToComplexCLM_apply, ← realToComplexCLM.map_smul]; rfl
      have hwd_diff_spec : HasWeakDerivPipe Lz i (fun x => vc x - ψC x)
          (weakDerivPipe Lz i (fun x => vc x - ψC x)) := by
        rw [weakDerivPipe, dite_eq_left ⟨_, hw_diff⟩]
        exact (⟨_, hw_diff⟩ : ∃ g, HasWeakDerivPipe Lz i _ g).choose_spec
      have hu_eq := weak_unique hL hwd_diff_spec hw_diff
      have hpi_mem : MemLp (partial3 i w) 2 (pipeMeasure Lz) := by
        have hc_wp : ContinuousOn (wallPartial i w) closedPipe := (wallPartial_smooth hw_sm i).continuousOn
        have hm_wp : MemLp (wallPartial i w) 2 (pipeMeasure Lz) := by
          have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
          have hmeas_wp : AEStronglyMeasurable (wallPartial i w) (pipeMeasure Lz) :=
            (hc_wp.mono (fun _ hx => hx.1.le)).aestronglyMeasurable (pipeFund_open Lz).measurableSet
          rw [memLp_two_iff_integrable_sq_norm hmeas_wp]
          exact continuous_pipe_integrable (Lz := Lz) (hc_wp.norm.pow 2)
        exact hm_wp.ae_eq (by
          filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
          exact wallPartial_inside w i hx.1)
      have hmc_pi : MemLp (fun x => c • nonZeroAxialR Lz (partial3 i w) x) 2 (pipeMeasure Lz) :=
        (nonZeroAxialR_memLp hL hpi_mem).const_smul c
      rw [norm_congr hu_eq, real_to_complex_normL2 hmc_pi]
      have hsc : normL2Pipe Lz (fun x => c • nonZeroAxialR Lz (partial3 i w) x) =
          c * normL2Pipe Lz (nonZeroAxialR Lz (partial3 i w)) := by
        unfold normL2Pipe normLpPipe
        change (eLpNorm (c • nonZeroAxialR Lz (partial3 i w)) 2 (pipeMeasure Lz)).toReal = _
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hc_pos.le,
          ENNReal.toReal_ofReal hc_pos.le]
      rw [hsc]
      have hw_real_weak : HasWeakDerivPipe Lz i w (partial3 i w) := by
        -- From vector_classical via realToComplex injectivity, or direct weak integration:
        have hvc_w := vector_classical hL hw_sm.continuousOn (hw_open.differentiableOn (by simp))
          (wallPartial_smooth hw_sm i).continuousOn (fun x hx => (wallPartial_inside w i hx).symm)
          (fun x _ => hw_per x)
        have hvc_w' := weak_congr hvc_w (ae_of_all _ fun _ => rfl) (by
          filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
          rw [wallPartial_inside w i hx.1])
        refine ⟨(hH10 t ht.1.le ht.2).1.1.1.sub (pipe_continuous_l2 hφ_test.1.1.continuous Lz), hpi_mem,
          fun χ hχ => ?_⟩
        have h1 := hvc_w'.2.2 χ hχ
        have hi₁ : Integrable (fun x => partial3 i χ x • w x) (pipeMeasure Lz) :=
          memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hχ.1.1 i) Lz).smul
            ((hH10 t ht.1.le ht.2).1.1.1.sub (pipe_continuous_l2 hφ_test.1.1.continuous Lz)))
        have hi₂ : Integrable (fun x => χ x • partial3 i w x) (pipeMeasure Lz) :=
          memLp_one_iff_integrable.mp ((pipe_continuous_l2 hχ.1.1.continuous Lz).smul hpi_mem)
        have e₁ : ∫ x in PipeFund Lz, partial3 i χ x • realToComplex (w x) =
            realToComplexCLM (∫ x in PipeFund Lz, partial3 i χ x • w x) := by
          erw [← realToComplexCLM.integral_comp_comm hi₁]
          exact integral_congr_ae (ae_of_all _ fun x => (realToComplexCLM.map_smul _ _).symm)
        have e₂ : ∫ x in PipeFund Lz, χ x • realToComplex (partial3 i w x) =
            realToComplexCLM (∫ x in PipeFund Lz, χ x • partial3 i w x) := by
          erw [← realToComplexCLM.integral_comp_comm hi₂]
          exact integral_congr_ae (ae_of_all _ fun x => (realToComplexCLM.map_smul _ _).symm)
        rw [e₁, e₂, ← map_neg] at h1
        ext j
        have hj := congrArg (fun z : Space3C => (z j).re) h1
        fin_cases j <;> simpa [realToComplexCLM, realToComplex, mkSpace3C] using hj
      have hwd_w_spec : HasWeakDerivPipe Lz i w (weakDerivPipe Lz i w) := by
        rw [weakDerivPipe, dite_eq_left ⟨_, hw_real_weak⟩]
        exact (⟨_, hw_real_weak⟩ : ∃ g, HasWeakDerivPipe Lz i w g).choose_spec
      have hwd_w := weak_unique hL hwd_w_spec hw_real_weak
      exact mul_le_mul_of_nonneg_left ((nonZeroAxialR_normL2_le hL hpi_mem).trans_eq (norm_congr hwd_w).symm) hc_pos.le
    have hH1_le : normH1Pipe Lz (fun x => vc x - ψC x) ≤ c * normH1Pipe Lz w := by
      unfold normH1Pipe normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hsq : normL2Pipe Lz (fun x => vc x - ψC x) ^ 2 +
          ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (fun x => vc x - ψC x)) ^ 2 ≤
          (c * Real.sqrt (normL2Pipe Lz w ^ 2 + ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i w) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
          mul_add, Finset.mul_sum]
        refine add_le_add ((pow_le_pow_left₀ ENNReal.toReal_nonneg hL2_le 2).trans_eq (mul_pow _ _ _))
          (Finset.sum_le_sum fun i _ =>
            (pow_le_pow_left₀ ENNReal.toReal_nonneg (hgrad_le i) 2).trans_eq (mul_pow _ _ _))
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hc_pos.le (Real.sqrt_nonneg _)))
    calc normH1Pipe Lz (fun x => vc x - ψC x) ≤ c * normH1Pipe Lz w := hH1_le
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hφ_close hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'
  -- Pressure `q`
  let qR : Space3 → ℝ := fun x => c * nonZeroAxialScalar Lz (P t) x
  let q : Space3 → ℂ := fun x => (qR x : ℂ)
  have hqR_cont : ContinuousOn qR closedPipe :=
    continuousOn_const.mul (hP_sm.continuousOn.sub (meanScalar_continuous Lz hP_sm.continuousOn))
  have hqR_diff : DifferentiableOn ℝ qR PipeOpen :=
    (contDiffOn_const.mul (hP_open.sub (meanScalar_smooth_open Lz hP_open))).differentiableOn (by simp)
  have hqR_per : IsAxialPeriodic Lz qR := fun x => by
    unfold qR nonZeroAxialScalar axialMeanScalar
    rw [hP_per x]
    simp [shiftZ, mkSpace3]
  have hq_weak (i : Fin 3) : HasWeakDerivPipe Lz i q
      (fun x => ((c * nonZeroAxialR Lz (grad3R (P t)) x i : ℝ) : ℂ)) := by
    let g_i : Space3 → ℝ := fun x => c * nonZeroAxialR Lz (fun y => WithLp.toLp 2 fun j =>
      fderivWithin ℝ (P t) closedPipe y (basis3 j)) x i
    have hg_cont : ContinuousOn g_i closedPipe := by
      have hgw : ContDiffOn ℝ ∞ (fun y => WithLp.toLp 2 fun j : Fin 3 =>
          fderivWithin ℝ (P t) closedPipe y (basis3 j)) closedPipe := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp_contDiffOn ?_
        exact contDiffOn_pi.mpr fun j => (hP_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      exact continuousOn_const.mul ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
        (hgw.continuousOn.sub (mean_continuous Lz hgw.continuousOn)))
    have hg_eq (x : Space3) (hx : x ∈ PipeOpen) : g_i x = c * nonZeroAxialR Lz (grad3R (P t)) x i := by
      dsimp only [g_i]
      congr 1
      have hagree : ∀ y ∈ PipeOpen, (WithLp.toLp 2 fun j : Fin 3 =>
          fderivWithin ℝ (P t) closedPipe y (basis3 j)) = grad3R (P t) y := fun y hy => by
        ext j
        change fderivWithin ℝ (P t) closedPipe y (basis3 j) = partial3 j (P t) y
        unfold partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
      exact congrArg (fun w : Space3 => w i) (complement_agree hagree hx)
    have hsc := scalar_classical hL hqR_cont hqR_diff hg_cont (i := i) (fun x hx => by
      rw [hg_eq x hx]
      have hd : DifferentiableAt ℝ (nonZeroAxialScalar Lz (P t)) x :=
        (hP_open.sub (meanScalar_smooth_open Lz hP_open)).differentiableOn (by simp) |>.differentiableAt (pipeOpen_isOpen.mem_nhds hx)
      unfold qR partial3
      rw [fderiv_const_mul hd c]
      simpa [partial3] using congrArg (c * ·) (nonZeroAxialScalar_partial hL hP_open hP_per hx i))
      (fun x _ => hqR_per x)
    refine weak_congr hsc (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
    rw [hg_eq x hx.1]
  have hqH1 : InH1Pipe Lz q := ⟨(hq_weak 0).1, fun i => ⟨_, hq_weak i⟩⟩
  have hqGrad : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz q x = realToComplex (fluctuation Lz μ t (grad3R (P t)) x) := by
    have he (i : Fin 3) := weak_unique hL (hqH1.weak i) (hq_weak i)
    filter_upwards [ae_all_iff.mpr he] with x hx
    ext i
    change weakDerivPipe Lz i q x = realToComplex (fluctuation Lz μ t (grad3R (P t)) x) i
    rw [hx i]
    fin_cases i <;> simp [realToComplex, mkSpace3C, fluctuation, PiLp.smul_apply, c]
  refine ⟨⟨hH2, hH10C, hsolC⟩, ⟨hsolC, hmeanC⟩, hwd1, hlap, q, hqH1, fun x => congrArg Complex.ofReal (hqR_per x), ?_⟩
  filter_upwards [hlap, hwd1 2, hqGrad, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hlp hdz hqg hx
  have heq := fluctuation_equation (μ := μ) hL hs ht hx.1
  dsimp only at heq
  have h1 := congrArg realToComplex heq
  rw [hlp, hdz, hqg]
  have hlift : mkSpace3C 0 0 (-2 * WfieldC vc x) = -((2 : ℝ) • realToComplexCLM (pipeLift x (v x))) := by
    ext j
    fin_cases j <;>
      simp [vc, realToComplexCLM, realToComplex, mkSpace3C, WfieldC, pipeLift, mkSpace3,
        Complex.real_smul]
    push_cast; ring
  have hconv : fluctuation Lz μ t (advect3R (u t) (u t)) x = nonZeroAxialR Lz (weightedConvection μ t (u t)) x := by
    unfold fluctuation weightedConvection nonZeroAxialR axialMeanR
    rw [smul_sub, smul_comm (Real.exp (μ * t)) Lz⁻¹, ← integral_smul]
  rw [hlift, ← hconv]
  simp only [← realToComplexCLM_apply, map_add, map_sub, map_smul] at h1 ⊢
  rw [Complex.coe_smul, Complex.coe_smul]
  -- Now pure linear algebra from h1
  change realToComplexCLM (deriv (fun s => fluctuation Lz μ s (u s) x) t) -
      ν • realToComplexCLM (lap3R v x) + poiseuilleV x • realToComplexCLM (partial3 2 v x) +
      -((2 : ℝ) • realToComplexCLM (pipeLift x (v x))) + realToComplexCLM (fluctuation Lz μ t (grad3R (P t)) x) =
    μ • realToComplexCLM (v x) - realToComplexCLM (fluctuation Lz μ t (advect3R (u t) (u t)) x)
  have h1' : realToComplexCLM (deriv (fun s => fluctuation Lz μ s (u s) x) t) -
      ν • realToComplexCLM (lap3R v x) + poiseuilleV x • realToComplexCLM (partial3 2 v x) +
      realToComplexCLM (fluctuation Lz μ t (grad3R (P t)) x) =
      μ • realToComplexCLM (v x) + (2 : ℝ) • realToComplexCLM (pipeLift x (v x)) -
      realToComplexCLM (fluctuation Lz μ t (advect3R (u t) (u t)) x) := h1
  rw [← sub_eq_zero] at h1' ⊢
  rw [← h1']
  abel

end FluctuationRegularity

end PipePoiseuille
