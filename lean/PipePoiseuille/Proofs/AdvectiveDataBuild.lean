-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.KineticDataBuild
public import PipePoiseuille.Proofs.DriftFields
public import PipePoiseuille.Proofs.FluctuationOrbit
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Direct slicewise proof of Lemma 4.4 (eliminating `AdvectiveData`)

Eliminates `AdvectiveData` from `HighInputs` by projecting `Δ w(t)` onto the topological closure
`G_sub Lz` of smooth `Lz`-periodic gradients in `Lp Space3 2 (pipeMeasure Lz)` on each time slice
`t ∈ (0, T)`. The transport-pressure pairing (`drift_pairing`) and slicewise axial Poincaré pairing
(`slice_poincare_pairing`) pass to `G_sub Lz` by continuity, yielding both full-velocity and
`(r, z)`-component `L²(0, T; L²)` bounds for `∂_t w` with no Stokes-pressure regularity axiom.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Closed gradient subspace and smooth-gradient projection -/

private lemma lp_norm_toLp_pipe {Lz : ℝ} {F : Type} [NormedAddCommGroup F] {f : Space3 → F}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    ‖hf.toLp f‖ = normL2Pipe Lz f := Lp.norm_toLp f hf

private lemma weakDerivPipe_eq_ae_any {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hL : 0 < Lz) {i : Fin 3} {u g : Space3 → F} (h : HasWeakDerivPipe Lz i u g) :
    weakDerivPipe Lz i u =ᵐ[pipeMeasure Lz] g := by
  have hex : ∃ g', HasWeakDerivPipe Lz i u g' := ⟨g, h⟩
  have hch : HasWeakDerivPipe Lz i u (weakDerivPipe Lz i u) := by
    unfold weakDerivPipe; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
  exact weak_unique hL hch h

private lemma grad3R_memLp_of_smooth {Lz : ℝ} {p : Space3 → ℝ} (hp : ContDiffOn ℝ ∞ p closedPipe) :
    MemLp (grad3R p) 2 (pipeMeasure Lz) := by
  let gp : Space3 → Space3 := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    fderivWithin ℝ p closedPipe x (basis3 i)
  have hgp_c : ContinuousOn gp closedPipe := by
    have hc (i : Fin 3) : ContinuousOn (fun x => fderivWithin ℝ p closedPipe x (basis3 i)) closedPipe :=
      ((hp.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have he : gp = fun x => ∑ i : Fin 3, fderivWithin ℝ p closedPipe x (basis3 i) • basis3 i := by
      funext x; ext j; fin_cases j <;> simp [gp, basis3, Fin.sum_univ_three]
    rw [he]
    exact continuousOn_finsetSum _ fun i _ => (hc i).smul continuousOn_const
  have hmeas : AEStronglyMeasurable gp (pipeMeasure Lz) :=
    (hgp_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
  refine ((memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hgp_c.norm.pow 2))).ae_eq ?_
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  ext i
  change fderivWithin ℝ p closedPipe x (basis3 i) = partial3 i p x
  unfold partial3
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]

/-- Submodule of smooth `Lz`-periodic pressure gradients in `PipeSlice Lz`. -/
private def smoothGradSubmodule (Lz : ℝ) : Submodule ℝ (PipeSlice Lz) where
  carrier := { g : PipeSlice Lz | ∃ p : Space3 → ℝ, ContDiffOn ℝ ∞ p closedPipe ∧
    (∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) ∧ ∀ᵐ x ∂pipeMeasure Lz, g x = grad3R p x }
  zero_mem' := by
    refine ⟨fun _ => 0, contDiffOn_const, fun _ _ => rfl, ?_⟩
    filter_upwards [Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x hx
    rw [hx]; ext i; simp [grad3R, partial3]
  add_mem' := by
    rintro a b ⟨pa, hpa, hpera, ha⟩ ⟨pb, hpb, hperb, hb⟩
    refine ⟨fun x => pa x + pb x, hpa.add hpb, fun x hx => by simp [hpera x hx, hperb x hx], ?_⟩
    filter_upwards [Lp.coeFn_add a b, ha, hb, ae_restrict_mem (fund_measurable Lz)] with x hab ha' hb' hx
    rw [hab, Pi.add_apply, ha', hb']
    ext i
    have hda : DifferentiableAt ℝ pa x :=
      ((hpa.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    have hdb : DifferentiableAt ℝ pb x :=
      ((hpb.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    change partial3 i pa x + partial3 i pb x = partial3 i (fun y => pa y + pb y) x
    unfold partial3
    rw [fderiv_fun_add hda hdb]; rfl
  smul_mem' := by
    rintro c a ⟨pa, hpa, hpera, ha⟩
    refine ⟨fun x => c * pa x, contDiffOn_const.mul hpa, fun x hx => by simp [hpera x hx], ?_⟩
    filter_upwards [Lp.coeFn_smul c a, ha, ae_restrict_mem (fund_measurable Lz)] with x hca ha' hx
    rw [hca, Pi.smul_apply, ha']
    ext i
    have hda : DifferentiableAt ℝ pa x :=
      ((hpa.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    change c * partial3 i pa x = partial3 i (fun y => c * pa y) x
    unfold partial3
    rw [fderiv_const_mul hda]; rfl

/-- Topological closure of `smoothGradSubmodule Lz` in `PipeSlice Lz`. -/
private def closedGradSubmodule (Lz : ℝ) : Submodule ℝ (PipeSlice Lz) :=
  (smoothGradSubmodule Lz).topologicalClosure

/-- Optimizing `slice_poincare_pairing` over `α > 0` gives the multiplicative Poincaré bound. -/
private lemma slice_poincare_mul {Lz : ℝ} (hL : 0 < Lz) {z : Space3 → Space3} {p : Space3 → ℝ}
    (hz : ContDiffOn ℝ ∞ z closedPipe) (hper : IsAxialPeriodic Lz z)
    (hp : ContDiffOn ℝ ∞ p closedPipe) :
    |∫ x, WfieldR (partial3 2 z) x * p x ∂pipeMeasure Lz| ≤
      Lz * Real.sqrt (∫ x, WfieldR (partial3 2 z) x ^ 2 ∂pipeMeasure Lz) *
        Real.sqrt (∫ x, ‖grad3R p x‖ ^ 2 ∂pipeMeasure Lz) := by
  set I1 := ∫ x, WfieldR (partial3 2 z) x ^ 2 ∂pipeMeasure Lz
  set I2 := ∫ x, ‖grad3R p x‖ ^ 2 ∂pipeMeasure Lz
  have hI1 : 0 ≤ I1 := integral_nonneg fun _ => sq_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => sq_nonneg _
  set LHS := |∫ x, WfieldR (partial3 2 z) x * p x ∂pipeMeasure Lz|
  have hα : ∀ α > 0, LHS ≤ (α / 2) * I1 + (Lz ^ 2 / (2 * α)) * I2 :=
    fun α hα => slice_poincare_pairing hL hα hz hper hp
  rcases hI1.eq_or_lt with h10 | h1pos
  · rw [← h10, Real.sqrt_zero, mul_zero, zero_mul]
    by_contra hgt; push Not at hgt
    have hbad := hα ((Lz ^ 2 * I2 + 1) / LHS) (div_pos (by positivity) hgt)
    rw [← h10, mul_zero, zero_add] at hbad
    have hmul : Lz ^ 2 / (2 * ((Lz ^ 2 * I2 + 1) / LHS)) * I2 =
        LHS * (Lz ^ 2 * I2) / (2 * (Lz ^ 2 * I2 + 1)) := by field_simp [hgt.ne', (show (0 : ℝ) < Lz ^ 2 * I2 + 1 by positivity).ne']
    rw [hmul, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Lz ^ 2 * I2 + 1))] at hbad
    nlinarith [mul_nonneg (sq_nonneg Lz) hI2]
  · rcases hI2.eq_or_lt with h20 | h2pos
    · rw [← h20, Real.sqrt_zero, mul_zero]
      by_contra hgt; push Not at hgt
      have hbad := hα (LHS / I1) (div_pos hgt h1pos)
      rw [← h20, mul_zero, add_zero] at hbad
      have hmul : (LHS / I1 / 2) * I1 = LHS / 2 := by field_simp [h1pos.ne']
      linarith
    · set α₀ := Lz * Real.sqrt I2 / Real.sqrt I1
      have hα₀ : 0 < α₀ := div_pos (mul_pos hL (Real.sqrt_pos.mpr h2pos)) (Real.sqrt_pos.mpr h1pos)
      have h1 := hα α₀ hα₀
      have heq : (α₀ / 2) * I1 + (Lz ^ 2 / (2 * α₀)) * I2 = Lz * Real.sqrt I1 * Real.sqrt I2 := by
        have hs1 : Real.sqrt I1 ^ 2 = I1 := Real.sq_sqrt hI1
        have hs2 : Real.sqrt I2 ^ 2 = I2 := Real.sq_sqrt hI2
        have hne1 : Real.sqrt I1 ≠ 0 := (Real.sqrt_pos.mpr h1pos).ne'
        have hne2 : Real.sqrt I2 ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
        dsimp only [α₀]
        field_simp [hL.ne', hne1, hne2]
        nlinarith [hs1, hs2]
      rwa [heq] at h1

/-! ## 2. Weak axial derivative of `compR_C (fl t)` and `compZ_C (fl t)` -/

lemma compR_R_norm_le (x v : Space3) : |compR_R (fun _ => v) x| ≤ ‖v‖ := by
  unfold compR_R WfieldR rad3 radSq3
  split_ifs with h0
  · simp
  · have hpos : 0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg v) hpos.le)
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcs : (x 0 * v 0 + x 1 * v 1) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (x 0 * v 1 - x 1 * v 0)]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (v 2)]

lemma hasWeakDerivPipe_compR_C_two {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hper : IsAxialPeriodic Lz w) :
    HasWeakDerivPipe Lz 2 (compR_C (fun x => realToComplex (w x)))
      (fun x => (compR_R (partial3 2 w) x : ℂ)) := by
  have hcomp_eq (f : Space3 → Space3) (x : Space3) :
      compR_C (fun y => realToComplex (f y)) x = (compR_R f x : ℂ) := by
    unfold compR_C compR_R WfieldC WfieldR realToComplex mkSpace3C
    split_ifs <;> simp
  have hmeas_compR {f : Space3 → Space3} (hf : AEStronglyMeasurable f (pipeMeasure Lz)) :
      AEStronglyMeasurable (fun x => (compR_R f x : ℂ)) (pipeMeasure Lz) := by
    have hrad : Measurable rad3 := by unfold rad3 radSq3; fun_prop
    have hm_pair : AEStronglyMeasurable (fun x : Space3 => (x, f x)) (pipeMeasure Lz) :=
      measurable_id.aestronglyMeasurable.prodMk hf
    have hm_W : Measurable (fun p : Space3 × Space3 => p.1 0 * p.2 0 + p.1 1 * p.2 1) := by fun_prop
    have hm_c : Measurable (fun p : Space3 × Space3 =>
        if rad3 p.1 = 0 then (0 : ℂ) else ((p.1 0 * p.2 0 + p.1 1 * p.2 1) / rad3 p.1 : ℝ)) :=
      Measurable.ite (measurableSet_eq_fun (hrad.comp measurable_fst) measurable_const) measurable_const
        (Complex.continuous_ofReal.measurable.comp (hm_W.div (hrad.comp measurable_fst)))
    exact (hm_c.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable.congr
      (ae_of_all _ fun x => by dsimp only [Function.comp_apply, compR_R, WfieldR]; split_ifs <;> simp)
  have hw_m : MemLp w 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hw.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hw.continuousOn.norm.pow 2))
  let dzw : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 2)
  have hdzw_c : ContinuousOn dzw closedPipe :=
    ((hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hdzw_ae : dzw =ᵐ[pipeMeasure Lz] partial3 2 w := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    unfold dzw partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
  have hdzw_m : MemLp (partial3 2 w) 2 (pipeMeasure Lz) :=
    ((memLp_two_iff_integrable_sq_norm
      ((hdzw_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hdzw_c.norm.pow 2))).ae_eq hdzw_ae
  have hu_m : MemLp (compR_C (fun x => realToComplex (w x))) 2 (pipeMeasure Lz) := by
    have heq : compR_C (fun x => realToComplex (w x)) = fun x => (compR_R w x : ℂ) := funext (hcomp_eq w)
    rw [heq]
    exact hw_m.mono (hmeas_compR hw_m.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact compR_R_norm_le x (w x))
  have hg_m : MemLp (fun x => (compR_R (partial3 2 w) x : ℂ)) 2 (pipeMeasure Lz) :=
    hdzw_m.mono (hmeas_compR hdzw_m.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact compR_R_norm_le x (partial3 2 w x))
  refine ⟨hu_m, hg_m, fun φ hφ => ?_⟩
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hmp := pipe_preserving Lz
  have htest_int {f : Space3 → ℂ} {g : Space3 → ℝ} (hg : Continuous g) (hf : MemLp f 2 (pipeMeasure Lz)) :
      Integrable (fun x => g x • f x) (pipeMeasure Lz) := by
    have hbd : MemLp (fun x => ‖g x‖) 2 (pipeMeasure Lz) := (pipe_continuous_l2 hg Lz).norm
    refine (hbd.integrable_mul hf.norm).mono' (hg.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by rw [norm_smul]; rfl
  have hi1 := htest_int (test_partial_continuous hφ.1.1 2) hu_m
  have hi2 := htest_int hφ.1.1.continuous hg_m
  have hsum : (∫ x, (partial3 2 φ x • compR_C (fun y => realToComplex (w y)) x +
      φ x • (compR_R (partial3 2 w) x : ℂ)) ∂pipeMeasure Lz) = 0 := by
    have hi : Integrable (fun x => partial3 2 φ x • compR_C (fun y => realToComplex (w y)) x +
        φ x • (compR_R (partial3 2 w) x : ℂ)) (pipeMeasure Lz) := hi1.add hi2
    have hcomp := (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
    rw [← hmp.integral_comp assemble.measurableEmbedding (fun x =>
      partial3 2 φ x • compR_C (fun y => realToComplex (w y)) x + φ x • (compR_R (partial3 2 w) x : ℂ))]
    change (∫ p, ((fun x => partial3 2 φ x • compR_C (fun y => realToComplex (w y)) x +
      φ x • (compR_R (partial3 2 w) x : ℂ)) ∘ assemble) p ∂_) = 0
    rw [integral_prod _ hcomp]
    apply integral_eq_zero_of_ae
    have hsplit_m : MeasurableSet splitDisk :=
      (isOpen_lt (by fun_prop : Continuous fun x : Horizontal => x 0 ^ 2 + x 1 ^ 2) continuous_const).measurableSet
    have hne0 : ∀ᵐ xh : Horizontal ∂volume.restrict splitDisk, xh ≠ 0 := by
      rw [ae_restrict_iff' hsplit_m]
      have h0 : volume ({(0 : Horizontal)} : Set Horizontal) = 0 := measure_singleton 0
      rw [ae_iff]
      refine measure_mono_null (fun xh hxh => ?_) h0
      simp only [Set.mem_setOf_eq, not_imp, not_ne_iff] at hxh
      exact hxh.2
    filter_upwards [ae_restrict_mem hsplit_m, hne0] with xh hxh hxne
    change (∫ z in Ioo 0 Lz, (partial3 2 φ (assemble (xh, z)) •
      compR_C (fun y => realToComplex (w y)) (assemble (xh, z)) +
      φ (assemble (xh, z)) • (compR_R (partial3 2 w) (assemble (xh, z)) : ℂ))) = 0
    let r : ℝ := Real.sqrt (xh 0 ^ 2 + xh 1 ^ 2)
    have hr_pos : 0 < r := by
      apply Real.sqrt_pos.mpr
      by_contra hle; push Not at hle
      have h0 : xh 0 = 0 := by nlinarith [sq_nonneg (xh 0), sq_nonneg (xh 1)]
      have h1 : xh 1 = 0 := by nlinarith [sq_nonneg (xh 0), sq_nonneg (xh 1)]
      exact hxne (by ext i; fin_cases i <;> assumption)
    let γ : ℝ → Space3 := fun s => assemble (xh, s)
    have hγ_open (s : ℝ) : γ s ∈ PipeOpen := hxh
    have hγ_rad (s : ℝ) : rad3 (γ s) = r := by
      unfold rad3 radSq3 r γ; simp [assemble_point, mkSpace3]
    have hγ_deriv (s : ℝ) : HasDerivAt γ (basis3 2) s := by
      have he : γ = fun s => xh 0 • basis3 0 + xh 1 • basis3 1 + s • basis3 2 := by
        funext z; ext i; fin_cases i <;> simp [γ, assemble_point, mkSpace3, basis3]
      rw [he]
      simpa using ((hasDerivAt_id s).smul_const (basis3 2)).const_add (xh 0 • basis3 0 + xh 1 • basis3 1)
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ_deriv s).continuousAt
    let G : ℝ → ℂ := fun s => (φ (γ s) * (WfieldR w (γ s) / r) : ℝ)
    let G' : ℝ → ℂ := fun s => partial3 2 φ (γ s) • compR_C (fun y => realToComplex (w y)) (γ s) +
      φ (γ s) • (compR_R (partial3 2 w) (γ s) : ℂ)
    have hG_deriv : ∀ z ∈ uIcc (0 : ℝ) Lz, HasDerivAt G (G' z) z := fun z _ => by
      have hφd : HasDerivAt (fun s => φ (γ s)) (partial3 2 φ (γ z)) z :=
        (hφ.1.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z (hγ_deriv z)
      have hwd : DifferentiableAt ℝ w (γ z) :=
        (hw.contDiffAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (hγ_open z)) open_sub_closed)).differentiableAt (by simp)
      have hwγ : HasDerivAt (fun s => w (γ s)) (partial3 2 w (γ z)) z :=
        hwd.hasFDerivAt.comp_hasDerivAt z (hγ_deriv z)
      have h0 : HasDerivAt (fun s => w (γ s) 0) (partial3 2 w (γ z) 0) z :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z hwγ
      have h1 : HasDerivAt (fun s => w (γ s) 1) (partial3 2 w (γ z) 1) z :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z hwγ
      have hW_d : HasDerivAt (fun s => WfieldR w (γ s)) (WfieldR (partial3 2 w) (γ z)) z := by
        have heq (s : ℝ) : WfieldR w (γ s) = xh 0 * w (γ s) 0 + xh 1 * w (γ s) 1 := by
          simp [WfieldR, γ, assemble_point, mkSpace3]
        have hcomb := (h0.const_mul (xh 0)).add (h1.const_mul (xh 1))
        refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_deriv ?_
        simp [WfieldR, γ, assemble_point, mkSpace3]
      have hprod := hφd.mul (hW_d.div_const r)
      have hC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hprod
      refine hC.congr_deriv ?_
      change ((partial3 2 φ (γ z) * (WfieldR w (γ z) / r) + φ (γ z) * (WfieldR (partial3 2 w) (γ z) / r) : ℝ) : ℂ) = G' z
      dsimp only [G']
      rw [hcomp_eq w (γ z)]
      unfold compR_R
      simp only [hγ_rad z, hr_pos.ne', ↓reduceIte]
      simp [Complex.real_smul]
    have hG'_cont : ContinuousOn G' (Icc 0 Lz) := by
      have hc1 : ContinuousOn (fun s => (partial3 2 φ (γ s) * (WfieldR w (γ s) / r) +
          φ (γ s) * (WfieldR dzw (γ s) / r) : ℝ)) (Icc 0 Lz) := by
        have hW1 : ContinuousOn (fun s => WfieldR w (γ s)) (Icc 0 Lz) := by
          have he (s : ℝ) : WfieldR w (γ s) = xh 0 * w (γ s) 0 + xh 1 * w (γ s) 1 := by
            simp [WfieldR, γ, assemble_point, mkSpace3]
          simp_rw [he]
          have hwc : ContinuousOn (fun s => w (γ s)) (Icc 0 Lz) :=
            hw.continuousOn.comp hγ_cont.continuousOn fun s _ => open_sub_closed (hγ_open s)
          exact (continuousOn_const.mul ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hwc)).add
            (continuousOn_const.mul ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hwc))
        have hW2 : ContinuousOn (fun s => WfieldR dzw (γ s)) (Icc 0 Lz) := by
          have he (s : ℝ) : WfieldR dzw (γ s) = xh 0 * dzw (γ s) 0 + xh 1 * dzw (γ s) 1 := by
            simp [WfieldR, γ, assemble_point, mkSpace3]
          simp_rw [he]
          have hdc : ContinuousOn (fun s => dzw (γ s)) (Icc 0 Lz) :=
            hdzw_c.comp hγ_cont.continuousOn fun s _ => open_sub_closed (hγ_open s)
          exact (continuousOn_const.mul ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hdc)).add
            (continuousOn_const.mul ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hdc))
        exact (((test_partial_continuous hφ.1.1 2).comp hγ_cont).continuousOn.mul (hW1.div_const r)).add
          (((hφ.1.1.continuous.comp hγ_cont).continuousOn).mul (hW2.div_const r))
      refine (Complex.continuous_ofReal.comp_continuousOn hc1).congr fun s _ => ?_
      dsimp only [G']
      rw [hcomp_eq w (γ s)]
      unfold compR_R
      simp only [hγ_rad s, hr_pos.ne', ↓reduceIte]
      have hde : dzw (γ s) = partial3 2 w (γ s) := by
        unfold dzw partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (hγ_open s)) open_sub_closed)]
      dsimp only [Function.comp_apply, WfieldR]; rw [hde]; simp [Complex.real_smul]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG'_cont.intervalIntegrable_of_Icc hL.le)]
    have hsh : γ Lz = shiftZ Lz (γ 0) := by
      ext i; fin_cases i <;> simp [γ, assemble_point, shiftZ, mkSpace3]
    have hGLz : G Lz = G 0 := by
      dsimp only [G, WfieldR]; rw [hsh, hφ.1.2, hper]; simp [shiftZ, mkSpace3]
    rw [hGLz, sub_self]
  change (∫ x, partial3 2 φ x • compR_C (fun y => realToComplex (w y)) x ∂pipeMeasure Lz) =
    -∫ x, φ x • (compR_R (partial3 2 w) x : ℂ) ∂pipeMeasure Lz
  rw [integral_add hi1 hi2] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private lemma hasWeakDerivPipe_compZ_C_two {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hper : IsAxialPeriodic Lz w) :
    HasWeakDerivPipe Lz 2 (compZ_C (fun x => realToComplex (w x)))
      (fun x => (partial3 2 w x 2 : ℂ)) := by
  let e2 : Space3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ)
  have hcl : HasWeakDerivPipe Lz 2 w (partial3 2 w) := by
    let dzw : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 2)
    have hdzw_c : ContinuousOn dzw closedPipe :=
      ((hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hge : ∀ x ∈ PipeOpen, partial3 2 w x = dzw x := fun x hx => by
      unfold dzw partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have h0 := real_vector_classical hL hw.continuousOn ((hw.mono open_sub_closed).differentiableOn (by simp))
      hdzw_c hge (fun x _ => hper x)
    have hae : dzw =ᵐ[pipeMeasure Lz] partial3 2 w := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm
    exact ⟨h0.1, h0.2.1.ae_eq hae, fun φ hφ => by
      rw [h0.2.2 φ hφ]; congr 1
      exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])⟩
  have he2_norm (v : Space3) : ‖e2 v‖ ≤ ‖v‖ := by
    change ‖((v 2 : ℝ) : ℂ)‖ ≤ ‖v‖
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le v 2
  have hu_m : MemLp (compZ_C (fun x => realToComplex (w x))) 2 (pipeMeasure Lz) := by
    have heq : compZ_C (fun x => realToComplex (w x)) = fun x => e2 (w x) := by
      funext x; simp [compZ_C, realToComplex, mkSpace3C, e2]
    rw [heq]
    exact hcl.1.mono (e2.continuous.comp_aestronglyMeasurable hcl.1.aestronglyMeasurable)
      (ae_of_all _ fun x => he2_norm (w x))
  have hg_m : MemLp (fun x => (partial3 2 w x 2 : ℂ)) 2 (pipeMeasure Lz) :=
    hcl.2.1.mono (e2.continuous.comp_aestronglyMeasurable hcl.2.1.aestronglyMeasurable)
      (ae_of_all _ fun x => he2_norm (partial3 2 w x))
  refine ⟨hu_m, hg_m, fun φ hφ => ?_⟩
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have h1 : Integrable (fun x => partial3 2 φ x • w x) (pipeMeasure Lz) := by
    have hbd := (pipe_continuous_l2 (test_partial_continuous hφ.1.1 2) Lz).norm
    refine (hbd.integrable_mul hcl.1.norm).mono'
      ((test_partial_continuous hφ.1.1 2).aestronglyMeasurable.smul hcl.1.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by rw [norm_smul]; rfl
  have h2 : Integrable (fun x => φ x • partial3 2 w x) (pipeMeasure Lz) := by
    have hbd := (pipe_continuous_l2 hφ.1.1.continuous Lz).norm
    refine (hbd.integrable_mul hcl.2.1.norm).mono'
      (hφ.1.1.continuous.aestronglyMeasurable.smul hcl.2.1.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by rw [norm_smul]; rfl
  have heq : e2 (∫ x, partial3 2 φ x • w x ∂pipeMeasure Lz) = e2 (-∫ x, φ x • partial3 2 w x ∂pipeMeasure Lz) :=
    congrArg e2 (hcl.2.2 φ hφ)
  rw [map_neg, ← e2.integral_comp_comm h1, ← e2.integral_comp_comm h2] at heq
  have hmap (v : Space3) : e2 v = ((v 2 : ℝ) : ℂ) := rfl
  have hmap_z (x : Space3) : e2 (w x) = compZ_C (fun y => realToComplex (w y)) x := by
    simp [e2, compZ_C, realToComplex, mkSpace3C]
  simp_rw [map_smul, hmap_z, hmap] at heq
  exact heq

/-! ## 3. Slicewise Lemma 4.4 bounds on `(0, T)` -/

set_option maxHeartbeats 800000 in
lemma slice_time_derivative_bounds {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let dtW : Space3 → Space3 := fun x => deriv (fun s => w s x) t
    let fl : Space3 → Space3C := fun x => realToComplex (w t x)
    let dzvrz := normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C fl)) +
      normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C fl))
    normL2Pipe Lz dtW ≤
      3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz fl + normGradL2Pipe Lz (w t) +
      2 * normL2Pipe Lz (compR_C fl) + normL2Pipe Lz (forcingField Lz μ u t) ∧
    normL2Pipe Lz (fun x => selectRZ x (dtW x)) ≤
      3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz fl + (1 + 4 * Lz) * dzvrz +
      2 * normL2Pipe Lz (compR_C fl) + 2 * normL2Pipe Lz (forcingField Lz μ u t) := by
  intro w dtW fl dzvrz
  have hu_c : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hreg := hs.2.2.2.2.2.1
  have hjoint := hs.2.2.2.2.2.2.1
  have hw_c : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hu_c
  have hw_o : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (Tube Tmax) :=
    hw_c.mono (tube_sub_closedTube Tmax)
  have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hwall : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ x, radSq3 x = 1 → w s x = 0 := fun s hsm x hx => by
    have hu₀ := (hreg s hsm.1 hsm.2).2.2.2.2
    have he (r : ℝ) : u s (mkSpace3 (x 0) (x 1) r) = 0 := hu₀ _ hx
    simp [w, fluctuation, nonZeroAxialR, axialMeanR, hu₀ x hx, he]
  have hwt_per : IsAxialPeriodic Lz (w t) := fun x => by
    unfold w fluctuation nonZeroAxialR; rw [(hreg t ht.1 ht.2).2.1 x]; rfl
  have hdiv_w (y : ℝ × Space3) (hy : y ∈ Tube Tmax) : div3R (timeSlice (fun p => w p.1 p.2) y.1) y.2 = 0 :=
    fluctuation_div hL ((hu_c.mono (tube_sub_closedTube Tmax)).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨hy.1, hx⟩)) (hreg _ hy.1.1 hy.1.2).2.1
      (fun _ hx => (hs.2.2.2.2.2.2.2 _ hy.1.1 hy.1.2 _ hx).2) μ y.1 hy.2
  have hwt_div : ∀ x ∈ PipeOpen, div3R (w t) x = 0 := fun x hx => hdiv_w (t, x) ⟨ht, hx⟩
  have hwt_dz_div : ∀ x ∈ PipeOpen, div3R (partial3 2 (w t)) x = 0 := fun x hx => by
    have he : partial3 2 (w t) =ᶠ[𝓝 x] timeSlice (tested (some Zdirection) (fun p => w p.1 p.2)) t := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      exact tube_axial hw_o (p := (t, y)) ⟨ht, hy⟩
    have hg (i : Fin 3) : (fun y => partial3 2 (w t) y i) =ᶠ[𝓝 x]
        (fun y => timeSlice (tested (some Zdirection) (fun p => w p.1 p.2)) t y i) :=
      he.mono fun y h => congrArg (fun v : Space3 => v i) h
    have hd := tested_div hw_o hdiv_w (some Zdirection) (p := (t, x)) ⟨ht, hx⟩
    unfold div3R partial3 at hd ⊢
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hd
    exact congrArg (fun d : Space3 →L[ℝ] ℝ => d (basis3 i)) ((hg i).fderiv_eq (𝕜 := ℝ))
  -- Smooth `closedPipe` representative `z` of `dtW`
  let z : Space3 → Space3 := fun x => tested (some Tdirection) (fun p => w p.1 p.2) (t, x)
  have hax_t : axialOrTemporal (some Tdirection) := by simp [axialOrTemporal, Tdirection]
  have hz_c : ContDiffOn ℝ ∞ z closedPipe :=
    ((testedWithin_smooth hw_c (some Tdirection)).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨ht, hx⟩)).congr fun x hx => tested_eq_testedWithin_closed hw_c hwall hax_t ht hx
  have hz_per : IsAxialPeriodic Lz z :=
    tested_periodic (some Tdirection) (fun s hsm y => by
      dsimp only; unfold w fluctuation nonZeroAxialR; rw [(hreg s hsm.1 hsm.2).2.1 y]; rfl) ht
  have hz_wall : ∀ x, radSq3 x = 1 → z x = 0 := fun _ hx => tested_wall hax_t hwall ht hx
  have hz_div : ∀ x ∈ PipeOpen, div3R z x = 0 := fun x hx =>
    tested_div hw_o hdiv_w (some Tdirection) (p := (t, x)) ⟨ht, hx⟩
  have hdt_ae : dtW =ᵐ[pipeMeasure Lz] z := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact (tube_rate hw_o (p := (t, x)) ⟨ht, hx.1⟩).deriv
  -- Helper for `MemLp 2` from `ContinuousOn closedPipe`
  have hmem_c {f : Space3 → Space3} (hf : ContinuousOn f closedPipe) : MemLp f 2 (pipeMeasure Lz) := by
    have hmeas : AEStronglyMeasurable f (pipeMeasure Lz) :=
      (hf.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hf.norm.pow 2))
  -- Build `PipeSlice Lz` elements for every term in the fluctuation PDE
  have hv_m : MemLp (w t) 2 (pipeMeasure Lz) := hmem_c hwt_c.continuousOn
  have hdt_m : MemLp z 2 (pipeMeasure Lz) := hmem_c hz_c.continuousOn
  let lap_f : Space3 → Space3 := fun x => lapWithin Tmax (fun p => w p.1 p.2) (t, x)
  have hlap_m : MemLp lap_f 2 (pipeMeasure Lz) :=
    hmem_c ((lapWithin_smooth hw_c).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩))
  let adv_f : Space3 → Space3 := fun x => poiseuilleV x • alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)
  have hadv_m : MemLp adv_f 2 (pipeMeasure Lz) :=
    hmem_c (((poiseuilleV_closed_smooth Tmax).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht, hx⟩)).smul ((alongWithin_smooth hw_c Zdirection).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)))
  let lift_f : Space3 → Space3 := fun x => lift3 (w t) x
  have hlift_m : MemLp lift_f 2 (pipeMeasure Lz) := hmem_c (lift_smooth hwt_c).continuousOn
  let h_f : Space3 → Space3 := fun x => forcingWithin Lz μ Tmax u (t, x)
  have hh_m : MemLp h_f 2 (pipeMeasure Lz) :=
    hmem_c ((forcingWithin_smooth hL.le hu_c).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩))
  obtain ⟨hp_sm, hp_per, hp_grad⟩ :=
    grad_fluctuation_scalar (μ := μ) (t := t) hL (hjoint.2 t ht).2.2 (hreg t ht.1 ht.2).2.2.2.1
  let p_t : Space3 → ℝ := fun x => Real.exp (μ * t) * (P t x - Lz⁻¹ * ∫ r in Ioo 0 Lz, P t (setAxial (x, r)))
  have hgp_m : MemLp (grad3R p_t) 2 (pipeMeasure Lz) := grad3R_memLp_of_smooth hp_sm
  let v_E : PipeSlice Lz := hv_m.toLp (w t)
  let dt_E : PipeSlice Lz := hdt_m.toLp z
  let lap_E : PipeSlice Lz := hlap_m.toLp lap_f
  let adv_E : PipeSlice Lz := hadv_m.toLp adv_f
  let lift_E : PipeSlice Lz := hlift_m.toLp lift_f
  let h_E : PipeSlice Lz := hh_m.toLp h_f
  let gradP_E : PipeSlice Lz := hgp_m.toLp (grad3R p_t)
  -- PDE in `PipeSlice Lz`
  have hpde_E : dt_E - ν • lap_E + adv_E + gradP_E = μ • v_E + (2 : ℝ) • lift_E + h_E := by
    apply Lp.ext
    filter_upwards [ae_restrict_mem (fund_measurable Lz),
      Lp.coeFn_add (dt_E - ν • lap_E + adv_E) gradP_E, Lp.coeFn_add (dt_E - ν • lap_E) adv_E,
      Lp.coeFn_sub dt_E (ν • lap_E), Lp.coeFn_smul ν lap_E,
      Lp.coeFn_add (μ • v_E + (2 : ℝ) • lift_E) h_E, Lp.coeFn_add (μ • v_E) ((2 : ℝ) • lift_E),
      Lp.coeFn_smul μ v_E, Lp.coeFn_smul (2 : ℝ) lift_E,
      hv_m.coeFn_toLp, hdt_m.coeFn_toLp, hlap_m.coeFn_toLp, hadv_m.coeFn_toLp,
      hlift_m.coeFn_toLp, hh_m.coeFn_toLp, hgp_m.coeFn_toLp] with x hx c1 c2 c3 c4 c5 c6 c7 c8 hv' hdt' hlap' hadv' hlift' hh' hgp'
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    dsimp only [v_E, dt_E, lap_E, adv_E, lift_E, h_E, gradP_E]
    rw [hv', hdt', hlap', hadv', hlift', hh', hgp']
    have heq := fluctuation_equation (μ := μ) hL hs ht hx.1
    dsimp only at heq
    have hz_x : z x = deriv (fun s => w s x) t := ((tube_rate hw_o (p := (t, x)) ⟨ht, hx.1⟩).deriv).symm
    have hq_x : grad3R p_t x = fluctuation Lz μ t (grad3R (P t)) x := (hp_grad x hx.1).symm
    have hl_x : lap_f x = lap3R (w t) x := lapWithin_eq hw_c ⟨ht, hx.1⟩
    have ha_x : adv_f x = poiseuilleV x • partial3 2 (w t) x := by
      dsimp only [adv_f]; rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx.1⟩, ← tube_axial hw_o (p := (t, x)) ⟨ht, hx.1⟩]
    have hf_x : h_f x = -fluctuation Lz μ t (advect3R (u t) (u t)) x := forcingWithin_eq hu_c (p := (t, x)) ⟨ht, hx.1⟩
    rw [hz_x, hq_x, hl_x, ha_x, hf_x]
    exact heq
  -- Project `lap_E` onto `G := closedGradSubmodule Lz`
  let G : Submodule ℝ (PipeSlice Lz) := closedGradSubmodule Lz
  have : CompleteSpace G := (Submodule.isClosed_topologicalClosure (smoothGradSubmodule Lz)).completeSpace_coe
  let gradPs : PipeSlice Lz := G.starProjection lap_E
  let A_E : PipeSlice Lz := -lap_E + gradPs
  let dq_E : PipeSlice Lz := gradP_E - ν • gradPs
  have hgradP_mem : gradP_E ∈ G :=
    Submodule.le_topologicalClosure _ ⟨p_t, hp_sm, hp_per, hgp_m.coeFn_toLp⟩
  have hdq_mem : dq_E ∈ G := G.sub_mem hgradP_mem (G.smul_mem ν (G.starProjection_apply_mem lap_E))
  have hA_orth : ∀ g ∈ G, inner ℝ A_E g = 0 := fun g hg => by
    have h1 : A_E = -(lap_E - gradPs) := by dsimp only [A_E]; abel
    rw [h1, inner_neg_left, Submodule.starProjection_inner_eq_zero lap_E g hg, neg_zero]
  have hA_le_lap : ‖A_E‖ ≤ ‖lap_E‖ := by
    have h1 : lap_E = (-A_E) + gradPs := by dsimp only [A_E]; abel
    have horth : inner ℝ (-A_E) gradPs = 0 := by
      rw [inner_neg_left, hA_orth gradPs (G.starProjection_apply_mem lap_E), neg_zero]
    have hpyth : ‖lap_E‖ ^ 2 = ‖A_E‖ ^ 2 + ‖gradPs‖ ^ 2 := by
      conv_lhs => rw [h1]
      rw [norm_add_sq_real, norm_neg, horth, mul_zero, add_zero]
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖gradPs‖]) (norm_nonneg lap_E)
  have hdt_orth : ∀ g ∈ G, inner ℝ dt_E g = 0 := by
    have hcl : IsClosed { g : PipeSlice Lz | inner ℝ dt_E g = 0 } :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    intro g hg
    refine hcl.closure_subset_iff.mpr ?_ hg
    rintro g ⟨q, hq_sm, hq_per, hqg⟩
    change inner ℝ dt_E g = 0
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (pressure_work_zero hL hz_c hz_per hz_wall hz_div hq_sm hq_per).2
    filter_upwards [hdt_m.coeFn_toLp, hqg] with x h1 h2
    rw [h1, h2, real_inner_comm]
  have hv_orth : ∀ g ∈ G, inner ℝ v_E g = 0 := by
    have hcl : IsClosed { g : PipeSlice Lz | inner ℝ v_E g = 0 } :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    intro g hg
    refine hcl.closure_subset_iff.mpr ?_ hg
    rintro g ⟨q, hq_sm, hq_per, hqg⟩
    change inner ℝ v_E g = 0
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (pressure_work_zero hL hwt_c hwt_per (hwall t ht) hwt_div hq_sm hq_per).2
    filter_upwards [hv_m.coeFn_toLp, hqg] with x h1 h2
    rw [h1, h2, real_inner_comm]
  -- Algebraic decomposition: `dt_E = -ν • A_E + μ • v_E + ((-adv_E + 2 • lift_E + h_E) - dq_E)`
  have hproj_eq : dt_E = -ν • A_E + μ • v_E + ((-adv_E + (2 : ℝ) • lift_E + h_E) - dq_E) := by
    have h1 : gradP_E = dq_E + ν • (A_E + lap_E) := by dsimp only [dq_E, A_E]; module
    rw [h1] at hpde_E
    have h2 := sub_eq_iff_eq_add.mp (eq_sub_of_add_eq (eq_sub_of_add_eq hpde_E))
    rw [h2]; module
  have hhelm : inner ℝ ((-adv_E + (2 : ℝ) • lift_E + h_E) - dq_E) dq_E = 0 := by
    have heq : (-adv_E + (2 : ℝ) • lift_E + h_E) - dq_E = dt_E + ν • A_E - μ • v_E := by
      rw [hproj_eq]; module
    rw [heq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hdt_orth dq_E hdq_mem, hA_orth dq_E hdq_mem, hv_orth dq_E hdq_mem]
    ring
  -- Bound `‖lap_E‖ ≤ 3 * normH2Pipe Lz (w t)`
  have hlap_le_H2 : ‖lap_E‖ ≤ 3 * normH2Pipe Lz (w t) := by
    have hdwii_mem (i : Fin 3) :
        HasWeakDerivPipe Lz i (weakDerivPipe Lz i (w t)) (partial3 i (partial3 i (w t))) := by
      let dwi : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 i)
      have hdwi_c : ContDiffOn ℝ ∞ dwi closedPipe :=
        (hwt_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hdwi_eq : ∀ x ∈ PipeOpen, partial3 i (w t) x = dwi x := fun x hx => by
        unfold dwi partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hdwi_ae : weakDerivPipe Lz i (w t) =ᵐ[pipeMeasure Lz] dwi :=
        real_weakDerivPipe_eq_ae hL (real_vector_classical hL hwt_c.continuousOn
          ((hwt_c.mono open_sub_closed).differentiableOn (by simp)) hdwi_c.continuousOn hdwi_eq (fun x _ => hwt_per x))
      have hdwi_per : ∀ x ∈ PipeOpen, dwi (shiftZ Lz x) = dwi x := fun x hx => by
        rw [← hdwi_eq (shiftZ Lz x) hx, ← hdwi_eq x hx]
        exact partial3_periodic hwt_per i x
      let dwii : Space3 → Space3 := fun x => fderivWithin ℝ dwi closedPipe x (basis3 i)
      have hdwii_c : ContDiffOn ℝ ∞ dwii closedPipe :=
        (hdwi_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hdwii_eq : ∀ x ∈ PipeOpen, partial3 i dwi x = dwii x := fun x hx => by
        unfold dwii partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl2 := real_vector_classical hL hdwi_c.continuousOn
        ((hdwi_c.mono open_sub_closed).differentiableOn (by simp)) hdwii_c.continuousOn hdwii_eq hdwi_per
      have hae_ii : dwii =ᵐ[pipeMeasure Lz] partial3 i (partial3 i (w t)) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        rw [← hdwii_eq x hx.1]
        have hev : dwi =ᶠ[𝓝 x] partial3 i (w t) := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using (hdwi_eq y hy).symm
        change fderiv ℝ dwi x (basis3 i) = fderiv ℝ (partial3 i (w t)) x (basis3 i)
        rw [hev.fderiv_eq (𝕜 := ℝ)]
      refine ⟨hcl2.1.ae_eq hdwi_ae.symm, hcl2.2.1.ae_eq hae_ii, fun φ hφ => ?_⟩
      calc (∫ x in PipeFund Lz, partial3 i φ x • weakDerivPipe Lz i (w t) x)
          = ∫ x in PipeFund Lz, partial3 i φ x • dwi x :=
            integral_congr_ae (hdwi_ae.mono fun x hx => by dsimp only; rw [hx])
        _ = -∫ x in PipeFund Lz, φ x • dwii x := hcl2.2.2 φ hφ
        _ = -∫ x in PipeFund Lz, φ x • partial3 i (partial3 i (w t)) x :=
            congrArg Neg.neg (integral_congr_ae (hae_ii.mono fun x hx => by dsimp only; rw [hx]))
    have hlap_eq_sum : lap_E = ∑ i : Fin 3, (hdwii_mem i).2.1.toLp (partial3 i (partial3 i (w t))) := by
      apply Lp.ext
      simp only [Fin.sum_univ_three]
      filter_upwards [ae_restrict_mem (fund_measurable Lz), hlap_m.coeFn_toLp,
        Lp.coeFn_add (((hdwii_mem 0).2.1.toLp _) + ((hdwii_mem 1).2.1.toLp _)) ((hdwii_mem 2).2.1.toLp _),
        Lp.coeFn_add ((hdwii_mem 0).2.1.toLp _) ((hdwii_mem 1).2.1.toLp _),
        (hdwii_mem 0).2.1.coeFn_toLp, (hdwii_mem 1).2.1.coeFn_toLp, (hdwii_mem 2).2.1.coeFn_toLp] with
        x hx hl' a1 a2 h0 h1 h2
      rw [hl', a1, Pi.add_apply, a2, Pi.add_apply, h0, h1, h2]
      dsimp only [lap_f]
      rw [lapWithin_eq hw_c (p := (t, x)) ⟨ht, hx.1⟩]
      have hvec := lap_vector ((hwt_c.mono open_sub_closed).differentiableOn (by simp))
        (fun i => (partial3_smooth (hwt_c.mono open_sub_closed) i).differentiableOn (by simp)) hx.1
      rw [Fin.sum_univ_three] at hvec
      exact hvec
    rw [hlap_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm (i : Fin 3) : ‖(hdwii_mem i).2.1.toLp (partial3 i (partial3 i (w t)))‖ ≤ normH2Pipe Lz (w t) := by
      rw [lp_norm_toLp_pipe (hdwii_mem i).2.1, ← normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (hdwii_mem i))]
      have h1 : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz i (w t))) ≤ normHessL2Pipe Lz (w t) := by
        apply Real.le_sqrt_of_sq_le
        refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b : Fin 3,
          normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (w t))) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        exact Finset.single_le_sum (f := fun b => normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz b (w t))) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact h1.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
    calc ∑ i : Fin 3, ‖(hdwii_mem i).2.1.toLp (partial3 i (partial3 i (w t)))‖
        ≤ ∑ _i : Fin 3, normH2Pipe Lz (w t) := Finset.sum_le_sum fun i _ => hterm i
      _ = 3 * normH2Pipe Lz (w t) := by simp
  -- Bound the individual RHS norms: `v_E`, `adv_E`, `lift_E`, `h_E`
  have hv_norm : ‖v_E‖ = normL2Pipe Lz fl := by
    rw [lp_norm_toLp_pipe hv_m, real_to_complex_normL2 hv_m]
  have hadv_norm : ‖adv_E‖ ≤ normGradL2Pipe Lz (w t) := by
    have hdz_m : MemLp (fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)) 2 (pipeMeasure Lz) :=
      hmem_c ((alongWithin_smooth hw_c Zdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hx => ⟨ht, hx⟩))
    have hle1 : ‖adv_E‖ ≤ normL2Pipe Lz (fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)) := by
      have h1 := Lp.norm_le_norm_of_ae_le (f := adv_E) (g := hdz_m.toLp _) (by
        filter_upwards [hadv_m.coeFn_toLp, hdz_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
        rw [a, b]; dsimp only [adv_f]
        rw [norm_smul, Real.norm_eq_abs]
        have hV : |poiseuilleV x| ≤ 1 := by
          unfold poiseuilleV radSq3; have h1 : x 0 ^ 2 + x 1 ^ 2 < 1 := hx.1
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        exact mul_le_of_le_one_left (norm_nonneg _) hV)
      rwa [Lp.norm_toLp _ hdz_m] at h1
    have hcl := real_vector_classical (g := fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x))
      hL hwt_c.continuousOn ((hwt_c.mono open_sub_closed).differentiableOn (by simp))
      ((alongWithin_smooth hw_c Zdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩))
      (fun x hx => (tube_axial hw_o (p := (t, x)) ⟨ht, hx⟩).trans (alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩).symm)
      (fun x _ => hwt_per x)
    refine hle1.trans ?_
    rw [← normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl)]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i (w t)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))
  have hlift_norm : ‖lift_E‖ ≤ normL2Pipe Lz (compR_C fl) := by
    have hcr_m : MemLp (compR_C fl) 2 (pipeMeasure Lz) := (hasWeakDerivPipe_compR_C_two hL hwt_c hwt_per).1
    have h1 := Lp.norm_le_norm_of_ae_le (f := lift_E) (g := hcr_m.toLp (compR_C fl)) (by
      filter_upwards [hlift_m.coeFn_toLp, hcr_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
      rw [a, b]; dsimp only [lift_f, lift3]
      have hnl : ‖mkSpace3 0 0 (WfieldR (w t) x)‖ = |WfieldR (w t) x| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        change Real.sqrt (‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖WfieldR (w t) x‖ ^ 2) = _
        simp [Real.sqrt_sq_eq_abs]
      rw [hnl]
      have hrc : ‖compR_C fl x‖ = |compR_R (w t) x| := by
        have heq : compR_C fl x = (compR_R (w t) x : ℂ) := by
          unfold compR_C compR_R WfieldC WfieldR fl realToComplex mkSpace3C
          split_ifs <;> simp
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
      rw [hrc]
      unfold compR_R
      split_ifs with h0
      · have hx0 : x 0 = 0 ∧ x 1 = 0 := by
          unfold rad3 radSq3 at h0
          have hsq0 : x 0 ^ 2 + x 1 ^ 2 = 0 := by
            have := Real.sqrt_eq_zero (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2) |>.mp h0; exact this
          exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
        simp [WfieldR, hx0.1, hx0.2]
      · have hr_pos : 0 < rad3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        have hr_le : rad3 x ≤ 1 := Real.sqrt_le_one.mpr hx.1.le
        rw [abs_div, abs_of_pos hr_pos, le_div_iff₀ hr_pos]
        exact mul_le_of_le_one_right (abs_nonneg _) hr_le)
    rwa [Lp.norm_toLp _ hcr_m] at h1
  have hh_norm : ‖h_E‖ = normL2Pipe Lz (forcingField Lz μ u t) := by
    rw [lp_norm_toLp_pipe hh_m]
    have h1 : h_f =ᵐ[pipeMeasure Lz] fun x => (-1 : ℝ) • forcingField Lz μ u t x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      dsimp only [h_f]
      rw [forcingWithin_eq hu_c (p := (t, x)) ⟨ht, hx.1⟩, neg_one_smul]
      have heq : nonZeroAxialR Lz (weightedConvection μ t (u t)) x = fluctuation Lz μ t (advect3R (u t) (u t)) x := by
        unfold nonZeroAxialR weightedConvection fluctuation axialMeanR
        rw [integral_smul, smul_comm, ← smul_sub]; rfl
      exact congrArg Neg.neg heq.symm
    rw [normL2Pipe_congr_ae h1, normL2Pipe_smul, abs_neg, abs_one, one_mul]
  have hdt_norm_eq : normL2Pipe Lz dtW = ‖dt_E‖ := by
    rw [lp_norm_toLp_pipe hdt_m, normL2Pipe_congr_ae hdt_ae]
  -- Linear part bound: `‖-ν • A_E + μ • v_E‖ ≤ 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz fl`
  have hlin_le : ‖-ν • A_E + μ • v_E‖ ≤ 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz fl := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hν, abs_of_nonneg hμ, hv_norm]
    exact add_le_add (by nlinarith [hA_le_lap, hlap_le_H2]) le_rfl
  -- Part 1: full `dtW` bound via `hhelm` (`‖x - y‖ ≤ ‖x‖`)
  have hpart1 : normL2Pipe Lz dtW ≤
      3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz fl + normGradL2Pipe Lz (w t) +
      2 * normL2Pipe Lz (compR_C fl) + normL2Pipe Lz (forcingField Lz μ u t) := by
    rw [hdt_norm_eq, hproj_eq]
    have hproj_le : ‖(-adv_E + (2 : ℝ) • lift_E + h_E) - dq_E‖ ≤ ‖-adv_E + (2 : ℝ) • lift_E + h_E‖ := by
      have hs' : ‖(-adv_E + (2 : ℝ) • lift_E + h_E) - dq_E‖ ^ 2 =
          inner ℝ ((-adv_E + (2 : ℝ) • lift_E + h_E) - dq_E) (-adv_E + (2 : ℝ) • lift_E + h_E) := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_right, hhelm, sub_zero]
      rcases (norm_nonneg ((-adv_E + (2 : ℝ) • lift_E + h_E) - dq_E)).eq_or_lt with h0 | hpos
      · exact h0.ge.trans (norm_nonneg _)
      · exact le_of_mul_le_mul_left (by rw [← sq, hs']; exact real_inner_le_norm _ _) hpos
    have htri : ‖-adv_E + (2 : ℝ) • lift_E + h_E‖ ≤ ‖adv_E‖ + 2 * ‖lift_E‖ + ‖h_E‖ := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := (norm_add_le _ _).trans (add_le_add hlin_le (hproj_le.trans htri))
    linarith [h1, hadv_norm, hlift_norm, hh_norm]
  -- Part 2: advective pressure bound `‖dq_E‖ ≤ 4 * Lz * dzvrz + ‖h_E‖` and `selectRZ` bound
  have hwdR := weakDerivPipe_eq_ae_any hL (hasWeakDerivPipe_compR_C_two hL hwt_c hwt_per)
  have hwdZ := weakDerivPipe_eq_ae_any hL (hasWeakDerivPipe_compZ_C_two hL hwt_c hwt_per)
  have hN_le : Real.sqrt (∫ x, WfieldR (partial3 2 (w t)) x ^ 2 ∂pipeMeasure Lz) ≤ dzvrz := by
    have hcr2_m : MemLp (fun x => (compR_R (partial3 2 (w t)) x : ℂ)) 2 (pipeMeasure Lz) :=
      (hasWeakDerivPipe_compR_C_two hL hwt_c hwt_per).2.1
    have hW_m : MemLp (WfieldR (partial3 2 (w t))) 2 (pipeMeasure Lz) := by
      have hmeas : AEStronglyMeasurable (WfieldR (partial3 2 (w t))) (pipeMeasure Lz) := by
        let dzw : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)
        have hdzw_c : ContinuousOn dzw closedPipe :=
          ((hwt_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have hW_c : ContinuousOn (WfieldR dzw) closedPipe :=
          (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn).mul
            ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hdzw_c)).add
            (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn).mul
            ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hdzw_c))
        refine ((hW_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)).congr ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        unfold WfieldR dzw partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
      refine hcr2_m.mono hmeas ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
      unfold compR_R
      split_ifs with h0
      · have hx0 : x 0 = 0 ∧ x 1 = 0 := by
          unfold rad3 radSq3 at h0
          have hsq0 : x 0 ^ 2 + x 1 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp h0
          exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
        simp [WfieldR, hx0.1, hx0.2]
      · have hr_pos : 0 < rad3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        have hr_le : rad3 x ≤ 1 := Real.sqrt_le_one.mpr hx.1.le
        rw [abs_div, abs_of_pos hr_pos, le_div_iff₀ hr_pos]
        exact mul_le_of_le_one_right (abs_nonneg _) hr_le
    have hsq_W : Real.sqrt (∫ x, WfieldR (partial3 2 (w t)) x ^ 2 ∂pipeMeasure Lz) = normL2Pipe Lz (WfieldR (partial3 2 (w t))) := by
      have hnn : 0 ≤ normL2Pipe Lz (WfieldR (partial3 2 (w t))) := ENNReal.toReal_nonneg
      rw [← Real.sqrt_sq hnn, normL2Pipe_sq_eq_integral hW_m]
      congr 1; apply integral_congr_ae; exact ae_of_all _ fun x => by dsimp only; rw [Real.norm_eq_abs, sq_abs]
    rw [hsq_W]
    have hle_R : normL2Pipe Lz (WfieldR (partial3 2 (w t))) ≤ normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C fl)) := by
      rw [normL2Pipe_congr_ae hwdR]
      have h1 := Lp.norm_le_norm_of_ae_le (f := hW_m.toLp _) (g := hcr2_m.toLp _) (by
        filter_upwards [hW_m.coeFn_toLp, hcr2_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
        rw [a, b, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
        unfold compR_R
        split_ifs with h0
        · have hx0 : x 0 = 0 ∧ x 1 = 0 := by
            unfold rad3 radSq3 at h0
            have hsq0 : x 0 ^ 2 + x 1 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp h0
            exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
          simp [WfieldR, hx0.1, hx0.2]
        · have hr_pos : 0 < rad3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          have hr_le : rad3 x ≤ 1 := Real.sqrt_le_one.mpr hx.1.le
          rw [abs_div, abs_of_pos hr_pos, le_div_iff₀ hr_pos]
          exact mul_le_of_le_one_right (abs_nonneg _) hr_le)
      rwa [Lp.norm_toLp _ hW_m, Lp.norm_toLp _ hcr2_m] at h1
    exact hle_R.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  -- Closure bound on `inner ℝ (-adv_E + 2 • lift_E) g` for all `g ∈ G`
  have hdrift_G : ∀ g ∈ G, |inner ℝ (-adv_E + (2 : ℝ) • lift_E) g| ≤ 4 * Lz * dzvrz * ‖g‖ := by
    have hcl : IsClosed { g : PipeSlice Lz | |inner ℝ (-adv_E + (2 : ℝ) • lift_E) g| ≤ 4 * Lz * dzvrz * ‖g‖ } :=
      isClosed_le (continuous_abs.comp (continuous_const.inner continuous_id)) (continuous_const.mul continuous_norm)
    intro g hg
    refine hcl.closure_subset_iff.mpr ?_ hg
    rintro g ⟨q, hq_sm, hq_per, hqg⟩
    have hpair : inner ℝ (-adv_E + (2 : ℝ) • lift_E) g =
        -4 * ∫ x, WfieldR (partial3 2 (w t)) x * q x ∂pipeMeasure Lz := by
      have h0 := drift_pairing hL hwt_c hq_sm hwt_per hq_per (hwall t ht) hwt_dz_div
      have hi_1 : Integrable (fun x => inner ℝ (drift (w t) x) (grad3R q x)) (pipeMeasure Lz) := by
        have h1 := L2.integrable_inner (𝕜 := ℝ) (-adv_E + (2 : ℝ) • lift_E) g
        refine h1.congr ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz),
          Lp.coeFn_add (-adv_E) ((2 : ℝ) • lift_E), Lp.coeFn_neg adv_E, Lp.coeFn_smul (2 : ℝ) lift_E,
          hadv_m.coeFn_toLp, hlift_m.coeFn_toLp, hqg] with x hx c1 c2 c3 ha' hl' hg'
        rw [c1, Pi.add_apply, c2, Pi.neg_apply, c3, Pi.smul_apply, ha', hl', hg']
        have hax : adv_f x = shear (w t) x := by
          dsimp only [adv_f, shear]
          rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx.1⟩, ← tube_axial hw_o (p := (t, x)) ⟨ht, hx.1⟩]
        rw [hax]; rfl
      have hi_2 : Integrable (fun x => 4 * (WfieldR (partial3 2 (w t)) x * q x)) (pipeMeasure Lz) := by
        let dzw : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)
        have hdzw_c : ContinuousOn dzw closedPipe :=
          ((hwt_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have hW_c : ContinuousOn (WfieldR dzw) closedPipe :=
          (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn).mul
            ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hdzw_c)).add
            (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn).mul
            ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hdzw_c))
        refine (continuous_pipe_integrable ((hW_c.mul hq_sm.continuousOn).const_mul 4)).congr ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        dsimp only [Pi.mul_apply]; unfold WfieldR dzw partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
      rw [integral_add hi_1 hi_2, integral_const_mul] at h0
      rw [L2.inner_def]
      have hlhs : (∫ x, inner ℝ ((-adv_E + (2 : ℝ) • lift_E) x) (g x) ∂pipeMeasure Lz) =
          ∫ x, inner ℝ (drift (w t) x) (grad3R q x) ∂pipeMeasure Lz := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (fund_measurable Lz),
          Lp.coeFn_add (-adv_E) ((2 : ℝ) • lift_E), Lp.coeFn_neg adv_E, Lp.coeFn_smul (2 : ℝ) lift_E,
          hadv_m.coeFn_toLp, hlift_m.coeFn_toLp, hqg] with x hx c1 c2 c3 ha' hl' hg'
        rw [c1, Pi.add_apply, c2, Pi.neg_apply, c3, Pi.smul_apply, ha', hl', hg']
        have hax : adv_f x = shear (w t) x := by
          dsimp only [adv_f, shear]
          rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx.1⟩, ← tube_axial hw_o (p := (t, x)) ⟨ht, hx.1⟩]
        rw [hax]; rfl
      rw [hlhs]; linarith
    have hg_sq : Real.sqrt (∫ x, ‖grad3R q x‖ ^ 2 ∂pipeMeasure Lz) = ‖g‖ := by
      have h1 : ‖g‖ ^ 2 = ∫ x, ‖grad3R q x‖ ^ 2 ∂pipeMeasure Lz := by
        rw [← real_inner_self_eq_norm_sq (x := g), L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hqg] with x hx; rw [real_inner_self_eq_norm_sq, hx]
      rw [← h1, Real.sqrt_sq (norm_nonneg g)]
    change |inner ℝ (-adv_E + (2 : ℝ) • lift_E) g| ≤ 4 * Lz * dzvrz * ‖g‖
    rw [hpair, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hpo := slice_poincare_mul hL hwt_c hwt_per hq_sm
    rw [hg_sq] at hpo
    calc 4 * |∫ x, WfieldR (partial3 2 (w t)) x * q x ∂pipeMeasure Lz|
        ≤ 4 * (Lz * Real.sqrt (∫ x, WfieldR (partial3 2 (w t)) x ^ 2 ∂pipeMeasure Lz) * ‖g‖) :=
          mul_le_mul_of_nonneg_left hpo (by norm_num)
      _ ≤ 4 * (Lz * dzvrz * ‖g‖) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN_le hL.le) (norm_nonneg g)) (by norm_num)
      _ = 4 * Lz * dzvrz * ‖g‖ := by ring
  have hdq_le : ‖dq_E‖ ≤ 4 * Lz * dzvrz + ‖h_E‖ := by
    have hid : ‖dq_E‖ ^ 2 = inner ℝ (-adv_E + (2 : ℝ) • lift_E) dq_E + inner ℝ h_E dq_E := by
      have h1 := hhelm
      rw [inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq] at h1
      linarith
    rcases (norm_nonneg dq_E).eq_or_lt with h0 | hpos
    · rw [← h0]; have : 0 ≤ dzvrz := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg; positivity
    · apply le_of_mul_le_mul_right _ hpos
      have h1 := (le_abs_self _).trans (hdrift_G dq_E hdq_mem)
      have h2 := real_inner_le_norm h_E dq_E
      nlinarith
  -- Apply `selectRZ` to `hproj_eq`
  have hsel_m : Measurable (fun p : Space3 × Space3 => selectRZ p.1 p.2) := by
    have he : (fun p : Space3 × Space3 => selectRZ p.1 p.2) =
        fun p => compR_R (fun _ => p.2) p.1 • basis3 0 + p.2 2 • basis3 2 := by
      funext p; ext i; fin_cases i <;> simp [selectRZ, mkSpace3, basis3]
    rw [he]
    have hrad : Measurable (fun p : Space3 × Space3 => rad3 p.1) := by unfold rad3 radSq3; fun_prop
    have hW : Measurable (fun p : Space3 × Space3 => WfieldR (fun _ => p.2) p.1) := by unfold WfieldR; fun_prop
    have hcompR : Measurable (fun p : Space3 × Space3 => compR_R (fun _ => p.2) p.1) := by
      unfold compR_R
      exact Measurable.ite (measurableSet_eq_fun hrad measurable_const) measurable_const (hW.div hrad)
    exact (hcompR.smul measurable_const).add ((by fun_prop : Measurable (fun p : Space3 × Space3 => p.2 2)).smul measurable_const)
  have hsel_mem (v : PipeSlice Lz) : MemLp (fun x => selectRZ x (v x)) 2 (pipeMeasure Lz) :=
    (Lp.memLp v).mono ((hsel_m.comp_aemeasurable (measurable_id.aemeasurable.prodMk (Lp.aestronglyMeasurable v).aemeasurable)).aestronglyMeasurable)
      (ae_of_all _ fun x => selectRZ_norm x (v x))
  let S (v : PipeSlice Lz) : PipeSlice Lz := (hsel_mem v).toLp (fun x => selectRZ x (v x))
  have hS_norm (v : PipeSlice Lz) : ‖S v‖ ≤ ‖v‖ :=
    Lp.norm_le_norm_of_ae_le (by
      filter_upwards [(hsel_mem v).coeFn_toLp] with x hx
      rw [hx]; exact selectRZ_norm x (v x))
  have hS_add (a b : PipeSlice Lz) : S (a + b) = S a + S b := by
    apply Lp.ext
    filter_upwards [(hsel_mem (a + b)).coeFn_toLp, Lp.coeFn_add (S a) (S b),
      (hsel_mem a).coeFn_toLp, (hsel_mem b).coeFn_toLp, Lp.coeFn_add a b] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
    ext i; fin_cases i <;> simp [selectRZ, mkSpace3, compR_R, WfieldR] <;> split_ifs <;> ring
  have hS_sub (a b : PipeSlice Lz) : S (a - b) = S a - S b := by
    apply Lp.ext
    filter_upwards [(hsel_mem (a - b)).coeFn_toLp, Lp.coeFn_sub (S a) (S b),
      (hsel_mem a).coeFn_toLp, (hsel_mem b).coeFn_toLp, Lp.coeFn_sub a b] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, h4, h5, Pi.sub_apply]
    ext i; fin_cases i <;> simp [selectRZ, mkSpace3, compR_R, WfieldR] <;> split_ifs <;> ring
  have hS_neg (a : PipeSlice Lz) : S (-a) = -S a := by
    apply Lp.ext
    filter_upwards [(hsel_mem (-a)).coeFn_toLp, Lp.coeFn_neg (S a),
      (hsel_mem a).coeFn_toLp, Lp.coeFn_neg a] with x h1 h2 h3 h4
    rw [h1, h2, Pi.neg_apply, h3, h4, Pi.neg_apply]
    ext i; fin_cases i <;> simp [selectRZ, mkSpace3, compR_R, WfieldR] <;> split_ifs <;> ring
  have hS_smul (c : ℝ) (a : PipeSlice Lz) : S (c • a) = c • S a := by
    apply Lp.ext
    filter_upwards [(hsel_mem (c • a)).coeFn_toLp, Lp.coeFn_smul c (S a),
      (hsel_mem a).coeFn_toLp, Lp.coeFn_smul c a] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
    ext i; fin_cases i <;> simp [selectRZ, mkSpace3, compR_R, WfieldR] <;> split_ifs <;> ring
  have hS_adv_le : ‖S adv_E‖ ≤ dzvrz := by
    have hcr2_m := (hasWeakDerivPipe_compR_C_two hL hwt_c hwt_per).2.1
    have hcz2_m := (hasWeakDerivPipe_compZ_C_two hL hwt_c hwt_per).2.1
    let rLp := hcr2_m.toLp (fun x => (compR_R (partial3 2 (w t)) x : ℂ))
    let zLp := hcz2_m.toLp (fun x => (partial3 2 (w t) x 2 : ℂ))
    have hsum_le : ‖S adv_E‖ ≤ ‖rLp‖ + ‖zLp‖ := by
      have h1 : ‖S adv_E‖ ≤ normL2Pipe Lz (fun x => ‖rLp x‖ + ‖zLp x‖) := by
        have hrz_m : MemLp (fun x => ‖rLp x‖ + ‖zLp x‖) 2 (pipeMeasure Lz) :=
          (Lp.memLp rLp).norm.add (Lp.memLp zLp).norm
        have hle := Lp.norm_le_norm_of_ae_le (f := S adv_E) (g := hrz_m.toLp _) (by
          filter_upwards [(hsel_mem adv_E).coeFn_toLp, hrz_m.coeFn_toLp, hadv_m.coeFn_toLp,
            hcr2_m.coeFn_toLp, hcz2_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x h1 h2 ha hr hz' hx
          rw [h1, h2, ha, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hr, hz']
          have hax : adv_f x = poiseuilleV x • partial3 2 (w t) x := by
            dsimp only [adv_f]
            rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx.1⟩, ← tube_axial hw_o (p := (t, x)) ⟨ht, hx.1⟩]
          rw [hax]
          have hV : |poiseuilleV x| ≤ 1 := by
            unfold poiseuilleV radSq3; have h1' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx.1
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          have hns : ‖selectRZ x (poiseuilleV x • partial3 2 (w t) x)‖ =
              |poiseuilleV x| * Real.sqrt (compR_R (partial3 2 (w t)) x ^ 2 + (partial3 2 (w t) x 2) ^ 2) := by
            have hlin : selectRZ x (poiseuilleV x • partial3 2 (w t) x) =
                poiseuilleV x • selectRZ x (partial3 2 (w t) x) := by
              ext i; fin_cases i <;> simp [selectRZ, mkSpace3, compR_R, WfieldR] <;> split_ifs <;> ring
            rw [hlin, norm_smul, Real.norm_eq_abs]
            congr 1
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
            change Real.sqrt (‖compR_R (partial3 2 (w t)) x‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖partial3 2 (w t) x 2‖ ^ 2) = _
            simp [Real.norm_eq_abs, sq_abs]
          rw [hns, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have hsq : Real.sqrt (compR_R (partial3 2 (w t)) x ^ 2 + (partial3 2 (w t) x 2) ^ 2) ≤
              |compR_R (partial3 2 (w t)) x| + |partial3 2 (w t) x 2| := by
            apply Real.sqrt_le_iff.mpr
            refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
            rw [add_sq, sq_abs, sq_abs]
            nlinarith [mul_nonneg (abs_nonneg (compR_R (partial3 2 (w t)) x)) (abs_nonneg (partial3 2 (w t) x 2))]
          exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hV).trans hsq)
        rwa [Lp.norm_toLp _ hrz_m] at hle
      refine h1.trans ?_
      have h2 := norm_add_le ((Lp.memLp rLp).norm.toLp _) ((Lp.memLp zLp).norm.toLp _)
      have h3 : ‖(Lp.memLp rLp).norm.toLp _ + (Lp.memLp zLp).norm.toLp _‖ = normL2Pipe Lz (fun x => ‖rLp x‖ + ‖zLp x‖) := by
        rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
        apply eLpNorm_congr_ae
        filter_upwards [Lp.coeFn_add ((Lp.memLp rLp).norm.toLp _) ((Lp.memLp zLp).norm.toLp _),
          (Lp.memLp rLp).norm.coeFn_toLp, (Lp.memLp zLp).norm.coeFn_toLp] with x a b c
        simp only [a, b, c, Pi.add_apply]
      rw [h3, Lp.norm_toLp _ (Lp.memLp rLp).norm, Lp.norm_toLp _ (Lp.memLp zLp).norm] at h2
      have hrn : (eLpNorm (fun x => ‖rLp x‖) 2 (pipeMeasure Lz)).toReal = ‖rLp‖ := by
        rw [Lp.norm_def]; congr 1; exact eLpNorm_norm _ (Lp.aestronglyMeasurable rLp)
      have hzn : (eLpNorm (fun x => ‖zLp x‖) 2 (pipeMeasure Lz)).toReal = ‖zLp‖ := by
        rw [Lp.norm_def]; congr 1; exact eLpNorm_norm _ (Lp.aestronglyMeasurable zLp)
      linarith
    rw [lp_norm_toLp_pipe hcr2_m, lp_norm_toLp_pipe hcz2_m, ← normL2Pipe_congr_ae hwdR, ← normL2Pipe_congr_ae hwdZ] at hsum_le
    exact hsum_le
  have hS_dt_eq : normL2Pipe Lz (fun x => selectRZ x (dtW x)) = ‖S dt_E‖ := by
    rw [lp_norm_toLp_pipe (hsel_mem dt_E)]
    apply normL2Pipe_congr_ae
    filter_upwards [hdt_ae, hdt_m.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hpart2 : normL2Pipe Lz (fun x => selectRZ x (dtW x)) ≤
      3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz fl + (1 + 4 * Lz) * dzvrz +
      2 * normL2Pipe Lz (compR_C fl) + 2 * normL2Pipe Lz (forcingField Lz μ u t) := by
    have hS_rhs : S ((-adv_E + (2 : ℝ) • lift_E + h_E) - dq_E) =
        -S adv_E + (2 : ℝ) • S lift_E + S h_E - S dq_E := by
      rw [hS_sub, hS_add, hS_add, hS_neg, hS_smul]
    rw [hS_dt_eq, hproj_eq, hS_add, hS_rhs]
    have n1 : ‖S (-ν • A_E + μ • v_E)‖ ≤ ‖-ν • A_E + μ • v_E‖ := hS_norm _
    have n2 : ‖-S adv_E‖ ≤ dzvrz := by rw [norm_neg]; exact hS_adv_le
    have n3 : ‖(2 : ℝ) • S lift_E‖ ≤ 2 * ‖lift_E‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hS_norm _) (by norm_num)
    have n4 : ‖S h_E‖ ≤ ‖h_E‖ := hS_norm _
    have n5 : ‖S dq_E‖ ≤ ‖dq_E‖ := hS_norm _
    have h1 := (norm_add_le (S (-ν • A_E + μ • v_E)) _).trans (add_le_add n1
      ((norm_sub_le _ (S dq_E)).trans (add_le_add
        ((norm_add_le (-S adv_E + (2 : ℝ) • S lift_E) (S h_E)).trans (add_le_add
          ((norm_add_le (-S adv_E) ((2 : ℝ) • S lift_E)).trans (add_le_add n2 n3)) n4)) n5)))
    linarith [h1, hlin_le, hlift_norm, hh_norm, hdq_le]
  exact ⟨hpart1, hpart2⟩

/-! ## 4. Time-integrated Lemma 4.4 bounds on `(0, T)` -/

private lemma timeL2_add_le {T : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    timeL2 T (fun t => f t + g t) ≤ timeL2 T f + timeL2 T g := by
  have h1 := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [Lp.norm_toLp f hf, Lp.norm_toLp g hg] at h1
  have h2 : ‖hf.toLp f + hg.toLp g‖ = timeL2 T (fun t => f t + g t) := by
    rw [Lp.norm_def]; unfold timeL2; congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_add (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with t a b c
    simp only [a, b, c, Pi.add_apply]
  rwa [h2] at h1

private lemma timeL2_const_mul {T : ℝ} {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
    timeL2 T (fun t => c * f t) = c * timeL2 T f := by
  unfold timeL2 timeLp
  change (eLpNorm (c • f) 2 (volume.restrict (Ioo (0 : ℝ) T))).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg c), Real.norm_of_nonneg hc]

private lemma timeL2_le_of_ae_le {T : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hle : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), 0 ≤ f t ∧ f t ≤ g t) :
    timeL2 T f ≤ timeL2 T g := by
  have h1 := Lp.norm_le_norm_of_ae_le (f := hf.toLp f) (g := hg.toLp g) (by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hle] with t a b ⟨hnn, hfg⟩
    rw [a, b, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hfg)]
    exact hfg)
  rwa [Lp.norm_toLp f hf, Lp.norm_toLp g hg] at h1

set_option maxHeartbeats 800000 in
theorem build_time_derivative_estimates {Lz ν μ T Tmax C : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 ≤ μ)
    (hC : 4 ≤ C)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hTm : T ∈ Ioo (0 : ℝ) Tmax)
    {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (PipeSlice Lz)}
    (hjets : jetSlices Lz T (forcingField Lz μ u) F dF) :
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let dtW : ℝ → Space3 → Space3 := fun t x => deriv (fun s => w s x) t
    let fl : ℝ → Space3 → Space3C := fun t x => realToComplex (w t x)
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let v_L2L2 := timeL2 T (fun t => normL2Pipe Lz (fl t))
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let vr_L2L2 := timeL2 T (fun t => normL2Pipe Lz (compR_C (fl t)))
    let dzvrz_L2 := timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))) +
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t))))
    let dtv_L2 := timeL2 T (fun t => normL2Pipe Lz (dtW t))
    let dtvrz_L2 := timeL2 T (fun t => normL2Pipe Lz (fun x => selectRZ x (dtW t x)))
    dtv_L2 ≤ (C + 8 * Lz) * (ν * v_L2H2 + μ * v_L2L2 + gradv_L2L2 + vr_L2L2 + ‖F‖) ∧
    dtvrz_L2 ≤ (C + 8 * Lz) * (ν * v_L2H2 + μ * v_L2L2 + dzvrz_L2 + vr_L2L2 + ‖F‖) := by
  intro w dtW fl v_L2H2 v_L2L2 gradv_L2L2 vr_L2L2 dzvrz_L2 dtv_L2 dtvrz_L2
  have hu_c : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hreg := hs.2.2.2.2.2.1
  have hw_c : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hu_c
  have hw_o : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (Tube Tmax) :=
    hw_c.mono (tube_sub_closedTube Tmax)
  -- Helper: `normL2Pipe` of a `closedTube` smooth field is `ContinuousOn` `(0, T)`
  have hcont_L2 {g : Field} (hg : ContDiffOn ℝ ∞ g (closedTube Tmax)) :
      ContinuousOn (fun t => normL2Pipe Lz (fun x => g (t, x))) (Ioo 0 T) := by
    have heq : ∀ t ∈ Ioo (0 : ℝ) T, normL2Pipe Lz (fun x => g (t, x)) =
        Real.sqrt (∫ x, ‖g (t, x)‖ ^ 2 ∂pipeMeasure Lz) := fun t ht => by
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
      have hsc : ContinuousOn (fun x => g (t, x)) closedPipe :=
        hg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hmeas : AEStronglyMeasurable (fun x => g (t, x)) (pipeMeasure Lz) :=
        (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
      have hmem : MemLp (fun x => g (t, x)) 2 (pipeMeasure Lz) :=
        (memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hsc.norm.pow 2))
      have hnn : 0 ≤ normL2Pipe Lz (fun x => g (t, x)) := ENNReal.toReal_nonneg
      rw [← Real.sqrt_sq hnn, normL2Pipe_sq_eq_integral hmem]
    refine ContinuousOn.congr ?_ heq
    apply ContinuousOn.sqrt
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro tn t0 hlim
    obtain ⟨a1, b1, ha1, hb1, ha1_lt, hb1_lt⟩ : ∃ a1 b1 : ℝ, 0 < a1 ∧ b1 < T ∧ a1 < t0.1 ∧ t0.1 < b1 :=
      ⟨t0.1 / 2, (t0.1 + T) / 2, half_pos t0.2.1, by linarith [t0.2.2], by linarith [t0.2.1], by linarith [t0.2.2]⟩
    have hsub : Icc a1 b1 ×ˢ closedPipe ⊆ closedTube Tmax :=
      Set.prod_mono (fun s hs' => ⟨ha1.trans_le hs'.1, hs'.2.trans_lt (hb1.trans hTm.2)⟩) Set.Subset.rfl
    have hgc : ContinuousOn (fun p => ‖g p‖ ^ 2) (Icc a1 b1 ×ˢ closedPipe) :=
      (hg.continuousOn.mono hsub).norm.pow 2
    obtain ⟨M, hM⟩ := (slabBox_compact a1 b1 Lz).exists_bound_of_continuousOn
      (hgc.mono (Set.prod_mono Set.Subset.rfl Set.inter_subset_left))
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hlim_val : Tendsto (fun n => (tn n).1) atTop (𝓝 t0.1) := continuous_subtype_val.continuousAt.tendsto.comp hlim
    have hev : ∀ᶠ n in atTop, (tn n).1 ∈ Icc a1 b1 :=
      (hlim_val.eventually (Ioo_mem_nhds ha1_lt hb1_lt)).mono fun _ h => Ioo_subset_Icc_self h
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hev] with n hn
      have hsc := hgc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hn, hx⟩)
      exact (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [hev] with n hn
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM ((tn n).1, x) ⟨hn, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hcont_t := hgc.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs' => ⟨hs', open_sub_closed hx.1⟩)
      exact (hcont_t.continuousAt (Icc_mem_nhds ha1_lt hb1_lt)).tendsto.comp hlim_val
  -- Helper: `AEStronglyMeasurable` of `t ↦ normL2Pipe Lz (fun x => compR_R (g (t, ·)) x)` on `Ioo 0 T`
  have hmeas_compR_time {g : Field} (hg : ContDiffOn ℝ ∞ g (closedTube Tmax)) :
      AEStronglyMeasurable (fun t => normL2Pipe Lz (fun x => (compR_R (fun y => g (t, y)) x : ℂ)))
        (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hrad : Measurable (fun p : Space3 × Space3 => rad3 p.1) := by unfold rad3 radSq3; fun_prop
    have hW : Measurable (fun p : Space3 × Space3 => WfieldR (fun _ => p.2) p.1) := by unfold WfieldR; fun_prop
    have hm_c : Measurable (fun p : Space3 × Space3 =>
        if rad3 p.1 = 0 then (0 : ℂ) else ((WfieldR (fun _ => p.2) p.1) / rad3 p.1 : ℝ)) :=
      Measurable.ite (measurableSet_eq_fun hrad measurable_const) measurable_const
        (Complex.continuous_ofReal.measurable.comp (hW.div hrad))
    have hsub_t : Ioo (0 : ℝ) T ×ˢ PipeFund Lz ⊆ closedTube Tmax :=
      Set.prod_mono (Ioo_subset_Ioo le_rfl hTm.2.le) (fun _ hx => open_sub_closed hx.1)
    have hm_pair : AEStronglyMeasurable (fun p : ℝ × Space3 => (p.2, g p))
        ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) := by
      refine measurable_snd.aestronglyMeasurable.prodMk ?_
      unfold pipeMeasure; rw [Measure.prod_restrict]
      exact (hg.continuousOn.mono hsub_t).aestronglyMeasurable (measurableSet_Ioo.prod (fund_measurable Lz))
    have hm_prod : AEStronglyMeasurable (fun p : ℝ × Space3 =>
        ‖(compR_R (fun y => g (p.1, y)) p.2 : ℂ)‖ ^ 2)
        ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) :=
      (((hm_c.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable).congr
        (ae_of_all _ fun p => by dsimp only [Function.comp_apply, compR_R, WfieldR]; split_ifs <;> simp)).norm.pow 2
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable hm_prod.integral_prod_right').congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have hsc : ContinuousOn (fun x => g (t, x)) closedPipe :=
      hg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩)
    have hmeas_g : AEStronglyMeasurable (fun x => g (t, x)) (pipeMeasure Lz) :=
      (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    have hmem_g : MemLp (fun x => g (t, x)) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm hmeas_g).mpr (continuous_pipe_integrable (hsc.norm.pow 2))
    have hmem_cr : MemLp (fun x => (compR_R (fun y => g (t, y)) x : ℂ)) 2 (pipeMeasure Lz) :=
      hmem_g.mono (((hm_c.comp_aemeasurable (measurable_id.aemeasurable.prodMk hmeas_g.aemeasurable)).aestronglyMeasurable).congr
        (ae_of_all _ fun x => by by_cases h0 : rad3 x = 0 <;> simp [Function.comp_apply, compR_R, WfieldR, h0]))
        (ae_of_all _ fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact compR_R_norm_le x (g (t, x)))
    have hnn : 0 ≤ normL2Pipe Lz (fun x => (compR_R (fun y => g (t, y)) x : ℂ)) := ENNReal.toReal_nonneg
    rw [← normL2Pipe_sq_eq_integral hmem_cr, Real.sqrt_sq hnn]
  -- Establish `MemLp 2` on `Ioo 0 T` for all time signals
  have hH2_u_int : IntegrableOn (fun t => Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2) (Ioo 0 T) :=
    (hs.2.2.2.2.1 T hTm.1 hTm.2).const_mul _
  have hF_mem : MemLp (fun t => ‖F t‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp F).norm.restrict (Ioo (0 : ℝ) T)
  have hF_timeL2_le : timeL2 T (fun t => ‖F t‖) ≤ ‖F‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg F)
    rw [timeL2_sq_eq_integral hF_mem]
    have hF_sq : ‖F‖ ^ 2 = ∫ t : ℝ, ‖F t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (x := F), L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
    have hF_int : Integrable (fun t : ℝ => ‖F t‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
    exact (setIntegral_le_integral hF_int (ae_of_all _ fun _ => sq_nonneg _)).trans hF_sq.symm.le
  -- `normH2Pipe Lz (w t) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t)` and `ContinuousOn`
  have hw_H2_le (t : ℝ) (htm : t ∈ Ioo (0 : ℝ) Tmax) :
      normH2Pipe Lz (w t) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t) := by
    have hu_t : ContDiffOn ℝ ∞ (u t) closedPipe :=
      hu_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
    have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
      hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
    have hup := (hreg t htm.1 htm.2).2.1
    have hwp : IsAxialPeriodic Lz (w t) := fun x => by
      unfold w fluctuation nonZeroAxialR; rw [hup x]; rfl
    have hL2_le : normL2Pipe Lz (w t) ≤ Real.exp (μ * t) * normL2Pipe Lz (u t) := by
      unfold w fluctuation; rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t htm.1.le htm.2).1.1.1).2 (Real.exp_pos _).le
    have hG_le : normGradL2Pipe Lz (w t) ≤ Real.exp (μ * t) * normGradL2Pipe Lz (u t) := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      have hpart (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i (w t)) ≤
          Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (u t)) := by
        have hcl_w : HasWeakDerivPipe Lz i (w t) (partial3 i (w t)) := by
          let g : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 i)
          have hg_c : ContinuousOn g closedPipe :=
            ((hwt_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
          have hge : ∀ x ∈ PipeOpen, partial3 i (w t) x = g x := fun x hx => by
            unfold g partial3
            rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
          have h0 := real_vector_classical hL hwt_c.continuousOn ((hwt_c.mono open_sub_closed).differentiableOn (by simp))
            hg_c hge (fun x _ => hwp x)
          have hae : g =ᵐ[pipeMeasure Lz] partial3 i (w t) := by
            filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm
          exact ⟨h0.1, h0.2.1.ae_eq hae, fun φ hφ => by
            rw [h0.2.2 φ hφ]; congr 1; exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])⟩
        have hcl_u : HasWeakDerivPipe Lz i (u t) (partial3 i (u t)) := by
          let g : Space3 → Space3 := fun x => fderivWithin ℝ (u t) closedPipe x (basis3 i)
          have hg_c : ContinuousOn g closedPipe :=
            ((hu_t.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
          have hge : ∀ x ∈ PipeOpen, partial3 i (u t) x = g x := fun x hx => by
            unfold g partial3
            rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
          have h0 := real_vector_classical hL hu_t.continuousOn ((hu_t.mono open_sub_closed).differentiableOn (by simp))
            hg_c hge (fun x _ => hup x)
          have hae : g =ᵐ[pipeMeasure Lz] partial3 i (u t) := by
            filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm
          exact ⟨h0.1, h0.2.1.ae_eq hae, fun φ hφ => by
            rw [h0.2.2 φ hφ]; congr 1; exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])⟩
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_w),
          normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_u)]
        have hfp : partial3 i (w t) =ᵐ[pipeMeasure Lz] fluctuation Lz μ t (partial3 i (u t)) := by
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          exact fluctuation_partial hL (hu_t.mono open_sub_closed) hup hx.1 i
        rw [normL2Pipe_congr_ae hfp, show fluctuation Lz μ t (partial3 i (u t)) =
          fun x => Real.exp (μ * t) • nonZeroAxialR Lz (partial3 i (u t)) x from rfl,
          normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (nonZeroAxialR_memLp_and_norm_le hL hcl_u.2.1).2 (Real.exp_pos _).le
      unfold normGradL2Pipe
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hpart i) 2
    have hHess_le : normHessL2Pipe Lz (w t) ≤ Real.exp (μ * t) * normHessL2Pipe Lz (u t) := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      have hpart2 (i j : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (w t))) ≤
          Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (u t))) := by
        let dwj : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 j)
        have hdwj_c : ContDiffOn ℝ ∞ dwj closedPipe :=
          (hwt_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
        have hdwj_eq : ∀ x ∈ PipeOpen, partial3 j (w t) x = dwj x := fun x hx => by
          unfold dwj partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have hdwj_ae : weakDerivPipe Lz j (w t) =ᵐ[pipeMeasure Lz] dwj :=
          real_weakDerivPipe_eq_ae hL (real_vector_classical hL hwt_c.continuousOn
            ((hwt_c.mono open_sub_closed).differentiableOn (by simp)) hdwj_c.continuousOn hdwj_eq (fun x _ => hwp x))
        have hdwj_per : ∀ x ∈ PipeOpen, dwj (shiftZ Lz x) = dwj x := fun x hx => by
          rw [← hdwj_eq (shiftZ Lz x) hx, ← hdwj_eq x hx]; exact partial3_periodic hwp j x
        let dwij : Space3 → Space3 := fun x => fderivWithin ℝ dwj closedPipe x (basis3 i)
        have hdwij_c : ContDiffOn ℝ ∞ dwij closedPipe :=
          (hdwj_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
        have hdwij_eq : ∀ x ∈ PipeOpen, partial3 i dwj x = dwij x := fun x hx => by
          unfold dwij partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have hcl_w := real_vector_classical hL hdwj_c.continuousOn
          ((hdwj_c.mono open_sub_closed).differentiableOn (by simp)) hdwij_c.continuousOn hdwij_eq hdwj_per
        have hcl_w' : HasWeakDerivPipe Lz i (weakDerivPipe Lz j (w t)) dwij :=
          ⟨hcl_w.1.ae_eq hdwj_ae.symm, hcl_w.2.1, fun φ hφ => by
            calc (∫ x in PipeFund Lz, partial3 i φ x • weakDerivPipe Lz j (w t) x)
                = ∫ x in PipeFund Lz, partial3 i φ x • dwj x :=
                  integral_congr_ae (hdwj_ae.mono fun x hx => by dsimp only; rw [hx])
              _ = -∫ x in PipeFund Lz, φ x • dwij x := hcl_w.2.2 φ hφ⟩
        let duj : Space3 → Space3 := fun x => fderivWithin ℝ (u t) closedPipe x (basis3 j)
        have hduj_c : ContDiffOn ℝ ∞ duj closedPipe :=
          (hu_t.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
        have hduj_eq : ∀ x ∈ PipeOpen, partial3 j (u t) x = duj x := fun x hx => by
          unfold duj partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have hduj_ae : weakDerivPipe Lz j (u t) =ᵐ[pipeMeasure Lz] duj :=
          real_weakDerivPipe_eq_ae hL (real_vector_classical hL hu_t.continuousOn
            ((hu_t.mono open_sub_closed).differentiableOn (by simp)) hduj_c.continuousOn hduj_eq (fun x _ => hup x))
        have hduj_per : ∀ x ∈ PipeOpen, duj (shiftZ Lz x) = duj x := fun x hx => by
          rw [← hduj_eq (shiftZ Lz x) hx, ← hduj_eq x hx]; exact partial3_periodic hup j x
        let duij : Space3 → Space3 := fun x => fderivWithin ℝ duj closedPipe x (basis3 i)
        have hduij_c : ContDiffOn ℝ ∞ duij closedPipe :=
          (hduj_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
        have hduij_eq : ∀ x ∈ PipeOpen, partial3 i duj x = duij x := fun x hx => by
          unfold duij partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have hcl_u := real_vector_classical hL hduj_c.continuousOn
          ((hduj_c.mono open_sub_closed).differentiableOn (by simp)) hduij_c.continuousOn hduij_eq hduj_per
        have hcl_u' : HasWeakDerivPipe Lz i (weakDerivPipe Lz j (u t)) duij :=
          ⟨hcl_u.1.ae_eq hduj_ae.symm, hcl_u.2.1, fun φ hφ => by
            calc (∫ x in PipeFund Lz, partial3 i φ x • weakDerivPipe Lz j (u t) x)
                = ∫ x in PipeFund Lz, partial3 i φ x • duj x :=
                  integral_congr_ae (hduj_ae.mono fun x hx => by dsimp only; rw [hx])
              _ = -∫ x in PipeFund Lz, φ x • duij x := hcl_u.2.2 φ hφ⟩
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_w'),
          normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_u')]
        have hfp2 : dwij =ᵐ[pipeMeasure Lz] fluctuation Lz μ t duij := by
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          rw [← hdwij_eq x hx.1]
          have hev_j : dwj =ᶠ[𝓝 x] fluctuation Lz μ t (partial3 j (u t)) := by
            filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
            rw [← hdwj_eq y hy]; dsimp only [w]
            exact fluctuation_partial hL (hu_t.mono open_sub_closed) hup hy j
          have h1 : partial3 i dwj x = partial3 i (fluctuation Lz μ t (partial3 j (u t))) x := by
            change fderiv ℝ dwj x (basis3 i) = fderiv ℝ (fluctuation Lz μ t (partial3 j (u t))) x (basis3 i)
            rw [hev_j.fderiv_eq (𝕜 := ℝ)]
          rw [h1, fluctuation_partial hL (partial3_smooth (hu_t.mono open_sub_closed) j) (partial3_periodic hup j) hx.1 i]
          have hpt_ij (y : Space3) (hy : y ∈ PipeOpen) : partial3 i (partial3 j (u t)) y = duij y := by
            rw [← hduij_eq y hy]
            have hev_u : partial3 j (u t) =ᶠ[𝓝 y] duj := by
              filter_upwards [pipeOpen_isOpen.mem_nhds hy] with q hq using hduj_eq q hq
            change fderiv ℝ (partial3 j (u t)) y (basis3 i) = fderiv ℝ duj y (basis3 i)
            rw [hev_u.fderiv_eq (𝕜 := ℝ)]
          have hint_eq : (∫ z in Ioo 0 Lz, partial3 i (partial3 j (u t)) (mkSpace3 (x 0) (x 1) z)) =
              ∫ z in Ioo 0 Lz, duij (mkSpace3 (x 0) (x 1) z) :=
            integral_congr_ae (ae_of_all _ fun z => hpt_ij (mkSpace3 (x 0) (x 1) z) hx.1)
          unfold fluctuation nonZeroAxialR axialMeanR
          rw [hpt_ij x hx.1, hint_eq]
        rw [normL2Pipe_congr_ae hfp2, show fluctuation Lz μ t duij =
          fun x => Real.exp (μ * t) • nonZeroAxialR Lz duij x from rfl,
          normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (nonZeroAxialR_memLp_and_norm_le hL hcl_u.2.1).2 (Real.exp_pos _).le
      unfold normHessL2Pipe
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hpart2 i j) 2
    apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (show 0 ≤ normH2Pipe Lz (u t) from Real.sqrt_nonneg _))
    have hsq_H2 (f : Space3 → Space3) :
        normH2Pipe Lz f ^ 2 = normL2Pipe Lz f ^ 2 + normGradL2Pipe Lz f ^ 2 + normHessL2Pipe Lz f ^ 2 := by
      unfold normH2Pipe normH1Pipe
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [mul_pow, hsq_H2 (w t), hsq_H2 (u t), mul_add, mul_add]
    have h1 : normL2Pipe Lz (w t) ^ 2 ≤ Real.exp (μ * t) ^ 2 * normL2Pipe Lz (u t) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg hL2_le 2
    have h2 : normGradL2Pipe Lz (w t) ^ 2 ≤ Real.exp (μ * t) ^ 2 * normGradL2Pipe Lz (u t) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hG_le 2
    have h3 : normHessL2Pipe Lz (w t) ^ 2 ≤ Real.exp (μ * t) ^ 2 * normHessL2Pipe Lz (u t) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hHess_le 2
    exact add_le_add (add_le_add h1 h2) h3
  -- `MemLp 2` for `normH2Pipe Lz (w t)`
  have hw_H2_cont : ContinuousOn (fun t => normH2Pipe Lz (w t)) (Ioo 0 T) := by
    have heq : ∀ t ∈ Ioo (0 : ℝ) T, normH2Pipe Lz (w t) =
        Real.sqrt (normL2Pipe Lz (w t) ^ 2 +
          (∑ i : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir i) (fun p => w p.1 p.2) (t, x)) ^ 2) +
          (∑ i : Fin 3, ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir i)
            (alongWithin Tmax (axisDir j) (fun p => w p.1 p.2)) (t, x)) ^ 2)) := by
      intro t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
      have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
        hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hwp : IsAxialPeriodic Lz (w t) := fun x => by
        unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
      have hnn : 0 ≤ normH2Pipe Lz (w t) := Real.sqrt_nonneg _
      rw [← Real.sqrt_sq hnn]
      congr 1
      unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcl := real_vector_classical (g := fun x => alongWithin Tmax (axisDir i) (fun p => w p.1 p.2) (t, x))
          hL hwt_c.continuousOn ((hwt_c.mono open_sub_closed).differentiableOn (by simp))
          ((alongWithin_smooth hw_c (axisDir i)).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩))
          (fun x hx => (axis_slice hw_o (p := (t, x)) ⟨htm, hx⟩ i).trans (alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩).symm)
          (fun x _ => hwp x)
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl)]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        let fj : Space3 → Space3 := fun x => alongWithin Tmax (axisDir j) (fun p => w p.1 p.2) (t, x)
        have hfj_c : ContDiffOn ℝ ∞ fj closedPipe :=
          (alongWithin_smooth hw_c (axisDir j)).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
        have hcl_j := real_vector_classical (g := fj) hL hwt_c.continuousOn
          ((hwt_c.mono open_sub_closed).differentiableOn (by simp)) hfj_c.continuousOn
          (fun x hx => (axis_slice hw_o (p := (t, x)) ⟨htm, hx⟩ j).trans (alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩).symm)
          (fun x _ => hwp x)
        have hfj_ae := real_weakDerivPipe_eq_ae hL hcl_j
        have hfj_per : ∀ x ∈ PipeOpen, fj (shiftZ Lz x) = fj x := fun x hx => by
          dsimp only [fj]
          rw [alongWithin_eq_along (p := (t, shiftZ Lz x)) ⟨htm, hx⟩, alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩,
            ← axis_slice hw_o (p := (t, shiftZ Lz x)) ⟨htm, hx⟩ j, ← axis_slice hw_o (p := (t, x)) ⟨htm, hx⟩ j]
          exact partial3_periodic hwp j x
        have hcl_ij := real_vector_classical (g := fun x => alongWithin Tmax (axisDir i)
            (alongWithin Tmax (axisDir j) (fun p => w p.1 p.2)) (t, x))
          hL hfj_c.continuousOn ((hfj_c.mono open_sub_closed).differentiableOn (by simp))
          ((alongWithin_smooth (alongWithin_smooth hw_c (axisDir j)) (axisDir i)).continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩))
          (fun x hx => (axis_slice ((alongWithin_smooth hw_c (axisDir j)).mono (tube_sub_closedTube Tmax))
            (p := (t, x)) ⟨htm, hx⟩ i).trans (alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩).symm)
          hfj_per
        have hcl_ij' : HasWeakDerivPipe Lz i (weakDerivPipe Lz j (w t))
            (fun x => alongWithin Tmax (axisDir i) (alongWithin Tmax (axisDir j) (fun p => w p.1 p.2)) (t, x)) :=
          ⟨hcl_ij.1.ae_eq hfj_ae.symm, hcl_ij.2.1, fun φ hφ => by
            calc (∫ x in PipeFund Lz, partial3 i φ x • weakDerivPipe Lz j (w t) x)
                = ∫ x in PipeFund Lz, partial3 i φ x • fj x :=
                  integral_congr_ae (hfj_ae.mono fun x hx => by dsimp only; rw [hx])
              _ = -∫ x in PipeFund Lz, φ x • alongWithin Tmax (axisDir i)
                    (alongWithin Tmax (axisDir j) (fun p => w p.1 p.2)) (t, x) := hcl_ij.2.2 φ hφ⟩
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_ij')]
    refine ContinuousOn.congr ?_ heq
    apply ContinuousOn.sqrt
    refine (((hcont_L2 hw_c).pow 2).add (continuousOn_finsetSum _ fun i _ =>
      (hcont_L2 (alongWithin_smooth hw_c (axisDir i))).pow 2)).add
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (hcont_L2 (alongWithin_smooth (alongWithin_smooth hw_c (axisDir j)) (axisDir i))).pow 2)
  have hw_H2_mem : MemLp (fun t => normH2Pipe Lz (w t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (memLp_two_iff_integrable_sq_norm (hw_H2_cont.aestronglyMeasurable measurableSet_Ioo)).mpr ?_
    refine hH2_u_int.mono' ((hw_H2_cont.norm.pow 2).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have h1 := hw_H2_le t htm
    have hexp : Real.exp (μ * t) ^ 2 ≤ Real.exp (2 * μ * T) := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith [ht.2, hμ]
    calc normH2Pipe Lz (w t) ^ 2
        ≤ (Real.exp (μ * t) * normH2Pipe Lz (u t)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      _ = Real.exp (μ * t) ^ 2 * normH2Pipe Lz (u t) ^ 2 := mul_pow _ _ _
      _ ≤ Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  -- `MemLp 2` for `fl`, `gradv`, `vr`, `dzvr`, `dzvz`, `dtv`, `dtvrz`
  have hfl_mem : MemLp (fun t => normL2Pipe Lz (fl t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas : AEStronglyMeasurable (fun t => normL2Pipe Lz (fl t)) (volume.restrict (Ioo (0 : ℝ) T)) := by
      refine ((fluctuation_normL2_continuousOn (μ := μ) hL hs hTm.2).mono Ioo_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
      have hwm : MemLp (w t) 2 (pipeMeasure Lz) := by
        unfold w fluctuation
        exact ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t htm.1.le htm.2).1.1.1).1).const_smul (Real.exp (μ * t))
      exact (real_to_complex_normL2 hwm).symm
    refine hw_H2_mem.mono hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz (fl t) from ENNReal.toReal_nonneg),
      Real.norm_of_nonneg (show 0 ≤ normH2Pipe Lz (w t) from Real.sqrt_nonneg _)]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have hwm : MemLp (w t) 2 (pipeMeasure Lz) := by
      unfold w fluctuation
      exact ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t htm.1.le htm.2).1.1.1).1).const_smul (Real.exp (μ * t))
    rw [real_to_complex_normL2 hwm]
    exact (normL2Pipe_le_normH1Pipe _).trans (normH1Pipe_le_normH2Pipe _)
  have hgradv_mem : MemLp (fun t => normGradL2Pipe Lz (w t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hgc : ContinuousOn (fun t => normGradL2Pipe Lz (w t)) (Ioo 0 T) := by
      have heq : ∀ t ∈ Ioo (0 : ℝ) T, normGradL2Pipe Lz (w t) =
          Real.sqrt (∑ i : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir i) (fun p => w p.1 p.2) (t, x)) ^ 2) := by
        intro t ht
        have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
        have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
          hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
        have hwp : IsAxialPeriodic Lz (w t) := fun x => by
          unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
        unfold normGradL2Pipe; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcl := real_vector_classical (g := fun x => alongWithin Tmax (axisDir i) (fun p => w p.1 p.2) (t, x))
          hL hwt_c.continuousOn ((hwt_c.mono open_sub_closed).differentiableOn (by simp))
          ((alongWithin_smooth hw_c (axisDir i)).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩))
          (fun x hx => (axis_slice hw_o (p := (t, x)) ⟨htm, hx⟩ i).trans (alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩).symm)
          (fun x _ => hwp x)
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl)]
      exact (ContinuousOn.sqrt (continuousOn_finsetSum _ fun i _ =>
        (hcont_L2 (alongWithin_smooth hw_c (axisDir i))).pow 2)).congr heq
    refine hw_H2_mem.mono (hgc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
    rw [Real.norm_of_nonneg (show 0 ≤ normGradL2Pipe Lz (w t) from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ normH2Pipe Lz (w t) from Real.sqrt_nonneg _)]
    exact (normGradL2Pipe_le_normH1Pipe _).trans (normH1Pipe_le_normH2Pipe _)
  have hvr_mem : MemLp (fun t => normL2Pipe Lz (compR_C (fl t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas : AEStronglyMeasurable (fun t => normL2Pipe Lz (compR_C (fl t))) (volume.restrict (Ioo (0 : ℝ) T)) := by
      refine (hmeas_compR_time hw_c).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      apply normL2Pipe_congr_ae; refine ae_of_all _ fun x => ?_
      dsimp only; unfold compR_C compR_R WfieldC WfieldR fl realToComplex mkSpace3C
      split_ifs <;> simp
    refine hfl_mem.mono hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz (compR_C (fl t)) from ENNReal.toReal_nonneg),
      Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz (fl t) from ENNReal.toReal_nonneg)]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
      hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
    have hwp : IsAxialPeriodic Lz (w t) := fun x => by
      unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
    have hcr_m := (hasWeakDerivPipe_compR_C_two hL hwt_c hwp).1
    have hfl_m : MemLp (fl t) 2 (pipeMeasure Lz) := by
      have hwm : MemLp (w t) 2 (pipeMeasure Lz) := by
        unfold w fluctuation
        exact ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t htm.1.le htm.2).1.1.1).1).const_smul (Real.exp (μ * t))
      exact realToComplexCLM.comp_memLp' hwm
    have h1 := Lp.norm_le_norm_of_ae_le (f := hcr_m.toLp _) (g := hfl_m.toLp _) (by
      filter_upwards [hcr_m.coeFn_toLp, hfl_m.coeFn_toLp] with x a b
      rw [a, b]
      have heq : compR_C (fl t) x = (compR_R (w t) x : ℂ) := by
        unfold compR_C compR_R WfieldC WfieldR fl realToComplex mkSpace3C; split_ifs <;> simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs, realToComplex_norm]
      exact compR_R_norm_le x (w t x))
    rwa [Lp.norm_toLp _ hcr_m, Lp.norm_toLp _ hfl_m] at h1
  have hdzvr_mem : MemLp (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas : AEStronglyMeasurable (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))))
        (volume.restrict (Ioo (0 : ℝ) T)) := by
      refine (hmeas_compR_time (alongWithin_smooth hw_c Zdirection)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
      have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
        hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hwp : IsAxialPeriodic Lz (w t) := fun x => by
        unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
      have hwdR := weakDerivPipe_eq_ae_any hL (hasWeakDerivPipe_compR_C_two hL hwt_c hwp)
      rw [normL2Pipe_congr_ae hwdR]
      apply normL2Pipe_congr_ae
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have heq : alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x) = partial3 2 (w t) x := by
        rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩, ← tube_axial hw_o (p := (t, x)) ⟨htm, hx.1⟩]
      unfold compR_R WfieldR; dsimp only; rw [heq]
    refine hgradv_mem.mono hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz _ from ENNReal.toReal_nonneg),
      Real.norm_of_nonneg (show 0 ≤ normGradL2Pipe Lz (w t) from Real.sqrt_nonneg _)]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
      hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
    have hwp : IsAxialPeriodic Lz (w t) := fun x => by
      unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
    have hwdR := weakDerivPipe_eq_ae_any hL (hasWeakDerivPipe_compR_C_two hL hwt_c hwp)
    rw [normL2Pipe_congr_ae hwdR]
    have hcr2_m := (hasWeakDerivPipe_compR_C_two hL hwt_c hwp).2.1
    have hcl_z := real_vector_classical (g := fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x))
      hL hwt_c.continuousOn ((hwt_c.mono open_sub_closed).differentiableOn (by simp))
      ((alongWithin_smooth hw_c Zdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩))
      (fun x hx => (tube_axial hw_o (p := (t, x)) ⟨htm, hx⟩).trans (alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩).symm)
      (fun x _ => hwp x)
    have h1 := Lp.norm_le_norm_of_ae_le (f := hcr2_m.toLp _) (g := hcl_z.2.1.toLp _) (by
      filter_upwards [hcr2_m.coeFn_toLp, hcl_z.2.1.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
      rw [a, b, Complex.norm_real, Real.norm_eq_abs]
      have heq : alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x) = partial3 2 (w t) x := by
        rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩, ← tube_axial hw_o (p := (t, x)) ⟨htm, hx.1⟩]
      rw [heq]; exact compR_R_norm_le x (partial3 2 (w t) x))
    rw [lp_norm_toLp_pipe hcr2_m, lp_norm_toLp_pipe hcl_z.2.1, ← normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_z)] at h1
    exact h1.trans (Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i (w t)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)))
  have hdzvz_mem : MemLp (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t)))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    let e2_f : Field := fun p => mkSpace3 0 0 (alongWithin Tmax Zdirection (fun q => w q.1 q.2) p 2)
    have he2_sm : ContDiffOn ℝ ∞ e2_f (closedTube Tmax) := by
      have he : e2_f = fun p => (alongWithin Tmax Zdirection (fun q => w q.1 q.2) p 2) • basis3 2 := by
        funext p; ext i; fin_cases i <;> simp [e2_f, mkSpace3, basis3]
      rw [he]
      exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (alongWithin_smooth hw_c Zdirection)).smul contDiffOn_const
    have hmeas : AEStronglyMeasurable (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t))))
        (volume.restrict (Ioo (0 : ℝ) T)) := by
      refine ((hcont_L2 he2_sm).aestronglyMeasurable measurableSet_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
      have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
        hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hwp : IsAxialPeriodic Lz (w t) := fun x => by
        unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
      have hwdZ := weakDerivPipe_eq_ae_any hL (hasWeakDerivPipe_compZ_C_two hL hwt_c hwp)
      rw [normL2Pipe_congr_ae hwdZ]
      have hcz2_m := (hasWeakDerivPipe_compZ_C_two hL hwt_c hwp).2.1
      have he2_m : MemLp (fun x => e2_f (t, x)) 2 (pipeMeasure Lz) := by
        have hsc : ContinuousOn (fun x => e2_f (t, x)) closedPipe :=
          he2_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩)
        exact (memLp_two_iff_integrable_sq_norm
          ((hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
          (continuous_pipe_integrable (hsc.norm.pow 2))
      have hsq_eq : normL2Pipe Lz (fun x => e2_f (t, x)) ^ 2 =
          normL2Pipe Lz (fun x => (partial3 2 (w t) x 2 : ℂ)) ^ 2 := by
        rw [normL2Pipe_sq_eq_integral he2_m, normL2Pipe_sq_eq_integral hcz2_m]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        have heq : alongWithin Tmax Zdirection (fun q => w q.1 q.2) (t, x) = partial3 2 (w t) x := by
          rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩, ← tube_axial hw_o (p := (t, x)) ⟨htm, hx.1⟩]
        dsimp only [e2_f]; rw [heq]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.norm_real]
        simp [mkSpace3]
      exact le_antisymm (le_of_sq_le_sq hsq_eq.le ENNReal.toReal_nonneg)
        (le_of_sq_le_sq hsq_eq.ge ENNReal.toReal_nonneg)
    refine hgradv_mem.mono hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz _ from ENNReal.toReal_nonneg),
      Real.norm_of_nonneg (show 0 ≤ normGradL2Pipe Lz (w t) from Real.sqrt_nonneg _)]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
      hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
    have hwp : IsAxialPeriodic Lz (w t) := fun x => by
      unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
    have hwdZ := weakDerivPipe_eq_ae_any hL (hasWeakDerivPipe_compZ_C_two hL hwt_c hwp)
    rw [normL2Pipe_congr_ae hwdZ]
    have hcz2_m := (hasWeakDerivPipe_compZ_C_two hL hwt_c hwp).2.1
    have hcl_z := real_vector_classical (g := fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x))
      hL hwt_c.continuousOn ((hwt_c.mono open_sub_closed).differentiableOn (by simp))
      ((alongWithin_smooth hw_c Zdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩))
      (fun x hx => (tube_axial hw_o (p := (t, x)) ⟨htm, hx⟩).trans (alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩).symm)
      (fun x _ => hwp x)
    have h1 := Lp.norm_le_norm_of_ae_le (f := hcz2_m.toLp _) (g := hcl_z.2.1.toLp _) (by
      filter_upwards [hcz2_m.coeFn_toLp, hcl_z.2.1.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
      rw [a, b, Complex.norm_real]
      have heq : alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x) = partial3 2 (w t) x := by
        rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩, ← tube_axial hw_o (p := (t, x)) ⟨htm, hx.1⟩]
      rw [heq]; exact PiLp.norm_apply_le (partial3 2 (w t) x) 2)
    rw [lp_norm_toLp_pipe hcz2_m, lp_norm_toLp_pipe hcl_z.2.1, ← normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_z)] at h1
    exact h1.trans (Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i (w t)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)))
  -- `MemLp 2` for `dtW` and `selectRZ dtW`
  have hdt_meas : AEStronglyMeasurable (fun t => normL2Pipe Lz (dtW t)) (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine ((hcont_L2 (alongWithin_smooth hw_c Tdirection)).aestronglyMeasurable measurableSet_Ioo).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    apply normL2Pipe_congr_ae
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩, ← (tube_rate hw_o (p := (t, x)) ⟨htm, hx.1⟩).deriv]
  have hrhs1_mem : MemLp (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
      normGradL2Pipe Lz (w t) + 2 * normL2Pipe Lz (compR_C (fl t)) + ‖F t‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    ((((hw_H2_mem.const_mul _).add (hfl_mem.const_mul _)).add hgradv_mem).add (hvr_mem.const_mul _)).add hF_mem
  have hrhs2_mem : MemLp (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
      (1 + 4 * Lz) * (normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))) +
        normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t)))) +
      2 * normL2Pipe Lz (compR_C (fl t)) + 2 * ‖F t‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    ((((hw_H2_mem.const_mul _).add (hfl_mem.const_mul _)).add
      ((hdzvr_mem.add hdzvz_mem).const_mul _)).add (hvr_mem.const_mul _)).add (hF_mem.const_mul _)
  have hdt_ae_bd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      0 ≤ normL2Pipe Lz (dtW t) ∧
      normL2Pipe Lz (dtW t) ≤ 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
        normGradL2Pipe Lz (w t) + 2 * normL2Pipe Lz (compR_C (fl t)) + ‖F t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hjets] with t ht hjt
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    simp only [ht, ↓reduceIte] at hjt
    have hF_le : normL2Pipe Lz (forcingField Lz μ u t) ≤ ‖F t‖ := by
      have h1 : normL2Pipe Lz (forcingField Lz μ u t) = ‖F t none‖ := by
        rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
        exact eLpNorm_congr_ae ((hjt.1 none).mono fun _ h => h.symm)
      rw [h1]; exact PiLp.norm_apply_le (F t) none
    exact ⟨ENNReal.toReal_nonneg, (slice_time_derivative_bounds hL hν hμ hs htm).1.trans (by linarith)⟩
  have hdt_mem : MemLp (fun t => normL2Pipe Lz (dtW t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine hrhs1_mem.mono hdt_meas ?_
    filter_upwards [hdt_ae_bd] with t ⟨hnn, hle⟩
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]
    exact hle
  have hdt_rz_meas : AEStronglyMeasurable (fun t => normL2Pipe Lz (fun x => selectRZ x (dtW t x)))
      (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hsel_m : Measurable (fun q : Space3 × Space3 => selectRZ q.1 q.2) := by
      have he : (fun p : Space3 × Space3 => selectRZ p.1 p.2) =
          fun p => compR_R (fun _ => p.2) p.1 • basis3 0 + p.2 2 • basis3 2 := by
        funext p; ext i; fin_cases i <;> simp [selectRZ, mkSpace3, basis3]
      rw [he]
      have hrad : Measurable (fun p : Space3 × Space3 => rad3 p.1) := by unfold rad3 radSq3; fun_prop
      have hW : Measurable (fun p : Space3 × Space3 => WfieldR (fun _ => p.2) p.1) := by unfold WfieldR; fun_prop
      have hcompR : Measurable (fun p : Space3 × Space3 => compR_R (fun _ => p.2) p.1) := by
        unfold compR_R
        exact Measurable.ite (measurableSet_eq_fun hrad measurable_const) measurable_const (hW.div hrad)
      exact (hcompR.smul measurable_const).add ((by fun_prop : Measurable (fun p : Space3 × Space3 => p.2 2)).smul measurable_const)
    have hsub_t : Ioo (0 : ℝ) T ×ˢ PipeFund Lz ⊆ closedTube Tmax :=
      Set.prod_mono (Ioo_subset_Ioo le_rfl hTm.2.le) (fun _ hx => open_sub_closed hx.1)
    have hm_pair : AEStronglyMeasurable (fun p : ℝ × Space3 =>
        (p.2, alongWithin Tmax Tdirection (fun q => w q.1 q.2) p))
        ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) := by
      refine measurable_snd.aestronglyMeasurable.prodMk ?_
      unfold pipeMeasure; rw [Measure.prod_restrict]
      exact ((alongWithin_smooth hw_c Tdirection).continuousOn.mono hsub_t).aestronglyMeasurable
        (measurableSet_Ioo.prod (fund_measurable Lz))
    have hm_prod : AEStronglyMeasurable (fun p : ℝ × Space3 =>
        ‖selectRZ p.2 (alongWithin Tmax Tdirection (fun q => w q.1 q.2) p)‖ ^ 2)
        ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) :=
      ((hsel_m.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable).norm.pow 2
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable hm_prod.integral_prod_right').congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have hsc : ContinuousOn (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) closedPipe :=
      (alongWithin_smooth hw_c Tdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩)
    have hmeas_dt : AEStronglyMeasurable (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) (pipeMeasure Lz) :=
      (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    have hmem_dt : MemLp (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm hmeas_dt).mpr (continuous_pipe_integrable (hsc.norm.pow 2))
    have hmem_rz : MemLp (fun x => selectRZ x (alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x))) 2 (pipeMeasure Lz) :=
      hmem_dt.mono ((hsel_m.comp_aemeasurable (measurable_id.aemeasurable.prodMk hmeas_dt.aemeasurable)).aestronglyMeasurable)
        (ae_of_all _ fun x => selectRZ_norm x _)
    have hnn : 0 ≤ normL2Pipe Lz (fun x => selectRZ x (alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x))) := ENNReal.toReal_nonneg
    rw [← normL2Pipe_sq_eq_integral hmem_rz, Real.sqrt_sq hnn]
    apply normL2Pipe_congr_ae
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩, ← (tube_rate hw_o (p := (t, x)) ⟨htm, hx.1⟩).deriv]
  have hdt_rz_ae_bd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      0 ≤ normL2Pipe Lz (fun x => selectRZ x (dtW t x)) ∧
      normL2Pipe Lz (fun x => selectRZ x (dtW t x)) ≤
        3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
        (1 + 4 * Lz) * (normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))) +
          normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t)))) +
        2 * normL2Pipe Lz (compR_C (fl t)) + 2 * ‖F t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hjets] with t ht hjt
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    simp only [ht, ↓reduceIte] at hjt
    have hF_le : normL2Pipe Lz (forcingField Lz μ u t) ≤ ‖F t‖ := by
      have h1 : normL2Pipe Lz (forcingField Lz μ u t) = ‖F t none‖ := by
        rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
        exact eLpNorm_congr_ae ((hjt.1 none).mono fun _ h => h.symm)
      rw [h1]; exact PiLp.norm_apply_le (F t) none
    exact ⟨ENNReal.toReal_nonneg, (slice_time_derivative_bounds hL hν hμ hs htm).2.trans (by linarith)⟩
  have hdt_rz_mem : MemLp (fun t => normL2Pipe Lz (fun x => selectRZ x (dtW t x))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine hrhs2_mem.mono hdt_rz_meas ?_
    filter_upwards [hdt_rz_ae_bd] with t ⟨hnn, hle⟩
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]
    exact hle
  -- Minkowski in `L²(Ioo 0 T)` for both bounds
  constructor
  · have h1 := timeL2_le_of_ae_le hdt_mem hrhs1_mem hdt_ae_bd
    have h2 : timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
        normGradL2Pipe Lz (w t) + 2 * normL2Pipe Lz (compR_C (fl t)) + ‖F t‖) ≤
        3 * ν * v_L2H2 + μ * v_L2L2 + gradv_L2L2 + 2 * vr_L2L2 + ‖F‖ := by
      have s1 := timeL2_add_le ((((hw_H2_mem.const_mul (3 * ν)).add (hfl_mem.const_mul μ)).add hgradv_mem).add
        (hvr_mem.const_mul (2 : ℝ))) hF_mem
      have s2 := timeL2_add_le (((hw_H2_mem.const_mul (3 * ν)).add (hfl_mem.const_mul μ)).add hgradv_mem)
        (hvr_mem.const_mul (2 : ℝ))
      have s3 := timeL2_add_le ((hw_H2_mem.const_mul (3 * ν)).add (hfl_mem.const_mul μ)) hgradv_mem
      have s4 := timeL2_add_le (hw_H2_mem.const_mul (3 * ν)) (hfl_mem.const_mul μ)
      have s4' : timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t)) ≤
          3 * ν * v_L2H2 + μ * v_L2L2 := by
        rw [timeL2_const_mul (by positivity : 0 ≤ 3 * ν), timeL2_const_mul hμ] at s4
        exact s4
      calc timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
              normGradL2Pipe Lz (w t) + 2 * normL2Pipe Lz (compR_C (fl t)) + ‖F t‖)
          ≤ timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
              normGradL2Pipe Lz (w t) + 2 * normL2Pipe Lz (compR_C (fl t))) + timeL2 T (fun t => ‖F t‖) := s1
        _ ≤ timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
              normGradL2Pipe Lz (w t)) + timeL2 T (fun t => 2 * normL2Pipe Lz (compR_C (fl t))) + ‖F‖ :=
            add_le_add s2 hF_timeL2_le
        _ ≤ timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t)) +
              gradv_L2L2 + 2 * vr_L2L2 + ‖F‖ := by
            rw [timeL2_const_mul (by norm_num : (0 : ℝ) ≤ 2)]
            exact add_le_add (add_le_add s3 le_rfl) le_rfl
        _ ≤ 3 * ν * v_L2H2 + μ * v_L2L2 + gradv_L2L2 + 2 * vr_L2L2 + ‖F‖ :=
            add_le_add (add_le_add (add_le_add s4' le_rfl) le_rfl) le_rfl
    have hnn_all : 0 ≤ ν * v_L2H2 ∧ 0 ≤ μ * v_L2L2 ∧ 0 ≤ gradv_L2L2 ∧ 0 ≤ vr_L2L2 ∧ 0 ≤ ‖F‖ :=
      ⟨mul_nonneg hν.le ENNReal.toReal_nonneg, mul_nonneg hμ ENNReal.toReal_nonneg,
       ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, norm_nonneg F⟩
    nlinarith [h1, h2, hC, hL, hnn_all.1, hnn_all.2.1, hnn_all.2.2.1, hnn_all.2.2.2.1, hnn_all.2.2.2.2]
  · have h1 := timeL2_le_of_ae_le hdt_rz_mem hrhs2_mem hdt_rz_ae_bd
    have h2 : timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
        (1 + 4 * Lz) * (normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))) +
          normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t)))) +
        2 * normL2Pipe Lz (compR_C (fl t)) + 2 * ‖F t‖) ≤
        3 * ν * v_L2H2 + μ * v_L2L2 + (1 + 4 * Lz) * dzvrz_L2 + 2 * vr_L2L2 + 2 * ‖F‖ := by
      have s1 := timeL2_add_le ((((hw_H2_mem.const_mul (3 * ν)).add (hfl_mem.const_mul μ)).add
        ((hdzvr_mem.add hdzvz_mem).const_mul (1 + 4 * Lz))).add (hvr_mem.const_mul (2 : ℝ))) (hF_mem.const_mul (2 : ℝ))
      have s2 := timeL2_add_le (((hw_H2_mem.const_mul (3 * ν)).add (hfl_mem.const_mul μ)).add
        ((hdzvr_mem.add hdzvz_mem).const_mul (1 + 4 * Lz))) (hvr_mem.const_mul (2 : ℝ))
      have s3 := timeL2_add_le ((hw_H2_mem.const_mul (3 * ν)).add (hfl_mem.const_mul μ))
        ((hdzvr_mem.add hdzvz_mem).const_mul (1 + 4 * Lz))
      have s4 := timeL2_add_le (hw_H2_mem.const_mul (3 * ν)) (hfl_mem.const_mul μ)
      have s4' : timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t)) ≤
          3 * ν * v_L2H2 + μ * v_L2L2 := by
        rw [timeL2_const_mul (by positivity : 0 ≤ 3 * ν), timeL2_const_mul hμ] at s4
        exact s4
      have s5' : timeL2 T (fun t => (1 + 4 * Lz) * (normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))) +
          normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t))))) ≤ (1 + 4 * Lz) * dzvrz_L2 := by
        rw [timeL2_const_mul (by positivity : 0 ≤ 1 + 4 * Lz)]
        exact mul_le_mul_of_nonneg_left (timeL2_add_le hdzvr_mem hdzvz_mem) (by positivity)
      have sF' : timeL2 T (fun t => 2 * ‖F t‖) ≤ 2 * ‖F‖ := by
        rw [timeL2_const_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left hF_timeL2_le (by norm_num)
      calc timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
              (1 + 4 * Lz) * (normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))) +
                normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t)))) +
              2 * normL2Pipe Lz (compR_C (fl t)) + 2 * ‖F t‖)
          ≤ timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
              (1 + 4 * Lz) * (normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))) +
                normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t)))) +
              2 * normL2Pipe Lz (compR_C (fl t))) + timeL2 T (fun t => 2 * ‖F t‖) := s1
        _ ≤ timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t) +
              (1 + 4 * Lz) * (normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))) +
                normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t))))) +
              timeL2 T (fun t => 2 * normL2Pipe Lz (compR_C (fl t))) + 2 * ‖F‖ :=
            add_le_add s2 sF'
        _ ≤ timeL2 T (fun t => 3 * ν * normH2Pipe Lz (w t) + μ * normL2Pipe Lz (fl t)) +
              (1 + 4 * Lz) * dzvrz_L2 + 2 * vr_L2L2 + 2 * ‖F‖ := by
            rw [timeL2_const_mul (by norm_num : (0 : ℝ) ≤ 2)]
            exact add_le_add (add_le_add (s3.trans (add_le_add le_rfl s5')) le_rfl) le_rfl
        _ ≤ 3 * ν * v_L2H2 + μ * v_L2L2 + (1 + 4 * Lz) * dzvrz_L2 + 2 * vr_L2L2 + 2 * ‖F‖ :=
            add_le_add (add_le_add (add_le_add s4' le_rfl) le_rfl) le_rfl
    have hnn_all : 0 ≤ ν * v_L2H2 ∧ 0 ≤ μ * v_L2L2 ∧ 0 ≤ dzvrz_L2 ∧ 0 ≤ vr_L2L2 ∧ 0 ≤ ‖F‖ :=
      ⟨mul_nonneg hν.le ENNReal.toReal_nonneg, mul_nonneg hμ ENNReal.toReal_nonneg,
       add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, norm_nonneg F⟩
    nlinarith [h1, h2, hC, hL, hnn_all.1, hnn_all.2.1, hnn_all.2.2.1, hnn_all.2.2.2.1, hnn_all.2.2.2.2]

end PipePoiseuille
