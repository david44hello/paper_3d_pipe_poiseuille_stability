-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.MeanDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.LinearCombination

/-!
# Commutation of the pipe Laplacian with the axial mean

Differentiate the scalar line integral twice horizontally. The axial
second derivative integrates to zero by periodicity of the first.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

lemma axial_periodic_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x : Space2} {u : Space3 → F} {Lz : ℝ} (hx : x ∈ Disk)
    (hu : ContDiffOn ℝ ∞ u PipeOpen) (hp : IsAxialPeriodic Lz u) :
    IntervalIntegrable (fun z => partial3 2 u (axialLine x z)) volume (0 : ℝ) Lz ∧
    (∫ z in (0 : ℝ)..Lz, partial3 2 u (axialLine x z)) = 0 := by
  have hcont : Continuous (fun z => partial3 2 u (axialLine x z)) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hz := pipeOpen_isOpen.mem_nhds (axialLine_inside hx z)
    have hc := (hu.contDiffAt hz).continuousAt_fderiv (by simp)
    exact (hc.comp (axialLine_deriv x z).continuousAt).clm_apply continuousAt_const
  have hint : IntervalIntegrable (fun z => partial3 2 u (axialLine x z)) volume 0 Lz :=
    hcont.intervalIntegrable 0 Lz
  refine ⟨hint, ?_⟩
  have hd (z : ℝ) : HasDerivAt (fun s => u (axialLine x s)) (partial3 2 u (axialLine x z)) z := by
    have hz := pipeOpen_isOpen.mem_nhds (axialLine_inside hx z)
    exact ((hu.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
      (axialLine_deriv x z)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hint]
  have he : shiftZ Lz (axialLine x 0) = axialLine x Lz := by
    change mkSpace3 (x 0) (x 1) (0 + Lz) = _
    rw [zero_add]
    rfl
  rw [← he, hp, sub_self]

lemma disk_isOpen : IsOpen Disk := by
  apply isOpen_lt _ continuous_const
  fun_prop

def embedDisk : Space2 →L[ℝ] Space3 :=
  ({ toFun := fun x => axialLine x 0
     map_add' := by intro x y; ext i; fin_cases i <;> simp [axialLine,mkSpace3]
     map_smul' := by intro a x; ext i; fin_cases i <;> simp [axialLine,mkSpace3] } :
    Space2 →ₗ[ℝ] Space3).toContinuousLinearMap

lemma axialLine_add (x : Space2) (z : ℝ) :
    axialLine x z = embedDisk x + z • basis3 2 := by
  ext i
  fin_cases i <;> simp [embedDisk,basis3,axialLine,mkSpace3]

lemma embedDisk_basis (i : Fin 2) : embedDisk (basis2 i) = basis3 i.castSucc := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [embedDisk,basis2,basis3,axialLine,mkSpace3]

lemma axialLine_joint : Continuous (fun p : Space2 × ℝ => axialLine p.1 p.2) := by
  simp_rw [axialLine_add]
  fun_prop

variable {Lz : ℝ} {x : Space2} {f : Space3 → ℝ}

lemma partial3_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Space3 → F} (hu : ContDiffOn ℝ ∞ u PipeOpen) (i : Fin 3) :
    ContDiffOn ℝ ∞ (partial3 i u) PipeOpen :=
  (hu.fderiv_of_isOpen pipeOpen_isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma partial3_periodic {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Space3 → F} (hp : IsAxialPeriodic Lz u) (i : Fin 3) :
    IsAxialPeriodic Lz (partial3 i u) := by
  have he (y : Space3) : shiftZ Lz y = y + mkSpace3 0 0 Lz := by
    ext j
    fin_cases j <;> simp [shiftZ,mkSpace3]
  have hf : (fun y => u (y + mkSpace3 0 0 Lz)) = u := by
    funext y
    rw [← he, hp]
  intro y
  unfold partial3
  rw [he, ← fderiv_comp_add_right, hf]

lemma lineMean_partial (hL : 0 < Lz) (hx : x ∈ Disk) (hf : ContDiffOn ℝ ∞ f PipeOpen)
    (i : Fin 2) :
    partial2 i (fun y => lineMean Lz y f) x = lineMean Lz x (partial3 i.castSucc f) := by
  let d := fun y z => (fderiv ℝ f (axialLine y z)).comp embedDisk
  have hm : MapsTo (fun p : Space2 × ℝ => axialLine p.1 p.2) (Disk ×ˢ univ) PipeOpen :=
    fun p hp => hp.1
  have hc (y : Space2) (hy : y ∈ Disk) : Continuous (fun z => f (axialLine y z)) :=
    (hf.continuousOn.comp axialLine_joint.continuousOn hm).comp_continuous
      (continuous_const.prodMk continuous_id) (fun z => ⟨hy,mem_univ _⟩)
  have hdc : ContinuousOn (fun p : Space2 × ℝ => d p.1 p.2) (Disk ×ˢ univ) :=
    ((hf.continuousOn_fderiv_of_isOpen pipeOpen_isOpen (by simp)).comp
      axialLine_joint.continuousOn hm).clm_comp continuousOn_const
  have hd (y : Space2) (hy : y ∈ Disk) (z : ℝ) :
      HasFDerivAt (fun a => f (axialLine a z)) (d y z) y := by
    have ha : HasFDerivAt (fun a => axialLine a z) embedDisk y := by
      simp_rw [axialLine_add]
      exact embedDisk.hasFDerivAt.add_const _
    exact ((hf.contDiffAt (pipeOpen_isOpen.mem_nhds (axialLine_inside hy z))).differentiableAt
      (by simp)).hasFDerivAt.comp y ha
  have hm' := (integrate_slice_derivative disk_isOpen Lz hx
    (f := fun y z => f (axialLine y z)) (df := d) hc hdc hd).const_smul Lz⁻¹
  have hct : Continuous (d x) :=
    hdc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx,mem_univ _⟩)
  have hi : IntegrableOn (d x) (Ioo 0 Lz) :=
    hct.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold partial2 lineMean
  simp_rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, ← smul_eq_mul]
  erw [hm'.fderiv, smul_apply, ContinuousLinearMap.integral_apply hi]
  simp only [d, ContinuousLinearMap.comp_apply, embedDisk_basis, partial3]

lemma lineMean_second (hL : 0 < Lz) (hx : x ∈ Disk) (hf : ContDiffOn ℝ ∞ f PipeOpen)
    (i : Fin 2) :
    partial2 i (partial2 i (fun y => lineMean Lz y f)) x =
      lineMean Lz x (partial3 i.castSucc (partial3 i.castSucc f)) := by
  have he : partial2 i (fun y => lineMean Lz y f) =ᶠ[𝓝 x]
      (fun y => lineMean Lz y (partial3 i.castSucc f)) := by
    filter_upwards [disk_isOpen.mem_nhds hx] with y hy using lineMean_partial hL hy hf i
  rw [← lineMean_partial hL hx (partial3_smooth hf i.castSucc) i]
  exact congrArg (fun d : Space2 →L[ℝ] ℝ => d (basis2 i)) (he.fderiv_eq (𝕜 := ℝ))

lemma axialLine_integrable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Space3 → F}
    (hx : x ∈ Disk) (hg : ContinuousOn g PipeOpen) :
    IntervalIntegrable (fun z => g (axialLine x z)) volume 0 Lz := by
  have hc : Continuous (fun z => axialLine x z) :=
    continuous_iff_continuousAt.mpr (fun z => (axialLine_deriv x z).continuousAt)
  exact (hg.comp_continuous hc (axialLine_inside hx)).intervalIntegrable _ _

lemma zeroMode_line {u : Space3 → Space3} (hL : 0 < Lz) (hx : x ∈ Disk)
    (hu : ContinuousOn u PipeOpen) :
    zeroModeAxial Lz u x = lineMean Lz x (axialComponent u) := by
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 2
  change e (Lz⁻¹ • ∫ z in Ioo 0 Lz, u (axialLine x z)) =
    Lz⁻¹ * ∫ z in (0 : ℝ)..Lz, e (u (axialLine x z))
  rw [map_smul, smul_eq_mul, e.intervalIntegral_comp_comm (axialLine_integrable hx hu),
    intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]

theorem laplacian_mean {u : Space3 → Space3} (hL : 0 < Lz) (hx : x ∈ Disk)
    (hu : ContDiffOn ℝ ∞ u PipeOpen) (hp : IsAxialPeriodic Lz u) :
    IntervalIntegrable (fun z => axialComponent (lap3R u) (axialLine x z)) volume 0 Lz ∧
    lineMean Lz x (axialComponent (lap3R u)) = lap2R (zeroModeAxial Lz u) x := by
  let f := axialComponent u
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 2
  have hf : ContDiffOn ℝ ∞ f PipeOpen := e.contDiff.comp_contDiffOn hu
  have hper : IsAxialPeriodic Lz f := fun y => congrArg e (hp y)
  let D := fun i => partial3 i (partial3 i f)
  have hi (i : Fin 3) : IntervalIntegrable (fun z => D i (axialLine x z)) volume 0 Lz :=
    axialLine_integrable hx (partial3_smooth (partial3_smooth hf i) i).continuousOn
  have hsum : axialComponent (lap3R u) = fun y => D 0 y + D 1 y + D 2 y := by
    funext y
    change (∑ i : Fin 3, D i y) = _
    rw [Fin.sum_univ_three]
  obtain ⟨_, hz⟩ := axial_periodic_derivative hx (partial3_smooth hf 2) (partial3_periodic hper 2)
  have he (i : Fin 2) : partial2 i (partial2 i (zeroModeAxial Lz u)) x =
      lineMean Lz x (D i.castSucc) := by
    have hE : zeroModeAxial Lz u =ᶠ[𝓝 x] (fun y => lineMean Lz y f) := by
      filter_upwards [disk_isOpen.mem_nhds hx] with y hy using zeroMode_line hL hy hu.continuousOn
    have h₁ : partial2 i (zeroModeAxial Lz u) =ᶠ[𝓝 x] partial2 i (fun y => lineMean Lz y f) := by
      filter_upwards [hE.eventuallyEq_nhds] with y hy
      exact congrArg (fun d : Space2 →L[ℝ] ℝ => d (basis2 i)) (hy.fderiv_eq (𝕜 := ℝ))
    exact (congrArg (fun d : Space2 →L[ℝ] ℝ => d (basis2 i)) (h₁.fderiv_eq (𝕜 := ℝ))).trans
      (lineMean_second hL hx hf i)
  rw [hsum]
  refine ⟨((hi 0).add (hi 1)).add (hi 2), ?_⟩
  unfold lap2R
  rw [Fin.sum_univ_two, he, he]
  unfold lineMean
  rw [intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
    intervalIntegral.integral_add (hi 0) (hi 1)]
  change (∫ z in (0 : ℝ)..Lz, D 2 (axialLine x z)) = 0 at hz
  rw [hz, add_zero, mul_add]
  rfl

end PipePoiseuille
