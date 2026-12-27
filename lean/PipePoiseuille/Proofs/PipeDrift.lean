-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StaticInverse

/-!
# The transport and lift terms preserve zero axial mean
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {u v : Space3 → Space3C}

lemma derivative_mean (hL : 0 < Lz) (hu : InH10Pipe Lz u) :
    ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (weakDerivPipe Lz 2 u) x = 0 := by
  apply (meanFree_iff hL (hu.1.weak 2).2.1.coeFn_toLp).mp
  change (hu.1.weak 2).2.1.toLp _ ∈ (meanFree Lz : Set (PipeVelocity Lz))
  rw [← (meanFree_closed Lz).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w,hw,he⟩ := hu.2 ε hε
  have hd := smooth_weak hL hw.1 2
  refine ⟨hd.2.1.toLp _,(meanFree_iff hL hd.2.1.coeFn_toLp).mpr ?_,?_⟩
  · filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
    obtain ⟨_,hz⟩ := axial_periodic_derivative (Lz := Lz) (x := mkSpace2 (x 0) (x 1)) hx.1
      hw.1.1.contDiffOn hw.1.2
    rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at hz
    exact (congrArg (Lz⁻¹ • ·) hz).trans (smul_zero _)
  · rw [dist_comm]
    exact (le_max_right _ _).trans_lt ((test_distance hL hu.1 hw 2).trans_lt he)

private def liftAt (x : Space3) : Space3C →L[ℂ] Space3C :=
  let e := fun i => (PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : Space3C →L[ℂ] ℂ)
  ((-2 : ℂ) • ((x 0 : ℂ) • e 0 + (x 1 : ℂ) • e 1)).smulRight (mkSpace3C 0 0 1)

private lemma lift_eq (x : Space3) (u : Space3 → Space3C) (z : ℝ) :
    liftField u (mkSpace3 (x 0) (x 1) z) = liftAt x (u (mkSpace3 (x 0) (x 1) z)) := by
  ext j
  fin_cases j <;> simp [liftField,liftAt,WfieldC,mkSpace3C,mkSpace3]
  ring

lemma lift_l2 (hu : MemLp u 2 (pipeMeasure Lz)) : MemLp (liftField u) 2 (pipeMeasure Lz) := by
  let P := (ContinuousLinearMap.id ℂ ℂ).smulRight (mkSpace3C 0 0 (-2))
  have hm := P.comp_memLp' (cylindrical_mem hu).2.2
  apply hm.ae_eq
  filter_upwards with x
  ext i
  fin_cases i <;> simp [liftField,P,mkSpace3C,mul_comm]

lemma drift_mem (hu : InDomainLnu Lz u) : MemLp (driftField Lz u) 2 (pipeMeasure Lz) := by
  unfold driftField
  simp only [Complex.coe_smul]
  exact (base_product_l2 (hu.1.2 2).1).add (lift_l2 hu.1.1.1)

lemma drift_mean (hL : 0 < Lz) (hu : InDomainLnu Lz u) (hh : InHPipeC Lz u) :
    ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (driftField Lz u) x = 0 := by
  have h₁ := base_product_l2 (hu.1.2 2).1
  have h₂ := lift_l2 hh.1.1
  filter_upwards [axial_mix h₁ h₂ 1 1,hh.2,derivative_mean hL hu.2.1,pipe_slice_ae hh.1.1]
    with x hx hy hz hi
  have he : driftField Lz u = poiseuilleV • weakDerivPipe Lz 2 u + liftField u := by
    funext y
    rw [driftField,Complex.coe_smul]
    rfl
  simp only [one_smul] at hx
  rw [he,hx]
  have ht : axialMeanC Lz (poiseuilleV • weakDerivPipe Lz 2 u) x =
      poiseuilleV x • axialMeanC Lz (weakDerivPipe Lz 2 u) x := by
    unfold axialMeanC
    change Lz⁻¹ • (∫ z in Ioo 0 Lz, poiseuilleV x • weakDerivPipe Lz 2 u (mkSpace3 (x 0) (x 1) z)) = _
    rw [integral_smul,smul_comm]
  have hl : axialMeanC Lz (liftField u) x = liftAt x (axialMeanC Lz u x) := by
    unfold axialMeanC
    simp_rw [lift_eq x u]
    rw [(liftAt x).integral_comp_comm hi,(liftAt x).map_smul_of_tower]
  rw [ht,hl,hy,hz,smul_zero,map_zero,add_zero]

lemma drift_diff (hL : 0 < Lz) (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) :
    ∀ᵐ x ∂pipeMeasure Lz, driftField Lz (u-v) x = driftField Lz u x - driftField Lz v x := by
  filter_upwards [weak_mix hL hu hv 1 (-1) 2] with x hx
  have hl := lift_mix u v 1 (-1) x
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at hl hx
  simp only [driftField,liftField,hx,hl,smul_sub]
  abel

end PipePoiseuille
