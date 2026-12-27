-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Disk
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Hölder bounds on the physical products in Theorem 1.3
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff ENNReal

lemma advect_le (u v : Space3 → Space3) (x : Space3) :
    ‖advect3R u v x‖ ≤ ‖u x‖ * ‖derivativeField v x‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma product_bound {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 2] {Lz : ℝ} {u v : Space3 → Space3}
    {F : Lp Space3 2 (pipeMeasure Lz)} (hu : MemLp u p (pipeMeasure Lz))
    (hv : MemLp (derivativeField v) q (pipeMeasure Lz))
    (h : ∀ᵐ x ∂pipeMeasure Lz, ‖F x‖ ≤ ‖advect3R u v x‖) :
    ‖F‖ ≤ normLpPipe Lz p u * normLpPipe Lz q (derivativeField v) := by
  let a := fun x => ‖u x‖
  have h₁ : ∀ᵐ x ∂pipeMeasure Lz, ‖F x‖ ≤ ‖(a • derivativeField v) x‖ := by
    filter_upwards [h] with x hx
    simpa [a,norm_smul] using hx.trans (advect_le u v x)
  have h₂ := (eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable F) h₁).trans
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := p) (q := q) (by norm_num))
  rw [eLpNorm_norm u hu.aestronglyMeasurable] at h₂
  unfold normLpPipe
  rw [Lp.norm_def,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.ne hv.ne) h₂

lemma holder_six_three : ENNReal.HolderTriple 6 3 2 := by
  constructor
  have hn : (6 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have hm : (3 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have hp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hn,hm⟩),← ENNReal.ofReal_toReal hp,
    ENNReal.toReal_add hn hm]
  norm_num

lemma spatial_holder {Lz μ T K R Z : ℝ} {u : ℝ → Space3 → Space3}
    {g b v d p q r : TimeL2 ℝ} {F : TimeL2 (Lp Space3 2 (pipeMeasure Lz))}
    (hm : 0 ≤ μ) (hK : 0 ≤ K) (hR : 0 ≤ R) (hZ : 0 ≤ Z)
    (hs : PhysicalLow Lz μ T u K R Z g b v d) (h : ProductSlices Lz μ T u p q r F)
    (hzero : ∀ᵐ t : ℝ, t ∉ Ioo (0 : ℝ) T → p t = 0 ∧ q t = 0 ∧ r t = 0) :
    ∀ᵐ t : ℝ, ‖p t‖ ≤ ‖v t‖ * ‖g t‖ ∧ ‖q t‖ ≤ K * (R + Z) * ‖d t‖ ∧
      ‖r t‖ ≤ K * (R + Z) * ‖v t‖ := by
  filter_upwards [hs,h,hzero] with t hi ht hz
  split at ht
  · rename_i htime
    obtain ⟨_,hw,hD₂,hD₃,hM,hB,hg,_,hv,hd,hm₁,hm₂⟩ := hi htime
    obtain ⟨P,Q,S,hP,hQ,hS,he⟩ := ht
    rw [← hP,← hQ,← hS,hv,hg,hd]
    refine ⟨product_bound hw hD₂ ?_, ?_, ?_⟩
    · filter_upwards [he] with x hx
      rw [hx.2.1,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hm htime.1.le)))
    · have := holder_six_three
      exact (product_bound hM hD₃ (F := Q) (he.mono fun _ hx => (congrArg norm hx.2.2.1).le)).trans
        (mul_le_mul_of_nonneg_right hm₁ ENNReal.toReal_nonneg)
    · rw [mul_comm (K * (R + Z)) (normLinfPipe _ _)]
      exact (product_bound hw hB (F := S) (he.mono fun _ hx => (congrArg norm hx.2.2.2).le)).trans
        (mul_le_mul_of_nonneg_left hm₂ ENNReal.toReal_nonneg)
  · rename_i htime
    obtain ⟨hp,hq,hr⟩ := hz htime
    rw [hp,hq,hr,norm_zero]
    exact ⟨by positivity,by positivity,by positivity⟩

end PipePoiseuille
