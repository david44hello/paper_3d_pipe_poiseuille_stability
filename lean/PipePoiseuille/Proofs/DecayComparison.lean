-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ExponentAudit

/-!
# Comparison of the two right hand sides in Theorem 1.2

The factor two appears upon bounding both summands by the larger one.
At time zero the smaller summand is still positive for nonzero data.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille

theorem linfty_comparison {ν μ c C t a ε : ℝ}
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hm : c * ν ≤ μ) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hs : a ≤ ε * ν ^ (135 / 32 : ℝ)) :
    C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c * ν * t)) +
      ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * a ≤
    (2 * C) * ε * ν ^ (41 / 16 : ℝ) * Real.exp (-(c * ν * t)) := by
  have hpow : ν ^ (-(53 / 32 : ℝ)) * ν ^ (135 / 32 : ℝ) = ν ^ (41 / 16 : ℝ) := by
    rw [← Real.rpow_add hn]; norm_num
  have hν := rpow_neg_le_rpow_neg hn hn1 (by norm_num : (1 : ℝ) ≤ 53 / 32)
  have he : Real.exp (-μ * t) ≤ Real.exp (-(c * ν * t)) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hm ht])
  let z := ν ^ (-(53 / 32 : ℝ)) * Real.exp (-(c * ν * t))
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    _ ≤ C * (z + z) * (ε * ν ^ (135 / 32 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hν (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hn.le _))) hc) hs ha (by positivity)
    _ = _ := by unfold z; rw [← hpow]; ring

/-- At threshold equality and time zero the same constant
cannot compare the right hand sides even at the scalar level. -/
theorem no_single_constant {C ε ν : ℝ} (hc : 0 < C) (he : 0 < ε) (hn : 0 < ν) :
    C * ε * ν ^ (41 / 16 : ℝ) <
      C * (ν ^ (-(1 : ℝ)) + ν ^ (-(53 / 32 : ℝ))) * (ε * ν ^ (135 / 32 : ℝ)) := by
  have hpow : ν ^ (-(53 / 32 : ℝ)) * ν ^ (135 / 32 : ℝ) = ν ^ (41 / 16 : ℝ) := by
    rw [← Real.rpow_add hn]; norm_num
  rw [← hpow]
  linarith only [show 0 < C * ν ^ (-(1 : ℝ)) * ε * ν ^ (135 / 32 : ℝ) by positivity]

end PipePoiseuille
