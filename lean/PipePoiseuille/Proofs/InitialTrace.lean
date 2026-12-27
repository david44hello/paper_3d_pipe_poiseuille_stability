-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Energy
public import PipePoiseuille.Proofs.OrbitTransfer
public import Mathlib.Tactic.Linarith

/-!
# The nonzero initial trace in the H³ bootstrap
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

lemma start_H3_bootstrap {a u C X ε ν : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (hc : 1 ≤ C) (hn : 0 < ν) (hn1 : ν ≤ 1) (he : 0 < ε)
    (hε : ε ≤ 1 / (32 * C)) (hua : u ≤ a) (hs : a ≤ ε * ν ^ (135 / 32 : ℝ))
    (hx : X ≤ u + 3 * C * u ^ 2) : X < 3 / 2 * a := by
  have hc0 := zero_le_one.trans hc
  have hsmall : a ≤ ε := hs.trans
    (mul_le_of_le_one_right he.le (Real.rpow_le_one hn.le hn1 (by norm_num)))
  have hca : C * a ≤ 1 / 32 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 32 * C)).mp hε
    linarith only [h₁, mul_le_mul_of_nonneg_left hsmall hc0]
  have hq : C * u ^ 2 ≤ C * a ^ 2 := by gcongr
  linarith only [hx, hq, hua, ha, mul_le_mul_of_nonneg_right hca ha.le]

end PipePoiseuille
