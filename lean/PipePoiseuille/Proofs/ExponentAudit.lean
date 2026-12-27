-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Exact Rational Exponent Closure and Real-Power Algebra (Sections 3--5)

Mechanizes every fractional exponent identity and inequality in Theorems 1.1, 1.2, and 1.3
(matching the exact rational audit of the paper):
- Section 3 resolvent & semigroup exponents (`5/8`, `27/32`, `5/4`, `17/16`, `33/16`, `37/16`),
- Section 4 space--time Stokes hierarchy exponents (`9/8`, `7/4`, `25/16`, `33/16`, `41/16`,
  `53/32`, `69/32`, `119/64`, `51/32`, `151/64`, `131/48`),
- Section 5 zero-mode and nonlinear bootstrap exponents (`105/32`, `119/32`, `151/32`, `167/32`,
  `137/32`, `121/32`, Route 2 bottleneck `135/32`, Route 1 bottleneck `45/8`).
-/

@[expose] public section

namespace PipePoiseuille

/-! ## Real Power Monotonicity and Combination Helpers for `0 < ν ≤ 1` -/

lemma rpow_le_rpow_of_le_one {ν a b : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hab : a ≤ b) :
    ν ^ b ≤ ν ^ a :=
  Real.rpow_le_rpow_of_exponent_ge hν0 hν1 hab

lemma rpow_neg_le_rpow_neg {ν a b : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hab : a ≤ b) :
    ν ^ (-a) ≤ ν ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_ge hν0 hν1 (neg_le_neg hab)

lemma rpow_neg_mul {ν a b : ℝ} (hν0 : 0 < ν) :
    ν ^ (-a) * ν ^ (-b) = ν ^ (-(a + b)) := by
  rw [← Real.rpow_add hν0]
  ring_nf

lemma rpow_mul_rpow {ν a b : ℝ} (hν0 : 0 < ν) :
    ν ^ a * ν ^ b = ν ^ (a + b) :=
  (Real.rpow_add hν0 a b).symm

lemma rpow_pow_real {ν a b : ℝ} (hν0 : 0 < ν) :
    (ν ^ a) ^ b = ν ^ (a * b) :=
  (Real.rpow_mul hν0.le a b).symm

lemma rpow_neg_pos {ν a : ℝ} (hν0 : 0 < ν) : 0 < ν ^ (-a) :=
  Real.rpow_pos_of_pos hν0 (-a)

lemma rpow_one_le_of_nonpos {ν a : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (ha : 0 ≤ a) :
    1 ≤ ν ^ (-a) := by
  simpa using rpow_neg_le_rpow_neg hν0 hν1 ha

lemma rpow_le_one_of_nonneg {ν a : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (ha : 0 ≤ a) :
    ν ^ a ≤ 1 := by
  simpa using rpow_le_rpow_of_le_one hν0 hν1 ha

/-! ## Section 3 Resolvent and Semigroup Exponent Identities -/

theorem exp_sec3_low_mode :
    (5 / 8 : ℚ) + (1 / 4 : ℚ) * (7 / 8 : ℚ) = 27 / 32 := by norm_num

theorem exp_sec3_interm_mode :
    (1 / 2 : ℚ) + (5 / 4 - 1 / 16 : ℚ) = 27 / 16 := by norm_num

theorem exp_sec3_dz_box :
    (5 / 8 : ℚ) + (1 / 2 : ℚ) * (7 / 8 : ℚ) = 17 / 16 := by norm_num

theorem exp_sec3_param_rz :
    (13 / 8 : ℚ) + (1 / 2 : ℚ) * (7 / 8 : ℚ) = 33 / 16 := by norm_num

theorem exp_sec3_param_low :
    (13 / 8 : ℚ) + (1 / 4 : ℚ) * (1 + 7 / 8 : ℚ) = 67 / 32 ∧ (67 / 32 : ℚ) ≤ 37 / 16 := by
  norm_num

theorem exp_sec3_param_interm :
    (1 / 2 : ℚ) + 33 / 8 = 37 / 8 := by norm_num

theorem exp_sec3_semigroup_energy :
    (37 / 8 : ℚ) - 1 / 2 = 33 / 8 := by norm_num

/-! ## Section 4 Space--Time Stokes Hierarchy Exponent Identities -/

theorem exp_sec4_level1_mu :
    (2 : ℚ) * (27 / 32 : ℚ) - 1 / 2 = 19 / 16 ∧ (19 / 16 : ℚ) ≤ 5 / 4 := by norm_num

theorem exp_sec4_level2_stokes :
    (1 / 3 : ℚ) + (4 / 3 : ℚ) * (17 / 16 : ℚ) + (2 / 3 : ℚ) * (9 / 8 : ℚ) = 5 / 2 := by
  norm_num

theorem exp_sec4_dz_mu :
    (2 : ℚ) * (9 / 8 : ℚ) - 1 / 2 = 7 / 4 ∧ (7 / 4 : ℚ) ≤ 17 / 8 := by norm_num

theorem exp_sec4_dt_forcing :
    (1 : ℚ) + (9 / 8 : ℚ) = 17 / 8 := by norm_num

theorem exp_sec4_elliptic_and_interp :
    (1 : ℚ) + 17 / 16 = 33 / 16 ∧
    (1 : ℚ) + 25 / 16 = 41 / 16 ∧
    ((5 / 4 : ℚ) + 33 / 16) / 2 = 53 / 32 ∧
    ((7 / 4 : ℚ) + 41 / 16) / 2 = 69 / 32 ∧
    (1 / 4 : ℚ) * (5 / 4) + (3 / 4) * (33 / 16) = 119 / 64 ∧
    (1 / 4 : ℚ) * (9 / 8) + (3 / 4) * (7 / 4) = 51 / 32 ∧
    (1 / 4 : ℚ) * (7 / 4) + (3 / 4) * (41 / 16) = 151 / 64 := by
  norm_num

theorem exp_sec4_H1_route :
    (1 / 3 : ℚ) + 2 * (41 / 16 : ℚ) = 131 / 24 ∧
    (131 / 24 : ℚ) / 2 = 131 / 48 ∧
    (1 : ℚ) + 33 / 8 ≤ 131 / 24 := by
  norm_num

/-! ## Section 5 Route 2 (`H³`, `β = 135/32`) Exact Rational Closure -/

theorem exp_sec5_zero_modes :
    (53 / 32 : ℚ) + 9 / 8 = 89 / 32 ∧
    (1 / 2 : ℚ) + 89 / 32 = 105 / 32 ∧
    (17 / 16 : ℚ) + 69 / 32 = 103 / 32 ∧
    (53 / 32 : ℚ) + 25 / 16 = 103 / 32 ∧
    (1 / 2 : ℚ) + 103 / 32 = 119 / 32 ∧
    (1 : ℚ) + 119 / 32 = 151 / 32 ∧
    (3 / 2 : ℚ) + 119 / 32 = 167 / 32 ∧
    max ((53 / 32 : ℚ) + 7 / 4) ((119 / 64 : ℚ) + 51 / 32) = 221 / 64 ∧
    max ((1 : ℚ) + 105 / 32) ((1 / 2 : ℚ) + 221 / 64) = 137 / 32 ∧
    max ((137 / 32 : ℚ) - 1 / 2) (max ((1 / 2 : ℚ) + 105 / 32) (221 / 64 : ℚ)) = 121 / 32 := by
  norm_num

/-- Every single nonlinear product and bootstrap requirement in Route 2 (`H³`) is bounded
    by the exact bottleneck `β = 135 / 32`. -/
theorem exp_route2_bottleneck :
    -- 1. ne * ne in ‖h‖_{L² H²}
    (53 / 32 : ℚ) + 41 / 16 = 135 / 32 ∧
    (119 / 64 : ℚ) + 151 / 64 = 135 / 32 ∧
    -- 2. 0 * ne in ‖h‖_{L² H²}
    (1 : ℚ) + 41 / 16 = 57 / 16 ∧ (57 / 16 : ℚ) ≤ 135 / 32 ∧
    ((137 / 32 : ℚ) + 41 / 16) / 2 ≤ 135 / 32 ∧
    ((151 / 32 : ℚ) + 41 / 16) = 233 / 32 ∧
    ((167 / 32 : ℚ) + 53 / 32) = 220 / 32 ∧ (220 / 32 : ℚ) ≤ 233 / 32 ∧
    (233 / 32 : ℚ) / 2 ≤ 135 / 32 ∧
    -- 3. ν ‖∂_t h‖_{L² L²}
    (103 / 32 : ℚ) - 1 ≤ 135 / 32 ∧
    ((121 / 32 : ℚ) + 119 / 64 - 1) / 2 ≤ 135 / 32 ∧
    ((53 / 32 : ℚ) + 121 / 32 - 1) / 2 ≤ 135 / 32 ∧
    ((137 / 32 : ℚ) + 25 / 16 - 1) / 2 ≤ 135 / 32 ∧
    ((25 / 16 : ℚ) + 151 / 32 - 1) / 2 ≤ 135 / 32 ∧
    ((53 / 32 : ℚ) + 119 / 32 + 1 / 2 - 1) / 2 ≤ 135 / 32 ∧
    -- 4. ν^{17/16} ‖h‖_{L^∞ L²}
    (53 / 32 : ℚ) + 5 / 4 - 17 / 16 ≤ 135 / 32 ∧
    ((137 / 32 : ℚ) + 5 / 4 - 17 / 16) / 2 ≤ 135 / 32 ∧
    -- 5. Zero-mode & L^∞ spare powers
    (135 / 32 : ℚ) - 105 / 32 = 30 / 32 ∧
    (135 / 32 : ℚ) - 57 / 16 = 21 / 32 ∧
    2 * (135 / 32 : ℚ) - 233 / 32 = 37 / 32 ∧
    (135 / 32 : ℚ) - 53 / 32 = 41 / 16 := by
  norm_num

/-! ## Section 5 Route 1 (Pure `H¹`, `β = 45/8`) Exact Rational Closure -/

/-- Every single nonlinear product and bootstrap requirement in Route 1 (pure `H¹`) is bounded
    by the exact bottleneck `β = 45 / 8`. -/
theorem exp_route1_bottleneck :
    (1 / 2 : ℚ) + (1 / 2) * (33 / 16) + (3 / 2) * (131 / 48) = 45 / 8 ∧
    (1 : ℚ) + 1 / 2 + (1 / 2) * (33 / 16) + (1 / 2) * (131 / 48) = 187 / 48 ∧
    (2 : ℚ) + (1 / 2) * (33 / 16) + (3 / 2) * (131 / 48) +
      1 / 2 + (1 / 2) * (33 / 16) + (1 / 2) * (131 / 48) = 481 / 48 ∧
    (1 : ℚ) + (1 / 2) * (33 / 16) + (3 / 2) * (131 / 48) = 49 / 8 ∧
    (2 : ℚ) + (1 / 2) * (33 / 16) + (3 / 2) * (131 / 48) = 57 / 8 ∧
    2 * (45 / 8 : ℚ) - 49 / 8 = 41 / 8 ∧
    (45 / 8 : ℚ) - 187 / 48 = 83 / 48 ∧
    2 * (45 / 8 : ℚ) - 481 / 48 = 59 / 48 ∧
    (49 / 8 : ℚ) - 45 / 8 = 1 / 2 ∧
    (57 / 8 : ℚ) - 45 / 8 = 3 / 2 := by
  norm_num

end PipePoiseuille
