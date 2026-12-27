-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Section4And5Core

/-!
# Section 4 Quantitative Hierarchy (Proposition 4.3 Level 1 & Level 2, Theorem 4.6)

Mechanizes every single algebraic/analytic derivation in Section 4:
- Proposition 4.3 (`prop:level12`, Level 1): `ν^{-5/8}, ν^{-9/8}`,
- Proposition 4.3 (`prop:level12`, Level 2): `ν^{-5/4}, ν^{-7/4}` via Young `(4, 4/3)` + Hölder,
- Theorem 4.6 (`thm:spacetime-main`): `ν^{-33/16}, ν^{-41/16}, ν^{-53/32}, ν^{-119/64},
  ν^{-51/32}, ν^{-151/64}, ν^{-69/32}`.
-/

@[expose] public section

namespace PipePoiseuille

/-! ## Helper: Extracting `a + ν^{1/2} b` from `a² + ν b² ≤ M²` -/

lemma sum_sqrt_from_sq_bound {a b ν M : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hν : 0 < ν) (hM : 0 ≤ M)
    (hsq : a ^ 2 + ν * b ^ 2 ≤ M ^ 2) :
    a + ν ^ (1 / 2 : ℝ) * b ≤ 2 * M ∧ a ≤ M ∧ b ≤ ν ^ (-(1 / 2 : ℝ)) * M := by
  have ha_le : a ≤ M := by
    have h1 : a ^ 2 ≤ M ^ 2 := by nlinarith only [hsq, mul_nonneg hν.le (sq_nonneg b)]
    nlinarith only [h1, _ha, hM]
  have hnb_sq : (ν ^ (1 / 2 : ℝ) * b) ^ 2 = ν * b ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (ν ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hν.le]
    norm_num
  have hnb_le : ν ^ (1 / 2 : ℝ) * b ≤ M := by
    have h1 : (ν ^ (1 / 2 : ℝ) * b) ^ 2 ≤ M ^ 2 := by rw [hnb_sq]; linarith only [hsq, sq_nonneg a]
    nlinarith only [h1, hM, mul_nonneg (Real.rpow_nonneg hν.le (1 / 2 : ℝ)) _hb]
  have hb_le : b ≤ ν ^ (-(1 / 2 : ℝ)) * M := by
    calc b = ν ^ (-(1 / 2 : ℝ)) * (ν ^ (1 / 2 : ℝ) * b) := by
          rw [← mul_assoc, ← Real.rpow_add hν]; norm_num
      _ ≤ ν ^ (-(1 / 2 : ℝ)) * M := mul_le_mul_of_nonneg_left hnb_le (Real.rpow_nonneg hν.le _)
  exact ⟨by linarith, ha_le, hb_le⟩

/-! ## Proposition 4.3 (Level 1): `L²` Energy (`ν^{-5/8}`, `ν^{-9/8}`) -/

theorem prop_4_3_level1_derivation
    {ν μ X C0 : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hX : 0 ≤ X) (hC0 : 1 ≤ C0)
    (hmu_le : μ ≤ C0 * ν ^ (1 / 2 : ℝ))
    {v_LinfL2 gradv_L2L2 v_L2L2 prod_L1 h_L2L2 : ℝ}
    (hv0 : 0 ≤ v_LinfL2) (hg0 : 0 ≤ gradv_L2L2) (hvL20 : 0 ≤ v_L2L2)
    (hP_v : v_L2L2 ≤ C0 * ν ^ (-(27 / 32 : ℝ)) * X)
    (hP_prod : prod_L1 ≤ C0 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2)
    (hP_h : h_L2L2 ≤ X)
    (hL1 : v_LinfL2 ^ 2 + ν * gradv_L2L2 ^ 2 ≤
      C0 * (X ^ 2 + μ * v_L2L2 ^ 2 + prod_L1 + h_L2L2 * v_L2L2)) :
    v_LinfL2 + ν ^ (1 / 2 : ℝ) * gradv_L2L2 ≤ (4 * C0 ^ 2) * ν ^ (-(5 / 8 : ℝ)) * X ∧
    gradv_L2L2 ≤ (2 * C0 ^ 2) * ν ^ (-(9 / 8 : ℝ)) * X := by
  have h1_le_54 : (1 : ℝ) ≤ ν ^ (-(5 / 4 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
  have hC13 : C0 ≤ C0 ^ 3 := by
    have hC2 : 1 ≤ C0 ^ 2 := one_le_pow₀ hC0
    nlinarith only [hC0, hC2]
  have h13 : (1 : ℝ) ≤ C0 ^ 3 := one_le_pow₀ hC0
  have ht_mu : μ * v_L2L2 ^ 2 ≤ C0 ^ 3 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by
    have hvsq : v_L2L2 ^ 2 ≤ C0 ^ 2 * ν ^ (-(27 / 16 : ℝ)) * X ^ 2 := by
      have hnn : 0 ≤ C0 * ν ^ (-(27 / 32 : ℝ)) * X :=
        mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hν0.le _)) hX
      have h1 : v_L2L2 ^ 2 ≤ (C0 * ν ^ (-(27 / 32 : ℝ)) * X) ^ 2 := by
        nlinarith only [hP_v, hvL20, hnn]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(27 / 32 : ℝ))) 2,
        ← Real.rpow_mul hν0.le] at h1
      norm_num at h1; exact h1
    have hpow : ν ^ (1 / 2 : ℝ) * ν ^ (-(27 / 16 : ℝ)) ≤ ν ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_add hν0]; norm_num
      exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    calc μ * v_L2L2 ^ 2 ≤ (C0 * ν ^ (1 / 2 : ℝ)) * (C0 ^ 2 * ν ^ (-(27 / 16 : ℝ)) * X ^ 2) :=
          mul_le_mul hmu_le hvsq (sq_nonneg _) (by positivity)
      _ = C0 ^ 3 * (ν ^ (1 / 2 : ℝ) * ν ^ (-(27 / 16 : ℝ))) * X ^ 2 := by ring
      _ ≤ C0 ^ 3 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by gcongr
  have ht_hv : h_L2L2 * v_L2L2 ≤ C0 ^ 3 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by
    have hpow : ν ^ (-(27 / 32 : ℝ)) ≤ ν ^ (-(5 / 4 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    calc h_L2L2 * v_L2L2 ≤ X * (C0 * ν ^ (-(27 / 32 : ℝ)) * X) := mul_le_mul hP_h hP_v hvL20 hX
      _ = C0 * ν ^ (-(27 / 32 : ℝ)) * X ^ 2 := by ring
      _ ≤ C0 ^ 3 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by gcongr
  have ht_X : X ^ 2 ≤ C0 ^ 3 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by
    calc X ^ 2 = 1 * 1 * X ^ 2 := by ring
      _ ≤ C0 ^ 3 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by gcongr
  have ht_prod : prod_L1 ≤ C0 ^ 3 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := hP_prod.trans (by gcongr)
  have hL1_sq : v_LinfL2 ^ 2 + ν * gradv_L2L2 ^ 2 ≤ (2 * C0 ^ 2 * ν ^ (-(5 / 8 : ℝ)) * X) ^ 2 := by
    have hrhs_eq : (2 * C0 ^ 2 * ν ^ (-(5 / 8 : ℝ)) * X) ^ 2 =
        4 * C0 ^ 4 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(5 / 8 : ℝ))) 2,
        ← Real.rpow_mul hν0.le, show (-(5 / 8 : ℝ)) * ((2 : ℕ) : ℝ) = -(5 / 4 : ℝ) by norm_num]
      ring
    rw [hrhs_eq]
    have hsum : X ^ 2 + μ * v_L2L2 ^ 2 + prod_L1 + h_L2L2 * v_L2L2 ≤
        4 * C0 ^ 3 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by linarith only [ht_X, ht_mu, ht_prod, ht_hv]
    calc v_LinfL2 ^ 2 + ν * gradv_L2L2 ^ 2
        ≤ C0 * (X ^ 2 + μ * v_L2L2 ^ 2 + prod_L1 + h_L2L2 * v_L2L2) := hL1
      _ ≤ C0 * (4 * C0 ^ 3 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2) := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 4 * C0 ^ 4 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by ring
  have ⟨hres1, _, hgrad_raw⟩ := sum_sqrt_from_sq_bound hv0 hg0 hν0 (by positivity) hL1_sq
  have hgrad_le : gradv_L2L2 ≤ 2 * C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X := by
    refine hgrad_raw.trans_eq ?_
    calc ν ^ (-(1 / 2 : ℝ)) * (2 * C0 ^ 2 * ν ^ (-(5 / 8 : ℝ)) * X)
        = 2 * C0 ^ 2 * (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(5 / 8 : ℝ))) * X := by ring
      _ = 2 * C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X := by rw [← Real.rpow_add hν0]; norm_num
  exact ⟨by linarith only [hres1], hgrad_le⟩

/-! ## Proposition 4.3 (Level 2): Stokes `H¹/H²` Energy (`ν^{-5/4}`, `ν^{-7/4}`) -/

theorem prop_4_3_level2_derivation
    {ν μ X C0 C1 : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hX : 0 ≤ X) (hC0 : 1 ≤ C0) (hC1 : 1 ≤ C1)
    (hmu_le : μ ≤ C0 * ν ^ (1 / 2 : ℝ))
    {v_LinfH1 v_L2H2 vr_L2L2 gradv_L2L2 dzvr_L2L2 h_L2L2 : ℝ}
    (hv1 : 0 ≤ v_LinfH1) (hv2 : 0 ≤ v_L2H2) (hvr0 : 0 ≤ vr_L2L2)
    (hg0 : 0 ≤ gradv_L2L2) (hdz0 : 0 ≤ dzvr_L2L2) (hh0 : 0 ≤ h_L2L2)
    (hP_vr : vr_L2L2 ≤ C0 * ν ^ (-(5 / 8 : ℝ)) * X)
    (hP_grad : gradv_L2L2 ≤ C1 * ν ^ (-(9 / 8 : ℝ)) * X)
    (hP_dzvr : dzvr_L2L2 ≤ C0 * ν ^ (-(17 / 16 : ℝ)) * X)
    (hP_h : h_L2L2 ≤ X)
    (hL2 : v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤
      C0 * (X ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
        ν ^ (-(1 / 3 : ℝ)) * dzvr_L2L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
        ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * h_L2L2 ^ 2)) :
    v_LinfH1 + ν ^ (1 / 2 : ℝ) * v_L2H2 ≤ (6 * C0 ^ 2 * C1) * ν ^ (-(5 / 4 : ℝ)) * X ∧
    v_L2H2 ≤ (3 * C0 ^ 2 * C1) * ν ^ (-(7 / 4 : ℝ)) * X := by
  have h52_ge1 : (1 : ℝ) ≤ ν ^ (-(5 / 2 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
  have hmu_le_C0 : 1 + μ ≤ 2 * C0 := by
    have h1 : ν ^ (1 / 2 : ℝ) ≤ 1 := rpow_le_one_of_nonneg hν0 hν1 (by norm_num)
    nlinarith only [h1, hC0, hmu_le]
  have hC02_ge1 : (1 : ℝ) ≤ C0 ^ 2 := one_le_pow₀ hC0
  have hC12_ge1 : (1 : ℝ) ≤ C1 ^ 2 := one_le_pow₀ hC1
  have hC03_ge : C0 ^ 2 ≤ C0 ^ 3 * C1 ^ 2 := by
    have h1 : C0 ^ 2 ≤ C0 ^ 3 := by nlinarith only [hC0, hC02_ge1]
    have h2 : C0 ^ 3 ≤ C0 ^ 3 * C1 ^ 2 := le_mul_of_one_le_right (by positivity) hC12_ge1
    linarith only [h1, h2]
  have h2_X : X ^ 2 ≤ C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by
    have h1 : (1 : ℝ) ≤ C0 ^ 3 * C1 ^ 2 := by linarith only [hC02_ge1, hC03_ge]
    calc X ^ 2 = 1 * 1 * X ^ 2 := by ring
      _ ≤ (C0 ^ 3 * C1 ^ 2) * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by gcongr
  have h2_grad : (1 + μ) * gradv_L2L2 ^ 2 ≤ 2 * C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by
    have hg2 : gradv_L2L2 ^ 2 ≤ C1 ^ 2 * ν ^ (-(9 / 4 : ℝ)) * X ^ 2 := by
      have hnn : 0 ≤ C1 * ν ^ (-(9 / 8 : ℝ)) * X :=
        mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hν0.le _)) hX
      have h1 : gradv_L2L2 ^ 2 ≤ (C1 * ν ^ (-(9 / 8 : ℝ)) * X) ^ 2 := by
        nlinarith only [hP_grad, hg0, hnn]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(9 / 8 : ℝ))) 2,
        ← Real.rpow_mul hν0.le] at h1
      norm_num at h1; exact h1
    have hpow : ν ^ (-(9 / 4 : ℝ)) ≤ ν ^ (-(5 / 2 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hC13 : C0 ≤ C0 ^ 3 := by nlinarith only [hC0, hC02_ge1]
    calc (1 + μ) * gradv_L2L2 ^ 2
        ≤ (2 * C0) * (C1 ^ 2 * ν ^ (-(9 / 4 : ℝ)) * X ^ 2) :=
          mul_le_mul hmu_le_C0 hg2 (sq_nonneg _) (by positivity)
      _ ≤ (2 * C0 ^ 3) * (C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2) := by gcongr
      _ = 2 * C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by ring
  have h2_stokes : ν ^ (-(1 / 3 : ℝ)) * dzvr_L2L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) ≤
      2 * C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by
    have ha : dzvr_L2L2 ^ (4 / 3 : ℝ) ≤ C0 ^ (4 / 3 : ℝ) * ν ^ (-(17 / 12 : ℝ)) * X ^ (4 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow hdz0 hP_dzvr (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [Real.mul_rpow (by positivity) hX, Real.mul_rpow (by linarith) (Real.rpow_nonneg hν0.le _),
        ← Real.rpow_mul hν0.le] at h1
      norm_num at h1; exact h1
    have hb : gradv_L2L2 ^ (2 / 3 : ℝ) ≤ C1 ^ (2 / 3 : ℝ) * ν ^ (-(3 / 4 : ℝ)) * X ^ (2 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow hg0 hP_grad (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by positivity) hX, Real.mul_rpow (by linarith) (Real.rpow_nonneg hν0.le _),
        ← Real.rpow_mul hν0.le] at h1
      norm_num at h1; exact h1
    have hCprod : C0 ^ (4 / 3 : ℝ) * C1 ^ (2 / 3 : ℝ) ≤ 2 * C0 ^ 3 * C1 ^ 2 := by
      have h1 : C0 ^ (4 / 3 : ℝ) ≤ C0 ^ 3 := by
        calc C0 ^ (4 / 3 : ℝ) ≤ C0 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC0 (by norm_num)
          _ = C0 ^ 3 := by norm_cast
      have h2 : C1 ^ (2 / 3 : ℝ) ≤ C1 ^ 2 := by
        calc C1 ^ (2 / 3 : ℝ) ≤ C1 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 (by norm_num)
          _ = C1 ^ 2 := by norm_cast
      have hmul : C0 ^ (4 / 3 : ℝ) * C1 ^ (2 / 3 : ℝ) ≤ C0 ^ 3 * C1 ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ C0) 3) (sq_nonneg C1)]
    have hnu_comb : ν ^ (-(1 / 3 : ℝ)) * ν ^ (-(17 / 12 : ℝ)) * ν ^ (-(3 / 4 : ℝ)) =
        ν ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add hν0, ← Real.rpow_add hν0]; norm_num
    have hX_comb : X ^ (4 / 3 : ℝ) * X ^ (2 / 3 : ℝ) = X ^ 2 := by
      rw [← Real.rpow_add' hX (by norm_num)]; norm_num
    calc ν ^ (-(1 / 3 : ℝ)) * dzvr_L2L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ)
        ≤ ν ^ (-(1 / 3 : ℝ)) * (C0 ^ (4 / 3 : ℝ) * ν ^ (-(17 / 12 : ℝ)) * X ^ (4 / 3 : ℝ)) *
            (C1 ^ (2 / 3 : ℝ) * ν ^ (-(3 / 4 : ℝ)) * X ^ (2 / 3 : ℝ)) := by
          have h12 : ν ^ (-(1 / 3 : ℝ)) * dzvr_L2L2 ^ (4 / 3 : ℝ) ≤
              ν ^ (-(1 / 3 : ℝ)) * (C0 ^ (4 / 3 : ℝ) * ν ^ (-(17 / 12 : ℝ)) * X ^ (4 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hν0.le _)
          exact mul_le_mul h12 hb (Real.rpow_nonneg hg0 _) (by positivity)
      _ = (C0 ^ (4 / 3 : ℝ) * C1 ^ (2 / 3 : ℝ)) *
          (ν ^ (-(1 / 3 : ℝ)) * ν ^ (-(17 / 12 : ℝ)) * ν ^ (-(3 / 4 : ℝ))) *
          (X ^ (4 / 3 : ℝ) * X ^ (2 / 3 : ℝ)) := by ring
      _ = (C0 ^ (4 / 3 : ℝ) * C1 ^ (2 / 3 : ℝ)) * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by
          rw [hnu_comb, hX_comb]
      _ ≤ (2 * C0 ^ 3 * C1 ^ 2) * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCprod (Real.rpow_nonneg hν0.le _)) (sq_nonneg X)
  have h2_vr : ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 ≤ C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by
    have hvr2 : vr_L2L2 ^ 2 ≤ C0 ^ 2 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2 := by
      have hnn : 0 ≤ C0 * ν ^ (-(5 / 8 : ℝ)) * X :=
        mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hν0.le _)) hX
      have h1 : vr_L2L2 ^ 2 ≤ (C0 * ν ^ (-(5 / 8 : ℝ)) * X) ^ 2 := by
        nlinarith only [hP_vr, hvr0, hnn]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(5 / 8 : ℝ))) 2,
        ← Real.rpow_mul hν0.le] at h1
      norm_num at h1; exact h1
    have hpow : ν ^ (-(1 : ℝ)) * ν ^ (-(5 / 4 : ℝ)) ≤ ν ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add hν0]; norm_num
      exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hmul_c : C0 ^ 2 * (ν ^ (-(1 : ℝ)) * ν ^ (-(5 / 4 : ℝ))) ≤
        C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) :=
      mul_le_mul hC03_ge hpow (mul_nonneg (Real.rpow_nonneg hν0.le _) (Real.rpow_nonneg hν0.le _))
        (by positivity)
    calc ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2
        ≤ ν ^ (-(1 : ℝ)) * (C0 ^ 2 * ν ^ (-(5 / 4 : ℝ)) * X ^ 2) :=
          mul_le_mul_of_nonneg_left hvr2 (Real.rpow_nonneg hν0.le _)
      _ = C0 ^ 2 * (ν ^ (-(1 : ℝ)) * ν ^ (-(5 / 4 : ℝ))) * X ^ 2 := by ring
      _ ≤ C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 :=
          mul_le_mul_of_nonneg_right hmul_c (sq_nonneg X)
  have h2_h : ν ^ (-(1 : ℝ)) * h_L2L2 ^ 2 ≤ C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by
    have hh2 : h_L2L2 ^ 2 ≤ X ^ 2 := by nlinarith only [hP_h, hh0, hX]
    have hpow : ν ^ (-(1 : ℝ)) ≤ ν ^ (-(5 / 2 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have h1 : (1 : ℝ) ≤ C0 ^ 3 * C1 ^ 2 := by linarith only [hC02_ge1, hC03_ge]
    have hmul_c : (1 : ℝ) * ν ^ (-(1 : ℝ)) ≤ (C0 ^ 3 * C1 ^ 2) * ν ^ (-(5 / 2 : ℝ)) :=
      mul_le_mul h1 hpow (Real.rpow_nonneg hν0.le _) (by positivity)
    calc ν ^ (-(1 : ℝ)) * h_L2L2 ^ 2 ≤ (1 * ν ^ (-(1 : ℝ))) * X ^ 2 := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hh2 (Real.rpow_nonneg hν0.le _)
      _ ≤ (C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ))) * X ^ 2 :=
          mul_le_mul_of_nonneg_right hmul_c (sq_nonneg X)
  have hL2_sq : v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ (3 * C0 ^ 2 * C1 * ν ^ (-(5 / 4 : ℝ)) * X) ^ 2 := by
    have hrhs_eq : (3 * C0 ^ 2 * C1 * ν ^ (-(5 / 4 : ℝ)) * X) ^ 2 =
        9 * C0 ^ 4 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(5 / 4 : ℝ))) 2,
        ← Real.rpow_mul hν0.le, show (-(5 / 4 : ℝ)) * ((2 : ℕ) : ℝ) = -(5 / 2 : ℝ) by norm_num]
      ring
    rw [hrhs_eq]
    have hsum : X ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
        ν ^ (-(1 / 3 : ℝ)) * dzvr_L2L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
        ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * h_L2L2 ^ 2 ≤
        9 * C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by
      have hpos : 0 ≤ C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by positivity
      linarith only [h2_X, h2_grad, h2_stokes, h2_vr, h2_h, hpos]
    calc v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ C0 * _ := hL2
      _ ≤ C0 * (9 * C0 ^ 3 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 9 * C0 ^ 4 * C1 ^ 2 * ν ^ (-(5 / 2 : ℝ)) * X ^ 2 := by ring
  have ⟨hres2, _, hv2_raw⟩ := sum_sqrt_from_sq_bound hv1 hv2 hν0 (by positivity) hL2_sq
  have hv2_le : v_L2H2 ≤ 3 * C0 ^ 2 * C1 * ν ^ (-(7 / 4 : ℝ)) * X := by
    refine hv2_raw.trans_eq ?_
    calc ν ^ (-(1 / 2 : ℝ)) * (3 * C0 ^ 2 * C1 * ν ^ (-(5 / 4 : ℝ)) * X)
        = 3 * C0 ^ 2 * C1 * (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(5 / 4 : ℝ))) * X := by ring
      _ = 3 * C0 ^ 2 * C1 * ν ^ (-(7 / 4 : ℝ)) * X := by rw [← Real.rpow_add hν0]; norm_num
  exact ⟨by linarith only [hres2], hv2_le⟩

/-! ## Theorem 4.6: Elliptic `H²/H³` and 3D Agmon / Gagliardo--Nirenberg Hierarchy -/

theorem thm_4_6_elliptic_interp_derivation
    {ν X C0 : ℝ} (hν0 : 0 < ν) (_hν1 : ν ≤ 1) (hX : 0 ≤ X) (hC0 : 1 ≤ C0)
    {v_LinfH1 v_L2H2 gradv_L2L2 v_LinfH2 v_L2H3 v_LinfLinf dv_LinfL4 dv_L2L4 d2v_L2L4 dv_L2Linf : ℝ}
    (hv1 : 0 ≤ v_LinfH1) (hv2 : 0 ≤ v_L2H2) (hg : 0 ≤ gradv_L2L2)
    (hH2 : 0 ≤ v_LinfH2) (hH3 : 0 ≤ v_L2H3)
    (h_v1 : v_LinfH1 ≤ C0 * ν ^ (-(5 / 4 : ℝ)) * X)
    (h_v2 : v_L2H2 ≤ C0 * ν ^ (-(7 / 4 : ℝ)) * X)
    (h_g : gradv_L2L2 ≤ C0 * ν ^ (-(9 / 8 : ℝ)) * X)
    (h_cat2 : ν * v_LinfH2 ≤ C0 * ν ^ (-(17 / 16 : ℝ)) * X)
    (h_cat3 : ν * v_L2H3 ≤ C0 * ν ^ (-(25 / 16 : ℝ)) * X)
    (h_agm1 : v_LinfLinf ≤ C0 * v_LinfH1 ^ (1 / 2 : ℝ) * v_LinfH2 ^ (1 / 2 : ℝ))
    (h_gn1 : dv_LinfL4 ≤ C0 * v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ))
    (h_gn2 : dv_L2L4 ≤ C0 * gradv_L2L2 ^ (1 / 4 : ℝ) * v_L2H2 ^ (3 / 4 : ℝ))
    (h_gn3 : d2v_L2L4 ≤ C0 * v_L2H2 ^ (1 / 4 : ℝ) * v_L2H3 ^ (3 / 4 : ℝ))
    (h_agm2 : dv_L2Linf ≤ C0 * v_L2H2 ^ (1 / 2 : ℝ) * v_L2H3 ^ (1 / 2 : ℝ)) :
    v_LinfH2 ≤ C0 * ν ^ (-(33 / 16 : ℝ)) * X ∧
    v_L2H3 ≤ C0 * ν ^ (-(41 / 16 : ℝ)) * X ∧
    v_LinfLinf ≤ C0 ^ 2 * ν ^ (-(53 / 32 : ℝ)) * X ∧
    dv_LinfL4 ≤ C0 ^ 2 * ν ^ (-(119 / 64 : ℝ)) * X ∧
    dv_L2L4 ≤ C0 ^ 2 * ν ^ (-(51 / 32 : ℝ)) * X ∧
    d2v_L2L4 ≤ C0 ^ 2 * ν ^ (-(151 / 64 : ℝ)) * X ∧
    dv_L2Linf ≤ C0 ^ 2 * ν ^ (-(69 / 32 : ℝ)) * X := by
  have hH2_le : v_LinfH2 ≤ C0 * ν ^ (-(33 / 16 : ℝ)) * X := by
    calc v_LinfH2 = ν ^ (-(1 : ℝ)) * (ν * v_LinfH2) := by
          rw [Real.rpow_neg_one, inv_mul_cancel_left₀ hν0.ne']
      _ ≤ ν ^ (-(1 : ℝ)) * (C0 * ν ^ (-(17 / 16 : ℝ)) * X) :=
          mul_le_mul_of_nonneg_left h_cat2 (Real.rpow_nonneg hν0.le _)
      _ = C0 * (ν ^ (-(1 : ℝ)) * ν ^ (-(17 / 16 : ℝ))) * X := by ring
      _ = C0 * ν ^ (-(33 / 16 : ℝ)) * X := by rw [← Real.rpow_add hν0]; norm_num
  have hH3_le : v_L2H3 ≤ C0 * ν ^ (-(41 / 16 : ℝ)) * X := by
    calc v_L2H3 = ν ^ (-(1 : ℝ)) * (ν * v_L2H3) := by
          rw [Real.rpow_neg_one, inv_mul_cancel_left₀ hν0.ne']
      _ ≤ ν ^ (-(1 : ℝ)) * (C0 * ν ^ (-(25 / 16 : ℝ)) * X) :=
          mul_le_mul_of_nonneg_left h_cat3 (Real.rpow_nonneg hν0.le _)
      _ = C0 * (ν ^ (-(1 : ℝ)) * ν ^ (-(25 / 16 : ℝ))) * X := by ring
      _ = C0 * ν ^ (-(41 / 16 : ℝ)) * X := by rw [← Real.rpow_add hν0]; norm_num
  have hinterp : ∀ (a b p q θ : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ θ → θ ≤ 1 →
      a ≤ C0 * ν ^ (-p) * X → b ≤ C0 * ν ^ (-q) * X →
      a ^ θ * b ^ (1 - θ) ≤ C0 * ν ^ (-(θ * p + (1 - θ) * q)) * X := by
    intro a b p q θ ha hb hθ0 hθ1 ha_le hb_le
    have h1 := Real.rpow_le_rpow ha ha_le hθ0
    have h2 := Real.rpow_le_rpow hb hb_le (sub_nonneg.mpr hθ1)
    have hC0p : 0 < C0 := by linarith
    rw [Real.mul_rpow (by positivity) hX, Real.mul_rpow hC0p.le (Real.rpow_nonneg hν0.le _),
      ← Real.rpow_mul hν0.le] at h1
    rw [Real.mul_rpow (by positivity) hX, Real.mul_rpow hC0p.le (Real.rpow_nonneg hν0.le _),
      ← Real.rpow_mul hν0.le] at h2
    calc a ^ θ * b ^ (1 - θ)
        ≤ (C0 ^ θ * ν ^ (-p * θ) * X ^ θ) * (C0 ^ (1 - θ) * ν ^ (-q * (1 - θ)) * X ^ (1 - θ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (C0 ^ θ * C0 ^ (1 - θ)) * (ν ^ (-p * θ) * ν ^ (-q * (1 - θ))) *
          (X ^ θ * X ^ (1 - θ)) := by ring
      _ = C0 * ν ^ (-(θ * p + (1 - θ) * q)) * X := by
          rw [← Real.rpow_add hC0p, ← Real.rpow_add hν0, ← Real.rpow_add' hX (by ring_nf; norm_num)]
          have h1' : θ + (1 - θ) = 1 := by ring
          have h2' : -p * θ + -q * (1 - θ) = -(θ * p + (1 - θ) * q) := by ring
          rw [h1', h2', Real.rpow_one, Real.rpow_one]
  have hLinf : v_LinfLinf ≤ C0 ^ 2 * ν ^ (-(53 / 32 : ℝ)) * X := by
    have h1 := hinterp v_LinfH1 v_LinfH2 (5 / 4) (33 / 16) (1 / 2) hv1 hH2 (by norm_num) (by norm_num) h_v1 hH2_le
    norm_num at h1
    calc v_LinfLinf ≤ C0 * (v_LinfH1 ^ (1 / 2 : ℝ) * v_LinfH2 ^ (1 / 2 : ℝ)) := by linarith [h_agm1]
      _ ≤ C0 * (C0 * ν ^ (-(53 / 32 : ℝ)) * X) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = C0 ^ 2 * ν ^ (-(53 / 32 : ℝ)) * X := by ring
  have hdv4_inf : dv_LinfL4 ≤ C0 ^ 2 * ν ^ (-(119 / 64 : ℝ)) * X := by
    have h1 := hinterp v_LinfH1 v_LinfH2 (5 / 4) (33 / 16) (1 / 4) hv1 hH2 (by norm_num) (by norm_num) h_v1 hH2_le
    norm_num at h1
    calc dv_LinfL4 ≤ C0 * (v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ)) := by linarith [h_gn1]
      _ ≤ C0 * (C0 * ν ^ (-(119 / 64 : ℝ)) * X) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = C0 ^ 2 * ν ^ (-(119 / 64 : ℝ)) * X := by ring
  have hdv4_L2 : dv_L2L4 ≤ C0 ^ 2 * ν ^ (-(51 / 32 : ℝ)) * X := by
    have h1 := hinterp gradv_L2L2 v_L2H2 (9 / 8) (7 / 4) (1 / 4) hg hv2 (by norm_num) (by norm_num) h_g h_v2
    norm_num at h1
    calc dv_L2L4 ≤ C0 * (gradv_L2L2 ^ (1 / 4 : ℝ) * v_L2H2 ^ (3 / 4 : ℝ)) := by linarith [h_gn2]
      _ ≤ C0 * (C0 * ν ^ (-(51 / 32 : ℝ)) * X) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = C0 ^ 2 * ν ^ (-(51 / 32 : ℝ)) * X := by ring
  have hd2v4 : d2v_L2L4 ≤ C0 ^ 2 * ν ^ (-(151 / 64 : ℝ)) * X := by
    have h1 := hinterp v_L2H2 v_L2H3 (7 / 4) (41 / 16) (1 / 4) hv2 hH3 (by norm_num) (by norm_num) h_v2 hH3_le
    norm_num at h1
    calc d2v_L2L4 ≤ C0 * (v_L2H2 ^ (1 / 4 : ℝ) * v_L2H3 ^ (3 / 4 : ℝ)) := by linarith [h_gn3]
      _ ≤ C0 * (C0 * ν ^ (-(151 / 64 : ℝ)) * X) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = C0 ^ 2 * ν ^ (-(151 / 64 : ℝ)) * X := by ring
  have hdv_inf : dv_L2Linf ≤ C0 ^ 2 * ν ^ (-(69 / 32 : ℝ)) * X := by
    have h1 := hinterp v_L2H2 v_L2H3 (7 / 4) (41 / 16) (1 / 2) hv2 hH3 (by norm_num) (by norm_num) h_v2 hH3_le
    norm_num at h1
    calc dv_L2Linf ≤ C0 * (v_L2H2 ^ (1 / 2 : ℝ) * v_L2H3 ^ (1 / 2 : ℝ)) := by linarith [h_agm2]
      _ ≤ C0 * (C0 * ν ^ (-(69 / 32 : ℝ)) * X) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = C0 ^ 2 * ν ^ (-(69 / 32 : ℝ)) * X := by ring
  exact ⟨hH2_le, hH3_le, hLinf, hdv4_inf, hdv4_L2, hd2v4, hdv_inf⟩

end PipePoiseuille
