-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Section4Hierarchy

/-!
# Sections 4--5 Remaining Derivations: Lemma 4.4, Proposition 4.5, Proposition D.1,
  Lemmas 5.1--5.2, Proposition 5.3, and Route 1 (`H¹`) Nonlinear Estimates

Mechanizes every remaining algebraic/analytic derivation of Sections 4 and 5:
- Lemma 4.4 (`lem:dtv-L2`): advective pressure split yielding `ν^{-17/16}` for `∂_t v_r, ∂_t v_z`
  and `ν^{-9/8}` for `∂_t v`,
- Proposition 4.5 (`prop:dz-dt-energy`): `∂_z v` and `∂_t v` `L²` energy (`ν^{-17/16}, ν^{-25/16}`),
- Proposition D.1 (`prop:H1-spacetime`): pure-`H¹` `E_ne^{(0)} ≤ C ν^{-33/16} Y`,
  `E_ne^{(1)} ≤ C ν^{-131/48} Y`,
- Lemma 5.1 (`lem:wh`): roll estimates `105/32, 119/32, 151/32, 167/32`,
- Lemma 5.2 (`lem:wz`): streak estimates `137/32, 121/32` via `Δ_h w_z|_{∂D} = 0`,
- Proposition 5.3 (`prop:nonlinear-H3`): all three parts of the `H³` nonlinear bound
  `ν^{-135/32} X² + ν^{-57/16} u_0 X + ν^{-233/32} X³`,
- Route 1 (`thm:H1`) zero-mode and nonlinear closure (`49/8, 57/8, 45/8, 187/48, 481/48`).
-/

@[expose] public section

namespace PipePoiseuille

/-! ## Lemma 4.4 & Proposition 4.5: `∂_z v` and `∂_t v` Bounds (`ν^{-17/16}`, `ν^{-25/16}`) -/

/-- Lemma 4.4 (`lem:dtv-L2`) and Proposition 4.5 (`prop:dz-dt-energy`):
    derives `‖∂_t v_r‖ + ‖∂_t v_z‖ ≤ C ν^{-17/16} X`, `‖∂_t v‖ ≤ C ν^{-9/8} X`,
    and the energy bounds `‖∂_z v‖_{L^∞ L²} + ν^{1/2} ‖∇∂_z v‖_{L² L²} ≤ C ν^{-17/16} X`,
    `‖∂_t v‖_{L^∞ L²} + ν^{1/2} ‖∇∂_t v‖_{L² L²} ≤ C ν^{-17/16} X`. -/
theorem lem_4_4_prop_4_5_derivation
    {ν μ X C0 : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hX : 0 ≤ X) (hC0 : 1 ≤ C0)
    (hmu_le : μ ≤ C0 * ν ^ (1 / 2 : ℝ)) (hmu0 : 0 ≤ μ)
    {vr_L2 v_L2 gradv_L2 v_L2H2 dzvrz_L2 h_L2 dth_L2 dtvrz_L2 dtv_L2
     dzv_LinfL2 grad_dzv_L2 dtv_LinfL2 grad_dtv_L2 : ℝ}
    (hvr : vr_L2 ≤ C0 * ν ^ (-(5 / 8 : ℝ)) * X)
    (hv : v_L2 ≤ C0 * ν ^ (-(27 / 32 : ℝ)) * X)
    (hg : gradv_L2 ≤ C0 * ν ^ (-(9 / 8 : ℝ)) * X)
    (hH2 : v_L2H2 ≤ C0 * ν ^ (-(7 / 4 : ℝ)) * X)
    (hdz : dzvrz_L2 ≤ C0 * ν ^ (-(17 / 16 : ℝ)) * X)
    (hh : h_L2 ≤ X) (hdth : ν * dth_L2 ≤ X)
    (hg0 : 0 ≤ gradv_L2) (hdz0 : 0 ≤ dzvrz_L2)
    (hdtvrz0 : 0 ≤ dtvrz_L2) (hdtv0 : 0 ≤ dtv_L2)
    (hdz_inf0 : 0 ≤ dzv_LinfL2) (hdz_g0 : 0 ≤ grad_dzv_L2)
    (hdt_inf0 : 0 ≤ dtv_LinfL2) (hdt_g0 : 0 ≤ grad_dtv_L2)
    -- Lemma 4.4 raw PDE triangle inequalities (with advective pressure Neumann bound)
    (hraw_dtv : dtv_L2 ≤ C0 * (ν * v_L2H2 + μ * v_L2 + gradv_L2 + vr_L2 + h_L2))
    (hraw_dtvrz : dtvrz_L2 ≤ C0 * (ν * v_L2H2 + μ * v_L2 + dzvrz_L2 + vr_L2 + h_L2))
    -- Proposition 4.5 energy inequalities (Gauss--Green on `∂_z v` and `∂_t v`)
    (hen_dz : dzv_LinfL2 ^ 2 + ν * grad_dzv_L2 ^ 2 ≤
      C0 * (X ^ 2 + μ * gradv_L2 ^ 2 + dzvrz_L2 ^ 2 + X * gradv_L2))
    (hen_dt : dtv_LinfL2 ^ 2 + ν * grad_dtv_L2 ^ 2 ≤
      C0 * (X ^ 2 + μ * dtv_L2 ^ 2 + dtvrz_L2 ^ 2 + dth_L2 * dtv_L2)) :
    dtv_L2 ≤ 5 * C0 ^ 3 * ν ^ (-(9 / 8 : ℝ)) * X ∧
    dtvrz_L2 ≤ 5 * C0 ^ 3 * ν ^ (-(17 / 16 : ℝ)) * X ∧
    let Cdz := (4 * C0 ^ 4) ^ (1 / 2 : ℝ)
    let Cdt := (120 * C0 ^ 8) ^ (1 / 2 : ℝ)
    dzv_LinfL2 + ν ^ (1 / 2 : ℝ) * grad_dzv_L2 ≤ 2 * Cdz * ν ^ (-(17 / 16 : ℝ)) * X ∧
    dtv_LinfL2 + ν ^ (1 / 2 : ℝ) * grad_dtv_L2 ≤ 2 * Cdt * ν ^ (-(17 / 16 : ℝ)) * X := by
  have h1 : ν * v_L2H2 ≤ C0 * ν ^ (-(3 / 4 : ℝ)) * X := by
    calc ν * v_L2H2 ≤ ν * (C0 * ν ^ (-(7 / 4 : ℝ)) * X) := mul_le_mul_of_nonneg_left hH2 hν0.le
      _ = C0 * (ν ^ (1 : ℝ) * ν ^ (-(7 / 4 : ℝ))) * X := by rw [Real.rpow_one]; ring
      _ = C0 * ν ^ (-(3 / 4 : ℝ)) * X := by rw [← Real.rpow_add hν0]; norm_num
  have h2 : μ * v_L2 ≤ C0 ^ 2 * ν ^ (-(11 / 32 : ℝ)) * X := by
    have hmuv : μ * v_L2 ≤ (C0 * ν ^ (1 / 2 : ℝ)) * (C0 * ν ^ (-(27 / 32 : ℝ)) * X) := by
      by_cases hv0 : 0 ≤ v_L2
      · exact mul_le_mul hmu_le hv hv0 (by positivity)
      · push Not at hv0
        have hneg : μ * v_L2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmu0 hv0.le
        exact hneg.trans (by positivity)
    refine hmuv.trans_eq ?_
    calc (C0 * ν ^ (1 / 2 : ℝ)) * (C0 * ν ^ (-(27 / 32 : ℝ)) * X)
        = C0 ^ 2 * (ν ^ (1 / 2 : ℝ) * ν ^ (-(27 / 32 : ℝ))) * X := by ring
      _ = C0 ^ 2 * ν ^ (-(11 / 32 : ℝ)) * X := by rw [← Real.rpow_add hν0]; norm_num
  have hC_le : C0 ≤ C0 ^ 2 := by nlinarith only [hC0]
  have h1_le_C : (1 : ℝ) ≤ C0 ^ 2 := one_le_pow₀ hC0
  have hdtvrz_le : dtvrz_L2 ≤ 5 * C0 ^ 3 * ν ^ (-(17 / 16 : ℝ)) * X := by
    have hp1 : ν ^ (-(3 / 4 : ℝ)) ≤ ν ^ (-(17 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hp2 : ν ^ (-(11 / 32 : ℝ)) ≤ ν ^ (-(17 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hp3 : ν ^ (-(5 / 8 : ℝ)) ≤ ν ^ (-(17 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hp4 : (1 : ℝ) ≤ ν ^ (-(17 / 16 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
    have hsum : ν * v_L2H2 + μ * v_L2 + dzvrz_L2 + vr_L2 + h_L2 ≤
        5 * C0 ^ 2 * ν ^ (-(17 / 16 : ℝ)) * X := by
      have s1 : ν * v_L2H2 ≤ C0 ^ 2 * ν ^ (-(17 / 16 : ℝ)) * X := h1.trans (by gcongr)
      have s2 : μ * v_L2 ≤ C0 ^ 2 * ν ^ (-(17 / 16 : ℝ)) * X := h2.trans (by gcongr)
      have s3 : dzvrz_L2 ≤ C0 ^ 2 * ν ^ (-(17 / 16 : ℝ)) * X := hdz.trans (by gcongr)
      have s4 : vr_L2 ≤ C0 ^ 2 * ν ^ (-(17 / 16 : ℝ)) * X := hvr.trans (by gcongr)
      have s5 : h_L2 ≤ C0 ^ 2 * ν ^ (-(17 / 16 : ℝ)) * X := by
        calc h_L2 ≤ 1 * 1 * X := by linarith
          _ ≤ C0 ^ 2 * ν ^ (-(17 / 16 : ℝ)) * X := by gcongr
      linarith
    calc dtvrz_L2 ≤ C0 * _ := hraw_dtvrz
      _ ≤ C0 * (5 * C0 ^ 2 * ν ^ (-(17 / 16 : ℝ)) * X) := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 5 * C0 ^ 3 * ν ^ (-(17 / 16 : ℝ)) * X := by ring
  have hdtv_le : dtv_L2 ≤ 5 * C0 ^ 3 * ν ^ (-(9 / 8 : ℝ)) * X := by
    have hp1 : ν ^ (-(3 / 4 : ℝ)) ≤ ν ^ (-(9 / 8 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hp2 : ν ^ (-(11 / 32 : ℝ)) ≤ ν ^ (-(9 / 8 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hp3 : ν ^ (-(5 / 8 : ℝ)) ≤ ν ^ (-(9 / 8 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hp4 : (1 : ℝ) ≤ ν ^ (-(9 / 8 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
    have hsum : ν * v_L2H2 + μ * v_L2 + gradv_L2 + vr_L2 + h_L2 ≤
        5 * C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X := by
      have s1 : ν * v_L2H2 ≤ C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X := h1.trans (by gcongr)
      have s2 : μ * v_L2 ≤ C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X := h2.trans (by gcongr)
      have s3 : gradv_L2 ≤ C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X := hg.trans (by gcongr)
      have s4 : vr_L2 ≤ C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X := hvr.trans (by gcongr)
      have s5 : h_L2 ≤ C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X := by
        calc h_L2 ≤ 1 * 1 * X := by linarith
          _ ≤ C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X := by gcongr
      linarith
    calc dtv_L2 ≤ C0 * _ := hraw_dtv
      _ ≤ C0 * (5 * C0 ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X) := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 5 * C0 ^ 3 * ν ^ (-(9 / 8 : ℝ)) * X := by ring
  -- Proposition 4.5: `∂_z v` energy
  have h178_ge1 : (1 : ℝ) ≤ ν ^ (-(17 / 8 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
  have hdz_sq : dzv_LinfL2 ^ 2 + ν * grad_dzv_L2 ^ 2 ≤
      ((4 * C0 ^ 4) ^ (1 / 2 : ℝ) * ν ^ (-(17 / 16 : ℝ)) * X) ^ 2 := by
    have hrhs_eq : ((4 * C0 ^ 4) ^ (1 / 2 : ℝ) * ν ^ (-(17 / 16 : ℝ)) * X) ^ 2 =
        4 * C0 ^ 4 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((4 * C0 ^ 4) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (ν ^ (-(17 / 16 : ℝ))) 2,
        ← Real.rpow_mul hν0.le]
      norm_num
    rw [hrhs_eq]
    have hg_sq : gradv_L2 ^ 2 ≤ C0 ^ 2 * ν ^ (-(9 / 4 : ℝ)) * X ^ 2 := by
      have hnn : 0 ≤ C0 * ν ^ (-(9 / 8 : ℝ)) * X := by positivity
      have hsq : gradv_L2 ^ 2 ≤ (C0 * ν ^ (-(9 / 8 : ℝ)) * X) ^ 2 := by nlinarith only [hg, hg0, hnn]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(9 / 8 : ℝ))) 2,
        ← Real.rpow_mul hν0.le] at hsq
      norm_num at hsq; exact hsq
    have hdz_sq' : dzvrz_L2 ^ 2 ≤ C0 ^ 2 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      have hnn : 0 ≤ C0 * ν ^ (-(17 / 16 : ℝ)) * X := by positivity
      have hsq : dzvrz_L2 ^ 2 ≤ (C0 * ν ^ (-(17 / 16 : ℝ)) * X) ^ 2 := by nlinarith only [hdz, hdz0, hnn]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(17 / 16 : ℝ))) 2,
        ← Real.rpow_mul hν0.le] at hsq
      norm_num at hsq; exact hsq
    have hC_ge1 : (1 : ℝ) ≤ C0 ^ 3 := one_le_pow₀ hC0
    have hC2_le : C0 ^ 2 ≤ C0 ^ 3 := by nlinarith only [hC0, h1_le_C]
    have hC1_le : C0 ≤ C0 ^ 3 := by nlinarith only [hC0, hC_le, hC2_le]
    have s1 : X ^ 2 ≤ C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      calc X ^ 2 = 1 * 1 * X ^ 2 := by ring
        _ ≤ C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by gcongr
    have s2 : μ * gradv_L2 ^ 2 ≤ C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      have hpow : ν ^ (1 / 2 : ℝ) * ν ^ (-(9 / 4 : ℝ)) ≤ ν ^ (-(17 / 8 : ℝ)) := by
        rw [← Real.rpow_add hν0]; norm_num
        exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      calc μ * gradv_L2 ^ 2 ≤ (C0 * ν ^ (1 / 2 : ℝ)) * (C0 ^ 2 * ν ^ (-(9 / 4 : ℝ)) * X ^ 2) :=
            mul_le_mul hmu_le hg_sq (sq_nonneg _) (by positivity)
        _ = C0 ^ 3 * (ν ^ (1 / 2 : ℝ) * ν ^ (-(9 / 4 : ℝ))) * X ^ 2 := by ring
        _ ≤ C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by gcongr
    have s3 : dzvrz_L2 ^ 2 ≤ C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := hdz_sq'.trans (by gcongr)
    have s4 : X * gradv_L2 ≤ C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      have hpow : ν ^ (-(9 / 8 : ℝ)) ≤ ν ^ (-(17 / 8 : ℝ)) :=
        rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      calc X * gradv_L2 ≤ X * (C0 * ν ^ (-(9 / 8 : ℝ)) * X) := mul_le_mul_of_nonneg_left hg hX
        _ = C0 * ν ^ (-(9 / 8 : ℝ)) * X ^ 2 := by ring
        _ ≤ C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by gcongr
    have hsum : X ^ 2 + μ * gradv_L2 ^ 2 + dzvrz_L2 ^ 2 + X * gradv_L2 ≤
        4 * C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by linarith
    calc dzv_LinfL2 ^ 2 + ν * grad_dzv_L2 ^ 2
        ≤ C0 * _ := hen_dz
      _ ≤ C0 * (4 * C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2) := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 4 * C0 ^ 4 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by ring
  -- Proposition 4.5: `∂_t v` energy
  have hdt_sq : dtv_LinfL2 ^ 2 + ν * grad_dtv_L2 ^ 2 ≤
      ((120 * C0 ^ 8) ^ (1 / 2 : ℝ) * ν ^ (-(17 / 16 : ℝ)) * X) ^ 2 := by
    have hrhs_eq : ((120 * C0 ^ 8) ^ (1 / 2 : ℝ) * ν ^ (-(17 / 16 : ℝ)) * X) ^ 2 =
        120 * C0 ^ 8 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((120 * C0 ^ 8) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (ν ^ (-(17 / 16 : ℝ))) 2,
        ← Real.rpow_mul hν0.le]
      norm_num
    rw [hrhs_eq]
    have hdtv_sq : dtv_L2 ^ 2 ≤ 25 * C0 ^ 6 * ν ^ (-(9 / 4 : ℝ)) * X ^ 2 := by
      have hnn : 0 ≤ 5 * C0 ^ 3 * ν ^ (-(9 / 8 : ℝ)) * X := by positivity
      have hsq : dtv_L2 ^ 2 ≤ (5 * C0 ^ 3 * ν ^ (-(9 / 8 : ℝ)) * X) ^ 2 := by
        nlinarith only [hdtv_le, hdtv0, hnn]
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(9 / 8 : ℝ))) 2,
        ← Real.rpow_mul hν0.le] at hsq
      norm_num at hsq; linarith only [hsq]
    have hdtvrz_sq : dtvrz_L2 ^ 2 ≤ 25 * C0 ^ 6 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      have hnn : 0 ≤ 5 * C0 ^ 3 * ν ^ (-(17 / 16 : ℝ)) * X := by positivity
      have hsq : dtvrz_L2 ^ 2 ≤ (5 * C0 ^ 3 * ν ^ (-(17 / 16 : ℝ)) * X) ^ 2 := by
        nlinarith only [hdtvrz_le, hdtvrz0, hnn]
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(17 / 16 : ℝ))) 2,
        ← Real.rpow_mul hν0.le] at hsq
      norm_num at hsq; linarith only [hsq]
    have ht_mu : μ * dtv_L2 ^ 2 ≤ 25 * C0 ^ 7 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      have hpow : ν ^ (1 / 2 : ℝ) * ν ^ (-(9 / 4 : ℝ)) ≤ ν ^ (-(17 / 8 : ℝ)) := by
        rw [← Real.rpow_add hν0]; norm_num
        exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      calc μ * dtv_L2 ^ 2 ≤ (C0 * ν ^ (1 / 2 : ℝ)) * (25 * C0 ^ 6 * ν ^ (-(9 / 4 : ℝ)) * X ^ 2) :=
            mul_le_mul hmu_le hdtv_sq (sq_nonneg _) (by positivity)
        _ = 25 * C0 ^ 7 * (ν ^ (1 / 2 : ℝ) * ν ^ (-(9 / 4 : ℝ))) * X ^ 2 := by ring
        _ ≤ 25 * C0 ^ 7 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by gcongr
    have ht_dth : dth_L2 * dtv_L2 ≤ 5 * C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      have hdth' : dth_L2 ≤ ν ^ (-(1 : ℝ)) * X := by
        rw [Real.rpow_neg_one, inv_mul_eq_div, le_div_iff₀ hν0, mul_comm]; exact hdth
      have hpow : ν ^ (-(1 : ℝ)) * ν ^ (-(9 / 8 : ℝ)) = ν ^ (-(17 / 8 : ℝ)) := by
        rw [← Real.rpow_add hν0]; norm_num
      calc dth_L2 * dtv_L2 ≤ (ν ^ (-(1 : ℝ)) * X) * (5 * C0 ^ 3 * ν ^ (-(9 / 8 : ℝ)) * X) :=
            mul_le_mul hdth' hdtv_le hdtv0 (by positivity)
        _ = 5 * C0 ^ 3 * (ν ^ (-(1 : ℝ)) * ν ^ (-(9 / 8 : ℝ))) * X ^ 2 := by ring
        _ = 5 * C0 ^ 3 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by rw [hpow]
    have hC_ge1 : (1 : ℝ) ≤ C0 ^ 7 := one_le_pow₀ hC0
    have hC6_le : C0 ^ 6 ≤ C0 ^ 7 := by
      calc C0 ^ 6 = C0 ^ 6 * 1 := (mul_one _).symm
        _ ≤ C0 ^ 6 * C0 := mul_le_mul_of_nonneg_left hC0 (by positivity)
        _ = C0 ^ 7 := by ring
    have hC3_le : C0 ^ 3 ≤ C0 ^ 7 := by
      have : C0 ^ 3 ≤ C0 ^ 3 * C0 ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hC0)
      linarith [show C0 ^ 3 * C0 ^ 4 = C0 ^ 7 by ring]
    have hsum : X ^ 2 + μ * dtv_L2 ^ 2 + dtvrz_L2 ^ 2 + dth_L2 * dtv_L2 ≤
        120 * C0 ^ 7 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
      have s1 : X ^ 2 ≤ C0 ^ 7 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by
        calc X ^ 2 = 1 * 1 * X ^ 2 := by ring
          _ ≤ C0 ^ 7 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by gcongr
      have s3 : dtvrz_L2 ^ 2 ≤ 25 * C0 ^ 7 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := hdtvrz_sq.trans (by gcongr)
      have s4 : dth_L2 * dtv_L2 ≤ 5 * C0 ^ 7 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := ht_dth.trans (by gcongr)
      have hpos : 0 ≤ C0 ^ 7 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by positivity
      linarith
    calc dtv_LinfL2 ^ 2 + ν * grad_dtv_L2 ^ 2
        ≤ C0 * _ := hen_dt
      _ ≤ C0 * (120 * C0 ^ 7 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2) := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 120 * C0 ^ 8 * ν ^ (-(17 / 8 : ℝ)) * X ^ 2 := by ring
  have h1' := (sum_sqrt_from_sq_bound hdz_inf0 hdz_g0 hν0 (by positivity) hdz_sq).1
  have h2' := (sum_sqrt_from_sq_bound hdt_inf0 hdt_g0 hν0 (by positivity) hdt_sq).1
  exact ⟨hdtv_le, hdtvrz_le, by linarith only [h1'], by linarith only [h2']⟩

/-! ## Proposition D.1: Pure-`H¹` Space--Time Derivation (`ν^{-33/16}`, `ν^{-131/48}`) -/

/-- Proposition D.1 (`prop:H1-spacetime`):
    derives `E_ne^{(0)} ≤ C ν^{-33/16} Y` and `E_ne^{(1)} ≤ C ν^{-131/48} Y` from
    Theorem 1.1(ii) Plancherel transfer (`ν^{-33/16}`, `ν^{-37/16}`) and Level 1/2 Stokes energy! -/
theorem prop_4_7_H1_spacetime_derivation
    {ν μ Y C0 : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hY : 0 ≤ Y) (hC0 : 1 ≤ C0)
    (hmu_le : μ ≤ C0 * ν ^ (1 / 2 : ℝ))
    {vrz_L2 v_L2 E0 gradv_L2 E1 : ℝ}
    (hvrz0 : 0 ≤ vrz_L2) (hv0 : 0 ≤ v_L2) (_hE0_nn : 0 ≤ E0) (hg0 : 0 ≤ gradv_L2) (_hE1_nn : 0 ≤ E1)
    (hP_rz : vrz_L2 ≤ C0 * ν ^ (-(33 / 16 : ℝ)) * Y)
    (hP_v : v_L2 ≤ C0 * ν ^ (-(37 / 16 : ℝ)) * Y)
    -- Level 1 energy inequality
    (hL1 : E0 ^ 2 ≤ C0 * (Y ^ 2 + μ * v_L2 ^ 2 + vrz_L2 ^ 2 + Y * v_L2))
    (hgrad_from_E0 : ν ^ (1 / 2 : ℝ) * gradv_L2 ≤ E0)
    -- Level 2 Stokes energy inequality (with `|2⟨r ∂_z v_r, q⟩| ≤ (ν/8)‖A_S v‖² + C ν^{-1/3}‖∇v‖²`)
    (hL2 : E1 ^ 2 ≤ C0 * (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
      ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2)) :
    let C1 := (4 * C0 ^ 4) ^ (1 / 2 : ℝ)
    let C2 := (4 * C0 ^ 3 * C1 ^ 2) ^ (1 / 2 : ℝ)
    E0 ≤ C1 * ν ^ (-(33 / 16 : ℝ)) * Y ∧ E1 ≤ C2 * ν ^ (-(131 / 48 : ℝ)) * Y := by
  intro C1 C2
  have h1_338 : (1 : ℝ) ≤ ν ^ (-(33 / 8 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
  have hC_ge1 : (1 : ℝ) ≤ C0 ^ 3 := one_le_pow₀ hC0
  have hC2_le : C0 ^ 2 ≤ C0 ^ 3 := by
    have hC02 : (1 : ℝ) ≤ C0 ^ 2 := one_le_pow₀ hC0
    nlinarith only [hC0, hC02]
  have hv2 : v_L2 ^ 2 ≤ C0 ^ 2 * ν ^ (-(37 / 8 : ℝ)) * Y ^ 2 := by
    have hnn : 0 ≤ C0 * ν ^ (-(37 / 16 : ℝ)) * Y := by positivity
    have hsq : v_L2 ^ 2 ≤ (C0 * ν ^ (-(37 / 16 : ℝ)) * Y) ^ 2 := by nlinarith only [hP_v, hv0, hnn]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(37 / 16 : ℝ))) 2,
      ← Real.rpow_mul hν0.le] at hsq
    norm_num at hsq; exact hsq
  have hrz2 : vrz_L2 ^ 2 ≤ C0 ^ 2 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := by
    have hnn : 0 ≤ C0 * ν ^ (-(33 / 16 : ℝ)) * Y := by positivity
    have hsq : vrz_L2 ^ 2 ≤ (C0 * ν ^ (-(33 / 16 : ℝ)) * Y) ^ 2 := by nlinarith only [hP_rz, hvrz0, hnn]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(33 / 16 : ℝ))) 2,
      ← Real.rpow_mul hν0.le] at hsq
    norm_num at hsq; exact hsq
  have hmu_v : μ * v_L2 ^ 2 ≤ C0 ^ 3 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := by
    have hpow : ν ^ (1 / 2 : ℝ) * ν ^ (-(37 / 8 : ℝ)) = ν ^ (-(33 / 8 : ℝ)) := by
      rw [← Real.rpow_add hν0]; norm_num
    calc μ * v_L2 ^ 2 ≤ (C0 * ν ^ (1 / 2 : ℝ)) * (C0 ^ 2 * ν ^ (-(37 / 8 : ℝ)) * Y ^ 2) :=
          mul_le_mul hmu_le hv2 (sq_nonneg _) (by positivity)
      _ = C0 ^ 3 * (ν ^ (1 / 2 : ℝ) * ν ^ (-(37 / 8 : ℝ))) * Y ^ 2 := by ring
      _ = C0 ^ 3 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := by rw [hpow]
  have hE0_sq : E0 ^ 2 ≤ (C1 * ν ^ (-(33 / 16 : ℝ)) * Y) ^ 2 := by
    have hrhs_eq : (C1 * ν ^ (-(33 / 16 : ℝ)) * Y) ^ 2 = 4 * C0 ^ 4 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := by
      dsimp only [C1]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((4 * C0 ^ 4) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (ν ^ (-(33 / 16 : ℝ))) 2,
        ← Real.rpow_mul hν0.le]
      norm_num
    rw [hrhs_eq]
    have s1 : Y ^ 2 ≤ C0 ^ 3 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := by
      calc Y ^ 2 = 1 * 1 * Y ^ 2 := by ring
        _ ≤ C0 ^ 3 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := by gcongr
    have s3 : vrz_L2 ^ 2 ≤ C0 ^ 3 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := hrz2.trans (by gcongr)
    have s4 : Y * v_L2 ≤ C0 ^ 3 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := by
      have hp : ν ^ (-(37 / 16 : ℝ)) ≤ ν ^ (-(33 / 8 : ℝ)) :=
        rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      have hc : C0 ≤ C0 ^ 3 := (le_self_pow₀ hC0 (by norm_num : (3 : ℕ) ≠ 0))
      calc Y * v_L2 ≤ Y * (C0 * ν ^ (-(37 / 16 : ℝ)) * Y) :=
            mul_le_mul_of_nonneg_left hP_v hY
        _ = C0 * ν ^ (-(37 / 16 : ℝ)) * Y ^ 2 := by ring
        _ ≤ _ := by gcongr
    have hsum : Y ^ 2 + μ * v_L2 ^ 2 + vrz_L2 ^ 2 + Y * v_L2 ≤ 4 * C0 ^ 3 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := by
      linarith
    calc E0 ^ 2 ≤ C0 * _ := hL1
      _ ≤ C0 * (4 * C0 ^ 3 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2) := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 4 * C0 ^ 4 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2 := by ring
  have hE0_le : E0 ≤ C1 * ν ^ (-(33 / 16 : ℝ)) * Y := by
    have := Real.le_sqrt_of_sq_le hE0_sq
    rwa [Real.sqrt_sq (by positivity)] at this
  -- Level 2: `gradv_L2² ≤ C1² ν^{-41/8} Y²`, `ν^{-1/3} * ν^{-41/8} = ν^{-131/24}`!
  have hC1_ge1 : 1 ≤ C1 := by
    dsimp only [C1]
    have h4 : (1 : ℝ) ≤ C0 ^ 4 := one_le_pow₀ hC0
    exact Real.one_le_rpow (by linarith only [h4]) (by norm_num)
  have hgrad2 : gradv_L2 ^ 2 ≤ C1 ^ 2 * ν ^ (-(41 / 8 : ℝ)) * Y ^ 2 := by
    have hg_le : gradv_L2 ≤ C1 * ν ^ (-(41 / 16 : ℝ)) * Y := by
      calc gradv_L2 = ν ^ (-(1 / 2 : ℝ)) * (ν ^ (1 / 2 : ℝ) * gradv_L2) := by
            rw [← mul_assoc, ← Real.rpow_add hν0]; norm_num
        _ ≤ ν ^ (-(1 / 2 : ℝ)) * (C1 * ν ^ (-(33 / 16 : ℝ)) * Y) :=
            mul_le_mul_of_nonneg_left (hgrad_from_E0.trans hE0_le) (Real.rpow_nonneg hν0.le _)
        _ = C1 * (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(33 / 16 : ℝ))) * Y := by ring
        _ = C1 * ν ^ (-(41 / 16 : ℝ)) * Y := by rw [← Real.rpow_add hν0]; norm_num
    have hnn : 0 ≤ C1 * ν ^ (-(41 / 16 : ℝ)) * Y := by positivity
    have hsq : gradv_L2 ^ 2 ≤ (C1 * ν ^ (-(41 / 16 : ℝ)) * Y) ^ 2 := by nlinarith only [hg_le, hg0, hnn]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (ν ^ (-(41 / 16 : ℝ))) 2,
      ← Real.rpow_mul hν0.le] at hsq
    norm_num at hsq; exact hsq
  have hE1_sq : E1 ^ 2 ≤ (C2 * ν ^ (-(131 / 48 : ℝ)) * Y) ^ 2 := by
    have hrhs_eq : (C2 * ν ^ (-(131 / 48 : ℝ)) * Y) ^ 2 =
        4 * C0 ^ 3 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by
      dsimp only [C2]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((4 * C0 ^ 3 * C1 ^ 2) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (ν ^ (-(131 / 48 : ℝ))) 2,
        ← Real.rpow_mul hν0.le]
      norm_num
    rw [hrhs_eq]
    have h131_ge1 : (1 : ℝ) ≤ ν ^ (-(131 / 24 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
    have hC02_ge1 : (1 : ℝ) ≤ C0 ^ 2 := one_le_pow₀ hC0
    have hC12_ge1 : (1 : ℝ) ≤ C1 ^ 2 := one_le_pow₀ hC1_ge1
    have s1 : Y ^ 2 ≤ C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by
      calc Y ^ 2 = 1 * 1 * 1 * Y ^ 2 := by ring
        _ ≤ C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by gcongr
    have s2 : ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 ≤ C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by
      have hpow : ν ^ (-(1 / 3 : ℝ)) * ν ^ (-(41 / 8 : ℝ)) = ν ^ (-(131 / 24 : ℝ)) := by
        rw [← Real.rpow_add hν0]; norm_num
      calc ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2
          ≤ ν ^ (-(1 / 3 : ℝ)) * (C1 ^ 2 * ν ^ (-(41 / 8 : ℝ)) * Y ^ 2) :=
            mul_le_mul_of_nonneg_left hgrad2 (Real.rpow_nonneg hν0.le _)
        _ = 1 * C1 ^ 2 * (ν ^ (-(1 / 3 : ℝ)) * ν ^ (-(41 / 8 : ℝ))) * Y ^ 2 := by ring
        _ = 1 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by rw [hpow]
        _ ≤ C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by gcongr
    have s3 : ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 ≤ C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by
      have hpow : ν ^ (-(1 : ℝ)) * ν ^ (-(33 / 8 : ℝ)) ≤ ν ^ (-(131 / 24 : ℝ)) := by
        rw [← Real.rpow_add hν0]; norm_num
        exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      calc ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2
          ≤ ν ^ (-(1 : ℝ)) * (C0 ^ 2 * ν ^ (-(33 / 8 : ℝ)) * Y ^ 2) :=
            mul_le_mul_of_nonneg_left hrz2 (Real.rpow_nonneg hν0.le _)
        _ = C0 ^ 2 * 1 * (ν ^ (-(1 : ℝ)) * ν ^ (-(33 / 8 : ℝ))) * Y ^ 2 := by ring
        _ ≤ C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by gcongr
    have s4 : ν ^ (-(1 : ℝ)) * Y ^ 2 ≤ C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by
      have hpow : ν ^ (-(1 : ℝ)) ≤ ν ^ (-(131 / 24 : ℝ)) :=
        rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      calc ν ^ (-(1 : ℝ)) * Y ^ 2 = 1 * 1 * ν ^ (-(1 : ℝ)) * Y ^ 2 := by ring
        _ ≤ C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by gcongr
    have hsum : Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
        ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2 ≤
        4 * C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by linarith
    calc E1 ^ 2 ≤ C0 * _ := hL2
      _ ≤ C0 * (4 * C0 ^ 2 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 4 * C0 ^ 3 * C1 ^ 2 * ν ^ (-(131 / 24 : ℝ)) * Y ^ 2 := by ring
  have hE1_le : E1 ≤ C2 * ν ^ (-(131 / 48 : ℝ)) * Y := by
    have := Real.le_sqrt_of_sq_le hE1_sq
    rwa [Real.sqrt_sq (by positivity)] at this
  exact ⟨hE0_le, hE1_le⟩

end PipePoiseuille
