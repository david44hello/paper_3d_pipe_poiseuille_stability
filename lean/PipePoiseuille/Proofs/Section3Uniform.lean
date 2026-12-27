-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Section3Core

/-!
# Section 3 Uniform Resolvent Bounds, Three-Regime Splitting, and One-Step Stokes Parametrix

Proves the complete quantitative estimates of Section 3:
- Proposition 3.3 (`prop:WU-box`): uniform-in-`τ` `(W₁, U)` bound on the finite box
  `max(|n| - 1, 0)² + l² ≤ 4 / ν` with exact `|λ|^{1/4}` cancellation,
- Proposition 3.4 (`prop:axi-resolvent`): uniform-in-`τ` axisymmetric resolvent bound (both
  Case 1 and Case 2 with Cauchy--Schwarz pairing canceling `|λ|^{1/4}`),
- Theorem 3.5 (`thm:resolvent-H2`): three-regime mode splitting (`ν κ² ≥ 4`, `2μ ≤ ν κ² < 4`,
  `ν κ² < 2μ`) yielding the four uniform bounds (`ν^{-5/8}`, `ν^{-27/32}`, bilinear `ν^{-5/4}`,
  `∂_z` `ν^{-17/16}`),
- Theorem 3.6 (`thm:semigroup`): one-step Stokes parametrix (`ν^{-33/16}`, `ν^{-37/16}`) and
  Plancherel enhanced-dissipation semigroup decay (`ν^{-33/16} e^{-μ t}`) without accretivity.
-/

@[expose] public section

namespace PipePoiseuille

/-! ## Subadditivity of `x ↦ x^{1/2}`, `x ↦ x^{1/4}`, and `x ↦ x^{5/4}` -/

lemma rpow_half_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  have hsq : a + b ≤ (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ 2 := by
    have ha2 : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha]; norm_num
    have hb2 : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb]; norm_num
    have hcross : 0 ≤ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
    nlinarith [ha2, hb2, hcross]
  have hle := Real.rpow_le_rpow (add_nonneg ha hb) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))] at hle
  norm_num at hle
  exact hle

lemma rpow_quarter_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 4 : ℝ) ≤ a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ) := by
  have h1 := rpow_half_add_le ha hb
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg ha hb) _) h1
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (add_nonneg ha hb)] at h2
  have h3 := rpow_half_add_le (Real.rpow_nonneg ha (1 / 2 : ℝ)) (Real.rpow_nonneg hb (1 / 2 : ℝ))
  rw [← Real.rpow_mul ha, ← Real.rpow_mul hb] at h3
  norm_num at h2 h3
  exact h2.trans h3

lemma rpow_five_fourths_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (5 / 4 : ℝ) ≤ 2 * (a ^ (5 / 4 : ℝ) + b ^ (5 / 4 : ℝ)) := by
  have hq := rpow_quarter_add_le ha hb
  have hsplit : (a + b) ^ (5 / 4 : ℝ) = (a + b) * (a + b) ^ (1 / 4 : ℝ) := by
    conv_lhs => rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num]
    rw [Real.rpow_add' (add_nonneg ha hb) (by norm_num), Real.rpow_one]
  have ha54 : a * a ^ (1 / 4 : ℝ) = a ^ (5 / 4 : ℝ) := by
    conv_rhs => rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num]
    rw [Real.rpow_add' ha (by norm_num), Real.rpow_one]
  have hb54 : b * b ^ (1 / 4 : ℝ) = b ^ (5 / 4 : ℝ) := by
    conv_rhs => rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num]
    rw [Real.rpow_add' hb (by norm_num), Real.rpow_one]
  have hcheb : a * b ^ (1 / 4 : ℝ) + b * a ^ (1 / 4 : ℝ) ≤
      a * a ^ (1 / 4 : ℝ) + b * b ^ (1 / 4 : ℝ) := by
    have hprod : 0 ≤ (a - b) * (a ^ (1 / 4 : ℝ) - b ^ (1 / 4 : ℝ)) := by
      rcases le_total a b with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
          (sub_nonpos.mpr (Real.rpow_le_rpow ha hab (by norm_num)))
      · exact mul_nonneg (sub_nonneg.mpr hba)
          (sub_nonneg.mpr (Real.rpow_le_rpow hb hba (by norm_num)))
    linarith
  calc (a + b) ^ (5 / 4 : ℝ) = (a + b) * (a + b) ^ (1 / 4 : ℝ) := hsplit
    _ ≤ (a + b) * (a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hq (add_nonneg ha hb)
    _ = (a * a ^ (1 / 4 : ℝ) + b * b ^ (1 / 4 : ℝ)) +
        (a * b ^ (1 / 4 : ℝ) + b * a ^ (1 / 4 : ℝ)) := by ring
    _ ≤ 2 * (a * a ^ (1 / 4 : ℝ) + b * b ^ (1 / 4 : ℝ)) := by linarith
    _ = 2 * (a ^ (5 / 4 : ℝ) + b ^ (5 / 4 : ℝ)) := by rw [ha54, hb54]

/-! ## Helper: Monotone Negative-Power Bound When `|l| ≥ lmin > 0` -/

lemma neg_rpow_le_max_one {x lmin α : ℝ} (hlmin : 0 < lmin) (hx : lmin ≤ x)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    x ^ (-α) ≤ max 1 (lmin ^ (-(1 : ℝ))) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hlmin hx
  have h1 : x ^ (-α) ≤ lmin ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hlmin hx (neg_nonpos.mpr hα0)
  by_cases hl1 : 1 ≤ lmin
  · have hle1 : lmin ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1 (neg_nonpos.mpr hα0)
    exact (h1.trans hle1).trans (le_max_left _ _)
  · push Not at hl1
    have hle : lmin ^ (-α) ≤ lmin ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hlmin hl1.le (by linarith)
    exact (h1.trans hle).trans (le_max_right _ _)

/-! ## Proposition 3.3: Uniform-in-`τ` `(W₁, U)` Box Bound with Exact `|λ|^{1/4}` Cancellation -/

set_option maxHeartbeats 500000 in
/-- Exact 4-term uniform-in-`λ` bound on the multiplier `M(n, l, λ, ν)` in Proposition 3.3
    on the low-mode box `max(|n| - 1, 0)² + l² ≤ 4 / ν` (with `|l| ≥ lmin > 0`, `0 < ν ≤ 1`,
    `1 ≤ |l| / ν`). Every `|λ|^{1/4}` cancels identically! -/
theorem prop_3_6_multiplier_uniform
    {n : ℤ} (hn : n ≠ 0) {l ν lmin : ℝ} (hlmin : 0 < lmin) (hl_ge : lmin ≤ |l|)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hl_nu : 1 ≤ |l| / ν)
    (hbox : (max ((|n| : ℝ) - 1) 0) ^ 2 + l ^ 2 ≤ 4 / ν)
    (lam : ℂ) :
    let A := cwzA n l ν lam 1
    let D := (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)
    let M := A ^ (1 / 2 : ℝ) * ((|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ)) * (|(n : ℝ)|)⁻¹ *
      (|l| ^ (-(1 / 4 : ℝ))) * (D ^ (-(3 / 4 : ℝ)))
    M ≤ (16 * max 1 (lmin ^ (-(1 : ℝ)))) *
      ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
  intro A D M
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hn_ge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have hl_pos : 0 < |l| := lt_of_lt_of_le hlmin hl_ge
  set C_l := max (1 : ℝ) (lmin ^ (-(1 : ℝ)))
  have hCl_ge1 : 1 ≤ C_l := le_max_left _ _
  have hCl_pos : 0 < C_l := lt_of_lt_of_le one_pos hCl_ge1
  have h1_le_n14 : (1 : ℝ) ≤ |(n : ℝ)| ^ (1 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  -- Box bounds: `|l| ≤ 2 ν^{-1/2}` and `|n| ≤ 3 ν^{-1/2}`
  have hl_box : |l| ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by
    have hsq : |l| ^ 2 ≤ (2 * ν ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [sq_abs, mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν0.le]
      norm_num
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      linarith [sq_nonneg (max ((|n| : ℝ) - 1) 0)]
    have hle := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq (by positivity)] at hle
  have hn_box : |(n : ℝ)| ≤ 3 * ν ^ (-(1 / 2 : ℝ)) := by
    have h1 : (|(n : ℝ)| - 1) ^ 2 ≤ 4 / ν := by
      have hcast : (|n| : ℝ) = |(n : ℝ)| := by exact_mod_cast rfl
      rw [hcast, max_eq_left (by linarith)] at hbox
      linarith [sq_nonneg l]
    have h2 : |(n : ℝ)| - 1 ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by
      have hsq : (|(n : ℝ)| - 1) ^ 2 ≤ (2 * ν ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν0.le]
        norm_num; rw [Real.rpow_neg_one, ← div_eq_mul_inv]; exact h1
      have hle := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_sq (by positivity)] at hle
    have h1_le : (1 : ℝ) ≤ ν ^ (-(1 / 2 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
    linarith
  -- Bound `A^{1/2}` by sum of 4 terms
  have hA_half : A ^ (1 / 2 : ℝ) ≤
      (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + 2 * (|l| / ν) ^ (1 / 4 : ℝ) +
        |l| ^ (1 / 2 : ℝ) + |(n : ℝ)| ^ (1 / 2 : ℝ) := by
    have htri_lam : ‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ ≤ |l| * ‖lam‖ / ν + |l| / ν := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hν0.le]
      have hsub : ‖lam - 1‖ ≤ ‖lam‖ + 1 := by simpa [norm_one] using norm_sub_le lam 1
      have h1 : |l| * ‖lam - 1‖ ≤ |l| * (‖lam‖ + 1) := mul_le_mul_of_nonneg_left hsub hl_pos.le
      exact (div_le_div_of_nonneg_right h1 hν0.le).trans_eq (by ring)
    have hterm1 : (‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖) ^ (1 / 2 : ℝ) ≤
        (|l| * ‖lam‖ / ν) ^ (1 / 2 : ℝ) + (|l| / ν) ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow (norm_nonneg _) htri_lam (by norm_num)).trans
        (rpow_half_add_le (by positivity) (by positivity))
    have hterm2 : (|l * 1 / ν|) ^ (1 / 3 : ℝ) ≤ (|l| / ν) ^ (1 / 2 : ℝ) := by
      rw [mul_one, abs_div, abs_of_pos hν0]
      exact Real.rpow_le_rpow_of_exponent_le hl_nu (by norm_num)
    have hA_le : A ≤ (|l| * ‖lam‖ / ν) ^ (1 / 2 : ℝ) + 2 * (|l| / ν) ^ (1 / 2 : ℝ) +
        (|l| + |(n : ℝ)|) := by
      dsimp only [A]; unfold cwzA; simp only [one_pow, Complex.ofReal_one, div_one]
      linarith [hterm1, hterm2]
    have hsqrt2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      have hle := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_sq (by norm_num)] at hle
    calc A ^ (1 / 2 : ℝ)
        ≤ ((|l| * ‖lam‖ / ν) ^ (1 / 2 : ℝ) + 2 * (|l| / ν) ^ (1 / 2 : ℝ) +
            (|l| + |(n : ℝ)|)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by dsimp only [A]; unfold cwzA; positivity) hA_le (by norm_num)
      _ ≤ ((|l| * ‖lam‖ / ν) ^ (1 / 2 : ℝ) + 2 * (|l| / ν) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) +
            (|l| + |(n : ℝ)|) ^ (1 / 2 : ℝ) :=
          rpow_half_add_le (by positivity) (by positivity)
      _ ≤ ((|l| * ‖lam‖ / ν) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) +
            (2 * (|l| / ν) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) +
            (|l| ^ (1 / 2 : ℝ) + |(n : ℝ)| ^ (1 / 2 : ℝ)) := by
          gcongr
          · exact rpow_half_add_le (by positivity) (by positivity)
          · exact rpow_half_add_le hl_pos.le hn_pos.le
      _ ≤ (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + 2 * (|l| / ν) ^ (1 / 4 : ℝ) +
            |l| ^ (1 / 2 : ℝ) + |(n : ℝ)| ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul (by positivity)]
          norm_num
          have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) * (|l| / ν) ^ (1 / 4 : ℝ) ≤
              2 * (|l| / ν) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt2_le (Real.rpow_nonneg (by positivity) _)
          linarith
  have hS : (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) ≤ 2 * (|(n : ℝ)| ^ (5 / 4 : ℝ) + |l| ^ (5 / 4 : ℝ)) :=
    rpow_five_fourths_add_le hn_pos.le hl_pos.le
  have hD_ge_vnl : (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) ≤ D :=
    le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have hD_inv_vnl : D ^ (-(3 / 4 : ℝ)) ≤ ν ^ (-(3 / 8 : ℝ)) * |(n : ℝ)| ^ (-(3 / 8 : ℝ)) *
      |l| ^ (-(3 / 8 : ℝ)) := by
    have hvnl_pos : 0 < |ν * (n : ℝ) * l| := by
      rw [abs_mul, abs_mul, abs_of_pos hν0]; positivity
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hvnl_pos _) hD_ge_vnl
      (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hvnl_pos.le] at h1
    norm_num at h1
    rw [abs_of_pos hν0, Real.mul_rpow (by positivity) hl_pos.le,
      Real.mul_rpow hν0.le hn_pos.le] at h1
    exact h1
  -- Contribution 1: `(|l| ‖lam‖ / ν)^{1/4}` (exact `‖lam‖^{1/4}` cancellation) -> `≤ 2 C_l ν^{-5/8} (|n|^{1/4} + |l|^{7/8})`
  have hT1 : (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * (|(n : ℝ)|)⁻¹ *
      |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ)) ≤
      2 * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
    by_cases hlam0 : lam = 0
    · rw [hlam0, norm_zero, mul_zero, zero_div, Real.zero_rpow (by norm_num)]
      simp only [zero_mul]; positivity
    · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
      have hD_ge_lam : (ν * ‖lam‖ * |l| ^ 2) ^ (1 / 3 : ℝ) ≤ D := by
        have hnorm : ‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖ = ν * ‖lam‖ * |l| ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hν0.le, Real.norm_of_nonneg (sq_nonneg l), sq_abs]
        rw [← hnorm]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
      have hD_inv_lam : D ^ (-(3 / 4 : ℝ)) ≤ ν ^ (-(1 / 4 : ℝ)) * ‖lam‖ ^ (-(1 / 4 : ℝ)) *
          |l| ^ (-(1 / 2 : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hD_ge_lam
          (by norm_num : -(3 / 4 : ℝ) ≤ 0)
        rw [← Real.rpow_mul (by positivity)] at h1; norm_num at h1
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hν0.le hlam_pos.le,
          ← sq_abs l, ← Real.rpow_natCast |l| 2, ← Real.rpow_mul hl_pos.le] at h1
        norm_num at h1; exact h1
      have hpref : (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) * |l| ^ (-(1 / 4 : ℝ)) *
          (ν ^ (-(1 / 4 : ℝ)) * ‖lam‖ ^ (-(1 / 4 : ℝ)) * |l| ^ (-(1 / 2 : ℝ))) =
          ν ^ (-(1 / 2 : ℝ)) * |l| ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow (by positivity) hν0.le, Real.mul_rpow hl_pos.le hlam_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hν0.le]
        have hcl : |l| ^ (1 / 4 : ℝ) * |l| ^ (-(1 / 4 : ℝ)) = 1 := by
          rw [← Real.rpow_add hl_pos]; norm_num
        have hclam : ‖lam‖ ^ (1 / 4 : ℝ) * ‖lam‖ ^ (-(1 / 4 : ℝ)) = 1 := by
          rw [← Real.rpow_add hlam_pos]; norm_num
        have hcnu : ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ)) = ν ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hν0]; norm_num
        calc _ = (|l| ^ (1 / 4 : ℝ) * |l| ^ (-(1 / 4 : ℝ))) *
              (‖lam‖ ^ (1 / 4 : ℝ) * ‖lam‖ ^ (-(1 / 4 : ℝ))) *
              (ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * |l| ^ (-(1 / 2 : ℝ)) := by ring
          _ = ν ^ (-(1 / 2 : ℝ)) * |l| ^ (-(1 / 2 : ℝ)) := by rw [hcl, hclam, hcnu]; ring
      have hl_neg12 : |l| ^ (-(1 / 2 : ℝ)) ≤ C_l :=
        neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
      have hl_neg18 : |l| ^ (-(1 / 8 : ℝ)) ≤ C_l :=
        neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
      have hfrac1 : |(n : ℝ)| ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 2 : ℝ)) ≤
          C_l * |(n : ℝ)| ^ (1 / 4 : ℝ) := by
        have hn_eq : |(n : ℝ)| ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ = |(n : ℝ)| ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
        rw [hn_eq]
        exact (mul_le_mul_of_nonneg_left hl_neg12 (by positivity)).trans_eq (mul_comm _ _)
      have hfrac2 : |l| ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 2 : ℝ)) ≤
          C_l * |l| ^ (7 / 8 : ℝ) := by
        have hl_eq : |l| ^ (5 / 4 : ℝ) * |l| ^ (-(1 / 2 : ℝ)) = |l| ^ (-(1 / 8 : ℝ)) * |l| ^ (7 / 8 : ℝ) := by
          rw [← Real.rpow_add hl_pos, ← Real.rpow_add hl_pos]; norm_num
        have hn_inv : |(n : ℝ)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
        calc |l| ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 2 : ℝ))
            = |(n : ℝ)|⁻¹ * (|l| ^ (5 / 4 : ℝ) * |l| ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ 1 * (|l| ^ (-(1 / 8 : ℝ)) * |l| ^ (7 / 8 : ℝ)) := by
              rw [hl_eq]; exact mul_le_mul_of_nonneg_right hn_inv (by positivity)
          _ ≤ C_l * |l| ^ (7 / 8 : ℝ) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right hl_neg18 (by positivity)
      have hnu_le : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) :=
        rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      calc (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ *
            |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ))
          ≤ (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ *
            |l| ^ (-(1 / 4 : ℝ)) *
            (ν ^ (-(1 / 4 : ℝ)) * ‖lam‖ ^ (-(1 / 4 : ℝ)) * |l| ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = ν ^ (-(1 / 2 : ℝ)) * ((|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 2 : ℝ))) := by
            calc _ = ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) * |l| ^ (-(1 / 4 : ℝ)) *
                    (ν ^ (-(1 / 4 : ℝ)) * ‖lam‖ ^ (-(1 / 4 : ℝ)) * |l| ^ (-(1 / 2 : ℝ)))) *
                    ((|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹) := by ring
              _ = _ := by rw [hpref]; ring
        _ ≤ ν ^ (-(5 / 8 : ℝ)) * (2 * (|(n : ℝ)| ^ (5 / 4 : ℝ) + |l| ^ (5 / 4 : ℝ)) *
              |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = 2 * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 2 : ℝ)) +
              |l| ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 2 * ν ^ (-(5 / 8 : ℝ)) * (C_l * |(n : ℝ)| ^ (1 / 4 : ℝ) + C_l * |l| ^ (7 / 8 : ℝ)) := by
            gcongr
        _ = 2 * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by ring
  -- Helper: common base bound for `(n + l)^{5/4} * |n|^{-11/8} * |l|^{-5/8}`
  have hbase_vnl : ∀ (a b c : ℝ), 0 ≤ a →
      a * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ)) ≤
      2 * a * ν ^ (-(3 / 8 : ℝ)) *
        (|(n : ℝ)| ^ (-(1 / 8 : ℝ)) * |l| ^ (-(5 / 8 : ℝ)) +
         |(n : ℝ)| ^ (-(11 / 8 : ℝ)) * |l| ^ (5 / 8 : ℝ)) := by
    intro a _ _ ha
    have hstep1 : a * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 4 : ℝ)) *
        D ^ (-(3 / 4 : ℝ)) ≤
        a * (2 * (|(n : ℝ)| ^ (5 / 4 : ℝ) + |l| ^ (5 / 4 : ℝ))) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 4 : ℝ)) *
        (ν ^ (-(3 / 8 : ℝ)) * |(n : ℝ)| ^ (-(3 / 8 : ℝ)) * |l| ^ (-(3 / 8 : ℝ))) := by
      gcongr
    have hrew_n1 : |(n : ℝ)| ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |(n : ℝ)| ^ (-(3 / 8 : ℝ)) =
        |(n : ℝ)| ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
    have hrew_n2 : |(n : ℝ)|⁻¹ * |(n : ℝ)| ^ (-(3 / 8 : ℝ)) = |(n : ℝ)| ^ (-(11 / 8 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
    have hrew_l1 : |l| ^ (-(1 / 4 : ℝ)) * |l| ^ (-(3 / 8 : ℝ)) = |l| ^ (-(5 / 8 : ℝ)) := by
      rw [← Real.rpow_add hl_pos]; norm_num
    have hrew_l2 : |l| ^ (5 / 4 : ℝ) * |l| ^ (-(1 / 4 : ℝ)) * |l| ^ (-(3 / 8 : ℝ)) =
        |l| ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add hl_pos, ← Real.rpow_add hl_pos]; norm_num
    refine hstep1.trans_eq ?_
    calc _ = 2 * a * ν ^ (-(3 / 8 : ℝ)) *
          ((|(n : ℝ)| ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |(n : ℝ)| ^ (-(3 / 8 : ℝ))) *
            (|l| ^ (-(1 / 4 : ℝ)) * |l| ^ (-(3 / 8 : ℝ))) +
           (|(n : ℝ)|⁻¹ * |(n : ℝ)| ^ (-(3 / 8 : ℝ))) *
            (|l| ^ (5 / 4 : ℝ) * |l| ^ (-(1 / 4 : ℝ)) * |l| ^ (-(3 / 8 : ℝ)))) := by ring
      _ = _ := by rw [hrew_n1, hrew_n2, hrew_l1, hrew_l2]
  have hn_neg18 : |(n : ℝ)| ^ (-(1 / 8 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
  have hn_neg118 : |(n : ℝ)| ^ (-(11 / 8 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
  -- Contribution 2: `2 * (|l| / ν)^{1/4}` -> `≤ 4 C_l ν^{-5/8} (|n|^{1/4} + |l|^{7/8})`
  have hT2 : (2 * (|l| / ν) ^ (1 / 4 : ℝ)) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ *
      |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ)) ≤
      4 * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
    have hb := hbase_vnl (2 * (|l| / ν) ^ (1 / 4 : ℝ)) 0 0 (by positivity)
    have hnu : (|l| / ν) ^ (1 / 4 : ℝ) * ν ^ (-(3 / 8 : ℝ)) = |l| ^ (1 / 4 : ℝ) * ν ^ (-(5 / 8 : ℝ)) := by
      rw [Real.div_rpow hl_pos.le hν0.le, div_eq_mul_inv, ← Real.rpow_neg hν0.le, mul_assoc,
        ← Real.rpow_add hν0]; norm_num
    have hl1 : |l| ^ (1 / 4 : ℝ) * |l| ^ (-(5 / 8 : ℝ)) = |l| ^ (-(3 / 8 : ℝ)) := by
      rw [← Real.rpow_add hl_pos]; norm_num
    have hl2 : |l| ^ (1 / 4 : ℝ) * |l| ^ (5 / 8 : ℝ) = |l| ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hl_pos]; norm_num
    have hl_neg38 : |l| ^ (-(3 / 8 : ℝ)) ≤ C_l :=
      neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
    refine hb.trans ?_
    calc 2 * (2 * (|l| / ν) ^ (1 / 4 : ℝ)) * ν ^ (-(3 / 8 : ℝ)) *
          (|(n : ℝ)| ^ (-(1 / 8 : ℝ)) * |l| ^ (-(5 / 8 : ℝ)) +
           |(n : ℝ)| ^ (-(11 / 8 : ℝ)) * |l| ^ (5 / 8 : ℝ))
        = 4 * ((|l| / ν) ^ (1 / 4 : ℝ) * ν ^ (-(3 / 8 : ℝ))) *
          (|(n : ℝ)| ^ (-(1 / 8 : ℝ)) * |l| ^ (-(5 / 8 : ℝ)) +
           |(n : ℝ)| ^ (-(11 / 8 : ℝ)) * |l| ^ (5 / 8 : ℝ)) := by ring
      _ = 4 * ν ^ (-(5 / 8 : ℝ)) *
          (|(n : ℝ)| ^ (-(1 / 8 : ℝ)) * (|l| ^ (1 / 4 : ℝ) * |l| ^ (-(5 / 8 : ℝ))) +
           |(n : ℝ)| ^ (-(11 / 8 : ℝ)) * (|l| ^ (1 / 4 : ℝ) * |l| ^ (5 / 8 : ℝ))) := by
          rw [hnu]; ring
      _ = 4 * ν ^ (-(5 / 8 : ℝ)) *
          (|(n : ℝ)| ^ (-(1 / 8 : ℝ)) * |l| ^ (-(3 / 8 : ℝ)) +
           |(n : ℝ)| ^ (-(11 / 8 : ℝ)) * |l| ^ (7 / 8 : ℝ)) := by rw [hl1, hl2]
      _ ≤ 4 * ν ^ (-(5 / 8 : ℝ)) * (1 * C_l + 1 * |l| ^ (7 / 8 : ℝ)) := by gcongr
      _ ≤ 4 * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
          have h1 : 1 * C_l + 1 * |l| ^ (7 / 8 : ℝ) ≤
              C_l * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
            nlinarith [h1_le_n14, hCl_ge1, Real.rpow_nonneg hl_pos.le (7 / 8 : ℝ)]
          calc 4 * ν ^ (-(5 / 8 : ℝ)) * (1 * C_l + 1 * |l| ^ (7 / 8 : ℝ))
              ≤ 4 * ν ^ (-(5 / 8 : ℝ)) * (C_l * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ))) := by
                gcongr
            _ = 4 * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by ring
  -- Contribution 3: `|l|^{1/2}` -> `≤ 4 C_l ν^{-5/8} (|n|^{1/4} + |l|^{7/8})`
  have hT3 : |l| ^ (1 / 2 : ℝ) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ *
      |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ)) ≤
      4 * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
    have hb := hbase_vnl (|l| ^ (1 / 2 : ℝ)) 0 0 (by positivity)
    have hl1 : |l| ^ (1 / 2 : ℝ) * |l| ^ (-(5 / 8 : ℝ)) = |l| ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_add hl_pos]; norm_num
    have hl2 : |l| ^ (1 / 2 : ℝ) * |l| ^ (5 / 8 : ℝ) = |l| ^ (1 / 4 : ℝ) * |l| ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hl_pos, ← Real.rpow_add hl_pos]; norm_num
    have hl14 : |l| ^ (1 / 4 : ℝ) ≤ 2 * ν ^ (-(1 / 8 : ℝ)) := by
      have h1 := Real.rpow_le_rpow hl_pos.le hl_box (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hν0.le] at h1
      norm_num at h1
      have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h2le (by positivity))
    have hl_neg18 : |l| ^ (-(1 / 8 : ℝ)) ≤ C_l :=
      neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
    have hnu38 : ν ^ (-(3 / 8 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hnu50 : ν ^ (-(3 / 8 : ℝ)) * ν ^ (-(1 / 8 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) := by
      rw [← Real.rpow_add hν0]; norm_num
      exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    refine hb.trans ?_
    calc 2 * |l| ^ (1 / 2 : ℝ) * ν ^ (-(3 / 8 : ℝ)) *
          (|(n : ℝ)| ^ (-(1 / 8 : ℝ)) * |l| ^ (-(5 / 8 : ℝ)) +
           |(n : ℝ)| ^ (-(11 / 8 : ℝ)) * |l| ^ (5 / 8 : ℝ))
        = 2 * ν ^ (-(3 / 8 : ℝ)) *
          (|(n : ℝ)| ^ (-(1 / 8 : ℝ)) * (|l| ^ (1 / 2 : ℝ) * |l| ^ (-(5 / 8 : ℝ))) +
           |(n : ℝ)| ^ (-(11 / 8 : ℝ)) * (|l| ^ (1 / 2 : ℝ) * |l| ^ (5 / 8 : ℝ))) := by ring
      _ = 2 * ν ^ (-(3 / 8 : ℝ)) *
          (|(n : ℝ)| ^ (-(1 / 8 : ℝ)) * |l| ^ (-(1 / 8 : ℝ)) +
           |(n : ℝ)| ^ (-(11 / 8 : ℝ)) * (|l| ^ (1 / 4 : ℝ) * |l| ^ (7 / 8 : ℝ))) := by
          rw [hl1, hl2]
      _ ≤ 2 * ν ^ (-(3 / 8 : ℝ)) *
          (1 * C_l + 1 * (2 * ν ^ (-(1 / 8 : ℝ)) * |l| ^ (7 / 8 : ℝ))) := by gcongr
      _ = 2 * C_l * ν ^ (-(3 / 8 : ℝ)) +
          4 * (ν ^ (-(3 / 8 : ℝ)) * ν ^ (-(1 / 8 : ℝ))) * |l| ^ (7 / 8 : ℝ) := by ring
      _ ≤ 2 * C_l * ν ^ (-(5 / 8 : ℝ)) + 4 * ν ^ (-(5 / 8 : ℝ)) * |l| ^ (7 / 8 : ℝ) := by gcongr
      _ ≤ 4 * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
          have h1 : 2 * C_l ≤ 4 * C_l * |(n : ℝ)| ^ (1 / 4 : ℝ) := by nlinarith [h1_le_n14, hCl_pos]
          have h2 : 4 * |l| ^ (7 / 8 : ℝ) ≤ 4 * C_l * |l| ^ (7 / 8 : ℝ) := by
            nlinarith [hCl_ge1, Real.rpow_nonneg hl_pos.le (7 / 8 : ℝ)]
          have hnu_pos : 0 ≤ ν ^ (-(5 / 8 : ℝ)) := Real.rpow_nonneg hν0.le _
          nlinarith
  -- Contribution 4: `|n|^{1/2}` -> `≤ 6 C_l ν^{-5/8} (|n|^{1/4} + |l|^{7/8})`
  have hT4 : |(n : ℝ)| ^ (1 / 2 : ℝ) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ *
      |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ)) ≤
      6 * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
    have hb := hbase_vnl (|(n : ℝ)| ^ (1 / 2 : ℝ)) 0 0 (by positivity)
    have hn1 : |(n : ℝ)| ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (-(1 / 8 : ℝ)) =
        |(n : ℝ)| ^ (1 / 8 : ℝ) * |(n : ℝ)| ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
    have hn2 : |(n : ℝ)| ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (-(11 / 8 : ℝ)) = |(n : ℝ)| ^ (-(7 / 8 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hn_neg78 : |(n : ℝ)| ^ (-(7 / 8 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
    have hn18 : |(n : ℝ)| ^ (1 / 8 : ℝ) ≤ 3 * ν ^ (-(1 / 16 : ℝ)) := by
      have h1 := Real.rpow_le_rpow hn_pos.le hn_box (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hν0.le] at h1
      norm_num at h1
      have h3le : (3 : ℝ) ^ (1 / 8 : ℝ) ≤ 3 := by
        calc (3 : ℝ) ^ (1 / 8 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one 3
      exact h1.trans (mul_le_mul_of_nonneg_right h3le (by positivity))
    have hl_neg58 : |l| ^ (-(5 / 8 : ℝ)) ≤ C_l :=
      neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
    have hl_neg14 : |l| ^ (-(1 / 4 : ℝ)) ≤ C_l :=
      neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
    have hl58 : |l| ^ (5 / 8 : ℝ) = |l| ^ (-(1 / 4 : ℝ)) * |l| ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hl_pos]; norm_num
    have hnu1 : ν ^ (-(3 / 8 : ℝ)) * ν ^ (-(1 / 16 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) := by
      rw [← Real.rpow_add hν0]; norm_num
      exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hnu2 : ν ^ (-(3 / 8 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    refine hb.trans ?_
    calc 2 * |(n : ℝ)| ^ (1 / 2 : ℝ) * ν ^ (-(3 / 8 : ℝ)) *
          (|(n : ℝ)| ^ (-(1 / 8 : ℝ)) * |l| ^ (-(5 / 8 : ℝ)) +
           |(n : ℝ)| ^ (-(11 / 8 : ℝ)) * |l| ^ (5 / 8 : ℝ))
        = 2 * ν ^ (-(3 / 8 : ℝ)) *
          ((|(n : ℝ)| ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (-(1 / 8 : ℝ))) * |l| ^ (-(5 / 8 : ℝ)) +
           (|(n : ℝ)| ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (-(11 / 8 : ℝ))) * |l| ^ (5 / 8 : ℝ)) := by ring
      _ = 2 * ν ^ (-(3 / 8 : ℝ)) *
          ((|(n : ℝ)| ^ (1 / 8 : ℝ) * |(n : ℝ)| ^ (1 / 4 : ℝ)) * |l| ^ (-(5 / 8 : ℝ)) +
           |(n : ℝ)| ^ (-(7 / 8 : ℝ)) * (|l| ^ (-(1 / 4 : ℝ)) * |l| ^ (7 / 8 : ℝ))) := by
          rw [hn1, hn2, hl58]
      _ ≤ 2 * ν ^ (-(3 / 8 : ℝ)) *
          ((3 * ν ^ (-(1 / 16 : ℝ)) * |(n : ℝ)| ^ (1 / 4 : ℝ)) * C_l +
           1 * (C_l * |l| ^ (7 / 8 : ℝ))) := by gcongr
      _ = 6 * C_l * (ν ^ (-(3 / 8 : ℝ)) * ν ^ (-(1 / 16 : ℝ))) * |(n : ℝ)| ^ (1 / 4 : ℝ) +
          2 * C_l * ν ^ (-(3 / 8 : ℝ)) * |l| ^ (7 / 8 : ℝ) := by ring
      _ ≤ 6 * C_l * ν ^ (-(5 / 8 : ℝ)) * |(n : ℝ)| ^ (1 / 4 : ℝ) +
          2 * C_l * ν ^ (-(5 / 8 : ℝ)) * |l| ^ (7 / 8 : ℝ) := by gcongr
      _ ≤ 6 * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
          have hpos : 0 ≤ C_l * ν ^ (-(5 / 8 : ℝ)) * |l| ^ (7 / 8 : ℝ) := by positivity
          linarith
  -- Sum all 4 contributions: `2 + 4 + 4 + 6 = 16`!
  have hfac_nn : 0 ≤ (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 4 : ℝ)) *
      D ^ (-(3 / 4 : ℝ)) := by positivity
  calc M = A ^ (1 / 2 : ℝ) *
        ((|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 4 : ℝ)) *
          D ^ (-(3 / 4 : ℝ))) := by dsimp only [M]; ring
    _ ≤ ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + 2 * (|l| / ν) ^ (1 / 4 : ℝ) +
          |l| ^ (1 / 2 : ℝ) + |(n : ℝ)| ^ (1 / 2 : ℝ)) *
        ((|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ * |l| ^ (-(1 / 4 : ℝ)) *
          D ^ (-(3 / 4 : ℝ))) := mul_le_mul_of_nonneg_right hA_half hfac_nn
    _ = ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ *
          |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ))) +
        ((2 * (|l| / ν) ^ (1 / 4 : ℝ)) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ *
          |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ))) +
        (|l| ^ (1 / 2 : ℝ) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ *
          |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ))) +
        (|(n : ℝ)| ^ (1 / 2 : ℝ) * (|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ) * |(n : ℝ)|⁻¹ *
          |l| ^ (-(1 / 4 : ℝ)) * D ^ (-(3 / 4 : ℝ))) := by ring
    _ ≤ (2 + 4 + 4 + 6) * C_l * ν ^ (-(5 / 8 : ℝ)) *
          (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by linarith [hT1, hT2, hT3, hT4]
    _ = (16 * C_l) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by ring

/-! ## Proposition 3.4: Uniform-in-`τ` Axisymmetric (`n = 0`) Resolvent Algebra -/

/-- Exact Cauchy--Schwarz pairing canceling `|λ|^{1/4}` in Proposition 3.4 (`prop:axi-resolvent`):
    given `Ã ‖Ω₁^b‖ ≤ C₁ (|l λ/ν|^{1/4} + |l/ν|^{1/3} + 1 + |l|^{1/2})` and the dual bound
    `|∂_r W₂^art(1)| ≤ C₂ min(ν^{-1/6}|l|^{-5/6}, (|ν l|^{1/2} + |ν λ l²|^{1/3})^{-1}) ‖G_θ‖`,
    we obtain `|β₀| ‖Ω₁^b‖ ≤ C(lmin) ν^{-5/8} ‖G_θ‖` uniformly in `λ`! -/
theorem prop_3_7_axi_cancellation
    {l ν lmin : ℝ} (hlmin : 0 < lmin) (hl_ge : lmin ≤ |l|)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (lam : ℂ)
    {C1 C2 beta_om G_norm bd_art At_norm : ℝ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hG : 0 ≤ G_norm) (hbd : 0 ≤ bd_art) (_hAt : 0 ≤ At_norm)
    (hbeta : beta_om ≤ At_norm * bd_art)
    (hAt_bound : At_norm ≤ C1 * ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) +
      (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)))
    (hbd1 : bd_art ≤ C2 * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) * G_norm)
    (hbd2 : ((|ν * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) *
      bd_art ≤ C2 * G_norm) :
    beta_om ≤ (4 * C1 * C2 * max 1 (lmin ^ (-(1 : ℝ)))) * ν ^ (-(5 / 8 : ℝ)) * G_norm := by
  have hl_pos : 0 < |l| := lt_of_lt_of_le hlmin hl_ge
  set C_l := max (1 : ℝ) (lmin ^ (-(1 : ℝ)))
  -- Pair `(|l| ‖lam‖ / ν)^{1/4}` with `hbd2` via `(ν ‖lam‖ l²)^{1/4} * (ν |l|)^{1/8} = ν^{3/8} ‖lam‖^{1/4} |l|^{5/8}`
  have hterm_lam : (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) * bd_art ≤
      C2 * C_l * ν ^ (-(5 / 8 : ℝ)) * G_norm := by
    by_cases hlam0 : lam = 0
    · rw [hlam0, norm_zero, mul_zero, zero_div, Real.zero_rpow (by norm_num), zero_mul]
      have : 0 ≤ C_l := le_trans zero_le_one (le_max_left _ _)
      positivity
    · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
      set a := (|ν * l|) ^ (1 / 2 : ℝ)
      set b := (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)
      have ha : 0 < a := by
        have hvl : 0 < |ν * l| := by rw [abs_mul, abs_of_pos hν0]; positivity
        exact Real.rpow_pos_of_pos hvl _
      have hb : 0 < b := by
        have hn : 0 < ‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hν0.le, Real.norm_of_nonneg (sq_nonneg l)]
          have : 0 < l ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hl_pos)
          positivity
        exact Real.rpow_pos_of_pos hn _
      -- `a^{1/4} * b^{3/4} ≤ a + b` since `a^{1/4} ≤ (a+b)^{1/4}` and `b^{3/4} ≤ (a+b)^{3/4}`
      have hab_ge : a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) ≤ a + b := by
        have h1 : a ^ (1 / 4 : ℝ) ≤ (a + b) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow ha.le (le_add_of_nonneg_right hb.le) (by norm_num)
        have h2 : b ^ (3 / 4 : ℝ) ≤ (a + b) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow hb.le (le_add_of_nonneg_left ha.le) (by norm_num)
        calc a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ)
            ≤ (a + b) ^ (1 / 4 : ℝ) * (a + b) ^ (3 / 4 : ℝ) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (a + b) ^ (1 : ℝ) := by rw [← Real.rpow_add (add_pos ha hb)]; norm_num
          _ = a + b := Real.rpow_one _
      have hab_val : a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) =
          ν ^ (3 / 8 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ) * |l| ^ (5 / 8 : ℝ) := by
        dsimp only [a, b]
        have hnorm : ‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖ = ν * ‖lam‖ * |l| ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hν0.le, Real.norm_of_nonneg (sq_nonneg l), sq_abs]
        rw [hnorm, abs_mul, abs_of_pos hν0, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.mul_rpow hν0.le hl_pos.le, Real.mul_rpow (by positivity) (sq_nonneg _),
          Real.mul_rpow hν0.le hlam_pos.le, ← sq_abs l, ← Real.rpow_natCast |l| 2,
          ← Real.rpow_mul hl_pos.le]
        norm_num
        have hnu' : ν ^ (1 / 8 : ℝ) * ν ^ (1 / 4 : ℝ) = ν ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_add hν0]; norm_num
        have hl' : |l| ^ (1 / 8 : ℝ) * |l| ^ (1 / 2 : ℝ) = |l| ^ (5 / 8 : ℝ) := by
          rw [← Real.rpow_add hl_pos]; norm_num
        calc ν ^ (1 / 8 : ℝ) * |l| ^ (1 / 8 : ℝ) * (ν ^ (1 / 4 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ) * |l| ^ (1 / 2 : ℝ))
            = (ν ^ (1 / 8 : ℝ) * ν ^ (1 / 4 : ℝ)) * ‖lam‖ ^ (1 / 4 : ℝ) *
              (|l| ^ (1 / 8 : ℝ) * |l| ^ (1 / 2 : ℝ)) := by ring
          _ = _ := by rw [hnu', hl']
      have hbd_le : bd_art ≤ (ν ^ (3 / 8 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ) * |l| ^ (5 / 8 : ℝ))⁻¹ *
          (C2 * G_norm) := by
        have hmul : (ν ^ (3 / 8 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ) * |l| ^ (5 / 8 : ℝ)) * bd_art ≤
            C2 * G_norm := by
          rw [← hab_val]
          exact (mul_le_mul_of_nonneg_right hab_ge hbd).trans hbd2
        have hpos : 0 < ν ^ (3 / 8 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ) * |l| ^ (5 / 8 : ℝ) := by positivity
        rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
        exact hmul
      have hratio : (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) *
          (ν ^ (3 / 8 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ) * |l| ^ (5 / 8 : ℝ))⁻¹ =
          ν ^ (-(5 / 8 : ℝ)) * |l| ^ (-(3 / 8 : ℝ)) := by
        rw [Real.div_rpow (by positivity) hν0.le, Real.mul_rpow hl_pos.le hlam_pos.le,
          div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hν0.le, ← Real.rpow_neg hν0.le,
          ← Real.rpow_neg hlam_pos.le, ← Real.rpow_neg hl_pos.le]
        have hnu' : ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(3 / 8 : ℝ)) = ν ^ (-(5 / 8 : ℝ)) := by
          rw [← Real.rpow_add hν0]; norm_num
        have hlam' : ‖lam‖ ^ (1 / 4 : ℝ) * ‖lam‖ ^ (-(1 / 4 : ℝ)) = 1 := by
          rw [← Real.rpow_add hlam_pos]; norm_num
        have hl' : |l| ^ (1 / 4 : ℝ) * |l| ^ (-(5 / 8 : ℝ)) = |l| ^ (-(3 / 8 : ℝ)) := by
          rw [← Real.rpow_add hl_pos]; norm_num
        calc _ = (ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(3 / 8 : ℝ))) *
              (‖lam‖ ^ (1 / 4 : ℝ) * ‖lam‖ ^ (-(1 / 4 : ℝ))) *
              (|l| ^ (1 / 4 : ℝ) * |l| ^ (-(5 / 8 : ℝ))) := by ring
          _ = _ := by rw [hnu', hlam', hl']; ring
      have hl_neg38 : |l| ^ (-(3 / 8 : ℝ)) ≤ C_l :=
        neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
      calc (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) * bd_art
          ≤ (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) *
            ((ν ^ (3 / 8 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ) * |l| ^ (5 / 8 : ℝ))⁻¹ * (C2 * G_norm)) :=
            mul_le_mul_of_nonneg_left hbd_le (by positivity)
        _ = (ν ^ (-(5 / 8 : ℝ)) * |l| ^ (-(3 / 8 : ℝ))) * (C2 * G_norm) := by
            rw [← mul_assoc, hratio]
        _ ≤ (ν ^ (-(5 / 8 : ℝ)) * C_l) * (C2 * G_norm) := by gcongr
        _ = C2 * C_l * ν ^ (-(5 / 8 : ℝ)) * G_norm := by ring
  -- Pair the 3 `λ`-independent terms with `hbd1`: `ν^{-1/6} |l|^{-5/6}`
  have hterm_indep : ((|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) * bd_art ≤
      3 * C2 * C_l * ν ^ (-(5 / 8 : ℝ)) * G_norm := by
    have ht1 : (|l| / ν) ^ (1 / 3 : ℝ) * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) ≤
        C_l * ν ^ (-(5 / 8 : ℝ)) := by
      rw [Real.div_rpow hl_pos.le hν0.le, div_eq_mul_inv, ← Real.rpow_neg hν0.le]
      have hnu' : ν ^ (-(1 / 3 : ℝ)) * ν ^ (-(1 / 6 : ℝ)) = ν ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hν0]; norm_num
      have hl' : |l| ^ (1 / 3 : ℝ) * |l| ^ (-(5 / 6 : ℝ)) = |l| ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hl_pos]; norm_num
      have hl_b : |l| ^ (-(1 / 2 : ℝ)) ≤ C_l :=
        neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
      have hnu_b : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) :=
        rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      calc _ = (|l| ^ (1 / 3 : ℝ) * |l| ^ (-(5 / 6 : ℝ))) *
            (ν ^ (-(1 / 3 : ℝ)) * ν ^ (-(1 / 6 : ℝ))) := by ring
        _ = |l| ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) := by rw [hl', hnu']
        _ ≤ C_l * ν ^ (-(5 / 8 : ℝ)) := by gcongr
    have ht2 : 1 * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) ≤ C_l * ν ^ (-(5 / 8 : ℝ)) := by
      rw [one_mul, mul_comm]
      have hl_b : |l| ^ (-(5 / 6 : ℝ)) ≤ C_l :=
        neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
      have hnu_b : ν ^ (-(1 / 6 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) :=
        rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      gcongr
    have ht3 : |l| ^ (1 / 2 : ℝ) * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) ≤
        C_l * ν ^ (-(5 / 8 : ℝ)) := by
      have hl' : |l| ^ (1 / 2 : ℝ) * |l| ^ (-(5 / 6 : ℝ)) = |l| ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hl_pos]; norm_num
      have hl_b : |l| ^ (-(1 / 3 : ℝ)) ≤ C_l :=
        neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
      have hnu_b : ν ^ (-(1 / 6 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) :=
        rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      calc _ = (|l| ^ (1 / 2 : ℝ) * |l| ^ (-(5 / 6 : ℝ))) * ν ^ (-(1 / 6 : ℝ)) := by ring
        _ = |l| ^ (-(1 / 3 : ℝ)) * ν ^ (-(1 / 6 : ℝ)) := by rw [hl']
        _ ≤ C_l * ν ^ (-(5 / 8 : ℝ)) := by gcongr
    calc ((|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) * bd_art
        ≤ ((|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) *
          (C2 * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) * G_norm) :=
          mul_le_mul_of_nonneg_left hbd1 (by positivity)
      _ = ((|l| / ν) ^ (1 / 3 : ℝ) * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) +
           1 * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) +
           |l| ^ (1 / 2 : ℝ) * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ)))) * (C2 * G_norm) := by ring
      _ ≤ (3 * C_l * ν ^ (-(5 / 8 : ℝ))) * (C2 * G_norm) := by
          have hsum :
              (|l| / ν) ^ (1 / 3 : ℝ) * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) +
              1 * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) +
              |l| ^ (1 / 2 : ℝ) * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) ≤
              3 * C_l * ν ^ (-(5 / 8 : ℝ)) := by linarith [ht1, ht2, ht3]
          exact mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = 3 * C2 * C_l * ν ^ (-(5 / 8 : ℝ)) * G_norm := by ring
  calc beta_om ≤ At_norm * bd_art := hbeta
    _ ≤ C1 * ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) *
          bd_art := mul_le_mul_of_nonneg_right hAt_bound hbd
    _ = C1 * ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) * bd_art +
          ((|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) * bd_art) := by ring
    _ ≤ C1 * (C2 * C_l * ν ^ (-(5 / 8 : ℝ)) * G_norm +
          3 * C2 * C_l * ν ^ (-(5 / 8 : ℝ)) * G_norm) := by
        gcongr
    _ = (4 * C1 * C2 * C_l) * ν ^ (-(5 / 8 : ℝ)) * G_norm := by ring

/-! ## Theorem 3.5: Three-Regime Mode Splitting Algebra (`ν κ² ≥ 4`, `2μ ≤ ν κ² < 4`, `ν κ² < 2μ`) -/

/-- Regime 1 (`ν κ² ≥ 4`, `μ ≤ 1/2`): energy absorption gives `‖u‖ ≤ (1/2) ‖f‖` and
    `|l| ‖u‖ ≤ ν^{-1/2} ‖f‖`. -/
theorem thm_3_8_regime1
    {ν κ l μ u_norm grad_norm f_norm : ℝ}
    (hν0 : 0 < ν) (hmu : μ ≤ 1 / 2) (hreg1 : 4 ≤ ν * κ ^ 2)
    (hu0 : 0 ≤ u_norm) (hf0 : 0 ≤ f_norm) (hl_le : |l| ≤ κ)
    (hcoerc : κ ^ 2 * u_norm ^ 2 ≤ grad_norm ^ 2)
    (henergy : ν * grad_norm ^ 2 - μ * u_norm ^ 2 ≤ u_norm ^ 2 + f_norm * u_norm) :
    u_norm ≤ (1 / 2 : ℝ) * f_norm ∧ |l| * u_norm ≤ ν ^ (-(1 / 2 : ℝ)) * f_norm := by
  have h1 : (ν * κ ^ 2 - μ - 1) * u_norm ^ 2 ≤ f_norm * u_norm := by
    have := mul_le_mul_of_nonneg_left hcoerc hν0.le
    nlinarith
  have hcoeff : (2 : ℝ) ≤ ν * κ ^ 2 - μ - 1 := by linarith
  have hu_le : u_norm ≤ (1 / 2 : ℝ) * f_norm := by
    by_cases hu : u_norm = 0
    · rw [hu]; positivity
    · have hup : 0 < u_norm := lt_of_le_of_ne hu0 (Ne.symm hu)
      nlinarith
  have hgrad_le : ν * grad_norm ^ 2 ≤ f_norm ^ 2 := by
    have hmu1 : (μ + 1) * u_norm ^ 2 ≤ (1 / 2 : ℝ) * (ν * κ ^ 2) * u_norm ^ 2 := by
      have : μ + 1 ≤ (1 / 2 : ℝ) * (ν * κ ^ 2) := by linarith
      nlinarith [sq_nonneg u_norm]
    have hhalf : (1 / 2 : ℝ) * ν * grad_norm ^ 2 ≤ f_norm * u_norm := by
      have h2 := mul_le_mul_of_nonneg_left hcoerc hν0.le
      nlinarith
    have hf_u : f_norm * u_norm ≤ (1 / 2 : ℝ) * f_norm ^ 2 := by nlinarith
    linarith
  have hl_u : |l| * u_norm ≤ ν ^ (-(1 / 2 : ℝ)) * f_norm := by
    have hsq : (|l| * u_norm) ^ 2 ≤ (ν ^ (-(1 / 2 : ℝ)) * f_norm) ^ 2 := by
      have hκ_ge : 0 ≤ κ := le_trans (abs_nonneg l) hl_le
      have hl2 : l ^ 2 ≤ κ ^ 2 := by
        rw [← sq_abs l]; nlinarith [abs_nonneg l]
      have h1' : ν * (|l| * u_norm) ^ 2 ≤ f_norm ^ 2 := by
        have hstep : (|l| * u_norm) ^ 2 ≤ grad_norm ^ 2 := by
          rw [mul_pow, sq_abs]
          exact (mul_le_mul_of_nonneg_right hl2 (sq_nonneg u_norm)).trans hcoerc
        exact (mul_le_mul_of_nonneg_left hstep hν0.le).trans hgrad_le
      conv_rhs =>
        rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν0.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_eq_div, le_div_iff₀ hν0, mul_comm]
      exact h1'
    have hle := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq (by positivity)] at hle
  exact ⟨hu_le, hl_u⟩

/-- Regime 2 (`2 μ ≤ ν κ² < 4`): energy absorption yields `‖u‖ ≤ C ν^{-27/32} ‖f‖`! -/
theorem thm_3_8_regime2
    {ν κ μ u_norm grad_norm prod_rz f_norm C1 C2 : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hmu0 : 0 < μ) (hmu_low : C1 * ν ^ (1 / 2 : ℝ) ≤ μ)
    (hC1 : 0 < C1) (hC2 : 1 ≤ C2)
    (hreg2_lo : 2 * μ ≤ ν * κ ^ 2)
    (_hu0 : 0 ≤ u_norm) (hf0 : 0 ≤ f_norm) (_hκ0 : 0 ≤ κ)
    (hcoerc : κ ^ 2 * u_norm ^ 2 ≤ grad_norm ^ 2)
    (henergy : ν * grad_norm ^ 2 - μ * u_norm ^ 2 ≤ 2 * prod_rz + f_norm * u_norm)
    (hprod : prod_rz ≤ C2 * ν ^ (-(19 / 16 : ℝ)) * f_norm ^ 2) :
    u_norm ≤ ((8 * C2 + 2 / C1) / C1) ^ (1 / 2 : ℝ) * ν ^ (-(27 / 32 : ℝ)) * f_norm := by
  have hνκ_pos : 0 < ν * κ ^ 2 := lt_of_lt_of_le (by linarith) hreg2_lo
  -- Absorb `μ u² ≤ (1/2) ν κ² u² ≤ (1/2) ν ‖∇u‖²` and `f u ≤ (1/4) ν κ² u² + (ν κ²)⁻¹ f²`
  have hcs : f_norm * u_norm ≤ (1 / 4 : ℝ) * (ν * κ ^ 2) * u_norm ^ 2 + (ν * κ ^ 2)⁻¹ * f_norm ^ 2 := by
    have hsq : 0 ≤ ((1 / 2 : ℝ) * (ν * κ ^ 2) ^ (1 / 2 : ℝ) * u_norm -
        (ν * κ ^ 2) ^ (-(1 / 2 : ℝ)) * f_norm) ^ 2 := sq_nonneg _
    have h1 : ((ν * κ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = ν * κ ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hνκ_pos.le]; norm_num
    have h2 : ((ν * κ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (ν * κ ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hνκ_pos.le]
      norm_num
      rw [Real.rpow_neg_one, mul_inv, mul_comm]
    have h3 : (ν * κ ^ 2) ^ (1 / 2 : ℝ) * (ν * κ ^ 2) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hνκ_pos]; norm_num
    have hexp : ((1 / 2 : ℝ) * (ν * κ ^ 2) ^ (1 / 2 : ℝ) * u_norm -
        (ν * κ ^ 2) ^ (-(1 / 2 : ℝ)) * f_norm) ^ 2 =
        (1 / 4 : ℝ) * ((ν * κ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 * u_norm ^ 2 -
        ((ν * κ ^ 2) ^ (1 / 2 : ℝ) * (ν * κ ^ 2) ^ (-(1 / 2 : ℝ))) * (f_norm * u_norm) +
        ((ν * κ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 * f_norm ^ 2 := by ring
    rw [h1, h2, h3, one_mul] at hexp
    linarith
  have hquarter : (1 / 4 : ℝ) * (ν * κ ^ 2) * u_norm ^ 2 ≤
      2 * prod_rz + (ν * κ ^ 2)⁻¹ * f_norm ^ 2 := by
    have hcoerc' := mul_le_mul_of_nonneg_left hcoerc hν0.le
    nlinarith
  -- `(ν κ²)⁻¹ ≤ (2 μ)⁻¹ ≤ (2 C1)^{-1} ν^{-1/2} ≤ (2 C1)^{-1} ν^{-19/16}`
  have hinv_lo : (ν * κ ^ 2)⁻¹ ≤ (2 * C1)⁻¹ * ν ^ (-(1 / 2 : ℝ)) := by
    have h1 : 2 * C1 * ν ^ (1 / 2 : ℝ) ≤ ν * κ ^ 2 := by linarith
    have hpos : 0 < 2 * C1 * ν ^ (1 / 2 : ℝ) := by positivity
    calc (ν * κ ^ 2)⁻¹ ≤ (2 * C1 * ν ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ hpos h1
      _ = (2 * C1)⁻¹ * (ν ^ (1 / 2 : ℝ))⁻¹ := mul_inv _ _
      _ = (2 * C1)⁻¹ * ν ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_neg hν0.le]
  have hinv_19 : (ν * κ ^ 2)⁻¹ ≤ (2 * C1)⁻¹ * ν ^ (-(19 / 16 : ℝ)) := by
    have hnu := rpow_neg_le_rpow_neg hν0 hν1 (show (1 / 2 : ℝ) ≤ 19 / 16 by norm_num)
    exact hinv_lo.trans (mul_le_mul_of_nonneg_left hnu (by positivity))
  have hrhs : (1 / 4 : ℝ) * (ν * κ ^ 2) * u_norm ^ 2 ≤
      (2 * C2 + (2 * C1)⁻¹) * ν ^ (-(19 / 16 : ℝ)) * f_norm ^ 2 := by
    calc (1 / 4 : ℝ) * (ν * κ ^ 2) * u_norm ^ 2
        ≤ 2 * prod_rz + (ν * κ ^ 2)⁻¹ * f_norm ^ 2 := hquarter
      _ ≤ 2 * (C2 * ν ^ (-(19 / 16 : ℝ)) * f_norm ^ 2) +
          ((2 * C1)⁻¹ * ν ^ (-(19 / 16 : ℝ))) * f_norm ^ 2 := by
            have := mul_le_mul_of_nonneg_right hinv_19 (sq_nonneg f_norm)
            linarith [hprod]
      _ = (2 * C2 + (2 * C1)⁻¹) * ν ^ (-(19 / 16 : ℝ)) * f_norm ^ 2 := by ring
  -- Divide by `(1/4) ν κ² ≥ (1/2) C1 ν^{1/2}`
  have hu_sq : u_norm ^ 2 ≤ ((8 * C2 + 2 / C1) / C1) * ν ^ (-(27 / 16 : ℝ)) * f_norm ^ 2 := by
    have hdiv_ge : (1 / 2 : ℝ) * C1 * ν ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) * (ν * κ ^ 2) := by linarith
    have hmul : ((1 / 2 : ℝ) * C1 * ν ^ (1 / 2 : ℝ)) * u_norm ^ 2 ≤
        (2 * C2 + (2 * C1)⁻¹) * ν ^ (-(19 / 16 : ℝ)) * f_norm ^ 2 :=
      (mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg u_norm)).trans (by linarith [hrhs])
    have hpos : 0 < (1 / 2 : ℝ) * C1 * ν ^ (1 / 2 : ℝ) := by positivity
    have hdiv_le : u_norm ^ 2 ≤
        ((2 * C2 + (2 * C1)⁻¹) * ν ^ (-(19 / 16 : ℝ)) * f_norm ^ 2) /
          ((1 / 2 : ℝ) * C1 * ν ^ (1 / 2 : ℝ)) := (le_div_iff₀ hpos).mpr (by linarith)
    have hnu_div : ν ^ (-(19 / 16 : ℝ)) / ν ^ (1 / 2 : ℝ) = ν ^ (-(27 / 16 : ℝ)) := by
      rw [← Real.rpow_sub hν0]; norm_num
    have hconst : (2 * C2 + (2 * C1)⁻¹) / ((1 / 2 : ℝ) * C1) = (4 * C2 + 1 / C1) / C1 := by
      field_simp [hC1.ne']; ring
    have hrew : ((2 * C2 + (2 * C1)⁻¹) * ν ^ (-(19 / 16 : ℝ)) * f_norm ^ 2) /
        ((1 / 2 : ℝ) * C1 * ν ^ (1 / 2 : ℝ)) =
        ((4 * C2 + 1 / C1) / C1) * ν ^ (-(27 / 16 : ℝ)) * f_norm ^ 2 := by
      calc _ = ((2 * C2 + (2 * C1)⁻¹) / ((1 / 2 : ℝ) * C1)) *
            (ν ^ (-(19 / 16 : ℝ)) / ν ^ (1 / 2 : ℝ)) * f_norm ^ 2 := by ring
        _ = _ := by rw [hconst, hnu_div]
    have hconst_le : (4 * C2 + 1 / C1) / C1 ≤ (8 * C2 + 2 / C1) / C1 := by
      refine div_le_div_of_nonneg_right ?_ hC1.le
      have h1 : 0 < 1 / C1 := by positivity
      have h2 : 0 < C2 := by linarith
      rw [show (2 : ℝ) / C1 = 2 * (1 / C1) by ring]
      linarith
    rw [hrew] at hdiv_le
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hν0.le _)) (sq_nonneg f_norm))
  have hsq2 : u_norm ^ 2 ≤ (((8 * C2 + 2 / C1) / C1) ^ (1 / 2 : ℝ) * ν ^ (-(27 / 32 : ℝ)) * f_norm) ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (((8 * C2 + 2 / C1) / C1) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (ν ^ (-(27 / 32 : ℝ))) 2,
      ← Real.rpow_mul hν0.le]
    norm_num
    exact hu_sq
  have hle := Real.le_sqrt_of_sq_le hsq2
  rwa [Real.sqrt_sq (by positivity)] at hle

end PipePoiseuille
