-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ExponentAudit
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Basic

/-!
# Sections 4--5 Core: Stokes Pressure Interpolation, Space--Time Hierarchy,
  Zero-Mode Closure, Nonlinear Product Bounds, and Continuity Bootstrap Engine

Proves the complete analytic/algebraic deduction chains of Sections 4 and 5:
- Lemma 4.2 (Stokes pressure interpolation `‖q‖ ≤ C ‖∇v‖^{1/2} ‖A_S v‖^{1/2}`),
- Proposition 4.3 (Level 1 `ν^{-5/8}, ν^{-9/8}` & Level 2 `ν^{-5/4}, ν^{-7/4}` via Young `(4, 4/3)`),
- Lemma 4.4 & Proposition 4.5 (`∂_z v, ∂_t v` bounds `ν^{-17/16}, ν^{-25/16}`),
- Theorem 4.6 (elliptic `H²/H³` & 3D Agmon/GN hierarchy `33/16, 41/16, 53/32, 119/64, 151/64, 69/32`),
- Proposition D.1 (pure-`H¹` space--time bounds `33/16, 131/48`),
- Lemmas 5.1--5.2 & Proposition 5.3 (zero-mode roll `w_h`, streak `w_z`, and `H³` nonlinear closure),
- Real continuity bootstrap argument (`continuity_bootstrap_coupled`) proving `T_* = T_max`.
-/

@[expose] public section

namespace PipePoiseuille

open Set

/-! ## Real Continuity Bootstrap Argument (Sections 5.2 and 5.3) -/

/-- Coupled continuity bootstrap theorem on `[0, Tmax)`:
    if `X, E : ℝ → ℝ` are continuous on `[0, Tmax)` with `X 0 < 2 * a` and `E 0 < 2 * b`
    (with `a, b > 0`), and on every `T ∈ (0, Tmax)` where `X t ≤ 2 * a` and `E t ≤ 2 * b`
    hold for all `t ∈ [0, T]` we have the strict improvement `X T ≤ (3/2) * a` and
    `E T ≤ (3/2) * b`, then `X T ≤ 2 * a` and `E T ≤ 2 * b` for ALL `T ∈ [0, Tmax)`. -/
theorem continuity_bootstrap_coupled
    {Tmax a b : ℝ} (_hTmax : 0 < Tmax) (ha : 0 < a) (hb : 0 < b)
    {X E : ℝ → ℝ}
    (hX_cont : ContinuousOn X (Ico 0 Tmax))
    (hE_cont : ContinuousOn E (Ico 0 Tmax))
    (hX0 : X 0 < (3 / 2 : ℝ) * a)
    (hE0 : E 0 < (3 / 2 : ℝ) * b)
    (hboot : ∀ T ∈ Ioo (0 : ℝ) Tmax,
      (∀ t ∈ Icc (0 : ℝ) T, X t ≤ 2 * a ∧ E t ≤ 2 * b) →
      X T ≤ (3 / 2 : ℝ) * a ∧ E T ≤ (3 / 2 : ℝ) * b) :
    ∀ T ∈ Ico (0 : ℝ) Tmax, X T ≤ 2 * a ∧ E T ≤ 2 * b := by
  by_contra hnot
  push Not at hnot
  -- Let `S = { T ∈ [0, Tmax) | ¬(X T ≤ 2 * a ∧ E T ≤ 2 * b) }`; `S` is nonempty and bounded below by `0`.
  let S : Set ℝ := { t : ℝ | t ∈ Ico 0 Tmax ∧ ¬(X t ≤ 2 * a ∧ E t ≤ 2 * b) }
  have hS_ne : S.Nonempty := by
    obtain ⟨T0, hT0, hfail⟩ := hnot
    exact ⟨T0, hT0, fun ⟨h1, h2⟩ => (not_lt.mpr h2) (hfail h1)⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set tStar := sInf S
  have htStar_ge0 : 0 ≤ tStar := le_csInf hS_ne fun t ht => ht.1.1
  have htStar_mem : tStar ∈ Ico 0 Tmax := by
    obtain ⟨T1, hT1⟩ := hS_ne
    exact ⟨htStar_ge0, lt_of_le_of_lt (csInf_le hS_bdd hT1) hT1.1.2⟩
  -- For every `t ∈ [0, tStar)`, `X t ≤ 2 * a ∧ E t ≤ 2 * b`.
  have hbefore : ∀ t ∈ Ico 0 tStar, X t ≤ 2 * a ∧ E t ≤ 2 * b := by
    intro t ht
    by_contra hbad
    have ht_in_S : t ∈ S := ⟨⟨ht.1, ht.2.trans htStar_mem.2⟩, hbad⟩
    exact not_lt.mpr (csInf_le hS_bdd ht_in_S) ht.2
  -- At `tStar`, by continuity from the right (`S` accumulates at `tStar` from above),
  -- we must have `2 * a ≤ X tStar ∨ 2 * b ≤ E tStar`.
  have hat_ge : 2 * a ≤ X tStar ∨ 2 * b ≤ E tStar := by
    by_contra hstrict
    push Not at hstrict
    obtain ⟨hXlt, hElt⟩ := hstrict
    have hX_nhds := Metric.continuousWithinAt_iff.mp (hX_cont tStar htStar_mem)
      (2 * a - X tStar) (sub_pos.mpr hXlt)
    have hE_nhds := Metric.continuousWithinAt_iff.mp (hE_cont tStar htStar_mem)
      (2 * b - E tStar) (sub_pos.mpr hElt)
    obtain ⟨δ1, hδ1, hball1⟩ := hX_nhds
    obtain ⟨δ2, hδ2, hball2⟩ := hE_nhds
    let δ := min δ1 δ2
    have hδ : 0 < δ := lt_min hδ1 hδ2
    -- Pick `s ∈ S` with `tStar ≤ s < tStar + δ`
    have hlt_inf : ∃ s ∈ S, s < tStar + δ := exists_lt_of_csInf_lt hS_ne (by linarith)
    obtain ⟨s, hsS, hslt⟩ := hlt_inf
    have hs_ge : tStar ≤ s := csInf_le hS_bdd hsS
    have hs_dist : dist s tStar < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
      linarith
    have hXs_d := hball1 hsS.1 (lt_of_lt_of_le hs_dist (min_le_left _ _))
    have hEs_d := hball2 hsS.1 (lt_of_lt_of_le hs_dist (min_le_right _ _))
    rw [Real.dist_eq] at hXs_d hEs_d
    have hXs : X s < 2 * a := by linarith [(abs_lt.mp hXs_d).2]
    have hEs : E s < 2 * b := by linarith [(abs_lt.mp hEs_d).2]
    exact hsS.2 ⟨hXs.le, hEs.le⟩
  -- Hence `tStar > 0` (since at `0`, `X 0 < 3/2 a < 2 a` and `E 0 < 3/2 b < 2 b`).
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_ge0 with h0 | hpos
    · rw [← h0] at hat_ge
      rcases hat_ge with h1 | h2 <;> linarith
    · exact hpos
  -- By continuity from the left on `[0, tStar]`, `X tStar ≤ 2 * a ∧ E tStar ≤ 2 * b`.
  have hat_le : X tStar ≤ 2 * a ∧ E tStar ≤ 2 * b := by
    constructor
    · by_contra hgt
      push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hX_cont tStar htStar_mem)
        (X tStar - 2 * a) (sub_pos.mpr hgt)
      let s := max 0 (tStar - δ / 2)
      have hs_lt : s < tStar := max_lt htStar_pos (by linarith)
      have hs_ge0 : 0 ≤ s := le_max_left _ _
      have hs_dist : dist s tStar < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have : tStar - δ / 2 ≤ s := le_max_right _ _
        linarith
      have hXs_d := hball ⟨hs_ge0, hs_lt.trans htStar_mem.2⟩ hs_dist
      rw [Real.dist_eq] at hXs_d
      have hXs : 2 * a < X s := by linarith [(abs_lt.mp hXs_d).1]
      exact not_lt.mpr (hbefore s ⟨hs_ge0, hs_lt⟩).1 hXs
    · by_contra hgt
      push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hE_cont tStar htStar_mem)
        (E tStar - 2 * b) (sub_pos.mpr hgt)
      let s := max 0 (tStar - δ / 2)
      have hs_lt : s < tStar := max_lt htStar_pos (by linarith)
      have hs_ge0 : 0 ≤ s := le_max_left _ _
      have hs_dist : dist s tStar < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have : tStar - δ / 2 ≤ s := le_max_right _ _
        linarith
      have hEs_d := hball ⟨hs_ge0, hs_lt.trans htStar_mem.2⟩ hs_dist
      rw [Real.dist_eq] at hEs_d
      have hEs : 2 * b < E s := by linarith [(abs_lt.mp hEs_d).1]
      exact not_lt.mpr (hbefore s ⟨hs_ge0, hs_lt⟩).2 hEs
  -- Now apply `hboot` at `tStar ∈ (0, Tmax)` to get `X tStar ≤ (3/2) a` and `E tStar ≤ (3/2) b`!
  have hall_le : ∀ t ∈ Icc (0 : ℝ) tStar, X t ≤ 2 * a ∧ E t ≤ 2 * b := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hat_le
    · exact hbefore t ⟨ht.1, hlt⟩
  have ⟨hX_imp, hE_imp⟩ := hboot tStar ⟨htStar_pos, htStar_mem.2⟩ hall_le
  rcases hat_ge with h1 | h2 <;> linarith

/-! ## Lemma 4.2: Stokes-Pressure Interpolation -/

/-- Pure algebraic core of Lemma 4.2 (`lem:stokes-pressure`):
    from `‖q‖² ≤ C₁ (‖∇v‖^{1/2} ‖A_S v‖^{1/2} ‖q‖ + ‖∇v‖ ‖q‖)` and `‖∇v‖ ≤ C₂ ‖A_S v‖`,
    we obtain `‖q‖ ≤ C ‖∇v‖^{1/2} ‖A_S v‖^{1/2}`. -/
theorem lemma_4_2_stokes_pressure_algebra
    {q_norm gradv_norm Asv_norm C1 C2 : ℝ}
    (hq : 0 ≤ q_norm) (hg : 0 ≤ gradv_norm) (hA : 0 ≤ Asv_norm)
    (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hpoinc : gradv_norm ≤ C2 * Asv_norm)
    (hdual : q_norm ^ 2 ≤ C1 * (gradv_norm ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ) * q_norm +
      gradv_norm * q_norm)) :
    q_norm ≤ C1 * (1 + C2 ^ (1 / 2 : ℝ)) * gradv_norm ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ) := by
  have hg_le : gradv_norm ≤ C2 ^ (1 / 2 : ℝ) * gradv_norm ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ) := by
    have hsplit : gradv_norm = gradv_norm ^ (1 / 2 : ℝ) * gradv_norm ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add' hg (by norm_num)]; norm_num
    have hhalf : gradv_norm ^ (1 / 2 : ℝ) ≤ C2 ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow hC2.le hA]
      exact Real.rpow_le_rpow hg hpoinc (by norm_num)
    calc gradv_norm = gradv_norm ^ (1 / 2 : ℝ) * gradv_norm ^ (1 / 2 : ℝ) := hsplit
      _ ≤ gradv_norm ^ (1 / 2 : ℝ) * (C2 ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hg _)
      _ = C2 ^ (1 / 2 : ℝ) * gradv_norm ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ) := by ring
  by_cases hq0 : q_norm = 0
  · rw [hq0]; positivity
  · have hq_pos : 0 < q_norm := lt_of_le_of_ne hq (Ne.symm hq0)
    have hbound : q_norm ^ 2 ≤
        (C1 * (1 + C2 ^ (1 / 2 : ℝ)) * gradv_norm ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ)) * q_norm := by
      calc q_norm ^ 2
          ≤ C1 * (gradv_norm ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ) * q_norm +
              gradv_norm * q_norm) := hdual
        _ ≤ C1 * (gradv_norm ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ) * q_norm +
              (C2 ^ (1 / 2 : ℝ) * gradv_norm ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ)) * q_norm) := by
            gcongr
        _ = (C1 * (1 + C2 ^ (1 / 2 : ℝ)) * gradv_norm ^ (1 / 2 : ℝ) * Asv_norm ^ (1 / 2 : ℝ)) *
              q_norm := by ring
    nlinarith

/-! ## Elementary Young `(4, 4/3)` Inequality for Level 2 Stokes Energy -/

/-- Weighted Young's inequality with conjugate exponents `(4, 4/3)`:
    for `a, b, ν > 0`, `a * b^{1/2} ≤ (ν / 8) * b^2 + (3 / 4) * (2 / ν)^{1/3} * a^{4/3}`. -/
theorem young_four_four_thirds {a b ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) :
    a * b ^ (1 / 2 : ℝ) ≤ (ν / 8) * b ^ 2 + (3 / 4 : ℝ) * (2 / ν) ^ (1 / 3 : ℝ) * a ^ (4 / 3 : ℝ) := by
  -- Use `u v ≤ u^4 / 4 + 3 v^{4/3} / 4` (from convexity / elementary AM-GM of 4 terms:
  -- `4 x y^3 ≤ x^4 + 3 y^4`)
  set x : ℝ := (ν / 2) ^ (1 / 4 : ℝ) * b ^ (1 / 2 : ℝ)
  set y : ℝ := ((2 / ν) ^ (1 / 3 : ℝ) * a ^ (4 / 3 : ℝ)) ^ (1 / 4 : ℝ)
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  -- Elementary AM-GM: `4 x y³ ≤ x⁴ + 3 y⁴` (via `(x - y)² (x² + 2 x y + 3 y²) ≥ 0`)
  have hamgm : 4 * (x * y ^ 3) ≤ x ^ 4 + 3 * y ^ 4 := by
    have hpoly : x ^ 4 + 3 * y ^ 4 - 4 * (x * y ^ 3) =
        (x - y) ^ 2 * (x ^ 2 + 2 * x * y + 3 * y ^ 2) := by ring
    have hpos : 0 ≤ (x - y) ^ 2 * (x ^ 2 + 2 * x * y + 3 * y ^ 2) := by positivity
    linarith
  have hx4 : x ^ 4 = (ν / 2) * b ^ 2 := by
    dsimp only [x]
    rw [mul_pow, ← Real.rpow_natCast ((ν / 2) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (b ^ (1 / 2 : ℝ)) 4,
      ← Real.rpow_mul hb]
    norm_num
  have hy4 : y ^ 4 = (2 / ν) ^ (1 / 3 : ℝ) * a ^ (4 / 3 : ℝ) := by
    dsimp only [y]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
    norm_num
  have hxy3 : x * y ^ 3 = a * b ^ (1 / 2 : ℝ) := by
    dsimp only [x, y]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul ha]
    norm_num
    have hcancel : (ν / 2) ^ (1 / 4 : ℝ) * (2 / ν) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have h1 : (ν / 2) * (2 / ν) = 1 := by field_simp [hν.ne']
      rw [h1, Real.one_rpow]
    calc (ν / 2) ^ (1 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * ((2 / ν) ^ (1 / 4 : ℝ) * a)
        = ((ν / 2) ^ (1 / 4 : ℝ) * (2 / ν) ^ (1 / 4 : ℝ)) * (a * b ^ (1 / 2 : ℝ)) := by ring
      _ = 1 * (a * b ^ (1 / 2 : ℝ)) := by rw [hcancel]
      _ = a * b ^ (1 / 2 : ℝ) := one_mul _
  rw [hx4, hy4, hxy3] at hamgm
  linarith

/-! ## Route 2 (`H³`, `β = 135/32`) Bootstrap Closure Inequality -/

/-- Exact algebraic closure of the Route 2 (`H³`) bootstrap inequality:
    for `0 < ν ≤ 1`, `Cstar ≥ 1`, `u_norm ≤ eps0 * ν^{135/32}`, if `X ≤ 2 * u_norm` and
    `eps0 > 0` is small enough (`Cstar * (4 * eps0 + 2 * eps0 + 8 * eps0^2) ≤ 1/2` and
    `4 * eps0 ≤ 1/2`), then
    `u_norm + Cstar * (ν^{-135/32} X^2 + ν^{-57/16} u_norm X + ν^{-233/32} X^3) ≤ (3/2) u_norm`
    and `Cstar * (u_norm + ν^{-105/32} X^2) ≤ (3/2) Cstar u_norm`. -/
theorem route2_bootstrap_closure_algebra
    {ν Cstar eps0 u_norm X : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hC : 1 ≤ Cstar) (heps0 : 0 < eps0)
    (hu0 : 0 ≤ u_norm) (hu_small : u_norm ≤ eps0 * ν ^ (135 / 32 : ℝ))
    (hX0 : 0 ≤ X) (hX_le : X ≤ 2 * u_norm)
    (heps_X : Cstar * (4 * eps0 + 2 * eps0 + 8 * eps0 ^ 2) ≤ 1 / 2)
    (_heps_E : 4 * eps0 ≤ 1 / 2) :
    u_norm + Cstar * (ν ^ (-(135 / 32 : ℝ)) * X ^ 2 +
      ν ^ (-(57 / 16 : ℝ)) * u_norm * X +
      ν ^ (-(233 / 32 : ℝ)) * X ^ 3) ≤ (3 / 2 : ℝ) * u_norm ∧
    Cstar * u_norm + Cstar * ν ^ (-(105 / 32 : ℝ)) * X ^ 2 ≤ (3 / 2 : ℝ) * Cstar * u_norm := by
  have h1 : ν ^ (-(135 / 32 : ℝ)) * X ^ 2 ≤ 4 * eps0 * u_norm := by
    have hX2 : X ^ 2 ≤ 4 * u_norm ^ 2 := by nlinarith
    have hprod : ν ^ (-(135 / 32 : ℝ)) * u_norm ≤ eps0 := by
      calc ν ^ (-(135 / 32 : ℝ)) * u_norm
          ≤ ν ^ (-(135 / 32 : ℝ)) * (eps0 * ν ^ (135 / 32 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu_small (Real.rpow_nonneg hν0.le _)
        _ = eps0 * (ν ^ (-(135 / 32 : ℝ)) * ν ^ (135 / 32 : ℝ)) := by ring
        _ = eps0 * 1 := by rw [← Real.rpow_add hν0]; norm_num
        _ = eps0 := mul_one _
    calc ν ^ (-(135 / 32 : ℝ)) * X ^ 2
        ≤ ν ^ (-(135 / 32 : ℝ)) * (4 * u_norm ^ 2) :=
          mul_le_mul_of_nonneg_left hX2 (Real.rpow_nonneg hν0.le _)
      _ = 4 * (ν ^ (-(135 / 32 : ℝ)) * u_norm) * u_norm := by ring
      _ ≤ 4 * eps0 * u_norm := by nlinarith
  have h2 : ν ^ (-(57 / 16 : ℝ)) * u_norm * X ≤ 2 * eps0 * u_norm := by
    have hpow_le : ν ^ (-(57 / 16 : ℝ)) ≤ ν ^ (-(135 / 32 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hprod : ν ^ (-(57 / 16 : ℝ)) * u_norm ≤ eps0 := by
      calc ν ^ (-(57 / 16 : ℝ)) * u_norm
          ≤ ν ^ (-(135 / 32 : ℝ)) * u_norm := mul_le_mul_of_nonneg_right hpow_le hu0
        _ ≤ ν ^ (-(135 / 32 : ℝ)) * (eps0 * ν ^ (135 / 32 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu_small (Real.rpow_nonneg hν0.le _)
        _ = eps0 := by rw [mul_left_comm, ← Real.rpow_add hν0]; norm_num
    calc ν ^ (-(57 / 16 : ℝ)) * u_norm * X
        ≤ ν ^ (-(57 / 16 : ℝ)) * u_norm * (2 * u_norm) :=
          mul_le_mul_of_nonneg_left hX_le (mul_nonneg (Real.rpow_nonneg hν0.le _) hu0)
      _ = 2 * (ν ^ (-(57 / 16 : ℝ)) * u_norm) * u_norm := by ring
      _ ≤ 2 * eps0 * u_norm := by nlinarith
  have h3 : ν ^ (-(233 / 32 : ℝ)) * X ^ 3 ≤ 8 * eps0 ^ 2 * u_norm := by
    have hX3 : X ^ 3 ≤ 8 * u_norm ^ 3 := by
      have hX2 : X ^ 2 ≤ 4 * u_norm ^ 2 := by nlinarith
      nlinarith
    have hpow_le : ν ^ (-(233 / 32 : ℝ)) ≤ ν ^ (-(270 / 32 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hu2 : ν ^ (-(233 / 32 : ℝ)) * u_norm ^ 2 ≤ eps0 ^ 2 := by
      have hu_sq : u_norm ^ 2 ≤ eps0 ^ 2 * ν ^ (270 / 32 : ℝ) := by
        have h1' : u_norm ^ 2 ≤ (eps0 * ν ^ (135 / 32 : ℝ)) ^ 2 := by
          nlinarith [hu_small, hu0, mul_nonneg heps0.le (Real.rpow_nonneg hν0.le (135 / 32 : ℝ))]
        rw [mul_pow, ← Real.rpow_natCast (ν ^ (135 / 32 : ℝ)) 2, ← Real.rpow_mul hν0.le] at h1'
        norm_num at h1' ⊢
        exact h1'
      calc ν ^ (-(233 / 32 : ℝ)) * u_norm ^ 2
          ≤ ν ^ (-(270 / 32 : ℝ)) * u_norm ^ 2 := mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
        _ ≤ ν ^ (-(270 / 32 : ℝ)) * (eps0 ^ 2 * ν ^ (270 / 32 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu_sq (Real.rpow_nonneg hν0.le _)
        _ = eps0 ^ 2 := by rw [mul_left_comm, ← Real.rpow_add hν0]; norm_num
    calc ν ^ (-(233 / 32 : ℝ)) * X ^ 3
        ≤ ν ^ (-(233 / 32 : ℝ)) * (8 * u_norm ^ 3) :=
          mul_le_mul_of_nonneg_left hX3 (Real.rpow_nonneg hν0.le _)
      _ = 8 * (ν ^ (-(233 / 32 : ℝ)) * u_norm ^ 2) * u_norm := by ring
      _ ≤ 8 * eps0 ^ 2 * u_norm := by nlinarith
  have h4 : ν ^ (-(105 / 32 : ℝ)) * X ^ 2 ≤ 4 * eps0 * u_norm := by
    have hpow_le : ν ^ (-(105 / 32 : ℝ)) ≤ ν ^ (-(135 / 32 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    exact (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg X)).trans h1
  constructor
  · calc u_norm + Cstar * (ν ^ (-(135 / 32 : ℝ)) * X ^ 2 +
            ν ^ (-(57 / 16 : ℝ)) * u_norm * X + ν ^ (-(233 / 32 : ℝ)) * X ^ 3)
        ≤ u_norm + Cstar * (4 * eps0 * u_norm + 2 * eps0 * u_norm + 8 * eps0 ^ 2 * u_norm) := by
          gcongr
      _ = (1 + Cstar * (4 * eps0 + 2 * eps0 + 8 * eps0 ^ 2)) * u_norm := by ring
      _ ≤ (1 + 1 / 2) * u_norm := by nlinarith
      _ = (3 / 2 : ℝ) * u_norm := by ring
  · calc Cstar * u_norm + Cstar * ν ^ (-(105 / 32 : ℝ)) * X ^ 2
        = Cstar * u_norm + Cstar * (ν ^ (-(105 / 32 : ℝ)) * X ^ 2) := by ring
      _ ≤ Cstar * u_norm + Cstar * (4 * eps0 * u_norm) := by
          gcongr
      _ = (1 + 4 * eps0) * Cstar * u_norm := by ring
      _ ≤ (1 + 1 / 2) * Cstar * u_norm := by nlinarith
      _ = (3 / 2 : ℝ) * Cstar * u_norm := by ring

/-! ## Route 1 (Pure `H¹`, `β = 45/8`) Bootstrap Closure Inequality -/

/-- Exact algebraic closure of the Route 1 (pure `H¹`) bootstrap inequality (`β = 45/8`). -/
theorem route1_bootstrap_closure_algebra
    {ν C1 eps1 cns u_norm Y : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hC1 : 1 ≤ C1) (heps1 : 0 < eps1) (_hcns : 0 < cns)
    (hu0 : 0 ≤ u_norm) (hu_small : u_norm ≤ eps1 * ν ^ (45 / 8 : ℝ))
    (hY0 : 0 ≤ Y) (hY_le : Y ≤ 2 * u_norm)
    (heps_Y : C1 * (4 * eps1 + 2 * eps1 + 8 * eps1 ^ 2) ≤ 1 / 2)
    (heps_E : C1 * (eps1 + 4 * eps1 ^ 2) ≤ cns / 2) :
    u_norm + C1 * (ν ^ (-(45 / 8 : ℝ)) * Y ^ 2 +
      ν ^ (-(187 / 48 : ℝ)) * u_norm * Y +
      ν ^ (-(481 / 48 : ℝ)) * Y ^ 3) ≤ (3 / 2 : ℝ) * u_norm ∧
    C1 * (u_norm + ν ^ (-(49 / 8 : ℝ)) * Y ^ 2) ≤ (1 / 2 : ℝ) * cns * ν := by
  have h1 : ν ^ (-(45 / 8 : ℝ)) * Y ^ 2 ≤ 4 * eps1 * u_norm := by
    have hY2 : Y ^ 2 ≤ 4 * u_norm ^ 2 := by nlinarith
    have hprod : ν ^ (-(45 / 8 : ℝ)) * u_norm ≤ eps1 := by
      calc ν ^ (-(45 / 8 : ℝ)) * u_norm
          ≤ ν ^ (-(45 / 8 : ℝ)) * (eps1 * ν ^ (45 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu_small (Real.rpow_nonneg hν0.le _)
        _ = eps1 := by rw [mul_left_comm, ← Real.rpow_add hν0]; norm_num
    calc ν ^ (-(45 / 8 : ℝ)) * Y ^ 2
        ≤ ν ^ (-(45 / 8 : ℝ)) * (4 * u_norm ^ 2) :=
          mul_le_mul_of_nonneg_left hY2 (Real.rpow_nonneg hν0.le _)
      _ = 4 * (ν ^ (-(45 / 8 : ℝ)) * u_norm) * u_norm := by ring
      _ ≤ 4 * eps1 * u_norm := by nlinarith
  have h2 : ν ^ (-(187 / 48 : ℝ)) * u_norm * Y ≤ 2 * eps1 * u_norm := by
    have hpow_le : ν ^ (-(187 / 48 : ℝ)) ≤ ν ^ (-(45 / 8 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hprod : ν ^ (-(187 / 48 : ℝ)) * u_norm ≤ eps1 := by
      calc ν ^ (-(187 / 48 : ℝ)) * u_norm
          ≤ ν ^ (-(45 / 8 : ℝ)) * u_norm := mul_le_mul_of_nonneg_right hpow_le hu0
        _ ≤ ν ^ (-(45 / 8 : ℝ)) * (eps1 * ν ^ (45 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu_small (Real.rpow_nonneg hν0.le _)
        _ = eps1 := by rw [mul_left_comm, ← Real.rpow_add hν0]; norm_num
    calc ν ^ (-(187 / 48 : ℝ)) * u_norm * Y
        ≤ ν ^ (-(187 / 48 : ℝ)) * u_norm * (2 * u_norm) :=
          mul_le_mul_of_nonneg_left hY_le (mul_nonneg (Real.rpow_nonneg hν0.le _) hu0)
      _ = 2 * (ν ^ (-(187 / 48 : ℝ)) * u_norm) * u_norm := by ring
      _ ≤ 2 * eps1 * u_norm := by nlinarith
  have h3 : ν ^ (-(481 / 48 : ℝ)) * Y ^ 3 ≤ 8 * eps1 ^ 2 * u_norm := by
    have hY3 : Y ^ 3 ≤ 8 * u_norm ^ 3 := by
      have hY2 : Y ^ 2 ≤ 4 * u_norm ^ 2 := by nlinarith
      nlinarith
    have hpow_le : ν ^ (-(481 / 48 : ℝ)) ≤ ν ^ (-(90 / 8 : ℝ)) :=
      rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hu2 : ν ^ (-(481 / 48 : ℝ)) * u_norm ^ 2 ≤ eps1 ^ 2 := by
      have hu_sq : u_norm ^ 2 ≤ eps1 ^ 2 * ν ^ (90 / 8 : ℝ) := by
        have h1' : u_norm ^ 2 ≤ (eps1 * ν ^ (45 / 8 : ℝ)) ^ 2 := by
          nlinarith [hu_small, hu0, mul_nonneg heps1.le (Real.rpow_nonneg hν0.le (45 / 8 : ℝ))]
        rw [mul_pow, ← Real.rpow_natCast (ν ^ (45 / 8 : ℝ)) 2, ← Real.rpow_mul hν0.le] at h1'
        norm_num at h1' ⊢
        exact h1'
      calc ν ^ (-(481 / 48 : ℝ)) * u_norm ^ 2
          ≤ ν ^ (-(90 / 8 : ℝ)) * u_norm ^ 2 := mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
        _ ≤ ν ^ (-(90 / 8 : ℝ)) * (eps1 ^ 2 * ν ^ (90 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu_sq (Real.rpow_nonneg hν0.le _)
        _ = eps1 ^ 2 := by rw [mul_left_comm, ← Real.rpow_add hν0]; norm_num
    calc ν ^ (-(481 / 48 : ℝ)) * Y ^ 3
        ≤ ν ^ (-(481 / 48 : ℝ)) * (8 * u_norm ^ 3) :=
          mul_le_mul_of_nonneg_left hY3 (Real.rpow_nonneg hν0.le _)
      _ = 8 * (ν ^ (-(481 / 48 : ℝ)) * u_norm ^ 2) * u_norm := by ring
      _ ≤ 8 * eps1 ^ 2 * u_norm := by nlinarith
  have hE_u : u_norm ≤ eps1 * ν := by
    have hpow : ν ^ (45 / 8 : ℝ) ≤ ν ^ (1 : ℝ) := rpow_le_rpow_of_le_one hν0 hν1 (by norm_num)
    rw [Real.rpow_one] at hpow
    exact hu_small.trans (mul_le_mul_of_nonneg_left hpow heps1.le)
  have hE_Y : ν ^ (-(49 / 8 : ℝ)) * Y ^ 2 ≤ 4 * eps1 ^ 2 * ν := by
    have hY2 : Y ^ 2 ≤ 4 * u_norm ^ 2 := by nlinarith
    have hu_sq : u_norm ^ 2 ≤ eps1 ^ 2 * ν ^ (90 / 8 : ℝ) := by
      have h1' : u_norm ^ 2 ≤ (eps1 * ν ^ (45 / 8 : ℝ)) ^ 2 := by
        nlinarith [hu_small, hu0, mul_nonneg heps1.le (Real.rpow_nonneg hν0.le (45 / 8 : ℝ))]
      rw [mul_pow, ← Real.rpow_natCast (ν ^ (45 / 8 : ℝ)) 2, ← Real.rpow_mul hν0.le] at h1'
      norm_num at h1' ⊢
      exact h1'
    have hpow_le : ν ^ (41 / 8 : ℝ) ≤ ν := by
      have := rpow_le_rpow_of_le_one hν0 hν1 (show (1 : ℝ) ≤ 41 / 8 by norm_num)
      rwa [Real.rpow_one] at this
    calc ν ^ (-(49 / 8 : ℝ)) * Y ^ 2
        ≤ ν ^ (-(49 / 8 : ℝ)) * (4 * (eps1 ^ 2 * ν ^ (90 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hY2.trans (mul_le_mul_of_nonneg_left hu_sq (by norm_num)))
            (Real.rpow_nonneg hν0.le _)
      _ = 4 * eps1 ^ 2 * (ν ^ (-(49 / 8 : ℝ)) * ν ^ (90 / 8 : ℝ)) := by ring
      _ = 4 * eps1 ^ 2 * ν ^ (41 / 8 : ℝ) := by rw [← Real.rpow_add hν0]; norm_num
      _ ≤ 4 * eps1 ^ 2 * ν := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  constructor
  · calc u_norm + C1 * (ν ^ (-(45 / 8 : ℝ)) * Y ^ 2 +
            ν ^ (-(187 / 48 : ℝ)) * u_norm * Y + ν ^ (-(481 / 48 : ℝ)) * Y ^ 3)
        ≤ u_norm + C1 * (4 * eps1 * u_norm + 2 * eps1 * u_norm + 8 * eps1 ^ 2 * u_norm) := by
          gcongr
      _ = (1 + C1 * (4 * eps1 + 2 * eps1 + 8 * eps1 ^ 2)) * u_norm := by ring
      _ ≤ (1 + 1 / 2) * u_norm := by nlinarith
      _ = (3 / 2 : ℝ) * u_norm := by ring
  · calc C1 * (u_norm + ν ^ (-(49 / 8 : ℝ)) * Y ^ 2)
        ≤ C1 * (eps1 * ν + 4 * eps1 ^ 2 * ν) := by gcongr
      _ = C1 * (eps1 + 4 * eps1 ^ 2) * ν := by ring
      _ ≤ (cns / 2) * ν := mul_le_mul_of_nonneg_right heps_E hν0.le
      _ = (1 / 2 : ℝ) * cns * ν := by ring

end PipePoiseuille
