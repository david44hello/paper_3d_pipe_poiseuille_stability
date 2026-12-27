-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Section3Uniform

/-!
# Finite-box and semigroup estimates

`box_bilinear_decay` controls the frequency factor in the finite box.
`thm_3_9_semigroup_decay_algebra` gives the algebraic decay estimate of
Theorem 3.6(ii) from the integrated energy bound. The final lemma
sums comparisons of nonnegative terms.
-/

@[expose] public section

namespace PipePoiseuille

/-! ## Bilinear Decay Inequality on `(n, l)`: `(|n|^{1/4} + |l|^{7/8})² / (|n| |l| (|n| + |l|)) ≤ C (|n| + |l|)^{-1/4}` -/

lemma box_bilinear_decay {n : ℤ} (hn : n ≠ 0) {l lmin : ℝ} (hlmin : 0 < lmin) (hl_ge : lmin ≤ |l|) :
    ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) ^ 2) /
      (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|)) ≤
      (4 * max 1 (lmin ^ (-(1 : ℝ))) ^ 2) * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hn_ge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have hl_pos : 0 < |l| := lt_of_lt_of_le hlmin hl_ge
  have hsum_pos : 0 < |(n : ℝ)| + |l| := add_pos hn_pos hl_pos
  set C_l := max (1 : ℝ) (lmin ^ (-(1 : ℝ)))
  have hCl_ge1 : 1 ≤ C_l := le_max_left _ _
  have hsq_le : (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) ^ 2 ≤
      2 * (|(n : ℝ)| ^ (1 / 2 : ℝ) + |l| ^ (7 / 4 : ℝ)) := by
    have ha2 : (|(n : ℝ)| ^ (1 / 4 : ℝ)) ^ 2 = |(n : ℝ)| ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
    have hb2 : (|l| ^ (7 / 8 : ℝ)) ^ 2 = |l| ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hl_pos.le]; norm_num
    nlinarith [sq_nonneg (|(n : ℝ)| ^ (1 / 4 : ℝ) - |l| ^ (7 / 8 : ℝ)), ha2, hb2]
  -- Check both terms divided by `|n| * |l| * (|n| + |l|)`:
  -- Term A: `|n|^{1/2} / (|n| |l| (|n| + |l|)) = |n|^{-1/2} |l|^{-1} (|n|+|l|)^{-1}`
  --         Since `|n| + |l| ≥ |n| ≥ 1`, `(|n|+|l|)^{-1} ≤ (|n|+|l|)^{-1/4}`, `|n|^{-1/2} ≤ 1`, `|l|^{-1} ≤ C_l`!
  have hsum_ge1 : 1 ≤ |(n : ℝ)| + |l| := by linarith
  have htermA : |(n : ℝ)| ^ (1 / 2 : ℝ) / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|)) ≤
      C_l ^ 2 * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by
    have hn_inv : |(n : ℝ)| ^ (1 / 2 : ℝ) / |(n : ℝ)| ≤ 1 := by
      rw [div_le_one hn_pos]
      calc |(n : ℝ)| ^ (1 / 2 : ℝ) ≤ |(n : ℝ)| ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        _ = |(n : ℝ)| := Real.rpow_one _
    have hl_inv : |l|⁻¹ ≤ C_l := by
      rw [← Real.rpow_neg_one]
      exact neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
    have hsum_inv : (|(n : ℝ)| + |l|)⁻¹ ≤ (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hsum_ge1 (by norm_num)
    have hCl_sq : C_l ≤ C_l ^ 2 := by nlinarith
    calc |(n : ℝ)| ^ (1 / 2 : ℝ) / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|))
        = (|(n : ℝ)| ^ (1 / 2 : ℝ) / |(n : ℝ)|) * |l|⁻¹ * (|(n : ℝ)| + |l|)⁻¹ := by
          field_simp [hn_pos.ne', hl_pos.ne', hsum_pos.ne']
      _ ≤ 1 * C_l * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by gcongr
      _ ≤ C_l ^ 2 * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by rw [one_mul]; gcongr
  -- Term B: `|l|^{7/4} / (|n| |l| (|n| + |l|)) = |n|^{-1} * |l|^{3/4} * (|n| + |l|)^{-1}`
  --         Since `|l| ≤ |n| + |l|`, `|l|^{3/4} * (|n| + |l|)^{-1} ≤ (|n|+|l|)^{3/4} * (|n|+|l|)^{-1} = (|n|+|l|)^{-1/4}`!
  have htermB : |l| ^ (7 / 4 : ℝ) / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|)) ≤
      C_l ^ 2 * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by
    have hn_inv : |(n : ℝ)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
    have hl_div : |l| ^ (7 / 4 : ℝ) / |l| = |l| ^ (3 / 4 : ℝ) := by
      calc |l| ^ (7 / 4 : ℝ) / |l| = |l| ^ (7 / 4 : ℝ) / |l| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = |l| ^ (3 / 4 : ℝ) := by rw [← Real.rpow_sub hl_pos]; norm_num
    have hl_le_sum : |l| ^ (3 / 4 : ℝ) ≤ (|(n : ℝ)| + |l|) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hl_pos.le (by linarith) (by norm_num)
    have hsum_comb : (|(n : ℝ)| + |l|) ^ (3 / 4 : ℝ) * (|(n : ℝ)| + |l|)⁻¹ =
        (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hsum_pos]; norm_num
    have h1_le_C2 : (1 : ℝ) ≤ C_l ^ 2 := one_le_pow₀ hCl_ge1
    calc |l| ^ (7 / 4 : ℝ) / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|))
        = |(n : ℝ)|⁻¹ * (|l| ^ (7 / 4 : ℝ) / |l|) * (|(n : ℝ)| + |l|)⁻¹ := by
          field_simp [hn_pos.ne', hl_pos.ne', hsum_pos.ne']
      _ = |(n : ℝ)|⁻¹ * |l| ^ (3 / 4 : ℝ) * (|(n : ℝ)| + |l|)⁻¹ := by rw [hl_div]
      _ ≤ 1 * (|(n : ℝ)| + |l|) ^ (3 / 4 : ℝ) * (|(n : ℝ)| + |l|)⁻¹ := by gcongr
      _ = (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by rw [one_mul, hsum_comb]
      _ ≤ C_l ^ 2 * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by
          calc (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) = 1 * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := (one_mul _).symm
            _ ≤ C_l ^ 2 * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by gcongr
  calc ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) ^ 2) /
        (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|))
      ≤ (2 * (|(n : ℝ)| ^ (1 / 2 : ℝ) + |l| ^ (7 / 4 : ℝ))) /
        (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|)) :=
        div_le_div_of_nonneg_right hsq_le (by positivity)
    _ = 2 * (|(n : ℝ)| ^ (1 / 2 : ℝ) / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|)) +
             |l| ^ (7 / 4 : ℝ) / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|))) := by ring
    _ ≤ 2 * (C_l ^ 2 * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) +
             C_l ^ 2 * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ))) := by linarith [htermA, htermB]
    _ = 4 * C_l ^ 2 * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) := by ring

/-! ## Theorem 3.6(ii): Semigroup Energy Decay Algebra Without Accretivity -/

/-- Pure algebraic core of Theorem 3.6(ii) (`thm:semigroup`, eq. (3.15)):
    from the Plancherel `L²` energy bound
    `‖e^{μ t} u(t)‖² ≤ C₀ (1 + μ M_full² + M_rz²) ‖u_in‖²`
    with `M_rz ≤ C₁ ν^{-33/16}`, `M_full ≤ C₁ ν^{-37/16}`, and `μ ≤ C₂ ν^{1/2}`,
    we obtain `‖u(t)‖ ≤ C ν^{-33/16} e^{-μ t} ‖u_in‖` for all `t ≥ 0`! -/
theorem thm_3_9_semigroup_decay_algebra
    {ν μ t u_t_norm u_in_norm M_rz M_full C0 C1 C2 : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hmu_le : μ ≤ C2 * ν ^ (1 / 2 : ℝ)) (_hmu0 : 0 ≤ μ)
    (_hu_t : 0 ≤ u_t_norm) (hu_in : 0 ≤ u_in_norm)
    (hC0 : 1 ≤ C0) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2)
    (hMrz0 : 0 ≤ M_rz) (hMfull0 : 0 ≤ M_full)
    (hMrz : M_rz ≤ C1 * ν ^ (-(33 / 16 : ℝ)))
    (hMfull : M_full ≤ C1 * ν ^ (-(37 / 16 : ℝ)))
    (henergy : (Real.exp (μ * t) * u_t_norm) ^ 2 ≤
      C0 * (1 + μ * M_full ^ 2 + M_rz ^ 2) * u_in_norm ^ 2) :
    u_t_norm ≤ (3 * C0 * C2 * C1 ^ 2) ^ (1 / 2 : ℝ) * ν ^ (-(33 / 16 : ℝ)) *
      Real.exp (-μ * t) * u_in_norm := by
  have hMrz2 : M_rz ^ 2 ≤ C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) := by
    have h1 : M_rz ^ 2 ≤ (C1 * ν ^ (-(33 / 16 : ℝ))) ^ 2 := by
      have hnn : 0 ≤ C1 * ν ^ (-(33 / 16 : ℝ)) := mul_nonneg (by linarith) (Real.rpow_nonneg hν0.le _)
      nlinarith [hMrz, hMrz0, hnn]
    rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(33 / 16 : ℝ))) 2, ← Real.rpow_mul hν0.le] at h1
    norm_num at h1; exact h1
  have hMfull2 : M_full ^ 2 ≤ C1 ^ 2 * ν ^ (-(37 / 8 : ℝ)) := by
    have h1 : M_full ^ 2 ≤ (C1 * ν ^ (-(37 / 16 : ℝ))) ^ 2 := by
      have hnn : 0 ≤ C1 * ν ^ (-(37 / 16 : ℝ)) := mul_nonneg (by linarith) (Real.rpow_nonneg hν0.le _)
      nlinarith [hMfull, hMfull0, hnn]
    rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(37 / 16 : ℝ))) 2, ← Real.rpow_mul hν0.le] at h1
    norm_num at h1; exact h1
  have hmu_term : μ * M_full ^ 2 ≤ C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) := by
    have hpow : ν ^ (1 / 2 : ℝ) * ν ^ (-(37 / 8 : ℝ)) = ν ^ (-(33 / 8 : ℝ)) := by
      rw [← Real.rpow_add hν0]; norm_num
    calc μ * M_full ^ 2 ≤ (C2 * ν ^ (1 / 2 : ℝ)) * (C1 ^ 2 * ν ^ (-(37 / 8 : ℝ))) :=
          mul_le_mul hmu_le hMfull2 (sq_nonneg _) (by positivity)
      _ = C2 * C1 ^ 2 * (ν ^ (1 / 2 : ℝ) * ν ^ (-(37 / 8 : ℝ))) := by ring
      _ = C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) := by rw [hpow]
  have h1_le : (1 : ℝ) ≤ C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) := by
    have hnu : 1 ≤ ν ^ (-(33 / 8 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
    have hC12 : 1 ≤ C1 ^ 2 := one_le_pow₀ hC1
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) := by gcongr
  have hMrz_le : M_rz ^ 2 ≤ C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) := by
    calc M_rz ^ 2 ≤ 1 * (C1 ^ 2 * ν ^ (-(33 / 8 : ℝ))) := by rw [one_mul]; exact hMrz2
      _ ≤ C2 * (C1 ^ 2 * ν ^ (-(33 / 8 : ℝ))) := by gcongr
      _ = C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) := by ring
  have hsum : 1 + μ * M_full ^ 2 + M_rz ^ 2 ≤ 3 * C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) := by
    linarith
  have hsq : (Real.exp (μ * t) * u_t_norm) ^ 2 ≤
      ((3 * C0 * C2 * C1 ^ 2) ^ (1 / 2 : ℝ) * ν ^ (-(33 / 16 : ℝ)) * u_in_norm) ^ 2 := by
    have hrhs_eq : ((3 * C0 * C2 * C1 ^ 2) ^ (1 / 2 : ℝ) * ν ^ (-(33 / 16 : ℝ)) * u_in_norm) ^ 2 =
        3 * C0 * C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) * u_in_norm ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((3 * C0 * C2 * C1 ^ 2) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (ν ^ (-(33 / 16 : ℝ))) 2,
        ← Real.rpow_mul hν0.le]
      norm_num
    rw [hrhs_eq]
    calc (Real.exp (μ * t) * u_t_norm) ^ 2
        ≤ C0 * (1 + μ * M_full ^ 2 + M_rz ^ 2) * u_in_norm ^ 2 := henergy
      _ ≤ C0 * (3 * C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ))) * u_in_norm ^ 2 := by
          gcongr
      _ = 3 * C0 * C2 * C1 ^ 2 * ν ^ (-(33 / 8 : ℝ)) * u_in_norm ^ 2 := by ring
  have hlin : Real.exp (μ * t) * u_t_norm ≤
      (3 * C0 * C2 * C1 ^ 2) ^ (1 / 2 : ℝ) * ν ^ (-(33 / 16 : ℝ)) * u_in_norm := by
    have := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  calc u_t_norm = Real.exp (-μ * t) * (Real.exp (μ * t) * u_t_norm) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-μ * t) * ((3 * C0 * C2 * C1 ^ 2) ^ (1 / 2 : ℝ) * ν ^ (-(33 / 16 : ℝ)) * u_in_norm) :=
        mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
    _ = (3 * C0 * C2 * C1 ^ 2) ^ (1 / 2 : ℝ) * ν ^ (-(33 / 16 : ℝ)) *
          Real.exp (-μ * t) * u_in_norm := by ring

/-! ## Generic `tsum` Scaling Helper -/

lemma tsum_le_mul_tsum {ι : Type*} {a b : ι → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (ha_nn : ∀ i, 0 ≤ a i) (hb_sum : Summable b) (hle : ∀ i, a i ≤ M * b i) :
    ∑' i, a i ≤ M * ∑' i, b i := by
  have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nn hle (hb_sum.mul_left M)
  calc ∑' i, a i ≤ ∑' i, M * b i := ha_sum.tsum_le_tsum hle (hb_sum.mul_left M)
    _ = M * ∑' i, b i := tsum_mul_left

end PipePoiseuille
