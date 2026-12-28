-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Section5Nonlinear

/-!
# Appendix E.8: scalar estimates for the joint stability argument

The two nonlinear terms share the factor `ν^(-1/2) E0^(1/2) E1^(1/2)`.
The roll and streak bounds use `A ≤ ν^(k + 1/2)` to absorb one power of `A`.
-/

@[expose] public section

namespace PipePoiseuille

/-- Roll, streak and forcing bounds for general energy exponents. -/
theorem joint_algebra {ν d A C E0 E1 R Z H a₀ a₁ k : ℝ}
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hd : 0 ≤ d) (hdA : d ≤ A) (hC : 1 ≤ C)
    (hE0 : 0 ≤ E0) (hE1 : 0 ≤ E1) (hr : 0 ≤ R) (hz : 0 ≤ Z)
    (ha : 1 ≤ a₁) (hk : k = 1/2 + a₀/2 + 3*a₁/2)
    (hsmall : A ≤ ν ^ (k + 1/2))
    (h0 : E0 ≤ C * ν ^ (-a₀) * A) (h1 : E1 ≤ C * ν ^ (-a₁) * A)
    (hR : R ≤ C * (d + ν ^ (-(1 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ)))
    (hZ : Z ≤ C * (ν ^ (-(1 : ℝ)) * d +
      ν ^ (-(2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ)))
    (hH : H ≤ C * (ν ^ (-(1 / 2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ) +
      (R + Z) * ν ^ (-(1 / 2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (1 / 2 : ℝ))) :
    R ≤ 2*C^3*A ∧ Z ≤ 2*C^3*ν^(-(1:ℝ))*A ∧ H ≤ 5*C^5*ν^(-k)*A^2 := by
  have hA := hd.trans hdA
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let P := ν ^ (-(1 / 2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (1 / 2 : ℝ)
  have hP : P ≤ C * ν ^ (a₁ - k) * A := by
    have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
    calc
      P ≤ ν ^ (-(1 / 2 : ℝ)) * (C * ν ^ (-a₀) * A) ^ (1 / 2 : ℝ) *
            (C * ν ^ (-a₁) * A) ^ (1 / 2 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE0 h0 half) (by positivity))
          (Real.rpow_le_rpow hE1 h1 half) (by positivity) (by positivity)
      _ = (C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)) *
            (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-a₀ * (1 / 2)) * ν ^ (-a₁ * (1 / 2))) *
            (A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hA, Real.mul_rpow (by positivity) hA,
          Real.mul_rpow hCp.le (Real.rpow_nonneg hn.le _),
          Real.mul_rpow hCp.le (Real.rpow_nonneg hn.le _),
          ← Real.rpow_mul hn.le, ← Real.rpow_mul hn.le]
        ring
      _ = C * ν ^ (a₁ - k) * A := by
        rw [← Real.rpow_add hCp, ← Real.rpow_add hn, ← Real.rpow_add hn,
          ← Real.rpow_add' hA (by norm_num),
          show -(1 / 2 : ℝ) + -a₀ * (1 / 2) + -a₁ * (1 / 2) = a₁ - k by rw [hk]; ring]
        norm_num
  -- Both E1 and the sum E1 + R + Z have the same viscosity loss.
  have hprod {X D : ℝ} (hx : 0 ≤ X) (hX : X ≤ D * ν ^ (-a₁) * A) :
      P * X ≤ C * D * ν ^ (-k) * A ^ 2 := by
    calc
      P * X ≤ C * ν ^ (a₁ - k) * A * (D * ν ^ (-a₁) * A) :=
        mul_le_mul hP hX hx (by positivity)
      _ = C * D * (ν ^ (a₁ - k) * ν ^ (-a₁)) * A ^ 2 := by ring
      _ = C * D * ν ^ (-k) * A ^ 2 := by
        rw [← Real.rpow_add hn, show a₁ - k + -a₁ = -k by ring]
  have h32 : E1 ^ (3 / 2 : ℝ) = E1 ^ (1 / 2 : ℝ) * E1 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hE1 (by norm_num),
      Real.rpow_one]
  have hforce : ν ^ (-(1 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ) ≤ C ^ 2 * A := by
    have hhalf : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) = ν ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hn]
      norm_num
    have hscaled : ν ^ (-(k + 1 / 2)) * A ≤ 1 := by
      calc
        _ ≤ ν ^ (-(k + 1 / 2)) * ν ^ (k + 1 / 2) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = 1 := by rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]
    calc
      _ = ν ^ (-(1 / 2 : ℝ)) * (P * E1) := by
        unfold P
        rw [← hhalf, h32]
        ring
      _ ≤ ν ^ (-(1 / 2 : ℝ)) * (C * C * ν ^ (-k) * A ^ 2) :=
        mul_le_mul_of_nonneg_left (hprod hE1 h1) (by positivity)
      _ = C ^ 2 * ((ν ^ (-(1 / 2 : ℝ)) * ν ^ (-k)) * A) * A := by ring
      _ = C ^ 2 * (ν ^ (-(k + 1 / 2)) * A) * A := by
        rw [← Real.rpow_add hn, show -(1 / 2 : ℝ) + -k = -(k + 1 / 2) by ring]
      _ ≤ C ^ 2 * 1 * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscaled (sq_nonneg C)) hA
      _ = C ^ 2 * A := by rw [mul_one]
  -- The streak estimate is the same expression with an extra factor of ν⁻¹.
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hmean : C * (d + ν ^ (-(1 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ)) ≤
      2 * C ^ 3 * A := by
    have hd' : d ≤ C ^ 2 * A := hdA.trans (le_mul_of_one_le_left hA hC2)
    calc
      _ ≤ C * (C ^ 2 * A + C ^ 2 * A) := mul_le_mul_of_nonneg_left (add_le_add hd' hforce) hCp.le
      _ = 2 * C ^ 3 * A := by ring
  have hroll := hR.trans hmean
  have hstreak : Z ≤ 2 * C ^ 3 * ν ^ (-(1 : ℝ)) * A := by
    have hinv : ν ^ (-(1 : ℝ)) * ν ^ (-(1 : ℝ)) = ν ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hn]
      norm_num
    refine hZ.trans ?_
    calc
      _ = ν ^ (-(1 : ℝ)) * (C * (d + ν ^ (-(1 : ℝ)) * E0 ^ (1 / 2 : ℝ) *
            E1 ^ (3 / 2 : ℝ))) := by rw [← hinv]; ring
      _ ≤ ν ^ (-(1 : ℝ)) * (2 * C ^ 3 * A) := mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = 2 * C ^ 3 * ν ^ (-(1 : ℝ)) * A := by ring
  refine ⟨hroll, hstreak, ?_⟩
  have hsum : E1 + (R + Z) ≤ 5 * C ^ 3 * ν ^ (-a₁) * A := by
    have hC3 : C ≤ C ^ 3 := by
      simpa [pow_succ] using (le_mul_of_one_le_left hCp.le hC2)
    have hν : 1 ≤ ν ^ (-a₁) := rpow_one_le_of_nonpos hn hn1 (zero_le_one.trans ha)
    have hν' := rpow_neg_le_rpow_neg hn hn1 ha
    have he : E1 ≤ C ^ 3 * ν ^ (-a₁) * A := h1.trans (by gcongr)
    have hr' : R ≤ 2 * C ^ 3 * ν ^ (-a₁) * A :=
      hroll.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hν) hA)
    have hz' : Z ≤ 2 * C ^ 3 * ν ^ (-a₁) * A := hstreak.trans (by gcongr)
    linarith only [he, hr', hz']
  refine hH.trans ?_
  calc
    _ = C * (P * (E1 + (R + Z))) := by unfold P; rw [h32]; ring
    _ ≤ C * (C * (5 * C ^ 3) * ν ^ (-k) * A ^ 2) :=
      mul_le_mul_of_nonneg_left (hprod (add_nonneg hE1 (add_nonneg hr hz)) hsum) hCp.le
    _ = 5 * C ^ 5 * ν ^ (-k) * A ^ 2 := by ring

/-- Theorem 1.4 exponents for the viscous weight, with smallness of order `ν^4`. -/
theorem joint_algebra_1_4 {ν d A C E0 E1 R Z H : ℝ}
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hd : 0 ≤ d) (hdA : d ≤ A) (hC : 1 ≤ C)
    (hE0 : 0 ≤ E0) (hE1 : 0 ≤ E1) (hr : 0 ≤ R) (hz : 0 ≤ Z)
    (hsmall : A ≤ ν ^ 4)
    (h0 : E0 ≤ C * ν ^ (-(1 : ℝ)) * A) (h1 : E1 ≤ C * ν ^ (-(5 / 3 : ℝ)) * A)
    (hR : R ≤ C * (d + ν ^ (-(1 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ)))
    (hZ : Z ≤ C * (ν ^ (-(1 : ℝ)) * d +
      ν ^ (-(2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ)))
    (hH : H ≤ C * (ν ^ (-(1 / 2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ) +
      (R + Z) * ν ^ (-(1 / 2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (1 / 2 : ℝ))) :
    R ≤ 2 * C ^ 3 * A ∧ Z ≤ 2 * C ^ 3 * ν ^ (-(1 : ℝ)) * A ∧
      H ≤ 5 * C ^ 5 * ν ^ (-(7 / 2 : ℝ)) * A ^ 2 := by
  exact joint_algebra (a₀ := 1) (a₁ := 5/3) (k := 7/2) hn hn1 hd hdA hC hE0 hE1 hr hz
    (by norm_num) (by norm_num) (by norm_num; exact hsmall) h0 h1 hR hZ hH

end PipePoiseuille
