-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AirySplit
public import PipePoiseuille.Proofs.RadialCorrector

/-!
# Absorption of the frozen and Airy errors in the wall derivative estimate

In each regime the error takes at most half of the lower bound for the
approximate moment. We compare the remaining half with the common scale
`cwzATilde`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille

private lemma absorb_moment_error {K T x err : ℝ} (hK : 0 < K) (ht : 2 * K ≤ T)
    (hm : 1 ≤ K * (x + err)) (he : 2 * K * err ≤ 1) : T⁻¹ ≤ x := by
  refine (inv_anti₀ (by positivity) ht).trans ?_
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  linarith only [hm, he]

private lemma inverse_wall_frequency {ν : ℝ} (hn : 0 < ν) (l : ℝ) :
    |ν / l| ^ (1 / 3 : ℝ) = ((|l| / ν) ^ (1 / 3 : ℝ))⁻¹ := by
  rw [abs_div, abs_of_pos hn, ← Real.inv_rpow (by positivity), inv_div]

private lemma wall_le_tilde (l ν : ℝ) (lam : ℂ) :
    wallScale 1 l ν lam ≤ cwzATilde l ν lam := by
  unfold wallScale cwzATilde
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  set t := ‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖
  have ht : 0 ≤ t := norm_nonneg _
  calc
    _ ≤ Real.sqrt t + 1 + |l| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [Real.sq_sqrt ht, sq_abs l, Real.sqrt_nonneg t, abs_nonneg l,
        mul_nonneg (Real.sqrt_nonneg t) (abs_nonneg l)]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

theorem frozen_absorption {l ν c D C x err : ℝ} {lam : ℂ} (hl : l ≠ 0) (hn : 0 < ν)
    (hc : 0 < c) (hD : 1 ≤ D) (hC : 2 * D ≤ C)
    (hsmall : 2 * D ^ 3 * Real.sqrt c ≤ 1)
    (hbig : c⁻¹ ≤ |ν / l| ^ (1 / 3 : ℝ) * wallScale 1 l ν lam)
    (hm : D⁻¹ * (wallScale 1 l ν lam)⁻¹ ≤ x + err)
    (he : ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * err ≤ D ^ 2 * (|l| * (wallScale 1 l ν lam) ^ (-(3 / 2 : ℝ)))) :
    C⁻¹ * (cwzATilde l ν lam)⁻¹ ≤ x := by
  set A := wallScale 1 l ν lam
  let q := (|l| / ν) ^ (1 / 3 : ℝ)
  have hA : 0 < A := by unfold A wallScale; positivity
  have hq : 0 < q := by unfold q; positivity
  have hD0 := zero_lt_one.trans_le hD
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hqa : q / A ≤ c := by
    rw [inverse_wall_frequency hn, inv_mul_eq_div, ← one_div, div_le_div_iff₀ hc hq] at hbig
    rw [div_le_iff₀ hA]
    linarith only [hbig]
  -- Dividing out the moment weight gives the factor √(q/A) relative to 1/A.
  have hw : ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * Real.sqrt q = |l| := by
    unfold q
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num,
      Real.div_rpow (abs_nonneg _) hn.le, show (5 / 6 : ℝ) = 1 - 1 / 6 by norm_num,
      Real.rpow_sub (abs_pos.mpr hl), Real.rpow_one]
    field_simp
  have herr : err ≤ D ^ 2 * (Real.sqrt (q / A) / A) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ))
    refine he.trans_eq ?_
    rw [Real.sqrt_div hq.le, show -(3 / 2 : ℝ) = -(1 / 2) - 1 by norm_num,
      Real.rpow_sub hA, Real.rpow_one, Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow]
    nth_rw 1 [← hw]
    ring
  rw [← mul_inv] at hm ⊢
  refine absorb_moment_error (K := D * A) (by positivity) ?_
    ((inv_le_iff_one_le_mul₀' (by positivity)).mp hm) ?_
  · rw [← mul_assoc]
    exact mul_le_mul hC (wall_le_tilde l ν lam) hA.le hC0.le
  calc
    _ ≤ 2 * (D * A) * (D ^ 2 * (Real.sqrt (q / A) / A)) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ = 2 * D ^ 3 * Real.sqrt (q / A) := by field_simp
    _ ≤ 2 * D ^ 3 * Real.sqrt c :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqa) (by positivity)
    _ ≤ 1 := hsmall

theorem airy_absorption {l ν c c9 B C x err : ℝ} {lam : ℂ} (hl : l ≠ 0) (hn : 0 < ν)
    (hc : 0 < c) (hc9 : 0 < c9) (hv : ν < c9 * min |l| 1) (hB : 1 ≤ B) (hC : 36 * B ≤ C)
    (hsmall : 6 * B * (6 + c⁻¹) * C * c9 ^ (1 / 3 : ℝ) ≤ 1)
    (hsm : |ν / l| ^ (1 / 3 : ℝ) * wallScale 1 l ν lam < c⁻¹)
    (hm : 1 ≤ (3 * B * (5 + |l| + (2 * |l| / ν) ^ (1 / 3 : ℝ) / 3)) * (x + err))
    (he : ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * err ≤ C * (ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ))) :
    C⁻¹ * (cwzATilde l ν lam)⁻¹ ≤ x := by
  let q := (|l| / ν) ^ (1 / 3 : ℝ)
  set L := (2 * |l| / ν) ^ (1 / 3 : ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hL : L ≤ 2 * q := by
    unfold L q
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) hq.le
  have hB0 := zero_lt_one.trans_le hB
  have hC1 : 1 ≤ C := by linarith only [hB, hC]
  have hC0 := zero_lt_one.trans_le hC1
  have hinv : q⁻¹ ≤ c9 ^ (1 / 3 : ℝ) := by
    unfold q
    rw [← inverse_wall_frequency hn, abs_div, abs_of_pos hn]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact (div_le_iff₀ (abs_pos.mpr hl)).mpr
      (hv.le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc9.le))
  have hsmall' : 6 * B * (6 + c⁻¹) * C * q⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hinv (by positivity)).trans hsmall
  have hq1 : 1 ≤ q := by
    have hcoef : 1 ≤ 6 * B * (6 + c⁻¹) * C := by
      apply one_le_mul_of_one_le_of_one_le _ hC1
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hB])
        (by linarith only [inv_pos.mpr hc])
    exact (inv_le_one₀ hq).mp ((le_mul_of_one_le_left (by positivity) hcoef).trans hsmall')
  have hlq : |l| ≤ c⁻¹ * q := by
    rw [inverse_wall_frequency hn, inv_mul_eq_div, div_lt_iff₀ hq] at hsm
    refine le_trans ?_ hsm.le
    unfold wallScale
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_left (by positivity)
  have herr : err ≤ C / q ^ 2 := by
    have hw : (ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ)) * q ^ 2 =
        ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) := by
      unfold q
      rw [← Real.rpow_mul_natCast (by positivity),
        show (1 / 3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2 / 3 by norm_num,
        Real.div_rpow (abs_nonneg _) hn.le, show (5 / 6 : ℝ) = 1 / 6 + 2 / 3 by norm_num,
        Real.rpow_add hn, Real.rpow_add (abs_pos.mpr hl)]
      field_simp
    rw [← hw] at he
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ))
    linarith only [he]
  -- Compare the moment coefficient first to the target scale, then to q
  -- for the error estimate. Only the second comparison depends on c.
  have hL0 : 0 ≤ L := by unfold L; positivity
  rw [← mul_inv]
  refine absorb_moment_error (K := 3 * B * (5 + |l| + L / 3)) (by positivity) ?_ hm ?_
  · have ht : q + 1 + |l| ≤ cwzATilde l ν lam := by
      unfold cwzATilde q
      rw [abs_div, abs_of_pos hn]
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    have hw : 5 + |l| + L / 3 ≤ 6 * cwzATilde l ν lam := by
      linarith only [ht, hL, abs_nonneg l, hq]
    calc
      _ ≤ 2 * (3 * B * (6 * cwzATilde l ν lam)) := by gcongr
      _ = 36 * B * cwzATilde l ν lam := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (le_trans (by positivity) ht)
  have hw : 5 + |l| + L / 3 ≤ (6 + c⁻¹) * q := by
    linarith only [hq1, hlq, hL]
  calc
    _ ≤ 2 * (3 * B * (5 + |l| + L / 3)) * (C / q ^ 2) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ ≤ 2 * (3 * B * ((6 + c⁻¹) * q)) * (C / q ^ 2) := by gcongr
    _ = 6 * B * (6 + c⁻¹) * C * q⁻¹ := by field_simp; norm_num
    _ ≤ 1 := hsmall'

end PipePoiseuille
