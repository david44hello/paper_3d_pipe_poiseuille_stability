-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Theorem11

/-!
# Appendix E.1. Size of the normalized meridional corrector

In the frequency box it suffices to keep linear growth in the spectral
parameter. The imaginary-part estimate will compensate for this growth.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace ViscousAxis
open MeasureTheory Set

variable {ν l q : ℝ} {lam : ℂ}

/-- Convert the three CWZ coefficients to powers of the single ratio q. -/
lemma scales (hl : l ≠ 0) (hn : 0 < ν) (he : q = |l| / ν) :
    |ν * l| ^ (1 / 2 : ℝ) = ν * q ^ (1 / 2 : ℝ) ∧
    ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) = ν * q ^ (5 / 6 : ℝ) ∧
    ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ) = ν * q ^ (1 / 6 : ℝ) := by
  have hq : 0 < q := by rw [he]; exact div_pos (abs_pos.mpr hl) hn
  have heq : |l| = ν * q := by rw [he, mul_div_cancel₀ _ hn.ne']
  have hp (a b : ℝ) (hab : a + b = 1) :
      ν ^ a * |l| ^ b = ν * q ^ b := by
    rw [heq, Real.mul_rpow hn.le hq.le, ← mul_assoc, ← Real.rpow_add hn, hab, Real.rpow_one]
  rw [abs_mul, abs_of_pos hn, Real.mul_rpow hn.le (abs_nonneg l)]
  exact ⟨hp _ _ (by norm_num), hp _ _ (by norm_num), hp _ _ (by norm_num)⟩

private def T (l ν : ℝ) (lam : ℂ) :=
  (‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ + 1 + l ^ 2) ^ (1 / 2 : ℝ)

private lemma wall_scale (hn : 0 < ν) (hq : 2 ≤ q) (he : q = |l| / ν)
    (hb : |l| ^ 3 ≤ 4 * q) (lam : ℂ) :
    1 ≤ T l ν lam ∧ cwzATilde l ν lam ≤ 3 * T l ν lam + q ^ (1 / 3 : ℝ) ∧
    T l ν lam ^ (1 / 2 : ℝ) ≤ q ^ (1 / 3 : ℝ) * (‖lam‖ + 7) := by
  have hq' : 1 ≤ q := by linarith only [hq]
  let x := ‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖
  have hx : 0 ≤ x := norm_nonneg _
  have ht : 1 ≤ T l ν lam :=
    Real.one_le_rpow (by change 1 ≤ x + 1 + l ^ 2; linarith [sq_nonneg l]) (by norm_num)
  refine ⟨ht, ?_, ?_⟩
  · have ha : x ^ (1 / 2 : ℝ) ≤ T l ν lam :=
      Real.rpow_le_rpow hx (by change x ≤ x + 1 + l ^ 2; linarith [sq_nonneg l]) (by norm_num)
    have hd : |l| ≤ T l ν lam := by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (sq_nonneg _) (by change l ^ 2 ≤ x + 1 + l ^ 2; linarith)
        (by norm_num)
    unfold cwzATilde
    rw [abs_div, abs_of_pos hn, ← he]
    dsimp only [x] at ha
    linarith only [ha, hd, ht]
  · have hl2 : l ^ 2 ≤ 5 * q := by
      rw [← sq_abs]
      rcases le_total |l| 1 with h | h
      · linarith only [hq', pow_le_one₀ (abs_nonneg l) h (n := 2)]
      · linarith only [hq', hb, pow_le_pow_right₀ h (by decide : 2 ≤ 3)]
    have hx' : x ≤ q * (‖lam‖ + 1) := by
      have hxq : x = q * ‖lam - 1‖ := by
        unfold x
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg hn.le, he]
        ring
      rw [hxq]
      exact mul_le_mul_of_nonneg_left (by simpa using norm_sub_le lam 1) (by linarith)
    have hsum : x + 1 + l ^ 2 ≤ q * (‖lam‖ + 7) := by linarith only [hl2, hx', hq']
    change ((x + 1 + l ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≤ _
    rw [← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    refine (Real.rpow_le_rpow (by positivity) hsum (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
    have hL : 1 ≤ ‖lam‖ + 7 := by linarith [norm_nonneg lam]
    rw [Real.mul_rpow (by linarith : 0 ≤ q) (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq' (by norm_num))
      ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)) (by positivity) (by positivity)

private lemma split_norm {U a e : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 1))
    (he : ContinuousOn e (Icc 0 1)) (hs : ∀ r ∈ Ioo (0 : ℝ) 1, U r = a r + e r) :
    radL2Norm U ≤ radL2Norm a + radL2Norm e := by
  rw [radL2Norm_congr hs]
  exact radL2Norm_add_le a e (integrableOn_norm_sq_mul_r ha) (integrableOn_norm_sq_mul_r he)
    (integrableOn_norm_mul_norm_mul_r ha he) (integrableOn_norm_sq_mul_r (ha.add he))

/-- In the frozen case the factor T in the trace estimate cancels one
power of T in the error. The remaining T^(-1/2) gains q^(-1/6). -/
private lemma frozen_error {t C E : ℝ} (hl : l ≠ 0) (hn : 0 < ν)
    (he : q = |l| / ν) (hc : 0 ≤ C) (ht : q ^ (1 / 3 : ℝ) ≤ t)
    (herr : |ν * l| ^ (1 / 2 : ℝ) * E ≤ C * |l| * t ^ (-(3 / 2 : ℝ))) :
    t * E ≤ C * q ^ (1 / 3 : ℝ) := by
  have hq : 0 < q := by rw [he]; exact div_pos (abs_pos.mpr hl) hn
  have ht' := lt_of_lt_of_le (Real.rpow_pos_of_pos hq _) ht
  have hpow : t * t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht']; norm_num
  have hhalf : t ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(1 / 6 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq _) ht
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hq.le] at h
    norm_num at h
    exact h
  rw [(scales hl hn he).1] at herr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ν * q ^ (1 / 2 : ℝ))
  calc
    _ = t * (ν * q ^ (1 / 2 : ℝ) * E) := by ring
    _ ≤ t * (C * |l| * t ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left herr ht'.le
    _ = C * |l| * t ^ (-(1 / 2 : ℝ)) := by rw [← hpow]; ring
    _ ≤ C * |l| * q ^ (-(1 / 6 : ℝ)) := mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = ν * q ^ (1 / 2 : ℝ) * (C * q ^ (1 / 3 : ℝ)) := by
      have heq : |l| = ν * q := by rw [he, mul_div_cancel₀ _ hn.ne']
      have hp : q * q ^ (-(1 / 6 : ℝ)) = q ^ (1 / 2 : ℝ) * q ^ (1 / 3 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one q]
        rw [← Real.rpow_add hq, ← Real.rpow_add hq]
        norm_num
      rw [heq]
      linear_combination C * ν * hp

/-- Both boundary regimes in CWZ 7.2. Retain the lower bound on the
normalizing trace to control the physical coefficient. -/
theorem corrector (cwz : CWZ2023Inputs) (hl : l ≠ 0) (hn : 0 < ν)
    (hq : 2 ≤ q) (he : q = |l| / ν) (hb : |l| ^ 3 ≤ 4 * q)
    (hv : ν < cwz.c9 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c7 cwz.c8 * |ν * l| ^ (1 / 2 : ℝ))
    {U V : ℝ → ℂ} (hu : IsRadialStrongZero U) (hw : IsRadialStrongZero V)
    (heq : MeridionalODE l ν lam U V 0) (hw0 : V 1 = 0) (hu1 : U 1 = 1) :
    cwz.C_cwz⁻¹ * (cwzATilde l ν lam)⁻¹ ≤ ‖deriv V 1‖ ∧
    cwzATilde l ν lam * radL2Norm U ≤
      4 * cwz.C_cwz * cwz.c8⁻¹ * q ^ (1 / 3 : ℝ) * (‖lam‖ + 8) := by
  obtain ⟨htrace, hf, ha⟩ :=
    (cwz.prop_7_1_7_2 l ν lam hl hn hv hs).2.1 U V hu hw heq hw0 hu1
  refine ⟨htrace, ?_⟩
  let t := T l ν lam
  let y := q ^ (1 / 3 : ℝ)
  have hq1 : 1 ≤ q := by linarith only [hq]
  have hy : 0 < y := Real.rpow_pos_of_pos (by linarith only [hq]) _
  have hc : 0 < cwz.C_cwz := one_pos.trans_le cwz.hC
  have hc8 : 1 ≤ cwz.c8⁻¹ := (one_le_inv₀ cwz.hc8.1).mpr cwz.hc8.2.le
  obtain ⟨ht1, hA, htL⟩ := wall_scale hn hq he hb lam
  have ht : 0 < t := one_pos.trans_le ht1
  have hinv : |ν / l| ^ (1 / 3 : ℝ) = y⁻¹ := by
    rw [abs_div, abs_of_pos hn]
    unfold y
    rw [← Real.inv_rpow (by positivity), he, inv_div]
  rcases le_or_gt cwz.c8⁻¹ (|ν / l| ^ (1 / 3 : ℝ) * t) with hcase | hcase
  · obtain ⟨a, e, hac, hec, hsplit, hsize, herr⟩ := hf hcase
    rw [hinv, inv_mul_eq_div, le_div_iff₀ hy] at hcase
    have hyt : y ≤ t := (le_mul_of_one_le_left hy.le hc8).trans hcase
    have hAt : cwzATilde l ν lam ≤ 4 * t := by
      change cwzATilde l ν lam ≤ 3 * t + y at hA
      linarith only [hA,hyt]
    have hta : t * radL2Norm a ≤ cwz.C_cwz * (y * (‖lam‖ + 7)) := by
      have hp : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]; norm_num
      calc
        _ ≤ t * (cwz.C_cwz * t ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hsize ht.le
        _ = cwz.C_cwz * t ^ (1 / 2 : ℝ) := by rw [mul_left_comm, hp]
        _ ≤ _ := mul_le_mul_of_nonneg_left htL hc.le
    have hte : t * radL2Norm e ≤ cwz.C_cwz * y := frozen_error hl hn he hc.le hyt herr
    calc
      _ ≤ 4 * t * (radL2Norm a + radL2Norm e) :=
        mul_le_mul hAt (split_norm hac hec hsplit) (radL2Norm_nonneg _) (by positivity)
      _ = 4 * (t * radL2Norm a + t * radL2Norm e) := by ring
      _ ≤ 4 * (cwz.C_cwz * (y * (‖lam‖ + 7)) + cwz.C_cwz * y) :=
        mul_le_mul_of_nonneg_left (add_le_add hta hte) (by norm_num)
      _ = 4 * cwz.C_cwz * y * (‖lam‖ + 8) := by ring
      _ ≤ _ := by
        have h := le_mul_of_one_le_right (by positivity : 0 ≤ 4 * cwz.C_cwz) hc8
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hy.le) (by positivity)
  · obtain ⟨a, e, hac, hec, hsplit, hsize, herr⟩ := ha hcase
    rw [hinv, inv_mul_eq_div, div_lt_iff₀ hy] at hcase
    have hAt : cwzATilde l ν lam ≤ 4 * cwz.c8⁻¹ * y := by
      change cwzATilde l ν lam ≤ 3 * t + y at hA
      linarith only [hA, hcase, le_mul_of_one_le_left hy.le hc8]
    have hL : 1 ≤ (2 * |l| / ν) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by rw [mul_div_assoc, ← he]; linarith only [hq]) (by norm_num)
    have ha' : radL2Norm a ≤ cwz.C_cwz :=
      hsize.trans (mul_le_of_le_one_right hc.le (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)))
    have he' : radL2Norm e ≤ cwz.C_cwz := by
      obtain ⟨h₁, _, h₂⟩ := scales hl hn he
      rw [h₁, mul_assoc cwz.C_cwz, h₂] at herr
      apply le_of_mul_le_mul_left _ (by positivity : 0 < ν * q ^ (1 / 2 : ℝ))
      rw [mul_comm _ cwz.C_cwz]
      exact herr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)) hn.le) hc.le)
    have hu' := (split_norm hac hec hsplit).trans (add_le_add ha' he')
    calc
      _ ≤ 4 * cwz.c8⁻¹ * y * (cwz.C_cwz + cwz.C_cwz) :=
        mul_le_mul hAt hu' (radL2Norm_nonneg _) (by positivity)
      _ = 4 * cwz.C_cwz * cwz.c8⁻¹ * y * 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg lam]) (by positivity)

end ViscousAxis
end PipePoiseuille
