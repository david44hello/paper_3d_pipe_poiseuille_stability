-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ViscousCombined
public import PipePoiseuille.Proofs.ViscousProfile

/-!
# Appendix E. Non-axisymmetric viscous recovery

Use `physical_sum` or `physical` for a supplied axial component, `recovered`
for velocities computed from the radial system, and `box_mode` for the
periodic resolvent. Each estimate allows either sign of each frequency.

Write n and l for the positive frequency magnitudes in the scalar estimates.
After multiplying both desired norms by l, the two
common-profile terms cost at most a constant times l/(n+l) each. Fourth
powers then reduce the frequency estimate to l²(n+l) ≤ 8nq and q² ≤ Z³A².
The cancellation of the two copies of the scalar profile occurs before
any triangle inequality is applied to the axial component.
-/

@[expose] public section

noncomputable section
namespace PipePoiseuille
namespace ViscousNonaxis

open Set ViscousCombined ViscousProfile

section Frequencies

variable {l n q ν : ℝ}

private lemma quarter {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ ((k : ℝ) / 4)) ^ 4 = x ^ k := by
  rw [← Real.rpow_mul_natCast hx, ← Real.rpow_natCast x k]
  congr 1
  push_cast
  ring

private lemma z_lower (hn : 1 ≤ n) (hq : 0 < q) (lam : ℂ) :
    q ^ (1 / 2 : ℝ) ≤ Z n q lam := by
  unfold Z
  exact (Real.rpow_le_rpow hq.le (le_mul_of_one_le_left hq.le hn)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (le_add_of_nonneg_right (by positivity))

private lemma scales (hn : 1 ≤ n) (hl : 0 < l) (hq : 2 ≤ q) (lam : ℂ) :
    q ^ 2 ≤ Z n q lam ^ 3 * A n l q lam ^ 2 := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 := one_pos.trans_le hq1
  have hn0 := one_pos.trans_le hn
  have hz := z_lower hn hq0 lam
  have hz0 := Z_pos hn0 hq0 lam
  have ha : q ^ (1 / 3 : ℝ) ≤ A n l q lam := by
    unfold A
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  calc
    q ^ 2 ≤ (q ^ (1 / 2 : ℝ)) ^ 3 * (q ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_mul_natCast hq0.le,
        ← Real.rpow_add hq0, ← Real.rpow_natCast q 2]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hz _)
      (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity)

private lemma box_bound (hn : 1 ≤ n) (hl : 0 < l) (hq : 2 ≤ q)
    (hbox : l ^ 3 ≤ 4 * q) : l ^ 2 * (n + l) ≤ 8 * n * q := by
  have hl2 : l ^ 2 ≤ 4 * q := by
    rcases le_total l 1 with h | h
    · exact (pow_le_one₀ hl.le h).trans (by linarith)
    · exact (pow_le_pow_right₀ h (by decide : 2 ≤ (3 : ℕ))).trans hbox
  have hq0 : 0 ≤ q := by linarith
  linarith only [hbox, mul_le_mul_of_nonneg_right hl2 (zero_le_one.trans hn),
    le_mul_of_one_le_left hq0 hn]

/-- The normalized common-profile coefficient is uniform in the mode and
spectral parameter throughout the box. -/
theorem profile_factor (hn : 1 ≤ n) (hl : 0 < l) (hν : 0 < ν) (hq : 2 ≤ q)
    (heq : q = l / ν) (hbox : l ^ 3 ≤ 4 * q) (lam : ℂ) :
    l / (n + l) * betaFactor n l ν q (A n l q lam) (Z n q lam) *
        A n l q lam ^ (-(3 / 2 : ℝ)) ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by
  have hn0 := one_pos.trans_le hn
  have hq0 : 0 < q := by linarith
  have ha := A_pos hn0 hl hq0 lam
  have hz := Z_pos hn0 hq0 lam
  have hs := scales hn hl hq lam
  have hb := box_bound hn hl hq hbox
  have hm := add_pos hn0 hl
  unfold betaFactor
  generalize A n l q lam = a at ha hs ⊢
  generalize Z n q lam = z at hz hs ⊢
  generalize n + l = m at hm hb ⊢
  have hc : l ^ 2 * m * q ≤ 16 * n ^ 4 * (z ^ 3 * a ^ 2) := by
    calc
      _ ≤ 8 * n * q * q := mul_le_mul_of_nonneg_right hb hq0.le
      _ = 8 * n * q ^ 2 := by ring
      _ ≤ 16 * n ^ 4 * (z ^ 3 * a ^ 2) :=
        mul_le_mul (mul_le_mul (by norm_num)
          (le_self_pow₀ hn (by decide : (4 : ℕ) ≠ 0)) hn0.le (by norm_num))
          hs (sq_nonneg _) (by positivity)
  have h4 : l ^ 4 * m ≤ 16 * ν ^ 2 * n ^ 4 * q * z ^ 3 * a ^ 2 := by
    have ht := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ν ^ 2 * q)
    rw [show ν ^ 2 * q * (l ^ 2 * m * q) = (q * ν) ^ 2 * l ^ 2 * m by ring,
      (eq_div_iff hν.ne').mp heq] at ht
    exact (show l ^ 4 * m = l ^ 2 * l ^ 2 * m by ring).le.trans (ht.trans_eq (by ring))
  have hm5 : m ^ (5 / 4 : ℝ) = m * m ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hm, Real.rpow_one]
  have ha3 : a ^ (3 / 2 : ℝ) = a * a ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one]
  rw [hm5, Real.rpow_neg ha.le, ha3, Real.rpow_neg hν.le]
  have hm4 := quarter hm.le 1
  have hq4 := quarter hq0.le 1
  have hz4 := quarter hz.le 3
  have ha4 := quarter ha.le 2
  have hv4 := quarter hν.le 2
  norm_num at hm4 hq4 hz4 ha4 hv4
  field_simp
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  simp only [mul_pow, hm4, hq4, hz4, ha4, hv4]
  linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg ν)]

private lemma drift_weight (hn : 0 < n) (hl : 0 < l) :
    min 1 (l ^ 2 / n ^ 2) ≤ 2 * (l / (n + l)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  rcases le_total l n with h | h
  · have h' : l ^ 2 / n ^ 2 ≤ l / n := by
      rw [← div_pow]
      exact pow_le_of_le_one (by positivity) ((div_le_one hn).mpr h) (by decide)
    calc
      _ ≤ l / n * (2 * n) := mul_le_mul ((min_le_right _ _).trans h')
        (by linarith) (by positivity) (by positivity)
      _ = _ := by field_simp
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ n + l)).trans
      (by linarith)

end Frequencies

section Parameters

variable {Lz ν l q : ℝ} {N : ℤ} {lam : ℂ}

/-- Cost of the artificial solution after using the period cutoff. -/
private lemma artificial_factor (hL : 0 < Lz) (hl : 2 * Real.pi / Lz ≤ l)
    (hn : N ≠ 0) (hν : 0 < ν) (heq : q = l / ν) (lam : ℂ) :
    (ν * Z |(N : ℝ)| q lam)⁻¹ ≤
      (Real.sqrt (2 * Real.pi / Lz))⁻¹ * ν ^ (-(1 / 2 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have ha : 0 < 2 * Real.pi / Lz := by positivity
  have hq0 : 0 < q := heq.symm ▸ div_pos (ha.trans_le hl) hν
  have hz := z_lower hn1 hq0 lam
  rw [Real.rpow_neg hν.le, ← Real.sqrt_eq_rpow, ← mul_inv]
  apply inv_anti₀ (by positivity)
  rw [← Real.sqrt_mul ha.le]
  calc
    _ ≤ Real.sqrt (l * ν) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hl hν.le)
    _ = ν * q ^ (1 / 2 : ℝ) := by
      rw [show l * ν = ν ^ 2 * q by rw [heq]; field_simp, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hν.le, Real.sqrt_eq_rpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hz hν.le

/-- The remaining spectral and viscosity margins for the combined estimate. -/
private lemma margins (cwz : CWZ2023Inputs) (hL : 0 < Lz)
    (hν : 0 < ν) (hv : ν ≤ nu0Of cwz Lz) (hl : 2 * Real.pi / Lz ≤ |l|)
    (hn : N ≠ 0) (hs : l * lam.im ≤ c0Const * ν) :
    l * lam.im ≤ cwz.c1 * |ν * (N : ℝ) * l| ^ (1 / 2 : ℝ) ∧
    l * lam.im ≤ cwz.c6 * |ν * (N : ℝ) * l| ^ (1 / 2 : ℝ) ∧
    ν < cwz.c6 * min |l| 1 := by
  have hS := cStarOf_pos cwz
  have hμ : c0Const * ν ≤ cStarOf cwz * Real.sqrt (ν / Lz) := by
    rcases le_or_gt c0Const 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 hν.le).trans (by positivity)
    have hv3 : ν ≤ cStarOf cwz ^ 2 / (c0Const ^ 2 * Lz) :=
      hv.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h := (le_div_iff₀ (by positivity)).mp hv3
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right h hν.le]
  let d := min cwz.c1 (min cwz.c3 (min cwz.c4 (min cwz.c5 (min cwz.c6 (min cwz.c7 cwz.c8)))))
  have hn1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hlt : 2 * Real.pi * (ν / Lz) ≤ |ν * (N : ℝ) * l| := by
    rw [abs_mul, abs_mul, abs_of_pos hν]
    calc
      _ = ν * (2 * Real.pi / Lz) := by ring
      _ ≤ ν * |l| := mul_le_mul_of_nonneg_left hl hν.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hν.le hn1) (abs_nonneg l)
  have spec {c : ℝ} (hc : 0 < c) (hd : d ≤ c) :
      l * lam.im ≤ c * |ν * (N : ℝ) * l| ^ (1 / 2 : ℝ) := by
    refine (hs.trans hμ).trans ?_
    rw [← Real.sqrt_eq_rpow]
    calc
      _ = d / 4 * Real.sqrt (2 * Real.pi * (ν / Lz)) := by
        rw [Real.sqrt_mul (by positivity)]
        unfold d cStarOf
        ring
      _ ≤ _ := mul_le_mul (by linarith only [hd,hc]) (Real.sqrt_le_sqrt hlt)
        (Real.sqrt_nonneg _) hc.le
  refine ⟨spec cwz.hc1.1 (min_le_left _ _), spec cwz.hc6.1 (by unfold d; simp [min_le_iff]), ?_⟩
  have hc : min cwz.c4' (min cwz.c5 (min cwz.c6 cwz.c9)) ≤ cwz.c6 := by simp [min_le_iff]
  have h := mul_le_mul hc (min_le_min_right 1 hl) (by positivity) cwz.hc6.1.le
  linarith only [hν, hv.trans (min_le_left _ _), h]

end Parameters

section Recovery

variable {N : ℤ} {l : ℝ} {β : ℂ} {W W₁ U uz Ua Wa : ℝ → ℂ}

private def drift (N : ℤ) (l : ℝ) (W : ℝ → ℂ) (r : ℝ) :=
  (delta1Coeff N l r : ℂ) * deriv W r

private lemma drift_cont (hn : N ≠ 0) (l : ℝ) (hw : IsRadialStrongZero W) :
    ContinuousOn (drift N l W) (Icc 0 1) :=
  (coeff_cont hn l).continuousOn.mul hw.2.1

private lemma triangle {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    radL2Norm (fun r => f r + g r) ≤ radL2Norm f + radL2Norm g :=
  radL2Norm_add_le f g (integrableOn_norm_sq_mul_r hf) (integrableOn_norm_sq_mul_r hg)
    (integrableOn_norm_mul_norm_mul_r hf hg) (integrableOn_norm_sq_mul_r (hf.add hg))

private lemma sub_triangle {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    radL2Norm (fun r => f r - g r) ≤ radL2Norm f + radL2Norm g :=
  radL2Norm_sub_le_bc (continuousOn_toBoundedCont hf) (continuousOn_toBoundedCont hg)

/-- Both artificial contributions are bounded using just the pair norm. -/
private lemma artificial_recovery (hn : N ≠ 0) (hl : 0 < l)
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (hw0 : W 1 = 0) (he : ∀ r ∈ Ioo (0 : ℝ) 1, delta1 N l W r = W₁ r) :
    l * radL2Norm W ≤ 4 * radL2PairNorm W₁ U ∧
    radL2Norm (fun r => U r - W₁ r - drift N l W r) ≤ 6 * radL2PairNorm W₁ U := by
  have hn1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hleft := radL2Norm_le_pair_left W₁ U
  have hright := radL2Norm_le_pair_right W₁ U
  have hh := normV1_nonneg N l W
  have he' := (elliptic hn hw hw0 hw₁.1 he).trans
    (mul_le_mul_of_nonneg_left hleft (by norm_num))
  obtain ⟨hd, _, hw', _⟩ := energy_parts hn l hw
  rw [abs_of_pos hl] at hw' he'
  constructor
  · exact hw'.trans ((le_mul_of_one_le_left hh (by linarith only [hn1,hl])).trans he')
  have hc := drift_cont hn l hw
  have hbd : radL2Norm (drift N l W) ≤ l * radL2Norm (deriv W) := by
    refine radL2Norm_le_mul_of_pointwise hl.le _ _ (integrableOn_norm_sq_mul_r hw.2.1)
      (integrableOn_norm_sq_mul_r hc) fun r hr => ?_
    have ha := lemma_2_2_coeff_bound hn l hr.1
    rw [drift, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1]
    exact mul_le_mul_of_nonneg_right (ha.2.2.trans_eq (abs_of_pos hl)) (norm_nonneg _)
  have hb' := hbd.trans ((mul_le_mul (le_add_of_nonneg_left (abs_nonneg (N : ℝ)))
    hd (radL2Norm_nonneg _) (by positivity)).trans he')
  refine (sub_triangle (hu.1.sub hw₁.1) hc).trans ?_
  refine (add_le_add (sub_triangle hu.1 hw₁.1) hb').trans ?_
  linarith only [hleft, hright]

/-- A single weight suffices for recovery of both common-profile terms. -/
private lemma common_recovery (cwz : CWZ2023Inputs) (hn : N ≠ 0) (hl : 0 < l)
    {a : ℝ} (ha : 0 < a) (hprof : bounds cwz N l a Wa) :
    let t := momentConstant cwz * (l / (|(N : ℝ)| + l)) * a ^ (-(3 / 2 : ℝ))
    l * radL2Norm Wa ≤ 12 * t ∧ radL2Norm (drift N l Wa) ≤ 320 * t := by
  intro t
  have hn0 : 0 < |(N : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hm := add_pos hn0 hl
  have hc : 0 ≤ momentConstant cwz := Real.sqrt_nonneg _
  obtain ⟨hw, hd⟩ := hprof
  rw [abs_of_pos hl] at hw
  constructor
  · have h := (le_add_of_nonneg_right (radL2Norm_nonneg (deriv Wa))).trans hw
    calc
      _ = l / (|(N : ℝ)| + l) * ((|(N : ℝ)| + l) * radL2Norm Wa) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by unfold t; ring)
  · have h := drift_weight hn0 hl
    rw [sq_abs] at h
    exact hd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ 160 * momentConstant cwz)) (by positivity)).trans_eq (by unfold t; ring))

/-- Recovery from the physical split. The two copies of β Ua cancel
exactly in the axial numerator. No L² regularity of uz is needed. -/
private lemma split_recovery (cwz : CWZ2023Inputs) (hn : N ≠ 0) (hl : 0 < l)
    {a : ℝ} (ha : 0 < a)
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (hua : IsRadialStrongZero Ua) (hwa : IsRadialStrongZero Wa)
    (hw0 : W 1 = 0) (hwa0 : Wa 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1,
      delta1 N l (subtractProfile W Wa β) r = subtractProfile W₁ Ua β r)
    (hprof : bounds cwz N l a Wa)
    (huz : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * uz r =
      U r - W₁ r - (delta1Coeff N l r : ℂ) * deriv W r) :
    l * (radL2Norm W + radL2Norm uz) ≤
      7 * radL2PairNorm (subtractProfile W₁ Ua β) (subtractProfile U Ua β) +
      172 * momentConstant cwz * (l / (|(N : ℝ)| + l) * ‖β‖ * a ^ (-(3 / 2 : ℝ))) := by
  let P := subtractProfile W Wa β
  let Q := subtractProfile W₁ Ua β
  let R := subtractProfile U Ua β
  have hp : IsRadialStrongZero P := regular_subtractProfile hw hwa β
  have hq : IsRadialStrongZero Q := regular_subtractProfile hw₁ hua β
  have hr : IsRadialStrongZero R := regular_subtractProfile hu hua β
  have hp0 : P 1 = 0 := by simp [P, subtractProfile, hw0, hwa0]
  obtain ⟨hP, hRQ⟩ := artificial_recovery hn hl hp hq hr hp0 he
  obtain ⟨hWa, hDa⟩ := common_recovery cwz hn hl ha hprof
  have hW : radL2Norm W ≤ radL2Norm P + ‖β‖ * radL2Norm Wa := by
    rw [← radL2Norm_smul_eq]
    refine le_trans ?_ (triangle hp.1 (hwa.1.const_mul β))
    exact (radL2Norm_congr (fun r _ => by simp [P, subtractProfile])).le
  let B := fun r => R r - Q r - drift N l P r
  have hc : ContinuousOn B (Icc 0 1) := (hr.1.sub hq.1).sub (drift_cont hn l hp)
  have hz : 2 * l * radL2Norm uz ≤ radL2Norm B + ‖β‖ * radL2Norm (drift N l Wa) := by
    have hc' : ‖2 * Complex.I * (l : ℂ)‖ = 2 * l := by
      simp [Complex.norm_real, Real.norm_of_nonneg hl.le]
    rw [← hc', ← radL2Norm_smul_eq, ← radL2Norm_smul_eq]
    refine le_trans ?_ (sub_triangle hc ((drift_cont hn l hwa).const_mul β))
    apply le_of_eq
    apply radL2Norm_congr
    intro r hr'
    unfold B P Q R drift
    rw [huz r hr', deriv_subtractProfile hw hwa β (Ioo_subset_Icc_self hr')]
    unfold subtractProfile
    ring
  change radL2Norm B ≤ _ at hRQ
  change l * (radL2Norm W + radL2Norm uz) ≤ 7 * radL2PairNorm Q R + _
  linarith only [mul_le_mul_of_nonneg_left hW hl.le, hz, hP, hRQ,
    mul_le_mul_of_nonneg_left hWa (norm_nonneg β), mul_le_mul_of_nonneg_left hDa (norm_nonneg β)]

end Recovery

/-- Uniform constant in the non-axisymmetric modal estimate. -/
def modalConstant (cwz : CWZ2023Inputs) (Lz : ℝ) : ℝ :=
  7 * (cwz.C_cwz + 16 * cwz.C_cwz ^ 4) * (Real.sqrt (2 * Real.pi / Lz))⁻¹ +
    344 * momentConstant cwz * cwz.C_cwz ^ 2

lemma modalConstant_pos (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz) :
    0 < modalConstant cwz Lz := by
  have hc := one_pos.trans_le cwz.hC
  have hm : 0 ≤ momentConstant cwz := Real.sqrt_nonneg _
  unfold modalConstant
  positivity

section Physical

variable {Lz l ν q : ℝ} {N : ℤ} {lam : ℂ} {W W₁ U F G uz : ℝ → ℂ}

private lemma merge (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : N ≠ 0)
    (hcut : 2 * Real.pi / Lz ≤ l) (hν : 0 < ν) (hq : 2 ≤ q)
    (heq : q = l / ν) (hbox : l ^ 3 ≤ 4 * q) (lam : ℂ)
    {x p b s : ℝ} (hs : 0 ≤ s) :
    let n := |(N : ℝ)|
    let a := A n l q lam
    let z := Z n q lam
    let C := cwz.C_cwz
    b ≤ C ^ 2 * betaFactor n l ν q a z * s →
    p ≤ (C + 16 * C ^ 4) * s / (ν * z) →
    l * x ≤ 7 * p + 172 * momentConstant cwz * (l / (n + l) * b * a ^ (-(3 / 2 : ℝ))) →
    x ≤ modalConstant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (s / l) := by
  intro n a z C hb hp hx
  have hn1 : 1 ≤ n := by unfold n; exact_mod_cast Int.one_le_abs hn
  have hn0 := one_pos.trans_le hn1
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hcut
  have hc : 0 < C := one_pos.trans_le cwz.hC
  have hm : 0 ≤ momentConstant cwz := Real.sqrt_nonneg _
  have ha : 0 < a := A_pos hn0 hl (by linarith : 0 < q) lam
  have hp' : p ≤ (C + 16 * C ^ 4) * s *
      ((Real.sqrt (2 * Real.pi / Lz))⁻¹ * ν ^ (-(1 / 2 : ℝ))) := by
    rw [div_eq_mul_inv] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (artificial_factor hL hcut hn hν heq lam)
      (by positivity))
  have hb' : l / (n + l) * b * a ^ (-(3 / 2 : ℝ)) ≤
      C ^ 2 * s * (2 * ν ^ (-(1 / 2 : ℝ))) := by
    calc
      _ ≤ l / (n + l) * (C ^ 2 * betaFactor n l ν q a z * s) * a ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
      _ = C ^ 2 * s * (l / (n + l) * betaFactor n l ν q a z * a ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (profile_factor hn1 hl hν hq heq hbox lam)
        (by positivity)
  apply le_of_mul_le_mul_left _ hl
  refine hx.trans ((add_le_add (mul_le_mul_of_nonneg_left hp' (by norm_num))
    (mul_le_mul_of_nonneg_left hb' (by positivity))).trans_eq ?_)
  unfold modalConstant C
  field_simp
  ring

/-- For positive axial frequencies the only restriction on the upper end
of the frequency range is the box. The lower bound q ≥ 2 follows from ν₀. -/
theorem positive_sum (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : N ≠ 0)
    (hcut : 2 * Real.pi / Lz ≤ l) (hν : 0 < ν) (hv : ν ≤ nu0Of cwz Lz)
    (hbox : l ^ 3 ≤ 4 * (l / ν)) (hs : l * lam.im ≤ c0Const * ν)
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (hf : RadialL2 F) (hg : RadialL2 G) (hp : CoupledODE N l ν lam W W₁ U F G)
    (hw0 : W 1 = 0) (hd : deriv W 1 = 0) (ht : U 1 = W₁ 1)
    (huz : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * uz r =
      U r - W₁ r - (delta1Coeff N l r : ℂ) * deriv W r) :
    radL2Norm W + radL2Norm uz ≤
      modalConstant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2PairNorm F G / l) := by
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hcut
  have hl' := hcut.trans_eq (abs_of_pos hl).symm
  obtain ⟨hv45, h345⟩ := physical_margins cwz hL hν hv hl' hn
  have hq : 2 ≤ l / ν := by
    apply (le_div_iff₀ hν).mpr
    refine hv45.trans ?_
    have hc : min cwz.c4' cwz.c5 ≤ 1 := (min_le_left _ _).trans cwz.hc4'.2.le
    exact (mul_le_of_le_one_left (by positivity) hc).trans
      ((min_le_left _ _).trans_eq (abs_of_pos hl))
  obtain ⟨hs1, hs6, hv6⟩ := margins cwz hL hν hv hl' hn hs
  have hs345 := hs.trans h345
  obtain ⟨hb, Ua, Wa, hua, hwa, hwa0, hua1, haux, he, hpair⟩ :=
    ViscousCombined.physical cwz hn hl hν hq rfl hbox hs1 hs6 hv6 hs345
      ((show ν < 2 * ν by linarith).trans_le hv45) hw hw₁ hu hf hg hp hw0 hd ht
  have hprof := common_profile_cwz cwz hn hl.ne' hν hv45 hs345 hua hwa haux hua1 hwa0
  rw [cwz_A N hl hν rfl lam] at hprof
  have ha := A_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn : (N : ℝ) ≠ 0)) hl (div_pos hl hν) lam
  exact merge cwz hL hn hcut hν hq rfl hbox lam (radL2PairNorm_nonneg F G) hb hpair
    (split_recovery cwz hn hl ha hw hw₁ hu hua hwa hw0 hwa0 he hprof huz)

end Physical

section Conjugation

open scoped ComplexConjugate
open Filter Topology

variable {l ν : ℝ} {N : ℤ} {lam : ℂ} {W W₁ U F G uz : ℝ → ℂ}

private def reflect (f : ℝ → ℂ) (r : ℝ) := conj (f r)

private lemma reflect_deriv {r : ℝ} (h : DifferentiableAt ℝ W r) :
    deriv (reflect W) r = conj (deriv W r) :=
  h.hasDerivAt.star.deriv

private lemma reflect_regular (hw : IsRadialStrongZero W) : IsRadialStrongZero (reflect W) := by
  refine ⟨Complex.conjCLE.continuous.comp_continuousOn hw.1, ?_,
    fun r hr => (hw.2.2.1 r hr).hasDerivAt.star.differentiableAt,
    by simp [reflect, hw.2.2.2.1], ?_⟩
  · exact (Complex.conjCLE.continuous.comp_continuousOn hw.2.1).congr
      (fun r hr => reflect_deriv (hw.2.2.1 r hr))
  · exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hw.2.2.2.2

private lemma reflect_L2 (hf : RadialL2 F) : RadialL2 (reflect F) := by
  simpa only [RadialL2, reflect, Complex.norm_conj] using hf

private lemma reflect_norm (W : ℝ → ℂ) : radL2Norm (reflect W) = radL2Norm W := by
  simp only [radL2Norm, reflect, Complex.norm_conj]

private lemma reflect_lap (hw : IsRadialStrongZero W) (N : ℤ) (l : ℝ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deltaHat N (-l) (reflect W) r = conj (deltaHat N l W r) := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => (s : ℂ) * deriv W s) r := by
    have h1 : ContDiffOn ℝ 1 (deriv W) (Ioo 0 1) := hw.2.2.2.2.deriv_of_isOpen isOpen_Ioo le_rfl
    exact Complex.ofRealCLM.differentiableAt.mul ((h1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hr))
  have heq : (fun s : ℝ => (s : ℂ) * deriv (reflect W) s) =ᶠ[𝓝 r]
      reflect (fun s : ℝ => (s : ℂ) * deriv W s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    rw [reflect_deriv (hw.2.2.1 s (Ioo_subset_Icc_self hs))]
    simp [reflect]
  unfold deltaHat
  rw [heq.deriv_eq, reflect_deriv hd]
  simp [reflect]

private lemma reflect_delta (hw : IsRadialStrongZero W) (N : ℤ) (l : ℝ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    delta1 N (-l) (reflect W) r = conj (delta1 N l W r) := by
  unfold delta1
  rw [reflect_lap hw N l hr, reflect_deriv (hw.2.2.1 r (Ioo_subset_Icc_self hr))]
  simp [delta1Coeff, map_ofNat]

private lemma reflect_adj (hw : IsRadialStrongZero W) (N : ℤ) (l : ℝ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    delta1Adj N (-l) (reflect W) r = conj (delta1Adj N l W r) := by
  unfold delta1Adj
  rw [reflect_lap hw N l hr, reflect_deriv (hw.2.2.1 r (Ioo_subset_Icc_self hr))]
  simp [delta1Coeff, reflect, map_ofNat]

private lemma reflect_ode (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁)
    (hu : IsRadialStrongZero U) (hp : CoupledODE N l ν lam W W₁ U F G) :
    CoupledODE N (-l) ν (conj lam) (reflect W) (reflect W₁) (reflect U) (reflect F) (reflect G) := by
  intro r hr
  obtain ⟨h1,h2,h3⟩ := hp r hr
  rw [reflect_lap hu N l hr, reflect_adj hw₁ N l hr,
    reflect_delta hu N l hr, reflect_delta hw N l hr]
  unfold reflect
  rw [← h1, ← h2]
  refine ⟨?_, ?_, congrArg (conj : ℂ → ℂ) h3⟩
  · simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg]
    ring
  · simp only [map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, neg_sq, mul_neg, neg_div]
    ring

private lemma reflect_axial (hw : IsRadialStrongZero W)
    (huz : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * uz r =
      U r - W₁ r - (delta1Coeff N l r : ℂ) * deriv W r) :
    ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * ((-l : ℝ) : ℂ) * reflect uz r =
      reflect U r - reflect W₁ r - (delta1Coeff N (-l) r : ℂ) * deriv (reflect W) r := by
  intro r hr
  rw [reflect_deriv (hw.2.2.1 r (Ioo_subset_Icc_self hr))]
  have h := congrArg (conj : ℂ → ℂ) (huz r hr)
  simpa [reflect, delta1Coeff, map_ofNat, mul_neg, neg_mul] using h

end Conjugation

section Signed

open scoped ComplexConjugate

variable {Lz l ν : ℝ} {N : ℤ} {lam : ℂ} {W W₁ U F G uz : ℝ → ℂ}

/-- Estimate for the sum of the two radial norms. Both the angular and the
axial frequencies may have either sign. The open-interval identity suffices
even if the axial component has arbitrary values at the endpoints. -/
theorem physical_sum (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : N ≠ 0)
    (hcut : 2 * Real.pi / Lz ≤ |l|) (hν : 0 < ν) (hv : ν ≤ nu0Of cwz Lz)
    (hbox : |l| ^ 3 ≤ 4 * (|l| / ν)) (hs : l * lam.im ≤ c0Const * ν)
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (hf : RadialL2 F) (hg : RadialL2 G) (hp : CoupledODE N l ν lam W W₁ U F G)
    (hw0 : W 1 = 0) (hd : deriv W 1 = 0) (ht : U 1 = W₁ 1)
    (huz : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * uz r =
      U r - W₁ r - (delta1Coeff N l r : ℂ) * deriv W r) :
    radL2Norm W + radL2Norm uz ≤
      modalConstant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2PairNorm F G / |l|) := by
  rcases le_or_gt 0 l with hl | hl
  · rw [abs_of_nonneg hl] at hcut hbox ⊢
    exact positive_sum cwz hL hn hcut hν hv hbox hs hw hw₁ hu hf hg hp hw0 hd ht huz
  rw [abs_of_neg hl] at hcut hbox ⊢
  have hs' : -l * (conj lam).im ≤ c0Const * ν := by simpa using hs
  have hd' : deriv (reflect W) 1 = 0 := by
    rw [reflect_deriv (hw.2.2.1 1 (right_mem_Icc.mpr zero_le_one)), hd, map_zero]
  have h := positive_sum cwz hL hn hcut hν hv hbox hs' (reflect_regular hw)
    (reflect_regular hw₁) (reflect_regular hu) (reflect_L2 hf) (reflect_L2 hg)
    (reflect_ode hw hw₁ hu hp) (by simp [reflect, hw0]) hd' (by simp [reflect, ht])
    (reflect_axial hw huz)
  simpa only [radL2PairNorm, reflect_norm] using h

/-- Separate bounds in the normalization of (S-bound) and (recovery-zeta). -/
theorem physical (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : N ≠ 0)
    (hcut : 2 * Real.pi / Lz ≤ |l|) (hν : 0 < ν) (hv : ν ≤ nu0Of cwz Lz)
    (hbox : |l| ^ 3 ≤ 4 * (|l| / ν)) (hs : l * lam.im ≤ c0Const * ν)
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (hf : RadialL2 F) (hg : RadialL2 G) (hp : CoupledODE N l ν lam W W₁ U F G)
    (hw0 : W 1 = 0) (hd : deriv W 1 = 0) (ht : U 1 = W₁ 1)
    (huz : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * uz r =
      U r - W₁ r - (delta1Coeff N l r : ℂ) * deriv W r) :
    radL2Norm W ≤ modalConstant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2PairNorm F G / |l|) ∧
    radL2Norm uz ≤ modalConstant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2PairNorm F G / |l|) := by
  have h := physical_sum cwz hL hn hcut hν hv hbox hs hw hw₁ hu hf hg hp hw0 hd ht huz
  exact ⟨(le_add_of_nonneg_right (radL2Norm_nonneg _)).trans h,
    (le_add_of_nonneg_left (radL2Norm_nonneg _)).trans h⟩

/-- The radial component recovered on the open interval. -/
def radialVelocity (W : ℝ → ℂ) (r : ℝ) : ℂ := W r / (r : ℂ)

/-- The axial component recovered from W and U when the axial frequency is nonzero. -/
def axialVelocity (N : ℤ) (l : ℝ) (W U : ℝ → ℂ) (r : ℝ) : ℂ :=
  (U r - deltaHat N l W r) / (2 * Complex.I * (l : ℂ))

/-- The radial moment of the recovered field has exactly the norm of W. -/
lemma radial_moment (W : ℝ → ℂ) :
    radL2Norm (fun r => (r : ℂ) * radialVelocity W r) = radL2Norm W := by
  refine radL2Norm_congr fun r hr => ?_
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.1.ne')

/-- The third equation of the coupled system supplies the drift term in
(recovery-zeta) without a separate kinematic assumption. -/
lemma recovery (hl : l ≠ 0) (hp : CoupledODE N l ν lam W W₁ U F G) :
    ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * axialVelocity N l W U r =
      U r - W₁ r - (delta1Coeff N l r : ℂ) * deriv W r := by
  have hc : 2 * Complex.I * (l : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hl)
  intro r hr
  rw [axialVelocity, mul_div_cancel₀ _ hc, (hp r hr).2.2, delta1]
  ring

/-- The open-interval identity gives a continuous representative on the
closed interval and hence a genuine radial L² norm. -/
lemma axial_L2 (hn : N ≠ 0) (hl : l ≠ 0)
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (huz : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * uz r =
      U r - W₁ r - (delta1Coeff N l r : ℂ) * deriv W r) :
    RadialL2 uz := by
  let c := 2 * Complex.I * (l : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hl)
  have ht : ContinuousOn (fun r => (U r - W₁ r - drift N l W r) / c) (Icc 0 1) :=
    ((hu.1.sub hw₁.1).sub (drift_cont hn l hw)).div_const c
  refine (integrableOn_norm_sq_mul_r ht).congr_fun (fun r hr => ?_) measurableSet_Ioo
  have he : (U r - W₁ r - drift N l W r) / c = uz r :=
    (div_eq_iff hc).mpr ((huz r hr).symm.trans (mul_comm _ _))
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2 * r) he

/-- Direct recovery from a regular physical solution, with no velocity
hypothesis. Use `radial_moment` to replace the first norm by that of r uᵣ. -/
theorem recovered (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : N ≠ 0)
    (hcut : 2 * Real.pi / Lz ≤ |l|) (hν : 0 < ν) (hv : ν ≤ nu0Of cwz Lz)
    (hbox : |l| ^ 3 ≤ 4 * (|l| / ν)) (hs : l * lam.im ≤ c0Const * ν)
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (hf : RadialL2 F) (hg : RadialL2 G) (hp : CoupledODE N l ν lam W W₁ U F G)
    (hw0 : W 1 = 0) (hd : deriv W 1 = 0) (ht : U 1 = W₁ 1) :
    radL2Norm W + radL2Norm (axialVelocity N l W U) ≤
      modalConstant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2PairNorm F G / |l|) :=
  physical_sum cwz hL hn hcut hν hv hbox hs hw hw₁ hu hf hg hp hw0 hd ht
    (recovery (abs_pos.mp (lt_of_lt_of_le (by positivity) hcut)) hp)

/-- The finite box used for the mode sum implies the axial box of Appendix E. -/
lemma box_of_modeKappa (hν : 0 < ν) (hbox : ν * modeKappa N l ^ 2 ≤ 4) :
    |l| ^ 3 ≤ 4 * (|l| / ν) := by
  have hl2 : |l| ^ 2 ≤ modeKappa N l ^ 2 := by
    rw [sq_abs, modeKappa, Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h := (mul_le_mul_of_nonneg_left hl2 hν.le).trans hbox
  rw [← mul_div_assoc, le_div_iff₀ hν]
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg l)]

/-- Periodic resolvent formulation on the closed half-plane through the
viscous line. This uses the original (n,k) finite box and either sign of k. -/
theorem box_mode (cwz : CWZ2023Inputs) (hL : 0 < Lz) {k : ℤ} (hn : N ≠ 0) (hk : k ≠ 0)
    (hν : 0 < ν) (hv : ν ≤ nu0Of cwz Lz)
    (hbox : ν * modeKappa N (axialWave Lz k) ^ 2 ≤ 4)
    {s : ℂ} (hs : -(c0Const * ν) ≤ s.re)
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (hf : RadialL2 F) (hg : RadialL2 G)
    (hp : let l := axialWave Lz k
          CoupledODE N l ν (s / (Complex.I * (l : ℂ)) + 1) W W₁ U F G)
    (hw0 : W 1 = 0) (hd : deriv W 1 = 0) (ht : U 1 = W₁ 1)
    (huz : let l := axialWave Lz k
           ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * uz r =
             U r - W₁ r - (delta1Coeff N l r : ℂ) * deriv W r) :
    radL2Norm W + radL2Norm uz ≤ modalConstant cwz Lz * ν ^ (-(1 / 2 : ℝ)) *
      (radL2PairNorm F G / |axialWave Lz k|) := by
  have hcut := axial_wave_abs_ge hL hk
  have hl : axialWave Lz k ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hcut)
  refine physical_sum cwz hL hn hcut hν hv (box_of_modeKappa hν hbox)
    ?_ hw hw₁ hu hf hg hp hw0 hd ht huz
  rw [axial_lam_im hl s]
  linarith only [hs]

end Signed

end ViscousNonaxis
end PipePoiseuille
