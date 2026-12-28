-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialFactor

/-!
# Unweighted regularity for the auxiliary scalar equations

The regular singular part has indicial roots ±m, where m is the absolute angular
frequency. The mean value inequality first bounds r y′ − m y by C r³ and then,
for m ≥ 2, bounds y by a multiple of r². For m = 1 the coefficient of y in the
recovery of r² y″ vanishes. Both cases give a bounded second derivative.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set MeasureTheory Filter Topology

namespace AuxiliaryRegularity

private def residual (m : ℕ) (y : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ 2 * deriv (deriv y) r + (r : ℂ) * deriv y r - (m : ℂ) ^ 2 * y r

private def defect (m : ℕ) (y : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) * deriv y r - (m : ℂ) * y r

private lemma deriv2_at {y : ℝ → ℂ} (hy : IsRadialStrongZero y)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (deriv y) r := by
  have h : ContDiffOn ℝ 1 (deriv y) (Ioo 0 1) := hy.2.2.2.2.deriv_of_isOpen isOpen_Ioo le_rfl
  exact (h.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hr)

/-- Differentiate the weighted defect to recover the Euler equation. -/
private lemma flux_deriv {m : ℕ} (hm : 0 < m) {y : ℝ → ℂ}
    (hy : IsRadialStrongZero y) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ m * defect m y t)
      ((r : ℂ) ^ (m - 1) * residual m y r) r := by
  have h := (hy.2.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt
  have hd := ((real_radius_deriv r).pow m).mul
    (((real_radius_deriv r).mul (deriv2_at hy hr).hasDerivAt).sub (h.const_mul (m : ℂ)))
  convert hd using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, residual]
  rw [show (r : ℂ) ^ m = (r : ℂ) ^ (m - 1) * r by
    rw [← pow_succ, Nat.sub_add_cancel hm]]
  ring

/-- Pass to the axis from the right using continuity of the function at zero. -/
private lemma bound_from_zero {f : ℝ → ℂ} {r C : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (Icc 0 r)) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Ioc (0 : ℝ) r, DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Ioc (0 : ℝ) r, ‖deriv f t‖ ≤ C) : ‖f r‖ ≤ C * r := by
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    rw [← h0]
    exact (hc 0 (left_mem_Icc.mpr hr.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT hr) Ioc_subset_Icc_self)
  have hlim := (tendsto_const_nhds (x := f r) |>.sub ht).norm
  rw [sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with t ht
  have h := (convex_Ioc (0 : ℝ) r).norm_image_sub_le_of_norm_deriv_le
    hd hb ht (right_mem_Ioc.mpr hr)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ht.1.le)
    ((norm_nonneg _).trans (hb t ht)))

private lemma defect_bound {m : ℕ} (hm : 0 < m) {y : ℝ → ℂ}
    (hy : IsRadialStrongZero y) {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ t ∈ Ioo (0 : ℝ) 1, ‖residual m y t‖ ≤ C * t ^ 3)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : ‖defect m y r‖ ≤ C * r ^ 3 := by
  let f := fun t : ℝ => (t : ℂ) ^ m * defect m y t
  have hc : ContinuousOn f (Icc 0 1) :=
    (Complex.continuous_ofReal.continuousOn.pow m).mul
      ((Complex.continuous_ofReal.continuousOn.mul hy.2.1).sub (continuousOn_const.mul hy.1))
  have hsub : Ioc (0 : ℝ) r ⊆ Ioo 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hr.2⟩
  have hd (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) r) := flux_deriv hm hy (hsub ht)
  have hb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) r) :
      ‖deriv f t‖ ≤ r ^ (m - 1) * (C * r ^ 3) := by
    rw [show deriv f t = _ from (hd t ht).deriv, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht.1]
    exact mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 _) ((hE t (hsub ht)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 _) hC))
      (norm_nonneg _) (pow_nonneg hr.1.le _)
  have hz : f 0 = 0 := by simp [f, defect, hy.2.2.2.1]
  have h := bound_from_zero hr.1 (hc.mono (Icc_subset_Icc le_rfl hr.2.le)) hz
    (fun t ht => (hd t ht).differentiableAt) hb
  unfold f at h
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] at h
  apply le_of_mul_le_mul_left _ (pow_pos hr.1 m)
  refine h.trans_eq ?_
  rw [show r ^ m = r ^ (m - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hm]]
  ring

private lemma quotient_deriv {m : ℕ} (hm : 0 < m) {y : ℝ → ℂ}
    (hy : IsRadialStrongZero y) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => y t / (t : ℂ) ^ m)
      (defect m y r / ((r : ℂ) ^ m * r)) r := by
  have h := (hy.2.2.1 r (Ioc_subset_Icc_self hr)).hasDerivAt
  have hr₀ := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hd := h.div ((real_radius_deriv r).pow m) (pow_ne_zero m hr₀)
  convert hd using 1
  simp only [Pi.pow_apply, defect]
  rw [show (r : ℂ) ^ m = (r : ℂ) ^ (m - 1) * r by
    rw [← pow_succ, Nat.sub_add_cancel hm]]
  field_simp

/-- On [r,1] the derivative of the quotient is bounded by C/r^(m-2).
Multiplication by r^m thus recovers two powers of r even for m = 2. -/
private lemma quadratic_bound {m : ℕ} (hm : 2 ≤ m) {y : ℝ → ℂ}
    (hy : IsRadialStrongZero y) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ t ∈ Ioo (0 : ℝ) 1, ‖defect m y t‖ ≤ C * t ^ 3)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖y r‖ ≤ (‖y 1‖ + C) * r ^ 2 := by
  have hpow (x : ℝ) : x ^ m = x ^ (m - 2) * x ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  let q := fun t : ℝ => y t / (t : ℂ) ^ m
  let d := fun t : ℝ => defect m y t / ((t : ℂ) ^ m * t)
  have hd (t : ℝ) (ht : t ∈ Icc r 1) : HasDerivWithinAt q (d t) (Icc r 1) t :=
    (quotient_deriv (show 0 < m by omega) hy
      (show t ∈ Ioc (0 : ℝ) 1 from ⟨hr.1.trans_le ht.1, ht.2⟩)).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Ico r 1) : ‖d t‖ ≤ C / r ^ (m - 2) := by
    have ht₀ := hr.1.trans_le ht.1
    unfold d
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀,
      hpow t, div_le_div_iff₀ (by positivity) (pow_pos hr.1 _)]
    calc
      _ ≤ C * t ^ 3 * t ^ (m - 2) := mul_le_mul (hD t ⟨ht₀,ht.2⟩)
        (pow_le_pow_left₀ hr.1.le ht.1 _) (pow_nonneg hr.1.le _) (by positivity)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.mpr hr.2.le)
  rw [norm_sub_rev] at h
  have hq : ‖q r‖ ≤ ‖y 1‖ + C / r ^ (m - 2) := by
    have h1 : q 1 = y 1 := by simp [q]
    calc
      _ ≤ ‖q 1‖ + ‖q r - q 1‖ := by simpa [add_comm] using norm_add_le (q r - q 1) (q 1)
      _ ≤ _ := by
        rw [h1] at h ⊢
        exact add_le_add le_rfl (h.trans (mul_le_of_le_one_right
          (div_nonneg hC (pow_nonneg hr.1.le _)) (sub_le_self _ hr.1.le)))
  unfold q at hq
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
    div_le_iff₀ (pow_pos hr.1 _), hpow r] at hq
  refine hq.trans ?_
  rw [← mul_assoc, add_mul, div_mul_cancel₀ _ (pow_pos hr.1 _).ne']
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)) le_rfl)
    (sq_nonneg _)

private lemma second_bound {m : ℕ} (hm : 0 < m) {y : ℝ → ℂ}
    (hy : IsRadialStrongZero y) {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ t ∈ Ioo (0 : ℝ) 1, ‖residual m y t‖ ≤ C * t ^ 3) :
    ∃ B : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ‖deriv (deriv y) r‖ ≤ B := by
  let a := (m : ℂ) ^ 2 - m
  refine ⟨(C + C) + ‖a‖ * (‖y 1‖ + C), fun r hr => ?_⟩
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) := defect_bound hm hy hC hE ht
  -- For m = 1 the linear homogeneous solution contributes no curvature.
  have hY : ‖a * y r‖ ≤ ‖a‖ * (‖y 1‖ + C) * r ^ 2 := by
    rcases eq_or_ne m 1 with h|h
    · simp [a, h]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (quadratic_bound (by omega : 2 ≤ m) hy hC hD hr)
      (norm_nonneg _)
  have h3 : C * r ^ 3 ≤ C * r ^ 2 := by
    rw [pow_succ r 2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) hr.2.le) hC
  have he : (r : ℂ) ^ 2 * deriv (deriv y) r =
      residual m y r - defect m y r + a * y r := by
    unfold residual defect a
    ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr.1)
  have hnorm : ‖(r : ℂ) ^ 2‖ = r ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  rw [mul_comm ‖_‖, ← hnorm, ← norm_mul, he]
  refine (norm_add_le _ _).trans ?_
  rw [hnorm, add_mul, add_mul]
  exact add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((hE r hr).trans h3) ((hD r hr).trans h3))) hY

private lemma linear_bound {y : ℝ → ℂ} (hy : IsRadialStrongZero y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ‖y r‖ ≤ C * r := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.2.1
  have h0 := left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  refine ⟨C, (norm_nonneg _).trans (hC 0 h0), fun r hr => ?_⟩
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    hy.2.2.1 hC h0 (Ioo_subset_Icc_self hr)
  simpa only [hy.2.2.2.1, sub_zero, Real.norm_eq_abs, abs_of_pos hr.1] using h

private lemma residual_eq {n : ℤ} (l : ℝ) {y : ℝ → ℂ} (hy : IsRadialStrongZero y)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    residual n.natAbs y r = (r : ℂ) ^ 2 * (delta1 n l y r + (l : ℂ) ^ 2 * y r +
      (r : ℂ) * (driftRatio n l r * deriv y r)) := by
  have hn : (n.natAbs : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun k : ℤ => (k : ℂ)) (Int.natAbs_sq n)
  have hr₀ := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hd := (real_radius_deriv r).mul (deriv2_at hy hr).hasDerivAt
  unfold residual delta1 deltaHat
  rw [hn, show (delta1Coeff n l r : ℂ) = (r : ℂ) * driftRatio n l r by
    unfold delta1Coeff driftRatio angularDenom
    push_cast
    ring]
  erw [hd.deriv]
  push_cast
  field_simp
  ring

end AuxiliaryRegularity

open AuxiliaryRegularity in
/-- An at-most-linear source at the axis gives bounded second radial derivatives.
No wall value is prescribed. -/
theorem delta1_second_deriv_bounded {n : ℤ} {l : ℝ} {y : ℝ → ℂ} (hn : n ≠ 0)
    (hy : IsRadialStrongZero y) {K : ℝ}
    (hK : ∀ r ∈ Ioo (0 : ℝ) 1, ‖delta1 n l y r‖ ≤ K * r) :
    ∃ B : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ‖deriv (deriv y) r‖ ≤ B := by
  obtain ⟨A,_,hA⟩ := linear_bound hy
  have hd : ContinuousOn (fun r => driftRatio n l r * deriv y r) (Icc 0 1) :=
    (show ContinuousOn (driftRatio n l) (Icc 0 1) from
      fun r _ => (driftRatio_deriv hn l r).continuousAt.continuousWithinAt).mul hy.2.1
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  let C := (K + ‖(l : ℂ) ^ 2‖ * A) + D
  refine second_bound (Int.natAbs_pos.mpr hn) hy (abs_nonneg C) fun r hr => ?_
  rw [residual_eq l hy hr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr.1]
  have hl : ‖(l : ℂ) ^ 2 * y r‖ ≤ ‖(l : ℂ) ^ 2‖ * A * r := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA r hr) (norm_nonneg _)
  have hm : ‖(r : ℂ) * (driftRatio n l r * deriv y r)‖ ≤ D * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD r (Ioo_subset_Icc_self hr)) hr.1.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hr.1.le 3))
  rw [show C * r ^ 3 = r ^ 2 * (C * r) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold C
  rw [add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hK r hr) hl)) hm)

open AuxiliaryRegularity in
/-- Bounded second derivatives for both profiles in the auxiliary scalar equations
of CWZ. The wall conditions and spectral regime play no role in this estimate. -/
theorem auxiliary_second_deriv_bounded {n : ℤ} {l ν : ℝ} {lam : ℂ} {U W : ℝ → ℂ}
    (hn : n ≠ 0) (hν : 0 < ν) (hU : IsRadialStrongZero U) (hW : IsRadialStrongZero W)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1,
      -(ν : ℂ) * delta1 n l U r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = 0 ∧
      delta1 n l W r = U r) :
    (∃ B : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ‖deriv (deriv U) r‖ ≤ B) ∧
    (∃ B : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ‖deriv (deriv W) r‖ ≤ B) := by
  let a (r : ℝ) := Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) / (ν : ℂ)
  have hv := Complex.ofReal_ne_zero.mpr hν.ne'
  have ha : Continuous a := by
    unfold a
    exact (continuous_const.mul (continuous_const.sub
      (Complex.continuous_ofReal.comp (continuous_id.pow 2)))).div_const _
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  obtain ⟨K,_,hKU⟩ := linear_bound hU
  constructor
  · refine delta1_second_deriv_bounded (l := l) hn hU (K := A * K) fun r hr => ?_
    have heq : delta1 n l U r = a r * U r := by
      unfold a
      rw [div_mul_eq_mul_div, eq_div_iff hv]
      linear_combination -(he r hr).1
    rw [heq, norm_mul, mul_assoc]
    exact mul_le_mul (hA r (Ioo_subset_Icc_self hr)) (hKU r hr) (norm_nonneg _)
      ((norm_nonneg _).trans (hA r (Ioo_subset_Icc_self hr)))
  · refine delta1_second_deriv_bounded (l := l) hn hW (K := K) fun r hr => ?_
    rw [(he r hr).2]
    exact hKU r hr

private lemma auxiliary_memLp {f : ℝ → ℂ} (hf : ContinuousOn f (Ioo 0 1))
    (hb : ∃ B : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ‖f r‖ ≤ B) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨B,hB⟩ := hb
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Ioo) B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hB r hr

private lemma auxiliary_deriv2_continuous {f : ℝ → ℂ} (hf : IsRadialStrongZero f) :
    ContinuousOn (deriv (deriv f)) (Ioo 0 1) := by
  have h : ContDiffOn ℝ 1 (deriv f) (Ioo 0 1) :=
    hf.2.2.2.2.deriv_of_isOpen isOpen_Ioo le_rfl
  exact (h.deriv_of_isOpen (m := 0) isOpen_Ioo (by simp)).continuousOn

/-- The two unweighted second-derivative hypotheses follow from the ODEs alone. -/
theorem auxiliary_second_deriv_memLp {n : ℤ} {l ν : ℝ} {lam : ℂ} {U W : ℝ → ℂ}
    (hn : n ≠ 0) (hν : 0 < ν) (hU : IsRadialStrongZero U) (hW : IsRadialStrongZero W)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1,
      -(ν : ℂ) * delta1 n l U r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = 0 ∧
      delta1 n l W r = U r) :
    MemLp (deriv (deriv U)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    MemLp (deriv (deriv W)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨hu,hw⟩ := auxiliary_second_deriv_bounded hn hν hU hW he
  exact ⟨auxiliary_memLp (auxiliary_deriv2_continuous hU) hu,
    auxiliary_memLp (auxiliary_deriv2_continuous hW) hw⟩

private lemma auxiliary_memLp_closed {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact auxiliary_memLp (hf.mono Ioo_subset_Icc_self)
    ⟨B,fun r hr => hB r (Ioo_subset_Icc_self hr)⟩

/-- Unweighted square integrability through order two for both classical profiles
on the open unit interval. The measure here is dr, without the radial weight. -/
theorem auxiliary_unweighted_H2 {n : ℤ} {l ν : ℝ} {lam : ℂ} {U W : ℝ → ℂ}
    (hn : n ≠ 0) (hν : 0 < ν) (hU : IsRadialStrongZero U) (hW : IsRadialStrongZero W)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1,
      -(ν : ℂ) * delta1 n l U r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = 0 ∧
      delta1 n l W r = U r) :
    (MemLp U 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
     MemLp (deriv U) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
     MemLp (deriv (deriv U)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) ∧
    (MemLp W 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
     MemLp (deriv W) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
     MemLp (deriv (deriv W)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) := by
  obtain ⟨hu,hw⟩ := auxiliary_second_deriv_memLp hn hν hU hW he
  exact ⟨⟨auxiliary_memLp_closed hU.1, auxiliary_memLp_closed hU.2.1, hu⟩,
    ⟨auxiliary_memLp_closed hW.1, auxiliary_memLp_closed hW.2.1, hw⟩⟩

/-- Test the first and second distributional derivatives against any C¹ function
vanishing at the two endpoints, including compactly supported smooth tests. -/
def RadialWeakDerivatives (y : ℝ → ℂ) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ 1 φ → φ 0 = 0 → φ 1 = 0 →
    (∫ r in Ioo (0 : ℝ) 1, y r * deriv φ r) =
      -(∫ r in Ioo (0 : ℝ) 1, deriv y r * φ r) ∧
    (∫ r in Ioo (0 : ℝ) 1, deriv y r * deriv φ r) =
      -(∫ r in Ioo (0 : ℝ) 1, deriv (deriv y) r * φ r)

open AuxiliaryRegularity in
theorem IsRadialStrongZero.weak_derivatives {y : ℝ → ℂ} (hy : IsRadialStrongZero y)
    (h2 : MemLp (deriv (deriv y)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    RadialWeakDerivatives y := by
  intro φ hφ h0 h1
  have parts {f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 1))
      (hd : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f r)
      (hi : MemLp (deriv f) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
      (∫ r in Ioo (0 : ℝ) 1, f r * deriv φ r) =
        -(∫ r in Ioo (0 : ℝ) 1, deriv f r * φ r) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := f) (v := φ) (u' := deriv f) (v' := deriv φ) (a := 0) (b := 1)
      (by rwa [uIcc_of_le zero_le_one]) hφ.continuous.continuousOn
      (by simpa using (fun r hr => (hd r hr).hasDerivAt))
      (fun r _ => (hφ.differentiable one_ne_zero r).hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (hi.integrable (by norm_num)))
      ((hφ.continuous_deriv le_rfl).intervalIntegrable 0 1)
    simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      h0, h1, mul_zero, sub_zero, zero_sub] using h
  exact ⟨parts hy.1 (fun r hr => hy.2.2.1 r (Ioo_subset_Icc_self hr))
    (auxiliary_memLp_closed hy.2.1), parts hy.2.1 (fun _ hr => deriv2_at hy hr) h2⟩

/-- The ordinary derivatives in `auxiliary_unweighted_H2` are weak derivatives. -/
theorem auxiliary_weak_derivatives {n : ℤ} {l ν : ℝ} {lam : ℂ} {U W : ℝ → ℂ}
    (hn : n ≠ 0) (hν : 0 < ν) (hU : IsRadialStrongZero U) (hW : IsRadialStrongZero W)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1,
      -(ν : ℂ) * delta1 n l U r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = 0 ∧
      delta1 n l W r = U r) :
    RadialWeakDerivatives U ∧ RadialWeakDerivatives W := by
  obtain ⟨hu,hw⟩ := auxiliary_second_deriv_memLp hn hν hU hW he
  exact ⟨hU.weak_derivatives hu, hW.weak_derivatives hw⟩

end PipePoiseuille
