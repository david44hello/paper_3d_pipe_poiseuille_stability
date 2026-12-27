-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HarmonicTest
public import PipePoiseuille.Proofs.AirySplit
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lower bound for the Airy profile moment in Proposition 7.2

Integrate by parts against the increasing weight r³J, first with the complex
primitive and then with its real exponential envelope. A power integral gives
the remaining lower bound.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ContDiff

private lemma airy_parts {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {u v du dv : ℝ → A} (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hdu : ContinuousOn du (Icc 0 1)) (hdv : ContinuousOn dv (Icc 0 1))
    (hu' : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (du r) r)
    (hv' : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt v (dv r) r)
    (hu0 : u 0 = 0) (hu1 : u 1 = 1) :
    (∫ r in Ioo (0 : ℝ) 1, u r * dv r) = v 1 - ∫ r in Ioo (0 : ℝ) 1, du r * v r := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := u) (v := v) (u' := du) (v' := dv) (a := 0) (b := 1)
    (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])
    (by simpa using hu') (by simpa using hv')
    (hdu.intervalIntegrable_of_Icc zero_le_one) (hdv.intervalIntegrable_of_Icc zero_le_one)
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    hu0, hu1, one_mul, zero_mul, sub_zero] using h

private lemma airy_envelope_integral {L l : ℝ} (hL : 0 < L)
    {J : ℝ → ℝ} (hj : ContinuousOn J (Icc 0 1))
    (hlow : ∀ r ∈ Icc (0 : ℝ) 1, r ^ (1 + |l|) ≤ J r) :
    1 / (5 + |l| + L / 3) ≤
      ∫ r in Ioo (0 : ℝ) 1, (r ^ 3 * J r) * Real.exp (-(L * (1-r)/3)) := by
  let p := 4 + |l| + L / 3
  have hp : 0 < p := by unfold p; positivity
  have hpow : (∫ r in Ioo (0 : ℝ) 1, r ^ p) = 1 / (5 + |l| + L / 3) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < p)), Real.one_rpow,
      Real.zero_rpow (by positivity : p + 1 ≠ 0), sub_zero,
      show p + 1 = 5 + |l| + L / 3 by unfold p; ring]
  have hE : Continuous (fun r : ℝ => Real.exp (-(L * (1-r)/3))) := by fun_prop
  rw [← hpow]
  refine setIntegral_mono_on
    ((Real.continuous_rpow_const hp.le).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((((continuousOn_id.pow 3).mul hj).mul hE.continuousOn).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) measurableSet_Ioo fun r hr => ?_
  have hexp : r ^ (L / 3) ≤ Real.exp (-(L * (1-r)/3)) := by
    rw [Real.rpow_def_of_pos hr.1, Real.exp_le_exp]
    calc
      _ ≤ (r - 1) * (L / 3) :=
        mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hr.1) (by positivity)
      _ = _ := by ring
  have hJ := hlow r (Ioo_subset_Icc_self hr)
  have hr0 := hr.1.le
  calc
    r ^ p = r ^ 3 * r ^ (1 + |l|) * r ^ (L / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr.1, ← Real.rpow_add hr.1]
      congr 1
      unfold p
      push_cast
      ring
    _ ≤ (r ^ 3 * J r) * Real.exp (-(L * (1-r)/3)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJ (by positivity)) hexp (by positivity)
        (mul_nonneg (by positivity) ((Real.rpow_nonneg hr0 _).trans hJ))

private lemma airy_weighted_moment {L : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 1)) (hmono : MonotoneOn u (Icc 0 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 1)
    {g w : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    (hder : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g (w r) r)
    (hdecay : ∀ r ∈ Icc (0 : ℝ) 1, ‖g r‖ ≤ ‖g 1‖ * Real.exp (-(L * (1-r)/3))) :
    ‖g 1‖ * (L / 3 * ∫ r in Ioo (0 : ℝ) 1, u r * Real.exp (-(L * (1-r)/3))) ≤
      ‖∫ r in Ioo (0 : ℝ) 1, (u r : ℂ) * w r‖ := by
  let du := derivWithin u (Icc 0 1)
  have hdu : ContinuousOn du (Icc 0 1) :=
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hu' (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt u (du r) r :=
    ((hu.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
  have hcomplex := airy_parts (u := fun r => (u r : ℂ)) (du := fun r => (du r : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hu.continuousOn) hg
    (Complex.continuous_ofReal.comp_continuousOn hdu) hw (fun r hr => (hu' r hr).ofReal_comp)
    hder (by simp [hu0]) (by simp [hu1])
  let E := fun r : ℝ => Real.exp (-(L * (1-r)/3))
  have hE : ContinuousOn E (Icc 0 1) := by unfold E; fun_prop
  have hE' (r : ℝ) (_hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt E (L / 3 * E r) r := by
    have hd := ((((hasDerivAt_id' r).const_sub 1).const_mul L).div_const 3).neg.exp
    exact hd.congr_deriv (by simp only [E, Pi.neg_apply]; ring)
  have hreal := airy_parts (dv := fun r => L / 3 * E r) hu.continuousOn hE hdu
    (continuousOn_const.mul hE) hu' hE' hu0 hu1
  simp_rw [← mul_left_comm (L / 3), integral_const_mul, show E 1 = 1 by simp [E]] at hreal
  have hbound : ‖∫ r in Ioo (0 : ℝ) 1, (du r : ℂ) * g r‖ ≤
      ‖g 1‖ * ∫ r in Ioo (0 : ℝ) 1, du r * E r := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((hdu.mul hE).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hd : 0 ≤ du r := hmono.derivWithin_nonneg
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd, mul_left_comm ‖g 1‖]
    exact mul_le_mul_of_nonneg_left (hdecay r (Ioo_subset_Icc_self hr)) hd
  rw [hcomplex, hreal, mul_sub, mul_one]
  exact (sub_le_sub_left hbound _).trans (norm_sub_norm_le _ _)

/-- The Airy profile has a nonvanishing harmonic moment, with an explicit lower bound. -/
theorem airy_profile_moment {L M l : ℝ} (hL : 0 < L) (hM : 0 < M)
    {J : ℝ → ℝ} (hJ : IsRadialStrongZero (fun r => (J r : ℂ))) (hJ1 : J 1 = 1)
    (hj : ContDiffOn ℝ 1 J (Icc 0 1)) (hmono : MonotoneOn J (Icc 0 1))
    (hlow : ∀ r ∈ Icc (0 : ℝ) 1, r ^ (1 + |l|) ≤ J r)
    {g w : ℝ → ℂ} (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    (hw : ContinuousOn w (Icc 0 1)) (hder : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g (w r) r)
    (hdecay : ∀ r ∈ Icc (0 : ℝ) 1, ‖g r‖ ≤ ‖g 1‖ * Real.exp (-(L * (1-r)/3)))
    (hmain : 1 ≤ M * L * ‖g 1‖) :
    1 ≤ (3 * M * (5 + |l| + L / 3)) *
      ‖∫ r in Ioo (0 : ℝ) 1, ((r * J r : ℝ) : ℂ) * (((r ^ 2 : ℝ) : ℂ) * w r)‖ := by
  let u := fun r : ℝ => r ^ 3 * J r
  have hu : ContDiffOn ℝ 1 u (Icc 0 1) := (contDiffOn_id.pow 3).mul hj
  have hJ0 : J 0 = 0 := Complex.ofReal_eq_zero.mp hJ.2.2.2.1
  have hmon : MonotoneOn u (Icc 0 1) := by
    intro x hx y hy hxy
    have hxJ : 0 ≤ J x := hJ0.ge.trans (hmono (left_mem_Icc.mpr zero_le_one) hx hx.1)
    exact mul_le_mul (pow_le_pow_left₀ hx.1 hxy 3) (hmono hx hy hxy) hxJ (pow_nonneg hy.1 _)
  have hwgt := airy_weighted_moment hu hmon (by simp [u]) (by simp [u, hJ1])
    hg.continuousOn hw hder hdecay
  have hpow := airy_envelope_integral hL hj.continuousOn hlow
  have heq : (∫ r in Ioo (0 : ℝ) 1, ((r * J r : ℝ) : ℂ) * (((r ^ 2 : ℝ) : ℂ) * w r)) =
      ∫ r in Ioo (0 : ℝ) 1, (u r : ℂ) * w r := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    unfold u
    push_cast
    ring
  rw [heq]
  have hpos : 0 < 5 + |l| + L / 3 := by positivity
  calc
    1 ≤ M * L * ‖g 1‖ := hmain
    _ = (3 * M * (5 + |l| + L / 3)) * (‖g 1‖ * (L / 3 * (1 / (5 + |l| + L / 3)))) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
        (norm_nonneg (g 1))).trans hwgt) (by positivity)

end PipePoiseuille
