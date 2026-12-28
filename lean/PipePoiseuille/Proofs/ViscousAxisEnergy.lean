-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialGreen
public import PipePoiseuille.Proofs.RadialFactor

/-!
# Appendix E.1. Imaginary part of the artificial Dirichlet problem

The imaginary flux vanishes at both endpoints. Its derivative contains no
singular potential, so the argument only requires the project's radial L²
hypothesis on the forcing, even at the axis.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace ViscousAxis
open MeasureTheory Set

variable {l ν : ℝ} {lam : ℂ} {P Q G : ℝ → ℂ}

private lemma force_cont (hp : IsRadialStrongZero P) (he : MeridionalODE l ν lam P Q G) :
    ContinuousOn G (Ioo 0 1) := by
  have hd : ContDiffOn ℝ 1 (deriv P) (Ioo 0 1) := hp.2.2.2.2.deriv_of_isOpen isOpen_Ioo le_rfl
  have hflux : ContDiffOn ℝ 1 (pressureFlux P) (Ioo 0 1) :=
    Complex.ofRealCLM.contDiff.contDiffOn.mul hd
  have hf : ContinuousOn (deriv (pressureFlux P)) (Ioo 0 1) :=
    (hflux.deriv_of_isOpen isOpen_Ioo (m := 0) le_rfl).continuousOn
  have hc := hp.1.mono Ioo_subset_Icc_self
  have hv : ContinuousOn (fun r : ℝ => (((1 : ℤ) : ℝ) ^ 2 / r ^ 2 + l ^ 2)) (Ioo 0 1) :=
    (continuousOn_const.div₀ (continuousOn_id.pow 2) (fun r hr => pow_ne_zero _ hr.1.ne')).add
      continuousOn_const
  have hΔ : ContinuousOn (deltaAxi l P) (Ioo 0 1) :=
    (hf.div₀ Complex.continuous_ofReal.continuousOn
      (fun r hr => Complex.ofReal_ne_zero.mpr hr.1.ne')).sub
      ((Complex.continuous_ofReal.comp_continuousOn hv).mul hc)
  have ha : ContinuousOn (fun r : ℝ => Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)))
      (Ioo 0 1) := by fun_prop
  exact ((hΔ.const_mul (-(ν : ℂ))).add (ha.mul hc)).congr fun r hr => (he r hr).1.symm

private lemma pairing_integrable (hp : IsRadialStrongZero P)
    (hc : ContinuousOn G (Ioo 0 1)) (hg : RadialL2 G) :
    IntegrableOn (fun r => ‖G r‖ * ‖P r‖ * r) (Ioo 0 1) ∧
    IntegrableOn (radialProduct G P) (Ioo 0 1) := by
  have hpc := hp.1.mono Ioo_subset_Icc_self
  have hcross : IntegrableOn (fun r => ‖G r‖ * ‖P r‖ * r) (Ioo 0 1) := by
    have hm : AEStronglyMeasurable (fun r => ‖G r‖ * ‖P r‖ * r) (volume.restrict (Ioo 0 1)) :=
      ((hc.norm.mul hpc.norm).mul continuousOn_id).aestronglyMeasurable measurableSet_Ioo
    unfold RadialL2 at hg
    refine Integrable.mono' (hg.add (integrableOn_norm_sq_mul_r hp.1)) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hr.1.le)]
    change ‖G r‖ * ‖P r‖ * r ≤ ‖G r‖ ^ 2 * r + ‖P r‖ ^ 2 * r
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖G r‖ - ‖P r‖)]) hr.1.le
  have hm : ContinuousOn (radialProduct G P) (Ioo 0 1) :=
    (hc.mul hpc.star).mul Complex.continuous_ofReal.continuousOn
  refine ⟨hcross, Integrable.mono' hcross (hm.aestronglyMeasurable measurableSet_Ioo) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  simp [radialProduct, Real.norm_eq_abs, abs_of_pos hr.1]

private def flux (ν : ℝ) (P : ℝ → ℂ) (r : ℝ) : ℝ :=
  ((ν : ℂ) * (pressureFlux P r * starRingEnd ℂ (P r))).im

private lemma flux_deriv (hp : IsRadialStrongZero P) (he : MeridionalODE l ν lam P Q G)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (flux ν P) (l * (lam.re - r ^ 2) * (‖P r‖ ^ 2 * r) -
      (radialProduct G P r).im) r := by
  have hh := ((flux_differentiable hr hp.2.2.2.2).hasDerivAt.mul
    (hp.2.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt.star).const_mul (ν : ℂ)
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hh).congr_deriv ?_
  let V := (((1 : ℤ) : ℝ) ^ 2 / r ^ 2 + l ^ 2)
  have hflux : (ν : ℂ) * deriv (pressureFlux P) r =
      ((Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) + (ν : ℂ) * V) * P r - G r) *
        (r : ℂ) := by
    rw [← (he r hr).1]
    have hr0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    unfold deltaAxi deltaHat pressureFlux V
    field_simp
    ring
  have hcalc : (ν : ℂ) * (deriv (pressureFlux P) r * starRingEnd ℂ (P r) +
      pressureFlux P r * starRingEnd ℂ (deriv P r)) =
      (Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) + (ν : ℂ) * V) *
        ((‖P r‖ ^ 2 * r : ℝ) : ℂ) + (ν : ℂ) * ((‖deriv P r‖ ^ 2 * r : ℝ) : ℂ) -
        radialProduct G P r := by
    rw [mul_add, ← mul_assoc, hflux]
    simp only [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold pressureFlux radialProduct
    ring
  simp only [Complex.imCLM_apply, Complex.star_def, hcalc, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
    Complex.mul_re, Complex.sub_re, zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero]

/-- The exact weighted imaginary-part identity for the artificial vorticity. -/
theorem imaginary_identity (hp : IsRadialStrongZero P) (h1 : P 1 = 0) (hg : RadialL2 G)
    (he : MeridionalODE l ν lam P Q G) :
    (∫ r in Ioo (0 : ℝ) 1, l * (lam.re - r ^ 2) * (‖P r‖ ^ 2 * r)) = (radInner G P).im := by
  have hc : ContinuousOn (flux ν P) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn
      (((Complex.continuous_ofReal.continuousOn.mul hp.2.1).mul hp.1.star).const_mul (ν : ℂ))
  have hz : flux ν P 0 = 0 := by simp [flux, pressureFlux]
  have hw : flux ν P 1 = 0 := by simp [flux,h1]
  have ha : ContinuousOn (fun r => l * (lam.re - r ^ 2) * (‖P r‖ ^ 2 * r)) (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).mul
      ((hp.1.norm.pow 2).mul continuousOn_id)
  have hi : IntegrableOn (fun r => l * (lam.re - r ^ 2) * (‖P r‖ ^ 2 * r)) (Ioo 0 1) :=
    ha.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj := (pairing_integrable hp (force_cont hp he) hg).2
  have hk : IntegrableOn (fun r => (radialProduct G P r).im) (Ioo 0 1) :=
    Complex.imCLM.integrable_comp hj
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc (flux_deriv hp he)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hi.sub hk))
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hw, hz, sub_zero,
    integral_sub hi hk] at ht
  exact (sub_eq_zero.mp ht).trans (Complex.imCLM.integral_comp_comm hj)

/-- The signed frequency drops out of the imaginary-part estimate. This form
is useful also in the transition region, without dividing by a spectral gap. -/
theorem spectral_gap (hp : IsRadialStrongZero P) (h1 : P 1 = 0) (hg : RadialL2 G)
    (he : MeridionalODE l ν lam P Q G) (him : |lam.im| ≤ 1) :
    |l| * (‖lam‖ - 2) * radL2Norm P ≤ radL2Norm G := by
  let m := fun r : ℝ => ‖P r‖ ^ 2 * r
  have hmc : ContinuousOn m (Icc 0 1) := (hp.1.norm.pow 2).mul continuousOn_id
  have hi : IntegrableOn m (Ioo 0 1) := integrableOn_norm_sq_mul_r hp.1
  have hj : IntegrableOn (fun r => r ^ 2 * m r) (Ioo 0 1) :=
    ((continuousOn_id.pow 2).mul hmc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let b := ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * m r
  have hb : 0 ≤ b := setIntegral_nonneg measurableSet_Ioo fun r hr =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hr.1.le)
  have hb' : b ≤ radL2Norm P ^ 2 := by
    rw [radL2Norm_sq]
    refine setIntegral_mono_on hj hi measurableSet_Ioo fun r hr => ?_
    exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hr.1.le)
      (pow_le_one₀ hr.1.le hr.2.le)
  have hid : l * lam.re * radL2Norm P ^ 2 = (radInner G P).im + l * b := by
    rw [← imaginary_identity hp h1 hg he, radL2Norm_sq, ← integral_const_mul,
      show l * b = ∫ r in Ioo (0 : ℝ) 1, l * (r ^ 2 * m r) from (integral_const_mul _ _).symm]
    have hc : IntegrableOn (fun r => l * (lam.re - r ^ 2) * m r) (Ioo 0 1) :=
      ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).mul
        hmc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← integral_add hc (hj.const_mul l)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    unfold m
    ring
  have hcs := norm_radInner_le G P hg hi (pairing_integrable hp (force_cont hp he) hg).1
  have hgap : |l| * |lam.re| * radL2Norm P ^ 2 ≤
      radL2Norm G * radL2Norm P + |l| * radL2Norm P ^ 2 := by
    have h := (congrArg abs hid).le.trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (radL2Norm P)), abs_mul, abs_of_nonneg hb] at h
    exact h.trans (add_le_add ((Complex.abs_im_le_norm _).trans hcs)
      (mul_le_mul_of_nonneg_left hb' (abs_nonneg _)))
  have hlm : ‖lam‖ - 2 ≤ |lam.re| - 1 := by
    linarith only [Complex.norm_le_abs_re_add_abs_im lam, him]
  rcases (radL2Norm_nonneg P).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact radL2Norm_nonneg _
  apply le_of_mul_le_mul_right _ h0
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlm (abs_nonneg l))
    (sq_nonneg (radL2Norm P))
  linarith only [h,hgap]

end ViscousAxis
end PipePoiseuille
