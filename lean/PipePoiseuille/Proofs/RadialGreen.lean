-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ProfileBounds
public import PipePoiseuille.Proofs.PhysicalWall
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Green identity and the exact axisymmetric divergence estimate

The fundamental theorem of calculus is applied on the open radial
interval with continuous endpoint values. This avoids differentiating
the singular coefficients at the axis.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology

private lemma integral_flux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hg : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g r) r) (hi : IntegrableOn g (Ioo 0 1)) :
    (∫ r in Ioo (0 : ℝ) 1, g r) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf hg
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h0,h1,sub_zero] at h
  exact h

def radialProduct (f g : ℝ → ℂ) (r : ℝ) := f r * starRingEnd ℂ (g r) * (r : ℂ)

private lemma product_integrable {f g : ℝ → ℂ} (hf : IsRadialBoundedCont f)
    (hg : IsRadialBoundedCont g) :
    IntegrableOn (radialProduct f g) (Ioo 0 1) := by
  have hi := hf.integrableOn_norm_mul_norm_mul_r hg
  have hc : ContinuousOn (radialProduct f g) (Ioo 0 1) :=
    ((hf.1.mono Ioo_subset_Ioc_self).mul (hg.1.mono Ioo_subset_Ioc_self).star).mul
      Complex.continuous_ofReal.continuousOn
  refine Integrable.mono' hi (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  simp [radialProduct, Real.norm_eq_abs,abs_of_pos hr.1]

lemma radial_green (n : ℤ) (l : ℝ) {W Y A : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (hy : IsRadialBoundedCont Y) (ha : IsRadialBoundedCont A)
    (hq : IsRadialBoundedCont (fun r => W r / (r : ℂ))) (h1 : W 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, deltaHat n l W r = Y r + A r) :
    -(radInner Y W) = radInner (deriv W) (deriv W) +
      (((n : ℝ) ^ 2 : ℝ) : ℂ) * radInner (fun r => W r / (r : ℂ)) (fun r => W r / (r : ℂ)) +
      ((l ^ 2 : ℝ) : ℂ) * radInner W W + radInner A W := by
  let q := fun r : ℝ => W r / (r : ℂ)
  let b : ℂ := (((n : ℝ) ^ 2 : ℝ) : ℂ)
  let c : ℂ := ((l ^ 2 : ℝ) : ℂ)
  let F := fun r : ℝ => pressureFlux W r * starRingEnd ℂ (W r)
  let G := fun r => radialProduct (deriv W) (deriv W) r +
      b * radialProduct q q r + c * radialProduct W W r +
      radialProduct A W r + radialProduct Y W r
  have hb := hw.toBoundedCont
  have hd := continuousOn_toBoundedCont hw.2.1
  have hI := product_integrable hd hd
  have hJ := (product_integrable hq hq).const_mul b
  have hK := (product_integrable hb hb).const_mul c
  have hL := product_integrable ha hb
  have hM := product_integrable hy hb
  have hc : ContinuousOn F (Icc 0 1) := (Complex.continuous_ofReal.continuousOn.mul hw.2.1).mul hw.1.star
  have hG (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (G r) r := by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hh := (flux_differentiable hr hw.2.2.2.2).hasDerivAt.mul
      (hw.2.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt.star
    have hflux : deriv (pressureFlux W) r =
        (Y r + A r + (((n : ℝ) ^ 2 / r ^ 2 + l ^ 2 : ℝ) : ℂ) * W r) * (r : ℂ) := by
      have h := he r hr
      unfold deltaHat at h
      exact (div_eq_iff hr0).mp (sub_eq_iff_eq_add.mp h)
    refine hh.congr_deriv ?_
    rw [hflux]
    unfold G radialProduct pressureFlux q b c
    simp only [map_div₀,Complex.conj_ofReal, Complex.star_def]
    push_cast
    field_simp
    ring
  have hsum : (∫ r in Ioo (0 : ℝ) 1, G r) = 0 := integral_flux hc
    (by simp [F,pressureFlux]) (by simp [F,h1]) hG ((((hI.add hJ).add hK).add hL).add hM)
  unfold G at hsum
  erw [integral_add (((hI.add hJ).add hK).add hL) hM, integral_add ((hI.add hJ).add hK) hL,
    integral_add (hI.add hJ) hK, integral_add hI hJ, integral_const_mul, integral_const_mul] at hsum
  exact (eq_neg_of_add_eq_zero_left hsum).symm

lemma nonaxis_green {n : ℤ} (hn : n ≠ 0) (l : ℝ) {W Y : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (hy : IsRadialStrongZero Y)
    (hq : IsRadialBoundedCont (fun r => W r / (r : ℂ))) (h1 : W 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, deltaHat n l W r = Y r + (delta1Coeff n l r : ℂ) * deriv W r) :
    -(radInner Y W) = sesqA1 n l W W := by
  have hc : ContinuousOn (fun x => (delta1Coeff n l x : ℂ)) (Icc 0 1) := by
    have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    unfold delta1Coeff
    apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.div₀ (by fun_prop) (by fun_prop)
    intro x _
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn0) (by positivity)).ne'
  exact radial_green n l hw hy.toBoundedCont (continuousOn_toBoundedCont (hc.mul hw.2.1)) hq h1 he

lemma axis_green {l : ℝ} {W Ω : ℝ → ℂ} (hw : IsRadialStrongZero W)
    (ho : IsRadialStrongZero Ω) (hq : IsRadialBoundedCont (fun r => W r / (r : ℂ))) (h1 : W 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, deltaAxi l W r = Ω r) :
    normV1 1 l W ^ 2 ≤ -(radInner Ω W).re := by
  have hh := radial_green 1 l hw ho.toBoundedCont (A := fun _ => 0)
    (continuousOn_toBoundedCont continuousOn_const) hq h1 (fun r hr => by rw [add_zero]; exact he r hr)
  have h₀ : radInner (fun _ => 0) W = 0 := by simp [radInner]
  rw [h₀,add_zero] at hh
  have hreal := congrArg Complex.re hh
  simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, radInner_self_re] at hreal
  rw [hreal, normV1, Real.sq_sqrt (by positivity)]

private lemma divergence_point {R : ℝ → ℂ} {l r : ℝ} {Z : ℂ} (hr : 0 < r)
    (h : Complex.I * (l : ℂ) * Z = -radialDivergence R r) :
    l ^ 2 * (‖Z‖ ^ 2 * r) = ‖deriv R r‖ ^ 2 * r +
      ‖R r / (r : ℂ)‖ ^ 2 * r + 2 * inner ℝ (R r) (deriv R r) := by
  have hs := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow, sq_abs,
    norm_neg, radialDivergence] at hs
  have he : R r / (r : ℂ) = r⁻¹ • R r := by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  rw [← mul_assoc,hs,he,norm_add_sq_real,real_inner_smul_right,real_inner_comm]
  field_simp
  ring

theorem axis_divergence {l : ℝ} (hl : l ≠ 0) {R Z : ℝ → ℂ}
    (hr : IsRadialStrongZero R) (_hz : IsRadialBoundedCont Z)
    (hq : IsRadialBoundedCont (fun r => R r / (r : ℂ))) (h1 : R 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.I * (l : ℂ) * Z r = -radialDivergence R r) :
    radL2Norm Z ≤ |l|⁻¹ * normV1 1 l R := by
  have hI := integrableOn_norm_sq_mul_r hr.2.1
  have hJ := hq.integrableOn_norm_sq_mul_r
  have hK : IntegrableOn (fun r => 2 * inner ℝ (R r) (deriv R r)) (Ioo 0 1) :=
    (show ContinuousOn (fun r => 2 * inner ℝ (R r) (deriv R r)) (Icc (0 : ℝ) 1)
      from continuousOn_const.mul (hr.1.inner hr.2.1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hG : (∫ r in Ioo (0 : ℝ) 1, 2 * inner ℝ (R r) (deriv R r)) = 0 := by
    apply integral_flux (hr.1.norm.pow 2) (by simp [hr.2.2.2.1]) (by simp [h1]) _ hK
    intro r h
    simpa only [real_inner_comm] using! (hr.2.2.1 r (Ioo_subset_Icc_self h)).hasDerivAt.norm_sq
  have hs : l ^ 2 * radL2Norm Z ^ 2 = radL2Norm (deriv R) ^ 2 +
      radL2Norm (fun r => R r / (r : ℂ)) ^ 2 := by
    rw [radL2Norm_sq,radL2Norm_sq,radL2Norm_sq, ← integral_const_mul, ← integral_add hI hJ,
      ← add_zero (∫ r in Ioo (0 : ℝ) 1, ‖deriv R r‖ ^ 2 * r + ‖R r / (r : ℂ)‖ ^ 2 * r)]
    conv_rhs => rhs; rw [← hG]
    erw [← integral_add (hI.add hJ) hK]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r h => divergence_point h.1 (he r h))
  rw [← div_eq_inv_mul, le_div_iff₀ (abs_pos.mpr hl)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_abs, mul_comm,hs]
  simp only [Int.cast_one, one_pow, one_mul]
  exact le_add_of_nonneg_right (by positivity)

end PipePoiseuille
