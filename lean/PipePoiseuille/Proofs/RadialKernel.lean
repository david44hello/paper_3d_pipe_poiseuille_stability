-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Triviality of the homogeneous Dirichlet kernel

The flux pairing divided by n² + r² b² increases from zero to zero.
Its derivative is a sum of positive weights times squares. This applies
both to the drift operator (b = l) and to the plain radial Laplacian (b = 0).
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

lemma regular_zero_of_radL2 {φ : ℝ → ℂ} (hf : IsRadialStrongZero φ) (hz : radL2Norm φ = 0) :
    ∀ r ∈ Ioo (0 : ℝ) 1, φ r = 0 := by
  let g := fun r : ℝ => ‖φ r‖ ^ 2 * r
  have hc : ContinuousOn g (Icc 0 1) := (hf.1.norm.pow 2).mul continuousOn_id
  have hi : IntegrableOn g (Ioo 0 1) := (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using mul_nonneg (sq_nonneg _) ht.1.le
  have hi0 : ∫ r in Ioo (0 : ℝ) 1, g r = 0 :=
    (Real.sqrt_eq_zero (integral_nonneg_of_ae hn)).mp hz
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hi0
  intro r hr
  have h := Measure.eqOn_Ioo_of_ae_eq volume hae (hc.mono Ioo_subset_Icc_self) continuousOn_const hr
  have hsq : ‖φ r‖ ^ 2 = 0 := (mul_eq_zero.mp h).resolve_right hr.1.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private def wallFlux (n : ℤ) (b : ℝ) (φ : ℝ → ℂ) (r : ℝ) : ℝ :=
  ⟪φ r, r • deriv φ r⟫ / ((n : ℝ) ^ 2 + r ^ 2 * b ^ 2)

private lemma flux_derivative {n : ℤ} (hn : n ≠ 0) {l b : ℝ} {φ : ℝ → ℂ}
    (hf : IsRadialStrongZero φ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (he : deltaHat n l φ r = (delta1Coeff n b r : ℂ) * deriv φ r) :
    HasDerivAt (wallFlux n b φ)
      (r * (‖deriv φ r‖ ^ 2 + ((n : ℝ) ^ 2 / r ^ 2 + l ^ 2) * ‖φ r‖ ^ 2) /
        ((n : ℝ) ^ 2 + r ^ 2 * b ^ 2)) r := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hden : (n : ℝ) ^ 2 + r ^ 2 * b ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)) (by positivity))
  have hc : ContDiffOn ℝ 1 (deriv φ) (Ioo 0 1) := hf.2.2.2.2.deriv_of_isOpen isOpen_Ioo le_rfl
  have hdiff : DifferentiableAt ℝ (fun t : ℝ => t • deriv φ t) r :=
    differentiableAt_id.smul ((hc.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hr))
  have hflux : HasDerivAt (fun t : ℝ => t • deriv φ t)
      (r • (delta1Coeff n b r • deriv φ r + ((n : ℝ) ^ 2 / r ^ 2 + l ^ 2) • φ r)) r := by
    have hid : deriv (fun t : ℝ => t • deriv φ t) r =
        r • (delta1Coeff n b r • deriv φ r + ((n : ℝ) ^ 2 / r ^ 2 + l ^ 2) • φ r) := by
      simp only [Complex.real_smul]
      unfold deltaHat at he
      rw [sub_eq_iff_eq_add] at he
      exact (div_eq_iff hr0).mp he |>.trans (mul_comm _ _)
    rw [← hid]
    exact hdiff.hasDerivAt
  have hd : HasDerivAt (fun t : ℝ => (n : ℝ) ^ 2 + t ^ 2 * b ^ 2) (2 * r * b ^ 2) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      ((((hasDerivAt_id' r).pow 2).mul_const (b ^ 2)).const_add ((n : ℝ) ^ 2))
  have h := (HasDerivAt.inner ℝ (hf.2.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt hflux).div hd hden
  convert h using 1
  · rfl
  simp only [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, delta1Coeff]
  field_simp
  ring

lemma drift_kernel {n : ℤ} (hn : n ≠ 0) {l b : ℝ} {φ : ℝ → ℂ}
    (hf : IsRadialStrongZero φ) (hw : φ 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, deltaHat n l φ r = (delta1Coeff n b r : ℂ) * deriv φ r) :
    ∀ r ∈ Ioo (0 : ℝ) 1, φ r = 0 := by
  have hn2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
  have hden (t : ℝ) : 0 < (n : ℝ) ^ 2 + t ^ 2 * b ^ 2 := add_pos_of_pos_of_nonneg hn2 (by positivity)
  have hc : ContinuousOn (wallFlux n b φ) (Icc 0 1) :=
    (hf.1.inner (continuousOn_id.smul hf.2.1)).div (by fun_prop) (fun t _ => (hden t).ne')
  have hd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) := flux_derivative hn hf hr (he r hr)
  have hm : MonotoneOn (wallFlux n b φ) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hd r hr).deriv]
      exact div_nonneg (mul_nonneg hr.1.le (by positivity)) (hden r).le
  have hz (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : wallFlux n b φ r = 0 := by
    have hleft := hm (left_mem_Icc.mpr zero_le_one) hr hr.1
    have hright := hm hr (right_mem_Icc.mpr zero_le_one) hr.2
    rw [show wallFlux n b φ 0 = 0 by simp [wallFlux]] at hleft
    rw [show wallFlux n b φ 1 = 0 by simp [wallFlux, hw]] at hright
    exact le_antisymm hright hleft
  intro r hr
  have heq : wallFlux n b φ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using hz s (Ioo_subset_Icc_self hs)
  have h0 := heq.deriv_eq
  rw [(hd r hr).deriv, deriv_const] at h0
  by_contra hne
  have hp : 0 < (n : ℝ) ^ 2 / r ^ 2 + l ^ 2 :=
    add_pos_of_pos_of_nonneg (div_pos hn2 (sq_pos_of_pos hr.1)) (sq_nonneg _)
  exact (div_pos (mul_pos hr.1 (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hne))))) (hden r)).ne' h0

end PipePoiseuille
