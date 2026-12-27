-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HarmonicTest
public import PipePoiseuille.Proofs.AirySplit
public import PipePoiseuille.Proofs.RadialCorrector

/-!
# Frozen wall residual and harmonic moment error
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set

/-- Restoring the radial coefficient gives the residual `-i l (1 - r²) a`. -/
theorem frozen_residual {l ν D : ℝ} {lam : ℂ} {a : ℝ → ℂ}
    (hl : l ≠ 0) (ha : IsRadialStrongZero a)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, -(ν : ℂ) * deltaAxi l a r +
        Complex.I * (l : ℂ) * (lam - 1) * a r = 0)
    (h : radL2Norm (fun r => (1 - (r : ℂ)^2) * a r) ≤ D * (wallScale 1 l ν lam) ^ (-(3 / 2 : ℝ))) :
    ∃ F, RadialL2 F ∧ (∀ r ∈ Ioo (0 : ℝ) 1, (ν : ℂ) * deltaAxi l a r -
      Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * a r = F r) ∧
      radL2Norm F ≤ D * (|l| * (wallScale 1 l ν lam) ^ (-(3 / 2 : ℝ))) := by
  let g := fun r : ℝ => (1 - (r : ℂ)^2) * a r
  let F := fun r => -Complex.I * (l : ℂ) * g r
  have hg : ContinuousOn g (Icc 0 1) :=
    (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.pow 2)).mul ha.1
  have hF : RadialL2 F := integrableOn_norm_sq_mul_r (continuousOn_const.mul hg)
  refine ⟨F, hF, ?_, ?_⟩
  · intro r hr
    unfold F g
    rw [Complex.ofReal_pow]
    linear_combination -he r hr
  · have hl' := (abs_pos.mpr hl).le
    have hmul : radL2Norm F ≤ |l| * radL2Norm g := by
      refine radL2Norm_le_mul_of_pointwise hl' g F (integrableOn_norm_sq_mul_r hg) hF ?_
      intro r _
      simp [F, Real.norm_eq_abs]
    rw [mul_left_comm D]
    exact hmul.trans (mul_le_mul_of_nonneg_left h hl')

/-- The harmonic moment changes by at most the weighted L¹ error of the profiles. -/
theorem wall_moment_error {J : ℝ → ℝ} (hJ : ContinuousOn J (Icc 0 1))
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ J r ∧ J r ≤ r)
    {Ω a : ℝ → ℂ} (hΩ : IsRadialStrongZero Ω) (ha : IsRadialStrongZero a) :
    ‖∫ r in Ioo (0 : ℝ) 1, ((r * J r : ℝ) : ℂ) * a r‖ ≤
    ‖∫ r in Ioo (0 : ℝ) 1, ((r * J r : ℝ) : ℂ) * Ω r‖ +
      ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖subtractProfile Ω a 1 r‖ := by
  have hw : ContinuousOn (fun r => ((r * J r : ℝ) : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul hJ)
  have hi {f : ℝ → ℂ} (hf : IsRadialStrongZero f) :
      IntegrableOn (fun r => ((r * J r : ℝ) : ℂ) * f r) (Ioo 0 1) :=
    (hw.mul hf.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hd := (regular_subtractProfile hΩ ha 1).1
  rw [← sub_le_iff_le_add']
  refine (norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev, ← integral_sub (hi hΩ) (hi ha)]
  refine norm_integral_le_of_norm_le
    (((continuousOn_id.pow 2).mul hd.norm).integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  obtain ⟨h0, hle⟩ := hb r (Ioo_subset_Icc_self hr)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr.1.le h0),
    subtractProfile, one_mul, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hr.1.le) (norm_nonneg _)

end PipePoiseuille
