-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeLine
public import PipePoiseuille.Proofs.ProfileBounds
public import PipePoiseuille.Proofs.RadialLinear

/-!
# Radial identities for a smooth solenoidal mode

The three components on the line are smooth functions of the signed radius.
One dimensional calculus gives the equation for the radial moment and the
divergence of the vector Laplacian. The reflected profiles are C¹ up to
both endpoints.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {R T Z φ ψ : ℝ → ℂ} {n : ℤ} {l r : ℝ}

lemma smooth_deriv (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2

lemma smooth_two (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.mp hφ 2

lemma smooth_has (hφ : ContDiff ℝ ∞ φ) (r : ℝ) : HasDerivAt φ (deriv φ r) r := (hφ.differentiable (by simp) r).hasDerivAt

lemma radius_has (r : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := by simpa using (hasDerivAt_id r).ofReal_comp

lemma radius_smooth : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff

lemma moment_smooth (hR : ContDiff ℝ ∞ R) : ContDiff ℝ ∞ (radialMoment R) := radius_smooth.mul hR

lemma moment_deriv (hR : ContDiff ℝ ∞ R) : deriv (radialMoment R) = fun t => R t + (t : ℂ) * deriv R t :=
  funext fun t => (((radius_has t).mul (smooth_has hR t)).congr_deriv (by ring)).deriv

lemma moment_deriv_two (hR : ContDiff ℝ ∞ R) (r : ℝ) : deriv (deriv (radialMoment R)) r = 2 * deriv R r + (r : ℂ) * deriv (deriv R) r := by
  rw [moment_deriv hR]
  exact (((smooth_has hR r).add ((radius_has r).mul (smooth_has (smooth_deriv hR) r))).congr_deriv (by ring)).deriv

/-- The scalar operator on the radial moment differs from the vector
Laplacian by twice the horizontal divergence. -/
lemma moment_lap (hR : ContDiff ℝ ∞ R) (T : ℝ → ℂ) (hr : r ≠ 0) :
    (r : ℂ) * lapRadial n l R T r - deltaHat n l (radialMoment R) r =
      -2 * (deriv R r + (R r + Complex.I * (n : ℂ) * T r) / (r : ℂ)) := by
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [lapRadial,deltaHat_formula hR _ _ hr,deltaHat_formula (moment_smooth hR) _ _ hr,moment_deriv_two hR,moment_deriv hR]
  unfold radialMoment
  field_simp
  ring

/-- Divergence of a mode after multiplication by the radius. -/
def flatDiv (n : ℤ) (l : ℝ) (R T Z : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) * deriv R r + R r + Complex.I * (n : ℂ) * T r + Complex.I * (l : ℂ) * (r : ℂ) * Z r

/-- The vector Laplacian of a solenoidal mode is solenoidal. -/
theorem lap_divergence (hR : ContDiff ℝ ∞ R) (hT : ContDiff ℝ ∞ T) (hZ : ContDiff ℝ ∞ Z)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, flatDiv n l R T Z t = 0) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Complex.I * (n : ℂ) * (deltaHat n l T r - (T r - 2 * Complex.I * (n : ℂ) * R r) / (r : ℂ) ^ 2) =
      -deriv (fun t : ℝ => (t : ℂ) * lapRadial n l R T t) r - Complex.I * (l : ℂ) * (r : ℂ) * deltaHat n l Z r := by
  have hr₀ : r ≠ 0 := hr.1.ne'
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  have hD (t : ℝ) : HasDerivAt (flatDiv n l R T Z) ((t : ℂ) * deriv (deriv R) t + 2 * deriv R t + Complex.I * (n : ℂ) * deriv T t +
      Complex.I * (l : ℂ) * (Z t + (t : ℂ) * deriv Z t)) t := by
    have h₁ := (((radius_has t).mul (smooth_has (smooth_deriv hR) t)).add (smooth_has hR t)).add ((smooth_has hT t).const_mul (Complex.I * (n : ℂ)))
    exact (h₁.add (((radius_has t).const_mul (Complex.I * (l : ℂ))).mul (smooth_has hZ t))).congr_deriv (by ring)
  have hD₂ (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) * deriv (deriv R) t + 2 * deriv R t + Complex.I * (n : ℂ) * deriv T t +
      Complex.I * (l : ℂ) * (Z t + (t : ℂ) * deriv Z t)) ((t : ℂ) * deriv (deriv (deriv R)) t + 3 * deriv (deriv R) t +
      Complex.I * (n : ℂ) * deriv (deriv T) t + Complex.I * (l : ℂ) * (2 * deriv Z t + (t : ℂ) * deriv (deriv Z) t)) t := by
    have h₁ := (((radius_has t).mul (smooth_has (smooth_deriv (smooth_deriv hR)) t)).add ((smooth_has (smooth_deriv hR) t).const_mul 2)).add
      ((smooth_has (smooth_deriv hT) t).const_mul (Complex.I * (n : ℂ)))
    exact (h₁.add (((smooth_has hZ t).add ((radius_has t).mul (smooth_has (smooth_deriv hZ) t))).const_mul (Complex.I * (l : ℂ)))).congr_deriv (by ring)
  have hz₁ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (t : ℂ) * deriv (deriv R) t + 2 * deriv R t + Complex.I * (n : ℂ) * deriv T t +
      Complex.I * (l : ℂ) * (Z t + (t : ℂ) * deriv Z t) = 0 := by
    have he : flatDiv n l R T Z =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using h x hx
    exact ((hD t).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t 0)
  have hz₂ : (r : ℂ) * deriv (deriv (deriv R)) r + 3 * deriv (deriv R) r +
      Complex.I * (n : ℂ) * deriv (deriv T) r + Complex.I * (l : ℂ) * (2 * deriv Z r + (r : ℂ) * deriv (deriv Z) r) = 0 := by
    have he : (fun t : ℝ => (t : ℂ) * deriv (deriv R) t + 2 * deriv R t + Complex.I * (n : ℂ) * deriv T t +
        Complex.I * (l : ℂ) * (Z t + (t : ℂ) * deriv Z t)) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using hz₁ x hx
    exact ((hD₂ r).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const r 0)
  have hU : deriv (fun t : ℝ => (t : ℂ) * lapRadial n l R T t) r = (r : ℂ) * deriv (deriv (deriv R)) r + 2 * deriv (deriv R) r -
      ((n : ℂ) ^ 2 / (r : ℂ) + (l : ℂ) ^ 2 * (r : ℂ)) * deriv R r - (-(n : ℂ) ^ 2 / (r : ℂ) ^ 2 + (l : ℂ) ^ 2) * R r -
      (deriv R r + 2 * Complex.I * (n : ℂ) * deriv T r) / (r : ℂ) + (R r + 2 * Complex.I * (n : ℂ) * T r) / (r : ℂ) ^ 2 := by
    have he : (fun t : ℝ => (t : ℂ) * lapRadial n l R T t) =ᶠ[𝓝 r] fun t => (t : ℂ) * deriv (deriv R) t + deriv R t -
        ((n : ℂ) ^ 2 * (t : ℂ)⁻¹ + (l : ℂ) ^ 2 * (t : ℂ)) * R t - (R t + 2 * Complex.I * (n : ℂ) * T t) * (t : ℂ)⁻¹ := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      rw [lapRadial,deltaHat_formula hR _ _ hx.1.ne']
      field_simp
    have hi : HasDerivAt (fun t : ℝ => (t : ℂ)⁻¹) (-1 / (r : ℂ) ^ 2) r := by simpa using (radius_has r).fun_inv hc
    have h₁ := ((radius_has r).mul (smooth_has (smooth_deriv (smooth_deriv hR)) r)).add (smooth_has (smooth_deriv hR) r)
    have h₂ := ((hi.const_mul ((n : ℂ) ^ 2)).add ((radius_has r).const_mul ((l : ℂ) ^ 2))).mul (smooth_has hR r)
    have h₃ := ((smooth_has hR r).add ((smooth_has hT r).const_mul (2 * Complex.I * (n : ℂ)))).mul hi
    rw [he.deriv_eq]
    refine (((h₁.sub h₂).sub h₃).congr_deriv ?_).deriv
    simp only [Pi.add_apply]
    field_simp
    ring
  have hz₀ := h r hr
  have hz₁' := hz₁ r hr
  unfold flatDiv at hz₀
  rw [hU,deltaHat_formula hT _ _ hr₀,deltaHat_formula hZ _ _ hr₀]
  field_simp
  linear_combination ((r : ℂ) ^ 2) * hz₂ - (r : ℂ) * hz₁' + (1 - (n : ℂ) ^ 2 - (l : ℂ) ^ 2 * (r : ℂ) ^ 2) * hz₀ +
    (2 * (n : ℂ) ^ 2 * R r) * Complex.I_sq

/-- A smooth function on the line that vanishes at the axis is a strong profile. -/
lemma strong_smooth (hφ : ContDiff ℝ ∞ φ) (h₀ : φ 0 = 0) : IsRadialStrongZero φ :=
  ⟨hφ.continuous.continuousOn,(smooth_deriv hφ).continuous.continuousOn,fun r _ => hφ.differentiable (by simp) r,h₀,
    (smooth_two hφ).contDiffOn⟩

lemma bounded_smooth (hφ : Continuous φ) : IsRadialBoundedCont φ := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hφ.norm.continuousOn
  exact ⟨hφ.continuousOn,M,fun r hr => hM (mem_image_of_mem _ (Ioo_subset_Icc_self hr))⟩

lemma bounded_congr (h : IsRadialBoundedCont φ) (he : ∀ r ∈ Ioc (0 : ℝ) 1, ψ r = φ r) : IsRadialBoundedCont ψ := by
  obtain ⟨hc,M,hM⟩ := h
  exact ⟨hc.congr he,M,fun r hr => (congrArg norm (he r (Ioo_subset_Ioc_self hr))).trans_le (hM r hr)⟩

/-- Division by the radius preserves boundedness when the profile vanishes on the axis. -/
lemma bounded_quotient (hφ : ContDiff ℝ ∞ φ) (h₀ : φ 0 = 0) : IsRadialBoundedCont (fun r => φ r / (r : ℂ)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image (smooth_deriv hφ).continuous.norm.continuousOn
  refine ⟨hφ.continuous.continuousOn.div Complex.continuous_ofReal.continuousOn fun r hr => Complex.ofReal_ne_zero.mpr hr.1.ne',M,fun r hr => ?_⟩
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := φ) (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => hM (mem_image_of_mem _ hx)) ⟨le_rfl,zero_le_one⟩ (Ioo_subset_Icc_self hr)
  rw [h₀,sub_zero,sub_zero,Real.norm_of_nonneg hr.1.le] at h
  rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.1.le,div_le_iff₀ hr.1]

lemma radialL2_smooth (hφ : Continuous φ) : RadialL2 φ := integrableOn_norm_sq_mul_r hφ.continuousOn

lemma radialL2_congr (h : RadialL2 φ) (he : ∀ r ∈ Ioo (0 : ℝ) 1, ψ r = φ r) : RadialL2 ψ :=
  h.congr_fun (fun r hr => by rw [he r hr]) measurableSet_Ioo

/-- The odd reflection of an odd smooth profile with zero wall value. -/
lemma reflect_strong (hφ : ContDiff ℝ ∞ φ) (hodd : ∀ r, φ (-r) = -φ r) (h₁ : φ 1 = 0)
    (he : ∀ r ∈ Ioc (0 : ℝ) 1, ψ r = φ r) (h₀ : ψ 0 = 0) : IsRadialStrongZero (reflectNoSlip ψ) := by
  have hz : φ 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linear_combination h / 2
  have hin (r : ℝ) (hr : r ∈ Ioc (-1 : ℝ) 1) : reflectNoSlip ψ r = φ r := by
    unfold reflectNoSlip
    rcases lt_trichotomy r 0 with h | rfl | h
    · rw [ite_eq_left h,he (-r) ⟨neg_pos.mpr h,by linarith only [hr.1]⟩,hodd,neg_neg]
    · simp [h₀,hz]
    · rw [ite_eq_right h.le.not_gt,ite_eq_right hr.2.not_gt,he r ⟨h,hr.2⟩]
  have hout (r : ℝ) (hr : r ∈ Ico (1 : ℝ) 2) : reflectNoSlip ψ r = -φ (2 - r) := by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h,hin 1 ⟨by norm_num,le_rfl⟩,show (2 : ℝ) - 1 = 1 by norm_num,h₁,neg_zero]
    · unfold reflectNoSlip
      rw [ite_eq_right (by linarith only [hr.1]),ite_eq_left h,he (2 - r) ⟨by linarith only [hr.2],by linarith only [h]⟩]
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasDerivAt (reflectNoSlip ψ) (deriv φ r) r := by
    rcases hr.2.eq_or_lt with rfl | h
    · have hl : HasDerivWithinAt (reflectNoSlip ψ) (deriv φ 1) (Iic 1) 1 := by
        refine (smooth_has hφ 1).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hin 1 ⟨by norm_num,le_rfl⟩)
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with x hx hy using hin x ⟨hy,hx⟩
      have hr : HasDerivWithinAt (reflectNoSlip ψ) (deriv φ 1) (Ici 1) 1 := by
        have h₂ : HasDerivAt (fun t : ℝ => -φ (2 - t)) (deriv φ 1) 1 := by
          have hs : HasDerivAt (fun t : ℝ => 2 - t) (-1) 1 := by simpa using (hasDerivAt_id (1 : ℝ)).const_sub 2
          have hh := smooth_has hφ (2 - 1)
          refine ((hh.scomp 1 hs).neg).congr_deriv ?_
          norm_num
        refine h₂.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hout 1 ⟨le_rfl,by norm_num⟩)
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with x hx hy using hout x ⟨hx,hy⟩
      have hu := hl.union hr
      rwa [Iic_union_Ici,hasDerivWithinAt_univ] at hu
    · refine (smooth_has hφ r).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith only [hr.1] : (-1 : ℝ) < r) h] with x hx using hin x ⟨hx.1,hx.2.le⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioc (-1 : ℝ) 1 := fun r hr => ⟨by linarith only [hr.1],hr.2⟩
  exact ⟨hφ.continuous.continuousOn.congr fun r hr => hin r (hsub hr),
    (smooth_deriv hφ).continuous.continuousOn.congr fun r hr => (hd r hr).deriv,fun r hr => (hd r hr).differentiableAt,
    (hin 0 ⟨by norm_num,zero_le_one⟩).trans hz,
    ((smooth_two hφ).contDiffOn).congr fun r hr => hin r (hsub (Ioo_subset_Icc_self hr))⟩

end PipePoiseuille
