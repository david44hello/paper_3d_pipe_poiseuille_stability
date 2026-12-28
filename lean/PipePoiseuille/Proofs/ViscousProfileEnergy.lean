-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialGreen
public import PipePoiseuille.Proofs.RadialLinear
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Appendix E.4. Estimates for the common profile

All integrals use the physical radial measure r dr. A polynomial cutoff
1 - r² controls the inner half and allows the exact profile commutator.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace ViscousProfile

open MeasureTheory Set Filter Topology

/-- The wall distance times a radial function. -/
def weighted (U : ℝ → ℂ) (r : ℝ) : ℂ := ((1 - r : ℝ) : ℂ) * U r

/-- The localized squared radial mass from (Ua-local). -/
def mass (U : ℝ → ℂ) (ρ : ℝ) : ℝ := ∫ r in (0 : ℝ)..ρ, ‖U r‖ ^ 2 * r

lemma mass_eq (U : ℝ → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    mass U ρ = ∫ r in Ioo (0 : ℝ) ρ, ‖U r‖ ^ 2 * r := by
  rw [mass, intervalIntegral.integral_of_le hρ, integral_Ioc_eq_integral_Ioo]

lemma weighted_cont {U : ℝ → ℂ} (hu : ContinuousOn U (Icc 0 1)) :
    ContinuousOn (weighted U) (Icc 0 1) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.sub continuousOn_id)).mul hu

private lemma ftc {F f : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hf : ContinuousOn f (Icc 0 1)) (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f r) r) :
    (∫ r in Ioo (0 : ℝ) 1, f r) = F 1 - F 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hf.integrableOn_Icc)
  rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h

lemma mass_cont {U : ℝ → ℂ} (hu : ContinuousOn U (Icc 0 1)) :
    ContinuousOn (mass U) (Icc 0 1) := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  apply intervalIntegral.continuousOn_primitive_interval
  rw [uIcc_of_le zero_le_one]
  exact ((hu.norm.pow 2).mul continuousOn_id).integrableOn_Icc

lemma mass_deriv {U : ℝ → ℂ} (hu : ContinuousOn U (Icc 0 1)) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (mass U) (‖U ρ‖ ^ 2 * ρ) ρ := by
  have hc : ContinuousOn (fun r => ‖U r‖ ^ 2 * r) (Icc 0 1) :=
    (hu.norm.pow 2).mul continuousOn_id
  have hi : IntervalIntegrable (fun r => ‖U r‖ ^ 2 * r) volume 0 ρ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1.le).mpr
      (hc.mono (Icc_subset_Icc_right hρ.2.le)).integrableOn_Icc
  exact intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo ρ hρ)
    (hc.continuousAt (Icc_mem_nhds hρ.1 hρ.2))

/-- Integration by parts against the cumulative mass, including the axis endpoint. -/
theorem weighted_sq {U : ℝ → ℂ} (hu : ContinuousOn U (Icc 0 1)) :
    radL2Norm (weighted U) ^ 2 = ∫ ρ in Ioo (0 : ℝ) 1, 2 * (1 - ρ) * mass U ρ := by
  let F := fun r => (1 - r)^2 * mass U r
  let f := fun r => ‖weighted U r‖ ^ 2 * r
  let g := fun r => 2 * (1 - r) * mass U r
  have hf : ContinuousOn f (Icc 0 1) := ((weighted_cont hu).norm.pow 2).mul continuousOn_id
  have hg : ContinuousOn g (Icc 0 1) := (by fun_prop : ContinuousOn (fun r : ℝ => 2*(1-r))
    (Icc 0 1)).mul (mass_cont hu)
  have hF : ContinuousOn F (Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).pow 2).mul (mass_cont hu)
  have hd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (f r - g r) r := by
    apply ((((hasDerivAt_id' r).const_sub 1).pow 2).mul (mass_deriv hu hr)).congr_deriv
    simp only [f,g,weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le),
      Pi.pow_apply,Nat.cast_ofNat]
    ring
  have hi := ftc hF (hf.sub hg) hd
  have hfi : IntegrableOn f (Ioo 0 1) := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hgi : IntegrableOn g (Ioo 0 1) := hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hfi hgi, show F 1 = 0 by simp [F], show F 0 = 0 by simp [F,mass],
    sub_zero] at hi
  rw [radL2Norm_sq]
  exact sub_eq_zero.mp hi

private lemma exp_integral {k : ℝ} (hk : 0 < k) :
    (∫ r in Ioo (0 : ℝ) 1, 2 * (1 - r) * Real.exp (-k * (1 - r))) ≤ 2 / k ^ 2 := by
  let F := fun r : ℝ => 2 / k ^ 2 * (1 + k * (1-r)) * Real.exp (-k * (1-r))
  have h := ftc (F := F) (f := fun r => 2*(1-r) * Real.exp (-k*(1-r)))
    (by unfold F; fun_prop) (by fun_prop) (by
      intro r _
      have hr := (hasDerivAt_id' r).const_sub 1
      apply ((((hr.const_mul k).const_add 1).const_mul (2/k^2)).mul
        (hr.const_mul (-k)).exp).congr_deriv
      field_simp
      ring)
  rw [h, show F 1 = 2 / k ^ 2 by simp [F]]
  exact sub_le_self _ (by unfold F; norm_num; positivity)

/-- The precise CWZ localized L² hypothesis (Ua-local) implies the wall moment bound. -/
theorem weighted_of_local {U : ℝ → ℂ} {A C c : ℝ} (hu : ContinuousOn U (Icc 0 1))
    (hA : 0 < A) (hC : 0 ≤ C) (hc : 0 < c)
    (hlocal : ∀ ρ ∈ Ioc (0 : ℝ) 1, mass U ρ ≤ C / A * Real.exp (-c * (1 - ρ) * A)) :
    radL2Norm (weighted U) ≤ Real.sqrt (2 * C / c ^ 2) * A ^ (-(3 / 2 : ℝ)) := by
  have hs : radL2Norm (weighted U) ^ 2 ≤ (2 * C / c ^ 2) * (A ^ 3)⁻¹ := by
    rw [weighted_sq hu]
    calc
      _ ≤ ∫ r in Ioo (0 : ℝ) 1, C / A * (2 * (1 - r) * Real.exp (-(c*A)*(1-r))) := by
        have hm := mass_cont hu
        refine setIntegral_mono_on
          ((show ContinuousOn (fun r : ℝ => 2 * (1-r) * mass U r) (Icc 0 1)
            by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          ((show ContinuousOn (fun r : ℝ => C / A * (2 * (1 - r) * Real.exp (-(c*A)*(1-r))))
            (Icc 0 1) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          measurableSet_Ioo fun r hr => ?_
        rw [show -(c*A)*(1-r) = -c*(1-r)*A by ring, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hlocal r (Ioo_subset_Ioc_self hr))
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.2.le))
      _ ≤ C / A * (2 / (c * A) ^ 2) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (exp_integral (mul_pos hc hA)) (by positivity)
      _ = _ := by field_simp
  have he : (A ^ (-(3 / 2 : ℝ))) ^ 2 = (A ^ 3)⁻¹ := by
    rw [← Real.rpow_mul_natCast hA.le]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), he]
  exact hs

/-! ### Hardy inequality with radial weight -/

private lemma slope_cont {W : ℝ → ℂ} (hw : IsRadialStrongZero W) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) : ContinuousOn (dslope W a) (Icc 0 1) := by
  intro r hr
  rcases eq_or_ne r a with rfl | h
  · exact (continuousAt_dslope_same.mpr (hw.2.2.1 _ ha)).continuousWithinAt
  · exact (continuousWithinAt_dslope_of_ne h).mpr (hw.1 _ hr)

private lemma wall_slope {W : ℝ → ℂ} (h1 : W 1 = 0) (r : ℝ) :
    W r = (r - 1) • dslope W 1 r := by rw [sub_smul_dslope, h1, sub_zero]

private lemma flux_deriv {W : ℝ → ℂ} (hw : IsRadialStrongZero W) (h1 : W 1 = 0)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => t * (1-t) * ‖dslope W 1 t‖ ^ 2)
      (‖dslope W 1 r‖^2 - 2*r * inner ℝ (dslope W 1 r) (deriv W r)) r := by
  have hf : (fun t : ℝ => t * (1-t) * ‖dslope W 1 t‖ ^ 2) =
      fun t => t / (1-t) * ‖W t‖^2 := by
    funext t
    rw [wall_slope h1 t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rcases eq_or_ne t 1 with rfl | ht
    · norm_num
    · have hh := sub_ne_zero.mpr ht.symm
      field_simp
      ring
  rw [hf]
  have hid := hasDerivAt_id' r
  apply ((hid.div (hid.const_sub 1) (sub_ne_zero.mpr hr.2.ne')).mul
    (hw.2.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt.norm_sq).congr_deriv
  rw [wall_slope h1 r, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  have hh := sub_ne_zero.mpr hr.2.ne'
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Radial Hardy at the wall. The sign in dslope is immaterial for its norm. -/
theorem hardy {W : ℝ → ℂ} (hw : IsRadialStrongZero W) (h1 : W 1 = 0) :
    radL2Norm (dslope W 1) ≤ 2 * radL2Norm (deriv W) := by
  let q := dslope W 1
  let g := fun r => ‖q r‖^2 - 2*r * inner ℝ (q r) (deriv W r)
  have hq : ContinuousOn q (Icc 0 1) := slope_cont hw (right_mem_Icc.mpr zero_le_one)
  have hg : ContinuousOn g (Icc 0 1) := (hq.norm.pow 2).sub
    ((continuousOn_const.mul continuousOn_id).mul (hq.inner hw.2.1))
  have hi : (∫ r in Ioo (0 : ℝ) 1, g r) = 0 := by
    rw [ftc ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
      (hq.norm.pow 2)) hg (flux_deriv hw h1)]
    norm_num
  have hqi := integrableOn_norm_sq_mul_r hq
  have hdi := (integrableOn_norm_sq_mul_r hw.2.1).const_mul (4 : ℝ)
  have hle : (∫ r in Ioo (0 : ℝ) 1, ‖q r‖^2*r - 4*(‖deriv W r‖^2*r)) ≤
      ∫ r in Ioo (0 : ℝ) 1, 2*g r := by
    refine setIntegral_mono_on (hqi.sub hdi)
      ((hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul 2)
      measurableSet_Ioo fun r hr => ?_
    have h : 4 * inner ℝ (q r) (deriv W r) ≤ ‖q r‖^2 + 4*‖deriv W r‖^2 := by
      nlinarith only [real_inner_le_norm (q r) (deriv W r), sq_nonneg (‖q r‖ - 2*‖deriv W r‖)]
    unfold g
    linarith only [mul_le_mul_of_nonneg_left h hr.1.le,
      mul_le_mul_of_nonneg_right hr.2.le (sq_nonneg ‖q r‖)]
  rw [integral_const_mul,hi,integral_sub hqi hdi,integral_const_mul,
    ← radL2Norm_sq, ← radL2Norm_sq] at hle
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (radL2Norm_nonneg _))
  change radL2Norm q ^ 2 ≤ _
  linarith only [hle]

theorem weighted_pairing {W U : ℝ → ℂ} (hw : IsRadialStrongZero W) (h1 : W 1 = 0)
    (hu : ContinuousOn U (Icc 0 1)) :
    ‖radInner U W‖ ≤ radL2Norm (weighted U) * (2 * radL2Norm (deriv W)) := by
  have he : radInner U W = -radInner (weighted U) (dslope W 1) := by
    unfold radInner
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    rw [wall_slope h1 r, Complex.real_smul, map_mul, Complex.conj_ofReal, weighted]
    push_cast
    ring
  have hq := slope_cont hw (right_mem_Icc.mpr zero_le_one)
  have hc := weighted_cont hu
  rw [he,norm_neg]
  exact (norm_radInner_le _ _ (integrableOn_norm_sq_mul_r hc)
    (integrableOn_norm_sq_mul_r hq) (integrableOn_norm_mul_norm_mul_r hc hq)).trans
    (mul_le_mul_of_nonneg_left (hardy hw h1) (radL2Norm_nonneg _))

/-! ### Testing the actual radial equation -/

private lemma div_radius {W : ℝ → ℂ} (hw : IsRadialStrongZero W) :
    IsRadialBoundedCont (fun r => W r / (r : ℂ)) := by
  have hs := continuousOn_toBoundedCont (slope_cont hw (left_mem_Icc.mpr zero_le_one))
  have he (r : ℝ) (hr : 0 < r) : W r / (r : ℂ) = dslope W 0 r := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hr.ne'), mul_comm, ← Complex.real_smul]
    simpa [hw.2.2.2.1] using (sub_smul_dslope W 0 r).symm
  obtain ⟨hc,M,hM⟩ := hs
  exact ⟨hc.congr (fun r hr => he r hr.1), M, fun r hr => by dsimp only; rw [he r hr.1]; exact hM r hr⟩

lemma coeff_cont {n : ℤ} (hn : n ≠ 0) (l : ℝ) :
    Continuous (fun r => (delta1Coeff n l r : ℂ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  unfold delta1Coeff
  exact Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop)
    (fun _ => (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn0) (by positivity)).ne'))

theorem energy_parts {n : ℤ} (hn : n ≠ 0) (l : ℝ) {W : ℝ → ℂ} (hw : IsRadialStrongZero W) :
    radL2Norm (deriv W) ≤ normV1 n l W ∧
    radL2Norm W ≤ normV1 n l W ∧
    |l| * radL2Norm W ≤ normV1 n l W ∧
    (|(n : ℝ)| + |l|) * radL2Norm W ≤ 2 * normV1 n l W := by
  let q := fun r : ℝ => W r / (r : ℂ)
  have hq := (div_radius hw).integrableOn_norm_sq_mul_r
  have hle : radL2Norm W ≤ radL2Norm q := by
    rw [← one_mul (radL2Norm q)]
    refine radL2Norm_le_mul_of_pointwise zero_le_one q W hq
      (integrableOn_norm_sq_mul_r hw.1) fun r hr => ?_
    rw [one_mul, show q r = W r / (r : ℂ) by rfl, norm_div,Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, le_div_iff₀ hr.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hr.2.le
  have he : normV1 n l W ^ 2 = radL2Norm (deriv W) ^ 2 +
      (n : ℝ) ^ 2 * radL2Norm q ^ 2 + l ^ 2 * radL2Norm W ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd := sq_nonneg (radL2Norm (deriv W))
  have hN := mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg (radL2Norm q))
  have hL := mul_nonneg (sq_nonneg l) (sq_nonneg (radL2Norm W))
  have hv := normV1_nonneg n l W
  have hna : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hnl : |(n : ℝ)| * radL2Norm W ≤ normV1 n l W := by
    refine (mul_le_mul_of_nonneg_left hle (abs_nonneg (n : ℝ))).trans (le_of_sq_le_sq ?_ hv)
    rw [mul_pow, sq_abs]; linarith only [he,hd,hL]
  have hll : |l| * radL2Norm W ≤ normV1 n l W := by
    apply le_of_sq_le_sq _ hv
    rw [mul_pow, sq_abs]; linarith only [he,hd,hN]
  exact ⟨le_of_sq_le_sq (by linarith only [he,hN,hL]) hv,
    (le_mul_of_one_le_left (radL2Norm_nonneg W) hna).trans hnl, hll,
    by linarith only [hnl,hll]⟩

theorem test {n : ℤ} (hn : n ≠ 0) {l : ℝ} {W U : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (h1 : W 1 = 0) (hu : ContinuousOn U (Icc 0 1))
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, delta1 n l W r = U r) :
    (1 / 2 : ℝ) * normV1 n l W ^ 2 ≤ ‖radInner U W‖ := by
  have hq := div_radius hw
  have hd := continuousOn_toBoundedCont hw.2.1
  have ha := continuousOn_toBoundedCont ((coeff_cont hn l).continuousOn.mul hw.2.1)
  have hb := hw.toBoundedCont
  have hV : InV1Int W := ⟨hd.integrableOn_norm_sq_mul_r, hq.integrableOn_norm_sq_mul_r,
    hb.integrableOn_norm_sq_mul_r⟩
  have hcross := ha.integrableOn_norm_mul_norm_mul_r hb
  have hco := (lemma_2_2_coercivity hn l hV hV (hd.integrableOn_norm_mul_norm_mul_r hd)
    (hq.integrableOn_norm_mul_norm_mul_r hq) (hb.integrableOn_norm_mul_norm_mul_r hb)
    hcross ha.integrableOn_norm_sq_mul_r hcross).2
  have hg : -radInner U W = sesqA1 n l W W :=
    radial_green n l hw (continuousOn_toBoundedCont hu) ha hq h1
      (fun r hr => sub_eq_iff_eq_add.mp (he r hr))
  rw [← hg] at hco
  exact (hco.trans (Complex.re_le_norm _)).trans_eq (norm_neg _)

/-- Testing with W and transferring the wall weight via Hardy. -/
theorem energy {n : ℤ} (hn : n ≠ 0) {l : ℝ} {W U : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (h1 : W 1 = 0) (hu : ContinuousOn U (Icc 0 1))
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, delta1 n l W r = U r) :
    normV1 n l W ≤ 4 * radL2Norm (weighted U) := by
  have h := (test hn hw h1 hu he).trans (weighted_pairing hw h1 hu)
  have h' := mul_le_mul_of_nonneg_left (energy_parts hn l hw).1
    (radL2Norm_nonneg (weighted U))
  by_cases h0 : 0 < normV1 n l W
  · exact le_of_mul_le_mul_right (by linarith only [h,h']) h0
  · exact (le_of_not_gt h0).trans (mul_nonneg (by norm_num) (radL2Norm_nonneg _))

/-- Unweighted elliptic estimate with a gain of one mode frequency. -/
theorem elliptic {n : ℤ} (hn : n ≠ 0) {l : ℝ} {W U : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (h1 : W 1 = 0) (hu : ContinuousOn U (Icc 0 1))
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, delta1 n l W r = U r) :
    (|(n : ℝ)| + |l|) * normV1 n l W ≤ 4 * radL2Norm U := by
  have hc := norm_radInner_le U W (integrableOn_norm_sq_mul_r hu) (integrableOn_norm_sq_mul_r hw.1)
    (integrableOn_norm_mul_norm_mul_r hu hw.1)
  have h := mul_le_mul_of_nonneg_left ((test hn hw h1 hu he).trans hc)
    (add_nonneg (abs_nonneg (n : ℝ)) (abs_nonneg l))
  have h' := mul_le_mul_of_nonneg_left (energy_parts hn l hw).2.2.2 (radL2Norm_nonneg U)
  rcases (normV1_nonneg n l W).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact mul_nonneg (by norm_num) (radL2Norm_nonneg _)
  · exact le_of_mul_le_mul_right (by linarith only [h,h']) h0

end ViscousProfile
end PipePoiseuille
