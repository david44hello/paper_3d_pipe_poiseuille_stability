-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ViscousProfileEnergy
public import PipePoiseuille.Proofs.AuxiliaryBoundary

/-!
# Localizing the CWZ auxiliary estimate on subdisks

After a change of radius the elliptic primitive need not vanish at the
new wall. Subtract the regular homogeneous solution with its trace before
applying the original CWZ estimate at the scaled parameters.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace ViscousProfile

open MeasureTheory Set Filter Topology

private lemma harmonic {n : ℤ} (hn : n ≠ 0) (l : ℝ) :
    ∃ J, IsRadialStrongZero J ∧ J 1 = 1 ∧ ∀ r ∈ Ioo (0 : ℝ) 1, delta1 n l J r = 0 := by
  have h (u : Fin 2 → ℝ → ℂ) (hu : RadialSystem n l 0 (auxQ hn l) u)
      (i : Fin 2) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      deltaHat n l (u i) r = (delta1Coeff n l r : ℂ) * deriv (u i) r := by
    let t : Radius := ⟨r,Ioo_subset_Icc_self hr⟩
    have he := hu.2 t hr i
    simp only [auxQ,ContinuousMap.coe_mk, ContinuousMap.zero_apply, zero_apply,
      Pi.zero_apply,zero_add,smul_apply,ContinuousLinearMap.id_apply,Pi.smul_apply,smul_eq_mul] at he
    rw [← mul_assoc,drift_coeff] at he
    exact he
  obtain ⟨u,hu,hb⟩ := radial_boundary_value hn l 0 (auxQ hn l)
    (fun u hu hw i => drift_kernel hn (hu.1 i) (hw i) (h u hu i)) (fun _ => 1)
  exact ⟨u 0, hu.1 0, hb 0, fun r hr => sub_eq_zero.mpr (h u hu 0 r hr)⟩

private def dilate (ρ : ℝ) (b : ℂ) (f : ℝ → ℂ) (r : ℝ) := b * f (ρ * r)

private lemma dilate_closed {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    MapsTo (fun r => ρ * r) (Icc (0 : ℝ) 1) (Icc 0 1) :=
  fun _ hr => ⟨mul_nonneg hρ.1.le hr.1, (mul_le_of_le_one_right hρ.1.le hr.2).trans hρ.2⟩

private lemma dilate_open {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    MapsTo (fun r => ρ * r) (Ioo (0 : ℝ) 1) (Ioo 0 1) :=
  fun _ hr => ⟨mul_pos hρ.1 hr.1, (mul_lt_of_lt_one_right hρ.1 hr.2).trans_le hρ.2⟩

private lemma dilate_deriv {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (b : ℂ) {f : ℝ → ℂ}
    (hf : IsRadialStrongZero f) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (dilate ρ b f) (b * ((ρ : ℂ) * deriv f (ρ*r))) r := by
  have hd : HasDerivAt (fun r => ρ*r) ρ r := by simpa using (hasDerivAt_id' r).const_mul ρ
  simpa only [Complex.real_smul] using!
    (((hf.2.2.1 _ (dilate_closed hρ hr)).hasDerivAt.scomp r hd).const_mul b)

private lemma dilate_strong {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (b : ℂ) {f : ℝ → ℂ}
    (hf : IsRadialStrongZero f) : IsRadialStrongZero (dilate ρ b f) := by
  have hc : Continuous (fun r : ℝ => ρ*r) := by fun_prop
  refine ⟨continuousOn_const.mul (hf.1.comp hc.continuousOn (dilate_closed hρ)), ?_,
    fun _ hr => (dilate_deriv hρ b hf hr).differentiableAt, by simp [dilate,hf.2.2.2.1],
    contDiffOn_const.mul (hf.2.2.2.2.comp (by fun_prop) (dilate_open hρ))⟩
  have h : ContinuousOn (fun r => b * ((ρ : ℂ) * deriv f (ρ*r))) (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_const.mul (hf.2.1.comp hc.continuousOn (dilate_closed hρ)))
  exact h.congr fun _ hr => (dilate_deriv hρ b hf hr).deriv

private lemma dilate_delta {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (b : ℂ) {f : ℝ → ℂ}
    (hf : IsRadialStrongZero f) (n : ℤ) (l : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    delta1 n (l*ρ) (dilate ρ b f) r = b * (ρ : ℂ)^2 * delta1 n l f (ρ*r) := by
  have he : pressureFlux (dilate ρ b f) =ᶠ[𝓝 r] fun s => b * pressureFlux f (ρ*s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    rw [pressureFlux, (dilate_deriv hρ b hf (Ioo_subset_Icc_self hs)).deriv,pressureFlux]
    push_cast
    ring
  have hd : HasDerivAt (fun r => ρ*r) ρ r := by simpa using (hasDerivAt_id' r).const_mul ρ
  have hp := (((flux_differentiable (dilate_open hρ hr) hf.2.2.2.2).hasDerivAt.scomp r hd).const_mul b).deriv
  have hc : delta1Coeff n (l*ρ) r = ρ * delta1Coeff n l (ρ*r) := by
    unfold delta1Coeff
    rw [← mul_div_assoc,show r ^ 2 * (l * ρ) ^ 2 = (ρ*r)^2*l^2 by ring]
    ring
  have hr0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hρ0 := Complex.ofReal_ne_zero.mpr hρ.1.ne'
  unfold delta1 deltaHat
  erw [he.deriv_eq, hp, (dilate_deriv hρ b hf (Ioo_subset_Icc_self hr)).deriv, hc]
  unfold pressureFlux
  simp only [dilate, Complex.real_smul]
  push_cast
  field_simp

private lemma dilate_mass (ρ : ℝ) (b : ℂ) (U : ℝ → ℂ) :
    ρ ^ 2 * radL2Norm (dilate ρ b U)^2 = ‖b‖^2 * mass U ρ := by
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun r : ℝ => ‖U r‖^2 * r) ρ
  rw [mul_zero,mul_one,smul_eq_mul] at hs
  rw [radL2Norm_sq, ← mass_eq _ zero_le_one, mass, mass, ← hs,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [dilate,norm_mul]
  ring

/-- The two equations for the auxiliary pair at the physical frequencies. -/
def auxiliary (n : ℤ) (l ν : ℝ) (lam : ℂ) (U W : ℝ → ℂ) : Prop :=
  ∀ r ∈ Ioo (0 : ℝ) 1,
    -(ν : ℂ) * delta1 n l U r + Complex.I * (l : ℂ) * (lam - ((r^2 : ℝ) : ℂ)) * U r = 0 ∧
    delta1 n l W r = U r

private lemma subdisk {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (b : ℂ) {n : ℤ} (hn : n ≠ 0)
    {l ν : ℝ} {lam : ℂ} {U W : ℝ → ℂ} (hu : IsRadialStrongZero U) (hw : IsRadialStrongZero W)
    (he : auxiliary n l ν lam U W) :
    ∃ V, IsRadialStrongZero V ∧ V 1 = 0 ∧
      auxiliary n (l*ρ) (ν / ρ^3) (lam / (ρ : ℂ)^2) (dilate ρ b U) V := by
  obtain ⟨J,hJ,hJ1,hJe⟩ := harmonic hn (l*ρ)
  let d := b / (ρ : ℂ)^2
  let X := dilate ρ d W
  have hX := dilate_strong hρ d hw
  refine ⟨subtractProfile X J (X 1), regular_subtractProfile hX hJ _, by simp [subtractProfile,hJ1], ?_⟩
  intro r hr
  obtain ⟨hU,hW⟩ := he _ (dilate_open hρ hr)
  have hρ0 := Complex.ofReal_ne_zero.mpr hρ.1.ne'
  constructor
  · rw [dilate_delta hρ b hu n l hr,dilate]
    push_cast at hU ⊢
    calc
      _ = b / (ρ : ℂ) * (-(ν : ℂ) * delta1 n l U (ρ*r) +
          Complex.I * (l : ℂ) * (lam - ((ρ : ℂ) * (r : ℂ))^2) * U (ρ*r)) := by
            field_simp
      _ = 0 := by rw [hU,mul_zero]
  · rw [delta1_subtractProfile hX hJ _ _ _ hr, hJe r hr, dilate_delta hρ d hw n l hr, hW]
    unfold d dilate
    field_simp
    ring

private lemma scaled_small {ρ l ν k : ℝ} (hρ : ρ ∈ Icc (7/8 : ℝ) 1) (hk : 0 < k) (hν : 0 < ν)
    (hv : 2 * ν ≤ k * min |l| 1) : ν / ρ ^ 3 < k * min |l*ρ| 1 := by
  have hp : 0 < ρ := by linarith [hρ.1]
  have h4 : 1/2 < ρ ^ 4 := by
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) hρ.1 4)
    norm_num
  have hmin : min |l| 1 * ρ ≤ min |l*ρ| 1 := by
    rw [abs_mul,abs_of_pos hp]
    exact le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le)
      ((mul_le_of_le_one_left hp.le (min_le_right _ _)).trans hρ.2)
  rw [div_lt_iff₀ (by positivity)]
  calc ν ≤ k * min |l| 1 * (1/2) := by linarith only [hv]
    _ < k * min |l| 1 * ρ ^ 4 := mul_lt_mul_of_pos_left h4 (by linarith only [hv,hν])
    _ = k * (min |l| 1 * ρ) * ρ^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hk.le) (by positivity)

private lemma scaled_spectral {ρ l ν k : ℝ} {lam : ℂ} {n : ℤ} (hρ : 0 < ρ)
    (hs : l * lam.im ≤ k * |ν * (n : ℝ) * l| ^ (1 / 2 : ℝ)) :
    l * ρ * (lam / (ρ : ℂ)^2).im ≤
      k * |ν / ρ ^ 3 * (n : ℝ) * (l * ρ)| ^ (1 / 2 : ℝ) := by
  have h1 : l * ρ * (lam / (ρ : ℂ)^2).im = l * lam.im / ρ := by
    rw [← Complex.ofReal_pow,Complex.div_ofReal_im]
    field_simp
  have h2 : ν / ρ ^ 3 * (n : ℝ) * (l * ρ) = ν * (n : ℝ) * l / ρ^2 := by field_simp
  rw [h1,h2,abs_div,abs_of_pos (by positivity : 0 < ρ^2),
    Real.div_rpow (abs_nonneg _) (by positivity), ← Real.sqrt_eq_rpow (ρ^2),
    Real.sqrt_sq hρ.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs hρ.le

lemma scale_pos {n : ℤ} (hn : n ≠ 0) (l ν : ℝ) (lam : ℂ) : 0 < cwzA n l ν lam 1 := by
  unfold cwzA
  rw [div_one]
  exact add_pos_of_nonneg_of_pos (by positivity) (abs_pos.mpr (Int.cast_ne_zero.mpr hn))

/-- The normalized global CWZ inequality, squared for unit
or zero boundary value. -/
private lemma cwz_sq (cwz : CWZ2023Inputs) {n : ℤ} (hn : n ≠ 0)
    {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hν : 0 < ν)
    (hv : ν < min cwz.c4' cwz.c5 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c3 (min cwz.c4 cwz.c5) * |ν * (n : ℝ) * l| ^ (1 / 2 : ℝ))
    {U W : ℝ → ℂ} (hu : IsRadialStrongZero U) (hw : IsRadialStrongZero W)
    (he : auxiliary n l ν lam U W) (hW : W 1 = 0) (hU : U 1 = 0 ∨ U 1 = 1) :
    cwzA n l ν lam 1 * radL2Norm U ^ 2 ≤ cwz.C_cwz ^ 2 * ‖U 1‖^2 := by
  have h := cwz.prop_5_1_5_2_5_6 n l ν lam U W hn hl hν hv hs hu hw he hW
  rcases hU with h0|h1
  · simp [h.1 h0,h0]
  have hp := scale_pos hn l ν lam
  have h2 := pow_le_pow_left₀ (radL2Norm_nonneg U) (h.2 h1).2 2
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le] at h2
  rw [show -(1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h2
  rw [h1,norm_one,one_pow,mul_one,mul_comm,← le_div_iff₀ hp,div_eq_mul_inv]
  exact h2

/-- Squared L² bound on a subdisk, with no normalization of its outer trace required. -/
theorem subdisk_mass (cwz : CWZ2023Inputs) {n : ℤ} (hn : n ≠ 0)
    {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hν : 0 < ν)
    (hv : 2 * ν ≤ min cwz.c4' cwz.c5 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c3 (min cwz.c4 cwz.c5) * |ν * (n : ℝ) * l| ^ (1 / 2 : ℝ))
    {U W : ℝ → ℂ} (hu : IsRadialStrongZero U) (hw : IsRadialStrongZero W)
    (he : auxiliary n l ν lam U W) {ρ : ℝ} (hρ : ρ ∈ Icc (7/8 : ℝ) 1) :
    cwzA n (l*ρ) (ν / ρ^3) (lam / (ρ : ℂ)^2) 1 * mass U ρ ≤
      cwz.C_cwz^2 * (‖U ρ‖^2 * ρ) := by
  have hp : 0 < ρ := by linarith [hρ.1]
  have hr : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hp,hρ.2⟩
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℂ, b ≠ 0 ∧ (b * U ρ = 0 ∨ b * U ρ = 1) := by
    by_cases hz : U ρ = 0
    · exact ⟨1,one_ne_zero,Or.inl (by simp [hz])⟩
    · exact ⟨(U ρ)⁻¹,inv_ne_zero hz,Or.inr (inv_mul_cancel₀ hz)⟩
  obtain ⟨V,hV,hV1,hVe⟩ := subdisk hr b hn hu hw he
  have hν' : 0 < ν / ρ^3 := by positivity
  have h := cwz_sq cwz hn (mul_ne_zero hl hp.ne') hν'
    (scaled_small hρ (lt_min cwz.hc4'.1 cwz.hc5.1) hν hv)
    (scaled_spectral hp hs) (dilate_strong hr b hu) hV hVe hV1 (by simpa [dilate] using hb')
  rw [show dilate ρ b U 1 = b * U ρ by simp [dilate],norm_mul,mul_pow] at h
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith [hρ.2]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb))
  calc
    _ = ρ^2 * (cwzA n (l*ρ) (ν/ρ^3) (lam / (ρ : ℂ)^2) 1 * radL2Norm (dilate ρ b U)^2) := by
      rw [mul_left_comm, ← dilate_mass]
      ring
    _ ≤ ρ^2 * (cwz.C_cwz^2 * (‖b‖^2 * ‖U ρ‖^2)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ ρ * (cwz.C_cwz^2 * (‖b‖^2 * ‖U ρ‖^2)) :=
      mul_le_mul_of_nonneg_right hρ2 (by positivity)
    _ = _ := by ring

end ViscousProfile
end PipePoiseuille
