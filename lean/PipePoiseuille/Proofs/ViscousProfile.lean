-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ViscousProfileEnergy
public import PipePoiseuille.Proofs.ViscousProfileLocalization
public import PipePoiseuille.Proofs.Theorem11

/-!
# Appendix E.4. The common profile, including the cutoff region

The weight χ = 1 - r² absorbs the forcing at the wall. On the inner
half χ ≥ 3/4. The decomposition W' = (χW)' + r² W' + 2r W treats both
halves at once since the drift coefficient times r is at most 2.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace ViscousProfile

open MeasureTheory Set

private lemma triangle {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    radL2Norm (fun r => f r + g r) ≤ radL2Norm f + radL2Norm g :=
  radL2Norm_add_le f g (integrableOn_norm_sq_mul_r hf) (integrableOn_norm_sq_mul_r hg)
    (integrableOn_norm_mul_norm_mul_r hf hg) (integrableOn_norm_sq_mul_r (hf.add hg))

private lemma three_terms {f g h u v w : ℝ → ℂ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hh : ContinuousOn h (Icc 0 1)) (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    (h1 : ∀ r ∈ Ioo (0 : ℝ) 1, ‖f r‖ ≤ a * ‖u r‖)
    (h2 : ∀ r ∈ Ioo (0 : ℝ) 1, ‖g r‖ ≤ b * ‖v r‖)
    (h3 : ∀ r ∈ Ioo (0 : ℝ) 1, ‖h r‖ ≤ c * ‖w r‖) :
    radL2Norm (fun r => f r + g r + h r) ≤ a * radL2Norm u + b * radL2Norm v + c * radL2Norm w := by
  have hfu := radL2Norm_le_mul_of_pointwise ha u f (integrableOn_norm_sq_mul_r hu)
    (integrableOn_norm_sq_mul_r hf) h1
  have hgv := radL2Norm_le_mul_of_pointwise hb v g (integrableOn_norm_sq_mul_r hv)
    (integrableOn_norm_sq_mul_r hg) h2
  have hhw := radL2Norm_le_mul_of_pointwise hc w h (integrableOn_norm_sq_mul_r hw)
    (integrableOn_norm_sq_mul_r hh) h3
  exact (triangle (hf.add hg) hh).trans (add_le_add ((triangle hf hg).trans (add_le_add hfu hgv)) hhw)

lemma cutoff_strong {W : ℝ → ℂ} (hw : IsRadialStrongZero W) :
    IsRadialStrongZero (profileTimes W) := by
  have hc : ContDiff ℝ 2 (fun r : ℝ => 1 - (r : ℂ)^2) :=
    contDiff_const.sub (Complex.ofRealCLM.contDiff.pow 2)
  refine ⟨hc.continuous.continuousOn.mul hw.1, ?_, fun r hr =>
    (hc.differentiable (by norm_num) r).mul (hw.2.2.1 r hr), by simp [profileTimes,hw.2.2.2.1],
    hc.contDiffOn.mul hw.2.2.2.2⟩
  have hd : ContinuousOn (fun r : ℝ => (1 - (r : ℂ)^2) * deriv W r - 2 * (r : ℂ) * W r)
      (Icc 0 1) := (hc.continuous.continuousOn.mul hw.2.1).sub
    ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul hw.1)
  exact hd.congr fun r hr => profile_first (hw.2.2.1 r hr)

/-- The cutoff equation gives a full extra inverse mode frequency. -/
theorem cutoff {n : ℤ} (hn : n ≠ 0) {l : ℝ} {W U : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (h1 : W 1 = 0) (hu : ContinuousOn U (Icc 0 1))
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, delta1 n l W r = U r) :
    (|(n : ℝ)| + |l|) * normV1 n l (profileTimes W) ≤ 136 * radL2Norm (weighted U) := by
  let f := fun r : ℝ => (1 - (r : ℂ)^2) * U r
  let g := fun r : ℝ => -(4 * (r : ℂ) * deriv W r)
  let h := fun r : ℝ => -(4 * (n : ℂ)^2 / angularDenom n l r * W r)
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.pow 2)).mul hu
  have hg : ContinuousOn g (Icc 0 1) :=
    ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul hw.2.1).neg
  have hd : Continuous (angularDenom n l) := by unfold angularDenom; fun_prop
  have hh : ContinuousOn h (Icc 0 1) :=
    ((continuous_const.div hd (angularDenom_ne hn l)).continuousOn.mul hw.1).neg
  have ht := elliptic hn (l := l) (cutoff_strong hw) (by simp [profileTimes])
    (U := fun r => f r + g r + h r) ((hf.add hg).add hh) (by
      intro r hr
      rw [profile_commutator hn l hw hr,he r hr]
      simp only [f,g,h,sub_eq_add_neg])
  have hy : radL2Norm (fun r => f r + g r + h r) ≤
      2 * radL2Norm (weighted U) + 4 * radL2Norm (deriv W) + 4 * radL2Norm W := by
    refine three_terms (by norm_num) (by norm_num) (by norm_num) hf hg hh (weighted_cont hu)
      hw.2.1 hw.1 ?_ ?_ ?_
    · intro r hr
      have hfr : f r = ((1 + r : ℝ) : ℂ) * weighted U r := by
        unfold f weighted
        push_cast
        ring
      rw [hfr,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith [hr.1] : 0 ≤ 1+r)]
      exact mul_le_mul_of_nonneg_right (by linarith [hr.2]) (norm_nonneg _)
    · intro r hr
      simp only [g,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le]
      norm_num
      exact mul_le_mul_of_nonneg_right (by linarith [hr.2]) (norm_nonneg _)
    · intro r hr
      have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hp : 0 < (n : ℝ)^2 + r^2*l^2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn0) (by positivity)
      have hcr : 4 * (n : ℂ)^2 / angularDenom n l r =
          ((4 * (n : ℝ)^2 / ((n : ℝ)^2 + r^2*l^2) : ℝ) : ℂ) := by
        simp [angularDenom]
      unfold h
      rw [hcr,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [div_le_iff₀ hp]
      linarith only [mul_nonneg (sq_nonneg r) (sq_nonneg l)]
  obtain ⟨hD,hW,_⟩ := energy_parts hn l hw
  linarith only [ht,hy,hD,hW,energy hn hw h1 hu he]

lemma radius_coeff {n : ℤ} (hn : n ≠ 0) (l : ℝ) (r : ℝ) :
    r * delta1Coeff n l r ≤ 2 := by
  have hp := add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (show (n : ℝ) ≠ 0 from Int.cast_ne_zero.mpr hn))
    (show 0 ≤ r ^ 2 * l ^ 2 by positivity)
  rw [delta1Coeff, ← mul_div_assoc, div_le_iff₀ hp]
  linarith only [sq_nonneg (n : ℝ)]

private lemma drift_split {n : ℤ} (hn : n ≠ 0) (l : ℝ) {W : ℝ → ℂ}
    (hw : IsRadialStrongZero W) :
    radL2Norm (fun r => (delta1Coeff n l r : ℂ) * deriv W r) ≤
      (|(n : ℝ)| + |l|) * radL2Norm (deriv (profileTimes W)) +
      2 * radL2Norm (deriv W) + 4 * radL2Norm W := by
  let a := fun r => (delta1Coeff n l r : ℂ)
  let f := fun r => a r * deriv (profileTimes W) r
  let g := fun r => a r * (r : ℂ)^2 * deriv W r
  let h := fun r => 2 * a r * (r : ℂ) * W r
  have ha : ContinuousOn a (Icc 0 1) := (coeff_cont hn l).continuousOn
  have hd := (cutoff_strong hw).2.1
  have hf : ContinuousOn f (Icc 0 1) := ha.mul hd
  have hg : ContinuousOn g (Icc 0 1) :=
    (ha.mul (Complex.continuous_ofReal.continuousOn.pow 2)).mul hw.2.1
  have hh : ContinuousOn h (Icc 0 1) :=
    ((continuousOn_const.mul ha).mul Complex.continuous_ofReal.continuousOn).mul hw.1
  have he : radL2Norm (fun r => (delta1Coeff n l r : ℂ) * deriv W r) =
      radL2Norm (fun r => f r + g r + h r) := by
    unfold radL2Norm
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr' : f r + g r + h r = (delta1Coeff n l r : ℂ) * deriv W r := by
      unfold f g h a
      rw [profile_first (hw.2.2.1 r (Ioo_subset_Icc_self hr))]
      ring
    dsimp only
    rw [hr']
  rw [he]
  refine three_terms (by positivity) (by norm_num) (by norm_num) hf hg hh hd hw.2.1 hw.1
    ?_ ?_ ?_
  · intro r hr
    have hc := lemma_2_2_coeff_bound hn l hr.1
    simp only [f,a,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_right (hc.2.2.trans (le_add_of_nonneg_left (abs_nonneg _)))
      (norm_nonneg _)
  · intro r hr
    have hc := lemma_2_2_coeff_bound hn l hr.1
    simp only [g,a,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hc.1,
      Real.norm_of_nonneg hr.1.le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [sq, ← mul_assoc, mul_comm (delta1Coeff n l r) r]
    exact (mul_le_of_le_one_right (mul_nonneg hr.1.le hc.1) hr.2.le).trans (radius_coeff hn l r)
  · intro r hr
    have hc := lemma_2_2_coeff_bound hn l hr.1
    simp only [h,a,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.1, Real.norm_of_nonneg hr.1.le,
      Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith only [radius_coeff hn l r]) (norm_nonneg _)

private lemma drift_small {n : ℤ} (hn : n ≠ 0) (l : ℝ) {W : ℝ → ℂ}
    (hw : IsRadialStrongZero W) :
    radL2Norm (fun r => (delta1Coeff n l r : ℂ) * deriv W r) ≤
      2 * (l ^ 2 / (n : ℝ) ^ 2) * radL2Norm (deriv W) := by
  have hD := (coeff_cont hn l).continuousOn.mul hw.2.1
  refine radL2Norm_le_mul_of_pointwise (by positivity) _ _ (integrableOn_norm_sq_mul_r hw.2.1)
    (integrableOn_norm_sq_mul_r hD) fun r hr => ?_
  have hc := lemma_2_2_coeff_bound hn l hr.1
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.1]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [delta1Coeff, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) (by linarith only [mul_le_mul_of_nonneg_right hr.2.le (sq_nonneg l)])
    (sq_pos_of_ne_zero hn0) (le_add_of_nonneg_right (by positivity))

/-- Both estimates in (profile), relative to the single wall moment. -/
theorem of_weighted {n : ℤ} (hn : n ≠ 0) {l : ℝ} {W U : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (h1 : W 1 = 0) (hu : ContinuousOn U (Icc 0 1))
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, delta1 n l W r = U r) :
    (|(n : ℝ)| + |l|) * radL2Norm W + radL2Norm (deriv W) ≤ 12 * radL2Norm (weighted U) ∧
    radL2Norm (fun r => (delta1Coeff n l r : ℂ) * deriv W r) ≤
      160 * min 1 (l^2 / (n : ℝ)^2) * radL2Norm (weighted U) := by
  obtain ⟨hD,hW,_,hm⟩ := energy_parts hn l hw
  have hE := energy hn hw h1 hu he
  refine ⟨by linarith only [hD,hm,hE],?_⟩
  rcases le_total 1 (l ^ 2 / (n : ℝ) ^ 2) with hl | hl
  · rw [min_eq_left hl]
    have hd := mul_le_mul_of_nonneg_left (energy_parts hn l (cutoff_strong hw)).1
      (add_nonneg (abs_nonneg (n : ℝ)) (abs_nonneg l))
    linarith only [hd,cutoff hn hw h1 hu he,drift_split hn l hw,hD,hW,hE]
  · rw [min_eq_right hl]
    have hb := mul_le_mul_of_nonneg_left (hD.trans hE)
      (show 0 ≤ l^2 / (n : ℝ)^2 by positivity)
    have hp := mul_nonneg (show 0 ≤ l^2 / (n : ℝ)^2 by positivity) (radL2Norm_nonneg (weighted U))
    linarith only [drift_small hn l hw,hb,hp]

/-- Appendix E.4, (profile) from the localized radial L² estimate (Ua-local).
The result is uniform for signed frequencies and uses no norm estimates as inputs
other than the CWZ mass bound. -/
theorem common_profile {n : ℤ} (hn : n ≠ 0) {l A C c : ℝ} {W U : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (h1 : W 1 = 0) (hu : ContinuousOn U (Icc 0 1))
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, delta1 n l W r = U r)
    (hA : 0 < A) (hC : 0 ≤ C) (hc : 0 < c)
    (hlocal : ∀ ρ ∈ Ioc (0 : ℝ) 1, mass U ρ ≤ C / A * Real.exp (-c * (1 - ρ) * A)) :
    (|(n : ℝ)| + |l|) * radL2Norm W + radL2Norm (deriv W) ≤
        12 * Real.sqrt (2 * C / c ^ 2) * A ^ (-(3 / 2 : ℝ)) ∧
    radL2Norm (fun r => (delta1Coeff n l r : ℂ) * deriv W r) ≤
        160 * Real.sqrt (2 * C / c ^ 2) * min 1 (l^2 / (n : ℝ)^2) * A ^ (-(3 / 2 : ℝ)) := by
  have hwgt := weighted_of_local hu hA hC hc hlocal
  obtain ⟨hb,hd⟩ := of_weighted hn hw h1 hu he
  constructor
  · exact hb.trans ((mul_le_mul_of_nonneg_left hwgt (by norm_num : (0 : ℝ) ≤ 12)).trans_eq
      (by ring))
  · exact hd.trans ((mul_le_mul_of_nonneg_left hwgt (by positivity)).trans_eq (by ring))

/-! ### The paper's CWZ inputs and physical parameters -/

/-- Constant in the wall moment estimate, independent of all mode parameters. -/
def momentConstant (cwz : CWZ2023Inputs) : ℝ :=
  Real.sqrt (2 * cwz.C_cwz^2 / rate cwz ^ 2)

/-- The two conclusions of (profile), expressed with the existing radial norms. -/
def bounds (cwz : CWZ2023Inputs) (n : ℤ) (l A : ℝ) (W : ℝ → ℂ) : Prop :=
  (|(n : ℝ)| + |l|) * radL2Norm W + radL2Norm (deriv W) ≤
      12 * momentConstant cwz * A ^ (-(3 / 2 : ℝ)) ∧
  radL2Norm (fun r => (delta1Coeff n l r : ℂ) * deriv W r) ≤
      160 * momentConstant cwz * min 1 (l^2 / (n : ℝ)^2) * A ^ (-(3 / 2 : ℝ))

/-- The common profile lemma using only the pre-existing CWZ inputs.
No local estimate or Hardy inequality is assumed. -/
theorem common_profile_cwz (cwz : CWZ2023Inputs) {n : ℤ} (hn : n ≠ 0)
    {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hν : 0 < ν)
    (hv : 2 * ν ≤ min cwz.c4' cwz.c5 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c3 (min cwz.c4 cwz.c5) * |ν * (n : ℝ) * l| ^ (1 / 2 : ℝ))
    {U W : ℝ → ℂ} (hu : IsRadialStrongZero U) (hw : IsRadialStrongZero W)
    (he : auxiliary n l ν lam U W) (hU : U 1 = 1) (hW : W 1 = 0) :
    bounds cwz n l (cwzA n l ν lam 1) W :=
  common_profile hn hw hW hu.1 (fun r hr => (he r hr).2) (scale_pos hn l ν lam)
    (sq_nonneg cwz.C_cwz) (rate_pos cwz) (localized cwz hn hl hν hv hs hu hw he hU)

/-- Recover the half-margin in ν₀ and the spectral bound at the viscous rate.
Only the definitions of c₀ and ν₀ are needed here. -/
theorem physical_margins (cwz : CWZ2023Inputs) {Lz ν l : ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hv : ν ≤ nu0Of cwz Lz)
    (hl : 2 * Real.pi / Lz ≤ |l|) {n : ℤ} (hn : n ≠ 0) :
    2 * ν ≤ min cwz.c4' cwz.c5 * min |l| 1 ∧
    c0Const * ν ≤ min cwz.c3 (min cwz.c4 cwz.c5) * |ν * (n : ℝ) * l| ^ (1 / 2 : ℝ) := by
  constructor
  · have hv1 := hv.trans (min_le_left _ _)
    have hc : min cwz.c4' (min cwz.c5 (min cwz.c6 cwz.c9)) ≤ min cwz.c4' cwz.c5 :=
      min_le_min_left _ (min_le_left _ _)
    have h' := mul_le_mul hc (min_le_min_right 1 hl) (by positivity)
      (le_min cwz.hc4'.1.le cwz.hc5.1.le)
    linarith only [hv1,h']
  have hS := cStarOf_pos cwz
  have hμ : c0Const * ν ≤ cStarOf cwz * Real.sqrt (ν/Lz) := by
    rcases le_or_gt c0Const 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 hν.le).trans (by positivity)
    have hv3 : ν ≤ cStarOf cwz ^ 2 / (c0Const ^ 2 * Lz) :=
      hv.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h := (le_div_iff₀ (by positivity)).mp hv3
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right h hν.le]
  let d := min cwz.c1 (min cwz.c3 (min cwz.c4 (min cwz.c5 (min cwz.c6 (min cwz.c7 cwz.c8)))))
  let c := min cwz.c3 (min cwz.c4 cwz.c5)
  have hc : 0 ≤ c := le_min cwz.hc3.1.le (le_min cwz.hc4.1.le cwz.hc5.1.le)
  have hdc : d ≤ c := by unfold d c; simp [min_le_iff]
  have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hlt : 2 * Real.pi * (ν / Lz) ≤ |ν * (n : ℝ) * l| := by
    rw [abs_mul,abs_mul,abs_of_pos hν]
    calc
      _ = ν * (2 * Real.pi / Lz) := by ring
      _ ≤ ν * |l| := mul_le_mul_of_nonneg_left hl hν.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hν.le hn') (abs_nonneg l)
  refine hμ.trans ?_
  rw [← Real.sqrt_eq_rpow]
  calc
    _ = (d / 4) * Real.sqrt (2 * Real.pi * (ν / Lz)) := by
      rw [Real.sqrt_mul (by positivity)]
      unfold d cStarOf
      ring
    _ ≤ _ := mul_le_mul (show d / 4 ≤ c by linarith only [hdc,hc]) (Real.sqrt_le_sqrt hlt)
      (Real.sqrt_nonneg _) hc

/-- Direct application to any auxiliary pair on the viscous resolvent line.
The allowed half-plane includes s = -c₀ν + iτ. -/
theorem physical_profile (cwz : CWZ2023Inputs) {Lz ν : ℝ} (hL : 0 < Lz) (hν : 0 < ν)
    (hv : ν ≤ nu0Of cwz Lz) {n k : ℤ} (hn : n ≠ 0) (hk : k ≠ 0)
    {s : ℂ} (hs : -(c0Const * ν) ≤ s.re)
    {U W : ℝ → ℂ} (hu : IsRadialStrongZero U) (hw : IsRadialStrongZero W)
    (he : auxiliary n (axialWave Lz k) ν (s / (Complex.I * (axialWave Lz k : ℂ)) + 1) U W)
    (hU : U 1 = 1) (hW : W 1 = 0) :
    bounds cwz n (axialWave Lz k)
      (cwzA n (axialWave Lz k) ν (s / (Complex.I * (axialWave Lz k : ℂ)) + 1) 1) W := by
  have hl := axial_wave_abs_ge hL hk
  have hl' : axialWave Lz k ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hl)
  obtain ⟨hm,hσ⟩ := physical_margins cwz hL hν hv hl hn
  refine common_profile_cwz cwz hn hl' hν hm ?_ hu hw he hU hW
  rw [axial_lam_im hl' s]
  linarith only [hs,hσ]

/-- A normalized common pair exists at every nonzero angular and axial mode
of the paper's viscous resolvent and satisfies both profile estimates. -/
theorem exists_physical_profile (cwz : CWZ2023Inputs) {Lz ν : ℝ} (hL : 0 < Lz) (hν : 0 < ν)
    (hv : ν ≤ nu0Of cwz Lz) {n k : ℤ} (hn : n ≠ 0) (hk : k ≠ 0)
    {s : ℂ} (hs : -(c0Const * ν) ≤ s.re) :
    let l := axialWave Lz k
    let lam := s / (Complex.I * (l : ℂ)) + 1
    ∃ U W, IsRadialStrongZero U ∧ IsRadialStrongZero W ∧ W 1 = 0 ∧ U 1 = 1 ∧
      auxiliary n l ν lam U W ∧ bounds cwz n l (cwzA n l ν lam 1) W := by
  let l := axialWave Lz k
  let lam := s / (Complex.I * (l : ℂ)) + 1
  have hl := axial_wave_abs_ge hL hk
  have hl' : l ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hl)
  obtain ⟨hm,hσ⟩ := physical_margins cwz hL hν hv hl hn
  have hs' : l * lam.im ≤ min cwz.c3 (min cwz.c4 cwz.c5) * |ν * (n : ℝ) * l| ^ (1 / 2 : ℝ) := by
    unfold lam
    rw [axial_lam_im hl' s]
    exact (show -s.re ≤ c0Const * ν by linarith only [hs]).trans hσ
  obtain ⟨U,W,hu,hw,hW,hU,he⟩ := scalar_boundary cwz hn hl' hν
    ((show ν < 2 * ν by linarith only [hν]).trans_le hm) hs'
  exact ⟨U,W,hu,hw,hW,hU,he,common_profile_cwz cwz hn hl' hν hm hs' hu hw he hU hW⟩

/-- The wall scale in the notation of (mZA), allowing signed wavenumbers. -/
theorem scale_eq (n : ℤ) (l ν : ℝ) (lam : ℂ) :
    cwzA n l ν lam 1 = (|l / ν| * ‖lam - 1‖) ^ (1/2 : ℝ) +
      |l / ν| ^ (1/3 : ℝ) + (|(n : ℝ)| + |l|) := by
  unfold cwzA
  simp only [one_pow,Complex.ofReal_one,mul_one,div_one,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_div]
  rw [show |l| * ‖lam - 1‖ / |ν| = |l| / |ν| * ‖lam - 1‖ by ring]
  ring

/-- Wall moment directly from the normalized auxiliary equations. -/
theorem weighted_cwz (cwz : CWZ2023Inputs) {n : ℤ} (hn : n ≠ 0)
    {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hν : 0 < ν)
    (hv : 2 * ν ≤ min cwz.c4' cwz.c5 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c3 (min cwz.c4 cwz.c5) * |ν * (n : ℝ) * l| ^ (1 / 2 : ℝ))
    {U W : ℝ → ℂ} (hu : IsRadialStrongZero U) (hw : IsRadialStrongZero W)
    (he : auxiliary n l ν lam U W) (hU : U 1 = 1) :
    radL2Norm (weighted U) ≤ momentConstant cwz * (cwzA n l ν lam 1) ^ (-(3 / 2 : ℝ)) :=
  weighted_of_local hu.1 (scale_pos hn l ν lam) (sq_nonneg cwz.C_cwz)
    (rate_pos cwz) (localized cwz hn hl hν hv hs hu hw he hU)

private lemma half_le {D F : ℝ → ℂ} (hd : ContinuousOn D (Icc 0 1))
    (hf : ContinuousOn F (Icc 0 1)) (he : ∀ r ∈ Ioo (0 : ℝ) (1/2), ‖D r‖ ≤ 2 * ‖F r‖) :
    Real.sqrt (mass D (1/2)) ≤ 2 * radL2Norm F := by
  have hs : Ioo (0 : ℝ) (1/2) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (by norm_num)
  have hi : mass D (1/2) ≤ 4 * mass F (1/2) := by
    rw [mass_eq _ (by norm_num),mass_eq _ (by norm_num), ← integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_norm_sq_mul_r hd).mono_set hs)
      (((integrableOn_norm_sq_mul_r hf).mono_set hs).const_mul 4) measurableSet_Ioo fun r hr => ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) (he r hr) 2
    linarith only [mul_le_mul_of_nonneg_right h hr.1.le]
  have hm := mass_mono hf (show (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (right_mem_Icc.mpr zero_le_one) (by norm_num)
  rw [mass_eq _ zero_le_one, ← radL2Norm_sq] at hm
  apply (Real.sqrt_le_iff).mpr
  exact ⟨mul_nonneg (by norm_num) (radL2Norm_nonneg _),by linarith only [hi,hm]⟩

/-- On the inner half the derivative itself gains the inverse mode frequency.
This is a separate local version of the cutoff step in (profile). -/
theorem inner_half {n : ℤ} (hn : n ≠ 0) {l : ℝ} {W U : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (h1 : W 1 = 0) (hu : ContinuousOn U (Icc 0 1))
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, delta1 n l W r = U r) :
    (|(n : ℝ)| + |l|) * Real.sqrt (mass (deriv W) (1/2)) ≤
      304 * radL2Norm (weighted U) := by
  let g := fun r : ℝ => 2 * (r : ℂ) * W r
  let X := profileTimes W
  have hg : ContinuousOn g (Icc 0 1) :=
    (continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul hw.1
  have hx : IsRadialStrongZero X := cutoff_strong hw
  have hhalf : Real.sqrt (mass (deriv W) (1/2)) ≤
      2 * radL2Norm (fun r => deriv X r + g r) := by
    refine half_le hw.2.1 (hx.2.1.add hg) fun r hr => ?_
    have hr1 : r ≤ 1 := by linarith [hr.2]
    have hc : 1/2 ≤ 1 - r^2 := by nlinarith [hr.1, hr.2]
    have h : deriv X r + g r = ((1 - r^2 : ℝ) : ℂ) * deriv W r := by
      unfold X g
      rw [profile_first (hw.2.2.1 r ⟨hr.1.le,hr1⟩)]
      push_cast
      ring
    change ‖deriv W r‖ ≤ 2 * ‖deriv X r + g r‖
    rw [h,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg (deriv W r))]
  have hg' : radL2Norm g ≤ 2 * radL2Norm W := by
    refine radL2Norm_le_mul_of_pointwise (by norm_num) _ _ (integrableOn_norm_sq_mul_r hw.1)
      (integrableOn_norm_sq_mul_r hg) fun r hr => ?_
    simp only [g,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith [hr.2]) (norm_nonneg _)
  have hlocal : Real.sqrt (mass (deriv W) (1/2)) ≤ 2 * (normV1 n l X + 2 * radL2Norm W) :=
    hhalf.trans (mul_le_mul_of_nonneg_left ((triangle hx.2.1 hg).trans
      (add_le_add (energy_parts hn l hx).1 hg')) (by norm_num))
  have hmul := mul_le_mul_of_nonneg_left hlocal (add_nonneg (abs_nonneg (n : ℝ)) (abs_nonneg l))
  unfold X at hmul
  linarith only [hmul,cutoff hn hw h1 hu he,(energy_parts hn l hw).2.2.2,energy hn hw h1 hu he]

end ViscousProfile
end PipePoiseuille
