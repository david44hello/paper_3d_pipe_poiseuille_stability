-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialBoundary
public import PipePoiseuille.Proofs.RadialKernel

/-!
# Normalized frozen boundary data

For the constant potential in Remark A.5, a suitable real projection of
the complex radial flux is increasing and vanishes at both endpoints of
any homogeneous Dirichlet solution. This gives injectivity for the boundary
map before applying the estimates of CWZ Lemma 7.1.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille

open Set Filter Topology

private def frozenPotential (l ν : ℝ) (lam : ℂ) : ℂ :=
  Complex.I * (l : ℂ) * (lam - 1) / (ν : ℂ)

/-- A nonreal potential allows a signed imaginary projection. For a real
potential the large-wall condition makes the real projection coercive. -/
private lemma frozen_multiplier {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hn : 0 < ν)
    (hc : largeWallCase 1 l ν lam) :
    ∃ z : ℂ, 0 ≤ z.re ∧ 0 < (z * frozenPotential l ν lam).re + z.re * (1 + l ^ 2) := by
  let p := frozenPotential l ν lam
  by_cases hi : p.im = 0
  · have hr : lam.re = 1 := by
      simpa [p, frozenPotential, Complex.div_ofReal_im, Complex.mul_im, Complex.mul_re,
        hn.ne', hl, sub_eq_zero] using hi
    have hz : (l : ℂ) * (lam - 1) = ((l * lam.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hr]
    unfold largeWallCase at hc
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, one_pow] at hc
    have hlt : l * lam.im < ν * (1 + l ^ 2) := by
      have hp : 0 < ν * (1 + l ^ 2) := by positivity
      rcases le_max_iff.mp hc with h | h
      · rcases le_total 0 (l * lam.im) with hs | hs
        · rw [abs_of_nonneg hs] at h
          linarith
        · exact hs.trans_lt hp
      · linarith
    refine ⟨1, by simp, ?_⟩
    simp only [one_mul, Complex.one_re, frozenPotential, Complex.div_ofReal_re,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, mul_zero, zero_mul, sub_zero]
    field_simp
    linarith
  · refine ⟨-(p.im : ℂ) * Complex.I, by simp, ?_⟩
    change 0 < (_ * p).re + _
    simpa [Complex.mul_re, Complex.mul_im, sq] using sq_pos_of_ne_zero hi

private def frozenFlux (z : ℂ) (φ : ℝ → ℂ) (r : ℝ) : ℝ :=
  inner ℝ (φ r) (z * ((r : ℂ) * deriv φ r))

private lemma frozen_inner (z w : ℂ) :
    inner ℝ w (z * w) = z.re * ‖w‖ ^ 2 := by
  rw [Complex.inner, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma frozenFlux_deriv {φ : ℝ → ℂ} {l r : ℝ} {p : ℂ} (z : ℂ)
    (hf : IsRadialStrongZero φ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (he : deltaAxi l φ r = p * φ r) :
    HasDerivAt (frozenFlux z φ)
      (r * (z.re * ‖deriv φ r‖ ^ 2 +
        ((z * p).re + z.re * (1 / r ^ 2 + l ^ 2)) * ‖φ r‖ ^ 2)) r := by
  have hc : ContDiffOn ℝ 1 (deriv φ) (Ioo 0 1) :=
    hf.2.2.2.2.deriv_of_isOpen isOpen_Ioo le_rfl
  have hd : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) * deriv φ t) r := by
    simp only [← Complex.real_smul]
    exact differentiableAt_id.smul ((hc.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hr))
  have hflux : HasDerivAt (fun t : ℝ => (t : ℂ) * deriv φ t)
      ((p + ((1 / r ^ 2 + l ^ 2 : ℝ) : ℂ)) * (r : ℂ) * φ r) r := by
    refine hd.hasDerivAt.congr_deriv ?_
    unfold deltaAxi deltaHat at he
    rw [Int.cast_one, one_pow, sub_eq_iff_eq_add, div_eq_iff (Complex.ofReal_ne_zero.mpr hr.1.ne')] at he
    rw [he]
    ring
  refine (HasDerivAt.inner ℝ (hf.2.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt
    (hflux.const_mul z)).congr_deriv ?_
  rw [← mul_assoc z _ (φ r), ← mul_assoc z _ (deriv φ r), frozen_inner, frozen_inner,
    ← mul_assoc z, mul_add]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frozen_kernel {φ : ℝ → ℂ} {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0)
    (hn : 0 < ν) (hc : largeWallCase 1 l ν lam) (hf : IsRadialStrongZero φ) (hw : φ 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, deltaAxi l φ r = frozenPotential l ν lam * φ r) :
    ∀ r ∈ Ioo (0 : ℝ) 1, φ r = 0 := by
  obtain ⟨z, hz, hp⟩ := frozen_multiplier hl hn hc
  have hpos (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      0 < (z * frozenPotential l ν lam).re + z.re * (1 / r ^ 2 + l ^ 2) := by
    have h : 1 ≤ 1 / r ^ 2 := (one_le_div (sq_pos_of_pos hr.1)).mpr
      (pow_le_one₀ hr.1.le hr.2.le)
    exact hp.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) hz))
  have hcont : ContinuousOn (frozenFlux z φ) (Icc 0 1) :=
    hf.1.inner (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul hf.2.1))
  have hd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) := frozenFlux_deriv z hf hr (he r hr)
  have hm : MonotoneOn (frozenFlux z φ) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    · rw [interior_Icc]
      exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hd r hr).deriv]
      exact mul_nonneg hr.1.le (add_nonneg (mul_nonneg hz (sq_nonneg _))
        (mul_nonneg (hpos r hr).le (sq_nonneg _)))
  have hzflux (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : frozenFlux z φ r = 0 := by
    have hleft := hm (left_mem_Icc.mpr zero_le_one) hr hr.1
    have hright := hm hr (right_mem_Icc.mpr zero_le_one) hr.2
    rw [show frozenFlux z φ 0 = 0 by simp [frozenFlux]] at hleft
    rw [show frozenFlux z φ 1 = 0 by simp [frozenFlux, hw]] at hright
    exact le_antisymm hright hleft
  intro r hr
  have hzero : frozenFlux z φ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using hzflux s (Ioo_subset_Icc_self hs)
  have h0 := hzero.deriv_eq
  rw [(hd r hr).deriv, deriv_const] at h0
  by_contra hne
  exact (mul_pos hr.1 (add_pos_of_nonneg_of_pos (mul_nonneg hz (sq_nonneg _))
    (mul_pos (hpos r hr) (sq_pos_of_pos (norm_pos_iff.mpr hne))))).ne' h0

private def frozenEntry (i j : Fin 2) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).smulRight
    (Pi.single i (1 : ℂ))).restrictScalars ℝ

private lemma frozenEntry_apply (i j : Fin 2) (x : Fin 2 → ℂ) (a : Fin 2) :
    frozenEntry i j x a = if a = i then x j else 0 := by
  by_cases h : a = i <;> simp [frozenEntry, h]

private def frozenMatrix (p : ℂ) : MatrixCurve (Fin 2) :=
  ⟨fun _ => frozenEntry 0 1 + p • frozenEntry 1 1, continuous_const⟩

private lemma frozen_equations {l : ℝ} {p : ℂ} {u : Fin 2 → ℝ → ℂ}
    (hu : RadialSystem 1 l (frozenMatrix p) 0 u) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    deltaAxi l (u 1) r = p * u 1 r ∧ deltaAxi l (u 0) r = u 1 r := by
  let t : Radius := ⟨r, Ioo_subset_Icc_self hr⟩
  constructor
  · simpa [deltaAxi, frozenMatrix, frozenEntry_apply, t] using hu.2 t hr 1
  · simpa [deltaAxi, frozenMatrix, frozenEntry_apply, t] using hu.2 t hr 0

/-- The normalized frozen profile and its zero-trace elliptic primitive exist in the
large-wall regime of Remark A.5. -/
theorem frozen_existence {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hn : 0 < ν) (hc : largeWallCase 1 l ν lam) :
    ∃ a b : ℝ → ℂ, IsRadialStrongZero a ∧ IsRadialStrongZero b ∧ a 1 = 1 ∧ b 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, -(ν : ℂ) * deltaAxi l a r + Complex.I * (l : ℂ) * (lam - 1) * a r = 0) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, deltaAxi l b r = a r) := by
  let P := frozenMatrix (frozenPotential l ν lam)
  have hi (u : Fin 2 → ℝ → ℂ) (hu : RadialSystem 1 l P 0 u) (hw : ∀ i, u i 1 = 0) :
      ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, u i r = 0 := by
    have he := frozen_equations hu
    have ha := frozen_kernel hl hn hc (hu.1 1) (hw 1) (fun r hr => (he r hr).1)
    have hb := drift_kernel (n := 1) one_ne_zero (l := l) (b := 0) (hu.1 0) (hw 0)
      (fun r hr => by simpa [deltaAxi, delta1Coeff] using (he r hr).2.trans (ha r hr))
    intro i
    rcases show i = 0 ∨ i = 1 from by omega with rfl | rfl
    · exact hb
    · exact ha
  obtain ⟨u, hu, hw⟩ := radial_boundary_value (n := 1) one_ne_zero l P 0 hi ![0, 1]
  refine ⟨u 1, u 0, hu.1 1, hu.1 0, hw 1, hw 0, ?_, fun r hr => (frozen_equations hu r hr).2⟩
  intro r hr
  rw [(frozen_equations hu r hr).1]
  unfold frozenPotential
  have hνc := Complex.ofReal_ne_zero.mpr hn.ne'
  field_simp
  ring

end PipePoiseuille
