-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialFactor
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith

/-!
# Lower bound for the regular harmonic profile

For p = 1 + |l|, the power B(r) = r^p satisfies (r B′)′ = p² B / r.
At an interior negative minimum of J − B, the flux r (J − B)′ would
vanish with strictly negative derivative, forcing J − B to decrease
immediately to the right.
-/

@[expose] public section

namespace PipePoiseuille

open Set Filter Topology

/-- The harmonic equation and the two boundary values imply the power lower bound. -/
theorem harmonic_lower {l : ℝ} {J : ℝ → ℝ}
    (hj : IsRadialStrongZero (fun r => (J r : ℂ))) (h1 : J 1 = 1)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, deltaAxi l (fun s => (J s : ℂ)) r = 0) :
    ∀ r ∈ Icc (0 : ℝ) 1, r ^ (1 + |l|) ≤ J r := by
  let p := 1 + |l|
  let B := fun t : ℝ => t ^ p
  let g := fun t => (J t : ℂ)
  let w := fun t => J t - B t
  have hp : 0 < p := by unfold p; positivity
  have hcJ : ContinuousOn J (Icc 0 1) := Complex.continuous_re.comp_continuousOn hj.1
  have hc : ContinuousOn w (Icc 0 1) :=
    hcJ.sub (Real.continuous_rpow_const hp.le).continuousOn
  have h0 : J 0 = 0 := Complex.ofReal_eq_zero.mp hj.2.2.2.1
  have hw0 : w 0 = 0 := by simp [w, B, h0, Real.zero_rpow hp.ne']
  have hw1 : w 1 = 0 := by simp [w, B, h1]
  intro r hr
  by_contra! hbad
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r, hr⟩ hc
  have hneg : w x < 0 := (isMinOn_iff.mp hmin r hr).trans_lt (sub_neg.mpr hbad)
  have hx0 : 0 < x := hx.1.lt_of_ne fun h => hneg.ne (h ▸ hw0)
  have hx1 : x < 1 := hx.2.lt_of_ne fun h => hneg.ne (h.symm ▸ hw1)
  have hxi : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  -- Take real parts of the classical derivatives of g and its flux.
  have hdB (t : ℝ) (ht : 0 < t) : HasDerivAt B (p * B t / t) t := by
    simpa only [B, Real.rpow_sub_one ht.ne', mul_div_assoc] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne'))
  let F := fun t => (pressureFlux g t).re - p * B t
  have hFw (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : F t = t * deriv w t := by
    have hdJ : HasDerivAt J (deriv g t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (hj.2.2.1 t (Ioo_subset_Icc_self ht)).hasDerivAt
    rw [show deriv w t = _ from (hdJ.sub (hdB t ht.1)).deriv]
    simp only [F, pressureFlux, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_sub, mul_div_cancel₀ _ ht.1.ne']
  have hFx : F x = 0 := by
    rw [hFw x hxi, (hmin.isLocalMin (Icc_mem_nhds hx0 hx1)).deriv_eq_zero, mul_zero]
  let V := 1 / x ^ 2 + l ^ 2
  have hflux : deriv (pressureFlux g) x = ((V * J x * x : ℝ) : ℂ) := by
    have hn := Complex.ofReal_ne_zero.mpr hx0.ne'
    have h := (div_eq_iff hn).mp (sub_eq_iff_eq_add.mp (he x hxi))
    simpa only [V, Int.cast_one, one_pow, zero_add, Complex.ofReal_mul] using! h
  have hdg : HasDerivAt (fun t => (pressureFlux g t).re) (V * J x * x) x := by
    have hd := (flux_differentiable hxi hj.2.2.2.2).hasDerivAt
    rw [hflux] at hd
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hdF : HasDerivAt F (V * J x * x - p * (p * B x / x)) x :=
    hdg.sub ((hdB x hx0).const_mul p)
  -- Subsolution inequality after multiplication by x².
  have hsub : V * x ^ 2 ≤ p ^ 2 := by
    unfold V p
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hx0.ne')]
    nlinarith only [sq_abs l, abs_nonneg l,
      mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1.le (n := 2)) (sq_nonneg l)]
  have hdneg : V * J x * x - p * (p * B x / x) < 0 := by
    apply sub_neg.mpr
    rw [← mul_div_assoc, lt_div_iff₀ hx0]
    calc
      V * J x * x * x = (V * x ^ 2) * J x := by ring
      _ < (V * x ^ 2) * B x := mul_lt_mul_of_pos_left (sub_neg.mp hneg)
        (by unfold V; positivity)
      _ ≤ p ^ 2 * B x := mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hx0.le _)
      _ = p * (p * B x) := by ring
  -- The negative flux to the right contradicts minimality.
  have hright : ∀ᶠ t in 𝓝[>] x, F t < 0 := by
    have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hdF).2
    filter_upwards [hs.eventually (eventually_lt_nhds hdneg), self_mem_nhdsWithin]
      with t ht (hxt : x < t)
    rwa [slope_def_field, hFx, sub_zero, div_lt_iff₀ (sub_pos.mpr hxt), zero_mul] at ht
  obtain ⟨b, hxb, hb⟩ := (nhdsGT_basis x).eventually_iff.mp hright
  let y := min b 1
  have hxy : x < y := lt_min hxb hx1
  have hy : y ≤ 1 := min_le_right _ _
  have hdown : StrictAntiOn w (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y) (hc.mono (Icc_subset_Icc hx0.le hy))
    rw [interior_Icc]
    intro t ht
    have ht0 := hx0.trans ht.1
    have hf := hb (show t ∈ Ioo x b from ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
    rw [hFw t ⟨ht0, ht.2.trans_le hy⟩] at hf
    exact neg_of_mul_neg_right hf ht0.le
  exact (isMinOn_iff.mp hmin y ⟨(hx0.trans hxy).le, hy⟩).not_gt
    (hdown (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy)

end PipePoiseuille
