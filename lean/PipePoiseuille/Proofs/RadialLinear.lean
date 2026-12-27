-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialFactor

/-!
# Differentiating modal momentum equations in the open disk

A radial combination a f + b g has the same combination of fluxes,
ordinary Laplacians and modified Laplacians. No endpoint extension is used.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology

def radialSum (a : ℂ) (f : ℝ → ℂ) (b : ℂ) (g : ℝ → ℂ) : ℝ → ℂ :=
  fun x => a * f x + b * g x

def C2rad (f : ℝ → ℂ) : Prop := ContDiffOn ℝ 2 f (Ioo 0 1)

namespace C2rad
variable {f g : ℝ → ℂ}

lemma linear (hf : C2rad f) (hg : C2rad g) (a b : ℂ) : C2rad (radialSum a f b g) :=
  (contDiffOn_const.mul hf).add (contDiffOn_const.mul hg)

lemma diff (hf : C2rad f) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ f r :=
  (ContDiffOn.differentiableOn hf (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hr)

lemma dsum (hf : C2rad f) (hg : C2rad g) (a b : ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deriv (radialSum a f b g) r = a * deriv f r + b * deriv g r :=
  (((hf.diff hr).hasDerivAt.const_mul a).add ((hg.diff hr).hasDerivAt.const_mul b)).deriv

lemma lap_sum (hf : C2rad f) (hg : C2rad g) (n : ℤ) (l : ℝ) (a b : ℂ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deltaHat n l (radialSum a f b g) r = a * deltaHat n l f r + b * deltaHat n l g r := by
  have he : pressureFlux (radialSum a f b g) =ᶠ[𝓝 r] radialSum a (pressureFlux f) b (pressureFlux g) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [pressureFlux, hf.dsum hg a b hx]
    unfold radialSum pressureFlux
    ring
  have hd := ((flux_differentiable hr hf).hasDerivAt.const_mul a).add
    ((flux_differentiable hr hg).hasDerivAt.const_mul b)
  unfold deltaHat
  erw [he.deriv_eq, hd.deriv]
  unfold radialSum pressureFlux
  ring

lemma profile (hf : C2rad f) : C2rad (profileTimes f) :=
  (contDiffOn_const.sub (Complex.ofRealCLM.contDiff.contDiffOn.pow 2)).mul hf

end C2rad

lemma radial_equal {f g : ℝ → ℂ} (he : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x)
    (n : ℤ) (l : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deriv f r = deriv g r ∧ deltaHat n l f r = deltaHat n l g r := by
  have h (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : f =ᶠ[𝓝 x] g :=
    by filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using he t ht
  have hd : pressureFlux f =ᶠ[𝓝 r] pressureFlux g := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [pressureFlux, (h x hx).deriv_eq, pressureFlux]
  refine ⟨(h r hr).deriv_eq, ?_⟩
  unfold deltaHat
  erw [hd.deriv_eq, he r hr]
  rfl

lemma profile_first {W : ℝ → ℂ} {r : ℝ} (hw : DifferentiableAt ℝ W r) :
    deriv (profileTimes W) r = (1 - (r : ℂ) ^ 2) * deriv W r - 2 * (r : ℂ) * W r := by
  have hd := (((real_radius_deriv r).pow 2).const_sub (1 : ℂ)).mul hw.hasDerivAt
  unfold profileTimes
  erw [hd.deriv]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

lemma profile_lap {n : ℤ} (hn : n ≠ 0) (l : ℝ) {W : ℝ → ℂ}
    (hw : IsRadialStrongZero W) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deltaHat n l (profileTimes W) r = (1 - (r : ℂ) ^ 2) * deltaHat n l W r -
      4 * (r : ℂ) * deriv W r - 4 * W r := by
  have h := profile_commutator hn l hw hr
  unfold delta1 at h
  rw [profile_first (hw.2.2.1 r (Ioo_subset_Icc_self hr))] at h
  have hq := angularDenom_ne hn l r
  rw [show (delta1Coeff n l r : ℂ) = 2 * (r : ℂ) * (l : ℂ) ^ 2 / angularDenom n l r
      by simp [delta1Coeff,angularDenom]] at h
  apply (sub_eq_iff_eq_add.mp h).trans
  field_simp
  unfold angularDenom
  ring

lemma pressure_lap {n : ℤ} (hn : n ≠ 0) (l : ℝ) {P Φ : ℝ → ℂ}
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, deltaHat n l P x = Φ x)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hp : DifferentiableAt ℝ P r)
    (hf : DifferentiableAt ℝ Φ r) :
    deltaHat n l (pressureFlux P) r =
      (r : ℂ) * deriv Φ r + 2 * Φ r + 2 * (l : ℂ) ^ 2 * P r := by
  have hd : deriv (pressureFlux P) r =
      (r : ℂ) * Φ r + angularDenom n l r / (r : ℂ) * P r := by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    rw [← he r hr]
    unfold pressureFlux deltaHat angularDenom
    push_cast
    field_simp
    ring
  have h := pressure_elimination hn l he hr hp hf
  unfold delta1 at h
  rw [hd,show (delta1Coeff n l r : ℂ) = 2 * (r : ℂ) * (l : ℂ) ^ 2 / angularDenom n l r
      by simp [delta1Coeff,angularDenom]] at h
  have hq := angularDenom_ne hn l r
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  apply (sub_eq_iff_eq_add.mp h).trans
  field_simp
  unfold angularDenom
  ring

end PipePoiseuille
