-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeTypes
public import PipePoiseuille.Proofs.RadialLinear

/-!
# Meridional equation from axisymmetric momentum

The divergence relations for the velocity and its Laplacian express
the axial equation in radial fluxes. Differentiating this relation
eliminates pressure and cancels the two derivatives of the shear.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology

lemma radialDivergence_deriv {R : ℝ → ℂ} (hrg : C2rad R) (l : ℝ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radialDivergence R) (deltaAxi l R r + (l : ℂ) ^ 2 * R r) r := by
  have h1 := (hrg.diff hr).hasDerivAt
  have hd : ContDiffOn ℝ 1 (deriv R) (Ioo 0 1) :=
    ContDiffOn.deriv_of_isOpen hrg isOpen_Ioo le_rfl
  have h2 := ((hd.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have h₃ := h2.add (h1.div (real_radius_deriv r) hr0)
  convert h₃ using 1
  · rfl
  unfold deltaAxi deltaHat
  erw [((real_radius_deriv r).mul h2).deriv]
  push_cast
  field_simp
  ring

private lemma profileDeriv (r : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - (x : ℂ) ^ 2) (-(2 * (r : ℂ))) r := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
    (((real_radius_deriv r).pow 2).const_sub (1 : ℂ))

private lemma differentiate_axial {l ν : ℝ} {s : ℂ} {R Ω B P : ℝ → ℂ}
    (hR : C2rad R) (hΩ : C2rad Ω)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.I * (l : ℂ) * B r =
      -(s * radialDivergence R r) + (ν : ℂ) * radialDivergence Ω r -
      Complex.I * (l : ℂ) * profileTimes (radialDivergence R) r -
      2 * Complex.I * (l : ℂ) * ((r : ℂ) * R r) - (l : ℂ) ^ 2 * P r)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hp : DifferentiableAt ℝ P r) (hb : DifferentiableAt ℝ B r) :
    Complex.I * (l : ℂ) * deriv B r =
      -s * (deltaAxi l R r + (l : ℂ) ^ 2 * R r) +
      (ν : ℂ) * (deltaAxi l Ω r + (l : ℂ) ^ 2 * Ω r) -
      Complex.I * (l : ℂ) * (1 - (r : ℂ) ^ 2) * (deltaAxi l R r + (l : ℂ) ^ 2 * R r) -
      (l : ℂ) ^ 2 * deriv P r := by
  have hd := radialDivergence_deriv hR l hr
  have hΩ' := radialDivergence_deriv hΩ l hr
  have h₁ := (hd.const_mul s).neg.add (hΩ'.const_mul (ν : ℂ))
  have h₂ := h₁.sub (((profileDeriv r).mul hd).const_mul (Complex.I * (l : ℂ)))
  have h₃ := h₂.sub (((real_radius_deriv r).mul (hR.diff hr).hasDerivAt).const_mul
    (2 * Complex.I * (l : ℂ)))
  have h₄ := h₃.sub (hp.hasDerivAt.const_mul ((l : ℂ) ^ 2))
  have h₅ := h₄.congr_of_eventuallyEq (f₁ := fun x => Complex.I * (l : ℂ) * B x)
    (by filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using he x hx)
  rw [(hb.hasDerivAt.const_mul (Complex.I * (l : ℂ))).unique h₅]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  unfold radialDivergence
  field_simp
  ring

theorem momentum_to_meridional {l ν : ℝ} {s : ℂ} {R Z Ω F B G : ℝ → ℂ}
    (hl : l ≠ 0) (hR : IsRadialStrongZero R) (hΩ : IsRadialStrongZero Ω)
    (h : AxisMomentum l ν s R Z Ω F B G) :
    MeridionalODE l ν (s / (Complex.I * (l : ℂ)) + 1) Ω R G := by
  obtain ⟨P,h⟩ := h
  have hL : (Complex.I * (l : ℂ)) ^ 2 = -(l : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  have he (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : Complex.I * (l : ℂ) * B r =
      -(s * radialDivergence R r) + (ν : ℂ) * radialDivergence Ω r -
      Complex.I * (l : ℂ) * profileTimes (radialDivergence R) r -
      2 * Complex.I * (l : ℂ) * ((r : ℂ) * R r) - (l : ℂ) ^ 2 * P r := by
    obtain ⟨_,_,_,hb,_,hdiv,hlap,_⟩ := h r hr
    rw [hb]
    unfold profileTimes
    linear_combination s * hdiv - (ν : ℂ) * hlap +
      Complex.I * (l : ℂ) * (1 - (r : ℂ) ^ 2) * hdiv + P r * hL
  intro r hr
  obtain ⟨hp,hb,hF,_,hOm,_,_,hg⟩ := h r hr
  have hB := differentiate_axial hR.2.2.2.2 hΩ.2.2.2.2 he hr hp hb
  have hG : G r = -(l : ℂ) ^ 2 * F r - Complex.I * (l : ℂ) * deriv B r := by
    linear_combination hg + F r * hL
  refine ⟨?_,hOm⟩
  rw [hG,hF,hB,hOm,profileTimes, mul_sub (Complex.I * (l : ℂ)), mul_add, mul_div_cancel₀ _
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)), Complex.ofReal_pow]
  ring

end PipePoiseuille
