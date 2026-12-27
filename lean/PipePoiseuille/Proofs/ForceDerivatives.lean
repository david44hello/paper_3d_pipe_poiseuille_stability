-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeTypes
public import PipePoiseuille.Proofs.AxisMomentum
public import PipePoiseuille.Proofs.ModalMomentum
public import PipePoiseuille.Proofs.Section2Algebra

/-!
# Estimates for the forcing in Proposition 2.3

The local identity for the Laplacian of the horizontal moment cancels
the divergence term in the first force. Only elementary component and
derivative comparisons are used after the cancellation.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology

lemma moment_derivative {R : ℝ → ℂ} {r : ℝ} (h : DifferentiableAt ℝ R r) :
    deriv (radialMoment R) r = R r + (r : ℂ) * deriv R r := by
  unfold radialMoment
  erw [((real_radius_deriv r).mul h.hasDerivAt).deriv]
  ring

lemma moment_laplacian (n : ℤ) (l : ℝ) {R T B : ℝ → ℂ} (h : C2rad R)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {D : ℂ}
    (he : D = (deriv (radialMoment R) r + Complex.I * (n : ℂ) * T r) / (r : ℂ) +
      Complex.I * (l : ℂ) * B r) :
    deltaHat n l (radialMoment R) r = (r : ℂ) * lapRadial n l R T r +
      2 * (D - Complex.I * (l : ℂ) * B r) := by
  have heq : pressureFlux (radialMoment R) =ᶠ[𝓝 r]
      (fun x : ℝ => (x : ℂ) * R x + (x : ℂ) * pressureFlux R x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [pressureFlux, moment_derivative (h.diff hx)]
    unfold pressureFlux
    ring
  have hd := ((real_radius_deriv r).mul (h.diff hr).hasDerivAt).add
    ((real_radius_deriv r).mul (flux_differentiable hr h).hasDerivAt)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  rw [he,moment_derivative (h.diff hr)]
  unfold lapRadial deltaHat
  erw [heq.deriv_eq, hd.deriv]
  unfold pressureFlux radialMoment
  field_simp
  ring

lemma divergence_weight {n : ℤ} (hn : n ≠ 0) (l r : ℝ) :
    ‖2 * (n : ℂ) ^ 2 / angularDenom n l r‖ ≤ 2 := by
  have h : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
  have hc : 2 * (n : ℂ) ^ 2 / angularDenom n l r =
      ((2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) := by
    simp [angularDenom]
  rw [hc,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ r ^ 2 * l ^ 2 by positivity]

private lemma radius_contraction {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (x : ℂ) :
    ‖(r : ℂ) * x‖ ≤ ‖x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le

private lemma axial_norm (l : ℝ) (x : ℂ) :
    ‖Complex.I * (l : ℂ) * x‖ = |l| * ‖x‖ := by
  simp [Real.norm_eq_abs]

theorem force_estimates {n : ℤ} {l ν C X : ℝ} {s : ℂ}
    {W U T Z R S B P D J F₁ A G H : ℝ → ℂ}
    (hn : n ≠ 0) (hl : l ≠ 0)
    (h : ModalMomentum n l ν s W U T Z (radialMoment R) S B P D J)
    (hf : LocalForcing n l (radialMoment R) B D F₁ A G H)
    (hder : ModeDerivatives n l C X R S B D)
    (hF : RadialL2 F₁) (hA : RadialL2 A) (hG : RadialL2 G) (hH : RadialL2 H) :
    radL2Norm F₁ ≤ C * X ∧ radL2Norm A ≤ C * X ∧
      radL2Norm H ≤ C * X ∧ |l| * radL2Norm G ≤ C * X := by
  obtain ⟨hrg,M,hM,hMx,hpt⟩ := hder
  have hR : C2rad R := hrg
  have ha : 0 < |l| := abs_pos.mpr hl
  have hbounds (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ‖F₁ r‖ ≤ 8 * ‖M r‖ ∧ ‖A r‖ ≤ 8 * ‖M r‖ ∧
      ‖H r‖ ≤ 8 * ‖M r‖ ∧ ‖G r‖ ≤ (8 / |l|) * ‖M r‖ := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hpt r hr
    obtain ⟨hA',hG',hH',hF'⟩ := hf r hr
    have hD := (h.2.2 r hr).2.2.2.2.2.1
    rw [moment_laplacian n l hR hr hD] at hA'
    have hL := (radius_contraction hr _).trans h₁
    have hd := (radius_contraction hr _).trans h₃
    have h0 := norm_nonneg (M r)
    refine ⟨?_,?_,?_,?_⟩
    · have he : F₁ r = (r : ℂ) * lapRadial n l R S r - (r : ℂ) * deriv D r := by
        rw [hF',hA']; ring
      rw [he]
      exact (norm_sub_le _ _).trans ((add_le_add hL hd).trans (by linarith only [h0]))
    · rw [hA']
      have hB : ‖D r - Complex.I * (l : ℂ) * B r‖ ≤ ‖M r‖ + ‖M r‖ :=
        (norm_sub_le _ _).trans (add_le_add h₂ ((axial_norm l _).le.trans h₄))
      apply (norm_add_le _ _).trans
      rw [norm_mul (2 : ℂ), Complex.norm_ofNat]
      linarith only [hL,hB,h0]
    · rw [hH']
      apply (norm_add_le _ _).trans
      rw [norm_mul (_ / _)]
      have hm := mul_le_mul (divergence_weight hn l r) h₂ (norm_nonneg _) zero_le_two
      linarith only [hd,hm,h0]
    · rw [hG', moment_derivative (hR.diff hr), div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
      have h₇ := (norm_add_le (R r) ((r : ℂ) * deriv R r)).trans
        (add_le_add le_rfl (radius_contraction hr _))
      linarith only [mul_le_mul_of_nonneg_left h₇ ha.le,h₅,h₆,h0]
  have hlast := radL2Norm_le_mul_of_pointwise (show 0 ≤ 8 / |l| by positivity)
    M G hM hG (fun r hr => (hbounds r hr).2.2.2)
  refine ⟨(radL2Norm_le_mul_of_pointwise (by norm_num) M F₁ hM hF (fun r hr => (hbounds r hr).1)).trans hMx,
    (radL2Norm_le_mul_of_pointwise (by norm_num) M A hM hA (fun r hr => (hbounds r hr).2.1)).trans hMx,
    (radL2Norm_le_mul_of_pointwise (by norm_num) M H hM hH (fun r hr => (hbounds r hr).2.2.1)).trans hMx, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm] at hlast
  exact hlast.trans hMx

theorem axis_force_estimates {l ν C X Y : ℝ} {s : ℂ} {R Z Ω F B G : ℝ → ℂ}
    (h : AxisMomentum l ν s R Z Ω F B G) (hd : AxiDerivatives l C X Y F B)
    (hg : RadialL2 G) :
    radL2Norm G ≤ C * |l| * X ∧ radL2Norm G ≤ C * Y := by
  obtain ⟨P,he⟩ := h
  obtain ⟨J,hj,hx,hy,hpt⟩ := hd
  have h₁ : radL2Norm G ≤ 2 * |l| * radL2Norm J := by
    refine radL2Norm_le_mul_of_pointwise (by positivity) J G hj hg ?_
    intro r hr
    obtain ⟨_,_,_,_,_,_,_,he'⟩ := he r hr
    obtain ⟨ha,hb⟩ := hpt r hr
    rw [he', axial_norm]
    have h₂ := (norm_sub_le _ _).trans (add_le_add ((axial_norm l (F r)).le.trans ha) hb)
    exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg l)).trans_eq (by ring)
  exact ⟨h₁.trans (by linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg l)]),h₁.trans hy⟩

end PipePoiseuille
