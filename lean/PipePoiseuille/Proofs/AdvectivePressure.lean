-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DriftFields
public import PipePoiseuille.Defs.Energy

/-!
# Advective pressure in Lemma 4.4

The identity for the pressure only involves the radial component of the
axial derivative. Orthogonal projection gives the full-velocity estimate,
while the pressure identity yields the sharper component estimate.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

theorem advective_pressure_identity (w : AdvectiveTest)
    (hwork : inner ℝ (-w.adv + (2 : ℝ) • w.lift) w.dq = -4 * inner ℝ w.dz w.q) :
    ‖w.dq‖ ^ 2 = -4 * inner ℝ w.dz w.q + inner ℝ w.h w.dq := by
  have ht := w.helmholtz
  rw [inner_sub_left, inner_add_left, hwork, real_inner_self_eq_norm_sq] at ht
  linarith only [ht]

theorem advective_pressure {Lz D H : ℝ} (w : AdvectiveTest)
    (hwork : inner ℝ (-w.adv + (2 : ℝ) • w.lift) w.dq = -4 * inner ℝ w.dz w.q)
    (hpoinc : |inner ℝ w.dz w.q| ≤ Lz * ‖w.dz‖ * ‖w.dq‖) (hL : 0 < Lz)
    (hd : ‖w.dz‖ ≤ D) (hh : ‖w.h‖ ≤ H) : ‖w.dq‖ ≤ 4 * Lz * D + H := by
  have hd0 := (norm_nonneg _).trans hd
  have hh0 := (norm_nonneg _).trans hh
  rcases (norm_nonneg w.dq).eq_or_lt with he | hp
  · rw [← he]
    positivity
  have h1 : -inner ℝ w.dz w.q ≤ Lz * D * ‖w.dq‖ := by
    have h0 := (neg_le_abs (inner ℝ w.dz w.q)).trans hpoinc
    have hmul : Lz * ‖w.dz‖ * ‖w.dq‖ ≤ Lz * D * ‖w.dq‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hL.le) hp.le
    exact h0.trans hmul
  have h2 := (real_inner_le_norm w.h w.dq).trans (mul_le_mul_of_nonneg_right hh hp.le)
  apply le_of_mul_le_mul_right _ hp
  linarith only [advective_pressure_identity w hwork, h1, h2]

private lemma projected_norm (x y : SlabVector) (h : inner ℝ (x - y) y = 0) :
    ‖x - y‖ ≤ ‖x‖ := by
  have hs : ‖x - y‖ ^ 2 = inner ℝ (x - y) x := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, h, sub_zero]
  rcases (norm_nonneg (x - y)).eq_or_lt with he | hp
  · exact he.ge.trans (norm_nonneg _)
  exact le_of_mul_le_mul_left (by rw [← sq, hs]; exact real_inner_le_norm _ _) hp

private lemma norm_velocity_parts {ν μ : ℝ} (hn : 0 < ν) (hm : 0 ≤ μ)
    (A v : SlabVector) :
    ‖-ν • A + μ • v‖ ≤ ν * ‖A‖ + μ * ‖v‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos hn, abs_of_nonneg hm]

private lemma norm_terms (x y z : SlabVector) :
    ‖-x + (2 : ℝ) • y + z‖ ≤ ‖x‖ + 2 * ‖y‖ + ‖z‖ := by
  apply (norm_add_le _ _).trans
  exact add_le_add (by simpa [norm_smul] using norm_add_le (-x) ((2 : ℝ) • y)) le_rfl

theorem time_derivative_estimates {law : StokesLaw} {Lz C ν μ H₂ V G R D H T Tᵣ : ℝ}
    (hL : 0 < Lz) (hn : 0 < ν) (hm : 0 ≤ μ) (hh2 : 0 ≤ H₂)
    (data : AdvectiveData law C ν H₂ V G R D H T Tᵣ)
    (heq : DriftEquation Lz law ν μ) :
    T ≤ (C + 8 * Lz) * (ν * H₂ + μ * V + G + R + H) ∧
    Tᵣ ≤ (C + 8 * Lz) * (ν * H₂ + μ * V + D + R + H) := by
  obtain ⟨K,w,hk,hc,hrep,ha,hv,hg,hr,hgz,hd,hh,ht,htr⟩ := data
  obtain ⟨heq',hwork,hpoinc⟩ := heq hrep
  have hproj : w.dt = -ν • w.A + μ • w.v + ((-w.adv + (2 : ℝ) • w.lift + w.h) - w.dq) := by
    have hh' := heq'
    have hdt := sub_eq_iff_eq_add.mp (eq_sub_of_add_eq (eq_sub_of_add_eq hh'))
    rw [hdt]
    module
  have hk0 := zero_le_one.trans hk
  have hv0 := (norm_nonneg _).trans hv
  have hg0 := (norm_nonneg _).trans hg
  have hr0 := (norm_nonneg _).trans hr
  have hd0 := (norm_nonneg _).trans hd
  have hh0 := (norm_nonneg _).trans hh
  have hl := (norm_velocity_parts hn hm w.A w.v).trans
    (add_le_add (mul_le_mul_of_nonneg_left ha hn.le) (mul_le_mul_of_nonneg_left hv hm))
  have hcost : ∀ Z, 0 ≤ Z → 2 * (ν * (K * H₂) + μ * V + Z + 2 * R + H + (4 * Lz * Z + H)) ≤
      (C + 8 * Lz) * (ν * H₂ + μ * V + Z + R + H) := by
    intro Z hz
    have h₂ : 0 ≤ 10 * K * (ν * H₂ + μ * V) + 12 * K * Z + 12 * K * (R + H) -
        (2 * μ * V + 2 * Z + 4 * R + 4 * H) := by
      have hx := mul_le_mul_of_nonneg_right hk
        (by positivity : 0 ≤ 2 * (μ * V + Z) + 4 * (R + H))
      have hpos : 0 ≤ K * (10 * ν * H₂ + 8 * μ * V + 10 * Z + 8 * (R + H)) := by positivity
      linarith only [hx, hpos]
    have hLz : 8 * Lz * Z ≤ 8 * Lz * (ν * H₂ + μ * V + Z + R + H) := by
      have hpos : 0 ≤ 8 * Lz * (ν * H₂ + μ * V + R + H) := by positivity
      linarith only [hpos]
    linarith only [h₂, hLz, mul_nonneg hk0 (mul_nonneg hm hv0), mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ ν * H₂ + μ * V + Z + R + H)]
  constructor
  · rw [hproj] at ht
    have h₁ := ht.trans ((norm_add_le _ _).trans (add_le_add hl
      ((projected_norm _ _ w.helmholtz).trans (norm_terms _ _ _))))
    have hpos : 0 ≤ ν * (K * H₂) + μ * V + G + 2 * R + H + 2 * (4 * Lz * G + H) := by positivity
    linarith only [h₁, hg, hr, hh, hpos, hcost G hg0]
  · have hq := advective_pressure w hwork hpoinc hL hd hh
    have hgz' : ‖slabRZ w.adv‖ ≤ D := by rwa [slabRZ_norm_eq]
    have htr' : Tᵣ ≤ 2 * ‖slabRZ w.dt‖ := by rwa [slabRZ_norm_eq]
    have he : slabRZ (-w.adv + (2 : ℝ) • w.lift + w.h) =
        -slabRZ w.adv + (2 : ℝ) • slabRZ w.lift + slabRZ w.h := by
      rw [map_add, map_add, map_neg, map_smul]
    rw [hproj, map_add, map_sub, he] at htr'
    have h₁ := (norm_add_le _ _).trans (add_le_add
      ((slabRZ_contraction _).trans hl)
      ((norm_sub_le _ _).trans (add_le_add (norm_terms (slabRZ w.adv) (slabRZ w.lift) (slabRZ w.h))
        ((slabRZ_contraction _).trans hq))))
    linarith only [htr', h₁, hgz', (slabRZ_contraction _).trans hr, (slabRZ_contraction _).trans hh, hcost D hd0]

end PipePoiseuille
