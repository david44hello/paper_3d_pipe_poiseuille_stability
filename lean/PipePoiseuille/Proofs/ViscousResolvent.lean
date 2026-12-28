-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ViscousAxis
public import PipePoiseuille.Proofs.ViscousForcing
public import PipePoiseuille.Proofs.ViscousHigh
public import PipePoiseuille.Proofs.ViscousNonaxis
public import PipePoiseuille.Proofs.ViscousSum

/-!
# Appendix E. Uniform resolvent estimate for purely axial forcing

On the viscous line the two low-frequency estimates and high-frequency
absorption give one bound for every nonzero axial frequency. Summation
and density then give the estimate for mean-zero H¹ data on the pipe.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory

/-- The axial frequency in the reduced forces cancels the denominator in
the non-axisymmetric recovery estimate. -/
private lemma viscous_nonaxis_box (cwz : CWZ2023Inputs) {Lz ν : ℝ} (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (hν : 0 < ν) (hv : ν ≤ nu0Of cwz Lz)
    {s : ℂ} (hs : s.re = -(c0Const * ν)) {f u : Space3 → Space3C}
    (hf : IsSmoothPeriodicPipe Lz f) (ha : ∀ x, f x 0 = 0 ∧ f x 1 = 0)
    (hu : IsResolventSol Lz ν s f u) {n k : ℤ} (hn : n ≠ 0) (hk : k ≠ 0)
    (hbox : ν * modeKappa n (axialWave Lz k) ^ 2 ≤ 4) :
    radL2Norm (fun r => (r : ℂ) * modeHatR Lz u n k r) + radL2Norm (modeHatZ Lz u n k) ≤
      4 * ViscousNonaxis.modalConstant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * modeNormH1 Lz f n k := by
  obtain ⟨W, W₁, U, d⟩ := ViscousForcing.nonaxis hL HL hν hu hf ha hn hk
  have hl : axialWave Lz k ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) (axial_wave_abs_ge hL hk))
  rw [d.moment]
  have h := ViscousNonaxis.box_mode cwz hL hn hk hν hv hbox hs.ge
    d.hW d.hW₁ d.hU d.hF₁ d.hF₂ d.ode d.wall d.deriv_wall d.match_wall d.axial
  have hC := ViscousNonaxis.modalConstant_pos cwz hL
  exact (h.trans (mul_le_mul_of_nonneg_left (d.div_bound hl) (by positivity))).trans_eq (by ring)

/-- Uniform viscous-line bound for the radial moment and axial velocity
under mean-zero, purely axial H¹ forcing. -/
theorem viscous_resolvent (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ν : ℝ, 0 < ν → ν ≤ nu0Of cwz Lz →
      ∀ s : ℂ, s.re = -(c0Const * ν) → ∀ f u : Space3 → Space3C,
      InH1Pipe Lz f → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      (∀ᵐ x ∂pipeMeasure Lz, f x 0 = 0 ∧ f x 1 = 0) → IsResolventSol Lz ν s f u →
      normL2Pipe Lz (WfieldC u) + normL2Pipe Lz (compZ_C u) ≤
        K * ν ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f := by
  let C := max 4 (max (4 * ViscousAxis.constant cwz Lz) (4 * ViscousNonaxis.modalConstant cwz Lz))
  have h₄ : 4 ≤ C := le_max_left _ _
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) h₄
  refine ⟨2 * C, by linarith only [h₄], ?_⟩
  intro ν hν hv s hs f u hf hm ha hu
  have hv1 : ν ≤ 1 := hv.trans (nu0Of_pos_and_lt_one cwz hL HL).2.le
  have hpow : 1 ≤ ν ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hν.le, one_le_inv₀ (Real.rpow_pos_of_pos hν _)]
    exact Real.rpow_le_one hν.le hv1 (by norm_num)
  rw [mul_assoc 2 C]
  refine ViscousSum.resolvent hL HL cwz hν hv hs (by positivity) ?_ hf hm ha hu
  intro F V hF hmean hax hV n k hk
  obtain ⟨h₀, h₁, _⟩ := mode_norm_order hL F n k
  have hN := h₀.trans h₁
  rcases le_total 4 (ν * ((max (|(n : ℝ)| - 1) 0) ^ 2 + (axialWave Lz k) ^ 2)) with hh | hb
  · exact (viscous_high hL hν hv1 hs hV n k hk hh).trans
      (mul_le_mul_of_nonneg_right (h₄.trans (le_mul_of_one_le_right hC.le hpow)) hN)
  by_cases hn : n = 0
  · subst n
    have hl : ν * (axialWave Lz k) ^ 2 ≤ 4 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hν.le).trans hb
    have hA : 4 * ViscousAxis.constant cwz Lz ≤ C :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact (viscous_axis cwz hL HL hν hv hs (hF.h1 hL) hV hmean hk hl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) hN)
  · have hbox : ν * modeKappa n (axialWave Lz k) ^ 2 ≤ 4 := by
      rw [modeKappa, Real.sq_sqrt (by positivity)]
      simpa only [Int.cast_abs] using hb
    have hB : 4 * ViscousNonaxis.modalConstant cwz Lz ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact (viscous_nonaxis_box cwz hL HL hν hv hs hF hax hV hn hk hbox).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) hN)

end PipePoiseuille
