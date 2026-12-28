-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModePhysical
public import PipePoiseuille.Proofs.ModalTesting
public import PipePoiseuille.Proofs.Section3Uniform

/-!
# Very high modes on the viscous resolvent line (Appendix E.1)

The physical test gives the energy inequality for the original resolvent
solution. For νκ² ≥ 4 the modal dissipation absorbs both the shift and the
lift-up term. No smoothness of the forcing is needed.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory

variable {Lz ν : ℝ} {s : ℂ} {f u : Space3 → Space3C}

/-- Multiplication by the radius contracts the radial component in L²(r dr). -/
lemma modeHatR_moment_le (hL : 0 < Lz) (hu : MemLp u 2 (pipeMeasure Lz)) (n k : ℤ) :
    radL2Norm (fun r => (r : ℂ) * modeHatR Lz u n k r) ≤ radL2Norm (modeHatR Lz u n k) := by
  have hR : MemLp (modeHatR Lz u n k) 2 radialMeasure := by
    apply (coeff_finite hL (cylindrical_mem hu).1 n k).ae_eq
    filter_upwards [radial_unit] with r hr
    exact (hat_value _ hr).symm
  have hm : AEStronglyMeasurable (fun r : ℝ => (r : ℂ) * modeHatR Lz u n k r) radialMeasure :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul hR.aestronglyMeasurable
  rw [rad_norm hm, rad_norm hR.aestronglyMeasurable]
  apply ENNReal.toReal_mono hR.ne
  apply eLpNorm_mono_ae hm
  filter_upwards [radial_unit] with r hr
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le

/-- Very high mode absorption for the full velocity and its axial derivative. -/
theorem viscous_high_l2 (hL : 0 < Lz) (hn : 0 < ν) (hn1 : ν ≤ 1)
    (hs : s.re = -(c0Const * ν)) (hu : IsResolventSol Lz ν s f u)
    (n k : ℤ) (hk : k ≠ 0)
    (hhigh : 4 ≤ ν * ((max (|(n : ℝ)| - 1) 0) ^ 2 + (axialWave Lz k) ^ 2)) :
    modeNormL2 Lz u n k ≤ (1 / 2 : ℝ) * modeNormL2 Lz f n k ∧
    |axialWave Lz k| * modeNormL2 Lz u n k ≤ ν ^ (-(1 / 2 : ℝ)) * modeNormL2 Lz f n k := by
  obtain ⟨a, hG, hw, hf, hr, hz, _⟩ := physical_mode hL hu n hk
  have hG₀ : 0 ≤ a.G := by
    rw [hG]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ht : ModalTesting Lz ν (axialWave Lz k) s n (modeNormL2 Lz u n k)
      (modeNormL2 Lz f n k) (radL2Norm (modeHatR Lz u n k)) (radL2Norm (modeHatZ Lz u n k)) :=
    ⟨a, hG₀, hw, hf, hr, hz⟩
  obtain ⟨G, _, hcoerc, henergy⟩ := modal_energy ht
  have hc : c0Const ≤ 1 / 4 :=
    mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1)
  have hshift : c0Const * ν ≤ 1 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hc hn.le, hn1]
  have hκ : 4 ≤ ν * modeKappa n (axialWave Lz k) ^ 2 := by
    rw [modeKappa, Real.sq_sqrt (by positivity)]
    simpa only [Int.cast_abs] using hhigh
  have hl : |axialWave Lz k| ≤ modeKappa n (axialWave Lz k) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hlift : 2 * radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k) ≤
      modeNormL2 Lz u n k ^ 2 := by
    rw [modeNormL2, Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (radL2Norm (modeHatR Lz u n k) - radL2Norm (modeHatZ Lz u n k)),
      sq_nonneg (radL2Norm (modeHatTheta Lz u n k))]
  apply thm_3_8_regime1 hn hshift hκ (mode_norm_order hL u n k).1
    (mode_norm_order hL f n k).1 hl hcoerc
  rw [hs] at henergy
  linarith only [henergy, hlift]

/-- The two components needed in Appendix E.1 are bounded by the L² forcing. -/
theorem viscous_high_components (hL : 0 < Lz) (hn : 0 < ν) (hn1 : ν ≤ 1)
    (hs : s.re = -(c0Const * ν)) (hu : IsResolventSol Lz ν s f u)
    (n k : ℤ) (hk : k ≠ 0)
    (hhigh : 4 ≤ ν * ((max (|(n : ℝ)| - 1) 0) ^ 2 + (axialWave Lz k) ^ 2)) :
    radL2Norm (fun r => (r : ℂ) * modeHatR Lz u n k r) + radL2Norm (modeHatZ Lz u n k) ≤
      modeNormL2 Lz f n k := by
  obtain ⟨hR, _, hZ⟩ := component_le (Lz := Lz) u n k
  have hm := (modeHatR_moment_le hL hu.1.1.1.1 n k).trans hR
  linarith only [hm, hZ, (viscous_high_l2 hL hn hn1 hs hu n k hk hhigh).1]

/-- Very high mode resolvent estimate with the common H¹ forcing norm. -/
theorem viscous_high (hL : 0 < Lz) (hn : 0 < ν) (hn1 : ν ≤ 1)
    (hs : s.re = -(c0Const * ν)) (hu : IsResolventSol Lz ν s f u)
    (n k : ℤ) (hk : k ≠ 0)
    (hhigh : 4 ≤ ν * ((max (|(n : ℝ)| - 1) 0) ^ 2 + (axialWave Lz k) ^ 2)) :
    radL2Norm (fun r => (r : ℂ) * modeHatR Lz u n k r) + radL2Norm (modeHatZ Lz u n k) ≤
      4 * modeNormH1 Lz f n k := by
  refine (viscous_high_components hL hn hn1 hs hu n k hk hhigh).trans ?_
  obtain ⟨h₀, h₁, _⟩ := mode_norm_order hL f n k
  linarith only [h₀, h₁]

end PipePoiseuille
