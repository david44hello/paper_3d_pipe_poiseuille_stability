-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighContinuity
public import PipePoiseuille.Proofs.StokesDataBuild
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Uniform H² estimate for the weighted fluctuation

Apply the stationary estimate where the forcing bound holds. Continuity
of the H² norm then gives the same bound up to both endpoints.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology

private lemma high_mul_sSup_le {T ν B : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hν : 0 < ν)
    (hc : ContinuousOn f (Icc 0 T))
    (hb : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ν * f t ≤ B) :
    ν * sSup (f '' Icc 0 T) ≤ B := by
  have hae : (fun t => min (f t) (B / ν)) =ᵐ[volume.restrict (Icc 0 T)] f := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hb] with t ht
    exact min_eq_left ((le_div_iff₀' hν).mpr ht)
  have he := Measure.eqOn_Icc_of_ae_eq volume hT.ne hae (hc.inf continuousOn_const) hc
  refine (le_div_iff₀' hν).mp (csSup_le ((nonempty_Icc.mpr hT.le).image f) ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact min_eq_left_iff.mp (he ht)

private lemma high_stokes_const_ge {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    3 * stokesKe Lz hL HL ≤ stokesConst Lz hL HL := by
  have hKe := stokesKe_ge_one Lz hL HL
  have hCp := stokesCp_nonneg Lz hL HL
  unfold stokesConst
  nlinarith [sq_nonneg Lz]

/-- The uniform Stokes estimate with the time derivative on the open interval
and the spatial norms on the closed interval. -/
theorem high_stokes_sup {Lz ν μ Tmax T H : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hforce : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (forcingField Lz μ u t) ≤ H)
    (hH : 0 ≤ H)
    (hdt : BddAbove ((fun t => normL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) '' Ioo 0 T)) :
    let w := fun t => fluctuation Lz μ t (u t)
    let dtW := fun t x => deriv (fun s => w s x) t
    ν * sSup ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T) ≤ stokesConst Lz hL HL *
      (sSup ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T) +
       sSup ((fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (w t))) '' Icc 0 T) +
       sSup ((fun t => normL2Pipe Lz (w t)) '' Icc 0 T) + H) := by
  intro w dtW
  let D t := normL2Pipe Lz (dtW t)
  let Z t := normL2Pipe Lz (weakDerivPipe Lz 2 (w t))
  let W t := normL2Pipe Lz (w t)
  have hZ : BddAbove (Z '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn
    (axial_fluctuation_normL2_continuousOn (μ := μ) hL hs hH2_cont ht.2)).bddAbove
  have hW : BddAbove (W '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn
    (fluctuation_normL2_continuousOn (μ := μ) hL hs ht.2)).bddAbove
  have hc := (high_H2_continuous (μ := μ) hL hs hH2_all hH2_cont).mono
    (Icc_subset_Ico_right ht.2)
  refine high_mul_sSup_le ht.1 hν hc ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hforce] with t htm hf
  have htc := Ioo_subset_Icc_self htm
  have hd := le_csSup hdt (mem_image_of_mem D htm)
  have hz := le_csSup hZ (mem_image_of_mem Z htc)
  have hw := le_csSup hW (mem_image_of_mem W htc)
  have hd0 : 0 ≤ D t := ENNReal.toReal_nonneg
  have hz0 : 0 ≤ Z t := ENNReal.toReal_nonneg
  have hw0 : 0 ≤ W t := ENNReal.toReal_nonneg
  have hKe : 0 ≤ stokesKe Lz hL HL := zero_le_one.trans (stokesKe_ge_one Lz hL HL)
  let S := sSup (D '' Ioo 0 T) + sSup (Z '' Icc 0 T) + sSup (W '' Icc 0 T) + H
  have hS : 0 ≤ S :=
    add_nonneg (add_nonneg (add_nonneg (hd0.trans hd) (hz0.trans hz)) (hw0.trans hw)) hH
  calc
    ν * normH2Pipe Lz (w t) ≤ stokesKe Lz hL HL *
        (D t + μ * W t + Z t + 2 * W t + normL2Pipe Lz (forcingField Lz μ u t)) :=
      high_stokes_slice hL HL hν hμ hs ⟨htm.1, htm.2.trans ht.2⟩
    _ ≤ stokesKe Lz hL HL * (3 * S) := by
      apply mul_le_mul_of_nonneg_left _ hKe
      unfold S
      linarith only [hd, hz, hw, hd0, hz0, hH, hf, mul_le_of_le_one_left hw0 hμ1]
    _ = 3 * stokesKe Lz hL HL * S := by ring
    _ ≤ stokesConst Lz hL HL * S :=
      mul_le_mul_of_nonneg_right (high_stokes_const_ge hL HL) hS

end PipePoiseuille
