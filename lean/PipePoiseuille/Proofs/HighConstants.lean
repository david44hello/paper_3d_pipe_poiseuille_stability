-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskEnergy

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace


/-- Use a single coefficient for the direct roll test and the higher disk tests. -/
def highRollCost (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max HL.C_pde (8 * diskTestsConst Lz hL HL ^ 3)

lemma highRollCost_ge (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ highRollCost Lz hL HL :=
  HL.hC_pde.trans (le_max_left _ _)

def highCost (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max (4 * highRollCost Lz hL HL ^ 2) (max (Real.sqrt (agmonConst Lz)) (Lz ^ (-(1 / 2 : ℝ))))

def highSmall (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) (δ : ℝ) : ℝ :=
  min δ (8 * diskTestsConst Lz hL HL ^ 3)⁻¹

lemma highSmall_bounds (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) {δ : ℝ}
    (hd : 0 < δ ∧ δ ≤ 1) : 0 < highSmall Lz hL HL δ ∧ highSmall Lz hL HL δ ≤ 1 := by
  have h := diskTestsConst_ge_one Lz hL HL
  exact ⟨lt_min hd.1 (by positivity), (min_le_left _ _).trans hd.2⟩

lemma highSmall_roll {Lz : ℝ} {hL : 0 < Lz} {HL : LinearInputs Lz hL}
    {δ ν R : ℝ} (h : R ≤ highSmall Lz hL HL δ * ν) (hn : 0 < ν) :
    R ≤ δ * ν ∧ 8 * diskTestsConst Lz hL HL ^ 3 * R ≤ ν := by
  have h1 := diskTestsConst_ge_one Lz hL HL
  exact ⟨h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le),
    (le_inv_mul_iff₀ (by positivity)).mp (h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le))⟩

end PipePoiseuille
