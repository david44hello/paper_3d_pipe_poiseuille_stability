-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskAnalysis

/-!
# A nonzero smooth test function on the unit disk
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory

/-- A bump equal to one near the origin gives an admissible test for the disk Rayleigh quotient. -/
theorem disk_test_exists : ∃ φ : Space2 → ℝ, IsSmoothDiskTest φ ∧ normL2Disk φ ≠ 0 := by
  let φ : ContDiffBump (0 : Space2) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨φ, ⟨φ.contDiff, φ.rOut, φ.rOut_pos.le, by norm_num [φ], ?_⟩, ?_⟩
  · intro x hx
    apply φ.zero_of_le_dist
    rw [dist_zero_right]
    apply le_of_sq_le_sq _ (norm_nonneg x)
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hx
  · refine (ENNReal.toReal_pos ?_ (disk_memLp_two φ.continuous.continuousOn).eLpNorm_lt_top.ne).ne'
    intro hz
    have hae : (φ : Space2 → ℝ) =ᵐ[diskMeasure] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp hz
    have he : Set.EqOn φ (fun _ => 0) Disk :=
      Measure.eqOn_open_of_ae_eq (μ := volume) hae disk_isOpen φ.continuous.continuousOn
        continuousOn_const
    have hzero : φ 0 = 0 := he (by simp [Disk])
    exact one_ne_zero (φ.eventuallyEq_one.eq_of_nhds.symm.trans hzero)

end PipePoiseuille
