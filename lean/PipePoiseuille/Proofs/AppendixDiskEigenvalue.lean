-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixDiskRadial
public import PipePoiseuille.Proofs.AppendixDiskTest
public import PipePoiseuille.Proofs.AppendixDiskSquare

/-!
# The numerical constant in the viscous weight

The polynomial supersolution gives a strict bound for the Rayleigh
infimum. In particular the numerical field of the linear background
record can always be supplied without any spectral input.
-/

@[expose] public section
namespace PipePoiseuille
open Set DiskRadial

/-- The first Dirichlet eigenvalue on the unit disk is at least 5.781. -/
theorem lambda1_disk_lower : (5781/1000 : ℝ) ≤ lambda1Disk := by
  obtain ⟨φ, hφ, hn⟩ := disk_test_exists
  apply le_csInf
  · exact ⟨_, φ, hφ, hn, rfl⟩
  rintro _ ⟨f, hf, hn, rfl⟩
  apply (le_div_iff₀ (sq_pos_of_ne_zero hn)).mpr
  refine disk_supersolution_bound hf p_smooth.contDiffOn ?_ (fun x _ => residual x)
  intro x hx
  apply p_pos
  exact ⟨by unfold z b radSq2; positivity,
    mul_le_of_le_one_right (by norm_num [b] : 0 ≤ b) (show radSq2 x ≤ 1 from hx)⟩

/-- The exact field `LinearInputs.lambda1_disk_gt`, now independent of that record. -/
theorem lambda1_disk_gt : (578 / 100 : ℝ) < lambda1Disk :=
  lt_of_lt_of_le (by norm_num) lambda1_disk_lower

end PipePoiseuille
