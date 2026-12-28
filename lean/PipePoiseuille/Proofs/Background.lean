-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Background
public import PipePoiseuille.Proofs.AppendixDiskEigenvalue
public import PipePoiseuille.Proofs.AppendixWeakUnique

/-! # Supplying the disk bound and velocity uniqueness for the estimates -/

@[expose] public section
noncomputable section
namespace PipePoiseuille

variable {Lz : ℝ}

/-- Insert the proved numerical spectral gap into the linear estimates. -/
def LinearBackground.inputs (h : LinearBackground Lz) (hL : 0 < Lz) : LinearInputs Lz hL :=
  ⟨h.C_pde, h.constant_large, lambda1_disk_gt, h.stokes_at_two, h.orbit_exists,
    h.stokes_spectrum, h.smooth_extension, h.smooth_dense⟩

/-- Insert the energy proof of uniqueness for the whole competitor class. -/
def localTheoryOfExistence (hL : 0 < Lz) (h : LocalExistence Lz) : LocalTheory Lz :=
  ⟨1, ⟨zero_lt_one, le_rfl⟩, fun ν hn =>
    ⟨fun _ _ _ _ _ _ hv hu => WeakNS.strong_unique hL hn hv hu, h ν hn⟩⟩

end PipePoiseuille
