-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.WeakPressure
public import PipePoiseuille.Proofs.WeakDiffusion

/-!
# The weak Green identities on the pipe operator domain
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

theorem weak_green {Lz : ℝ} (hL : 0 < Lz) : PipeGreen Lz := by
  intro u hu
  exact ⟨weak_diffusion hL hu,weak_axial hL hu,fun _ hp => weak_pressure hL hu.2 hp⟩

end PipePoiseuille
