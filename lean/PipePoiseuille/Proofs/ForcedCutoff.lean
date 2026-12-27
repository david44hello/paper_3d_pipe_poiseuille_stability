-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Dynamics
public import PipePoiseuille.Proofs.OrbitGrowth

/-!
# The cost of the unit cutoff and the physical forcing
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

lemma realToComplex_norm (x : Space3) : ‖realToComplex x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,realToComplex,mkSpace3C,Complex.norm_real]

theorem force_bound {Lz μ T : ℝ} {u : RealFlow} {F : TimeL2 (Lp Space3 2 (pipeMeasure Lz))}
    {U H : TimeL2 (PipeVelocity Lz)} (hf : ForcedFields Lz μ T u F U H) : ‖H‖ ≤ ‖F‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf] with t ht
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ht.2] with x hx
  rw [hx,norm_neg,realToComplex_norm]

end PipePoiseuille
