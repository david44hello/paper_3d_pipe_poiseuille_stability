-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.UpperFields
public import PipePoiseuille.Defs.Dynamics
public import PipePoiseuille.Proofs.OrbitEquation
public import PipePoiseuille.Proofs.CylindricalMaps
public import PipePoiseuille.Proofs.OrbitTransfer
public import PipePoiseuille.Proofs.ForcedCutoff

/-!
# Comparison of physical and transformed norms in heat subtraction
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

lemma localNorm_le {E : Type} [NormedAddCommGroup E] (T : ℝ) (u : TimeL2 E) : localNorm T u ≤ ‖u‖ := by
  unfold localNorm timeL2 timeLp
  rw [Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp u).ne
  exact (eLpNorm_mono_measure _ (Measure.restrict_le_self)).trans_eq
    (eLpNorm_norm _ (Lp.aestronglyMeasurable u))

/-- The time norm of a component is the local norm of its signal. -/
lemma component_local {Lz T : ℝ} {c : (Space3 → Space3C) → Space3 → ℂ} {P : PipeVelocity Lz →L[ℂ] PipeScalar Lz}
    (hP : RepresentsComponent Lz c P) (X : TimeL2 (PipeVelocity Lz)) :
    timeL2 T (fun t => normL2Pipe Lz (c (X t))) = localNorm T (P.compLp X) := by
  unfold localNorm timeL2 timeLp
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [P.coeFn_compLp X] with t ht
  rw [ht]
  exact (pipe_norm_ae (hP _ _ (ae_of_all _ fun _ => rfl))).symm

/-- The complex force has the norm of its physical entries. -/
theorem heat_force {Lz : ℝ} {F : TimeL2 (PipeJet Lz)} {H : TimeL2 (H2Data Lz)}
    (h : ∀ᵐ t : ℝ, ∀ i, ∀ᵐ x ∂pipeMeasure Lz, H t i x = -realToComplex (F t i x)) : ‖H‖ ≤ ‖F‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h] with t ht
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ht i] with x hx
  rw [hx,norm_neg,realToComplex_norm]

end PipePoiseuille
