-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PhysicalFredholm

/-!
# Compactness of the solution operator from compact Sobolev embedding
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

/-- Precompactness of a set bounded in H¹ with zero trace. -/
def PipeRellich (Lz : ℝ) : Prop :=
  ∀ C : ℝ, ∃ K : Set (PipeVelocity Lz), IsCompact K ∧
    ∀ u : Space3 → Space3C, InH10Pipe Lz u → normL2Pipe Lz u ≤ C → normGradL2Pipe Lz u ≤ C →
      ∀ X : PipeVelocity Lz, (∀ᵐ x ∂pipeMeasure Lz, X x = u x) → X ∈ K

theorem AtTwo.compact {Lz ν : ℝ} {T : MeanField Lz →L[ℂ] MeanField Lz}
    (hL : 0 < Lz) (hν : 0 < ν) (ht : AtTwo Lz ν T) (hc : PipeRellich Lz) :
    IsCompactOperator T := by
  obtain ⟨K,hK,hb⟩ := hc (max 1 (Real.sqrt (1 / ν)))
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
    ⟨Metric.closedBall 0 1,Metric.closedBall_mem_nhds _ zero_lt_one,Subtype.val ⁻¹' K,
      (meanFree_closed Lz).isClosedEmbedding_subtypeVal.isCompact_preimage hK,?_⟩
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨u,hu,he⟩ := ht X
  obtain ⟨h₁,h₂⟩ := positive_estimate hL hν (Lp.memLp _) hu.sobolev
  have hn : normL2Pipe Lz X.val ≤ 1 := by
    rw [← pipe_norm_ae (v := X.val) (f := X.val) (ae_of_all _ fun _ => rfl)]
    rw [Metric.mem_closedBall,dist_zero_right] at hX
    exact hX
  refine hb u hu.1.2.1 ((h₁.trans hn).trans (le_max_left _ _)) ?_ _ he
  apply le_trans _ (le_max_right _ _)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀' hν]
  exact h₂.trans (by simpa using pow_le_pow_left₀ (by exact ENNReal.toReal_nonneg) hn 2)

end PipePoiseuille
