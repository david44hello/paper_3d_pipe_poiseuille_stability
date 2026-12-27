-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PipeGraph
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The closed solenoidal space and the static solution operator
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {s : ℂ}

def gradients (Lz : ℝ) : Set (PipeVelocity Lz) :=
  {X | ∃ p : Space3 → ℂ, IsSmoothPeriodicPipe Lz p ∧
    ∀ᵐ x ∂pipeMeasure Lz, X x = grad3C p x}

def stateSpace (Lz : ℝ) : Submodule ℂ (PipeVelocity Lz) :=
  meanFree Lz ⊓ (Submodule.span ℂ (gradients Lz))ᗮ

lemma stateSpace_closed (Lz : ℝ) : IsClosed (stateSpace Lz : Set (PipeVelocity Lz)) :=
  (meanFree_closed Lz).inter (Submodule.isClosed_orthogonal _)

lemma state_iff (hL : 0 < Lz) {X : PipeVelocity Lz} {f : Space3 → Space3C}
    (he : ∀ᵐ x ∂pipeMeasure Lz, X x = f x) :
    X ∈ stateSpace Lz ↔ InHPipeC Lz f := by
  have hi (Y : PipeVelocity Lz) (p : Space3 → ℂ)
      (hy : ∀ᵐ x ∂pipeMeasure Lz, Y x = grad3C p x) :
      inner ℂ X Y = ∫ x in PipeFund Lz, inner ℂ (f x) (grad3C p x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,hy] with x hx hy'
    rw [hx,hy']
  constructor
  · intro h
    refine ⟨⟨(Lp.memLp X).ae_eq he,fun p hp => ?_⟩,(meanFree_iff hL he).mp h.1⟩
    have hm := pipe_continuous_l2 (gradient_continuous hp.1) Lz
    rw [← hi _ _ hm.coeFn_toLp]
    exact Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (show hm.toLp _ ∈ gradients Lz from ⟨p,hp,hm.coeFn_toLp⟩)) h.2
  · intro hf
    refine ⟨(meanFree_iff hL he).mpr hf.2,?_⟩
    have sub : Submodule.span ℂ (gradients Lz) ≤ (ℂ ∙ X)ᗮ := by
      apply Submodule.span_le.mpr
      rintro Y ⟨p,hp,hy⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [hi Y p hy]
      exact hf.1.2 p hp
    exact fun Y hy => inner_eq_zero_symm.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (sub hy))

/-- Extend the inverse to the ambient L² by projecting the input
onto the space of zero axial mean. -/
theorem inverse_on_pipe {hL : 0 < Lz} (H : LinearInputs Lz hL)
    (hν : 0 < ν) (hk : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0) :
    ∃ R : PipeVelocity Lz →L[ℂ] PipeVelocity Lz, ∀ (X : PipeVelocity Lz) (f : Space3 → Space3C),
      (∀ᵐ x ∂pipeMeasure Lz, X x = f x) → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
        ∃ v, IsResolventSol Lz ν s f v ∧ ∀ᵐ x ∂pipeMeasure Lz, R X x = v x := by
  obtain ⟨T,ht⟩ := static_inverse hL hν (stokes_to_positive hL hν (H.stokes_at_two ν hν))
  obtain ⟨D,hD⟩ := ht.pencil (ht.compact hL hν (pipe_rellich hL)) hk
  let P := (meanFree Lz).orthogonalProjectionOnto
  refine ⟨(meanFree Lz).subtypeL.comp (T.comp (D.comp P)),fun X f hx hf => ?_⟩
  have hX : X ∈ meanFree Lz := (meanFree_iff hL hx).mpr hf
  have hp : (P X).val = X := Submodule.starProjection_eq_self_iff.mpr hX
  apply ht.shift s (D (P X))
  rw [hD,hp]
  exact hx

end PipePoiseuille
