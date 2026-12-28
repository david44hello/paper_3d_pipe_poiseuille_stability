-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JetSpace

/-!
# H¹ data for the transported Stokes flow in Appendix E

The field and its three weak derivatives occupy the first four entries of
`H2Data`. The remaining entries are zero. These conditions define a closed
complex subspace, so they persist under the Fourier transform in time.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

variable {Lz : ℝ}

/-- The H¹ jet with zeroes in the second derivative slots. -/
def TransportJet (Lz : ℝ) (h : H2Data Lz) : Prop :=
  (∀ i, HasWeakDerivPipe Lz i (h none) (h (some (i,none)))) ∧
    ∀ i j, h (some (i,some j)) = 0

private lemma TransportJet.regular_first (hL : 0 < Lz) {h : H2Data Lz} (hj : TransportJet Lz h) :
    InH1Pipe Lz (h none) ∧
    ∀ i : Fin 3, ∀ᵐ x ∂pipeMeasure Lz, h (some (i,none)) x = weakDerivPipe Lz i (h none) x := by
  have hu : InH1Pipe Lz (h none) := ⟨Lp.memLp _, fun i => ⟨_, hj.1 i⟩⟩
  exact ⟨hu, fun i => weak_unique hL (hj.1 i) (hu.weak i)⟩

lemma TransportJet.regular (hL : 0 < Lz) {h : H2Data Lz} (hj : TransportJet Lz h) :
    InH1Pipe Lz (h none) :=
  (hj.regular_first hL).1

lemma TransportJet.first (hL : 0 < Lz) {h : H2Data Lz} (hj : TransportJet Lz h) (i : Fin 3) :
    ∀ᵐ x ∂pipeMeasure Lz, h (some (i,none)) x = weakDerivPipe Lz i (h none) x :=
  (hj.regular_first hL).2 i

theorem TransportJet.norm (hL : 0 < Lz) {h : H2Data Lz} (hj : TransportJet Lz h) :
    ‖h‖ = normH1Pipe Lz (h none) := by
  have h₀ : ‖h none‖ = normL2Pipe Lz (h none) := pipe_norm_ae (ae_of_all _ fun _ => rfl)
  have h₁ (i : Fin 3) : ‖h (some (i,none))‖ = normL2Pipe Lz (weakDerivPipe Lz i (h none)) :=
    pipe_norm_ae (hj.first hL i)
  have hs : ‖h‖ ^ 2 = normH1Pipe Lz (h none) ^ 2 := by
    unfold normH1Pipe normGradL2Pipe
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Fintype.sum_prod_type,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp [Fintype.sum_option, h₀, h₁, hj.2]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hs

/-- The complex subspace of H¹ jets used for transport. -/
def transportJetSpace (Lz : ℝ) : Submodule ℂ (H2Data Lz) where
  carrier := {h | TransportJet Lz h}
  zero_mem' := by
    have hz : JetData Lz 0 := (jetSpace Lz).zero_mem
    exact ⟨hz.1, fun _ _ => rfl⟩
  add_mem' := by
    intro h k hh hk
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · exact weak_congr ((hh.1 i).add (hk.1 i))
        ((Lp.coeFn_add (h none) (k none)).mono fun x hx => hx.symm)
        ((Lp.coeFn_add (h (some (i,none))) (k (some (i,none)))).mono fun x hx => hx.symm)
    · rw [PiLp.add_apply, hh.2 i j, hk.2 i j, add_zero]
  smul_mem' := by
    intro c h hh
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · exact weak_congr ((hh.1 i).smul c)
        ((Lp.coeFn_smul c (h none)).mono fun x hx => hx.symm)
        ((Lp.coeFn_smul c (h (some (i,none)))).mono fun x hx => hx.symm)
    · rw [PiLp.smul_apply, hh.2 i j, smul_zero]

lemma transportJetSpace_closed (Lz : ℝ) : IsClosed (transportJetSpace Lz : Set (H2Data Lz)) := by
  have he : (transportJetSpace Lz : Set (H2Data Lz)) =
      (⋂ i, {h | HasWeakDerivPipe Lz i (h none) (h (some (i,none)))}) ∩
      ⋂ i, ⋂ j, {h | h (some (i,some j)) = 0} := by
    ext h
    simp only [mem_inter_iff, mem_iInter]
    rfl
  rw [he]
  exact (isClosed_iInter fun i => weak_closed i _ _).inter
    (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (PiLp.continuous_apply 2 _ (some (i,some j))) continuous_const)

/-- The time Fourier transform preserves the H¹ jet almost everywhere. -/
theorem transportJet_fourier {U : TimeL2 (H2Data Lz)}
    (hJ : ∀ᵐ t : ℝ, TransportJet Lz (U t)) :
    ∀ᵐ ξ : ℝ, TransportJet Lz ((𝓕 U) ξ) :=
  fourier_stays (transportJetSpace Lz) (transportJetSpace_closed Lz) (G := U) hJ

end PipePoiseuille
