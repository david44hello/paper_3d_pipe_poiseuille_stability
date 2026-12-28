-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixViscous

/-! First identity of Lemma E.2 at regular times. The complex field may have nonzero axial mean. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


/-- Differentiating in the Hilbert space and working against the velocity
gives the first energy identity on the time interval of a given solution. -/
theorem appendix_level1 {Lz ν σ T : ℝ} (hL : 0 < Lz)
    {V H : ℝ → PipeVelocity Lz}
    (ho : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
      DifferentiableAt ℝ V t ∧ InDomainLnu Lz (V t) ∧
      ∃ P, InH1Pipe Lz P ∧ ∀ᵐ x ∂pipeMeasure Lz,
        deriv V t x - (ν : ℂ) • weakLapPipe Lz (V t) x +
        (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (V t) x +
        mkSpace3C 0 0 (-2 * WfieldC (V t) x) + weakGradPipeC Lz P x =
        σ • V t x + H t x) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
      ∃ W Z : PipeScalar Lz,
        (∀ᵐ x ∂pipeMeasure Lz, W x = WfieldC (V t) x ∧ Z x = compZ_C (V t) x) ∧
        HasDerivAt (fun s => ‖V s‖ ^ 2)
          (2 * (σ * ‖V t‖ ^ 2 - ν * normGradL2Pipe Lz (V t) ^ 2 +
            2 * inner ℝ W Z + inner ℝ (V t) (H t))) t := by
  obtain ⟨A,hA⟩ := lift_map Lz
  obtain ⟨B,hB⟩ := axial_map Lz
  filter_upwards [ho] with t ht
  obtain ⟨hd,hu,P,hp,he⟩ := ht
  have hrep := (hA (V t) (V t) (ae_of_all _ fun _ => rfl)).and
    (hB (V t) (V t) (ae_of_all _ fun _ => rfl))
  refine ⟨_,_,hrep,?_⟩
  rw [← appendix_viscous_pairing hL hu hp hrep he]
  exact hd.hasDerivAt.norm_sq

end PipePoiseuille
