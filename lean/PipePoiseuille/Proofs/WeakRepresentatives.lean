-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Representatives

/-!
# Extensionality of weak derivatives on the pipe
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {u v : Space3 → Space3C} {Lz : ℝ}

lemma weak_derivative_ae (i : Fin 3) (he : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) :
    weakDerivPipe Lz i u = weakDerivPipe Lz i v := by
  have hp : HasWeakDerivPipe Lz i u = HasWeakDerivPipe Lz i v := by
    funext g
    have hmem : MemLp u 2 (pipeMeasure Lz) ↔ MemLp v 2 (pipeMeasure Lz) :=
      memLp_congr_ae he
    have hi (φ : Space3 → ℝ) : (∫ x in PipeFund Lz, partial3 i φ x • u x) =
        ∫ x in PipeFund Lz, partial3 i φ x • v x := by
      apply integral_congr_ae
      filter_upwards [he] with x hx using congrArg (partial3 i φ x • ·) hx
    simp only [HasWeakDerivPipe,hmem,hi]
  classical
  let pick := fun p : (Space3 → Space3C) → Prop =>
    if h : ∃ g, p g then Classical.choose h else (0 : Space3 → Space3C)
  exact congrArg pick hp

end PipePoiseuille
