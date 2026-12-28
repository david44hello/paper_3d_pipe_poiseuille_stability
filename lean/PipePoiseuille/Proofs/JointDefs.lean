-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Theorem13

/-! Appendix E. We use square sums equivalent to the two displayed energy norms. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set

def jointE0 (Lz ν σ : ℝ) (u : RealFlow) (T : ℝ) : ℝ :=
  let w := fun s => fluctuation Lz σ s (u s)
  Real.sqrt (2 * (sSup ((fun s => normL2Pipe Lz (w s)) '' Icc 0 T) ^ 2 +
    ν * timeL2 T (fun s => normGradL2Pipe Lz (w s)) ^ 2))

def jointE1 (Lz ν σ : ℝ) (u : RealFlow) (T : ℝ) : ℝ :=
  let w := fun s => fluctuation Lz σ s (u s)
  Real.sqrt (sSup ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T) ^ 2 +
    ν * timeL2 T (fun s => normH2Pipe Lz (w s)) ^ 2)

end PipePoiseuille
