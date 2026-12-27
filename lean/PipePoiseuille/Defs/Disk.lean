-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Testing

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace
open Filter Topology

def axialComponent (f : Space3 → Space3) (x : Space3) : ℝ := f x 2
def axialRate (u : ℝ → Space3 → Space3) (t : ℝ) (x : Space3) : ℝ :=
  deriv (fun s => u s x) t 2

def interactions (Lz μ t : ℝ) (u : Space3 → Space3) (x : Space3) : Space3 :=
  let v := fluctuation Lz μ t u
  let m := axialMeanR Lz u
  Real.exp (-(μ * t)) • advect3R v v x + advect3R m v x + advect3R v m x

/-- The force is the axial complement of the weighted convection, up to
an overall sign. The three time signals bound the individual products. -/
def ProductSlices (Lz μ T : ℝ) (u : ℝ → Space3 → Space3) (p q r : TimeL2 ℝ)
    (F : TimeL2 (Lp Space3 2 (pipeMeasure Lz))) : Prop :=
  ∀ᵐ t : ℝ, if t ∈ Set.Ioo (0 : ℝ) T then
    let v := fluctuation Lz μ t (u t)
    let m := axialMeanR Lz (u t)
    ∃ P Q R : Lp Space3 2 (pipeMeasure Lz), ‖P‖ = ‖p t‖ ∧ ‖Q‖ = ‖q t‖ ∧ ‖R‖ = ‖r t‖ ∧
      ∀ᵐ x ∂pipeMeasure Lz,
        F t x = nonZeroAxialR Lz (weightedConvection μ t (u t)) x ∧
        P x = Real.exp (-(μ * t)) • advect3R v v x ∧
        Q x = advect3R m v x ∧ R x = advect3R v m x
  else F t = 0

def derivativeField (u : Space3 → Space3) (x : Space3) : PiLp 2 (fun _ : Fin 3 => Space3) :=
  WithLp.toLp 2 (fun i => partial3 i u x)

/-- The six spatial norms used for the low-regularity products. -/
def PhysicalLow (Lz μ T : ℝ) (u : ℝ → Space3 → Space3) (K R Z : ℝ) (g b v d : TimeL2 ℝ) : Prop :=
  ∀ᵐ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
    let w := fluctuation Lz μ t (u t)
    let m := axialMeanR Lz (u t)
    let D := derivativeField w
    let B := derivativeField m
    InH2Pipe Lz w ∧ MemLp w ∞ (pipeMeasure Lz) ∧ MemLp D 2 (pipeMeasure Lz) ∧ MemLp D 3 (pipeMeasure Lz) ∧
    MemLp m 6 (pipeMeasure Lz) ∧ MemLp B 2 (pipeMeasure Lz) ∧
    ‖g t‖ = normL2Pipe Lz D ∧ ‖b t‖ = normH2Pipe Lz w ∧ ‖v t‖ = normLinfPipe Lz w ∧
    ‖d t‖ = normLpPipe Lz 3 D ∧ normLpPipe Lz 6 m ≤ K * (R + Z) ∧ normL2Pipe Lz B ≤ K * (R + Z)

/-- The norms in time of spatial derivatives, Sobolev embeddings and
the three individual products in the H¹ route. The two mixed terms
pair L⁶ with L³ and L∞ with L², respectively. -/
def LowSpatial (Lz μ T : ℝ) (u : ℝ → Space3 → Space3) (K ν E₀ E₁ R Z F : ℝ) (p q r : TimeL2 ℝ) : Prop :=
  ∃ g b v d : TimeL2 ℝ,
    ‖g‖ ≤ ν ^ (-(1 / 2 : ℝ)) * E₀ ∧ ‖b‖ ≤ ν ^ (-(1 / 2 : ℝ)) * E₁ ∧
    F = ‖p‖ ∧ PhysicalLow Lz μ T u K R Z g b v d ∧
    (∀ᵐ t : ℝ, t ∉ Set.Ioo (0 : ℝ) T → p t = 0 ∧ q t = 0 ∧ r t = 0) ∧
    ∀ᵐ t : ℝ, ‖g t‖ ≤ E₁ ∧
      ‖v t‖ ^ 2 ≤ K ^ 2 * (‖g t‖ * ‖b t‖) ∧ ‖d t‖ ^ 2 ≤ K ^ 2 * (‖g t‖ * ‖b t‖)

end PipePoiseuille
