-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Dynamics
public import PipePoiseuille.Defs.Testing

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace
open Filter Topology

def selectRZ (x v : Space3) : Space3 :=
  mkSpace3 (compR_R (fun _ => v) x) 0 (v 2)

def slabRZNorm (v : SlabVector) : ℝ :=
  (eLpNorm (fun y : ℝ × Space3 => selectRZ y.2 (v y)) 2 volume).toReal

/-- Weak Helmholtz projection and product rules on the whole time interval. -/
structure AdvectiveTest where
  v : SlabVector
  dt : SlabVector
  lap : SlabVector
  G : SlabTensor
  A : SlabVector
  h : SlabVector
  adv : SlabVector
  lift : SlabVector
  q : SlabScalar
  dq : SlabVector
  dz : SlabScalar
  radialDz : SlabTensor
  helmholtz : inner ℝ ((-adv + (2 : ℝ) • lift + h) - dq) dq = 0

def AdvectiveData (law : StokesLaw) (C ν H₂ V G R D H T Tᵣ : ℝ) : Prop :=
  ∃ (K : ℝ) (w : AdvectiveTest), 1 ≤ K ∧ 12 * K ≤ C ∧
    law w.q w.dq w.radialDz w.dz w.v w.dt w.lap w.adv w.lift (w.dq + ν • (w.A + w.lap)) w.h w.G ∧
    ‖w.A‖ ≤ K * H₂ ∧ ‖w.v‖ ≤ V ∧ ‖w.adv‖ ≤ G ∧ ‖w.lift‖ ≤ R ∧
    slabRZNorm w.adv ≤ D ∧ ‖w.dz‖ ≤ D ∧ ‖w.h‖ ≤ H ∧ T ≤ ‖w.dt‖ ∧ Tᵣ ≤ 2 * slabRZNorm w.dt

/-- Velocity, pressure gradient and derivative fields on a positive subinterval
away from zero. The same data apply to a differentiated equation. -/
structure KineticSlab (ν μ : ℝ) where
  v : SlabVector
  dt : SlabVector
  lap : SlabVector
  adv : SlabVector
  lift : SlabVector
  gradP : SlabVector
  h : SlabVector
  G : SlabTensor
  initial : ℝ
  final : ℝ

/-- Tests on two families of subintervals. Endpoints give the maximum and final
time. For the velocity and its axial derivative Lean bounds the work of the lift
term by B times the given factor. For the time derivative the component pairing
is an input. -/
def KineticData (law : ℝ → ℝ → SlabLaw) (factor : Option ℝ) (C ν μ a V B H Y : ℝ) : Prop :=
  ∃ (K : ℝ) (s t : ℕ → KineticSlab ν μ) (A Z : ℝ), 1 ≤ K ∧ 32 * K ^ 2 ≤ C ∧ (∀ D ∈ factor, D ≤ K) ∧
    Tendsto (fun j => (s j).final ^ 2) atTop (𝓝 A) ∧
    Tendsto (fun j => ‖(t j).G‖ ^ 2) atTop (𝓝 Z) ∧ Y ≤ 2 * (A + ν * Z) ∧
    ∀ w ∈ ({s,t} : Set (ℕ → KineticSlab ν μ)), ∃ i : ℝ, i ≤ K ^ 2 * a ^ 2 ∧
      Tendsto (fun j => (w j).initial ^ 2) atTop (𝓝 i) ∧
      ∀ j, law (w j).initial (w j).final (w j).v (w j).dt (w j).lap (w j).adv (w j).lift (w j).gradP (w j).h (w j).G ∧
        ‖(w j).v‖ ≤ V ∧ ‖(w j).h‖ ≤ H ∧
        (factor = none → slabRZNorm (w j).v ^ 2 ≤ 2 * B)

end PipePoiseuille
