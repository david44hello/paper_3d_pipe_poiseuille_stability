-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace
open Filter Topology

/-- Space-time fields are extended by zero off the interval and pipe.
The wall uses coordinates (time, angle, axial position). -/
abbrev SlabScalar := Lp (α := ℝ × Space3) ℝ 2 volume
abbrev SlabTensor := Lp (α := ℝ × Space3) (PiLp 2 (fun _ : Fin 3 => Space3)) 2 volume

abbrev SlabLaw := SlabVector → SlabVector → SlabVector → SlabVector → SlabVector →
  SlabVector → SlabVector → SlabTensor → Prop

/-- Each space-time field is represented on the same subinterval of (0,T).
The gradient has three vector entries. Pressure is recorded before the
Stokes pressure is subtracted. All fields vanish outside the slab. -/
def flowSlab (Lz μ T : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ)
    (dir : Option (ℝ × Space3)) (bounds : ℝ → ℝ → Prop) : SlabLaw := fun v d l a r q h G =>
  let w := fun t => fluctuation Lz μ t (u t)
  ∃ b c : ℝ, 0 ≤ b ∧ b ≤ c ∧ c ≤ T ∧ bounds b c ∧ ∀ᵐ p : ℝ × Space3,
    if p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz then
      Observed dir p (fun y => w y.1 y.2) (v p) ∧
      Observed dir p (fun y => deriv (fun s => w s y.2) y.1) (d p) ∧
      Observed dir p (fun y => lap3R (w y.1) y.2) (l p) ∧
      Observed dir p (fun y => poiseuilleV y.2 • partial3 2 (w y.1) y.2) (a p) ∧
      Observed dir p (fun y => mkSpace3 0 0 (WfieldR (w y.1) y.2)) (r p) ∧
      Observed dir p (fun y => fluctuation Lz μ y.1 (grad3R (P y.1)) y.2) (q p) ∧
      Observed dir p (fun y => -fluctuation Lz μ y.1 (advect3R (u y.1) (u y.1)) y.2) (h p) ∧
      ∀ i, Observed dir p (fun y => partial3 i (w y.1) y.2) (G p i)
    else v p = 0 ∧ d p = 0 ∧ l p = 0 ∧ a p = 0 ∧ r p = 0 ∧ q p = 0 ∧ h p = 0 ∧ G p = 0

def along (e : ℝ × Space3) (w : Field) : Field := fun p => fderiv ℝ w p e
def tested (dir : Option (ℝ × Space3)) (w : Field) : Field :=
  match dir with
  | none => w
  | some e => along e w

/-- Positive endpoint data for the kinetic tests. -/
def kineticTrace (Lz t E : ℝ) (w : Field) : Prop :=
  Integrable (fun x => ‖w (t,x)‖ ^ 2) (pipeMeasure Lz) ∧
    E ^ 2 = ∫ x, ‖w (t,x)‖ ^ 2 ∂pipeMeasure Lz

/-- Spatial regularity of the tested velocity and existence of a periodic
pressure potential at positive times, including differentiated pressures. -/
def KineticSpatial (Lz μ b c : ℝ) (w : Field) (P : ℝ → Space3 → ℝ) (dir : Option (ℝ × Space3)) : Prop :=
  ∀ t ∈ Set.Ioo b c, ContDiffOn ℝ ∞ (fun x => tested dir w (t,x)) {x | radSq3 x ≤ 1} ∧
    ∃ p : Space3 → ℝ, ContDiffOn ℝ ∞ p {x | radSq3 x ≤ 1} ∧
      (∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) ∧ ∀ x ∈ PipeOpen,
        Observed dir (t,x) (fun y => fluctuation Lz μ y.1 (grad3R (P y.1)) y.2) (grad3R p x)

def kineticSlabLaw (Lz μ T : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ)
    (dir : Option (ℝ × Space3)) (i f : ℝ) : SlabLaw :=
  let w := fun p : ℝ × Space3 => fluctuation Lz μ p.1 (u p.1) p.2
  let z := tested dir w
  flowSlab Lz μ T u P dir (fun b c => 0 < b ∧ kineticTrace Lz b i z ∧ kineticTrace Lz c f z ∧
    KineticSpatial Lz μ b c w P dir)

/-- Stokes pressure and radial terms on the same interval as the physical velocity. -/
abbrev StokesLaw := SlabScalar → SlabVector → SlabTensor → SlabScalar → SlabLaw

def StokesBounds (Lz b c : ℝ) (w : Field) (Q : SlabScalar) (dQ : SlabVector)
    (M : SlabTensor) (N : SlabScalar) (G : SlabTensor) : Prop :=
  (∀ᵐ y : ℝ × Space3, M y = WithLp.toLp 2 (fun i : Fin 3 => (if i = 2 then (0 : ℝ) else y.2 i) • G y 2) ∧
    N y = y.2 0 * G y 2 0 + y.2 1 * G y 2 1) ∧
  ∀ᵐ t ∂volume.restrict (Set.Ioo b c), ContDiffOn ℝ ∞ (fun x => w (t,x)) {x | radSq3 x ≤ 1} ∧
    ∃ p : Space3 → ℝ, ContDiffOn ℝ ∞ p {x | radSq3 x ≤ 1} ∧
      (∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) ∧
      ∀ᵐ x ∂pipeMeasure Lz, Q (t,x) = p x ∧ dQ (t,x) = grad3R p x

def stokesLaw (Lz μ T : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ) : StokesLaw :=
  fun Q dQ M N v d l a r q h G => flowSlab Lz μ T u P none
    (fun b c => StokesBounds Lz b c (fun y => fluctuation Lz μ y.1 (u y.1) y.2) Q dQ M N G)
    v d l a r q h G

end PipePoiseuille
