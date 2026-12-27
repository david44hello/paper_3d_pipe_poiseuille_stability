-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.UpperFields
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace
open Filter Topology

/-- The weighted strong trajectory V with the force switched off at time T.
It continues for all positive times. The derivative can jump at T. -/
def ForcedOrbit (Lz ν μ T : ℝ) (V U H : ℝ → PipeVelocity Lz) : Prop :=
  ContinuousOn V (Set.Ici 0) ∧
    (∀ s, 0 < s → s ≠ T → DifferentiableAt ℝ V s) ∧
    IntegrableOn (fun s => 2 * inner ℝ (V s) (deriv V s)) (Set.Ioc (0 : ℝ) 1) ∧
    ∀ᵐ s : ℝ, (s ≤ 0 → U s = 0 ∧ H s = 0) ∧ (0 < s → V s = U s ∧ InDomainLnu Lz (U s) ∧ InHPipeC Lz (U s) ∧
      (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H s) x = 0) ∧
      ∃ P, InH1Pipe Lz P ∧ IsAxialPeriodic Lz P ∧ ∀ᵐ x ∂pipeMeasure Lz, deriv V s x - (ν : ℂ) • weakLapPipe Lz (U s) x +
        (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
        weakGradPipeC Lz P x = μ • U s x + H s x)

def localNorm {E : Type} [NormedAddCommGroup E] (T : ℝ) (w : TimeL2 E) :=
  timeL2 T (fun t => ‖w t‖)

def realToComplex (x : Space3) : Space3C := mkSpace3C (x 0) (x 1) (x 2)

/-- On (0,T) the trajectory is the weighted physical fluctuation. The force
is the projected convection with its sign. -/
def ForcedFields (Lz μ T : ℝ) (u : RealFlow) (F : ℝ → Lp Space3 2 (pipeMeasure Lz))
    (U H : ℝ → PipeVelocity Lz) : Prop :=
  ∀ᵐ s : ℝ, (s ∈ Set.Ioo (0 : ℝ) T → ∀ᵐ x ∂pipeMeasure Lz, U s x = realToComplex (fluctuation Lz μ s (u s) x)) ∧
    ∀ᵐ x ∂pipeMeasure Lz, H s x = -realToComplex (F s x)

/-- The physical fluctuation continues as a strong solution of the linear
equation with the truncated nonlinear force. No transform is assumed. -/
def ForcedResponse (u : RealFlow) (Lz ν μ T a Vrz V : ℝ) (F : TimeL2 (Lp Space3 2 (pipeMeasure Lz))) : Prop :=
  ∃ (V₀ : ℝ → PipeVelocity Lz) (U H : TimeL2 (PipeVelocity Lz)), ‖V₀ 0‖ ≤ a ∧
    ForcedFields Lz μ T u F U H ∧ ForcedOrbit Lz ν μ T V₀ U H ∧
    Vrz = timeL2 T (fun s => normL2Pipe Lz (compR_C (U s))) + timeL2 T (fun s => normL2Pipe Lz (compZ_C (U s))) ∧
    V = localNorm T U

/-- Graph expansion for the weighted, damped Stokes evolution of the
initial field or its axial derivative. The coefficients include one
application of the Stokes operator. The graph norm controls the H² norm. -/
def DampedGraph (ν μ K a : ℝ) (S : ℝ → ℝ) : Prop :=
  ∃ (d b : ℕ → ℝ) (A : ℝ → ℝ) (A₀ : ℝ),
    (∀ i, 0 < d i) ∧ HasSum (fun i => b i ^ 2) (A₀ ^ 2) ∧ 0 ≤ A₀ ∧ A₀ ≤ K * a ∧
    ∀ᵐ t : ℝ, (t ≤ 0 → S t = 0) ∧ (0 < t → S t ≤ K * A t ∧
      HasSum (fun i => (Real.exp ((μ - 1 - ν * d i) * t) * b i) ^ 2) (A t ^ 2))

/-- The H² data are bundled as the field, its three first derivatives
and its nine second derivatives in a Hilbert direct sum. -/
abbrev H2Data (Lz : ℝ) := PiLp 2 (fun _ : JetIndex => PipeVelocity Lz)

def weakJet (Lz : ℝ) (f : Space3 → Space3C) : JetIndex → Space3 → Space3C
  | none => f
  | some (i,none) => weakDerivPipe Lz i f
  | some (i,some j) => weakDerivPipe Lz i (weakDerivPipe Lz j f)

/-- The weighted Stokes heat orbit starts at the initial fluctuation.
Its damping rate is 1 - μ. Z represents the axial derivative and B
the projected sum of transport and lift with the operator's signs. -/
def HeatOrbit (Lz ν μ : ℝ) (u : RealFlow) (V : ℝ → PipeVelocity Lz) (U Z B : TimeL2 (H2Data Lz)) : Prop :=
  ContinuousOn V (Set.Ici 0) ∧
    (∀ᵐ x ∂pipeMeasure Lz, V 0 x = realToComplex (nonZeroAxialR Lz (u 0) x)) ∧
    (∀ t > 0, DifferentiableAt ℝ V t ∧ InDomainLnu Lz (V t) ∧ InHPipeC Lz (V t) ∧
      ∃ p, InH1Pipe Lz p ∧ IsAxialPeriodic Lz p ∧ ∀ᵐ x ∂pipeMeasure Lz, deriv V t x - (ν : ℂ) • weakLapPipe Lz (V t) x +
        weakGradPipeC Lz p x = (μ - 1) • V t x) ∧
    ∀ᵐ t : ℝ, if 0 < t then
      let d := weakDerivPipe Lz 2 (V t)
      let f := fun x => (poiseuilleV x : ℂ) • d x + mkSpace3C 0 0 (-2 * WfieldC (V t) x)
      (∀ w, IsSolenoidalPipeC Lz w → ∫ x in PipeFund Lz, inner ℂ (f x - B t none x) (w x) = 0) ∧ (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (B t none) x = 0) ∧ InH2Pipe Lz d ∧ InH2Pipe Lz (B t none) ∧
      ∀ i, ∀ᵐ x ∂pipeMeasure Lz, U t i x = weakJet Lz (V t) i x ∧
        Z t i x = weakJet Lz d i x ∧ B t i x = weakJet Lz (B t none) i x
    else U t = 0 ∧ Z t = 0 ∧ B t = 0

/-- Stokes subtraction for the forced trajectory X. The weighted heat flow U
with axial derivative Z starts at the same field Y 0, and B is its projected
first-order term. The thirteen entries of H are the physical data F with the
sign of the force. The equation of X - U, its transform in time and its
spatial modes are not assumed. -/
def HeatResponse (u : RealFlow) (Lz ν μ T C a Vr V Prod Dz : ℝ) (F : TimeL2 (PipeJet Lz)) : Prop :=
  ∃ (K : ℝ) (V₀ Y : ℝ → PipeVelocity Lz) (X : TimeL2 (PipeVelocity Lz)) (H U Z B : TimeL2 (H2Data Lz)),
    1 ≤ K ∧ (2 * Real.pi * Lz)⁻¹ ≤ K ∧ 32 * K ^ 6 ≤ C ∧
    HeatOrbit Lz ν μ u V₀ U Z B ∧ Y 0 = V₀ 0 ∧ ForcedOrbit Lz ν μ T Y X (fun t => H t none) ∧
    ForcedFields Lz μ T u (fun t => F t none) X (fun t => H t none) ∧
    (∀ᵐ t : ℝ, ∀ i, ∀ᵐ x ∂pipeMeasure Lz, H t i x = -realToComplex (F t i x)) ∧
    DampedGraph ν μ K a (fun t => ‖U t‖) ∧ DampedGraph ν μ K a (fun t => ‖Z t‖) ∧ ‖B‖ ≤ K * (‖U‖ + ‖Z‖) ∧
    Vr = timeL2 T (fun t => normL2Pipe Lz (compR_C (X t))) ∧ V = localNorm T X ∧
    Prod = ∑' p : ℤ × ℤ, ∫ t in Set.Ioo (0 : ℝ) T,
      radL2Norm (modeHatR Lz (X t) p.1 p.2) * radL2Norm (modeHatZ Lz (X t) p.1 p.2) ∧
    Dz = timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (X t)))) +
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (X t))))

end PipePoiseuille
