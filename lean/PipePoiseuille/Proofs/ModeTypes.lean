-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic

/-!
# Component equations and test vectors of one frequency

These types are used only inside the proof of Theorem 1.1. Their instances
are constructed from the pipe equation in `LinearFacts.lean`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace
open Filter Topology

/-- The component momentum equations, divergence in cylindrical coordinates
and the divergence of the Laplacian. R, S and B are the horizontal moment,
azimuthal component and axial component of the physical forcing. J is the
azimuthal component of the velocity Laplacian. -/
def ModalMomentum (n : ℤ) (l ν : ℝ) (s : ℂ)
    (W U T Z R S B P D J : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 Z (Set.Ioo 0 1) ∧ ContDiffOn ℝ 2 (pressureFlux P) (Set.Ioo 0 1) ∧
  ∀ r ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ P r ∧ DifferentiableAt ℝ D r ∧
    R r = s * W r - (ν : ℂ) * U r + Complex.I * (l : ℂ) * profileTimes W r + pressureFlux P r ∧
    S r = s * T r - (ν : ℂ) * J r + Complex.I * (l : ℂ) * profileTimes T r +
      Complex.I * (n : ℂ) / (r : ℂ) * P r ∧
    B r = s * Z r - (ν : ℂ) * deltaHat n l Z r + Complex.I * (l : ℂ) * profileTimes Z r -
      2 * W r + Complex.I * (l : ℂ) * P r ∧
    D r = (deriv R r + Complex.I * (n : ℂ) * S r) / (r : ℂ) + Complex.I * (l : ℂ) * B r ∧
    Complex.I * (n : ℂ) * J r = -deriv U r - Complex.I * (l : ℂ) * (r : ℂ) * deltaHat n l Z r

/-- Local differential expressions on the three components of f.
These do not involve the Leray projection of f. -/
def LocalForcing (n : ℤ) (l : ℝ) (R B D F₁ A G H : ℝ → ℂ) : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1,
    A r = deltaHat n l R r ∧ G r = deriv R r ∧
    H r = (r : ℂ) * deriv D r + 2 * (n : ℂ) ^ 2 / angularDenom n l r * D r ∧
    F₁ r = A r + 2 * Complex.I * (l : ℂ) * B r - (r : ℂ) * deriv D r - 2 * D r

def radialDivergence (R : ℝ → ℂ) (r : ℝ) : ℂ := deriv R r + R r / (r : ℂ)

/-- Axisymmetric momentum equations before applying curl. The last two
differential identities are incompressibility and its Laplacian. -/
def AxisMomentum (l ν : ℝ) (s : ℂ) (R Z Ω F B G : ℝ → ℂ) : Prop :=
  ∃ P : ℝ → ℂ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ P r ∧ DifferentiableAt ℝ B r ∧
    F r = s * R r - (ν : ℂ) * Ω r + Complex.I * (l : ℂ) * profileTimes R r + deriv P r ∧
    B r = s * Z r - (ν : ℂ) * deltaHat 0 l Z r + Complex.I * (l : ℂ) * profileTimes Z r -
      2 * (r : ℂ) * R r + Complex.I * (l : ℂ) * P r ∧
    deltaAxi l R r = Ω r ∧ Complex.I * (l : ℂ) * Z r = -radialDivergence R r ∧
    Complex.I * (l : ℂ) * deltaHat 0 l Z r = -radialDivergence Ω r ∧
    G r = Complex.I * (l : ℂ) * (Complex.I * (l : ℂ) * F r - deriv B r)

/-- The normalized spatial mode, its Cartesian components, angular and
axial derivatives, and the projected momentum equation before testing.
The derivative norms are bounded by the full gradient since r ≤ 1. -/
structure ModalTest (Lz ν l : ℝ) (s : ℂ) (n : ℤ) where
  w : PipeVelocity Lz
  f : PipeVelocity Lz
  lap : PipeVelocity Lz
  Vw : PipeVelocity Lz
  lift : PipeVelocity Lz
  gradP : PipeVelocity Lz
  x : PipeScalar Lz
  y : PipeScalar Lz
  z : PipeScalar Lz
  rwᵣ : PipeScalar Lz
  G : ℝ
  components : ‖w‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2
  derivatives :
    (‖(Complex.I * ((n : ℂ) + 1)) • (x + Complex.I • y)‖ ^ 2 +
      ‖(Complex.I * ((n : ℂ) - 1)) • (x - Complex.I • y)‖ ^ 2) / 2 +
      ‖(Complex.I * (n : ℂ)) • z‖ ^ 2 + ‖(Complex.I * (l : ℂ)) • w‖ ^ 2 ≤ G ^ 2
  momentum : s • w - (ν : ℂ) • lap + (Complex.I * (l : ℂ)) • Vw -
    (2 : ℂ) • lift + gradP = f
  green : (inner ℂ w lap).re = -(G ^ 2)
  skew : (inner ℂ w Vw).im = 0
  pressure : inner ℂ w gradP = 0
  axial : inner ℂ w lift = inner ℂ z rwᵣ

def ModalTesting (Lz ν l : ℝ) (s : ℂ) (n : ℤ) (U F R Z : ℝ) : Prop :=
  ∃ a : ModalTest Lz ν l s n, 0 ≤ a.G ∧ ‖a.w‖ = U ∧ ‖a.f‖ = F ∧ ‖a.rwᵣ‖ ≤ R ∧ ‖a.z‖ = Z

def radialMoment (R : ℝ → ℂ) (r : ℝ) := (r : ℂ) * R r

/-- The radial component of the vector Laplacian on the open disk. -/
def lapRadial (n : ℤ) (l : ℝ) (R T : ℝ → ℂ) (r : ℝ) : ℂ :=
  deltaHat n l R r - (R r + 2 * Complex.I * (n : ℂ) * T r) / (r : ℂ) ^ 2

/-- A common majorant for the Laplacian, divergence, its radial derivative
and the indicated first and mixed derivatives of one smooth force mode. -/
def ModeDerivatives (n : ℤ) (l C X : ℝ) (R T B D : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 R (Set.Ioo 0 1) ∧ ∃ J : ℝ → ℂ, RadialL2 J ∧ 8 * radL2Norm J ≤ C * X ∧
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖lapRadial n l R T r‖ ≤ ‖J r‖ ∧ ‖D r‖ ≤ ‖J r‖ ∧
      ‖deriv D r‖ ≤ ‖J r‖ ∧ |l| * ‖B r‖ ≤ ‖J r‖ ∧ |l| * ‖R r‖ ≤ ‖J r‖ ∧
      |l| * ‖deriv R r‖ ≤ ‖J r‖

def AxiDerivatives (l C X Y : ℝ) (R B : ℝ → ℂ) : Prop :=
  ∃ J : ℝ → ℂ, RadialL2 J ∧ 2 * radL2Norm J ≤ C * X ∧
    2 * |l| * radL2Norm J ≤ C * Y ∧ ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      |l| * ‖R r‖ ≤ ‖J r‖ ∧ ‖deriv B r‖ ≤ ‖J r‖

/-- Green's identity, pressure orthogonality and axial skew symmetry
for a spatial field in the domain of the pipe operator. -/
def PipePairing (Lz : ℝ) (u v : Space3 → Space3C) (c : ℝ) : Prop :=
  Integrable (fun x => inner ℝ (u x) (v x)) (pipeMeasure Lz) ∧
    (∫ x, inner ℝ (u x) (v x) ∂pipeMeasure Lz) = c

def PipeGreen (Lz : ℝ) : Prop :=
  ∀ u : Space3 → Space3C, InDomainLnu Lz u →
    PipePairing Lz u (weakLapPipe Lz u) (-(normGradL2Pipe Lz u ^ 2)) ∧
    PipePairing Lz u (fun x => (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x) 0 ∧
    ∀ P : Space3 → ℂ, InH1Pipe Lz P → PipePairing Lz u (weakGradPipeC Lz P) 0

/-- Match the normalized energy vector, the Cartesian velocity components
and the gradient norm with the reconstructed spatial mode. -/
def PhysicalTest (Lz ν : ℝ) (s : ℂ) (f u : Space3 → Space3C) (n k : ℤ) : Prop :=
  ∃ a : ModalTest Lz ν (axialWave Lz k) s n,
    let V := Real.sqrt (2 * Real.pi * Lz)
    a.G = normGradL2Pipe Lz (modeLift Lz u n k) / V ∧
    ‖a.w‖ = modeNormL2 Lz u n k ∧ ‖a.f‖ = modeNormL2 Lz f n k ∧
    ‖a.rwᵣ‖ ≤ radL2Norm (modeHatR Lz u n k) ∧ ‖a.z‖ = radL2Norm (modeHatZ Lz u n k) ∧
    ∀ᵐ x ∂pipeMeasure Lz, V • a.w x = modeLift Lz u n k x ∧ V • a.f x = modeLift Lz f n k x ∧
      a.x x = a.w x 0 ∧ a.y x = a.w x 1 ∧ a.z x = a.w x 2 ∧ a.rwᵣ x = WfieldC a.w x ∧
      a.Vw x = (poiseuilleV x : ℂ) • a.w x ∧ a.lift x = mkSpace3C 0 0 (a.rwᵣ x)

end PipePoiseuille
