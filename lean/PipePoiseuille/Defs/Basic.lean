-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.RegistryDefs

/-! # Auxiliary definitions for the pipe and radial equations -/

@[expose] public section

noncomputable section

namespace PipePoiseuille

open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace
open MeasureTheory Filter Topology

def ClosedDisk : Set Space2 := { x : Space2 | x 0 ^ 2 + x 1 ^ 2 ≤ 1 }

def div3C (u : Space3 → Space3C) (x : Space3) : ℂ := ∑ i : Fin 3, partial3 i (fun y => u y i) x
def lap3C (u : Space3 → Space3C) (x : Space3) : Space3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => ∑ i : Fin 3, partial3 i (partial3 i (fun y => u y j)) x
def div2R (w : Space2 → Space2) (x : Space2) : ℝ := ∑ i : Fin 2, partial2 i (fun y => w y i) x

def compTheta_C (u : Space3 → Space3C) (x : Space3) : ℂ :=
  if rad3 x = 0 then 0 else ((-(x 1) : ℂ) * u x 0 + (x 0 : ℂ) * u x 1) / (rad3 x : ℂ)
def compR_R (u : Space3 → Space3) (x : Space3) : ℝ := if rad3 x = 0 then 0 else WfieldR u x / rad3 x
def compZ_R (u : Space3 → Space3) (x : Space3) : ℝ := u x 2

def normLinfDisk {F : Type*} [NormedAddCommGroup F] (u : Space2 → F) : ℝ := normLpDisk ∞ u

/-- Sobolev spaces `H¹, H², H³` and norms on the disk `D`. -/
def InH1Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : Prop :=
  MemLp u 2 diskMeasure ∧ ∀ i : Fin 2, ∃ g : Space2 → F, HasWeakDerivDisk i u g
def InH2Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : Prop :=
  InH1Disk u ∧ ∀ i : Fin 2, InH1Disk (weakDerivDisk i u)
def InH3Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : Prop :=
  InH2Disk u ∧ ∀ i : Fin 2, InH2Disk (weakDerivDisk i u)
def normD3L2Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
    normL2Disk (weakDerivDisk i (weakDerivDisk j (weakDerivDisk k u))) ^ 2)
def normH3Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : ℝ :=
  Real.sqrt (normH2Disk u ^ 2 + normD3L2Disk u ^ 2)

def InH10Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : Prop :=
  InH1Disk u ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : Space2 → F, IsSmoothDiskTest φ ∧ normH1Disk (fun x => u x - φ x) < ε

def nonZeroAxialC (Lz : ℝ) (u : Space3 → Space3C) (x : Space3) : Space3C := u x - axialMeanC Lz u x

def IsLerayProjC (Lz : ℝ) (f g : Space3 → Space3C) : Prop :=
  IsSolenoidalPipeC Lz g ∧ ∀ w : Space3 → Space3C, IsSolenoidalPipeC Lz w →
    ∫ x in PipeFund Lz, inner ℂ (f x - g x) (w x) = 0

def modeHatTheta (Lz : ℝ) (u : Space3 → Space3C) (n k : ℤ) (r : ℝ) : ℂ :=
  reflectNoSlip (fourierCoeffCyl Lz (compTheta_C u) n k) r

/-- Cylinder-weighted radial inner product. -/
def radInner (φ ψ : ℝ → ℂ) : ℂ := ∫ r in Set.Ioo (0 : ℝ) 1, φ r * starRingEnd ℂ (ψ r) * (r : ℂ)

/-- Per-mode cylindrical `L²`, `H¹`, and `H²` radial norms of a vector field `f : Space3 → Space3C`. -/
def modeNormL2 (Lz : ℝ) (f : Space3 → Space3C) (n k : ℤ) : ℝ :=
  Real.sqrt (radL2Norm (modeHatR Lz f n k) ^ 2 + radL2Norm (modeHatTheta Lz f n k) ^ 2 + radL2Norm (modeHatZ Lz f n k) ^ 2)
/-- Reconstruct a single cylindrical Fourier mode in Cartesian coordinates.
The value on the axis does not affect the resulting Sobolev class. -/
def modeLift (Lz : ℝ) (f : Space3 → Space3C) (n k : ℤ) (x : Space3) : Space3C :=
  let r := rad3 x
  let a : ℂ := (x 0 : ℂ) / (r : ℂ)
  let b : ℂ := (x 1 : ℂ) / (r : ℂ)
  let R := modeHatR Lz f n k r
  let T := modeHatTheta Lz f n k r
  let phase := (a + Complex.I * b) ^ n * Complex.exp (Complex.I * ((axialWave Lz k * x 2 : ℝ) : ℂ))
  phase • mkSpace3C (a * R - b * T) (b * R + a * T) (modeHatZ Lz f n k r)

def SingleMode (Lz : ℝ) (n k : ℤ) (f : Space3 → Space3C) : Prop :=
  ∀ᵐ x ∂pipeMeasure Lz, modeLift Lz f n k x = f x

/-- Differentiate after projecting. A transverse Cartesian derivative taken
before projection mixes neighboring angular frequencies. -/
def modeNormH1 (Lz : ℝ) (f : Space3 → Space3C) (n k : ℤ) : ℝ :=
  Real.sqrt (modeNormL2 Lz f n k ^ 2 +
    normGradL2Pipe Lz (modeLift Lz f n k) ^ 2 / (2 * Real.pi * Lz))
def modeNormH2 (Lz : ℝ) (f : Space3 → Space3C) (n k : ℤ) : ℝ :=
  Real.sqrt (modeNormH1 Lz f n k ^ 2 +
    normHessL2Pipe Lz (modeLift Lz f n k) ^ 2 / (2 * Real.pi * Lz))

/-- Radial energy norm `‖φ‖₁` on `V₁` (and `‖φ‖_{(1)}` for `n = 1`). -/
def normV1 (n : ℤ) (l : ℝ) (φ : ℝ → ℂ) : ℝ :=
  Real.sqrt (radL2Norm (deriv φ) ^ 2 +
    (n : ℝ) ^ 2 * radL2Norm (fun r => φ r / (r : ℂ)) ^ 2 +
    l ^ 2 * radL2Norm φ ^ 2)

/-- Sesquilinear form `a₁(φ, ψ)` associated with `-Δ̂₁` on `V₁`. -/
def sesqA1 (n : ℤ) (l : ℝ) (φ ψ : ℝ → ℂ) : ℂ :=
  radInner (deriv φ) (deriv ψ) +
    (((n : ℝ) ^ 2 : ℝ) : ℂ) * radInner (fun r => φ r / (r : ℂ)) (fun r => ψ r / (r : ℂ)) +
    ((l ^ 2 : ℝ) : ℂ) * radInner φ ψ +
    radInner (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) ψ

def angularDenom (n : ℤ) (l r : ℝ) : ℂ :=
  (n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2
def pressureFlux (P : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * deriv P r
def profileTimes (W : ℝ → ℂ) (r : ℝ) : ℂ := (1 - (r : ℂ) ^ 2) * W r

/-- Radial equations before eliminating the pressure. D is the divergence of the forcing. -/
def PressureSystem (n : ℤ) (l ν : ℝ) (s : ℂ) (W W1 U F1 A B H : ℝ → ℂ) : Prop :=
  ∃ P D : ℝ → ℂ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ P r ∧ DifferentiableAt ℝ D r ∧
    deltaHat n l P r = 4 * Complex.I * (l : ℂ) * W r + D r ∧
    H r = (r : ℂ) * deriv D r + 2 * (n : ℂ) ^ 2 / angularDenom n l r * D r ∧
    -(ν : ℂ) * (2 * deltaHat n l U r - delta1Adj n l W1 r) +
      (s + Complex.I * (l : ℂ) * (1 - (r : ℂ) ^ 2)) * U r = F1 r ∧
    s * W1 r - (ν : ℂ) * delta1 n l U r + Complex.I * (l : ℂ) * delta1 n l (profileTimes W) r +
      delta1 n l (pressureFlux P) r = A r - (delta1Coeff n l r : ℂ) * B r

/-- Coupled radial equations on the open interval. Boundary traces are separate. -/
def CoupledODE (n : ℤ) (l ν : ℝ) (lam : ℂ) (W W1 U F1 F2 : ℝ → ℂ) : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1,
    -(ν : ℂ) * (2 * deltaHat n l U r - delta1Adj n l W1 r) +
      Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = F1 r ∧
    -(ν : ℂ) * delta1 n l U r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * W1 r +
      ((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I * W r = F2 r ∧
    W1 r = delta1 n l W r

/-- Axisymmetric meridional equations on the open interval. -/
def MeridionalODE (l ν : ℝ) (lam : ℂ) (Ω W G : ℝ → ℂ) : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1,
    -(ν : ℂ) * deltaAxi l Ω r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * Ω r = G r ∧
    deltaAxi l W r = Ω r

/-- Effective modal wavenumber `κ(n, l) = √(max(|n| - 1, 0)² + l²)`. -/
def modeKappa (n : ℤ) (l : ℝ) : ℝ :=
  Real.sqrt ((max ((|n| : ℝ) - 1) 0) ^ 2 + l ^ 2)

/-- Space-time `L^∞(0, T)` norm. -/
def timeLinf (T : ℝ) (g : ℝ → ℝ) : ℝ := timeLp T ∞ g

/-- Bounded and continuous away from the axis, including the wall. -/
def IsRadialBoundedCont (φ : ℝ → ℂ) : Prop :=
  ContinuousOn φ (Set.Ioc 0 1) ∧ ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖φ r‖ ≤ M

open FourierTransform

abbrev PipeScalar (Lz : ℝ) := Lp ℂ 2 (pipeMeasure Lz)

/-- Closure of the homogeneous linear equation under subtraction. -/
def OrbitSubtraction (Lz : ℝ) : Prop :=
  ∀ ν u₀ u v, 0 < ν → InHPipeC Lz u₀ → IsSemigroupSol Lz ν u₀ u → IsSemigroupSol Lz ν u₀ v →
    IsSemigroupSol Lz ν 0 (u - v)

/-- The weak energy identity before weighting. The lift-up term uses the
inner product of r times the radial velocity with the axial velocity. -/
def OrbitEnergy (Lz : ℝ) : Prop :=
  ∀ (ν : ℝ) (u₀ : Space3 → Space3C) (u : ℝ → Space3 → Space3C), 0 < ν →
    InHPipeC Lz u₀ → IsSemigroupSol Lz ν u₀ u → ∀ t : ℝ, 0 < t →
    ∃ r z : PipeScalar Lz, (∀ᵐ x ∂pipeMeasure Lz, r x = compR_C (u t) x ∧ z x = compZ_C (u t) x) ∧
      ∃ p : PipeScalar Lz, (∀ᵐ x ∂pipeMeasure Lz, p x = (rad3 x : ℂ) * r x) ∧
        HasDerivAt (fun s => normL2Pipe Lz (u s) ^ 2)
          (4 * (inner ℂ p z).re - 2 * ν * normGradL2Pipe Lz (u t) ^ 2) t

end PipePoiseuille
