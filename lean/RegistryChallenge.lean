-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
/-!
# Core Definitions for 3D Hagen--Poiseuille Pipe Flow Nonlinear Stability
Theorem 1.1 depends on the radial estimates and the linear background facts below.
Theorems 1.2 to 1.5 use local existence and regularity. Theorems 1.4 and 1.5
use TransportRegularity. Theorem 1.5 also uses LinearRegularity.
-/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace
open MeasureTheory Set Filter Topology
/-! ## 1. Pipe Geometry, Measures, and Base Flow -/
abbrev Space2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)
abbrev Space3C : Type := EuclideanSpace ℂ (Fin 3)
def Disk : Set Space2 := { x : Space2 | x 0 ^ 2 + x 1 ^ 2 < 1 }
def PipeOpen : Set Space3 := { x : Space3 | x 0 ^ 2 + x 1 ^ 2 < 1 }
def PipeFund (Lz : ℝ) : Set Space3 := { x : Space3 | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ 0 < x 2 ∧ x 2 < Lz }
def diskMeasure : Measure Space2 := (volume : Measure Space2).restrict Disk
def pipeMeasure (Lz : ℝ) : Measure Space3 := (volume : Measure Space3).restrict (PipeFund Lz)
def radSq3 (x : Space3) : ℝ := x 0 ^ 2 + x 1 ^ 2
def rad3 (x : Space3) : ℝ := Real.sqrt (radSq3 x)
def poiseuilleV (x : Space3) : ℝ := 1 - radSq3 x
def mkSpace3 (x1 x2 z : ℝ) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x1, x2, z]
def mkSpace3C (v1 v2 v3 : ℂ) : Space3C := (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![v1, v2, v3]
def mkSpace2 (x1 x2 : ℝ) : Space2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x1, x2]
def cylPt (r θ z : ℝ) : Space3 := mkSpace3 (r * Real.cos θ) (r * Real.sin θ) z
def shiftZ (Lz : ℝ) (x : Space3) : Space3 := mkSpace3 (x 0) (x 1) (x 2 + Lz)
def IsAxialPeriodic (Lz : ℝ) {F : Type*} (u : Space3 → F) : Prop := ∀ x : Space3, u (shiftZ Lz x) = u x
def basis2 (i : Fin 2) : Space2 := EuclideanSpace.single i (1 : ℝ)
def basis3 (i : Fin 3) : Space3 := EuclideanSpace.single i (1 : ℝ)
def partial3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 3) (f : Space3 → F) (x : Space3) : F := fderiv ℝ f x (basis3 i)
def partial2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 2) (f : Space2 → F) (x : Space2) : F := fderiv ℝ f x (basis2 i)
def grad3R (p : Space3 → ℝ) (x : Space3) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => partial3 i p x
def grad3C (p : Space3 → ℂ) (x : Space3) : Space3C := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i => partial3 i p x
def div3R (u : Space3 → Space3) (x : Space3) : ℝ := ∑ i : Fin 3, partial3 i (fun y => u y i) x
def lap3R (u : Space3 → Space3) (x : Space3) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j => ∑ i : Fin 3, partial3 i (partial3 i (fun y => u y j)) x
def advect3R (u v : Space3 → Space3) (x : Space3) : Space3 := ∑ i : Fin 3, u x i • partial3 i v x
def WfieldR (u : Space3 → Space3) (x : Space3) : ℝ := x 0 * u x 0 + x 1 * u x 1
def WfieldC (u : Space3 → Space3C) (x : Space3) : ℂ := (x 0 : ℂ) * u x 0 + (x 1 : ℂ) * u x 1
def compR_C (u : Space3 → Space3C) (x : Space3) : ℂ := if rad3 x = 0 then 0 else WfieldC u x / (rad3 x : ℂ)
def compZ_C (u : Space3 → Space3C) (x : Space3) : ℂ := u x 2
/-! ## 2. Function Spaces, Weak Derivatives, Sobolev Norms, and Projections -/
def normLpPipe {F : Type*} [NormedAddCommGroup F] (Lz : ℝ) (p : ℝ≥0∞) (u : Space3 → F) : ℝ := (eLpNorm u p (pipeMeasure Lz)).toReal
def normL2Pipe {F : Type*} [NormedAddCommGroup F] (Lz : ℝ) (u : Space3 → F) : ℝ := normLpPipe Lz 2 u
def normLinfPipe {F : Type*} [NormedAddCommGroup F] (Lz : ℝ) (u : Space3 → F) : ℝ := normLpPipe Lz ∞ u
def normLpDisk {F : Type*} [NormedAddCommGroup F] (p : ℝ≥0∞) (u : Space2 → F) : ℝ := (eLpNorm u p diskMeasure).toReal
def normL2Disk {F : Type*} [NormedAddCommGroup F] (u : Space2 → F) : ℝ := normLpDisk 2 u
def IsSmoothPeriodicPipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : Space3 → F) : Prop := ContDiff ℝ ∞ φ ∧ IsAxialPeriodic Lz φ
def IsSmoothPeriodicPipeTest (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : Space3 → F) : Prop :=
  IsSmoothPeriodicPipe Lz φ ∧ ∃ r0 : ℝ, r0 < 1 ∧ ∀ x : Space3, r0 ≤ rad3 x → φ x = 0
def IsSmoothDiskTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : Space2 → F) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∃ r0 : ℝ, 0 ≤ r0 ∧ r0 < 1 ∧ ∀ x : Space2, r0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 → φ x = 0
def HasWeakDerivPipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (i : Fin 3) (u g : Space3 → F) : Prop := MemLp u 2 (pipeMeasure Lz) ∧ MemLp g 2 (pipeMeasure Lz) ∧ ∀ φ : Space3 → ℝ, IsSmoothPeriodicPipeTest Lz φ →
    (∫ x in PipeFund Lz, partial3 i φ x • u x) = -(∫ x in PipeFund Lz, φ x • g x)
def weakDerivPipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (i : Fin 3) (u : Space3 → F) : Space3 → F := if h : ∃ g : Space3 → F, HasWeakDerivPipe Lz i u g then Classical.choose h else 0
def HasWeakDerivDisk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (i : Fin 2) (u g : Space2 → F) : Prop := MemLp u 2 diskMeasure ∧ MemLp g 2 diskMeasure ∧ ∀ φ : Space2 → ℝ, IsSmoothDiskTest φ →
    (∫ x in Disk, partial2 i φ x • u x) = -(∫ x in Disk, φ x • g x)
def weakDerivDisk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (i : Fin 2) (u : Space2 → F) : Space2 → F := if h : ∃ g : Space2 → F, HasWeakDerivDisk i u g then Classical.choose h else 0
def InH1Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : Prop :=
  MemLp u 2 (pipeMeasure Lz) ∧ ∀ i : Fin 3, ∃ g : Space3 → F, HasWeakDerivPipe Lz i u g
def InH2Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : Prop :=
  InH1Pipe Lz u ∧ ∀ i : Fin 3, InH1Pipe Lz (weakDerivPipe Lz i u)
def InH3Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : Prop :=
  InH2Pipe Lz u ∧ ∀ i : Fin 3, InH2Pipe Lz (weakDerivPipe Lz i u)
def normGradL2Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : ℝ :=
  Real.sqrt (∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i u) ^ 2)
def normHessL2Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j u)) ^ 2)
def normD3L2Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (weakDerivPipe Lz k u))) ^ 2)
def normH1Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : ℝ :=
  Real.sqrt (normL2Pipe Lz u ^ 2 + normGradL2Pipe Lz u ^ 2)
def normH2Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : ℝ :=
  Real.sqrt (normH1Pipe Lz u ^ 2 + normHessL2Pipe Lz u ^ 2)
def normH3Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : ℝ :=
  Real.sqrt (normH2Pipe Lz u ^ 2 + normD3L2Pipe Lz u ^ 2)
def normGradL2Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : ℝ :=
  Real.sqrt (∑ i : Fin 2, normL2Disk (weakDerivDisk i u) ^ 2)
def normHessL2Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, normL2Disk (weakDerivDisk i (weakDerivDisk j u)) ^ 2)
def normH1Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : ℝ := Real.sqrt (normL2Disk u ^ 2 + normGradL2Disk u ^ 2)
def normH2Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space2 → F) : ℝ := Real.sqrt (normH1Disk u ^ 2 + normHessL2Disk u ^ 2)
def InH10Pipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (u : Space3 → F) : Prop :=
  InH1Pipe Lz u ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : Space3 → F, IsSmoothPeriodicPipeTest Lz φ ∧ normH1Pipe Lz (fun x => u x - φ x) < ε
def IsSolenoidalPipeC (Lz : ℝ) (u : Space3 → Space3C) : Prop := MemLp u 2 (pipeMeasure Lz) ∧ ∀ φ : Space3 → ℂ, IsSmoothPeriodicPipe Lz φ →
    ∫ x in PipeFund Lz, inner ℂ (u x) (grad3C φ x) = 0
def IsSolenoidalPipeR (Lz : ℝ) (u : Space3 → Space3) : Prop := MemLp u 2 (pipeMeasure Lz) ∧ ∀ φ : Space3 → ℝ, IsSmoothPeriodicPipe Lz φ →
    ∫ x in PipeFund Lz, inner ℝ (u x) (grad3R φ x) = 0
def axialMeanC (Lz : ℝ) (u : Space3 → Space3C) (x : Space3) : Space3C := (Lz⁻¹ : ℝ) • ∫ z in Set.Ioo (0 : ℝ) Lz, u (mkSpace3 (x 0) (x 1) z)
def axialMeanR (Lz : ℝ) (u : Space3 → Space3) (x : Space3) : Space3 := (Lz⁻¹ : ℝ) • ∫ z in Set.Ioo (0 : ℝ) Lz, u (mkSpace3 (x 0) (x 1) z)
def nonZeroAxialR (Lz : ℝ) (u : Space3 → Space3) (x : Space3) : Space3 := u x - axialMeanR Lz u x
def zeroModeHoriz (Lz : ℝ) (u : Space3 → Space3) (xh : Space2) : Space2 :=
  let v := axialMeanR Lz u (mkSpace3 (xh 0) (xh 1) 0); mkSpace2 (v 0) (v 1)
def zeroModeAxial (Lz : ℝ) (u : Space3 → Space3) (xh : Space2) : ℝ := (axialMeanR Lz u (mkSpace3 (xh 0) (xh 1) 0)) 2
def InHPipeC (Lz : ℝ) (u : Space3 → Space3C) : Prop := IsSolenoidalPipeC Lz u ∧ ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz u x = 0
def InH10SigmaPipeC (Lz : ℝ) (u : Space3 → Space3C) : Prop := InH10Pipe Lz u ∧ IsSolenoidalPipeC Lz u
def InH10SigmaPipeR (Lz : ℝ) (u : Space3 → Space3) : Prop := InH10Pipe Lz u ∧ IsSolenoidalPipeR Lz u
def InDomainLnu (Lz : ℝ) (u : Space3 → Space3C) : Prop := InH2Pipe Lz u ∧ InH10SigmaPipeC Lz u
def weakLapPipe (Lz : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Space3 → F) (x : Space3) : F := ∑ i : Fin 3, weakDerivPipe Lz i (weakDerivPipe Lz i u) x
def weakGradPipeC (Lz : ℝ) (p : Space3 → ℂ) (x : Space3) : Space3C := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i => weakDerivPipe Lz i p x
/-! ## 3. Cylindrical Fourier Modes and Radial Operators -/
def axialWave (Lz : ℝ) (k : ℤ) : ℝ := (2 * Real.pi / Lz) * (k : ℝ)
def fourierCoeffCyl (Lz : ℝ) (φ : Space3 → ℂ) (n k : ℤ) (r : ℝ) : ℂ := ((2 * Real.pi * Lz)⁻¹ : ℝ) •
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ z in Set.Ioo (0 : ℝ) Lz, φ (cylPt r θ z) *
          Complex.exp (-Complex.I * (((n : ℝ) * θ + axialWave Lz k * z : ℝ) : ℂ))
def reflectNoSlip (φ : ℝ → ℂ) (r : ℝ) : ℂ := if r < 0 then -φ (-r) else if 1 < r then -φ (2 - r) else φ r
def modeHatR (Lz : ℝ) (u : Space3 → Space3C) (n k : ℤ) (r : ℝ) : ℂ := reflectNoSlip (fourierCoeffCyl Lz (compR_C u) n k) r
def modeHatZ (Lz : ℝ) (u : Space3 → Space3C) (n k : ℤ) (r : ℝ) : ℂ := fourierCoeffCyl Lz (compZ_C u) n k r
def radL2Norm (φ : ℝ → ℂ) : ℝ := Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, ‖φ r‖ ^ 2 * r)
def radL2PairNorm (φ ψ : ℝ → ℂ) : ℝ := Real.sqrt (radL2Norm φ ^ 2 + radL2Norm ψ ^ 2)
def delta1Coeff (n : ℤ) (l r : ℝ) : ℝ := 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)
def deltaHat (n : ℤ) (l : ℝ) (φ : ℝ → ℂ) (r : ℝ) : ℂ := deriv (fun (s : ℝ) => (s : ℂ) * deriv φ s) r / (r : ℂ) -
    (((n : ℝ) ^ 2 / r ^ 2 + l ^ 2 : ℝ) : ℂ) * φ r
def delta1 (n : ℤ) (l : ℝ) (φ : ℝ → ℂ) (r : ℝ) : ℂ := deltaHat n l φ r - (delta1Coeff n l r : ℂ) * deriv φ r
def delta1Adj (n : ℤ) (l : ℝ) (φ : ℝ → ℂ) (r : ℝ) : ℂ := deltaHat n l φ r + (delta1Coeff n l r : ℂ) * deriv φ r +
    ((4 * (n : ℝ) ^ 2 * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ^ 2 : ℝ) : ℂ) * φ r
def deltaAxi (l : ℝ) (φ : ℝ → ℂ) (r : ℝ) : ℂ := deltaHat 1 l φ r
def cwzA (n : ℤ) (l ν : ℝ) (lam : ℂ) (ρ : ℝ) : ℝ := (‖(l : ℂ) * (lam - ((ρ ^ 2 : ℝ) : ℂ)) / (ν : ℂ)‖) ^ (1 / 2 : ℝ) +
    (|l * ρ / ν|) ^ (1 / 3 : ℝ) + |l| + |(n : ℝ) / ρ|
def lambda1Disk : ℝ := sInf { q : ℝ | ∃ φ : Space2 → ℝ, IsSmoothDiskTest φ ∧ normL2Disk φ ≠ 0 ∧ q = normGradL2Disk φ ^ 2 / normL2Disk φ ^ 2 }
/-! ## 4. Resolvent, Linearized Semigroup, and Perturbed 3D Navier--Stokes Solutions -/
def IsResolventSol (Lz ν : ℝ) (s : ℂ) (f u : Space3 → Space3C) : Prop := InDomainLnu Lz u ∧ InHPipeC Lz u ∧
  ContinuousOn u {x | radSq3 x ≤ 1} ∧ IsAxialPeriodic Lz u ∧ (∀ x, radSq3 x = 1 → u x = 0) ∧ ∃ P : Space3 → ℂ, InH1Pipe Lz P ∧ IsAxialPeriodic Lz P ∧
    ∀ᵐ x ∂pipeMeasure Lz, s • u x - (ν : ℂ) • weakLapPipe Lz u x + (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x +
        mkSpace3C 0 0 (-2 * WfieldC u x) + weakGradPipeC Lz P x = f x
def IsSemigroupSol (Lz ν : ℝ) (u_in : Space3 → Space3C) (u : ℝ → Space3 → Space3C) : Prop := (∀ t : ℝ, 0 ≤ t → InHPipeC Lz (u t)) ∧
  (∀ᵐ x ∂pipeMeasure Lz, u 0 x = u_in x) ∧ (∀ t0 : ℝ, 0 ≤ t0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → |t - t0| < δ →
      normL2Pipe Lz (fun x => u t x - u t0 x) < ε) ∧ (∀ t : ℝ, 0 < t → InDomainLnu Lz (u t) ∧ ∃ (dtu : Space3 → Space3C) (P : Space3 → ℂ),
      InHPipeC Lz dtu ∧ InH1Pipe Lz P ∧ IsAxialPeriodic Lz P ∧ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < |h| → |h| < δ → 0 ≤ t + h →
        normL2Pipe Lz (fun x => (h⁻¹ : ℝ) • (u (t + h) x - u t x) - dtu x) < ε) ∧ ∀ᵐ x ∂pipeMeasure Lz, dtu x - (ν : ℂ) • weakLapPipe Lz (u t) x +
          (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (u t) x + mkSpace3C 0 0 (-2 * WfieldC (u t) x) + weakGradPipeC Lz P x = 0)
def IsStrongPertNSSolOn (Lz ν : ℝ) (u_in : Space3 → Space3) (T : ℝ)
    (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ) : Prop := 0 < T ∧ (∀ t : ℝ, 0 ≤ t → t < T → InH10SigmaPipeR Lz (u t)) ∧ (∀ᵐ x ∂pipeMeasure Lz, u 0 x = u_in x) ∧
  (∀ t0 : ℝ, 0 ≤ t0 → t0 < T → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < T → |t - t0| < δ → normH1Pipe Lz (fun x => u t x - u t0 x) < ε) ∧
  (∀ T1 : ℝ, 0 < T1 → T1 < T → IntegrableOn (fun t : ℝ => normH2Pipe Lz (u t) ^ 2) (Set.Ioo (0 : ℝ) T1) volume) ∧ (∀ t : ℝ, 0 < t → t < T →
    ContDiffOn ℝ ∞ (u t) PipeOpen ∧ IsAxialPeriodic Lz (u t) ∧ ContDiffOn ℝ ∞ (P t) PipeOpen ∧ IsAxialPeriodic Lz (P t) ∧
    (∀ x : Space3, radSq3 x = 1 → u t x = 0)) ∧ (ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ {x : Space3 | radSq3 x ≤ 1}) ∧ ∀ t ∈ Set.Ioo (0 : ℝ) T, InH2Pipe Lz (u t) ∧ InH3Pipe Lz (u t) ∧
      ContDiffOn ℝ ∞ (P t) {x : Space3 | radSq3 x ≤ 1}) ∧ (∀ t : ℝ, 0 < t → t < T → ∀ x : Space3, x ∈ PipeOpen → deriv (fun s : ℝ => u s x) t - ν • lap3R (u t) x +
      poiseuilleV x • partial3 2 (u t) x + mkSpace3 0 0 (-2 * WfieldR (u t) x) + grad3R (P t) x = -advect3R (u t) (u t) x ∧ div3R (u t) x = 0)
def IsGlobalStrongPertNSSol (Lz ν : ℝ) (u_in : Space3 → Space3)
    (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ) : Prop := ∀ T : ℝ, 0 < T → IsStrongPertNSSolOn Lz ν u_in T u P
def IsGlobalH3StrongPertNSSol (Lz ν : ℝ) (u_in : Space3 → Space3)
    (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ) : Prop := IsGlobalStrongPertNSSol Lz ν u_in u P ∧ (∀ t : ℝ, 0 ≤ t → InH2Pipe Lz (u t)) ∧
  (∀ t0 : ℝ, 0 ≤ t0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε) ∧ (∀ T : ℝ, 0 < T →
    IntegrableOn (fun t : ℝ => normH3Pipe Lz (u t) ^ 2) (Set.Ioo (0 : ℝ) T) volume)
def IsRadialStrongZero (φ : ℝ → ℂ) : Prop := ContinuousOn φ (Set.Icc 0 1) ∧ ContinuousOn (deriv φ) (Set.Icc 0 1) ∧
  (∀ r ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ r) ∧ φ 0 = 0 ∧ ContDiffOn ℝ 2 φ (Set.Ioo 0 1)
def RadialL2 (φ : ℝ → ℂ) : Prop := IntegrableOn (fun r => ‖φ r‖ ^ 2 * r) (Set.Ioo (0 : ℝ) 1) volume
/-! ## 5. External Published & PDE-Bridge Hypotheses (Typed Parameters Only — Never `axiom`) -/
def wallScale (m l ν : ℝ) (z : ℂ) := (‖(l : ℂ) * (z - 1) / (ν : ℂ)‖ + m ^ 2 + l ^ 2) ^ (1 / 2 : ℝ)
def airyArgument (m l ν : ℝ) (z : ℂ) : ℂ := ((2 * |l| / ν) ^ (1 / 3 : ℝ) : ℝ) •
    (((if 0 < l then z else starRingEnd ℂ z) - 1) / 2 -
      Complex.I * (((m ^ 2 + l ^ 2) * ν / (2 * |l|) : ℝ) : ℂ))
def largeWallCase (m l ν : ℝ) (z : ℂ) : Prop := l * z.im ≤ max (‖(l : ℂ) * (z - 1)‖ / 2) (ν * (m ^ 2 + l ^ 2) / 3)
def airyWallCase (c m l ν : ℝ) (z : ℂ) : Prop := ‖airyArgument m l ν z‖ ≤ (c⁻¹) ^ 2 ∧ (airyArgument m l ν z).im ≤ Real.sqrt c
def WallRegime (c m l ν : ℝ) (z : ℂ) : Prop := (|ν / l| ^ (1 / 3 : ℝ) * wallScale m l ν z ≥ c⁻¹ ∧ largeWallCase m l ν z) ∨
  (|ν / l| ^ (1 / 3 : ℝ) * wallScale m l ν z < c⁻¹ ∧ airyWallCase c m l ν z)
structure CWZ2023Inputs where
  c1 : ℝ
  c3 : ℝ
  c4 : ℝ
  c4' : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  C_cwz : ℝ
  hc1 : 0 < c1 ∧ c1 < 1
  hc3 : 0 < c3 ∧ c3 < 1
  hc4 : 0 < c4 ∧ c4 < 1
  hc4' : 0 < c4' ∧ c4' < 1
  hc5 : 0 < c5 ∧ c5 < 1
  hc6 : 0 < c6 ∧ c6 < 1
  hc7 : 0 < c7 ∧ c7 < 1
  hc8 : 0 < c8 ∧ c8 < 1
  hc9 : 0 < c9 ∧ c9 < 1
  hC : 1 ≤ C_cwz
  small_cases : c5 ≤ 1 / 5 ∧ c8 ≤ 1 / 5
  prop_4_2 :
    ∀ (n : ℤ) (l ν : ℝ) (lam : ℂ) (W W1 U F1 F2 : ℝ → ℂ), n ≠ 0 → l ≠ 0 → 0 < ν → l * lam.im ≤ c1 * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) →
      IsRadialStrongZero W → IsRadialStrongZero W1 → IsRadialStrongZero U → RadialL2 F1 → RadialL2 F2 → (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        -(ν : ℂ) * (2 * deltaHat n l U r - delta1Adj n l W1 r) + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = F1 r ∧ -(ν : ℂ) * delta1 n l U r +
          Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * W1 r + ((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I * W r = F2 r ∧
        W1 r = delta1 n l W r) → W 1 = 0 → W1 1 = 0 → U 1 = 0 → (((|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) +
          (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) + |l * lam.im|) *
          radL2PairNorm W1 U ≤ C_cwz * radL2PairNorm F1 F2) ∧ ‖deriv W 1‖ ≤ C_cwz * ((|n| : ℝ) + |l|) ^ (5 / 4 : ℝ) * (|n| : ℝ)⁻¹ * |l| ^ (-(1 / 4 : ℝ)) *
        ((|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) ^ (-(3 / 4 : ℝ)) *
        radL2PairNorm F1 F2
  auxiliary_estimates :
    ∀ (n : ℤ) (l ν : ℝ) (lam : ℂ) (Ua Wa : ℝ → ℂ), n ≠ 0 → l ≠ 0 → 0 < ν → ν < min c4' c5 * min |l| 1 →
      l * lam.im ≤ min c3 (min c4 c5) * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) → WallRegime (min c3 (min c4 c5)) |(n : ℝ)| l ν lam →
      IsRadialStrongZero Ua → IsRadialStrongZero Wa → (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        -(ν : ℂ) * delta1 n l Ua r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * Ua r = 0 ∧ delta1 n l Wa r = Ua r) → Wa 1 = 0 →
      MemLp (deriv (deriv Ua)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →
      MemLp (deriv (deriv Wa)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →
      ((Ua 1 = 0 → radL2Norm Ua = 0) ∧ (Ua 1 = 1 → C_cwz⁻¹ * (cwzA n l ν lam 1)⁻¹ ≤ ‖deriv Wa 1‖ ∧ radL2Norm Ua ≤ C_cwz * (cwzA n l ν lam 1) ^ (-(1 / 2 : ℝ))))
  lemma_6_1_prop_6_1 :
    ∀ (n : ℤ) (l ν : ℝ) (lam : ℂ) (Wb W1b Ub Ua Wa : ℝ → ℂ), n ≠ 0 → l ≠ 0 → 0 < ν → ν < c6 * min |l| 1 → l * lam.im ≤ c6 * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) →
      IsRadialStrongZero Wb → IsRadialStrongZero W1b → IsRadialStrongZero Ub → IsRadialStrongZero Ua → IsRadialStrongZero Wa → (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        -(ν : ℂ) * (2 * deltaHat n l Ub r - delta1Adj n l W1b r) + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * Ub r = 0 ∧ -(ν : ℂ) * delta1 n l Ub r +
          Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * W1b r + ((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I * Wb r = 0 ∧
        W1b r = delta1 n l Wb r) → Wb 1 = 0 → W1b 1 = 1 → Ub 1 = 1 → (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        -(ν : ℂ) * delta1 n l Ua r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * Ua r = 0 ∧ delta1 n l Wa r = Ua r) → Wa 1 = 0 → Ua 1 = 1 →
      RadialL2 (fun r => (ν : ℂ) * (2 * deltaHat n l Ua r - delta1Adj n l Ua r - delta1 n l Ua r)) ∧
      RadialL2 (fun r => -(((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I * Wa r)) ∧ C_cwz⁻¹ * (cwzA n l ν lam 1)⁻¹ ≤ ‖deriv Wb 1‖ ∧
      radL2Norm (fun r => (ν : ℂ) * (2 * deltaHat n l Ua r - delta1Adj n l Ua r - delta1 n l Ua r)) ≤
        C_cwz * ν * l ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(2 : ℝ)) *
          (cwzA n l ν lam 1) ^ (-(1 / 2 : ℝ)) ∧ radL2Norm (fun r =>
          -(((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I * Wa r)) ≤
        C_cwz * (n : ℝ) ^ 2 * |l| * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ)) *
          (cwzA n l ν lam 1) ^ (-(2 : ℝ))
  frozenC : ℝ
  airyC : ℝ
  frozen_one : 1 ≤ frozenC
  airy_one : 1 ≤ airyC
  wall_constants : 36 * frozenC * airyC ≤ C_cwz
  frozen_square : frozenC ^ 2 ≤ C_cwz
  frozen_small : 2 * frozenC ^ 3 * Real.sqrt c8 ≤ 1
  airy_small : 6 * airyC * (6 + c8⁻¹) * C_cwz * c9 ^ (1 / 3 : ℝ) ≤ 1
  /-- Frozen coefficient problem (CWZ, Lemma 7.1). -/
  frozen_profile : ∀ (l ν : ℝ) (lam : ℂ), l ≠ 0 → 0 < ν → largeWallCase 1 l ν lam →
    ∀ a b : ℝ → ℂ, IsRadialStrongZero a → IsRadialStrongZero b → a 1 = 1 → b 1 = 0 →
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, -(ν : ℂ) * deltaAxi l a r + Complex.I * (l : ℂ) * (lam - 1) * a r = 0) →
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, deltaAxi l b r = a r) →
      radL2Norm a ≤ frozenC * (wallScale 1 l ν lam) ^ (-(1 / 2 : ℝ)) ∧
      radL2Norm (fun r => (1 - (r : ℂ)^2) * a r) ≤ frozenC * (wallScale 1 l ν lam) ^ (-(3 / 2 : ℝ)) ∧
      frozenC⁻¹ * (wallScale 1 l ν lam)⁻¹ ≤ ‖deriv b 1‖
  /-- The normalized Airy solution and its primitive (CWZ, §9.6, Lemmas 9.8–9.9).
  Here the restrictions are on the Airy argument alone. -/
  airy_profile : ∀ (l ν : ℝ) (lam : ℂ), l ≠ 0 → 0 < ν → ν ≤ |l| → airyWallCase c8 1 l ν lam →
    let L := (2 * |l| / ν) ^ (1 / 3 : ℝ)
    ∃ w g : ℝ → ℂ, ContDiff ℝ 2 w ∧ w 1 = 1 ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, -(ν : ℂ) * deriv (deriv w) r +
        (ν : ℂ) * (1 + (l : ℂ) ^ 2) * w r + Complex.I * (l : ℂ) * (lam - 2 * (r : ℂ) + 1) * w r = 0) ∧
      radL2Norm w ≤ airyC * L ^ (-(1 / 2 : ℝ)) ∧ radL2Norm (deriv w) ≤ airyC * L ^ (1 / 2 : ℝ) ∧
      radL2Norm (fun r => ((1 - (r : ℂ)) ^ 2) * w r) ≤ airyC * L ^ (-(5 / 2 : ℝ)) ∧
      ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧ (∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (w r) r) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ‖g r‖ ≤ ‖g 1‖ * Real.exp (-(L * (1-r)/3))) ∧ 1 ≤ airyC * L * ‖g 1‖
  /-- The regular harmonic profile (CWZ, Remark 9.2). -/
  harmonic_profile : ∀ l : ℝ, l ≠ 0 → ∃ J : ℝ → ℝ, ContinuousOn J (Set.Icc 0 1) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ J r ∧ J r ≤ r) ∧ IsRadialStrongZero (fun r => (J r : ℂ)) ∧
    J 1 = 1 ∧ (∀ r ∈ Set.Ioo (0 : ℝ) 1, deltaAxi l (fun s => (J s : ℂ)) r = 0) ∧
    ContDiffOn ℝ 1 J (Set.Icc 0 1) ∧ MonotoneOn J (Set.Icc 0 1)
  /-- The inhomogeneous zero boundary estimate (CWZ, Proposition 7.1). -/
  meridional_estimates :
    ∀ (l ν : ℝ) (lam : ℂ), l ≠ 0 → 0 < ν → ν < c9 * min |l| 1 → l * lam.im ≤ min c7 c8 * (|ν * l|) ^ (1 / 2 : ℝ) →
    ∃ K : ℝ, 0 < K ∧ K ≤ frozenC ∧ ∀ (J1 F : ℝ → ℂ), IsRadialStrongZero J1 → RadialL2 F →
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, -(ν : ℂ) * deltaAxi l J1 r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * J1 r = F r) →
      J1 1 = 0 → ((|ν * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) *
        radL2Norm J1 + ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) *
        (∫ r in Set.Ioo (0 : ℝ) 1, r ^ 2 * ‖J1 r‖) ≤ K * radL2Norm F
open FourierTransform
abbrev PipeVelocity (Lz : ℝ) := Lp Space3C 2 (pipeMeasure Lz)
def StokesExpansion (s : ℂ) (ν K G U H₁ H₂ : ℝ) : Prop := ∃ (d : ℕ → ℝ) (g v : ℕ → ℂ) (A B : ℝ), (∀ i, 0 < d i ∧ (s + ((ν * d i : ℝ) : ℂ)) * v i = g i) ∧
    HasSum (fun i => ‖g i‖ ^ 2) (G ^ 2) ∧ HasSum (fun i => ‖v i‖ ^ 2) (U ^ 2) ∧ HasSum (fun i => d i * ‖v i‖ ^ 2) A ∧ HasSum (fun i => d i ^ 2 * ‖v i‖ ^ 2) B ∧
    H₁ ^ 2 ≤ K ^ 2 * A ∧ H₂ ^ 2 ≤ K ^ 2 * B
def ShiftedStokes (Lz ν : ℝ) (s : ℂ) (g w : Space3 → Space3C) : Prop := InDomainLnu Lz w ∧ InHPipeC Lz w ∧ ContinuousOn w {x | radSq3 x ≤ 1} ∧
  IsAxialPeriodic Lz w ∧ (∀ x, radSq3 x = 1 → w x = 0) ∧ ∃ p : Space3 → ℂ, InH1Pipe Lz p ∧ IsAxialPeriodic Lz p ∧ ∀ᵐ x ∂pipeMeasure Lz,
    s • w x - (ν : ℂ) • weakLapPipe Lz w x + weakGradPipeC Lz p x = g x
structure LinearBackground (Lz : ℝ) where
  C_pde : ℝ
  constant_large : 6400 ≤ C_pde
  stokes_at_two : ∀ (ν : ℝ), 0 < ν → ∀ f, MemLp f 2 (pipeMeasure Lz) →
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) → ∃ u, ShiftedStokes Lz ν 2 f u
  orbit_exists : ∀ (ν : ℝ), 0 < ν → ∀ u_in, InHPipeC Lz u_in →
    ∃ u, IsSemigroupSol Lz ν u_in u
  stokes_spectrum : ∃ K : ℝ, 0 ≤ K ∧ 4 * K ^ 2 ≤ C_pde ∧ ∀ (ν : ℝ) (s : ℂ) (g : Space3 → Space3C),
    0 < ν → 1 ≤ s.re → InHPipeC Lz g → ∃ w, ShiftedStokes Lz ν s g w ∧
      StokesExpansion s ν K (normL2Pipe Lz g) (normL2Pipe Lz w) (normH1Pipe Lz w) (normH2Pipe Lz w)
  smooth_extension : ∀ (ν : ℝ) (s : ℂ) (f u : Space3 → Space3C),
    0 < ν → IsResolventSol Lz ν s f u → IsSmoothPeriodicPipe Lz f →
    ∃ (U : Space3 → Space3C) (P : Space3 → ℂ), IsSmoothPeriodicPipe Lz U ∧ IsSmoothPeriodicPipe Lz P ∧
      (∀ x, radSq3 x ≤ 1 → U x = u x) ∧ ∀ᵐ x ∂pipeMeasure Lz,
        s • u x - (ν : ℂ) • weakLapPipe Lz u x + (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x +
          mkSpace3C 0 0 (-2 * WfieldC u x) + weakGradPipeC Lz P x = f x
  smooth_dense : ∀ f : Space3 → Space3C, MemLp f 2 (pipeMeasure Lz) →
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) → ∃ F : ℕ → Space3 → Space3C,
    (∀ j, IsSmoothPeriodicPipe Lz (F j) ∧ ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (F j) x = 0) ∧
    Tendsto (fun j => normL2Pipe Lz (F j - f)) atTop (𝓝 0) ∧
    (InH1Pipe Lz f → Tendsto (fun j => normH1Pipe Lz (F j - f)) atTop (𝓝 0)) ∧
    (InH2Pipe Lz f → Tendsto (fun j => normH2Pipe Lz (F j - f)) atTop (𝓝 0))
def SobolevStrongOn (Lz ν : ℝ) (u₀ : Space3 → Space3) (T : ℝ)
    (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ) : Prop := 0 < T ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, InH10SigmaPipeR Lz (u t)) ∧
  (∀ s ∈ Set.Ico (0 : ℝ) T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ico (0 : ℝ) T, |t - s| < δ → normH1Pipe Lz (fun x => u t x - u s x) < ε) ∧
  IntegrableOn (fun t => normH2Pipe Lz (u t) ^ 2) (Set.Ioo (0 : ℝ) T) ∧ ∃ d : ℝ → Space3 → Space3, MemLp (Function.uncurry d) 2
      ((volume.restrict (Set.Ioo 0 T)).prod (pipeMeasure Lz)) ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, u t x = u₀ x + ∫ s in Set.Ioo 0 t, d s x) ∧
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), InH2Pipe Lz (u t) ∧ InH1Pipe Lz (P t) ∧ ∀ᵐ x ∂pipeMeasure Lz, d t x - ν • weakLapPipe Lz (u t) x +
        poiseuilleV x • weakDerivPipe Lz 2 (u t) x + mkSpace3 0 0 (-2 * WfieldR (u t) x) + (WithLp.toLp 2 fun i => weakDerivPipe Lz i (P t) x) =
        -(∑ i : Fin 3, u t x i • weakDerivPipe Lz i (u t) x)
def StrongCompetitor (Lz ν : ℝ) (u₀ : Space3 → Space3) (T : ℝ)
    (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ) : Prop := IsStrongPertNSSolOn Lz ν u₀ T u P ∨ SobolevStrongOn Lz ν u₀ T u P
section
/-- The finite-dimensional velocity space is complete. -/
local instance (priority := 2000) velocityComplete : CompleteSpace Space3 :=
  PiLp.completeSpace 2 (fun _ : Fin 3 => ℝ)

/-- Local existence with the blow-up alternative and propagation of regularity for H³ data.
No uniqueness assumption is needed. -/
def LocalExistence (Lz : ℝ) : Prop :=
  ∀ (ν : ℝ), 0 < ν →
      (∀ (u_in : Space3 → Space3), InH10SigmaPipeR Lz u_in → ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ), (IsGlobalStrongPertNSSol Lz ν u_in u P ∨
            ∃ Tmax : ℝ, 0 < Tmax ∧ IsStrongPertNSSolOn Lz ν u_in Tmax u P ∧ ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ t < Tmax ∧ M < normH1Pipe Lz (u t))) ∧
      (∀ (u_in : Space3 → Space3) (T : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ), InH3Pipe Lz u_in → IsStrongPertNSSolOn Lz ν u_in T u P →
        (∀ t : ℝ, 0 ≤ t → t < T → InH2Pipe Lz (u t)) ∧ (∀ t0 : ℝ, 0 ≤ t0 → t0 < T → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < T → |t - t0| < δ →
            normH2Pipe Lz (fun x => u t x - u t0 x) < ε) ∧ (∀ T1 : ℝ, 0 < T1 → T1 < T →
          IntegrableOn (fun t : ℝ => normH3Pipe Lz (u t) ^ 2) (Set.Ioo (0 : ℝ) T1) volume))
end

def SobolevResolvent (Lz ν : ℝ) (s : ℂ) (f u : Space3 → Space3C) : Prop := InDomainLnu Lz u ∧ InHPipeC Lz u ∧
  ∃ P : Space3 → ℂ, InH1Pipe Lz P ∧ IsAxialPeriodic Lz P ∧ ∀ᵐ x ∂pipeMeasure Lz, s • u x - (ν : ℂ) • weakLapPipe Lz u x +
      (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x + mkSpace3C 0 0 (-2 * WfieldC u x) + weakGradPipeC Lz P x = f x
def SemigroupBound (Lz ν μ C : ℝ) : Prop := ∃ Y : Submodule ℂ (PipeVelocity Lz), IsClosed (Y : Set (PipeVelocity Lz)) ∧
    (∀ X : PipeVelocity Lz, X ∈ Y ↔ InHPipeC Lz X) ∧ ∃ S : ℝ → Y →L[ℂ] Y, S 0 = 1 ∧ (∀ r t, 0 ≤ r → 0 ≤ t → S (r+t) = S r * S t) ∧
      (∀ t, 0 ≤ t → ‖S t‖ ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ*t)) ∧ (∀ X : Y, ContinuousOn (fun t => S t X) (Ici 0) ∧
        ∃ u, IsSemigroupSol Lz ν X.val u ∧ ∀ t, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, (S t X).val x = u t x) ∧
      ∀ s : ℂ, -μ ≤ s.re → ∃ R : Y →L[ℂ] Y, ‖R‖ ≤ C * ν ^ (-(37 / 16 : ℝ)) ∧
        (∀ (f : Space3 → Space3C) (hf : MemLp f 2 (pipeMeasure Lz)) u, IsResolventSol Lz ν s f u → ∃ X : Y, (∀ W : Y, inner ℂ (hf.toLp f - X.val) W.val = 0) ∧
            ∀ᵐ x ∂pipeMeasure Lz, (R X).val x = u x) ∧ (∀ W : Y, InDomainLnu Lz W.val ↔ ∃ X : Y, R X = W) ∧ ∀ X : Y,
        (∃ v, IsResolventSol Lz ν s X.val v ∧ ∀ᵐ x ∂pipeMeasure Lz, (R X).val x = v x) ∧
        IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • (S t X).val) (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • (S t X).val) = (R X).val ∧
        ∀ W : Y, (R X = W ↔ SobolevResolvent Lz ν s X.val W.val) ∧ (R X = W ↔ HasDerivWithinAt (fun t => S t W) (s • W - X) (Ici 0) 0)
def DissipationBound (Lz ν μ C : ℝ) : Prop := ∀ u₀ u, InHPipeC Lz u₀ → IsSemigroupSol Lz ν u₀ u →
    let D := fun t => Real.exp (μ*t)^2 * (2 * ν * normGradL2Pipe Lz (u t)^2)
    let B := 4 * Real.exp 2 ^ 2 * (1 + μ * (C * ν ^ (-(37 / 16 : ℝ))) ^ 2 +
      (C * ν ^ (-(33 / 16 : ℝ))) ^ 2) * normL2Pipe Lz u₀ ^ 2
    IntegrableOn D (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), D t) ≤ B ∧ ∀ T, 0 ≤ T → (Real.exp (μ*T) * normL2Pipe Lz (u T))^2 + (∫ t in Ioc 0 T, D t) ≤ B

/-! ## Additional linear evolution hypotheses for the larger-data theorems -/
abbrev TimeL2 (E : Type) [NormedAddCommGroup E] := Lp (α := ℝ) E 2 volume
abbrev JetIndex := Option (Fin 3 × Option (Fin 3))
abbrev RealFlow := ℝ → Space3 → Space3
abbrev H2Data (Lz : ℝ) := PiLp 2 (fun _ : JetIndex => PipeVelocity Lz)
def closedPipe : Set Space3 := {y | radSq3 y ≤ 1}
def closedTube (T : ℝ) : Set (ℝ × Space3) := Ioo 0 T ×ˢ closedPipe

def DrivenOn (carrier : RealFlow) (Lz ν : ℝ) (u_in : Space3 → Space3) (T : ℝ)
    (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ) : Prop := 0 < T ∧ (∀ t : ℝ, 0 ≤ t → t < T → InH10SigmaPipeR Lz (u t)) ∧ (∀ᵐ x ∂pipeMeasure Lz, u 0 x = u_in x) ∧
  (∀ t0 : ℝ, 0 ≤ t0 → t0 < T → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < T → |t - t0| < δ → normH1Pipe Lz (fun x => u t x - u t0 x) < ε) ∧
  (∀ T1 : ℝ, 0 < T1 → T1 < T → IntegrableOn (fun t : ℝ => normH2Pipe Lz (u t) ^ 2) (Set.Ioo (0 : ℝ) T1) volume) ∧ (∀ t : ℝ, 0 < t → t < T →
    ContDiffOn ℝ ∞ (u t) PipeOpen ∧ IsAxialPeriodic Lz (u t) ∧ ContDiffOn ℝ ∞ (P t) PipeOpen ∧ IsAxialPeriodic Lz (P t) ∧
    (∀ x : Space3, radSq3 x = 1 → u t x = 0)) ∧ (ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ {x : Space3 | radSq3 x ≤ 1}) ∧ ∀ t ∈ Set.Ioo (0 : ℝ) T, InH2Pipe Lz (u t) ∧ InH3Pipe Lz (u t) ∧
      ContDiffOn ℝ ∞ (P t) {x : Space3 | radSq3 x ≤ 1}) ∧ (∀ t : ℝ, 0 < t → t < T → ∀ x : Space3, x ∈ PipeOpen → deriv (fun s : ℝ => u s x) t - ν • lap3R (u t) x +
      poiseuilleV x • partial3 2 (u t) x + mkSpace3 0 0 (-2 * WfieldR (u t) x) + grad3R (P t) x = -advect3R (carrier t) (carrier t) x ∧ div3R (u t) x = 0)

/-- Existence and finite-time regularity of the unweighted homogeneous linear response.
This background premise contains no uniform bound in ν, period or time. -/
def LinearRegularity (Lz : ℝ) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Space3 → Space3, InH3Pipe Lz u₀ → InH10SigmaPipeR Lz u₀ →
    ∀ Tmax : ℝ, 0 < Tmax → ∃ (v : RealFlow) (Q : ℝ → Space3 → ℝ),
      DrivenOn 0 Lz ν u₀ Tmax v Q

/-- The force is smooth before the cutoff, and zero afterwards. -/
def TruncatedSource (Lz T : ℝ) (H : TimeL2 (PipeVelocity Lz)) : Prop :=
  ∃ f : ℝ × Space3 → Space3C, ContDiffOn ℝ ∞ f (closedTube T) ∧
    ∀ᵐ t : ℝ, (t ∈ Ioo (0 : ℝ) T → ∀ᵐ x ∂pipeMeasure Lz, H t x = f (t,x)) ∧
      (t ∉ Ioo (0 : ℝ) T → H t = 0)

/-- Strong evolution of the transported Stokes field without the lift term.
The last nine slots of J are padding for the H¹ graph. -/
structure TransportOrbit (Lz ν σ T : ℝ) (H : TimeL2 (PipeVelocity Lz))
    (E : ℝ → PipeVelocity Lz) (J : ℝ → H2Data Lz) : Prop where
  cont : ContinuousOn E (Ici 0)
  diff : ∀ t, 0 < t → t ≠ T → DifferentiableAt ℝ E t
  meas : AEStronglyMeasurable J volume
  localH1 : ∀ R > (0 : ℝ), IntegrableOn (fun t => ‖J t‖^2) (Ioc 0 R)
  field : ∀ᵐ t : ℝ, (t ≤ 0 → J t = 0) ∧
    (0 < t → J t none = E t ∧ InDomainLnu Lz (E t) ∧ InHPipeC Lz (E t) ∧
      (∀ i, HasWeakDerivPipe Lz i (J t none) (J t (some (i,none)))) ∧
      (∀ i j, J t (some (i,some j)) = 0) ∧
      ∃ P, InH1Pipe Lz P ∧ IsAxialPeriodic Lz P ∧
        ∀ᵐ x ∂pipeMeasure Lz, deriv E t x - (ν : ℂ) • weakLapPipe Lz (E t) x +
          (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (E t) x + weakGradPipeC Lz P x =
            σ • E t x + H t x)

/-- A linear parabolic existence and local regularity premise for a given
smooth skew transport and a mean-free, truncated, square-integrable source. -/
def TransportRegularity (Lz : ℝ) : Prop :=
  ∀ (ν σ T : ℝ), 0 < ν → 0 < T →
    ∀ (v₀ : PipeVelocity Lz), InHPipeC Lz v₀ →
    ∀ (H : TimeL2 (PipeVelocity Lz)), TruncatedSource Lz T H →
    (∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H t) x = 0) →
    ∃ E J, TransportOrbit Lz ν σ T H E J ∧ E 0 = v₀

/-! ## 6. Main Theorem Statements (Compared Against `RegistrySolution`) -/
/-- **Theorem 1.1** (`thm:linear`, Quantitative resolvent and enhanced-dissipation semigroup bounds):
    There exists a universal constant `c_* > 0` (independent of `L_z` and `ν`) such that for every
    axial period `L_z > 0` (under `CWZ2023Inputs` and `LinearBackground L_z`), there exist
    `ν₀ = ν₀(L_z) ∈ (0, 1)` and `C = C(L_z) > 0` such that for all `ν ∈ (0, ν₀]` and
    `μ = c_* (ν / L_z)^{1/2}`:
    (i) for `Re s ≥ -μ` and `f ∈ H²(Ω_L)` with `P₀ f = 0`, the unique solution `u = (s - L_ν|_H)⁻¹ ℙ f`
    satisfies eqs. (1.3)--(1.5) (`ν^{-5/8}`, `ν^{-27/32}`, bilinear `ν^{-5/4}`, `∂_z` `ν^{-17/16}`);
    (ii) for `Re s ≥ -μ` and `g ∈ H`, `u = (s - L_ν|_H)⁻¹ g` satisfies eq. (1.6)
    (`ν^{-33/16}`, `ν^{-37/16}`), and the unique evolution on `H` satisfies eq. (1.7)
    (`‖e^{t L_ν} u_in‖_{L²} ≤ C ν^{-33/16} e^{-μ t} ‖u_in‖_{L²}`). The operator statement includes the Laplace representation on the closed half-plane. -/
theorem theorem_1_1 (hCWZ : CWZ2023Inputs) :
    ∃ cStar : ℝ, 0 < cStar ∧
      ∀ (Lz : ℝ) (hLz : 0 < Lz) (_lin : LinearBackground Lz),
        ∃ ν0 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            (∀ (s : ℂ) (f : Space3 → Space3C), -μ ≤ s.re → InH2Pipe Lz f →
              (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
              ∃ u : Space3 → Space3C, IsResolventSol Lz ν s f u ∧
                (∀ u' : Space3 → Space3C, IsResolventSol Lz ν s f u' → ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                (∀ u' : Space3 → Space3C, SobolevResolvent Lz ν s f u' →
                  ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                normL2Pipe Lz (compR_C u) ≤ C * ν ^ (-(5 / 8 : ℝ)) * normH2Pipe Lz f ∧
                normL2Pipe Lz u ≤ C * ν ^ (-(27 / 32 : ℝ)) * normH2Pipe Lz f ∧
                Summable (fun p : ℤ × ℤ => if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ∧
                (∑' p : ℤ × ℤ, if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ≤
                  C * ν ^ (-(5 / 4 : ℝ)) * normH2Pipe Lz f ^ 2 ∧
                normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) + normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ≤
                  C * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f) ∧
            (∀ (s : ℂ) (g : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
              ∃ u : Space3 → Space3C, IsResolventSol Lz ν s g u ∧
                (∀ u' : Space3 → Space3C, IsResolventSol Lz ν s g u' → ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                (∀ u' : Space3 → Space3C, SobolevResolvent Lz ν s g u' →
                  ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                normL2Pipe Lz (compR_C u) + normL2Pipe Lz (compZ_C u) ≤ C * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
                normL2Pipe Lz u ≤ C * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g) ∧
            (∀ (u_in : Space3 → Space3C), InHPipeC Lz u_in →
              ∃ u : ℝ → Space3 → Space3C, IsSemigroupSol Lz ν u_in u ∧
                (∀ v : ℝ → Space3 → Space3C, IsSemigroupSol Lz ν u_in v →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, v t x = u t x) ∧
                ∀ t : ℝ, 0 ≤ t → normL2Pipe Lz (u t) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normL2Pipe Lz u_in) ∧
            SemigroupBound Lz ν μ C ∧ DissipationBound Lz ν μ C := by
  sorry
/-- **Theorem 1.2** (`thm:main`, Nonlinear stability and transition threshold in `H³`):
    There exist universal constants `c_* > 0` and `c₀ ∈ (0, λ₁(D)/4)` such that for every
    `L_z > 0` (under `CWZ2023Inputs` and `LinearBackground L_z`, `LocalExistence L_z`), there exist `ν₀ ∈ (0, 1)`,
    `ε₀ > 0`, and `C > 0` such that whenever `ν ∈ (0, ν₀]` and `u_in ∈ H³(Ω_L) ∩ H¹_{0,σ}(Ω_L)`
    satisfies `‖u_in‖_{H³} ≤ ε₀ ν^{135/32}`, the perturbed 3D pipe Navier--Stokes system (1.2)
    admits a unique global strong `H²/H³` solution (smooth for `t > 0`) obeying (1.9)--(1.11) with 2C for the comparison of the two right-hand sides. -/
theorem theorem_1_2 (hCWZ : CWZ2023Inputs) :
    ∃ cStar c0 : ℝ, 0 < cStar ∧ 0 < c0 ∧ c0 = 1/4 ∧ c0 < (1/4 : ℝ) * lambda1Disk ∧
      ∀ (Lz : ℝ) (hLz : 0 < Lz) (_lin : LinearBackground Lz) (_loc : LocalExistence Lz),
        ∃ ν0 ε0 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < ε0 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            ∀ u_in : Space3 → Space3, InH3Pipe Lz u_in → InH10SigmaPipeR Lz u_in →
              normH3Pipe Lz u_in ≤ ε0 * ν ^ (135 / 32 : ℝ) →
              ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
                IsGlobalH3StrongPertNSSol Lz ν u_in u P ∧
                (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
                  (∀ T > 0, StrongCompetitor Lz ν u_in T u' P') →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
                (∀ t : ℝ, 0 ≤ t →
                  normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH1Disk (zeroModeHoriz Lz (u t)) ≤ C * Real.exp (-(c0 * ν * t)) * normH3Pipe Lz u_in ∧
                  normH2Disk (zeroModeAxial Lz (u t)) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c0 * ν * t)) * normH3Pipe Lz u_in ∧
                  normLinfPipe Lz (u t) ≤ C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c0 * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * normH3Pipe Lz u_in ∧
                  C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c0 * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) *
                    normH3Pipe Lz u_in ≤ (2 * C) * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c0 * ν * t)) ∧
                  normLinfPipe Lz (u t) ≤ C * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c0 * ν * t))) := by
  sorry
/-- **Theorem 1.3** (`thm:H1`, Pure-`H¹` nonlinear stability and transition threshold):
    There exist universal constants `c_* > 0` and `c₀ ∈ (0, λ₁(D)/4)` such that for every
    `L_z > 0` (under `CWZ2023Inputs` and `LinearBackground L_z`, `LocalExistence L_z`), there exist `ν₀ ∈ (0, 1)`,
    `ε₁ > 0`, and `C > 0` such that whenever `ν ∈ (0, ν₀]` and `u_in ∈ H¹_{0,σ}(Ω_L)`
    satisfies `‖u_in‖_{H¹} ≤ ε₁ ν^{45/8}`, the perturbed 3D pipe Navier--Stokes system (1.2)
    admits a unique global strong solution (smooth for `t > 0`) obeying the decay bounds of
    Theorem 1.3 (`ν^{-33/16}`, `ν^{-131/48}`, `ν^{-1/2}`, `ν^{-3/2}`). -/
theorem theorem_1_3 (hCWZ : CWZ2023Inputs) :
    ∃ cStar c0 : ℝ, 0 < cStar ∧ 0 < c0 ∧ c0 = 1/4 ∧ c0 < (1/4 : ℝ) * lambda1Disk ∧
      ∀ (Lz : ℝ) (hLz : 0 < Lz) (_lin : LinearBackground Lz) (_loc : LocalExistence Lz),
        ∃ ν0 ε1 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < ε1 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            ∀ u_in : Space3 → Space3, InH10SigmaPipeR Lz u_in →
              normH1Pipe Lz u_in ≤ ε1 * ν ^ (45 / 8 : ℝ) →
              ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
                IsGlobalStrongPertNSSol Lz ν u_in u P ∧
                (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
                  (∀ T > 0, StrongCompetitor Lz ν u_in T u' P') →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
                (∀ t : ℝ, 0 ≤ t →
                  normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normH1Pipe Lz u_in ∧
                  normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(131 / 48 : ℝ)) * Real.exp (-μ * t) * normH1Pipe Lz u_in ∧
                  normH1Disk (zeroModeHoriz Lz (u t)) ≤ C * ν ^ (-(1 / 2 : ℝ)) * Real.exp (-(c0 * ν * t)) * normH1Pipe Lz u_in ∧
                  normH1Disk (zeroModeAxial Lz (u t)) ≤ C * ν ^ (-(3 / 2 : ℝ)) * Real.exp (-(c0 * ν * t)) * normH1Pipe Lz u_in) := by
  sorry

/-- **Theorem 1.4** (`thm:stability`). Given the radial and linear hypotheses,
    local strong-solution theory and qualitative existence for transported Stokes,
    the H¹ radius ε₂ν⁴ suffices at each fixed period. -/
theorem theorem_1_4 (cwz : CWZ2023Inputs) :
    ∃ c : ℝ, 0 < c ∧ c = 1/4 ∧
      ∀ (Lz : ℝ) (hL : 0 < Lz) (_lin : LinearBackground Lz)
        (_loc : LocalExistence Lz) (_tr : TransportRegularity Lz),
        ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
        ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
        ∀ u₀ : Space3 → Space3, InH10SigmaPipeR Lz u₀ →
          normH1Pipe Lz u₀ ≤ ε * ν ^ (4 : ℕ) →
          ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
            (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
              (∀ T > 0, StrongCompetitor Lz ν u₀ T u' P') →
              ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧ ∀ t ≥ 0,
            normL2Pipe Lz (u t) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c*ν*t)) * normH1Pipe Lz u₀ ∧
            normH1Pipe Lz (u t) ≤ C * ν ^ (-(5/3 : ℝ)) * Real.exp (-(c*ν*t)) * normH1Pipe Lz u₀ := by
  sorry

/-- **Theorem 1.5** (`thm:smooth`). Under the hypotheses of Theorem 1.4
    and qualitative regularity of the homogeneous linear flow, H³ data
    of order ν^(173/48) give viscous decay. At order ν^(25/6) the very
    same solution has enhanced decay of the nonzero axial modes.
    The same two rate constants also work in Theorem 1.2. -/
theorem theorem_1_5 (cwz : CWZ2023Inputs) :
    ∃ cStar c₀ : ℝ, 0 < cStar ∧ 0 < c₀ ∧ c₀ = 1/4 ∧ c₀ < (1/4 : ℝ) * lambda1Disk ∧
      (∀ (Lz : ℝ) (hLz : 0 < Lz) (_lin : LinearBackground Lz) (_loc : LocalExistence Lz),
        ∃ ν0 ε0 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < ε0 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            ∀ u_in : Space3 → Space3, InH3Pipe Lz u_in → InH10SigmaPipeR Lz u_in →
              normH3Pipe Lz u_in ≤ ε0 * ν ^ (135 / 32 : ℝ) →
              ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
                IsGlobalH3StrongPertNSSol Lz ν u_in u P ∧
                (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
                  (∀ T > 0, StrongCompetitor Lz ν u_in T u' P') →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
                (∀ t : ℝ, 0 ≤ t →
                  normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH1Disk (zeroModeHoriz Lz (u t)) ≤ C * Real.exp (-(c₀ * ν * t)) * normH3Pipe Lz u_in ∧
                  normH2Disk (zeroModeAxial Lz (u t)) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c₀ * ν * t)) * normH3Pipe Lz u_in ∧
                  normLinfPipe Lz (u t) ≤ C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c₀ * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * normH3Pipe Lz u_in ∧
                  C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c₀ * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) *
                    normH3Pipe Lz u_in ≤ (2 * C) * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c₀ * ν * t)) ∧
                  normLinfPipe Lz (u t) ≤ C * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c₀ * ν * t)))) ∧
      ∀ (Lz : ℝ) (hL : 0 < Lz) (_lin : LinearBackground Lz)
        (_loc : LocalExistence Lz) (_tr : TransportRegularity Lz) (_reg : LinearRegularity Lz),
        ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
        ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
        let μ := cStar * (ν/Lz) ^ (1/2 : ℝ)
        ∀ u₀ : Space3 → Space3, InH3Pipe Lz u₀ → InH10SigmaPipeR Lz u₀ →
          normH3Pipe Lz u₀ ≤ ε * ν ^ (173/48 : ℝ) →
          ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
            (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
              (∀ T > 0, StrongCompetitor Lz ν u₀ T u' P') →
              ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
            (∀ t ≥ 0,
              normL2Pipe Lz (u t) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀ ∧
              normH1Pipe Lz (u t) ≤ C * ν ^ (-(5/4 : ℝ)) * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀) ∧
            (normH3Pipe Lz u₀ ≤ ε * ν ^ (25/6 : ℝ) → ∀ t ≥ 0,
              normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤
                C * ν ^ (-(5/8 : ℝ)) * Real.exp (-μ*t) * normH3Pipe Lz u₀ ∧
              normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤
                C * ν ^ (-(5/4 : ℝ)) * Real.exp (-μ*t) * normH3Pipe Lz u₀ ∧
              normH1Disk (zeroModeHoriz Lz (u t)) ≤
                C * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀ ∧
              normH1Disk (zeroModeAxial Lz (u t)) ≤
                C * ν ^ (-(1 : ℝ)) * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀) := by
  sorry

end PipePoiseuille
