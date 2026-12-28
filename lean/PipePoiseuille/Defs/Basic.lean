-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.RegistryDefs

/-! # Auxiliary definitions for the pipe and radial equations -/

@[expose] public section

noncomputable section

namespace PipePoiseuille

open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace
open MeasureTheory Set Filter Topology

def lap2R (f : Space2 → ℝ) (x : Space2) : ℝ := ∑ i : Fin 2, partial2 i (partial2 i f) x
def cwzATilde (l ν : ℝ) (lam : ℂ) : ℝ := (‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖) ^ (1 / 2 : ℝ) + (|l / ν|) ^ (1 / 3 : ℝ) + 1 + |l|
def timeLp (T : ℝ) (p : ℝ≥0∞) (g : ℝ → ℝ) : ℝ := (eLpNorm g p (volume.restrict (Set.Ioo (0 : ℝ) T))).toReal
def timeL2 (T : ℝ) (g : ℝ → ℝ) : ℝ := timeLp T 2 g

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

abbrev TimeL2 (E : Type) [NormedAddCommGroup E] := Lp (α := ℝ) E 2 volume
abbrev SlabVector := Lp (α := ℝ × Space3) Space3 2 volume
def fluctuation (Lz μ t : ℝ) (u : Space3 → Space3) (x : Space3) := Real.exp (μ * t) • nonZeroAxialR Lz u x
abbrev Field := ℝ × Space3 → Space3
def Observed (dir : Option (ℝ × Space3)) (p : ℝ × Space3) (f : Field) (a : Space3) : Prop := match dir with
  | none => f p = a
  | some e => HasDerivAt (fun r : ℝ => f (p + r • e)) a 0
abbrev DiskVector := Lp (α := ℝ × Space2) Space2 2 volume
inductive DiskLevel where
  | roll | rollTime | streak | streakGradient
  deriving DecidableEq
def diskDirection (k : DiskLevel) (i : Fin 2) : Option (ℝ × Space3) := match k with
  | .rollTime => some (1,0)
  | .streakGradient => some (0,basis3 i.castSucc)
  | _ => none
def diskAxis (k : DiskLevel) (i : Fin 2) : Space3 →L[ℝ] ℝ := match k with
  | .roll | .rollTime => PiLp.proj 2 _ i.castSucc
  | .streak => if i = 0 then PiLp.proj 2 _ 2 else 0
  | .streakGradient => PiLp.proj 2 _ 2
def diskObserve (k : DiskLevel) (p : ℝ × Space2) (f : Field) (a : Space2) : Prop :=
  ∀ i, ∃ v, Observed (diskDirection k i) (p.1,mkSpace3 (p.2 0) (p.2 1) 0) f v ∧ diskAxis k i v = a i
def meanWeighted (Lz α : ℝ) (u : ℝ → Space3 → Space3) : Field := fun p => Real.exp (α * p.1) • axialMeanR Lz (u p.1) p.2
def meanRate (Lz α : ℝ) (u : ℝ → Space3 → Space3) : Field := fun p => deriv (fun s => meanWeighted Lz α u (s,p.2)) p.1
def meanDiffusion (Lz α : ℝ) (u : ℝ → Space3 → Space3) : Field := fun p => -meanWeighted Lz α (fun s => lap3R (u s)) p
def meanSource (Lz α : ℝ) (u : ℝ → Space3 → Space3) : Field := fun p =>
  let n := nonZeroAxialR Lz (u p.1)
  mkSpace3 0 0 (2 * WfieldR (fun x => meanWeighted Lz α u (p.1,x)) p.2) -
    Real.exp (α * p.1) • axialMeanR Lz (advect3R n n) p.2
def meanAdvection (Lz α : ℝ) (u : ℝ → Space3 → Space3) : Field := fun p =>
  let m := axialMeanR Lz (u p.1)
  Real.exp (α * p.1) • advect3R m m p.2
abbrev DiskLaw := DiskVector → DiskVector → DiskVector → DiskVector → DiskVector → Prop
def diskLaw (k : DiskLevel) (Lz α T : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ) : DiskLaw :=
  fun d l v h g => ∃ b c : ℝ, 0 ≤ b ∧ b ≤ c ∧ c ≤ T ∧ ∀ᵐ p : ℝ × Space2, if p.1 ∈ Set.Ioo b c ∧ p.2 ∈ Disk then
      let x := mkSpace3 (p.2 0) (p.2 1) 0
      let e := if k = .rollTime then α • mkSpace2 (meanAdvection Lz α u (p.1,x) 0)
        (meanAdvection Lz α u (p.1,x) 1) else 0
      diskObserve k p (meanRate Lz α u) (d p) ∧ diskObserve k p (meanDiffusion Lz α u) (l p) ∧
      diskObserve k p (meanWeighted Lz α u) (v p) ∧ diskObserve k p (meanSource Lz α u) (h p - e) ∧ diskObserve k p (fun y => -meanAdvection Lz α u y -
        meanWeighted Lz α (fun t => grad3R (P t)) y) (g p + e)
    else d p = 0 ∧ l p = 0 ∧ v p = 0 ∧ h p = 0 ∧ g p = 0
structure DiskSample (ν c : ℝ) where
  dt : DiskVector
  diffusion : DiskVector
  base : DiskVector
  test : DiskVector
  source : DiskVector
  nonlinear : DiskVector
  skew : DiskVector
  feedback : DiskVector
  initial : ℝ
  final : ℝ
  D : ℝ
  T₄ : ℝ
  time_parts : inner ℝ dt test = (final ^ 2 - initial ^ 2) / 2
  space_parts : inner ℝ diffusion test = D ^ 2
  poincare : lambda1Disk * inner ℝ base test ≤ D ^ 2
  cancellation : inner ℝ skew test = 0
  nonneg : 0 ≤ D ∧ 0 ≤ T₄
def DiskSample.inputs {ν c : ℝ} (w : DiskSample ν c) (K F R E : ℝ) : Prop := ‖w.test‖ ≤ K * w.D ∧ ‖w.source‖ ≤ K * F ∧
  ‖w.nonlinear‖ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * R) * E ∧ inner ℝ w.feedback w.test ≤ K * R * w.T₄ ^ 2 ∧ w.T₄ ≤ K * w.D
def DiskTests (law : DiskLaw) (K ν c a F R E : ℝ) : Prop := ∃ (s t : ℕ → DiskSample ν c) (A Z : ℝ), Tendsto (fun j => (s j).final ^ 2) atTop (𝓝 A) ∧
    Tendsto (fun j => (t j).D ^ 2) atTop (𝓝 Z) ∧ E ^ 2 ≤ 2 * K ^ 2 * (A + ν * Z) ∧ ∀ w ∈ ({s,t} : Set (ℕ → DiskSample ν c)), ∃ i : ℝ, i ≤ (K * a) ^ 2 ∧
      Tendsto (fun j => (w j).initial ^ 2) atTop (𝓝 i) ∧ ∀ j,
        law (w j).dt (w j).diffusion (w j).base (w j).source ((w j).nonlinear + (w j).skew + (w j).feedback) ∧ (w j).inputs K F R E
def DiskConstants (K C δ : ℝ) : Prop := 1 ≤ K ∧ 8 * K ^ 3 * δ ≤ 1 ∧ 16 * (8 * K ^ 3) ^ 3 ≤ C
def axialLine (x : Space2) (z : ℝ) := mkSpace3 (x 0) (x 1) z
def lineMean (Lz : ℝ) (x : Space2) (f : Space3 → ℝ) : ℝ := Lz⁻¹ * ∫ z in (0 : ℝ)..Lz, f (axialLine x z)
def ZeroStreakTrace (Lz Tmax : ℝ) (u : ℝ → Space3 → Space3) : Prop := ∀ t ∈ Set.Ioo (0 : ℝ) Tmax, ∀ x : Space2, x 0 ^ 2 + x 1 ^ 2 = 1 →
    Tendsto (lap2R (zeroModeAxial Lz (u t))) (𝓝[Disk] x) (𝓝 0)
def weightedConvection (μ t : ℝ) (u : Space3 → Space3) (x : Space3) := Real.exp (μ * t) • advect3R u u x
abbrev JetIndex := Option (Fin 3 × Option (Fin 3))
abbrev PipeJet (Lz : ℝ) := PiLp 2 (fun _ : JetIndex => Lp Space3 2 (pipeMeasure Lz))
abbrev RealFlow := ℝ → Space3 → Space3
def jetField (f : Space3 → Space3) : JetIndex → Space3 → Space3
  | none => f
  | some (i,none) => partial3 i f
  | some (i,some j) => partial3 i (partial3 j f)
def weightedSelf (Lz μ : ℝ) (u : RealFlow) : RealFlow := fun t x =>
  let v := fluctuation Lz μ t (u t)
  Real.exp (-(μ * t)) • advect3R v v x
def meanCross (Lz μ : ℝ) (u a : RealFlow) : RealFlow := fun t x =>
  let v := fluctuation Lz μ t (u t)
  advect3R (a t) v x + advect3R v (a t) x
def rollField (Lz : ℝ) (u : RealFlow) : RealFlow := fun t x =>
  let m := axialMeanR Lz (u t) x
  mkSpace3 (m 0) (m 1) 0
def streakField (Lz : ℝ) (u : RealFlow) : RealFlow := fun t x => axialMeanR Lz (u t) x - rollField Lz u t x
def forcingField (Lz μ : ℝ) (u : RealFlow) : RealFlow := fun t => nonZeroAxialR Lz (weightedConvection μ t (u t))
def jetSlices (Lz T : ℝ) (f : RealFlow) (p : TimeL2 (PipeJet Lz))
    (d : TimeL2 (Lp Space3 2 (pipeMeasure Lz))) : Prop := ∀ᵐ t : ℝ, if t ∈ Set.Ioo (0 : ℝ) T then
    (∀ i : JetIndex, ∀ᵐ x ∂pipeMeasure Lz, p t i x = jetField (f t) i x) ∧ (∀ᵐ x ∂pipeMeasure Lz, d t x = deriv (fun s => f s x) t)
  else p t = 0 ∧ d t = 0
def EllipticTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K ν μ D V A L H Y : ℝ) : Prop := ∃ dt v adv lift h S : E, S = -dt + μ • v - adv + (2 : ℝ) • lift + h ∧ ν * Y ≤ K * ‖S‖ ∧ ‖dt‖ ≤ K * D ∧ ‖v‖ ≤ K * V ∧
    ‖adv‖ ≤ K * A ∧ ‖lift‖ ≤ K * L ∧ ‖h‖ ≤ K * H
abbrev PipeFirst := PiLp 2 (fun _ : Fin 4 => SlabVector)
abbrev DiskFirst := PiLp 2 (fun _ : Fin 3 => DiskVector)
abbrev PipeSlice (Lz : ℝ) := Lp Space3 2 (pipeMeasure Lz)
abbrev DiskSlice := Lp Space2 2 diskMeasure
abbrev StreakVector := Lp (α := ℝ × Space2) Space3 2 volume
def streakJet (b : Space2 → ℝ) (x : Space2) : Space3 := mkSpace3 (b x) (partial2 0 b x) (partial2 1 b x)
def StreakSlices (Lz T : ℝ) (u : RealFlow) (a d l w f : StreakVector) : Prop := ∀ᵐ y : ℝ × Space2, if y.1 ∈ Set.Ioo (0 : ℝ) T ∧ y.2 ∈ Disk then
    let m := zeroModeHoriz Lz (u y.1)
    let z := zeroModeAxial Lz (u y.1)
    let n := nonZeroAxialR Lz (u y.1)
    a y = streakJet (fun x => deriv (fun s => zeroModeAxial Lz (u s) x) y.1) y.2 ∧
    d y = streakJet (lap2R z) y.2 ∧ l y = streakJet (fun x => 2 * (x 0 * m x 0 + x 1 * m x 1)) y.2 ∧
    w y = streakJet (fun x => ∑ i : Fin 2, m x i • partial2 i z x) y.2 ∧
    f y = streakJet (zeroModeAxial Lz (advect3R n n)) y.2
  else a y = 0 ∧ d y = 0 ∧ l y = 0 ∧ w y = 0 ∧ f y = 0
def StreakRate (Lz T : ℝ) (u : RealFlow) (K ν R Z P Y : ℝ) : Prop := ∃ a d l w f : StreakVector, Y = ‖a‖ ∧ StreakSlices Lz T u a d l w f ∧
    ‖d‖ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * Z) ∧ ‖l‖ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * R) ∧ ‖w‖ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * R * Z) ∧ ‖f‖ ≤ K * P
def UpperProducts (sol : RealFlow) (τ Lz : ℝ) (F : TimeL2 (PipeJet Lz)) (C ν μ A B D G J W R Z U I V N T L Yt Ysup : ℝ) : Prop := ∃ (g j w r z u i v n : TimeL2 ℝ)
    (p q s : TimeL2 (PipeJet Lz)) (dp dq ds dF : TimeL2 (PipeSlice Lz)), jetSlices Lz τ (forcingField Lz μ sol) F dF ∧ jetSlices Lz τ (weightedSelf Lz μ sol) p dp ∧
    jetSlices Lz τ (meanCross Lz μ sol (streakField Lz sol)) q dq ∧ jetSlices Lz τ (meanCross Lz μ sol (rollField Lz sol)) s ds ∧
    ‖g‖ ≤ G ∧ ‖j‖ ≤ J ∧ ‖w‖ ≤ W ∧ ‖r‖ ≤ R ∧ ‖z‖ ≤ ν ^ (-(1 / 2 : ℝ)) * Z ∧ ‖u‖ ≤ U ∧ ‖i‖ ≤ I ∧ ‖v‖ ≤ V ∧ ‖n‖ ≤ ν ^ (-(1 / 2 : ℝ)) * N ∧
    Yt = ‖dF‖ ∧ Ysup = (eLpNormEssSup (fun t => F t none) volume).toReal ∧ (∀ᵐ t : ℝ, ‖p t‖ ≤ C * (A * ‖g t‖ + B * ‖j t‖) ∧
      ‖q t‖ ≤ C * (Z * (‖g t‖ + ‖j t‖ + ‖w t‖) + A * ‖z t‖) ∧ ‖s t‖ ≤ C * (D * (‖g t‖ + ‖j t‖ + ‖w t‖) + A * ‖r t‖) ∧
      ‖dp t‖ ≤ C * (μ * A * ‖u t‖ + T * ‖w t‖ + A * ‖i t‖) ∧ ‖dq t‖ ≤ C * (Z * ‖i t‖ + B * ‖v t‖ + A * ‖v t‖) ∧ ‖ds t‖ ≤ C * (D * ‖i t‖ + N * ‖w t‖ + A * ‖n t‖)) ∧
    ∀ᵐ t : ℝ, ‖p t none‖ ≤ C * A * L ∧ ‖q t none‖ ≤ C * Z * L ∧ ‖s t none‖ ≤ C * D * L
/-- Zero-mode horizontal (roll) energy `E0h T` on `[0, T]`. -/
def zeroRollEnergy (Lz ν c0 : ℝ) (u : ℝ → Space3 → Space3) (T : ℝ) : ℝ :=
  Real.sqrt (sSup ((fun s => Real.exp (c0 * ν * s) * normH1Disk (zeroModeHoriz Lz (u s))) '' Icc 0 T) ^ 2 +
    ν * timeL2 T (fun s => Real.exp (c0 * ν * s) * normH2Disk (zeroModeHoriz Lz (u s))) ^ 2)

def HighInterval (Lz ν μ c0 T Tmax C_pde c_ns : ℝ) (u_in : Space3 → Space3) (u : RealFlow)
    (P : ℝ → Space3 → ℝ) (h dth hsup : ℝ) : Prop :=
  let w := fun t => fluctuation Lz μ t (u t)
  let E0h := zeroRollEnergy Lz ν c0 u T
  let v_LinfH2 := sSup ((fun t => normH2Pipe Lz (w t)) '' Set.Icc 0 T)
  let v_LinfLinf := sSup ((fun t => normLinfPipe Lz (w t)) '' Set.Ioo 0 T)
  let wh_H2 := sSup ((fun t => Real.exp (c0 * ν * t) * normH2Disk (zeroModeHoriz Lz (u t))) '' Set.Icc 0 T)
  ∃ (v_L2H3 dv_LinfL4 dv_L2L4 d2v_L2L4 dv_L2Linf E0h_dt wh_H3 E0z2 dtuz : ℝ) (F : TimeL2 (PipeJet Lz)),
    (0 ≤ v_L2H3 ∧ 0 ≤ dv_LinfL4 ∧
     0 ≤ dv_L2L4 ∧ 0 ≤ d2v_L2L4 ∧ 0 ≤ dv_L2Linf ∧ 0 ≤ E0h_dt ∧ 0 ≤ wh_H3 ∧
     0 ≤ E0z2 ∧ 0 ≤ dtuz) ∧
    h = ‖F‖ ∧
    let dtW : ℝ → Space3 → Space3 := fun t x => deriv (fun s => w s x) t
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Set.Icc 0 T)
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let grad_dzv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)))
    let dtv_L2 := timeL2 T (fun t => normL2Pipe Lz (dtW t))
    let dtv_LinfL2 := sSup ((fun t => normL2Pipe Lz (dtW t)) '' Set.Ioo 0 T)
    let grad_dtv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (dtW t))
    (∃ K, 1 ≤ K ∧ 4 * K ^ 2 ≤ C_pde ∧
      EllipticTest PipeFirst K ν μ (dtv_L2 + grad_dtv_L2) gradv_L2L2 grad_dzv_L2 gradv_L2L2 h v_L2H3) ∧
    dv_LinfL4 ≤ C_pde * v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ) ∧
    dv_L2L4 ≤ C_pde * gradv_L2L2 ^ (1 / 4 : ℝ) * v_L2H2 ^ (3 / 4 : ℝ) ∧
    d2v_L2L4 ≤ C_pde * v_L2H2 ^ (1 / 4 : ℝ) * v_L2H3 ^ (3 / 4 : ℝ) ∧
    dv_L2Linf ≤ C_pde * v_L2H2 ^ (1 / 2 : ℝ) * v_L2H3 ^ (1 / 2 : ℝ) ∧
    (∃ K U₀, DiskConstants K C_pde c_ns ∧
      DiskTests (diskLaw .rollTime Lz (c0 * ν) T u P) K ν c0 (ν * normH3Pipe Lz u_in + normH3Pipe Lz u_in ^ 2)
        (μ * (v_LinfLinf * gradv_L2L2) + (dtv_LinfL2 * dv_L2Linf + v_LinfLinf * grad_dtv_L2) +
          c0 * ν ^ (1 / 2 : ℝ) * E0h ^ 2) E0h U₀ ∧
      0 ≤ U₀ ∧ U₀ ≤ E0h_dt ∧ E0h_dt ≤ U₀ + c0 * ν * E0h ∧
      (ZeroStreakTrace Lz Tmax u → DiskTests (diskLaw .streakGradient Lz (c0 * ν) T u P) K ν c0 (normH3Pipe Lz u_in)
        (ν ^ (-(1 / 2 : ℝ)) * E0h + (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4)) E0h E0z2) ∧
      EllipticTest DiskSlice K ν (c0 * ν) E0h_dt E0h (E0h * wh_H2) 0 (v_LinfLinf * v_LinfH1) wh_H2 ∧
      EllipticTest DiskFirst K ν (c0 * ν) (ν ^ (-(1 / 2 : ℝ)) * E0h_dt) (ν ^ (-(1 / 2 : ℝ)) * E0h)
        (ν ^ (-(1 / 2 : ℝ)) * E0h * wh_H2) 0 (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) wh_H3 ∧
      StreakRate Lz T u K ν E0h E0z2 (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) dtuz) ∧
    UpperProducts u T Lz F C_pde ν μ v_LinfLinf dv_LinfL4 wh_H2 v_L2H3 d2v_L2L4 dv_L2Linf wh_H3 E0z2
      gradv_L2L2 grad_dtv_L2 dtuz E0h_dt dtv_LinfL2 v_LinfH1 dth hsup ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, Real.exp (c0 * ν * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2

end PipePoiseuille
