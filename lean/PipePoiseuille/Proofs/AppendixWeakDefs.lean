-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PipePoiseuille.Defs.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Sobolev competitor equations for uniqueness in Appendix E -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
namespace WeakNS

abbrev V := Space3 → Space3
def adv (L : ℝ) (u v : V) (x : Space3) : Space3 :=
  ∑ i : Fin 3, u x i • weakDerivPipe L i v x
def grad (L : ℝ) (p : Space3 → ℝ) (x : Space3) : Space3 :=
  WithLp.toLp 2 fun i => weakDerivPipe L i p x
def At (L ν : ℝ) (u d : V) (p : Space3 → ℝ) (g : V) : Prop :=
  InH10SigmaPipeR L u ∧ InH2Pipe L u ∧ InH1Pipe L p ∧ MemLp d 2 (pipeMeasure L) ∧
  ∀ᵐ x ∂pipeMeasure L, d x - ν • weakLapPipe L u x +
    poiseuilleV x • weakDerivPipe L 2 u x + mkSpace3 0 0 (-2 * WfieldR u x) + grad L p x = g x

def Trace (L a b : ℝ) (u d : RealFlow) : Prop :=
  (∀ t ∈ Icc a b, MemLp (u t) 2 (pipeMeasure L)) ∧
  MemLp (Function.uncurry d) 2 ((volume.restrict (Ioo a b)).prod (pipeMeasure L)) ∧
  ∀ t ∈ Icc a b, ∀ᵐ x ∂pipeMeasure L, u t x = u a x + ∫ s in Ioo a t, d s x

def Dense (L : ℝ) : Prop := ∀ {u : V}, InH10Pipe L u →
  MemLp u 4 (pipeMeasure L) ∧ ∃ φ : ℕ → V, (∀ n, IsSmoothPeriodicPipeTest L (φ n)) ∧
  Tendsto (fun n => eLpNorm (φ n - u) 4 (pipeMeasure L)) atTop (𝓝 0) ∧
  ∀ i, Tendsto (fun n => eLpNorm (partial3 i (φ n) - weakDerivPipe L i u) 2 (pipeMeasure L)) atTop (𝓝 0)

end WeakNS
end PipePoiseuille
