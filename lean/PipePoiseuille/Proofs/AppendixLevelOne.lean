-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixMeanLinear
public import PipePoiseuille.Proofs.AppendixViscous

/-! The first bound of Proposition E.1, in the sum norm on the three axial components for a given evolution with truncated forcing. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


/-- The nonzero-mode gradient and radial moment use the entire time half-line.
The two zero-mode velocities carry their pipe norms, with no disk rescaling. -/
def splitViscousEnergy {Lz : ℝ} (ν : ℝ) (V : ℝ → PipeVelocity Lz)
    (U : TimeL2 (PipeVelocity Lz)) (R Z : ℝ → PipeVelocity Lz)
    (W : TimeL2 (PipeScalar Lz)) (t : ℝ) : ℝ :=
  ‖V t‖ + Real.sqrt ν * (eLpNorm (fun s => normGradL2Pipe Lz (U s)) 2
    (volume.restrict (Ioi 0))).toReal +
    (eLpNorm (fun s => normL2Pipe Lz (WfieldC (U s))) 2
      (volume.restrict (Ioi 0))).toReal + meanLinearE0 ν R + meanLinearE0 ν Z + ‖W‖

/-- The lower energy and radial moment for E.1. This is an a priori result
in terms of a mean-free orbit and the two zero-mode equations. -/
theorem proposition_E_1_split (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (reg : TransportRegularity Lz) :
    ∃ ν₀ C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 1 ≤ C ∧
      ∀ {ν T : ℝ}, 0 < ν → ν ≤ ν₀ → 0 < T →
      ∀ {V R Z : ℝ → PipeVelocity Lz} {U H G F : TimeL2 (PipeVelocity Lz)},
      ForcedOrbit Lz ν (c0Const * ν) T V U H → TruncatedSource Lz T H →
      (∀ S > (0 : ℝ), IntegrableOn (fun t => normGradL2Pipe Lz (U t) ^ 2) (Ioc 0 S)) →
      MeanLinearOrbit Lz ν (c0Const * ν) T R Z G F →
      MemLp (fun t => normGradL2Pipe Lz (U t)) 2 (volume.restrict (Ioi 0)) ∧
      MemLp (fun t => normL2Pipe Lz (WfieldC (U t))) 2 (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t => normGradL2Pipe Lz (R t)^2) (Ioi (0:ℝ)) ∧
      IntegrableOn (fun t => normGradL2Pipe Lz (Z t)^2) (Ioi (0:ℝ)) ∧
      ∃ W : TimeL2 (PipeScalar Lz), MeanLinearMoment R Z W ∧
        ∀ t ≥ 0, splitViscousEnergy ν V U R Z W t ≤
          C * ν⁻¹ * (viscousSize ν ‖V 0‖ ‖H‖ + meanLinearSize ν R Z G F) := by
  obtain ⟨ν₀,C,h₀,hc,hC,hest⟩ := appendix_viscous_L2 cwz hL HL reg
  have h1 := hc.trans_lt (nu0Of_pos_and_lt_one cwz hL HL).2
  refine ⟨ν₀,C+22,h₀,h1,by linarith only [hC],?_⟩
  intro ν T hn hv ht V R Z U H G F ho hs hg hmean
  have hn1 := hv.trans h1.le
  obtain ⟨hg',hw',hu⟩ := hest hn hv ht ho hs hg
  obtain ⟨W,hm,hr,hz,hb⟩ := appendix_mean_linear hL hn hn1 hmean
  have hA : 0 ≤ viscousSize ν ‖V 0‖ ‖H‖ := by unfold viscousSize; positivity
  have hM : 0 ≤ meanLinearSize ν R Z G F := by unfold meanLinearSize; positivity
  refine ⟨hg',hw',hr,hz,W,hm,?_⟩
  intro t htp
  have hc₀ := zero_le_one.trans hC
  unfold splitViscousEnergy
  linarith only [hb, hu t htp,
    show 0 ≤ C * ν⁻¹ * meanLinearSize ν R Z G F by positivity,
    show 0 ≤ ν⁻¹ * viscousSize ν ‖V 0‖ ‖H‖ by positivity]

end PipePoiseuille
