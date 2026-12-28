-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ViscousAlgebra
public import PipePoiseuille.Proofs.DrivenDefs

/-! The two factors needed from transport subtraction, on the axially mean-free subspace. The complete trajectory after time T is included. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


def TwoFactors (Lz ν K : ℝ) : Prop :=
  ∀ {T : ℝ}, 0 < T → ∀ {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)},
    ForcedOrbit Lz ν (c0Const * ν) T V U H → TruncatedSource Lz T H →
    ∀ (W Z : PipeVelocity Lz →L[ℂ] PipeScalar Lz),
      RepresentsComponent Lz WfieldC W → RepresentsComponent Lz compZ_C Z →
      ‖W.compLp U‖ + ‖Z.compLp U‖ ≤ K * ν⁻¹ * viscousSize ν ‖V 0‖ ‖H‖

def ViscousFactors (Lz : ℝ) : Prop :=
  ∃ ν₀ K : ℝ, 0 < ν₀ ∧ 1 ≤ K ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → TwoFactors Lz ν K

lemma lift_slice_real {Lz : ℝ} {X : PipeVelocity Lz} {u : Space3 → Space3}
    {W : PipeVelocity Lz →L[ℂ] PipeScalar Lz}
    (hW : RepresentsComponent Lz WfieldC W)
    (he : ∀ᵐ x ∂pipeMeasure Lz, X x = realToComplex (u x)) :
    normL2Pipe Lz (WfieldR u) = ‖W X‖ := by
  rw [Lp.norm_def]
  unfold normL2Pipe normLpPipe
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_ ?_ ?_)
  · have hc : AEStronglyMeasurable (fun x => (W X x).re) (pipeMeasure Lz) :=
      Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    apply hc.congr
    filter_upwards [hW X _ he] with x hx
    rw [hx]
    simp [WfieldC, WfieldR, realToComplex, mkSpace3C]
  · exact Lp.aestronglyMeasurable _
  · filter_upwards [hW X _ he] with x hx
    rw [hx]
    simp only [WfieldR,WfieldC,realToComplex,mkSpace3C,WithLp.equiv_symm_apply,
      PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.norm_real]

lemma productSlices_force {Lz μ T : ℝ} {u : RealFlow}
    {p q r : TimeL2 ℝ} {F : TimeL2 (PipeSlice Lz)}
    (hs : ProductSlices Lz μ T u p q r F) :
    ∀ᵐ s : ℝ, if s ∈ Ioo (0 : ℝ) T then
      ∀ᵐ x ∂pipeMeasure Lz, F s x = nonZeroAxialR Lz (weightedConvection μ s (u s)) x
    else F s = 0 := by
  filter_upwards [hs] with s hf
  split at hf
  · rename_i h
    simp only [h, ↓reduceIte]
    obtain ⟨_, _, _, _, _, _, he⟩ := hf
    exact he.mono fun _ hx => hx.1
  · rename_i h
    simp only [h, ↓reduceIte]
    exact hf
lemma truncated_force {Lz T Tmax μ : ℝ} {u carrier : RealFlow}
    {F : TimeL2 (PipeSlice Lz)} {U H : TimeL2 (PipeVelocity Lz)}
    (hL : 0 < Lz) (ht : T < Tmax) (hcar : CarrierSmooth Tmax carrier)
    (hf : ForcedFields Lz μ T u F U H)
    (hrep : ∀ᵐ s : ℝ, if s ∈ Ioo (0 : ℝ) T then
      ∀ᵐ x ∂pipeMeasure Lz, F s x = nonZeroAxialR Lz (weightedConvection μ s (carrier s)) x
    else F s = 0) : TruncatedSource Lz T H := by
  let f := forcingWithin Lz μ Tmax carrier
  refine ⟨fun p => realToComplexCLM (f p), ?_, ?_⟩
  · exact realToComplexCLM.contDiff.comp_contDiffOn
      ((forcingWithin_smooth (μ := μ) hL.le hcar).mono
        (Set.prod_mono (Ioo_subset_Ioo le_rfl ht.le) Subset.rfl))
  filter_upwards [hf,hrep] with t hf' hrep'
  constructor
  · intro h
    rw [ite_eq_left h] at hrep'
    filter_upwards [hf'.2,hrep',ae_restrict_mem (fund_measurable Lz)] with x hx hx' hm
    have he : f (t,x) = -fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x :=
      forcingWithin_eq hcar ⟨⟨h.1,h.2.trans ht⟩,hm.1⟩
    have hg : nonZeroAxialR Lz (weightedConvection μ t (carrier t)) x =
        fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x := by
      unfold nonZeroAxialR weightedConvection fluctuation axialMeanR
      rw [integral_smul, smul_comm, ← smul_sub]
      rfl
    rw [hx,hx',hg,he,map_neg]
    rfl
  · intro h
    rw [ite_eq_right h] at hrep'
    apply Lp.ext
    filter_upwards [hf'.2,Lp.coeFn_zero Space3 2 (pipeMeasure Lz),
      Lp.coeFn_zero Space3C 2 (pipeMeasure Lz)] with x hx he hz
    rw [hx,hrep',he,hz]
    change -realToComplexCLM 0 = 0
    simp

end PipePoiseuille
