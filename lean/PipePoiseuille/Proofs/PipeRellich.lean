-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.CompactStep
public import PipePoiseuille.Proofs.SmoothCompact

/-!
# Compact embedding for the no-slip pipe and resolvent solvability
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

open CompactPipe

theorem pipe_rellich {Lz : ℝ} (hL : 0 < Lz) : PipeRellich Lz := by
  intro C
  let B := 2 * (2 * |C| + 1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨closure (smoothBall Lz B),isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(smooth_total hL hB).closure,isClosed_closure.isComplete⟩,?_⟩
  intro u hu hv hg X hx
  have h₀ : 0 ≤ normL2Pipe Lz u := ENNReal.toReal_nonneg
  have h₁ : 0 ≤ normGradL2Pipe Lz u := Real.sqrt_nonneg _
  have hn : normH1Pipe Lz u ≤ 2 * |C| := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    linarith only [pow_le_pow_left₀ h₀ (hv.trans (le_abs_self _)) 2,
      pow_le_pow_left₀ h₁ (hg.trans (le_abs_self _)) 2,sq_nonneg |C|]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w,hw,he⟩ := hu.2 (min ε 1) (lt_min hε zero_lt_one)
  have hd := hw.1.h1 hL
  have he' : normH1Pipe Lz (u-w) < min ε 1 := he
  have hwB : normH1Pipe Lz w ≤ B := by
    have h := H1_mix_bound hL hu.1 (hu.1.sub hd) 1 (-1)
    simp only [one_smul,neg_smul,← sub_eq_add_neg,sub_sub_cancel,norm_neg,norm_one,one_mul] at h
    unfold B
    linarith only [h,hn,(lt_min_iff.mp he').2]
  refine ⟨hd.1.toLp w,⟨w,hw.1,hwB,hd.1.coeFn_toLp⟩,?_⟩
  have hdiff : ∀ᵐ x ∂pipeMeasure Lz, (X - hd.1.toLp w) x = (u - w) x := by
    filter_upwards [hx,hd.1.coeFn_toLp,Lp.coeFn_sub X (hd.1.toLp w)] with x h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₁,h₂]
    rfl
  rw [dist_eq_norm,pipe_norm_ae hdiff]
  exact (value_le_H1 _ _).trans_lt (lt_min_iff.mp he').1

theorem positive_to_fredholm {Lz ν : ℝ} (hL : 0 < Lz) (hν : 0 < ν)
    (hsol : ∀ f, MemLp f 2 (pipeMeasure Lz) → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      ∃ v, IsResolventSol Lz ν 2 f v)
    (s : ℂ) (hk : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ f, MemLp f 2 (pipeMeasure Lz) →
      (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      (∃ v, IsResolventSol Lz ν s f v) ∧ ∀ v, IsResolventSol Lz ν s f v →
        normL2Pipe Lz v ≤ B * normL2Pipe Lz f := by
  obtain ⟨T,ht⟩ := static_inverse hL hν hsol
  exact static_fredholm hL ht (ht.compact hL hν (pipe_rellich hL)) hk

end PipePoiseuille
