-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import PipePoiseuille.Proofs.PipeSobolevLinf
public import PipePoiseuille.Proofs.LowProductsBuild

/-! # The mixed work against the smooth strong solution -/
@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {L ν a b T : ℝ}

variable {u w : V}

private lemma mixed_coordinate (hn : 0 < ν) (c : ℝ) (f a : Space3) {F : ℝ} (hF : ‖f‖ ≤ F) :
    inner ℝ (c • a) f ≤ ν / 2 * ‖a‖ ^ 2 + F ^ 2 / (2 * ν) * ‖c‖ ^ 2 := by
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hF (norm_nonneg _)).trans ?_)
  rw [norm_smul]
  have h := sq_nonneg (ν * ‖a‖ - F * ‖c‖)
  field_simp
  linarith only [h]

private lemma mixed_pointwise (hn : 0 < ν) (x : Space3) {F : ℝ} (hF : ‖u x‖ ≤ F) :
    inner ℝ (adv L w w x) (u x) ≤
      ν / 2 * (∑ i, ‖weakDerivPipe L i w x‖ ^ 2) + F ^ 2 / (2 * ν) * ‖w x‖ ^ 2 := by
  unfold adv
  rw [sum_inner, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => mixed_coordinate hn _ _ _ hF

theorem mixed_work (hL : 0 < L) (hn : 0 < ν) (hu : ContDiffOn ℝ ∞ u closedPipe)
    (hp : IsAxialPeriodic L u) (hw : InH1Pipe L w)
    (hi : Integrable (fun x => inner ℝ (adv L w w x) (u x)) (pipeMeasure L)) :
    (∫ x, inner ℝ (adv L w w x) (u x) ∂pipeMeasure L) ≤ ν / 2 * normGradL2Pipe L w ^ 2 +
      (sobolevLinfConst L * normH2Pipe L u) ^ 2 / (2 * ν) * normL2Pipe L w ^ 2 := by
  let F := sobolevLinfConst L * normH2Pipe L u
  have hm := (memLp_two_iff_integrable_sq_norm hw.1.aestronglyMeasurable).mp hw.1
  have hd (i) : Integrable (fun x => ‖weakDerivPipe L i w x‖ ^ 2) (pipeMeasure L) :=
    let hi := (real_weak hw i).2.1
    (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  have hg : Integrable (fun x => ∑ i, ‖weakDerivPipe L i w x‖ ^ 2) (pipeMeasure L) :=
    integrable_finsetSum _ fun i _ => hd i
  have hbound := integral_mono_ae hi
    ((hg.const_mul (ν / 2)).add (hm.const_mul (F^2 / (2*ν)))) (by
      filter_upwards [ae_restrict_mem (fund_measurable L)] with x hx
      exact mixed_pointwise hn x (sobolev_Linf_of_H2_closed hL hu (fun y _ => hp y) hx))
  simp only [Pi.add_apply] at hbound
  rw [integral_add (hg.const_mul _) (hm.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => hd i), ← normL2Pipe_sq_eq_integral hw.1] at hbound
  unfold normGradL2Pipe
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [normL2Pipe_sq_eq_integral (real_weak hw _).2.1]
  exact hbound

end PipePoiseuille.WeakNS
