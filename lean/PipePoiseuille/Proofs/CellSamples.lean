-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PipeGrid
public import PipePoiseuille.Proofs.CellVariance
public import PipePoiseuille.Proofs.DomainMix

/-!
# Finite cell averages control the L² norm up to a gradient error
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

namespace CompactPipe

variable {Lz d : ℝ} {u v : Space3 → Space3C}

lemma norm_square (hu : MemLp u 2 (pipeMeasure Lz)) :
    (∫ x in PipeFund Lz, ‖u x‖ ^ 2) = normL2Pipe Lz u ^ 2 := by
  rw [← pipe_norm_ae hu.coeFn_toLp,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

lemma density_integral (hL : 0 < Lz) (hu : IsSmoothPeriodicPipe Lz u) :
    (∫ x in PipeFund Lz, density u x) = normGradL2Pipe Lz u ^ 2 := by
  have hi (i) : IntegrableOn (fun x => ‖partial3 i u x‖^2) (PipeFund Lz) :=
    cell_int (fund_compact _) (test_partial_continuous hu.1 i |>.norm.pow 2)
  unfold density
  rw [integral_finsetSum _ (fun i _ => hi i),normGradL2Pipe,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro i _
  have h := (hu.h1 hL).weak i
  rw [← norm_square h.2.1]
  apply integral_congr_ae
  filter_upwards [weak_unique hL h (smooth_weak hL hu i)] with x hx
  rw [hx]

variable {ι : Type} [Fintype ι] {S : ι → Set Space3}

def sample (S : ι → Set Space3) (u : Space3 → Space3C) : PiLp 2 (fun _ : ι => Space3C) :=
  WithLp.toLp 2 fun i => cellValue (S i) u

omit [Fintype ι] in
lemma sample_sub (hK : ∀ j, IsCompact (closure (S j))) (hu : Continuous u) (hv : Continuous v) :
    sample S (u-v) = sample S u - sample S v :=
  PiLp.ext fun i => cellValue_sub (hK i) hu hv

lemma cells_sum (hcov : (⋃ j, S j) = PipeFund Lz)
    (hdis : Pairwise (Function.onFun Disjoint S)) (hm : ∀ j, MeasurableSet (S j))
    (hK : ∀ j, IsCompact (closure (S j))) {f : Space3 → ℝ} (hf : Continuous f) :
    (∑ j, ∫ x in S j, f x) = ∫ x in PipeFund Lz, f x := by
  rw [← integral_iUnion_fintype hm hdis (fun i => cell_int (hK i) hf),hcov]

lemma sample_bound (hcov : (⋃ j, S j) = PipeFund Lz)
    (hdis : Pairwise (Function.onFun Disjoint S)) (hm : ∀ j, MeasurableSet (S j))
    (hK : ∀ j, IsCompact (closure (S j))) (hu : Continuous u) :
    ‖sample S u‖ ≤ normH1Pipe Lz u := by
  apply le_trans _ (value_le_H1 _ _)
  apply le_of_sq_le_sq _ (by exact ENNReal.toReal_nonneg)
  rw [PiLp.norm_sq_eq_of_L2,← norm_square (pipe_continuous_l2 hu _)]
  erw [← cells_sum hcov hdis hm hK (hu.norm.pow 2)]
  exact Finset.sum_le_sum fun j _ => cellValue_sq (hK j) hu

lemma sample_error (hL : 0 < Lz) (hcov : (⋃ j, S j) = PipeFund Lz)
    (hdis : Pairwise (Function.onFun Disjoint S)) (hm : ∀ j, MeasurableSet (S j))
    (hc : ∀ j, Convex ℝ (S j)) (hK : ∀ j, IsCompact (closure (S j)))
    (hd : ∀ j, ∀ x ∈ S j, ∀ y ∈ S j, ‖y-x‖ ≤ 2*d) (hu : IsSmoothPeriodicPipe Lz u) :
    normL2Pipe Lz u ^ 2 ≤ ‖sample S u‖ ^ 2 + 48 * d ^ 2 * normH1Pipe Lz u ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => cell_poincare (hK j) (hm j) (hc j) hu.1 (hd j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    cells_sum hcov hdis hm hK (density_continuous hu.1),density_integral hL hu] at h
  erw [cells_sum hcov hdis hm hK (hu.1.continuous.norm.pow 2),norm_square (hu.h1 hL).1] at h
  apply h.trans
  rw [PiLp.norm_sq_eq_of_L2,show 12 * (2*d)^2 = 48*d^2 by ring]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [normH1Pipe,Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_left (sq_nonneg _)

end CompactPipe

end PipePoiseuille
