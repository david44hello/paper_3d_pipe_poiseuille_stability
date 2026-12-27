-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PeriodicTests
public import Mathlib.Data.Pi.Interval

/-!
# Finite convex partitions of the fundamental cylinder
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

namespace CompactPipe
variable {Lz d : ℝ}

lemma fund_convex (Lz : ℝ) : Convex ℝ (PipeFund Lz) := by
  intro x hx y hy a b ha hb hab
  have hm (r s : ℝ) : (a*r+b*s)^2 ≤ a*r^2+b*s^2 := by
    have he : a*r^2+b*s^2-(a*r+b*s)^2 = a*b*(r-s)^2 := by
      rw [show b = 1-a by linarith]
      ring
    exact sub_nonneg.mp (he.ge.trans' (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)))
  have hl {a b r s c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
      (hr : r < c) (hs : s < c) : a*r+b*s < c := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,show b = 1 by linarith,zero_mul,zero_add,one_mul]
      exact hs
    linarith only [mul_lt_mul_of_pos_left hr h,mul_le_mul_of_nonneg_left hs.le hb,
      congrArg (· * c) hab]
  have h₁ := hl ha hb hab hx.1 hy.1
  have h₂ := hl ha hb hab (neg_lt_zero.mpr hx.2.1) (neg_lt_zero.mpr hy.2.1)
  have h₃ := hl ha hb hab hx.2.2 hy.2.2
  simp only [PipeFund,mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact ⟨by linarith only [hm (x 0) (y 0),hm (x 1) (y 1),h₁],by linarith only [h₂],h₃⟩

lemma fund_norm {x : Space3} (hx : x ∈ PipeFund Lz) : ‖x‖ ≤ Real.sqrt (1 + Lz^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  exact add_le_add hx.1.le (pow_le_pow_left₀ hx.2.1.le hx.2.2.le _)

lemma fund_compact (Lz : ℝ) : IsCompact (closure (PipeFund Lz)) := by
  refine (isCompact_closedBall (0 : Space3) (Real.sqrt (1 + Lz^2))).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ Metric.isClosed_closedBall)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact fund_norm hx

def label (d : ℝ) (x : Space3) (i : Fin 3) := ⌊x i / d⌋

lemma pipe_partition (Lz : ℝ) (hd : 0 < d) :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → Set Space3),
      (⋃ j, S j) = PipeFund Lz ∧ Pairwise (Function.onFun Disjoint S) ∧
      (∀ j, MeasurableSet (S j)) ∧ (∀ j, Convex ℝ (S j)) ∧
      (∀ j, IsCompact (closure (S j))) ∧ ∀ j, ∀ x ∈ S j, ∀ y ∈ S j, ‖y-x‖ ≤ 2*d := by
  let R := Real.sqrt (1 + Lz^2)
  let I : Finset (Fin 3 → ℤ) := Finset.Icc (fun _ => ⌊-R/d⌋) (fun _ => ⌊R/d⌋)
  let S := fun j : I => {x | x ∈ PipeFund Lz ∧ label d x = j.val}
  have hi (x : Space3) (hx : x ∈ PipeFund Lz) : label d x ∈ I := by
    apply Finset.mem_Icc.mpr
    have hh (i : Fin 3) : |x i| ≤ R := (PiLp.norm_apply_le x i).trans (fund_norm hx)
    exact ⟨fun i => Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hh i)).1 hd.le),
      fun i => Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hh i)).2 hd.le)⟩
  have hbox (x : Space3) (j : I) : label d x = j.val ↔
      ∀ i, (j.val i : ℝ)*d ≤ x i ∧ x i < ((j.val i : ℝ)+1)*d := by
    simp only [funext_iff,label,Int.floor_eq_iff,le_div_iff₀ hd,div_lt_iff₀ hd]
  refine ⟨I,inferInstance,S,?_,?_,?_,?_,?_,?_⟩
  · ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨_,hx⟩ => hx.1,fun hx => ⟨⟨_,hi x hx⟩,hx,rfl⟩⟩
  · intro i j hij
    exact disjoint_left.mpr fun x hx hy => hij (Subtype.ext (hx.2.symm.trans hy.2))
  · intro j
    have he : S j = PipeFund Lz ∩ ⋂ i, {x : Space3 | x i ∈ Ico ((j.val i : ℝ)*d) (((j.val i : ℝ)+1)*d)} := by
      ext x
      simp only [S,mem_ofPred_eq,hbox,mem_inter_iff,mem_iInter,mem_Ico]
    rw [he]
    exact (pipeFund_open Lz).measurableSet.inter (MeasurableSet.iInter fun i =>
      (show Measurable (fun x : Space3 => x i) by fun_prop) measurableSet_Ico)
  · intro j x hx y hy a b ha hb hab
    refine ⟨fund_convex _ hx.1 hy.1 ha hb hab,(hbox _ _).mpr ?_⟩
    intro i
    exact convex_Ico _ _ ((hbox x j).mp hx.2 i) ((hbox y j).mp hy.2 i) ha hb hab
  · intro j
    exact (fund_compact Lz).of_isClosed_subset isClosed_closure (closure_mono fun _ hx => hx.1)
  intro j x hx y hy
  have hl (i : Fin 3) : (y i - x i) ^ 2 ≤ d^2 := by
    obtain ⟨hx₁,hx₂⟩ := (hbox x j).mp hx.2 i
    obtain ⟨hy₁,hy₂⟩ := (hbox y j).mp hy.2 i
    exact sq_le_sq.mpr (by rw [abs_of_pos hd,abs_le]; constructor <;> linarith)
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  linarith only [hl 0,hl 1,hl 2,sq_nonneg d]

end CompactPipe

end PipePoiseuille
