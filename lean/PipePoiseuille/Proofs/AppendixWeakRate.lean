-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import PipePoiseuille.Proofs.AppendixWeakLinear
public import PipePoiseuille.Proofs.AppendixWeakWork
public import PipePoiseuille.Proofs.AppendixWeakSub
public import PipePoiseuille.Proofs.AppendixWeakDense
public import PipePoiseuille.Proofs.AppendixWeakSkew

/-! # Difference inequality against a Sobolev competitor in Appendix E -/
@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {L ν a b T : ℝ}

variable {u v w d e : V} {p q : Space3 → ℝ}

private lemma cancellation (hL : 0 < L)
    (hu : InH10Pipe L u) (hv : InH10SigmaPipeR L v) (hw : InH10SigmaPipeR L w) :
    (∫ x, inner ℝ ((-(adv L w u + adv L v w)) x) (w x) ∂pipeMeasure L) =
      ∫ x, inner ℝ (adv L w w x) (u x) ∂pipeMeasure L := by
  obtain ⟨hi,he⟩ := skew hL (dense hL) hw hu hw.1
  obtain ⟨hj,hz⟩ := skew hL (dense hL) hv hw.1 hw.1
  have hzero : (∫ x, inner ℝ (adv L v w x) (w x) ∂pipeMeasure L) = 0 := by
    linarith only [hz]
  simp only [Pi.neg_apply, Pi.add_apply, inner_neg_left, inner_add_left]
  rw [integral_neg, integral_add hi hj, he, hzero, add_zero, neg_neg]

/-- The spatial estimate uses only the H² norm of the smooth velocity in the coefficient. -/
theorem rate (hL : 0 < L) (hn : 0 < ν) (hs : ContDiffOn ℝ ∞ u closedPipe)
    (hp : IsAxialPeriodic L u) (hu : At L ν u d p (-adv L u u))
    (hv : At L ν v e q (-adv L v v)) :
    2 * (∫ x, inner ℝ (d x - e x) (u x - v x) ∂pipeMeasure L) ≤
      (2 + (sobolevLinfConst L * normH2Pipe L u) ^ 2 / ν) * normL2Pipe L (u - v) ^ 2 := by
  have hw := difference hL hu hv
  have he := linear_work hL hw
  rw [cancellation hL hu.1.1 hv.1 hw.1] at he
  have hi := (skew hL (dense hL) hw.1 hw.1.1 hu.1.1).1
  have hm := mixed_work hL hn hs hp hw.1.1.1 hi
  change 2 * (∫ x, inner ℝ ((d-e) x) ((u-v) x) ∂pipeMeasure L) ≤ _
  have hh := mul_nonneg hn.le (sq_nonneg (normGradL2Pipe L (u-v)))
  rw [show (sobolevLinfConst L * normH2Pipe L u) ^ 2 / ν =
      2 * ((sobolevLinfConst L * normH2Pipe L u)^2 / (2*ν)) by field_simp]
  linarith only [he, hm, hh]

end PipePoiseuille.WeakNS
