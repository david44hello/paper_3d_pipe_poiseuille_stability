-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.CellOscillation

/-!
# Recovering the L² mass of each cell from its mean and gradient
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

namespace CompactPipe

variable {S : Set Space3} {u : Space3 → Space3C}

def cellValue (S : Set Space3) (u : Space3 → Space3C) :=
  (Real.sqrt (volume.real S))⁻¹ • ∫ x in S, u x

lemma cellValue_sub (hK : IsCompact (closure S)) {v : Space3 → Space3C}
    (hu : Continuous u) (hv : Continuous v) :
    cellValue S (u-v) = cellValue S u - cellValue S v := by
  simp only [cellValue,Pi.sub_apply,integral_sub (cell_int hK hu) (cell_int hK hv),smul_sub]

lemma cell_variance (hK : IsCompact (closure S)) (hu : Continuous u) :
    (∫ p, ‖u p.2 - u p.1‖ ^ 2 ∂squareMeasure S) =
      2 * volume.real S * (∫ x in S, ‖u x‖ ^ 2) - 2 * ‖∫ x in S, u x‖ ^ 2 := by
  let m := volume.real S
  let a := ∫ x in S, u x
  let b := ∫ x in S, ‖u x‖ ^ 2
  have hi : IntegrableOn (fun y => ‖u y‖^2) S := cell_int hK (hu.norm.pow 2)
  have hj := cell_int hK hu
  have hb (c : ℝ) : IntegrableOn (fun _ => c) S := cell_int hK continuous_const
  have hp (z : Space3C) : IntegrableOn (fun x => inner ℝ z (u x)) S :=
    cell_int hK (continuous_const.inner hu)
  have he (x) : (∫ y in S, ‖u y - u x‖ ^ 2) =
      m * ‖u x‖ ^ 2 - 2 * inner ℝ a (u x) + b := by
    simp_rw [norm_sub_rev (u _) (u x),norm_sub_sq_real]
    erw [integral_add ((hb (‖u x‖^2)).sub ((hp (u x)).const_mul 2)) hi,
      integral_sub (hb (‖u x‖^2)) ((hp (u x)).const_mul 2),setIntegral_const,integral_const_mul,
      integral_inner hj,smul_eq_mul,real_inner_comm]
  have hf : Integrable (fun p => ‖u p.2 - u p.1‖ ^ 2) (squareMeasure S) :=
    pair_int hK (by fun_prop)
  rw [integral_prod _ hf]
  simp_rw [he]
  erw [integral_add ((hi.const_mul m).sub ((hp a).const_mul 2)) (hb b),
    integral_sub (hi.const_mul m) ((hp a).const_mul 2),integral_const_mul,
    integral_const_mul,integral_inner hj,setIntegral_const,smul_eq_mul]
  change m * b - 2 * inner ℝ a a + m * b = 2 * m * b - 2 * ‖a‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  ring

lemma cellValue_sq (hK : IsCompact (closure S)) (hu : Continuous u) :
    ‖cellValue S u‖ ^ 2 ≤ ∫ x in S, ‖u x‖ ^ 2 := by
  have h : 0 ≤ ∫ p, ‖u p.2 - u p.1‖ ^ 2 ∂squareMeasure S := integral_nonneg fun _ => sq_nonneg _
  rw [cell_variance hK hu] at h
  rw [cellValue,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt measureReal_nonneg]
  rcases (measureReal_nonneg (μ := volume) (s := S)).eq_or_lt with he | he
  · rw [← he,inv_zero,zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [inv_mul_le_iff₀ he]
  linarith

lemma cell_poincare (hK : IsCompact (closure S)) (hm : MeasurableSet S) (hc : Convex ℝ S)
    (hu : ContDiff ℝ ∞ u) {d : ℝ} (hd : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ d) :
    (∫ x in S, ‖u x‖ ^ 2) ≤ ‖cellValue S u‖ ^ 2 + 12 * d ^ 2 * ∫ x in S, density u x := by
  by_cases hz : volume S = 0
  · simp [Measure.restrict_eq_zero.mpr hz]
  have hp : 0 < volume.real S :=
    ENNReal.toReal_pos hz ((measure_mono (subset_closure (s := S))).trans_lt hK.measure_lt_top).ne
  have h := cell_oscillation hK hm hc hu hd
  rw [cell_variance hK hu.continuous] at h
  rw [cellValue,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt hp.le,
    ← sub_le_iff_le_add,le_inv_mul_iff₀ hp]
  linarith only [h]

end CompactPipe

end PipePoiseuille
