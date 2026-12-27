-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.FourierEnergy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Keeping the dissipation at the initial time
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

/-- Subtract the continuous work from the energy. The remaining derivative
has a fixed sign, so the fundamental theorem gives its integrability,
even without gradient continuity at the initial time. -/
lemma dissipation_balance {U W D : ℝ → ℝ} {μ T : ℝ}
    (hc : ContinuousOn U (Ici 0)) (hw : ContinuousOn W (Ici 0)) (hT : 0 ≤ T)
    (hd : ∀ t, 0 < t → HasDerivAt (fun a => U a ^ 2) (W t - D t) t)
    (hn : ∀ t, 0 < t → 0 ≤ D t) :
    IntegrableOn (fun t => Real.exp (μ*t)^2 * D t) (Ioc 0 T) ∧
    (Real.exp (μ*T) * U T)^2 + (∫ t in Ioc 0 T, Real.exp (μ*t)^2 * D t) =
      U 0 ^ 2 + ∫ t in Ioc 0 T, Real.exp (μ*t)^2 * (2 * μ * U t ^ 2 + W t) := by
  let B := fun t => Real.exp (μ*t)^2 * (2 * μ * U t ^ 2 + W t)
  let E := fun t => Real.exp (μ*t)^2 * U t ^ 2
  let G := fun t => (∫ r in (0 : ℝ)..t, B r) - E t
  let L := fun t => Real.exp (μ*t)^2 * D t
  have hB : ContinuousOn B (Ici 0) := by unfold B; fun_prop
  have hE : ContinuousOn E (Ici 0) := by unfold E; fun_prop
  have hprim : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, B r) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le hT]
    exact (hB.mono Icc_subset_Ici_self).integrableOn_Icc
  have hg : ContinuousOn G (Icc 0 T) := hprim.sub (hE.mono Icc_subset_Ici_self)
  have hder (t) (ht : t ∈ Ioo (0 : ℝ) T) : HasDerivAt G (L t) t := by
    have hi : IntervalIntegrable B volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
        (hB.mono Icc_subset_Ici_self).integrableOn_Icc
    have hbi := intervalIntegral.integral_hasDerivAt_right hi
      ((hB.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht.1)
      (hB.continuousAt (Ici_mem_nhds ht.1))
    have he : HasDerivAt (fun s => Real.exp (μ*s)) (Real.exp (μ*t)*μ) t := by
      simpa using ((hasDerivAt_id' t).const_mul μ).exp
    apply (hbi.sub ((he.pow 2).mul (hd t ht.1))).congr_deriv
    simp only [B,L,Pi.pow_apply]
    ring
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hg hder
    (fun t ht => mul_nonneg (sq_nonneg _) (hn t ht.1))
  refine ⟨hi,?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hg hder
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hi)
  rw [intervalIntegral.integral_of_le hT] at he
  unfold G E at he
  rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_same,
    mul_zero,Real.exp_zero,one_pow,one_mul] at he
  change (Real.exp (μ*T) * U T)^2 + (∫ t in Ioc 0 T, L t) =
    U 0 ^ 2 + ∫ t in Ioc 0 T, B t
  rw [he]
  ring

end PipePoiseuille
