-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Section2Algebra
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrability of regular radial data on the unit interval
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

lemma integrableOn_norm_sq_mul_r {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Icc 0 1)) :
    IntegrableOn (fun r : ℝ => ‖φ r‖ ^ 2 * r) (Ioo 0 1) volume := by
  have hc : ContinuousOn (fun r : ℝ => ‖φ r‖ ^ 2 * r) (Icc 0 1) :=
    ((hφ.norm.pow 2).mul continuousOn_id)
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma integrableOn_norm_mul_norm_mul_r {φ ψ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hψ : ContinuousOn ψ (Icc 0 1)) :
    IntegrableOn (fun r : ℝ => ‖φ r‖ * ‖ψ r‖ * r) (Ioo 0 1) volume := by
  have hc : ContinuousOn (fun r : ℝ => ‖φ r‖ * ‖ψ r‖ * r) (Icc 0 1) :=
    ((hφ.norm.mul hψ.norm).mul continuousOn_id)
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma continuousOn_toBoundedCont {φ : ℝ → ℂ} (h : ContinuousOn φ (Icc 0 1)) :
    IsRadialBoundedCont φ := by
  refine ⟨h.mono Ioc_subset_Icc_self, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨M, fun r hr => hM r (Ioo_subset_Icc_self hr)⟩

lemma IsRadialStrongZero.toBoundedCont {φ : ℝ → ℂ} (h : IsRadialStrongZero φ) :
    IsRadialBoundedCont φ := continuousOn_toBoundedCont h.1

lemma IsRadialStrongZero.sub {φ ψ : ℝ → ℂ} (hφ : IsRadialStrongZero φ) (hψ : IsRadialStrongZero ψ) :
    IsRadialStrongZero (fun r => φ r - ψ r) := by
  refine ⟨hφ.1.sub hψ.1, ?_, fun r hr => (hφ.2.2.1 r hr).sub (hψ.2.2.1 r hr), by simp [hφ.2.2.2.1, hψ.2.2.2.1],
    hφ.2.2.2.2.sub hψ.2.2.2.2⟩
  exact (hφ.2.1.sub hψ.2.1).congr fun r hr => deriv_sub (hφ.2.2.1 r hr) (hψ.2.2.1 r hr)

lemma IsRadialBoundedCont.add {φ ψ : ℝ → ℂ} (hφ : IsRadialBoundedCont φ) (hψ : IsRadialBoundedCont ψ) :
    IsRadialBoundedCont (fun r => φ r + ψ r) := by
  obtain ⟨hc1, M1, hM1⟩ := hφ; obtain ⟨hc2, M2, hM2⟩ := hψ
  exact ⟨hc1.add hc2, M1 + M2, fun r hr => (norm_add_le _ _).trans (add_le_add (hM1 r hr) (hM2 r hr))⟩

lemma IsRadialBoundedCont.neg {φ : ℝ → ℂ} (hφ : IsRadialBoundedCont φ) :
    IsRadialBoundedCont (fun r => -φ r) := by
  obtain ⟨hc, M, hM⟩ := hφ
  exact ⟨hc.neg, M, fun r hr => by rw [norm_neg]; exact hM r hr⟩

lemma IsRadialBoundedCont.sub {φ ψ : ℝ → ℂ} (hφ : IsRadialBoundedCont φ) (hψ : IsRadialBoundedCont ψ) :
    IsRadialBoundedCont (fun r => φ r - ψ r) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

lemma IsRadialBoundedCont.mul {φ ψ : ℝ → ℂ} (hφ : IsRadialBoundedCont φ) (hψ : IsRadialBoundedCont ψ) :
    IsRadialBoundedCont (fun r => φ r * ψ r) := by
  obtain ⟨hc1, M1, hM1⟩ := hφ; obtain ⟨hc2, M2, hM2⟩ := hψ
  refine ⟨hc1.mul hc2, max M1 0 * max M2 0, fun r hr => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hM1 r hr).trans (le_max_left _ _)) ((hM2 r hr).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

lemma IsRadialBoundedCont.integrableOn_norm_sq_mul_r {φ : ℝ → ℂ} (hφ : IsRadialBoundedCont φ) :
    IntegrableOn (fun r : ℝ => ‖φ r‖ ^ 2 * r) (Ioo 0 1) volume := by
  obtain ⟨hc, M, hM⟩ := hφ
  have hmeas : AEStronglyMeasurable (fun r : ℝ => ‖φ r‖ ^ 2 * r) (volume.restrict (Ioo 0 1)) :=
    (((hc.mono Ioo_subset_Ioc_self).norm.pow 2).mul continuousOn_id).aestronglyMeasurable measurableSet_Ioo
  have hdom : IntegrableOn (fun _ : ℝ => (max M 0) ^ 2) (Ioo 0 1) volume :=
    (continuousOn_const (c := (max M 0) ^ 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hr.1.le)]
  have h1 : ‖φ r‖ ≤ max M 0 := (hM r hr).trans (le_max_left _ _)
  have hsq : ‖φ r‖ ^ 2 ≤ (max M 0) ^ 2 := by nlinarith [norm_nonneg (φ r), le_max_right M 0]
  have hr1 : r ≤ 1 := hr.2.le
  nlinarith [sq_nonneg (max M 0), hr.1]

lemma IsRadialBoundedCont.integrableOn_norm_mul_norm_mul_r {φ ψ : ℝ → ℂ}
    (hφ : IsRadialBoundedCont φ) (hψ : IsRadialBoundedCont ψ) :
    IntegrableOn (fun r : ℝ => ‖φ r‖ * ‖ψ r‖ * r) (Ioo 0 1) volume := by
  obtain ⟨hc1, M1, hM1⟩ := hφ; obtain ⟨hc2, M2, hM2⟩ := hψ
  have hmeas : AEStronglyMeasurable (fun r : ℝ => ‖φ r‖ * ‖ψ r‖ * r) (volume.restrict (Ioo 0 1)) :=
    (((hc1.mono Ioo_subset_Ioc_self).norm.mul (hc2.mono Ioo_subset_Ioc_self).norm).mul continuousOn_id).aestronglyMeasurable measurableSet_Ioo
  have hdom : IntegrableOn (fun _ : ℝ => max M1 0 * max M2 0) (Ioo 0 1) volume :=
    (continuousOn_const (c := max M1 0 * max M2 0)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hr.1.le)]
  have h1 : ‖φ r‖ ≤ max M1 0 := (hM1 r hr).trans (le_max_left _ _)
  have h2 : ‖ψ r‖ ≤ max M2 0 := (hM2 r hr).trans (le_max_left _ _)
  have hprod : ‖φ r‖ * ‖ψ r‖ ≤ max M1 0 * max M2 0 :=
    mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
  have hnn : 0 ≤ max M1 0 * max M2 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  nlinarith [hr.1, hr.2]

end PipePoiseuille
