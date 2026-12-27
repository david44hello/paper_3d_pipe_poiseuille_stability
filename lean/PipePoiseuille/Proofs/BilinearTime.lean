-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.FourierEnergy

/-!
# Bilinear time transfer in Proposition 4.1

A pointwise product estimate at a single time frequency is insufficient for
the integral of a product of norms. We use the estimate at independent
frequencies for the radial and axial components of the same spatial mode.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Filter FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma time_cauchy_schwarz (v : TimeSignal E) (w : TimeSignal F) :
    (∫ t : ℝ, ‖v t‖ * ‖w t‖) ≤ ‖v‖ * ‖w‖ := by
  let A := (Lp.memLp v).norm.toLp (fun t => ‖v t‖)
  let B := (Lp.memLp w).norm.toLp (fun t => ‖w t‖)
  have hA : ∀ᵐ t : ℝ, A t = ‖v t‖ := (Lp.memLp v).norm.coeFn_toLp
  have hB : ∀ᵐ t : ℝ, B t = ‖w t‖ := (Lp.memLp w).norm.coeFn_toLp
  have hnA : ‖A‖ = ‖v‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hA, eLpNorm_norm]
    exact Lp.aestronglyMeasurable v
  have hnB : ‖B‖ = ‖w‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hB, eLpNorm_norm]
    exact Lp.aestronglyMeasurable w
  have hid : (∫ t : ℝ, ‖v t‖ * ‖w t‖) = inner ℝ A B := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA,hB] with t ht hu
    rw [ht, hu]
    exact mul_comm _ _
  rw [hid, ← hnA, ← hnB]
  exact real_inner_le_norm _ _

variable [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

private lemma scaled_plancherel (v : TimeSignal F) (f : TimeSignal E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ ξ : ℝ, a * ‖(𝓕 v) ξ‖ ≤ b * ‖(𝓕 f) ξ‖) : a * ‖v‖ ≤ b * ‖f‖ := by
  rcases ha.eq_or_lt with he|ha
  · subst a
    rw [zero_mul]
    exact mul_nonneg hb (norm_nonneg _)
  have hh : ‖v‖ ≤ b / a * ‖f‖ := by
    apply time_plancherel_bound
    filter_upwards [h] with ξ hξ
    rwa [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
  rwa [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm] at hh

theorem bilinear_time_transfer (v w : TimeSignal F) (f : TimeSignal E) {C : ℝ}
    (hc : 0 ≤ C)
    (h : ∀ᵐ ξ : ℝ, ∀ᵐ η : ℝ,
      ‖(𝓕 v) ξ‖ * ‖(𝓕 w) η‖ ≤ C * ‖(𝓕 f) ξ‖ * ‖(𝓕 f) η‖) :
    (∫ t : ℝ, ‖v t‖ * ‖w t‖) ≤ C * ‖f‖ ^ 2 := by
  refine (time_cauchy_schwarz v w).trans ?_
  rw [mul_comm ‖v‖, sq, ← mul_assoc]
  apply scaled_plancherel v f (norm_nonneg _) (by positivity)
  filter_upwards [h] with ξ hξ
  have ht := scaled_plancherel w f (norm_nonneg ((𝓕 v) ξ))
    (mul_nonneg hc (norm_nonneg ((𝓕 f) ξ))) hξ
  linarith only [ht]

/-- The single-mode bound is attained for the nonzero unit window. -/
lemma bilinear_window_witness : ∃ f : TimeSignal ℂ,
    ‖f‖ = 1 ∧ (∫ t : ℝ, ‖f t‖ * ‖f t‖) = 1 * ‖f‖ ^ 2 := by
  obtain ⟨f, hf, _⟩ := unit_signal_witness
  have hb := bilinear_time_transfer f f f (C := 1) zero_le_one
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by rw [one_mul])
  refine ⟨f, hf, le_antisymm hb ?_⟩
  rw [one_mul, signal_norm_sq]
  simp only [sq, le_refl]

end PipePoiseuille
