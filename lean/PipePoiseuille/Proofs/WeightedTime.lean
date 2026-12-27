-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Integrability of the two cutoff signals on a decaying orbit
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def startSignal (μ : ℝ) (U : ℝ → E) : ℝ → E :=
  (Ioc (0 : ℝ) 1).indicator (fun t => Real.exp (μ * t) • U t)

def rampSignal (μ : ℝ) (U : ℝ → E) : ℝ → E :=
  (Ioi (0 : ℝ)).indicator (fun t => min t 1 • Real.exp (μ * t) • U t)

def verticalLine (μ ξ : ℝ) : ℂ :=
  (-μ : ℝ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I

def lineWeight (μ ξ t : ℝ) : ℂ := Complex.exp (-verticalLine μ ξ * (t : ℂ))

lemma norm_lineWeight (μ ξ t : ℝ) : ‖lineWeight μ ξ t‖ = Real.exp (μ * t) := by
  simp [lineWeight,verticalLine,Complex.norm_exp]

variable {U : ℝ → E} {μ q C : ℝ}

omit [NormedSpace ℂ E] in
lemma weighted_bound (hb : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-q * t))
    (μ t : ℝ) (ht : 0 ≤ t) :
    Real.exp (μ * t) * ‖U t‖ ≤ C * Real.exp ((μ - q) * t) := by
  apply (mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le).trans
  rw [show (μ - q) * t = μ * t + -q * t by ring, Real.exp_add]
  exact le_of_eq (by ring)

lemma weighted_limit (hg : μ < q)
    (hb : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-q * t)) (ξ : ℝ) :
    Tendsto (fun t => lineWeight μ ξ t • U t) atTop (𝓝 0) := by
  have hl : Tendsto (fun t => C * Real.exp ((μ - q) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hg))).const_mul C
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  rw [norm_smul,norm_lineWeight]
  exact weighted_bound hb μ t ht

omit [NormedSpace ℂ E] in
private lemma time_integrability {f : ℝ → E}
    (hf : AEStronglyMeasurable f volume)
    (hz : ∀ t : ℝ, t ≤ 0 → f t = 0)
    (hg : μ < q)
    (hb : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ C * Real.exp ((μ - q) * t)) :
    Integrable f ∧ MemLp f 2 := by
  let m := (Ioi (0 : ℝ)).indicator (fun t => C * Real.exp ((μ - q) * t))
  have hi : Integrable m :=
    (integrable_indicator_iff measurableSet_Ioi).2 ((integrableOn_exp_mul_Ioi (sub_neg.mpr hg) 0).const_mul C)
  have he : ∀ᵐ t : ℝ, ‖f t‖ ≤ ‖m t‖ := by
    filter_upwards with t
    rcases lt_or_ge 0 t with ht | ht
    · simp only [m,indicator_of_mem (mem_Ioi.mpr ht)]
      exact (hb t ht).trans (le_abs_self _)
    · rw [hz t ht,norm_zero]
      exact norm_nonneg _
  refine ⟨hi.mono hf he, MemLp.of_le (g := m) ?_ hf he⟩
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  have hs := (integrable_indicator_iff (measurableSet_Ioi (a := (0 : ℝ)))).2 ((integrableOn_exp_mul_Ioi
    (show (μ-q) + (μ-q) < 0 by linarith) 0).const_mul (C ^ 2))
  apply hs.congr
  filter_upwards with t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [m,indicator_of_mem ht, Real.norm_eq_abs, sq_abs,mul_pow,add_mul,Real.exp_add]
    ring
  · simp [m,ht]

theorem weighted_signals (hc : ContinuousOn U (Ici 0)) (hg : μ < q)
    (hb : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-q * t)) :
    (Integrable (startSignal μ U) ∧ MemLp (startSignal μ U) 2) ∧
    (Integrable (rampSignal μ U) ∧ MemLp (rampSignal μ U) 2) := by
  have h : ContinuousOn (fun t => Real.exp (μ * t) • U t) (Ici 0) :=
    (by fun_prop : Continuous (fun t => Real.exp (μ * t))).continuousOn.smul hc
  constructor
  · apply time_integrability (C := C) _ _ hg
    · intro t ht
      by_cases hh : t ∈ Ioc (0 : ℝ) 1
      · rw [startSignal,indicator_of_mem hh,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
        exact weighted_bound hb μ t ht.le
      rw [startSignal,indicator_of_notMem hh,norm_zero]
      exact (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (weighted_bound hb μ t ht.le)
    · exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2
        ((h.mono (fun _ hx => hx.1.le)).aestronglyMeasurable measurableSet_Ioc)
    · exact fun t ht => indicator_of_notMem (fun h => ht.not_gt h.1) _
  · apply time_integrability (C := C) _ _ hg
    · intro t ht
      rw [rampSignal,indicator_of_mem (mem_Ioi.mpr ht),norm_smul,norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (le_min ht.le zero_le_one)]
      exact (mul_le_of_le_one_left (by positivity) (min_le_right t 1)).trans
        (weighted_bound hb μ t ht.le)
    · have hr := (by fun_prop : Continuous (fun t : ℝ => min t 1)).continuousOn.smul h
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2
        ((hr.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    · exact fun t ht => indicator_of_notMem (fun h => ht.not_gt h) _

end PipePoiseuille
