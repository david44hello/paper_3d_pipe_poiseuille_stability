-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Time Fourier estimates for Theorem 3.6

The multiplier estimate uses Plancherel for functions with values in a complex
Hilbert space. The input and output spaces may differ for a component estimate.
-/

@[expose] public section

noncomputable section
namespace PipePoiseuille

open MeasureTheory Set FourierTransform
open scoped ComplexInnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev TimeSignal (H : Type*) [NormedAddCommGroup H] := Lp (α := ℝ) H 2 volume

theorem time_plancherel_bound (f : TimeSignal E) (v : TimeSignal F) {M : ℝ}
    (h : ∀ᵐ ξ : ℝ, ‖(𝓕 v) ξ‖ ≤ M * ‖(𝓕 f) ξ‖) :
    ‖v‖ ≤ M * ‖f‖ := by
  simpa only [Lp.norm_fourier_eq] using
    (Lp.norm_le_mul_norm_of_ae_le_mul (f := 𝓕 v) (g := 𝓕 f) (c := M) h)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma signal_integrable_sq (f : TimeSignal E) :
    Integrable (fun t : ℝ => ‖f t‖ ^ 2) := by
  exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

omit [CompleteSpace E] in
lemma signal_norm_sq (f : TimeSignal E) :
    ‖f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  rw [integral_ofReal] at h
  exact RCLike.ofReal_injective h

omit [CompleteSpace E] in
/-- The unit time cutoff costs only the short-time growth bound. -/
lemma input_norm_sq (f : TimeSignal E) {B : ℝ}
    (hf : ∀ᵐ t : ℝ, ‖f t‖ ≤ (Ioc (0 : ℝ) 1).indicator (fun _ => B) t) :
    ‖f‖ ^ 2 ≤ B ^ 2 := by
  rw [signal_norm_sq]
  have hi : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ => B ^ 2)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  calc
    _ ≤ ∫ t : ℝ, (Ioc (0 : ℝ) 1).indicator (fun _ => B ^ 2) t := by
      apply integral_mono_ae (signal_integrable_sq f) hi
      filter_upwards [hf] with t ht
      have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
      by_cases h : t ∈ Ioc (0 : ℝ) 1 <;> simpa [h] using hs
    _ = B ^ 2 := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const]
      simp [Measure.real]

omit [CompleteSpace E] in
lemma tail_sq (f : TimeSignal E) (v : ℝ → ℝ)
    (h : ∀ᵐ t : ℝ, 1 ≤ t → ‖f t‖ = v t) {T : ℝ} :
    IntegrableOn (fun t => v t ^ 2) (Icc 1 T) ∧ (∫ t in Ioc 1 T, v t ^ 2) ≤ ‖f‖ ^ 2 := by
  have he : (fun t => ‖f t‖ ^ 2) =ᵐ[volume.restrict (Icc 1 T)] (fun t => v t ^ 2) := by
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Icc] with t ht hm
    rw [ht hm.1]
  refine ⟨(signal_integrable_sq f).integrableOn.congr he, ?_⟩
  have he' := ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) he
  rw [← integral_congr_ae he', signal_norm_sq]
  exact setIntegral_le_integral (signal_integrable_sq f) (ae_of_all _ fun _ => sq_nonneg _)

/-- Differentiate the squared weighted velocity without dividing by its norm. -/
lemma weighted_energy_derivative (U R Z : ℝ → ℝ) (μ t : ℝ)
    (h : ∃ d : ℝ, HasDerivAt (fun s => U s ^ 2) d t ∧ d ≤ 4 * R t * Z t) :
    let energy := fun s => (Real.exp (μ * s) * U s) ^ 2
    HasDerivAt energy (deriv energy t) t ∧
    deriv energy t ≤ 2 * μ * (Real.exp (μ * t) * U t) ^ 2 +
      2 * ((Real.exp (μ * t) * R t) ^ 2 + (Real.exp (μ * t) * Z t) ^ 2) := by
  intro energy
  obtain ⟨d, hd, hle⟩ := h
  have he : HasDerivAt (fun s => Real.exp (μ * s)) (Real.exp (μ * t) * μ) t := by
    simpa using ((hasDerivAt_id' t).const_mul μ).exp
  have hid : energy = fun s => Real.exp (μ * s) ^ 2 * U s ^ 2 := by
    funext s
    exact mul_pow _ _ _
  erw [hid, ((he.pow 2).mul hd).deriv]
  refine ⟨(he.pow 2).mul hd, ?_⟩
  norm_num
  have hcross : d ≤ 2 * (R t ^ 2 + Z t ^ 2) := by
    linarith only [hle, sq_nonneg (R t - Z t)]
  linarith only [mul_le_mul_of_nonneg_left hcross (sq_nonneg (Real.exp (μ * t)))]

omit [CompleteSpace E] [CompleteSpace F] in
/-- After time one the cutoff is identically one. Integrate the differential
inequality there, controlling all three integrals by whole-line L² norms. -/
lemma weighted_energy_tail (U R Z : ℝ → ℝ) {μ T : ℝ} (hμ : 0 ≤ μ) (hT : 1 ≤ T)
    (h : ∀ t : ℝ, 0 < t → ∃ d : ℝ, HasDerivAt (fun s => U s ^ 2) d t ∧ d ≤ 4 * R t * Z t)
    (w : TimeSignal E) (wr wz : TimeSignal F)
    (hw : ∀ᵐ t : ℝ, 1 ≤ t → ‖w t‖ = Real.exp (μ * t) * U t ∧
      ‖wr t‖ = Real.exp (μ * t) * R t ∧ ‖wz t‖ = Real.exp (μ * t) * Z t) :
    (Real.exp (μ * T) * U T) ^ 2 ≤ (Real.exp (μ * 1) * U 1) ^ 2 +
      2 * μ * ‖w‖ ^ 2 + 2 * (‖wr‖ ^ 2 + ‖wz‖ ^ 2) := by
  obtain ⟨iv, bv⟩ := tail_sq (T := T) w (fun t => Real.exp (μ * t) * U t)
    (hw.mono fun _ hx ht => (hx ht).1)
  obtain ⟨ir, br⟩ := tail_sq (T := T) wr (fun t => Real.exp (μ * t) * R t)
    (hw.mono fun _ hx ht => (hx ht).2.1)
  obtain ⟨iz, bz⟩ := tail_sq (T := T) wz (fun t => Real.exp (μ * t) * Z t)
    (hw.mono fun _ hx ht => (hx ht).2.2)
  let energy := fun t => (Real.exp (μ * t) * U t) ^ 2
  let rhs := fun t => 2 * μ * (Real.exp (μ * t) * U t) ^ 2 +
    2 * ((Real.exp (μ * t) * R t) ^ 2 + (Real.exp (μ * t) * Z t) ^ 2)
  have hder t (ht : 0 < t) := weighted_energy_derivative U R Z μ t (h t ht)
  have hi : IntegrableOn rhs (Icc 1 T) :=
    (iv.const_mul (2 * μ)).add ((ir.add iz).const_mul 2)
  have hle : energy T - energy 1 ≤ ∫ t in (1 : ℝ)..T, rhs t := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := deriv energy) hT
    · exact fun t ht => (hder t (zero_lt_one.trans_le ht.1)).1.continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (zero_lt_one.trans ht.1)).1.hasDerivWithinAt
    · exact hi
    · exact fun t ht => (hder t (zero_lt_one.trans ht.1)).2
  have iv' := iv.mono_set Ioc_subset_Icc_self
  have ir' := ir.mono_set Ioc_subset_Icc_self
  have iz' := iz.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hT] at hle
  dsimp only [rhs, energy] at hle
  erw [integral_add (iv'.const_mul (2 * μ)) ((ir'.add iz').const_mul 2),
    integral_const_mul, integral_const_mul, integral_add ir' iz'] at hle
  linarith only [hle, mul_le_mul_of_nonneg_left bv hμ, br, bz]

/-- Uniform cost of the unit time cutoff and of the two component estimates. -/
def cutoffConstant : ℝ := 4 * Real.exp 2 ^ 2

lemma cutoffConstant_ge_one : 1 ≤ cutoffConstant := by
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  unfold cutoffConstant
  linarith only [show 1 ≤ Real.exp 2 ^ 2 from one_le_pow₀ he]

/-- Plancherel and the energy inequality give the pointwise estimate. The
forcing is the product of the weighted orbit and the unit interval indicator,
the derivative of the piecewise linear cutoff. -/
theorem cutoff_pointwise (U R Z : ℝ → ℝ) {μ M N a : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2) (ha : 0 ≤ a)
    (hU : ∀ t, 0 ≤ t → 0 ≤ U t)
    (hg : ∀ t, 0 ≤ t → U t ≤ Real.exp t * a)
    (hd : ∀ t : ℝ, 0 < t → ∃ d : ℝ, HasDerivAt (fun s => U s ^ 2) d t ∧ d ≤ 4 * R t * Z t)
    (g w : TimeSignal E) (wr wz : TimeSignal F)
    (hg0 : ∀ᵐ t : ℝ, ‖g t‖ = (Ioc (0 : ℝ) 1).indicator (fun s => Real.exp (μ * s) * U s) t)
    (hw : ∀ᵐ t : ℝ, 1 ≤ t → ‖w t‖ = Real.exp (μ * t) * U t ∧
      ‖wr t‖ = Real.exp (μ * t) * R t ∧ ‖wz t‖ = Real.exp (μ * t) * Z t)
    (hm : ∀ᵐ ξ : ℝ, ‖(𝓕 w) ξ‖ ≤ M * ‖(𝓕 g) ξ‖ ∧
      ‖(𝓕 wr) ξ‖ + ‖(𝓕 wz) ξ‖ ≤ N * ‖(𝓕 g) ξ‖)
    (T : ℝ) (hT : 0 ≤ T) :
    (Real.exp (μ * T) * U T) ^ 2 ≤ cutoffConstant * (1 + μ * M ^ 2 + N ^ 2) * a ^ 2 := by
  have hshort (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp (μ * t) * U t ≤ Real.exp 2 * a := by
    refine (mul_le_mul_of_nonneg_left (hg t ht) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [ht1, mul_le_mul_of_nonneg_right hμ1 ht])) ha
  have hg2 : ‖g‖ ^ 2 ≤ (Real.exp 2 * a) ^ 2 := by
    apply input_norm_sq
    filter_upwards [hg0] with t ht
    rw [ht]
    by_cases hs : t ∈ Ioc (0 : ℝ) 1
    · simpa only [indicator_of_mem hs] using hshort t hs.1.le hs.2
    · simp only [indicator_of_notMem hs, le_refl]
  have hsquare {x C : ℝ} (hx : 0 ≤ x) (hb : x ≤ C * ‖g‖) :
      x ^ 2 ≤ C ^ 2 * (Real.exp 2 * a) ^ 2 := by
    refine (pow_le_pow_left₀ hx hb 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)
  have hw2 := hsquare (norm_nonneg w) (time_plancherel_bound g w (hm.mono fun _ hx => hx.1))
  have hr2 := hsquare (norm_nonneg wr) (time_plancherel_bound g wr (M := N)
    (hm.mono fun _ hx => (le_add_of_nonneg_right (norm_nonneg _)).trans hx.2))
  have hz2 := hsquare (norm_nonneg wz) (time_plancherel_bound g wz (M := N)
    (hm.mono fun _ hx => (le_add_of_nonneg_left (norm_nonneg _)).trans hx.2))
  have hB := sq_nonneg (Real.exp 2 * a)
  have hM := mul_nonneg (mul_nonneg hμ (sq_nonneg M)) hB
  have hN := mul_nonneg (sq_nonneg N) hB
  unfold cutoffConstant
  rcases le_total T 1 with ht | ht
  · have hs := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hU T hT)) (hshort T hT ht) 2
    linarith only [hs, hB, hM, hN]
  · have hs := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hU 1 zero_le_one))
      (hshort 1 zero_le_one le_rfl) 2
    have he := weighted_energy_tail U R Z hμ ht hd w wr wz hw
    linarith only [hs, he, hB, hM, mul_le_mul_of_nonneg_left hw2 hμ, hr2, hz2]

/-- The unit window has nonzero mass on both sides of Plancherel. -/
lemma unit_signal_witness : ∃ f : TimeSignal ℂ, ‖f‖ = 1 ∧ ‖𝓕 f‖ = 1 := by
  let f : TimeSignal ℂ := indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
    (by simp) (1 : ℂ)
  have h : ‖f‖ = 1 := by
    unfold f
    rw [norm_indicatorConstLp (by norm_num) (by simp)]
    simp [Measure.real]
  exact ⟨f, h, (Lp.norm_fourier_eq f).trans h⟩

end PipePoiseuille
