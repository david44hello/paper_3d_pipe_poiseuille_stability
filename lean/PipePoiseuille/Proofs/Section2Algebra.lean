-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 2: Mode-Wise Coercivity, `Δ̂₁` Coercivity, and Exact Algebraic Velocity Recovery

The lemmas below isolate the mode-wise identities of Lemma 2.1,
the drift estimate and coercivity in Lemma A.1, and velocity
recovery for non-axisymmetric and axisymmetric modes in
Propositions 2.4 and 2.5.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set

/-! ## Weighted Radial `L²_r` Cauchy--Schwarz and Triangle Inequalities -/

lemma radL2Norm_nonneg (φ : ℝ → ℂ) : 0 ≤ radL2Norm φ := Real.sqrt_nonneg _

lemma radL2PairNorm_nonneg (φ ψ : ℝ → ℂ) : 0 ≤ radL2PairNorm φ ψ := Real.sqrt_nonneg _

lemma radL2Norm_le_pair_left (φ ψ : ℝ → ℂ) : radL2Norm φ ≤ radL2PairNorm φ ψ := by
  unfold radL2PairNorm
  have h : radL2Norm φ ^ 2 ≤ radL2Norm φ ^ 2 + radL2Norm ψ ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  calc radL2Norm φ = Real.sqrt (radL2Norm φ ^ 2) := (Real.sqrt_sq (radL2Norm_nonneg φ)).symm
    _ ≤ Real.sqrt (radL2Norm φ ^ 2 + radL2Norm ψ ^ 2) := Real.sqrt_le_sqrt h

lemma radL2Norm_le_pair_right (φ ψ : ℝ → ℂ) : radL2Norm ψ ≤ radL2PairNorm φ ψ := by
  unfold radL2PairNorm
  have h : radL2Norm ψ ^ 2 ≤ radL2Norm φ ^ 2 + radL2Norm ψ ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  calc radL2Norm ψ = Real.sqrt (radL2Norm ψ ^ 2) := (Real.sqrt_sq (radL2Norm_nonneg ψ)).symm
    _ ≤ Real.sqrt (radL2Norm φ ^ 2 + radL2Norm ψ ^ 2) := Real.sqrt_le_sqrt h

lemma normV1_nonneg (n : ℤ) (l : ℝ) (φ : ℝ → ℂ) : 0 ≤ normV1 n l φ := Real.sqrt_nonneg _

lemma radL2Norm_sq (φ : ℝ → ℂ) :
    radL2Norm φ ^ 2 = ∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ ^ 2 * r := by
  unfold radL2Norm
  refine Real.sq_sqrt (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 : 0 ≤ r := hr.1.le
  positivity

lemma radInner_self_re (φ : ℝ → ℂ) :
    (radInner φ φ).re = radL2Norm φ ^ 2 := by
  rw [radL2Norm_sq φ]
  unfold radInner
  have hpt : ∀ r : ℝ, (φ r * starRingEnd ℂ (φ r) * (r : ℂ)) = ((‖φ r‖ ^ 2 * r : ℝ) : ℂ) := by
    intro r
    have h1 : φ r * starRingEnd ℂ (φ r) = ((‖φ r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    push_cast
    rfl
  simp_rw [hpt]
  have hof : (∫ r in Ioo (0 : ℝ) 1, ((‖φ r‖ ^ 2 * r : ℝ) : ℂ)) =
      (((∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ ^ 2 * r : ℝ) : ℝ) : ℂ) := integral_ofReal
  rw [hof]
  exact Complex.ofReal_re _

/-- Weighted radial Cauchy--Schwarz inequality: `‖⟨φ, ψ⟩‖ ≤ ‖φ‖_{L²_r} ‖ψ‖_{L²_r}`. -/
lemma norm_radInner_le (φ ψ : ℝ → ℂ)
    (hφ : IntegrableOn (fun r : ℝ => ‖φ r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hψ : IntegrableOn (fun r : ℝ => ‖ψ r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hφψ : IntegrableOn (fun r : ℝ => ‖φ r‖ * ‖ψ r‖ * r) (Ioo 0 1) volume) :
    ‖radInner φ ψ‖ ≤ radL2Norm φ * radL2Norm ψ := by
  unfold radInner
  have h1 : ‖∫ r in Ioo (0 : ℝ) 1, φ r * starRingEnd ℂ (ψ r) * (r : ℂ)‖ ≤
      ∫ r in Ioo (0 : ℝ) 1, ‖φ r * starRingEnd ℂ (ψ r) * (r : ℂ)‖ :=
    norm_integral_le_integral_norm _
  have h2 : (∫ r in Ioo (0 : ℝ) 1, ‖φ r * starRingEnd ℂ (ψ r) * (r : ℂ)‖) =
      ∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ * ‖ψ r‖ * r := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
  rw [h2] at h1
  refine h1.trans ?_
  -- Prove `I ≤ a * b` by discriminant trick `∀ t > 0, 2 * I ≤ t * a² + t⁻¹ * b²`
  set I := ∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ * ‖ψ r‖ * r
  set a := radL2Norm φ
  set b := radL2Norm ψ
  have ha : 0 ≤ a := radL2Norm_nonneg φ
  have hb : 0 ≤ b := radL2Norm_nonneg ψ
  have hI_nonneg : 0 ≤ I := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 ≤ r := hr.1.le
    positivity
  have hamgm : ∀ t : ℝ, 0 < t → 2 * I ≤ t * a ^ 2 + t⁻¹ * b ^ 2 := by
    intro t ht
    rw [radL2Norm_sq φ, radL2Norm_sq ψ]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    rw [← integral_add (hφ.const_mul t) (hψ.const_mul t⁻¹)]
    refine setIntegral_mono_on (hφψ.const_mul 2)
      ((hφ.const_mul t).add (hψ.const_mul t⁻¹)) measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 ≤ r := hr.1.le
    have hsq : 0 ≤ (Real.sqrt t * ‖φ r‖ - (Real.sqrt t)⁻¹ * ‖ψ r‖) ^ 2 := sq_nonneg _
    have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have hst_inv : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
      rw [← mul_inv, hst]
    have hcancel : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ht)
    have hmid : 2 * (‖φ r‖ * ‖ψ r‖) ≤ t * ‖φ r‖ ^ 2 + t⁻¹ * ‖ψ r‖ ^ 2 := by
      have hexp : (Real.sqrt t * ‖φ r‖ - (Real.sqrt t)⁻¹ * ‖ψ r‖) ^ 2 =
          (Real.sqrt t * Real.sqrt t) * ‖φ r‖ ^ 2 -
            2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (‖φ r‖ * ‖ψ r‖) +
          ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) * ‖ψ r‖ ^ 2 := by ring
      rw [hst, hst_inv, hcancel] at hexp
      linarith
    have := mul_le_mul_of_nonneg_right hmid hr0
    linarith
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]
    by_contra hlt
    push Not at hlt
    by_cases hb0 : b = 0
    · have := hamgm 1 one_pos
      rw [ha0, hb0] at this; linarith
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hspec := hamgm (b ^ 2 / I) (by positivity)
      rw [ha0] at hspec
      have hcalc : (b ^ 2 / I)⁻¹ * b ^ 2 = I := by
        field_simp [hb_pos.ne', hlt.ne']
      rw [hcalc] at hspec
      linarith
  · by_cases hb0 : b = 0
    · rw [hb0, mul_zero]
      by_contra hlt
      push Not at hlt
      have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hspec := hamgm (I / a ^ 2) (by positivity)
      rw [hb0] at hspec
      have hcalc : I / a ^ 2 * a ^ 2 = I := by field_simp [ha_pos.ne']
      rw [hcalc] at hspec
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hspec := hamgm (b / a) (by positivity)
      have hcalc : b / a * a ^ 2 + (b / a)⁻¹ * b ^ 2 = 2 * (a * b) := by
        field_simp [ha_pos.ne', hb_pos.ne']
        ring
      linarith

/-- Weighted radial triangle inequality: `‖φ + ψ‖_{L²_r} ≤ ‖φ‖_{L²_r} + ‖ψ‖_{L²_r}`. -/
lemma radL2Norm_add_le (φ ψ : ℝ → ℂ)
    (hφ : IntegrableOn (fun r : ℝ => ‖φ r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hψ : IntegrableOn (fun r : ℝ => ‖ψ r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hφψ : IntegrableOn (fun r : ℝ => ‖φ r‖ * ‖ψ r‖ * r) (Ioo 0 1) volume)
    (hadd : IntegrableOn (fun r : ℝ => ‖φ r + ψ r‖ ^ 2 * r) (Ioo 0 1) volume) :
    radL2Norm (fun r => φ r + ψ r) ≤ radL2Norm φ + radL2Norm ψ := by
  have hcs : ∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ * ‖ψ r‖ * r ≤ radL2Norm φ * radL2Norm ψ := by
    -- Reuse the real nonnegative version of Cauchy--Schwarz
    have hnorm := norm_radInner_le (fun r => (‖φ r‖ : ℂ)) (fun r => (‖ψ r‖ : ℂ))
      (by simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hφ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hψ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hφψ)
    have hlhs : ‖radInner (fun r => (‖φ r‖ : ℂ)) (fun r => (‖ψ r‖ : ℂ))‖ =
        ∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ * ‖ψ r‖ * r := by
      unfold radInner
      have hpt : ∀ r : ℝ,
          ((‖φ r‖ : ℂ) * starRingEnd ℂ (‖ψ r‖ : ℂ) * (r : ℂ)) = ((‖φ r‖ * ‖ψ r‖ * r : ℝ) : ℂ) := by
        intro r; simp [Complex.conj_ofReal]
      simp_rw [hpt]
      have hof : (∫ r in Ioo (0 : ℝ) 1, ((‖φ r‖ * ‖ψ r‖ * r : ℝ) : ℂ)) =
          ((∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ * ‖ψ r‖ * r : ℝ) : ℂ) := integral_ofReal
      rw [hof, Complex.norm_real, Real.norm_of_nonneg]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 : 0 ≤ r := hr.1.le
      positivity
    have ha : radL2Norm (fun r => (‖φ r‖ : ℂ)) = radL2Norm φ := by
      unfold radL2Norm; simp [Complex.norm_real]
    have hb : radL2Norm (fun r => (‖ψ r‖ : ℂ)) = radL2Norm ψ := by
      unfold radL2Norm; simp [Complex.norm_real]
    rw [hlhs, ha, hb] at hnorm
    exact hnorm
  have hsq : radL2Norm (fun r => φ r + ψ r) ^ 2 ≤ (radL2Norm φ + radL2Norm ψ) ^ 2 := by
    rw [radL2Norm_sq _]
    have h2int : IntegrableOn (fun r : ℝ => 2 * (‖φ r‖ * ‖ψ r‖ * r)) (Ioo 0 1) volume :=
      hφψ.const_mul 2
    have h12int : IntegrableOn (fun r : ℝ => ‖φ r‖ ^ 2 * r + 2 * (‖φ r‖ * ‖ψ r‖ * r))
        (Ioo 0 1) volume := hφ.add h2int
    have hmono : (∫ r in Ioo (0 : ℝ) 1, ‖φ r + ψ r‖ ^ 2 * r) ≤
        ∫ r in Ioo (0 : ℝ) 1, ((‖φ r‖ ^ 2 * r + 2 * (‖φ r‖ * ‖ψ r‖ * r)) + ‖ψ r‖ ^ 2 * r) := by
      refine setIntegral_mono_on hadd (h12int.add hψ) measurableSet_Ioo
        fun r hr => ?_
      have hr0 : 0 ≤ r := hr.1.le
      have htri : ‖φ r + ψ r‖ ≤ ‖φ r‖ + ‖ψ r‖ := norm_add_le _ _
      have htri2 : ‖φ r + ψ r‖ ^ 2 ≤ (‖φ r‖ + ‖ψ r‖) ^ 2 := by
        nlinarith [norm_nonneg (φ r + ψ r), norm_nonneg (φ r), norm_nonneg (ψ r)]
      have := mul_le_mul_of_nonneg_right htri2 hr0
      linarith
    have hsplit : (∫ r in Ioo (0 : ℝ) 1, ((‖φ r‖ ^ 2 * r + 2 * (‖φ r‖ * ‖ψ r‖ * r)) + ‖ψ r‖ ^ 2 * r)) =
        (∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ ^ 2 * r) +
        2 * (∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ * ‖ψ r‖ * r) +
        (∫ r in Ioo (0 : ℝ) 1, ‖ψ r‖ ^ 2 * r) := by
      rw [integral_add h12int hψ, integral_add hφ h2int, integral_const_mul]
    rw [hsplit, ← radL2Norm_sq φ, ← radL2Norm_sq ψ] at hmono
    nlinarith
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (add_nonneg (radL2Norm_nonneg φ) (radL2Norm_nonneg ψ))] at hle

/-- Pointwise scalar scaling bound in `L²_r`: if `‖ψ r‖ ≤ c * ‖φ r‖` on `(0, 1)`, then
    `‖ψ‖_{L²_r} ≤ c * ‖φ‖_{L²_r}`. -/
lemma radL2Norm_le_mul_of_pointwise {c : ℝ} (hc : 0 ≤ c) (φ ψ : ℝ → ℂ)
    (hφ : IntegrableOn (fun r : ℝ => ‖φ r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hψ : IntegrableOn (fun r : ℝ => ‖ψ r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hpt : ∀ r ∈ Ioo (0 : ℝ) 1, ‖ψ r‖ ≤ c * ‖φ r‖) :
    radL2Norm ψ ≤ c * radL2Norm φ := by
  have hsq : radL2Norm ψ ^ 2 ≤ (c * radL2Norm φ) ^ 2 := by
    rw [radL2Norm_sq ψ, mul_pow, radL2Norm_sq φ, ← integral_const_mul]
    refine setIntegral_mono_on hψ (hφ.const_mul (c ^ 2)) measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 ≤ r := hr.1.le
    have h1 := hpt r hr
    have h2 : ‖ψ r‖ ^ 2 ≤ c ^ 2 * ‖φ r‖ ^ 2 := by nlinarith [norm_nonneg (ψ r), norm_nonneg (φ r)]
    have := mul_le_mul_of_nonneg_right h2 hr0
    linarith
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (mul_nonneg hc (radL2Norm_nonneg φ))] at hle

/-! ## Lemma 2.1: Mode-Wise Gradient Coercivity Identities -/

/-- Exact integer/real wavenumber minimum in Lemma 2.1:
    `min ((n + 1)², (n - 1)², n²) = max(|n| - 1, 0)²` for every `n ∈ ℤ`. -/
theorem lemma_2_1_min_sq (n : ℤ) :
    min (((n : ℝ) + 1) ^ 2) (min (((n : ℝ) - 1) ^ 2) ((n : ℝ) ^ 2)) =
      (max ((|n| : ℝ) - 1) 0) ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; norm_num
  · have habs : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      exact_mod_cast this
    have hcast : (|n| : ℝ) = |(n : ℝ)| := by exact_mod_cast rfl
    rw [hcast, max_eq_left (by linarith)]
    rcases le_or_gt (0 : ℝ) (n : ℝ) with hpos | hneg
    · rw [abs_of_nonneg hpos] at habs ⊢
      have h1 : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 : ((n : ℝ) - 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      rw [min_eq_left h1, min_eq_right h2]
    · rw [abs_of_neg hneg] at habs ⊢
      have h1 : ((n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
      rw [min_eq_right h2, min_eq_left h1]
      ring

/-- Exact pointwise algebraic identity in Lemma 2.1: with `u_± = u₁ ± i u₂`,
    `‖u₁‖² + ‖u₂‖² + ‖u_z‖² = (1/2) ‖u_+‖² + (1/2) ‖u_-‖² + ‖u_z‖²`. -/
theorem lemma_2_1_pm_identity (u1 u2 uz : ℂ) :
    ‖u1‖ ^ 2 + ‖u2‖ ^ 2 + ‖uz‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u1 + Complex.I * u2‖ ^ 2 +
      (1 / 2 : ℝ) * ‖u1 - Complex.I * u2‖ ^ 2 + ‖uz‖ ^ 2 := by
  have h1 : ‖u1 + Complex.I * u2‖ ^ 2 = Complex.normSq (u1 + Complex.I * u2) :=
    (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖u1 - Complex.I * u2‖ ^ 2 = Complex.normSq (u1 - Complex.I * u2) :=
    (Complex.normSq_eq_norm_sq _).symm
  have hu1 : ‖u1‖ ^ 2 = Complex.normSq u1 := (Complex.normSq_eq_norm_sq _).symm
  have hu2 : ‖u2‖ ^ 2 = Complex.normSq u2 := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, hu1, hu2]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-! ## Lemma A.1(2): Drift-Coefficient Bound and Coercivity of `a₁` on `V₁` -/

/-- Elementary AM--GM coefficient bound (eq. (2.8)): for `n ≠ 0` and `r ∈ (0, 1]`,
    `0 ≤ 2 r l² / (n² + r² l²) ≤ |l| / |n| ≤ |l|`. -/
theorem lemma_2_2_coeff_bound {n : ℤ} (hn : n ≠ 0) (l : ℝ) {r : ℝ} (hr0 : 0 < r) :
    0 ≤ delta1Coeff n l r ∧ delta1Coeff n l r ≤ |l| / |(n : ℝ)| ∧ delta1Coeff n l r ≤ |l| := by
  unfold delta1Coeff
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hn_ge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have hden_pos : 0 < (n : ℝ) ^ 2 + r ^ 2 * l ^ 2 := by positivity
  have h0 : 0 ≤ 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) := by positivity
  have h1 : 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ≤ |l| / |(n : ℝ)| := by
    rw [div_le_div_iff₀ hden_pos hn_pos]
    have hsq : 0 ≤ (|(n : ℝ)| - r * |l|) ^ 2 := sq_nonneg _
    have hnsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
    have hlsq : |l| ^ 2 = l ^ 2 := sq_abs _
    have ham : 2 * |(n : ℝ)| * r * |l| ≤ (n : ℝ) ^ 2 + r ^ 2 * l ^ 2 := by
      nlinarith [hsq, hnsq, hlsq]
    have hmul := mul_le_mul_of_nonneg_right ham (abs_nonneg l)
    have hmul' : 2 * |(n : ℝ)| * r * |l| ^ 2 ≤ ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) * |l| := by
      linarith [hmul, sq |l|]
    rw [hlsq] at hmul'
    linarith
  have h2 : |l| / |(n : ℝ)| ≤ |l| := div_le_self (abs_nonneg l) hn_ge1
  exact ⟨h0, h1, h1.trans h2⟩

/-- Integrability bundle for a radial profile `φ` belonging to `V₁` (all three energy
    integrands of `‖φ‖₁²` are integrable on `(0, 1)`). -/
structure InV1Int (φ : ℝ → ℂ) : Prop where
  dphi : IntegrableOn (fun r : ℝ => ‖deriv φ r‖ ^ 2 * r) (Ioo 0 1) volume
  phi_div_r : IntegrableOn (fun r : ℝ => ‖φ r / (r : ℂ)‖ ^ 2 * r) (Ioo 0 1) volume
  phi : IntegrableOn (fun r : ℝ => ‖φ r‖ ^ 2 * r) (Ioo 0 1) volume

/-- Lemma A.1(2) (boundedness and coercivity of the sesquilinear form `a₁` on `V₁`):
    `|a₁(φ, ψ)| ≤ 2 ‖φ‖₁ ‖ψ‖₁` and `Re a₁(φ, φ) ≥ (1/2) ‖φ‖₁²`. -/
theorem lemma_2_2_coercivity {n : ℤ} (hn : n ≠ 0) (l : ℝ) {φ ψ : ℝ → ℂ}
    (hφ : InV1Int φ) (hψ : InV1Int ψ)
    (hcross_d : IntegrableOn (fun r : ℝ => ‖deriv φ r‖ * ‖deriv ψ r‖ * r) (Ioo 0 1) volume)
    (hcross_r : IntegrableOn (fun r : ℝ => ‖φ r / (r : ℂ)‖ * ‖ψ r / (r : ℂ)‖ * r) (Ioo 0 1) volume)
    (hcross_0 : IntegrableOn (fun r : ℝ => ‖φ r‖ * ‖ψ r‖ * r) (Ioo 0 1) volume)
    (hcross_drift : IntegrableOn (fun r : ℝ => ‖(delta1Coeff n l r : ℂ) * deriv φ r‖ * ‖ψ r‖ * r)
      (Ioo 0 1) volume)
    (hdrift_sq : IntegrableOn (fun r : ℝ => ‖(delta1Coeff n l r : ℂ) * deriv φ r‖ ^ 2 * r)
      (Ioo 0 1) volume)
    (hcross_self : IntegrableOn (fun r : ℝ => ‖(delta1Coeff n l r : ℂ) * deriv φ r‖ * ‖φ r‖ * r)
      (Ioo 0 1) volume) :
    ‖sesqA1 n l φ ψ‖ ≤ 2 * normV1 n l φ * normV1 n l ψ ∧
    (1 / 2 : ℝ) * normV1 n l φ ^ 2 ≤ (sesqA1 n l φ φ).re := by
  have hdrift_norm : radL2Norm (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) ≤
      |l| * radL2Norm (deriv φ) := by
    refine radL2Norm_le_mul_of_pointwise (abs_nonneg l) (deriv φ) _ hφ.dphi hdrift_sq fun r hr => ?_
    have hc := lemma_2_2_coeff_bound hn l hr.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_right hc.2.2 (norm_nonneg _)
  -- Norm component bounds `≤ ‖·‖₁`
  have hV1_sq : ∀ f : ℝ → ℂ, normV1 n l f ^ 2 =
      radL2Norm (deriv f) ^ 2 + (n : ℝ) ^ 2 * radL2Norm (fun r => f r / (r : ℂ)) ^ 2 +
        l ^ 2 * radL2Norm f ^ 2 := by
    intro f; unfold normV1; exact Real.sq_sqrt (by positivity)
  have hd_le : ∀ f : ℝ → ℂ, radL2Norm (deriv f) ≤ normV1 n l f := by
    intro f
    have hsq : radL2Norm (deriv f) ^ 2 ≤ normV1 n l f ^ 2 := by
      rw [hV1_sq]; linarith [sq_nonneg ((n : ℝ) * radL2Norm (fun r => f r / (r : ℂ))),
        sq_nonneg (l * radL2Norm f)]
    have := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq (normV1_nonneg n l f)] at this
  have hl_le : ∀ f : ℝ → ℂ, |l| * radL2Norm f ≤ normV1 n l f := by
    intro f
    have hsq : (|l| * radL2Norm f) ^ 2 ≤ normV1 n l f ^ 2 := by
      rw [hV1_sq, mul_pow, sq_abs]
      nlinarith [sq_nonneg (radL2Norm (deriv f)),
        sq_nonneg ((n : ℝ) * radL2Norm (fun r => f r / (r : ℂ)))]
    have := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq (normV1_nonneg n l f)] at this
  constructor
  · -- Part (a): `‖sesqA1 n l φ ψ‖ ≤ 2 ‖φ‖₁ ‖ψ‖₁`
    unfold sesqA1
    have h1 := norm_radInner_le (deriv φ) (deriv ψ) hφ.dphi hψ.dphi hcross_d
    have h2 := norm_radInner_le (fun r => φ r / (r : ℂ)) (fun r => ψ r / (r : ℂ))
      hφ.phi_div_r hψ.phi_div_r hcross_r
    have h3 := norm_radInner_le φ ψ hφ.phi hψ.phi hcross_0
    have h4 := norm_radInner_le (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) ψ
      hdrift_sq hψ.phi hcross_drift
    have h4' : ‖radInner (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) ψ‖ ≤
        normV1 n l φ * normV1 n l ψ := by
      calc ‖radInner (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) ψ‖
          ≤ radL2Norm (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) * radL2Norm ψ := h4
        _ ≤ (|l| * radL2Norm (deriv φ)) * radL2Norm ψ :=
            mul_le_mul_of_nonneg_right hdrift_norm (radL2Norm_nonneg ψ)
        _ = radL2Norm (deriv φ) * (|l| * radL2Norm ψ) := by ring
        _ ≤ normV1 n l φ * normV1 n l ψ :=
            mul_le_mul (hd_le φ) (hl_le ψ) (mul_nonneg (abs_nonneg l) (radL2Norm_nonneg ψ))
              (normV1_nonneg n l φ)
    -- Cauchy--Schwarz on the 3 diagonal inner-product terms
    have hsym_cs :
        radL2Norm (deriv φ) * radL2Norm (deriv ψ) +
        (n : ℝ) ^ 2 * (radL2Norm (fun r => φ r / (r : ℂ)) * radL2Norm (fun r => ψ r / (r : ℂ))) +
        l ^ 2 * (radL2Norm φ * radL2Norm ψ) ≤ normV1 n l φ * normV1 n l ψ := by
      set a1 := radL2Norm (deriv φ)
      set a2 := |(n : ℝ)| * radL2Norm (fun r => φ r / (r : ℂ))
      set a3 := |l| * radL2Norm φ
      set b1 := radL2Norm (deriv ψ)
      set b2 := |(n : ℝ)| * radL2Norm (fun r => ψ r / (r : ℂ))
      set b3 := |l| * radL2Norm ψ
      have ha_sq : normV1 n l φ ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
        rw [hV1_sq]; dsimp only [a1, a2, a3]; rw [mul_pow, mul_pow, sq_abs, sq_abs]
      have hb_sq : normV1 n l ψ ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := by
        rw [hV1_sq]; dsimp only [b1, b2, b3]; rw [mul_pow, mul_pow, sq_abs, sq_abs]
      have hlhs_eq :
          radL2Norm (deriv φ) * radL2Norm (deriv ψ) +
          (n : ℝ) ^ 2 * (radL2Norm (fun r => φ r / (r : ℂ)) * radL2Norm (fun r => ψ r / (r : ℂ))) +
          l ^ 2 * (radL2Norm φ * radL2Norm ψ) = a1 * b1 + a2 * b2 + a3 * b3 := by
        dsimp only [a1, a2, a3, b1, b2, b3]
        have hn2 : |(n : ℝ)| * |(n : ℝ)| = (n : ℝ) ^ 2 := by rw [← sq, sq_abs]
        have hl2 : |l| * |l| = l ^ 2 := by rw [← sq, sq_abs]
        rw [← hn2, ← hl2]; ring
      rw [hlhs_eq]
      have hlag : (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤ (normV1 n l φ * normV1 n l ψ) ^ 2 := by
        rw [mul_pow, ha_sq, hb_sq]
        nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1),
          sq_nonneg (a2 * b3 - a3 * b2)]
      have hle := Real.le_sqrt_of_sq_le hlag
      rwa [Real.sqrt_sq (mul_nonneg (normV1_nonneg n l φ) (normV1_nonneg n l ψ))] at hle
    have htri :
        ‖radInner (deriv φ) (deriv ψ) +
          (((n : ℝ) ^ 2 : ℝ) : ℂ) * radInner (fun r => φ r / (r : ℂ)) (fun r => ψ r / (r : ℂ)) +
          ((l ^ 2 : ℝ) : ℂ) * radInner φ ψ +
          radInner (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) ψ‖ ≤
        ‖radInner (deriv φ) (deriv ψ)‖ +
          ‖(((n : ℝ) ^ 2 : ℝ) : ℂ) * radInner (fun r => φ r / (r : ℂ)) (fun r => ψ r / (r : ℂ))‖ +
          ‖((l ^ 2 : ℝ) : ℂ) * radInner φ ψ‖ +
          ‖radInner (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) ψ‖ := by
      have t1 := norm_add_le
        (radInner (deriv φ) (deriv ψ) +
          (((n : ℝ) ^ 2 : ℝ) : ℂ) * radInner (fun r => φ r / (r : ℂ)) (fun r => ψ r / (r : ℂ)) +
          ((l ^ 2 : ℝ) : ℂ) * radInner φ ψ)
        (radInner (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) ψ)
      have t2 := norm_add_le
        (radInner (deriv φ) (deriv ψ) +
          (((n : ℝ) ^ 2 : ℝ) : ℂ) * radInner (fun r => φ r / (r : ℂ)) (fun r => ψ r / (r : ℂ)))
        (((l ^ 2 : ℝ) : ℂ) * radInner φ ψ)
      have t3 := norm_add_le
        (radInner (deriv φ) (deriv ψ))
        ((((n : ℝ) ^ 2 : ℝ) : ℂ) * radInner (fun r => φ r / (r : ℂ)) (fun r => ψ r / (r : ℂ)))
      linarith
    have hn_norm : ‖(((n : ℝ) ^ 2 : ℝ) : ℂ) *
        radInner (fun r => φ r / (r : ℂ)) (fun r => ψ r / (r : ℂ))‖ =
        (n : ℝ) ^ 2 * ‖radInner (fun r => φ r / (r : ℂ)) (fun r => ψ r / (r : ℂ))‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hl_norm : ‖((l ^ 2 : ℝ) : ℂ) * radInner φ ψ‖ = l ^ 2 * ‖radInner φ ψ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hn_norm, hl_norm] at htri
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg l]
  · -- Part (b): `(1 / 2) ‖φ‖₁² ≤ (sesqA1 n l φ φ).re`
    unfold sesqA1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [radInner_self_re (deriv φ),
      radInner_self_re (fun r => φ r / (r : ℂ)),
      radInner_self_re φ]
    have hdiag : radL2Norm (deriv φ) ^ 2 +
        (n : ℝ) ^ 2 * radL2Norm (fun r => φ r / (r : ℂ)) ^ 2 +
        l ^ 2 * radL2Norm φ ^ 2 = normV1 n l φ ^ 2 := (hV1_sq φ).symm
    have hdrift_re : |((radInner (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) φ).re)| ≤
        (1 / 2 : ℝ) * normV1 n l φ ^ 2 := by
      have h4 := norm_radInner_le (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) φ
        hdrift_sq hφ.phi hcross_self
      have hre : |(radInner (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) φ).re| ≤
          ‖radInner (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) φ‖ :=
        Complex.abs_re_le_norm _
      have hprod : radL2Norm (fun r => (delta1Coeff n l r : ℂ) * deriv φ r) * radL2Norm φ ≤
          radL2Norm (deriv φ) * (|l| * radL2Norm φ) := by
        have := mul_le_mul_of_nonneg_right hdrift_norm (radL2Norm_nonneg φ)
        linarith
      have ham : radL2Norm (deriv φ) * (|l| * radL2Norm φ) ≤
          (1 / 2 : ℝ) * (radL2Norm (deriv φ) ^ 2 + l ^ 2 * radL2Norm φ ^ 2) := by
        have hsq := sq_nonneg (radL2Norm (deriv φ) - |l| * radL2Norm φ)
        have hl2 : (|l| * radL2Norm φ) ^ 2 = l ^ 2 * radL2Norm φ ^ 2 := by rw [mul_pow, sq_abs]
        linarith
      have hle_v1 : radL2Norm (deriv φ) ^ 2 + l ^ 2 * radL2Norm φ ^ 2 ≤ normV1 n l φ ^ 2 := by
        rw [hV1_sq]; linarith [sq_nonneg ((n : ℝ) * radL2Norm (fun r => φ r / (r : ℂ)))]
      linarith
    have hneg := neg_le_of_abs_le hdrift_re
    linarith

/-! ## Proposition 2.4: Exact `u_θ` Cancellation and Sharp Velocity Recovery (`n ≠ 0`) -/

/-- Exact algebraic cancellation of the `l²` numerator in Proposition 2.4 (eq. (2.18)):
    from `2 i l û_z = U - W₁ - (2 r l²/(n² + r² l²)) ∂_r W` and `i n û_θ = -∂_r W - i l r û_z`,
    we obtain `i n û_θ = -(n² / (n² + r² l²)) ∂_r W - (r / 2) (U - W₁)`. -/
theorem prop_2_5_utheta_cancellation (n : ℤ) (hn : n ≠ 0) (l r : ℝ) (W1 U dW uz uth : ℂ)
    (huz : 2 * Complex.I * (l : ℂ) * uz = U - W1 - (delta1Coeff n l r : ℂ) * dW)
    (hdiv : Complex.I * (n : ℂ) * uth = -dW - Complex.I * (l : ℂ) * (r : ℂ) * uz) :
    Complex.I * (n : ℂ) * uth =
      -(((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * dW -
        ((r / 2 : ℝ) : ℂ) * (U - W1) := by
  have hden : ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) ≠ 0 := by
    have hn2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
    positivity
  have hdenC : (((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  -- Multiply `hdiv` by 2 and substitute `2 * I * l * uz`
  have h2 : 2 * (Complex.I * (n : ℂ) * uth) =
      -2 * dW - (r : ℂ) * (2 * Complex.I * (l : ℂ) * uz) := by
    rw [hdiv]; ring
  rw [huz] at h2
  have hcoeff : (delta1Coeff n l r : ℂ) =
      ((2 * r * l ^ 2 : ℝ) : ℂ) / (((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) : ℂ) := by
    unfold delta1Coeff; push_cast; rfl
  have hfrac : (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) =
      (((n : ℝ) ^ 2 : ℝ) : ℂ) / (((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcoeff] at h2
  rw [hfrac]
  have hdenC' : ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hden
  have h2' : 2 * (Complex.I * (n : ℂ) * uth) =
      2 * (-(((n : ℝ) ^ 2 : ℝ) : ℂ) / (((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) : ℂ) * dW -
        ((r / 2 : ℝ) : ℂ) * (U - W1)) := by
    rw [h2]
    push_cast
    field_simp [hdenC']
    ring
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ htwo (by simpa [neg_div] using h2')

/-- Proposition 2.4 (sharp algebraic velocity recovery for `n ≠ 0`, eqs. (2.15)--(2.17)):
    all six recovery bounds with zero `(n, l)` growth and zero pole singularity at `r = 0`. -/
theorem prop_2_5_vel_recovery {n : ℤ} (hn : n ≠ 0) {l : ℝ} (hl : l ≠ 0)
    (W W1 U dW DeltaW ur uz uth : ℝ → ℂ)
    -- `W` radial energy coercivity from Lemma A.1(2): `(1/2) ‖W‖₁² ≤ -Re ⟨W₁, W⟩`
    (hcoerc : (1 / 2 : ℝ) * normV1 n l W ^ 2 ≤ -(radInner W1 W).re)
    (hW_int : InV1Int W)
    (hW1_int : IntegrableOn (fun r : ℝ => ‖W1 r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hU_int : IntegrableOn (fun r : ℝ => ‖U r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hW1W_cross : IntegrableOn (fun r : ℝ => ‖W1 r‖ * ‖W r‖ * r) (Ioo 0 1) volume)
    -- Radial identities linking `(ur, uz, uth, DeltaW)` to `(W, W₁, U)`
    (hdW_eq : ∀ r ∈ Ioo (0 : ℝ) 1, dW r = deriv W r)
    (hur_eq : ∀ r ∈ Ioo (0 : ℝ) 1, ur r = W r / (r : ℂ))
    (hDeltaW_eq : ∀ r ∈ Ioo (0 : ℝ) 1, DeltaW r = W1 r + (delta1Coeff n l r : ℂ) * dW r)
    (huz_eq : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * uz r = U r - DeltaW r)
    (hdiv_eq : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.I * (n : ℂ) * uth r = -dW r - Complex.I * (l : ℂ) * (r : ℂ) * uz r)
    -- Integrability of recovered velocity squares
    (hDeltaW_int : IntegrableOn (fun r : ℝ => ‖DeltaW r‖ ^ 2 * r) (Ioo 0 1) volume)
    (_hur_int : IntegrableOn (fun r : ℝ => ‖ur r‖ ^ 2 * r) (Ioo 0 1) volume)
    (huz_int : IntegrableOn (fun r : ℝ => ‖uz r‖ ^ 2 * r) (Ioo 0 1) volume)
    (huth_int : IntegrableOn (fun r : ℝ => ‖uth r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hW1_dW_cross : IntegrableOn (fun r : ℝ => ‖W1 r‖ * ‖(delta1Coeff n l r : ℂ) * dW r‖ * r) (Ioo 0 1) volume)
    (hdrift_dW_int : IntegrableOn (fun r : ℝ => ‖(delta1Coeff n l r : ℂ) * dW r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hU_DW_cross : IntegrableOn (fun r : ℝ => ‖U r‖ * ‖DeltaW r‖ * r) (Ioo 0 1) volume)
    (hU_W1_cross : IntegrableOn (fun r : ℝ => ‖U r‖ * ‖W1 r‖ * r) (Ioo 0 1) volume)
    (huth_cross1 : IntegrableOn (fun r : ℝ =>
      ‖-(((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * dW r‖ *
      ‖-((r / 2 : ℝ) : ℂ) * (U r - W1 r)‖ * r) (Ioo 0 1) volume)
    (huth_term1_int : IntegrableOn (fun r : ℝ =>
      ‖-(((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * dW r‖ ^ 2 * r) (Ioo 0 1) volume)
    (huth_term2_int : IntegrableOn (fun r : ℝ =>
      ‖-((r / 2 : ℝ) : ℂ) * (U r - W1 r)‖ ^ 2 * r) (Ioo 0 1) volume)
    (hUW1_sub_int : IntegrableOn (fun r : ℝ => ‖U r - W1 r‖ ^ 2 * r) (Ioo 0 1) volume) :
    normV1 n l W ≤ (2 / Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) * radL2Norm W1 ∧
    radL2Norm DeltaW ≤ 3 * radL2Norm W1 ∧
    radL2Norm ur ≤ (2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * radL2Norm W1 ∧
    radL2Norm uz ≤ (2 / |l|) * radL2PairNorm W1 U ∧
    radL2Norm uth ≤ (3 / |(n : ℝ)|) * radL2PairNorm W1 U ∧
    radL2Norm ur * radL2Norm uz ≤
      (4 * Real.sqrt 2 / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|))) * radL2PairNorm W1 U ^ 2 := by
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hn_ge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have hl_pos : 0 < |l| := abs_pos.mpr hl
  have hnl_pos : 0 < (n : ℝ) ^ 2 + l ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := Real.sqrt_pos.mpr hnl_pos
  have hV1_sq : normV1 n l W ^ 2 =
      radL2Norm (deriv W) ^ 2 + (n : ℝ) ^ 2 * radL2Norm (fun r => W r / (r : ℂ)) ^ 2 +
        l ^ 2 * radL2Norm W ^ 2 := by
    unfold normV1; exact Real.sq_sqrt (by positivity)
  -- Step 1: `‖W‖_{L²} ≤ ‖W/r‖_{L²}` since `r ∈ (0, 1)`, hence `(n² + l²) ‖W‖² ≤ ‖W‖₁²`
  have hW_le_Wr : radL2Norm W ≤ radL2Norm (fun r => W r / (r : ℂ)) := by
    simpa only [one_mul] using radL2Norm_le_mul_of_pointwise zero_le_one (fun r => W r / (r : ℂ)) W
      hW_int.phi_div_r hW_int.phi fun r hr => by
        rw [one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1.le, le_div_iff₀ hr.1]
        nlinarith [norm_nonneg (W r), hr.2]
  have hW_le_V1 : radL2Norm W ≤ (Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ * normV1 n l W := by
    have hsq : ((n : ℝ) ^ 2 + l ^ 2) * radL2Norm W ^ 2 ≤ normV1 n l W ^ 2 := by
      rw [hV1_sq]
      have h1 : radL2Norm W ^ 2 ≤ radL2Norm (fun r => W r / (r : ℂ)) ^ 2 := by
        nlinarith [hW_le_Wr, radL2Norm_nonneg W, radL2Norm_nonneg (fun r => W r / (r : ℂ))]
      nlinarith [sq_nonneg (radL2Norm (deriv W)), sq_nonneg (n : ℝ)]
    have hsq2 : radL2Norm W ^ 2 ≤ ((Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ * normV1 n l W) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hnl_pos.le]
      rw [← div_eq_inv_mul, le_div_iff₀ hnl_pos]
      linarith
    have := Real.le_sqrt_of_sq_le hsq2
    rwa [Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (normV1_nonneg n l W))] at this
  -- Step 2: `‖W‖₁ ≤ (2 / √(n² + l²)) ‖W₁‖`
  have h1_bound : normV1 n l W ≤ (2 / Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) * radL2Norm W1 := by
    have hcs : -(radInner W1 W).re ≤ radL2Norm W1 * radL2Norm W := by
      calc -(radInner W1 W).re ≤ |(radInner W1 W).re| := neg_le_abs _
        _ ≤ ‖radInner W1 W‖ := Complex.abs_re_le_norm _
        _ ≤ radL2Norm W1 * radL2Norm W := norm_radInner_le W1 W hW1_int hW_int.phi hW1W_cross
    have hcomb : (1 / 2 : ℝ) * normV1 n l W ^ 2 ≤
        radL2Norm W1 * ((Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ * normV1 n l W) :=
      hcoerc.trans (hcs.trans (mul_le_mul_of_nonneg_left hW_le_V1 (radL2Norm_nonneg W1)))
    by_cases hV0 : normV1 n l W = 0
    · rw [hV0]; exact mul_nonneg (div_nonneg (by norm_num) hsqrt_pos.le) (radL2Norm_nonneg W1)
    · have hVpos : 0 < normV1 n l W := lt_of_le_of_ne (normV1_nonneg n l W) (Ne.symm hV0)
      rw [div_eq_mul_inv]
      nlinarith
  -- Step 3: `‖ur‖ ≤ (2 / (|n| √(n² + l²))) ‖W₁‖` and `‖∂_r W‖ ≤ ‖W‖₁`
  have hWr_le : radL2Norm (fun r => W r / (r : ℂ)) ≤ |(n : ℝ)|⁻¹ * normV1 n l W := by
    have hsq : (n : ℝ) ^ 2 * radL2Norm (fun r => W r / (r : ℂ)) ^ 2 ≤ normV1 n l W ^ 2 := by
      rw [hV1_sq]; linarith [sq_nonneg (radL2Norm (deriv W)), sq_nonneg (l * radL2Norm W)]
    have hsq2 : radL2Norm (fun r => W r / (r : ℂ)) ^ 2 ≤ (|(n : ℝ)|⁻¹ * normV1 n l W) ^ 2 := by
      rw [mul_pow, inv_pow, sq_abs, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hn_pos |> fun h => by simpa [sq_abs] using h)]
      linarith
    have := Real.le_sqrt_of_sq_le hsq2
    rwa [Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hn_pos.le) (normV1_nonneg n l W))] at this
  have hur_eq_norm : radL2Norm ur = radL2Norm (fun r => W r / (r : ℂ)) := by
    unfold radL2Norm
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [hur_eq r hr]
  have hdW_eq_norm : radL2Norm dW = radL2Norm (deriv W) := by
    unfold radL2Norm
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [hdW_eq r hr]
  have hdW_le_V1 : radL2Norm (deriv W) ≤ normV1 n l W := by
    have hsq : radL2Norm (deriv W) ^ 2 ≤ normV1 n l W ^ 2 := by
      rw [hV1_sq]; linarith [sq_nonneg ((n : ℝ) * radL2Norm (fun r => W r / (r : ℂ))),
        sq_nonneg (l * radL2Norm W)]
    have := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq (normV1_nonneg n l W)] at this
  have h3_bound : radL2Norm ur ≤ (2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * radL2Norm W1 := by
    rw [hur_eq_norm]
    calc radL2Norm (fun r => W r / (r : ℂ)) ≤ |(n : ℝ)|⁻¹ * normV1 n l W := hWr_le
      _ ≤ |(n : ℝ)|⁻¹ * ((2 / Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) * radL2Norm W1) :=
          mul_le_mul_of_nonneg_left h1_bound (inv_nonneg.mpr hn_pos.le)
      _ = (2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * radL2Norm W1 := by
          field_simp [hn_pos.ne', hsqrt_pos.ne']
  -- Step 4: `‖Δ̂ W‖ ≤ 3 ‖W₁‖`
  have h2_bound : radL2Norm DeltaW ≤ 3 * radL2Norm W1 := by
    have hDW_eq : radL2Norm DeltaW =
        radL2Norm (fun r => W1 r + (delta1Coeff n l r : ℂ) * dW r) := by
      unfold radL2Norm; congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [hDeltaW_eq r hr]
    have hadd_int : IntegrableOn (fun r : ℝ => ‖W1 r + (delta1Coeff n l r : ℂ) * dW r‖ ^ 2 * r)
        (Ioo 0 1) volume := by
      refine IntegrableOn.congr_fun hDeltaW_int (fun r hr => ?_) measurableSet_Ioo
      rw [hDeltaW_eq r hr]
    have htri := radL2Norm_add_le W1 (fun r => (delta1Coeff n l r : ℂ) * dW r)
      hW1_int hdrift_dW_int hW1_dW_cross hadd_int
    have hdrift_b : radL2Norm (fun r => (delta1Coeff n l r : ℂ) * dW r) ≤
        (|l| / |(n : ℝ)|) * radL2Norm (deriv W) := by
      refine radL2Norm_le_mul_of_pointwise (div_nonneg hl_pos.le hn_pos.le) (deriv W) _
        hW_int.dphi hdrift_dW_int fun r hr => ?_
      have hc := lemma_2_2_coeff_bound hn l hr.1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1, hdW_eq r hr]
      exact mul_le_mul_of_nonneg_right hc.2.1 (norm_nonneg _)
    have hratio : |l| / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hl_le_sqrt : |l| ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
        have hsq : |l| ^ 2 ≤ (n : ℝ) ^ 2 + l ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (n : ℝ)]
        exact Real.le_sqrt_of_sq_le hsq
      nlinarith
    have hstep : (|l| / |(n : ℝ)|) * radL2Norm (deriv W) ≤ 2 * radL2Norm W1 := by
      have hc0 : 0 ≤ |l| / |(n : ℝ)| := div_nonneg hl_pos.le hn_pos.le
      calc (|l| / |(n : ℝ)|) * radL2Norm (deriv W)
          ≤ (|l| / |(n : ℝ)|) * normV1 n l W := mul_le_mul_of_nonneg_left hdW_le_V1 hc0
        _ ≤ (|l| / |(n : ℝ)|) * ((2 / Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) * radL2Norm W1) :=
            mul_le_mul_of_nonneg_left h1_bound hc0
        _ = 2 * (|l| / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * radL2Norm W1 := by
            field_simp [hn_pos.ne', hsqrt_pos.ne']
        _ ≤ 2 * 1 * radL2Norm W1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by norm_num))
              (radL2Norm_nonneg W1)
        _ = 2 * radL2Norm W1 := by ring
    rw [hDW_eq]
    linarith
  -- Step 5: `‖uz‖ ≤ (2 / |l|) ‖(W₁, U)‖`
  have h4_bound : radL2Norm uz ≤ (2 / |l|) * radL2PairNorm W1 U := by
    have huz_pt : ∀ r ∈ Ioo (0 : ℝ) 1, ‖uz r‖ ≤ (2 * |l|)⁻¹ * ‖U r - DeltaW r‖ := by
      intro r hr
      have heq := huz_eq r hr
      have hnorm : ‖2 * Complex.I * (l : ℂ) * uz r‖ = (2 * |l|) * ‖uz r‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, mul_one]
      rw [← heq, hnorm]
      have h2l : 0 < 2 * |l| := by positivity
      rw [inv_mul_eq_div, le_div_iff₀ h2l, mul_comm]
    have hU_m_DW_int : IntegrableOn (fun r : ℝ => ‖U r + (-DeltaW r)‖ ^ 2 * r) (Ioo 0 1) volume := by
      have hmul_int : IntegrableOn (fun r : ℝ => (2 * |l|) ^ 2 * (‖uz r‖ ^ 2 * r))
          (Ioo 0 1) volume := huz_int.const_mul ((2 * |l|) ^ 2)
      refine IntegrableOn.congr_fun hmul_int (fun r hr => ?_) measurableSet_Ioo
      have h1 := huz_eq r hr
      have h2 : ‖2 * Complex.I * (l : ℂ) * uz r‖ = 2 * |l| * ‖uz r‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, mul_one]
      have h3 : U r + (-DeltaW r) = U r - DeltaW r := by ring
      rw [h3, ← h1, h2]; ring
    have huz_le : radL2Norm uz ≤ (2 * |l|)⁻¹ * radL2Norm (fun r => U r + (-DeltaW r)) := by
      refine radL2Norm_le_mul_of_pointwise (by positivity) _ uz hU_m_DW_int huz_int fun r hr => ?_
      simpa [sub_eq_add_neg] using huz_pt r hr
    have htri := radL2Norm_add_le U (fun r => -DeltaW r) hU_int
      (by simpa [norm_neg] using hDeltaW_int) (by simpa [norm_neg] using hU_DW_cross) hU_m_DW_int
    have hneg_norm : radL2Norm (fun r => -DeltaW r) = radL2Norm DeltaW := by
      unfold radL2Norm; simp [norm_neg]
    rw [hneg_norm] at htri
    have hpair : radL2Norm U + 3 * radL2Norm W1 ≤ 4 * radL2PairNorm W1 U := by
      have hU_le := radL2Norm_le_pair_right W1 U
      have hW1_le := radL2Norm_le_pair_left W1 U
      linarith
    have h2l_inv : 0 ≤ (2 * |l|)⁻¹ := inv_nonneg.mpr (by positivity)
    calc radL2Norm uz ≤ (2 * |l|)⁻¹ * (radL2Norm U + radL2Norm DeltaW) :=
          huz_le.trans (mul_le_mul_of_nonneg_left htri h2l_inv)
      _ ≤ (2 * |l|)⁻¹ * (radL2Norm U + 3 * radL2Norm W1) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl h2_bound) h2l_inv
      _ ≤ (2 * |l|)⁻¹ * (4 * radL2PairNorm W1 U) :=
          mul_le_mul_of_nonneg_left hpair h2l_inv
      _ = (2 / |l|) * radL2PairNorm W1 U := by field_simp [hl_pos.ne']; ring
  -- Step 6: `‖uth‖ ≤ (3 / |n|) ‖(W₁, U)‖` via `prop_2_5_utheta_cancellation`
  have h5_bound : radL2Norm uth ≤ (3 / |(n : ℝ)|) * radL2PairNorm W1 U := by
    let t1 : ℝ → ℂ := fun r => -(((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * dW r
    let t2 : ℝ → ℂ := fun r => -((r / 2 : ℝ) : ℂ) * (U r - W1 r)
    have hcancel : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.I * (n : ℂ) * uth r = t1 r + t2 r := by
      intro r hr
      have huz' : 2 * Complex.I * (l : ℂ) * uz r = U r - W1 r - (delta1Coeff n l r : ℂ) * dW r := by
        rw [huz_eq r hr, hDeltaW_eq r hr]; ring
      have hc := prop_2_5_utheta_cancellation n hn l r (W1 r) (U r) (dW r) (uz r) (uth r)
        huz' (hdiv_eq r hr)
      rw [hc]; dsimp only [t1, t2]; ring
    have ht12_int : IntegrableOn (fun r : ℝ => ‖t1 r + t2 r‖ ^ 2 * r) (Ioo 0 1) volume := by
      have hmul_int : IntegrableOn (fun r : ℝ => |(n : ℝ)| ^ 2 * (‖uth r‖ ^ 2 * r))
          (Ioo 0 1) volume := huth_int.const_mul (|(n : ℝ)| ^ 2)
      refine IntegrableOn.congr_fun hmul_int (fun r hr => ?_) measurableSet_Ioo
      rw [← hcancel r hr, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      ring
    have huth_le : radL2Norm uth ≤ |(n : ℝ)|⁻¹ * radL2Norm (fun r => t1 r + t2 r) := by
      refine radL2Norm_le_mul_of_pointwise (inv_nonneg.mpr hn_pos.le) _ uth ht12_int huth_int
        fun r hr => ?_
      rw [← hcancel r hr, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        inv_mul_cancel_left₀ hn_pos.ne']
    have htri := radL2Norm_add_le t1 t2 huth_term1_int huth_term2_int huth_cross1 ht12_int
    have ht1_le : radL2Norm t1 ≤ radL2Norm (deriv W) := by
      simpa only [one_mul] using radL2Norm_le_mul_of_pointwise zero_le_one (deriv W) t1
        hW_int.dphi huth_term1_int fun r hr => by
          rw [one_mul]; dsimp only [t1]
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hdW_eq r hr]
          have hden : 0 < (n : ℝ) ^ 2 + r ^ 2 * l ^ 2 := by positivity
          have hfrac_le : |(n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)| ≤ 1 := by
            rw [abs_of_nonneg (by positivity), div_le_one hden]
            linarith [sq_nonneg (r * l)]
          exact mul_le_of_le_one_left (norm_nonneg _) hfrac_le
    have ht2_le : radL2Norm t2 ≤ (1 / 2 : ℝ) * (radL2Norm U + radL2Norm W1) := by
      have hstep : radL2Norm t2 ≤ (1 / 2 : ℝ) * radL2Norm (fun r => U r + (-W1 r)) := by
        refine radL2Norm_le_mul_of_pointwise (by norm_num) _ t2
          (by simpa [sub_eq_add_neg] using hUW1_sub_int) huth_term2_int fun r hr => ?_
        dsimp only [t2]
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]),
          ← sub_eq_add_neg]
        nlinarith [hr.2, norm_nonneg (U r - W1 r)]
      have htri2 := radL2Norm_add_le U (fun r => -W1 r) hU_int
        (by simpa [norm_neg] using hW1_int) (by simpa [norm_neg] using hU_W1_cross)
        (by simpa [sub_eq_add_neg] using hUW1_sub_int)
      have hnegW1 : radL2Norm (fun r => -W1 r) = radL2Norm W1 := by
        unfold radL2Norm; simp [norm_neg]
      rw [hnegW1] at htri2
      linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
      have h1 : (1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + l ^ 2 := by
        have : (1 : ℝ) ^ 2 ≤ |(n : ℝ)| ^ 2 := by nlinarith
        rw [sq_abs] at this
        linarith [sq_nonneg l]
      simpa using Real.le_sqrt_of_sq_le h1
    have hdW_le_2W1 : radL2Norm (deriv W) ≤ 2 * radL2Norm W1 := by
      calc radL2Norm (deriv W) ≤ normV1 n l W := hdW_le_V1
        _ ≤ (2 / Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) * radL2Norm W1 := h1_bound
        _ ≤ 2 * radL2Norm W1 :=
            mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hsqrt_ge1) (radL2Norm_nonneg W1)
    have hsum_le : radL2Norm t1 + radL2Norm t2 ≤ 3 * radL2PairNorm W1 U := by
      have hW1_le := radL2Norm_le_pair_left W1 U
      have hU_le := radL2Norm_le_pair_right W1 U
      linarith
    calc radL2Norm uth ≤ |(n : ℝ)|⁻¹ * (radL2Norm t1 + radL2Norm t2) :=
          huth_le.trans (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hn_pos.le))
      _ ≤ |(n : ℝ)|⁻¹ * (3 * radL2PairNorm W1 U) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      _ = (3 / |(n : ℝ)|) * radL2PairNorm W1 U := by ring
  -- Step 7: bilinear product bound (2.17)
  have h6_bound : radL2Norm ur * radL2Norm uz ≤
      (4 * Real.sqrt 2 / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|))) * radL2PairNorm W1 U ^ 2 := by
    have hW1_le := radL2Norm_le_pair_left W1 U
    have hsqrt2 : (|(n : ℝ)| + |l|) / Real.sqrt 2 ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
      have hsq : ((|(n : ℝ)| + |l|) / Real.sqrt 2) ^ 2 ≤ (n : ℝ) ^ 2 + l ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        have h1 : (|(n : ℝ)| - |l|) ^ 2 ≥ 0 := sq_nonneg _
        have h2 : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
        have h3 : |l| ^ 2 = l ^ 2 := sq_abs _
        linarith
      exact Real.le_sqrt_of_sq_le hsq
    have hinv : (Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ ≤ Real.sqrt 2 / (|(n : ℝ)| + |l|) := by
      have hpos2 : 0 < Real.sqrt 2 / (|(n : ℝ)| + |l|) := by positivity
      rw [inv_le_comm₀ hsqrt_pos hpos2]
      simpa [inv_div] using hsqrt2
    have h3' : radL2Norm ur ≤ (2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) *
        radL2PairNorm W1 U :=
      h3_bound.trans (mul_le_mul_of_nonneg_left hW1_le (by positivity))
    have hprod1 : radL2Norm ur * radL2Norm uz ≤
        ((2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * radL2PairNorm W1 U) *
          ((2 / |l|) * radL2PairNorm W1 U) :=
      mul_le_mul h3' h4_bound (radL2Norm_nonneg uz)
        (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hn_pos.le hsqrt_pos.le))
          (radL2PairNorm_nonneg W1 U))
    have hrew1 : ((2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * radL2PairNorm W1 U) *
        ((2 / |l|) * radL2PairNorm W1 U) =
        (4 / (|(n : ℝ)| * |l|)) * (Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ *
          radL2PairNorm W1 U ^ 2 := by
      have h1 : (2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * (2 / |l|) =
          (4 / (|(n : ℝ)| * |l|)) * (Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ := by
        rw [div_mul_div_comm, div_eq_mul_inv (2 * 2), mul_inv, mul_inv]
        ring
      calc _ = ((2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * (2 / |l|)) *
            (radL2PairNorm W1 U * radL2PairNorm W1 U) := by ring
        _ = (4 / (|(n : ℝ)| * |l|)) * (Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ *
            radL2PairNorm W1 U ^ 2 := by rw [h1, ← sq]
    have hprod2 : (4 / (|(n : ℝ)| * |l|)) * (Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ *
        radL2PairNorm W1 U ^ 2 ≤
        (4 / (|(n : ℝ)| * |l|)) * (Real.sqrt 2 / (|(n : ℝ)| + |l|)) *
        radL2PairNorm W1 U ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) (sq_nonneg _)
    have hrew2 : (4 / (|(n : ℝ)| * |l|)) * (Real.sqrt 2 / (|(n : ℝ)| + |l|)) =
        4 * Real.sqrt 2 / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|)) :=
      div_mul_div_comm _ _ _ _
    rw [hrew1] at hprod1
    rw [hrew2] at hprod2
    exact hprod1.trans hprod2
  exact ⟨h1_bound, h2_bound, h3_bound, h4_bound, h5_bound, h6_bound⟩

/-! ## Proposition 2.5: Sharp Algebraic Velocity Recovery (`n = 0`) -/

/-- Proposition 2.5 (sharp algebraic velocity recovery for axisymmetric modes `n = 0`, eq. (2.19)). -/
theorem prop_2_6_vel_recovery_axi {l : ℝ} (hl : l ≠ 0)
    (W2 Om1 uz : ℝ → ℂ)
    (hW2_int : InV1Int W2)
    (hOm1_int : IntegrableOn (fun r : ℝ => ‖Om1 r‖ ^ 2 * r) (Ioo 0 1) volume)
    (hcross : IntegrableOn (fun r : ℝ => ‖Om1 r‖ * ‖W2 r‖ * r) (Ioo 0 1) volume)
    -- Integration by parts on `V_{(1)}`: `‖W₂‖²_{(1)} = -Re ⟨Ω₁, W₂⟩`
    (hcoerc : normV1 1 l W2 ^ 2 ≤ -(radInner Om1 W2).re)
    -- Axisymmetric divergence identity `‖û_z‖ ≤ |l|⁻¹ ‖W₂‖_{(1)}`
    (huz_le : radL2Norm uz ≤ |l|⁻¹ * normV1 1 l W2) :
    normV1 1 l W2 ≤ (1 / Real.sqrt (1 + l ^ 2)) * radL2Norm Om1 ∧
    radL2Norm W2 ≤ (1 / (1 + l ^ 2)) * radL2Norm Om1 ∧
    radL2Norm uz ≤ (1 / (|l| * Real.sqrt (1 + l ^ 2))) * radL2Norm Om1 := by
  have hl_pos : 0 < |l| := abs_pos.mpr hl
  have h1l_pos : 0 < 1 + l ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + l ^ 2) := Real.sqrt_pos.mpr h1l_pos
  have hV_sq : normV1 1 l W2 ^ 2 =
      radL2Norm (deriv W2) ^ 2 + radL2Norm (fun r => W2 r / (r : ℂ)) ^ 2 +
        l ^ 2 * radL2Norm W2 ^ 2 := by
    unfold normV1; simp only [Int.cast_one, one_pow, one_mul]
    exact Real.sq_sqrt (by positivity)
  have hW2_le_div : radL2Norm W2 ≤ radL2Norm (fun r => W2 r / (r : ℂ)) := by
    simpa only [one_mul] using radL2Norm_le_mul_of_pointwise zero_le_one (fun r => W2 r / (r : ℂ)) W2
      hW2_int.phi_div_r hW2_int.phi fun r hr => by
        rw [one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1.le, le_div_iff₀ hr.1]
        nlinarith [norm_nonneg (W2 r), hr.2]
  have hW2_le_V : radL2Norm W2 ≤ (Real.sqrt (1 + l ^ 2))⁻¹ * normV1 1 l W2 := by
    have hsq : (1 + l ^ 2) * radL2Norm W2 ^ 2 ≤ normV1 1 l W2 ^ 2 := by
      rw [hV_sq]
      have h1 : radL2Norm W2 ^ 2 ≤ radL2Norm (fun r => W2 r / (r : ℂ)) ^ 2 := by
        nlinarith [hW2_le_div, radL2Norm_nonneg W2, radL2Norm_nonneg (fun r => W2 r / (r : ℂ))]
      nlinarith [sq_nonneg (radL2Norm (deriv W2))]
    have hsq2 : radL2Norm W2 ^ 2 ≤ ((Real.sqrt (1 + l ^ 2))⁻¹ * normV1 1 l W2) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt h1l_pos.le, ← div_eq_inv_mul, le_div_iff₀ h1l_pos]
      linarith
    have := Real.le_sqrt_of_sq_le hsq2
    rwa [Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (normV1_nonneg 1 l W2))] at this
  have h1_bound : normV1 1 l W2 ≤ (1 / Real.sqrt (1 + l ^ 2)) * radL2Norm Om1 := by
    have hcs : -(radInner Om1 W2).re ≤ radL2Norm Om1 * radL2Norm W2 := by
      calc -(radInner Om1 W2).re ≤ |(radInner Om1 W2).re| := neg_le_abs _
        _ ≤ ‖radInner Om1 W2‖ := Complex.abs_re_le_norm _
        _ ≤ radL2Norm Om1 * radL2Norm W2 := norm_radInner_le Om1 W2 hOm1_int hW2_int.phi hcross
    have hcomb : normV1 1 l W2 ^ 2 ≤
        radL2Norm Om1 * ((Real.sqrt (1 + l ^ 2))⁻¹ * normV1 1 l W2) :=
      hcoerc.trans (hcs.trans (mul_le_mul_of_nonneg_left hW2_le_V (radL2Norm_nonneg Om1)))
    by_cases hV0 : normV1 1 l W2 = 0
    · rw [hV0]; exact mul_nonneg (div_nonneg zero_le_one hsqrt_pos.le) (radL2Norm_nonneg Om1)
    · have hVpos : 0 < normV1 1 l W2 := lt_of_le_of_ne (normV1_nonneg 1 l W2) (Ne.symm hV0)
      rw [one_div]
      nlinarith
  have h2_bound : radL2Norm W2 ≤ (1 / (1 + l ^ 2)) * radL2Norm Om1 := by
    calc radL2Norm W2 ≤ (Real.sqrt (1 + l ^ 2))⁻¹ * normV1 1 l W2 := hW2_le_V
      _ ≤ (Real.sqrt (1 + l ^ 2))⁻¹ * ((1 / Real.sqrt (1 + l ^ 2)) * radL2Norm Om1) :=
          mul_le_mul_of_nonneg_left h1_bound (inv_nonneg.mpr hsqrt_pos.le)
      _ = (1 / (Real.sqrt (1 + l ^ 2) * Real.sqrt (1 + l ^ 2))) * radL2Norm Om1 := by ring
      _ = (1 / (1 + l ^ 2)) * radL2Norm Om1 := by rw [Real.mul_self_sqrt h1l_pos.le]
  have h3_bound : radL2Norm uz ≤ (1 / (|l| * Real.sqrt (1 + l ^ 2))) * radL2Norm Om1 := by
    calc radL2Norm uz ≤ |l|⁻¹ * normV1 1 l W2 := huz_le
      _ ≤ |l|⁻¹ * ((1 / Real.sqrt (1 + l ^ 2)) * radL2Norm Om1) :=
          mul_le_mul_of_nonneg_left h1_bound (inv_nonneg.mpr hl_pos.le)
      _ = (1 / (|l| * Real.sqrt (1 + l ^ 2))) * radL2Norm Om1 := by
          field_simp [hl_pos.ne', hsqrt_pos.ne']
  exact ⟨h1_bound, h2_bound, h3_bound⟩

end PipePoiseuille
