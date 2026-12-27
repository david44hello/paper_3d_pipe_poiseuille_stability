-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.FourierEnergy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A gain in the exponential weight from the uniform Fourier bound
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {M ρ a : ℝ} {U : ℝ → ℝ}

/-- One time interval, independent of the particular orbit and of ρ. -/
def dropTime (M : ℝ) := 2 + 4 * M ^ 2 * Real.exp 2 ^ 2

lemma dropTime_one (M : ℝ) : 1 < dropTime M := by
  unfold dropTime
  linarith only [mul_nonneg (sq_nonneg M) (sq_nonneg (Real.exp 2))]

def rateStep (M : ℝ) := Real.log 2 / dropTime M

lemma rateStep_pos (M : ℝ) : 0 < rateStep M :=
  div_pos (Real.log_pos (by norm_num)) (zero_lt_one.trans (dropTime_one M))

/-- Some time between 1 and dropTime reduces the weighted norm by
a factor two. This uses the full velocity bound alone. -/
theorem half_time (hρ : ρ ≤ 1 / 2) (ha : 0 ≤ a)
    (hg : ∀ t, 0 ≤ t → U t ≤ Real.exp t * a)
    (g w : TimeSignal E)
    (h₁ : ∀ᵐ t : ℝ, ‖g t‖ = (Ioc (0 : ℝ) 1).indicator (fun s => Real.exp (ρ * s) * U s) t)
    (h₂ : ∀ᵐ t : ℝ, 1 ≤ t → ‖w t‖ = Real.exp (ρ * t) * U t)
    (hm : ∀ᵐ ξ : ℝ, ‖(𝓕 w) ξ‖ ≤ M * ‖(𝓕 g) ξ‖) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ dropTime M ∧ Real.exp (ρ * r) * U r ≤ a / 2 := by
  rcases ha.eq_or_lt with he | ha'
  · refine ⟨1,le_rfl,(dropTime_one M).le,?_⟩
    have ht := hg 1 zero_le_one
    rw [← he,mul_zero] at ht
    rw [← he,zero_div]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ht
  have hin : ‖g‖ ^ 2 ≤ (Real.exp 2 * a) ^ 2 := by
    apply input_norm_sq
    filter_upwards [h₁] with t ht
    rw [ht]
    by_cases hh : t ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hh,indicator_of_mem hh]
      apply (mul_le_mul_of_nonneg_left (hg t hh.1.le) (Real.exp_pos _).le).trans
      rw [← mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by linarith only [hh.2,mul_le_mul_of_nonneg_right hρ hh.1.le])) ha
    simp [hh]
  have hout : ‖w‖ ^ 2 ≤ M ^ 2 * (Real.exp 2 * a) ^ 2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (time_plancherel_bound g w hm) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hin (sq_nonneg _)
  obtain ⟨hi,hb⟩ := tail_sq (T := dropTime M) w (fun t => Real.exp (ρ * t) * U t) h₂
  by_contra! h
  have hlow : (∫ _t in Ioc 1 (dropTime M), (a/2)^2) ≤ ‖w‖ ^ 2 := by
    refine le_trans ?_ hb
    apply setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    intro t ht
    exact pow_le_pow_left₀ (by positivity) (h t ht.1.le ht.2).le 2
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal
    (sub_nonneg.mpr (dropTime_one M).le),smul_eq_mul, dropTime] at hlow
  linarith only [hlow,hout,sq_pos_of_pos ha']

lemma gain_step {r : ℝ} (h : Real.exp (ρ * r) * U r ≤ a/2) (hr : r ≤ dropTime M)
    (hu : 0 ≤ U r) : Real.exp ((ρ + rateStep M) * r) * U r ≤ a := by
  have hδ := rateStep_pos M
  have h₂ : Real.exp (rateStep M * r) ≤ 2 := by
    have hb := mul_le_mul_of_nonneg_left hr hδ.le
    have he : rateStep M * dropTime M = Real.log 2 :=
      div_mul_cancel₀ _ (zero_lt_one.trans (dropTime_one M)).ne'
    rw [he] at hb
    exact (Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log (by norm_num))
  rw [add_mul,Real.exp_add,mul_comm (Real.exp _),mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (Real.exp_pos _).le hu)).trans (by linarith)

/-- A drop after at least one time unit can be iterated without any
measurable choice. Induct on a natural number bounding the remaining time. -/
lemma propagate_drop {q T : ℝ} (hT : 1 ≤ T)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ U s)
    (hg : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → U (s + t) ≤ Real.exp t * U s)
    (hd : ∀ s : ℝ, 0 ≤ s → ∃ r : ℝ, 1 ≤ r ∧ r ≤ T ∧
      Real.exp (q * r) * U (s + r) ≤ U s)
    (t : ℝ) (ht : 0 ≤ t) :
    U t ≤ (Real.exp ((|q| + 1) * T) * U 0) * Real.exp (-q * t) := by
  let K := Real.exp ((|q| + 1) * T)
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hshort (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hrt : r ≤ T) :
      Real.exp (q * r) * U (s + r) ≤ K * U s := by
    apply (mul_le_mul_of_nonneg_left (hg s r hs hr) (Real.exp_pos _).le).trans
    rw [← mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (hn s hs)
    apply Real.exp_le_exp.mpr
    rw [← one_mul r] at hrt
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self q) hr,
      mul_le_mul_of_nonneg_left (show r ≤ T by simpa using hrt) (abs_nonneg q),hrt]
  have hit (n : ℕ) : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → r ≤ n →
      Real.exp (q * r) * U (s + r) ≤ K * U s := by
    induction n with
    | zero =>
      intro s r hs hr h0
      exact hshort s r hs hr (by norm_num at h0; linarith)
    | succ n ih =>
      intro s r hs hr h0
      rcases le_total r T with h | h
      · exact hshort s r hs hr h
      obtain ⟨d,hd₁,hd₂,hdd⟩ := hd s hs
      have hu := ih (s+d) (r-d) (by linarith) (by linarith) (by push_cast at h0; linarith)
      rw [show s+d+(r-d) = s+r by ring] at hu
      have hv := mul_le_mul_of_nonneg_left hu (Real.exp_pos (q*d)).le
      rw [← mul_assoc,← Real.exp_add,show q*d+q*(r-d) = q*r by ring,
        mul_left_comm (Real.exp _) K] at hv
      exact hv.trans (mul_le_mul_of_nonneg_left hdd hK)
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have ht' := hit n 0 t le_rfl ht hn
  rw [zero_add,mul_comm] at ht'
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact ht'

/-- Iterate an improvement by a fixed positive amount, stopping one
step beyond the desired weight. -/
theorem rate_iteration {P : ℝ → Prop} {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (h₀ : P (-1))
    (step : ∀ (q ρ : ℝ), P q → ρ ≤ μ → ρ < q → P (ρ + δ)) : P (μ + δ) := by
  let r := fun n : ℕ => min (μ + δ) (-1 + n * (δ/2))
  have h (n : ℕ) : P (r n) := by
    induction n with
    | zero =>
      have he : r 0 = -1 := by
        simp only [r,Nat.cast_zero,zero_mul,add_zero,min_eq_right (show -1 ≤ μ + δ by linarith)]
      rwa [he]
    | succ n ih =>
      have h₁ : r (n+1) ≤ μ + δ := min_le_left _ _
      have h₂ : r (n+1) ≤ -1 + (n : ℝ) * (δ/2) + δ/2 := by
        unfold r
        apply (min_le_right _ _).trans
        push_cast
        linarith
      have hs : r (n+1) - δ < r n :=
        lt_min (by linarith) (by linarith)
      simpa only [sub_add_cancel] using step (r n) (r (n+1)-δ) ih (by linarith) hs
  obtain ⟨n,hn⟩ := exists_nat_ge ((μ+δ+1)/(δ/2))
  have hh := (div_le_iff₀ (half_pos hδ)).mp hn
  have he : r n = μ + δ := min_eq_left (by linarith)
  rw [← he]
  exact h n

end PipePoiseuille
