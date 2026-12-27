-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.FourierEnergy

/-!
# Short time and whole-line estimates for forced evolution

We integrate the energy inequality on eight intervals of length 1/8. This
gives the cost of the unit cutoff, also when the forcing stops before time one.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def firstEnergy (w : TimeSignal E) (t : ℝ) : ℝ :=
  ∫ x in Ioc 0 t, ‖w x‖ ^ 2

lemma firstEnergy_mono (w : TimeSignal E) : Monotone (firstEnergy w) := by
  intro s t hst
  exact setIntegral_mono_set (signal_integrable_sq w).integrableOn
    (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ fun _ hx => Ioc_subset_Ioc_right hst hx)

lemma firstEnergy_add (w : TimeSignal E) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    firstEnergy w s + (∫ x in Ioc s t, ‖w x‖ ^ 2) = firstEnergy w t := by
  have hi := signal_integrable_sq w
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := 0) (b := s)) (hi.intervalIntegrable (a := s) (b := t))
  rwa [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le (hs.trans ht)] at h

lemma unit_energy_bound (w : TimeSignal E) {a : ℝ}
    (h : ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) 1 → ‖w t‖ ^ 2 ≤ a ^ 2 + 4 * firstEnergy w t) :
    firstEnergy w 1 ≤ 64 * a ^ 2 := by
  have step (x : ℝ) (hx : 0 ≤ x) (hx1 : x + 1 / 8 ≤ 1) :
      firstEnergy w (x + 1 / 8) ≤ 2 * firstEnergy w x + a ^ 2 / 4 := by
    let y := x + 1 / 8
    have hxy : x ≤ y := by unfold y; linarith
    have hle : (∫ t in Ioc x y, ‖w t‖ ^ 2) ≤ ∫ _t in Ioc x y, a ^ 2 + 4 * firstEnergy w y := by
      apply setIntegral_mono_ae_restrict (signal_integrable_sq w).integrableOn
        (integrableOn_const (by simp))
      filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioc] with t he ht
      exact (he ⟨hx.trans_lt ht.1, ht.2.trans hx1⟩).trans
        (by gcongr; exact firstEnergy_mono w ht.2)
    rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hxy),
      show y - x = 1 / 8 by unfold y; ring, smul_eq_mul] at hle
    change firstEnergy w y ≤ _
    linarith only [hle, firstEnergy_add w hx hxy]
  have bound (n : ℕ) (hn : n ≤ 8) :
      firstEnergy w (n / 8) ≤ ((2 : ℝ) ^ n - 1) * (a ^ 2 / 4) := by
    induction n with
    | zero => simp [firstEnergy]
    | succ n ih =>
      have ht : (n : ℝ) + 1 ≤ 8 := by exact_mod_cast hn
      rw [Nat.cast_succ, add_div, pow_succ]
      linarith only [step ((n : ℝ) / 8) (by positivity) (by linarith only [ht]), ih (by omega)]
  have hb := bound 8 le_rfl
  norm_num at hb
  linarith only [hb, sq_nonneg a]

def earlySq (w : TimeSignal E) (t : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun s => ‖w s‖ ^ 2) t

lemma early_integrable (w : TimeSignal E) : Integrable (earlySq w) :=
  (signal_integrable_sq w).indicator measurableSet_Ioc

lemma early_integral (w : TimeSignal E) : ∫ t, earlySq w t = firstEnergy w 1 :=
  integral_indicator measurableSet_Ioc

/-- Apply the unweighted energy identity to the exponentially weighted forced
orbit on the initial unit interval. The forcing is already weighted. -/
lemma short_forced [InnerProductSpace ℂ E] (U H : TimeSignal E) (R Z : TimeSignal F)
    {a h μ : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hμ : μ ≤ 1 / 2) (hH : ‖H‖ ≤ h)
    (hcomp : ∀ᵐ t : ℝ, ‖R t‖ ^ 2 + ‖Z t‖ ^ 2 ≤ ‖U t‖ ^ 2)
    (hen : ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ‖U t‖ ^ 2 ≤ a ^ 2 + 2 * μ * firstEnergy U t +
        ∫ s in Ioc (0 : ℝ) t, 4 * ‖R s‖ * ‖Z s‖ + 2 * ‖H s‖ * ‖U s‖) :
    firstEnergy U 1 ≤ 64 * (a + h) ^ 2 := by
  apply unit_energy_bound
  filter_upwards [hen] with t ht ht1
  have hnn : 0 ≤ firstEnergy U t := integral_nonneg fun _ => sq_nonneg _
  have hin : IntegrableOn (fun s => 3 * ‖U s‖ ^ 2 + ‖H s‖ ^ 2) (Ioc (0 : ℝ) t) :=
    (((signal_integrable_sq U).const_mul 3).add (signal_integrable_sq H)).integrableOn
  have hb : (∫ s in Ioc (0 : ℝ) t, 4 * ‖R s‖ * ‖Z s‖ + 2 * ‖H s‖ * ‖U s‖) ≤
      ∫ s in Ioc (0 : ℝ) t, 3 * ‖U s‖ ^ 2 + ‖H s‖ ^ 2 := by
    apply integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hin
    filter_upwards [ae_restrict_of_ae hcomp] with x hx
    linarith only [hx, sq_nonneg (‖R x‖ - ‖Z x‖), sq_nonneg (‖H x‖ - ‖U x‖)]
  rw [integral_add ((signal_integrable_sq U).const_mul 3).integrableOn
    (signal_integrable_sq H).integrableOn, integral_const_mul] at hb
  have hh2 : firstEnergy H t ≤ h ^ 2 := by
    have h0 := pow_le_pow_left₀ (norm_nonneg _) hH 2
    rw [signal_norm_sq] at h0
    exact (setIntegral_le_integral (signal_integrable_sq H) (ae_of_all _ fun _ => sq_nonneg _)).trans h0
  unfold firstEnergy at *
  linarith only [ht ht1, hb, hh2, mul_le_mul_of_nonneg_right hμ hnn, mul_nonneg ha hh]

section Hilbert
variable [InnerProductSpace ℂ E] [CompleteSpace E] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
lemma cutoff_forcing_sq (U H G : TimeSignal E) {Y : ℝ} (hH : ‖H‖ ≤ Y)
    (hshort : firstEnergy U 1 ≤ 64 * Y ^ 2)
    (hg : ∀ᵐ t : ℝ, ‖G t‖ ≤ ‖H t‖ + (Ioc (0 : ℝ) 1).indicator (fun r => ‖U r‖) t) :
    ‖G‖ ^ 2 ≤ 130 * Y ^ 2 := by
  have hb : ‖G‖ ^ 2 ≤ ∫ t : ℝ, 2 * ‖H t‖ ^ 2 + 2 * earlySq U t := by
    rw [signal_norm_sq]
    apply integral_mono_ae (signal_integrable_sq G)
      (((signal_integrable_sq H).const_mul 2).add ((early_integrable U).const_mul 2))
    filter_upwards [hg] with t ht
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
    by_cases hs : t ∈ Ioc (0 : ℝ) 1
    · simp only [Pi.add_apply, earlySq, indicator_of_mem hs] at hsq ⊢
      linarith only [hsq, sq_nonneg (‖H t‖ - ‖U t‖)]
    · simp only [Pi.add_apply, earlySq, indicator_of_notMem hs] at hsq ⊢
      linarith only [hsq, sq_nonneg (‖H t‖)]
  rw [integral_add ((signal_integrable_sq H).const_mul 2) ((early_integrable U).const_mul 2),
    integral_const_mul, integral_const_mul, early_integral, ← signal_norm_sq] at hb
  linarith only [hb, pow_le_pow_left₀ (norm_nonneg _) hH 2, hshort]

lemma restore_initial_segment (U G : TimeSignal E) (v w : TimeSignal F)
    {Y M : ℝ} (hY : 0 ≤ Y) (hM : 1 ≤ M)
    (hshort : firstEnergy U 1 ≤ 64 * Y ^ 2) (hG : ‖G‖ ^ 2 ≤ 130 * Y ^ 2)
    (htime : ∀ᵐ t : ℝ, ‖v t‖ ^ 2 ≤ ‖w t‖ ^ 2 + earlySq U t)
    (hfreq : ∀ᵐ ξ : ℝ, ‖(𝓕 w) ξ‖ ≤ M * ‖(𝓕 G) ξ‖) :
    ‖v‖ ≤ 14 * M * Y := by
  have he : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 + firstEnergy U 1 := by
    rw [signal_norm_sq, signal_norm_sq, ← early_integral,
      ← integral_add (signal_integrable_sq w) (early_integrable U)]
    exact integral_mono_ae (signal_integrable_sq v) ((signal_integrable_sq w).add (early_integrable U)) htime
  have hm := pow_le_pow_left₀ (norm_nonneg _) (time_plancherel_bound G w hfreq) 2
  rw [mul_pow] at hm
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hsq : ‖v‖ ^ 2 ≤ (14 * M * Y) ^ 2 := by
    linarith only [he, hm, mul_le_mul_of_nonneg_left hG (sq_nonneg M), hshort,
      mul_le_mul_of_nonneg_right hM2 (sq_nonneg Y), sq_nonneg Y]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Two resolvent multipliers suffice for the forced H¹ route. The time
identities express the cutoff and the energy test before Plancherel. -/
theorem forced_time_estimates
    (U H G W : TimeSignal E) (R Z Wr Wz : TimeSignal F)
    {a h μ M N : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hμ : μ ≤ 1 / 2)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : ‖H‖ ≤ h)
    (hcomp : ∀ᵐ t : ℝ, ‖R t‖ ^ 2 + ‖Z t‖ ^ 2 ≤ ‖U t‖ ^ 2)
    (hen : ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ‖U t‖ ^ 2 ≤ a ^ 2 + 2 * μ * firstEnergy U t +
        ∫ s in Ioc (0 : ℝ) t, 4 * ‖R s‖ * ‖Z s‖ + 2 * ‖H s‖ * ‖U s‖)
    (hg : ∀ᵐ t : ℝ, ‖G t‖ ≤ ‖H t‖ + (Ioc (0 : ℝ) 1).indicator (fun r => ‖U r‖) t)
    (hout : ∀ᵐ t : ℝ, t ∉ Ioc (0 : ℝ) 1 → W t = U t ∧ Wr t = R t ∧ Wz t = Z t)
    (hfreq : ∀ᵐ ξ : ℝ, ‖(𝓕 W) ξ‖ ≤ M * ‖(𝓕 G) ξ‖ ∧
      ‖(𝓕 Wr) ξ‖ + ‖(𝓕 Wz) ξ‖ ≤ N * ‖(𝓕 G) ξ‖) :
    ‖R‖ + ‖Z‖ ≤ 28 * N * (a + h) ∧ ‖U‖ ≤ 14 * M * (a + h) := by
  have hshort := short_forced U H R Z ha hh hμ hH hcomp hen
  have hG := cutoff_forcing_sq U H G (hH.trans (le_add_of_nonneg_left ha)) hshort hg
  have hY := add_nonneg ha hh
  have htime : ∀ᵐ t : ℝ,
      (‖R t‖ ^ 2 ≤ ‖Wr t‖ ^ 2 + earlySq U t) ∧
      (‖Z t‖ ^ 2 ≤ ‖Wz t‖ ^ 2 + earlySq U t) ∧
        ‖U t‖ ^ 2 ≤ ‖W t‖ ^ 2 + earlySq U t := by
    filter_upwards [hcomp, hout] with t ht he
    by_cases hs : t ∈ Ioc (0 : ℝ) 1
    · simp only [earlySq, indicator_of_mem hs]
      exact ⟨((le_add_of_nonneg_right (sq_nonneg _)).trans ht).trans
        (le_add_of_nonneg_left (sq_nonneg _)), ((le_add_of_nonneg_left (sq_nonneg _)).trans ht).trans
        (le_add_of_nonneg_left (sq_nonneg _)), le_add_of_nonneg_left (sq_nonneg _)⟩
    · obtain ⟨h₁, h₂, h₃⟩ := he hs
      simp [h₁, h₂, h₃, earlySq, hs]
  have hr := restore_initial_segment U G R Wr hY hN hshort hG (htime.mono fun _ h => h.1)
    (hfreq.mono fun _ h => (le_add_of_nonneg_right (norm_nonneg _)).trans h.2)
  have hz := restore_initial_segment U G Z Wz hY hN hshort hG (htime.mono fun _ h => h.2.1)
    (hfreq.mono fun _ h => (le_add_of_nonneg_left (norm_nonneg _)).trans h.2)
  exact ⟨by linarith only [hr,hz], restore_initial_segment U G U W hY hM hshort hG
    (htime.mono fun _ h => h.2.2) (hfreq.mono fun _ h => h.1)⟩

end Hilbert

end PipePoiseuille
