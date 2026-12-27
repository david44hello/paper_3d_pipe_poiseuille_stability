-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PipePoiseuille.Proofs.FourierEnergy
public import PipePoiseuille.Defs.Dynamics

/-!
# Damped Stokes subtraction for Proposition 4.1

Commutation with the axial derivative gives a single spectral expansion
for the two graph norms. The extra unit damping absorbs the exponential
time weight even when the viscosity tends to zero.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem stokes_heat_integral (S : TimeSignal E) {ν μ K a : ℝ}
    (hν : 0 < ν) (hμ : μ ≤ 1 / 2) (hK : 1 ≤ K) (ha : 0 ≤ a)
    (h : DampedGraph ν μ K a (fun t => ‖S t‖)) : ‖S‖ ≤ K ^ 2 * a := by
  obtain ⟨d,b,A,A₀,hd,hb,hA₀,hini,hrep⟩ := h
  have hK0 := zero_le_one.trans hK
  have hmaj : ∀ᵐ t : ℝ, ‖S t‖ ^ 2 ≤
      (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t) * (K ^ 2 * a) ^ 2) t := by
    filter_upwards [hrep] with t ht
    rcases le_or_gt t 0 with ht0|ht0
    · simp [Set.indicator, not_lt.mpr ht0, ht.1 ht0]
    simp only [Set.indicator, mem_Ioi, ht0, ite_true]
    obtain ⟨hs, hAt⟩ := ht.2 ht0
    have hg : A t ^ 2 ≤ Real.exp (-t) * A₀ ^ 2 := by
      refine hasSum_le (fun i => ?_) hAt (hb.mul_left _)
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      have hi := mul_nonneg (mul_nonneg hν.le (hd i).le) ht0.le
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by linarith only [hi, mul_le_mul_of_nonneg_right hμ ht0.le])) (sq_nonneg _)
    calc
      _ ≤ (K * A t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
      _ = K ^ 2 * A t ^ 2 := mul_pow _ _ _
      _ ≤ K ^ 2 * (Real.exp (-t) * (K * a) ^ 2) :=
        mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA₀ hini 2) (Real.exp_pos _).le)) (sq_nonneg _)
      _ = _ := by ring
  have hin : Integrable ((Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t) * (K ^ 2 * a) ^ 2)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_neg_Ioi 0).mul_const _)
  have hfin := integral_mono_ae (signal_integrable_sq S) hin hmaj
  rw [← signal_norm_sq S, integral_indicator measurableSet_Ioi, integral_mul_const,
    integral_exp_neg_Ioi_zero, one_mul] at hfin
  exact (Real.le_sqrt_of_sq_le hfin).trans_eq (Real.sqrt_sq (by positivity))

omit [InnerProductSpace ℂ E] in
/-- Apply the source identity after cancelling the Stokes term.
The multiplication bound includes the profile and the axial derivative. -/
lemma heat_source (G H U B Z : TimeSignal E) {K a h : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hs : ‖Z‖ ≤ K ^ 2 * a) (hh0 : ‖H‖ ≤ h) (hu : ‖U‖ ≤ K ^ 2 * a)
    (hb : ‖B‖ ≤ K * (‖U‖ + ‖Z‖)) (he : G = H + U - B) :
    ‖G‖ ≤ 4 * K ^ 3 * (a + h) := by
  rw [he]
  have hk0 := zero_le_one.trans hK
  have h1 : K ^ 2 * a ≤ K ^ 3 * a := by gcongr; norm_num
  have h2 : h ≤ K ^ 3 * h := le_mul_of_one_le_left hh (one_le_pow₀ hK)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (add_le_add hu hs) hk0)
  linarith only [norm_sub_le (H + U) B, norm_add_le H U, hb', hu, hs, hh0,
    h1, h2, hh, mul_nonneg (pow_nonneg hk0 3) ha]

end PipePoiseuille
