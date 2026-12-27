-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.WeightedTime
public import PipePoiseuille.Proofs.IntegralFourier
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The derivative of a cutoff orbit on a vertical spectral line
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Integrate from zero, across the corner at one and out to infinity.
No derivative at time zero or time one is used. -/
private theorem split_FTC {H J : ℝ → F}
    (hc : ContinuousOn H (Ici 0)) (hl : Tendsto H atTop (𝓝 0))
    (hi : Integrable J) (hz : ∀ t, t ≤ 0 → J t = 0)
    (h₁ : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x • H x) (J t) t)
    (h₂ : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt H (J t) t) :
    (∫ t, J t) = 0 := by
  have hn : (∫ t in Iic (0 : ℝ), J t) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact hz
  have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuousOn_id.smul (hc.mono Icc_subset_Ici_self)) h₁ hi.intervalIntegrable
  have hB := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hc 1 zero_le_one).mono (Ici_subset_Ici.mpr zero_le_one)) h₂ hi.integrableOn hl
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn, hn,
    ← intervalIntegral.integral_interval_add_Ioi (b := 1) hi.integrableOn hi.integrableOn,
    hA, hB]
  simp

private def phase (ξ t : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I)

omit [CompleteSpace F] in
private lemma phase_weight (ξ μ t : ℝ) (y : F) :
    phase ξ t • Real.exp (μ*t) • y = lineWeight μ ξ t • y := by
  rw [← Complex.coe_smul,smul_smul,phase,Complex.ofReal_exp,← Complex.exp_add,lineWeight]
  congr 2
  unfold verticalLine
  push_cast
  ring

omit [CompleteSpace F] in
private lemma integrable_phase (ξ : ℝ) {f : ℝ → F} (hi : Integrable f) :
    Integrable (fun t => phase ξ t • f t) := by
  have hc : Continuous (phase ξ) := by unfold phase; fun_prop
  exact hi.bdd_smul 1 hc.aestronglyMeasurable (ae_of_all _ fun t => by simp [phase,Complex.norm_exp])

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → E} {μ q C ξ : ℝ}

omit [CompleteSpace E] [CompleteSpace F] in
private lemma weight_deriv (A B : E →L[ℂ] F) {t : ℝ} {D : E}
    (hd : HasDerivAt U D t)
    (he : A (verticalLine μ ξ • U t - D) + B (U t) = 0) :
    HasDerivAt (fun x => lineWeight μ ξ x • A (U x)) (lineWeight μ ξ t • B (U t)) t := by
  have hw : HasDerivAt (lineWeight μ ξ) (lineWeight μ ξ t * -verticalLine μ ξ) t := by
    simpa only [lineWeight, Complex.ofReal_one,mul_one] using!
      (((hasDerivAt_id' t).ofReal_comp.const_mul (-verticalLine μ ξ)).cexp)
  have hv : HasDerivAt (fun x => A (U x)) (A D) t :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  apply (hw.smul hv).congr_deriv
  rw [map_sub,map_smul] at he
  rw [mul_smul,neg_smul,← smul_add]
  rw [← sub_eq_add_neg,← neg_sub,eq_neg_of_add_eq_zero_left he,neg_neg]

/-- If A and B annihilate the graph of a resolvent, they annihilate
the pair of Fourier transforms from the unit cutoff. -/
theorem ramp_fourier (A B : E →L[ℂ] F) (hc : ContinuousOn U (Ici 0)) (hg : μ < q)
    (hb : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-q * t))
    (hd : ∀ t : ℝ, 0 < t → ∃ D, HasDerivAt U D t ∧
      A (verticalLine μ ξ • U t - D) + B (U t) = 0) :
    A (𝓕 (startSignal μ U) ξ) + B (𝓕 (rampSignal μ U) ξ) = 0 := by
  obtain ⟨⟨hi,_⟩,⟨hj,_⟩⟩ := weighted_signals hc hg hb
  rw [← fourier_map_time A hi, ← fourier_map_time B hj,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hi' := integrable_phase ξ (A.integrable_comp hi)
  have hj' := integrable_phase ξ (B.integrable_comp hj)
  let H := fun t => lineWeight μ ξ t • A (U t)
  have dH (t : ℝ) (ht : 0 < t) : HasDerivAt H (lineWeight μ ξ t • B (U t)) t := by
    obtain ⟨D,hD,he⟩ := hd t ht
    exact weight_deriv A B hD he
  erw [← integral_add hi' hj']
  apply split_FTC (H := H) _ _ (hi'.add hj')
  · intro t ht
    have ho : t ∉ Ioc (0 : ℝ) 1 := fun h => ht.not_gt h.1
    have ht' : t ∉ Ioi (0 : ℝ) := ht.not_gt
    simp [startSignal,rampSignal,ho,ht']
  · intro t ht
    apply ((hasDerivAt_id' t).smul (dH t ht.1)).congr_deriv
    have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
    simp only [Pi.add_apply,startSignal,rampSignal,indicator_of_mem hm,
      indicator_of_mem (mem_Ioi.mpr ht.1),min_eq_left ht.2.le,
      A.map_smul_of_tower,B.map_smul_of_tower,phase_weight,one_smul,H]
    rw [smul_comm (phase ξ t) t,phase_weight, add_comm]
  · intro t ht
    have h : 1 < t := ht
    have ho : t ∉ Ioc (0 : ℝ) 1 := fun v => h.not_ge v.2
    apply (dH t (zero_lt_one.trans h)).congr_deriv
    simp only [Pi.add_apply,startSignal,rampSignal,indicator_of_notMem ho,
      indicator_of_mem (mem_Ioi.mpr (zero_lt_one.trans h)),min_eq_right h.le,one_smul,
      map_zero,smul_zero,zero_add,B.map_smul_of_tower,phase_weight]
  · have hw : Continuous (lineWeight μ ξ) := by unfold lineWeight; fun_prop
    exact hw.continuousOn.smul (A.continuous.comp_continuousOn hc)
  · simpa [H,Function.comp_def] using (A.continuous.tendsto 0).comp (weighted_limit hg hb ξ)

end PipePoiseuille
