-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Theorem11
public import PipePoiseuille.Proofs.PositiveParameter
public import PipePoiseuille.Proofs.ResolventMix

/-!
# Appendix E.1. The pure axial resolvent on the pipe

Project the smooth approximants onto the axial coordinate, sum the two
output estimates by Parseval and pass to the limit at fixed spectral
parameter. The norm of the fixed inverse drops out of the estimate.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace ViscousSum

open MeasureTheory Set Filter Topology

variable {Lz ν K : ℝ} {s : ℂ} {f u : Space3 → Space3C}

private def keepZ : Space3C →L[ℝ] Space3C :=
  ((projC 2).smulRight (unitC 2)).restrictScalars ℝ

private lemma keepZ_apply (v : Space3C) : keepZ v = mkSpace3C 0 0 (v 2) := by
  change v 2 • unitC 2 = _
  ext i
  fin_cases i <;> simp [unitC, mkSpace3C]

private lemma keepZ_l2_le (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (keepZ ∘ f) ≤ normL2Pipe Lz f := by
  apply ENNReal.toReal_mono hf.ne
  apply eLpNorm_mono_ae (keepZ.comp_memLp' hf).aestronglyMeasurable
  filter_upwards with x
  change ‖f x 2 • unitC 2‖ ≤ ‖f x‖
  simpa [unitC, norm_smul] using PiLp.norm_apply_le (f x) 2

private lemma keepZ_weak {i : Fin 3} (h : HasWeakDerivPipe Lz i f u) :
    HasWeakDerivPipe Lz i (keepZ ∘ f) (keepZ ∘ u) := by
  refine ⟨keepZ.comp_memLp' h.1, keepZ.comp_memLp' h.2.1, fun χ hχ => ?_⟩
  have h₁ := keepZ.integral_comp_comm (test_integrable h.1 (test_partial_continuous hχ.1.1 i))
  have h₂ := keepZ.integral_comp_comm (test_integrable h.2.1 hχ.1.1.continuous)
  have h₃ := congrArg keepZ (h.2.2 χ hχ)
  rw [map_neg] at h₃
  simp only [map_smul] at h₁ h₂
  exact (h₁.trans h₃).trans (congrArg Neg.neg h₂.symm)

private lemma keepZ_h1_le (hL : 0 < Lz) (hf : InH1Pipe Lz f) :
    normH1Pipe Lz (keepZ ∘ f) ≤ normH1Pipe Lz f := by
  have hp : InH1Pipe Lz (keepZ ∘ f) :=
    ⟨keepZ.comp_memLp' hf.1, fun i => ⟨_, keepZ_weak (hf.weak i)⟩⟩
  unfold normH1Pipe normGradL2Pipe
  refine Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ ENNReal.toReal_nonneg (keepZ_l2_le hf.1) 2)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 2))
  apply Finset.sum_le_sum
  intro i _
  rw [norm_congr (weak_unique hL (hp.weak i) (keepZ_weak (hf.weak i)))]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (keepZ_l2_le (hf.weak i).2.1) 2

private lemma keepZ_mean (hf : MemLp f 2 (pipeMeasure Lz))
    (hm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) :
    ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (keepZ ∘ f) x = 0 := by
  filter_upwards [hm, pipe_slice_ae hf] with x hx hi
  have he := congrArg keepZ hx
  unfold axialMeanC at he ⊢
  rw [map_smul, map_zero, ← keepZ.integral_comp_comm hi] at he
  exact he

/-- Pure axial, mean-zero smooth periodic approximants in the full pipe H¹ norm. -/
theorem smooth_dense_axial (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hf : InH1Pipe Lz f)
    (hm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0)
    (ha : ∀ᵐ x ∂pipeMeasure Lz, f x 0 = 0 ∧ f x 1 = 0) :
    ∃ F : ℕ → Space3 → Space3C,
      (∀ j, IsSmoothPeriodicPipe Lz (F j) ∧
        (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (F j) x = 0) ∧
        ∀ x, F j x 0 = 0 ∧ F j x 1 = 0) ∧
      Tendsto (fun j => normH1Pipe Lz (F j - f)) atTop (𝓝 0) := by
  obtain ⟨G, hG, _, hlim, _⟩ := HL.smooth_dense f hf.1 hm
  have hg (j) := (hG j).1.h1 hL
  refine ⟨fun j => keepZ ∘ G j, fun j => ⟨⟨keepZ.contDiff.comp (hG j).1.1,
    fun x => congrArg keepZ ((hG j).1.2 x)⟩, keepZ_mean (hg j).1 (hG j).2, ?_⟩, ?_⟩
  · intro x
    simp [keepZ_apply, mkSpace3C]
  · refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun j => ?_) (hlim hf)
    have he : ∀ᵐ x ∂pipeMeasure Lz, (keepZ ∘ G j - f) x = (keepZ ∘ (G j - f)) x := by
      filter_upwards [ha] with x hx
      have hz : keepZ (f x) = f x := by
        ext i
        fin_cases i <;> simp [keepZ_apply, mkSpace3C, hx.1, hx.2]
      simp only [Function.comp_apply, Pi.sub_apply, map_sub, hz]
    rw [normH1_congr he]
    exact keepZ_h1_le hL ((hg j).sub hf)

/-- The radial moment has coefficient r times the radial velocity coefficient.
The reflected extension of the latter agrees on the open radial interval. -/
lemma moment_norm (Lz : ℝ) (u : Space3 → Space3C) (n k : ℤ) :
    radL2Norm (fourierCoeffCyl Lz (WfieldC u) n k) =
      radL2Norm (fun r => (r : ℂ) * modeHatR Lz u n k r) := by
  unfold radL2Norm
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have he : fourierCoeffCyl Lz (WfieldC u) n k r =
      (r : ℂ) * fourierCoeffCyl Lz (compR_C u) n k r := by
    unfold fourierCoeffCyl
    simp_rw [radial_moment_identity, rad_cyl hr.1.le, mul_assoc, integral_const_mul]
    rw [mul_smul_comm]
  simp only [he, modeHatR, hat_value _ hr]

private lemma sum_component (hL : 0 < Lz) (hK : 0 ≤ K) (hf : InH1Pipe Lz f)
    {φ : Space3 → ℂ} (hφ : MemLp φ 2 (pipeMeasure Lz))
    (hz : ∀ n, ∀ᵐ x ∂pipeMeasure Lz, modeAvg Lz φ n 0 x = 0)
    (hb : ∀ n k : ℤ, k ≠ 0 →
      radL2Norm (fourierCoeffCyl Lz φ n k) ≤ K * modeNormH1 Lz f n k) :
    normL2Pipe Lz φ ≤ K * normH1Pipe Lz f := by
  apply le_of_sq_le_sq _ (mul_nonneg hK (Real.sqrt_nonneg _))
  rw [mul_pow]
  refine hasSum_le (fun p => ?_) (modeAvg_hasSum hL hφ) ((mode_h1_sum hL hf).mul_left (K ^ 2))
  obtain ⟨n, k⟩ := p
  dsimp only
  by_cases hk : k = 0
  · subst k
    have he : normL2Pipe Lz (modeAvg Lz φ n 0) = 0 := by
      rw [norm_congr (v := (0 : Space3 → ℂ)) (hz n)]
      simp [normL2Pipe, normLpPipe]
    rw [he, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · rw [modeAvg_norm_sq hL hφ, mul_left_comm (K ^ 2), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb n k hk) 2)
      (by positivity)

/-- Summation of the two nonzero axial frequency bounds. Zero axial mean of
the velocity removes the entire family with k = 0. -/
theorem sum_modes (hL : 0 < Lz) (hK : 0 ≤ K) (hf : InH1Pipe Lz f)
    (hu : MemLp u 2 (pipeMeasure Lz)) (hm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz u x = 0)
    (hb : ∀ n k : ℤ, k ≠ 0 →
      radL2Norm (fun r => (r : ℂ) * modeHatR Lz u n k r) +
      radL2Norm (modeHatZ Lz u n k) ≤ K * modeNormH1 Lz f n k) :
    normL2Pipe Lz (WfieldC u) + normL2Pipe Lz (compZ_C u) ≤ 2 * K * normH1Pipe Lz f := by
  obtain ⟨_, hZ, hW⟩ := cylindrical_mem hu
  rw [mul_assoc, two_mul]
  refine add_le_add (sum_component hL hK hf hW ?_ ?_) (sum_component hL hK hf hZ ?_ ?_)
  · intro n
    filter_upwards [mean_mode hL hu hm n, vecAvg_polar hu n 0] with x hx hp
    rw [field_radius, radial_multiplier Lz radius_probe, ← hp.1]
    simp [WfieldC, hx]
  · intro n k hk
    rw [moment_norm]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hb n k hk)
  · intro n
    filter_upwards [mean_mode hL hu hm n] with x hx
    rw [← vecAvg_axial, hx]
    rfl
  · intro n k hk
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hb n k hk)

private lemma output_limit {V : ℕ → Space3 → Space3C}
    (hV : ∀ j, MemLp (V j) 2 (pipeMeasure Lz)) (hu : MemLp u 2 (pipeMeasure Lz))
    (hlim : Tendsto (fun j => normL2Pipe Lz (V j - u)) atTop (𝓝 0)) :
    Tendsto (fun j => normL2Pipe Lz (WfieldC (V j)) + normL2Pipe Lz (compZ_C (V j))) atTop
      (𝓝 (normL2Pipe Lz (WfieldC u) + normL2Pipe Lz (compZ_C u))) := by
  have part (A : (Space3 → Space3C) → Space3 → ℂ)
      (hm : ∀ v, MemLp v 2 (pipeMeasure Lz) → MemLp (A v) 2 (pipeMeasure Lz))
      (hb : ∀ v, ∀ᵐ x ∂pipeMeasure Lz, ‖A v x - A u x‖ ≤ ‖(v - u) x‖) :
      Tendsto (fun j => normL2Pipe Lz (A (V j))) atTop (𝓝 (normL2Pipe Lz (A u))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim
    have hv := hm _ (hV j)
    have hw := hm _ hu
    have h := abs_norm_sub_norm_le (hv.toLp _) (hw.toLp _)
    rw [← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at h
    exact h.trans (ENNReal.toReal_mono ((hV j).sub hu).ne
      (eLpNorm_mono_ae (hv.sub hw).aestronglyMeasurable (hb (V j))))
  refine (part WfieldC (fun _ h => (cylindrical_mem h).2.2) ?_).add
    (part compZ_C (fun _ h => (cylindrical_mem h).2.1) ?_)
  · intro v
    filter_upwards [rad_unit (Lz := Lz)] with x hx
    have he : WfieldC v x - WfieldC u x = WfieldC (v - u) x := by
      simp only [WfieldC, Pi.sub_apply, PiLp.sub_apply]
      ring
    rw [he, radial_moment_identity, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) hx.2.le).trans ?_
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (cylindrical_sq (v - u) x))
  · exact fun v => ae_of_all _ fun x => PiLp.norm_apply_le ((v - u) x) 2

/-- Appendix E.1. A uniform smooth modal bound gives a physical resolvent
estimate for every mean-zero H¹ force with vanishing horizontal components. -/
theorem resolvent (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hCWZ : CWZ2023Inputs)
    (hν : 0 < ν) (hsmall : ν ≤ nu0Of hCWZ Lz) (hs : s.re = -(c0Const * ν)) (hK : 0 ≤ K)
    (hmode : ∀ f u : Space3 → Space3C, IsSmoothPeriodicPipe Lz f →
      (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      (∀ x, f x 0 = 0 ∧ f x 1 = 0) → IsResolventSol Lz ν s f u →
      ∀ n k : ℤ, k ≠ 0 →
        radL2Norm (fun r => (r : ℂ) * modeHatR Lz u n k r) +
        radL2Norm (modeHatZ Lz u n k) ≤ K * modeNormH1 Lz f n k)
    (hf : InH1Pipe Lz f) (hm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0)
    (ha : ∀ᵐ x ∂pipeMeasure Lz, f x 0 = 0 ∧ f x 1 = 0) (hu : IsResolventSol Lz ν s f u) :
    normL2Pipe Lz (WfieldC u) + normL2Pipe Lz (compZ_C u) ≤ 2 * K * normH1Pipe Lz f := by
  have hμ := (nu0_properties hCWZ hL HL hν hsmall (le_abs_self (2 * Real.pi / Lz))).2.2.2.1
  have hker := lemma_3_4_spectral_margin hCWZ hL HL hν hsmall s
    (by linarith only [hs, hμ, mul_pos (c0Const_pos_and_lt HL).1 hν])
  obtain ⟨B, _, hB⟩ := HL.fixed_bound hν s hker
  obtain ⟨F, hF, hlim⟩ := smooth_dense_axial hL HL hf hm ha
  have h₁ (j) := (hF j).1.h1 hL
  choose V hV using fun j => (hB _ (h₁ j).1 (hF j).2.1).1
  have hL2 : Tendsto (fun j => normL2Pipe Lz (F j - f)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun j => value_le_H1 Lz (F j - f)) hlim
  have hconv : Tendsto (fun j => normL2Pipe Lz (V j - u)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun j => B * normL2Pipe Lz (F j - f)) atTop (𝓝 0) := by
      simpa using hL2.const_mul B
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun j => ?_) hbound
    have hmean : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (F j - f) x = 0 := by
      filter_upwards [axial_mix (h₁ j).1 hf.1 1 (-1), (hF j).2.1, hm] with x hx hy hz
      simpa only [neg_smul, one_smul, ← sub_eq_add_neg, hy, hz, sub_zero] using hx
    exact (hB _ ((h₁ j).1.sub hf.1) hmean).2 _ ((hV j).sub hL hu)
  have hout := output_limit (fun j => (hV j).2.1.1.1) hu.2.1.1.1 hconv
  refine le_of_tendsto_of_tendsto hout ((h1_tendsto hL h₁ hf hlim).const_mul (2 * K))
    (Eventually.of_forall fun j => ?_)
  exact sum_modes hL hK (h₁ j) (hV j).2.1.1.1 (hV j).2.1.2
    (hmode _ _ (hF j).1 (hF j).2.1 (hF j).2.2 (hV j))

end ViscousSum
end PipePoiseuille
