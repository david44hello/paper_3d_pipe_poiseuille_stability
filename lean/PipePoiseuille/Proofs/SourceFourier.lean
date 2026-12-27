-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StateSpace
public import PipePoiseuille.Proofs.WeightedTime
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Fourier transform of a strong trajectory with a source

The equation at one parameter is a linear relation between square-integrable
signals. Testing its transform against smooth functions of the frequency
moves the time derivative onto the test. No decay at infinity is assumed.
The initial value is zero. The derivative may be missing at countably
many times, where the source or a cutoff changes.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff SchwartzMap

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

lemma signal_pairing (u : TimeSignal E) (φ : 𝓢(ℝ,ℂ)) : ∫ ξ, φ ξ • (𝓕 u) ξ = ∫ t, (𝓕 φ) t • u t := by
  have h : Lp.toTemperedDistribution (𝓕 u) φ = Lp.toTemperedDistribution u (𝓕 φ) := by
    rw [← Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_apply]
  rwa [Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply] at h

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
lemma schwartz_product [NormedSpace ℂ E] (u : TimeSignal E) (φ : 𝓢(ℝ,ℂ)) : Integrable (fun t => φ t • u t) :=
  memLp_one_iff_integrable.mp ((φ.memLp 2 volume).smul (Lp.memLp u))

/-- An integrable function on the half-line with an integrable derivative
off a countable set and initial value zero has total variation integral zero. -/
lemma half_line_zero {k k' : ℝ → X} {S : Set ℝ} (hS : S.Countable) (hc : ContinuousOn k (Ici 0)) (h₀ : k 0 = 0)
    (hd : ∀ t, 0 < t → t ∉ S → HasDerivAt k (k' t) t) (hi : IntegrableOn k' (Ioi 0)) (hk : IntegrableOn k (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), k' t = 0 := by
  have hl := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have he : ∀ᶠ R in atTop, (∫ t in (0 : ℝ)..id R, k' t) = k R := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
    have hR' : (0 : ℝ) ≤ R := hR
    rw [id_eq,integral_eq_of_hasDerivAt_off_countable_of_le k k' hR' hS (hc.mono Icc_subset_Ici_self)
      (fun x hx => hd x hx.1.1 hx.2) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR').mpr (hi.mono_set Ioc_subset_Ioi_self)),h₀,sub_zero]
  refine IntegrableAtFilter.eq_zero_of_tendsto ⟨Ioi 0,Ioi_mem_atTop 0,hk⟩ (fun s hs => ?_) (hl.congr' he)
  obtain ⟨b,hb⟩ := mem_atTop_sets.mp hs
  rw [← top_le_iff,← Real.volume_Ici (a := b)]
  exact measure_mono hb

/-- Transform a linear relation between a trajectory, its derivative and a source. -/
theorem source_fourier (A B : E →L[ℂ] X) {V : ℝ → E} {G W : TimeSignal E} {S : Set ℝ} (hS : S.Countable)
    (hc : ContinuousOn V (Ici 0)) (h₀ : V 0 = 0) (hd : ∀ t, 0 < t → t ∉ S → DifferentiableAt ℝ V t)
    (h : ∀ᵐ t : ℝ, (t ≤ 0 → W t = 0 ∧ G t = 0) ∧ (0 < t → W t = V t ∧ B (V t) = A (G t - deriv V t))) :
    ∀ᵐ ξ : ℝ, B ((𝓕 W) ξ) = A ((𝓕 G) ξ - (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (𝓕 W) ξ) := by
  let c : ℝ → ℂ := fun ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  have hcs : ContDiff ℝ ∞ c :=
    (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun ξ : ℝ => 2 * Real.pi * ξ)).mul contDiff_const
  have hW : LocallyIntegrable (fun ξ => (𝓕 W) ξ) := (Lp.memLp (𝓕 W)).locallyIntegrable (by norm_num)
  have hG : LocallyIntegrable (fun ξ => (𝓕 G) ξ) := (Lp.memLp (𝓕 G)).locallyIntegrable (by norm_num)
  have hBW : LocallyIntegrable (fun ξ => B ((𝓕 W) ξ)) := (B.comp_memLp' (Lp.memLp (𝓕 W))).locallyIntegrable (by norm_num)
  have hAW : LocallyIntegrable (fun ξ => A ((𝓕 W) ξ)) := (A.comp_memLp' (Lp.memLp (𝓕 W))).locallyIntegrable (by norm_num)
  have hAG : LocallyIntegrable (fun ξ => A ((𝓕 G) ξ)) := (A.comp_memLp' (Lp.memLp (𝓕 G))).locallyIntegrable (by norm_num)
  have hcW : LocallyIntegrable (fun ξ => c ξ • A ((𝓕 W) ξ)) := by
    rw [← locallyIntegrableOn_univ] at hAW ⊢
    exact hAW.continuousOn_smul isClosed_univ.isLocallyClosed hcs.continuous.continuousOn
  have key : ∀ᵐ ξ : ℝ, B ((𝓕 W) ξ) - A ((𝓕 G) ξ) + c ξ • A ((𝓕 W) ξ) = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hBW.sub hAG).add hcW)
    intro g hg hs
    have hgc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    have hsc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
    let φ : 𝓢(ℝ,ℂ) := hsc.toSchwartzMap hgc
    let χ : 𝓢(ℝ,ℂ) := (hsc.mul_left (f := c)).toSchwartzMap (hcs.mul hgc)
    have hφ (ξ : ℝ) : φ ξ = (g ξ : ℂ) := rfl
    have hχ (ξ : ℝ) : χ ξ = c ξ * φ ξ := rfl
    have hΦ : ((𝓕 φ : 𝓢(ℝ,ℂ)) : ℝ → ℂ) = 𝓕 (φ : ℝ → ℂ) := SchwartzMap.fourier_coe φ
    have hΧ : ((𝓕 χ : 𝓢(ℝ,ℂ)) : ℝ → ℂ) = 𝓕 (χ : ℝ → ℂ) := SchwartzMap.fourier_coe χ
    have hder (t : ℝ) : HasDerivAt ((𝓕 φ : 𝓢(ℝ,ℂ)) : ℝ → ℂ) (-((𝓕 χ : 𝓢(ℝ,ℂ)) t)) t := by
      have hx : Integrable (fun x : ℝ => x • φ x) := by
        have hh : Integrable (fun x : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (-Complex.I) * χ x) := χ.integrable.const_mul _
        refine hh.congr (ae_of_all _ fun x => ?_)
        dsimp only
        have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        rw [hχ,Complex.real_smul]
        unfold c
        rw [Complex.ofReal_mul (2 * Real.pi) x]
        field_simp
        linear_combination (-(x : ℂ) * φ x) * Complex.I_sq
      have hh := Real.hasDerivAt_fourier φ.integrable hx t
      rw [hΦ,hΧ]
      refine hh.congr_deriv ?_
      rw [Real.fourier_eq,Real.fourier_eq,← integral_neg]
      congr 1
      funext x
      rw [← smul_neg,hχ]
      congr 1
      unfold c
      rw [smul_eq_mul]
      push_cast
      ring
    have p₁ := signal_pairing W φ
    have p₂ := signal_pairing G φ
    have p₃ := signal_pairing W χ
    have i₁ := schwartz_product (𝓕 W) φ
    have i₂ := schwartz_product (𝓕 G) φ
    have i₃ := schwartz_product (𝓕 W) χ
    have j₁ := schwartz_product W (𝓕 φ)
    have j₂ := schwartz_product G (𝓕 φ)
    have j₃ := schwartz_product W (𝓕 χ)
    have e₁ : ∫ ξ, g ξ • (B ((𝓕 W) ξ) - A ((𝓕 G) ξ) + c ξ • A ((𝓕 W) ξ)) =
        B (∫ ξ, φ ξ • (𝓕 W) ξ) - A (∫ ξ, φ ξ • (𝓕 G) ξ) + A (∫ ξ, χ ξ • (𝓕 W) ξ) := by
      have hs' : Integrable (fun ξ => B (φ ξ • (𝓕 W) ξ) - A (φ ξ • (𝓕 G) ξ)) := (B.integrable_comp i₁).sub (A.integrable_comp i₂)
      rw [← B.integral_comp_comm i₁,← A.integral_comp_comm i₂,← A.integral_comp_comm i₃,
        ← integral_sub (B.integrable_comp i₁) (A.integrable_comp i₂),← integral_add hs' (A.integrable_comp i₃)]
      congr 1
      funext ξ
      rw [map_smul,map_smul,map_smul,hχ,hφ,← Complex.coe_smul (g ξ)]
      module
    let k : ℝ → X := fun t => (𝓕 φ) t • A (V t)
    let k' : ℝ → X := fun t => (𝓕 φ) t • A (deriv V t) - (𝓕 χ) t • A (V t)
    have hsum : Integrable (fun t => (𝓕 φ) t • A (G t) - (𝓕 φ) t • B (W t) - (𝓕 χ) t • A (W t)) := by
      have hh := ((A.integrable_comp j₂).sub (B.integrable_comp j₁)).sub (A.integrable_comp j₃)
      refine hh.congr (ae_of_all _ fun t => ?_)
      simp only [Pi.sub_apply,map_smul]
    have hpos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), (𝓕 φ) t • A (G t) - (𝓕 φ) t • B (W t) - (𝓕 χ) t • A (W t) = k' t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h] with t ht hh
      obtain ⟨hw,he⟩ := hh.2 ht
      rw [hw,he,map_sub,smul_sub]
      unfold k'
      abel
    have hki : IntegrableOn k (Ioi 0) := by
      refine (A.integrable_comp j₁).integrableOn.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h] with t ht hh
      rw [map_smul,(hh.2 ht).1]
    have hz : ∫ t in Ioi (0 : ℝ), k' t = 0 := by
      refine half_line_zero (k := k) hS ?_ (by simp [k,h₀]) (fun t ht hs => ?_) (hsum.integrableOn.congr hpos) hki
      · exact (𝓕 φ).continuous.continuousOn.smul (A.continuous.comp_continuousOn hc)
      · have hv := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht hs).hasDerivAt
        refine ((hder t).smul hv).congr_deriv ?_
        unfold k'
        simp only [ContinuousLinearMap.coe_restrictScalars',Function.comp_apply]
        module
    have hall : ∫ t, ((𝓕 φ) t • A (G t) - (𝓕 φ) t • B (W t) - (𝓕 χ) t • A (W t)) = 0 := by
      rw [← hz,← integral_congr_ae hpos,← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [h] with t ht
      by_cases hp : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hp]
      · obtain ⟨hw,hg'⟩ := ht.1 (not_lt.mp hp)
        rw [indicator_of_notMem hp,hw,hg']
        simp
    have e₂ : ∫ t, ((𝓕 φ) t • A (G t) - (𝓕 φ) t • B (W t) - (𝓕 χ) t • A (W t)) =
        A (∫ t, (𝓕 φ) t • G t) - B (∫ t, (𝓕 φ) t • W t) - A (∫ t, (𝓕 χ) t • W t) := by
      have hs' : Integrable (fun t => A ((𝓕 φ : 𝓢(ℝ,ℂ)) t • G t) - B ((𝓕 φ : 𝓢(ℝ,ℂ)) t • W t)) := (A.integrable_comp j₂).sub (B.integrable_comp j₁)
      rw [← B.integral_comp_comm j₁,← A.integral_comp_comm j₂,← A.integral_comp_comm j₃,
        ← integral_sub (A.integrable_comp j₂) (B.integrable_comp j₁),← integral_sub hs' (A.integrable_comp j₃)]
      congr 1
      funext t
      simp only [map_smul]
    rw [e₂] at hall
    refine e₁.trans ?_
    rw [p₁,p₂,p₃,← neg_eq_zero,← hall]
    abel
  filter_upwards [key] with ξ hξ
  rw [map_sub,map_smul]
  rw [← sub_eq_zero,← hξ]
  abel

variable {Lz ν μ : ℝ}

/-- The transform of a strong forced pipe trajectory solves the resolvent
equation with the transformed source, for almost every frequency. -/
theorem equation_fourier {hL : 0 < Lz} (H : LinearInputs Lz hL) (hν : 0 < ν)
    (hk : ∀ v, IsResolventSol Lz ν ((-μ : ℝ) : ℂ) 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    {G W : TimeSignal (PipeVelocity Lz)} {V : ℝ → PipeVelocity Lz} {S : Set ℝ} (hS : S.Countable)
    (hc : ContinuousOn V (Ici 0)) (h₀ : V 0 = 0) (hd : ∀ t, 0 < t → t ∉ S → DifferentiableAt ℝ V t)
    (h : ∀ᵐ t : ℝ, (t ≤ 0 → W t = 0 ∧ G t = 0) ∧ (0 < t → W t = V t ∧
      ∃ f : Space3 → Space3C, (∀ᵐ x ∂pipeMeasure Lz, (G t - deriv V t) x = f x) ∧
        (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) ∧ SobolevResolvent Lz ν ((-μ : ℝ) : ℂ) f (V t))) :
    ∀ᵐ ξ : ℝ, ∃ v : Space3 → Space3C, (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz ((𝓕 G) ξ) x = 0) ∧
      IsResolventSol Lz ν (verticalLine μ ξ) ((𝓕 G) ξ) v ∧ ∀ᵐ x ∂pipeMeasure Lz, (𝓕 W) ξ x = v x := by
  obtain ⟨R,hR⟩ := inverse_on_pipe H hν hk
  have : IsClosed (meanFree Lz : Set (PipeVelocity Lz)) := meanFree_closed Lz
  let Q := (meanFree Lz).mkQL
  have hQ (Y : PipeVelocity Lz) : Q Y = 0 ↔ Y ∈ meanFree Lz := Submodule.Quotient.mk_eq_zero _
  have hr : ∀ᵐ t : ℝ, (t ≤ 0 → W t = 0 ∧ G t = 0) ∧ (0 < t → W t = V t ∧
      (ContinuousLinearMap.id ℂ (PipeVelocity Lz)) (V t) = R (G t - deriv V t)) := by
    filter_upwards [h] with t ht
    refine ⟨ht.1,fun hp => ?_⟩
    obtain ⟨hw,f,hf,hm,hs⟩ := ht.2 hp
    refine ⟨hw,?_⟩
    obtain ⟨v,hv,he⟩ := hR _ f hf hm
    have hfm : MemLp f 2 (pipeMeasure Lz) := (Lp.memLp _).ae_eq hf
    obtain ⟨w,hw',hz⟩ := shifted_representative H hν hfm hm hs
    have hu : ∀ᵐ x ∂pipeMeasure Lz, w x - v x = 0 := by
      have hh := hw'.sub hL hv
      rw [sub_self] at hh
      exact hk _ hh
    apply Lp.ext
    filter_upwards [he,hz,hu] with x h₁ h₂ h₃
    change V t x = R (G t - deriv V t) x
    rw [h₁,h₂,sub_eq_zero.mp h₃]
  have hq : ∀ᵐ t : ℝ, (t ≤ 0 → W t = 0 ∧ G t = 0) ∧ (0 < t → W t = V t ∧
      (0 : PipeVelocity Lz →L[ℂ] (PipeVelocity Lz ⧸ meanFree Lz)) (V t) = Q (G t - deriv V t)) := by
    filter_upwards [h] with t ht
    refine ⟨ht.1,fun hp => ?_⟩
    obtain ⟨hw,f,hf,hm,_⟩ := ht.2 hp
    exact ⟨hw,((hQ _).mpr ((meanFree_iff hL hf).mpr hm)).symm⟩
  filter_upwards [source_fourier R (ContinuousLinearMap.id ℂ (PipeVelocity Lz)) hS hc h₀ hd hr,
    source_fourier Q 0 hS hc h₀ hd hq] with ξ e₁ e₂
  let a : ℂ := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  let Y : PipeVelocity Lz := (𝓕 G) ξ - a • (𝓕 W) ξ
  have hY : Y ∈ meanFree Lz := (hQ Y).mp e₂.symm
  obtain ⟨v,hv,he⟩ := hR Y Y (ae_of_all _ fun _ => rfl) ((meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp hY)
  have hWv : ∀ᵐ x ∂pipeMeasure Lz, (𝓕 W) ξ x = v x := by
    have e₃ : (𝓕 W) ξ = R Y := e₁
    rw [e₃]
    exact he
  have hWm : (𝓕 W) ξ ∈ meanFree Lz := (meanFree_iff hL hWv).mpr hv.2.1.2
  have hGm : (𝓕 G) ξ ∈ meanFree Lz := by
    have hh := (meanFree Lz).add_mem hY ((meanFree Lz).smul_mem a hWm)
    have e : (𝓕 G) ξ = Y + a • (𝓕 W) ξ := (sub_add_cancel _ _).symm
    rw [e]
    exact hh
  refine ⟨v,(meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp hGm,?_,hWv⟩
  have hs := (hv.sobolev.shift (verticalLine μ ξ)).represented hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 (ae_of_all _ fun _ => rfl)
  apply hs.forcing_ae
  filter_upwards [hWv,Lp.coeFn_sub ((𝓕 G) ξ) (a • (𝓕 W) ξ),Lp.coeFn_smul a ((𝓕 W) ξ)] with x h₁ h₂ h₃
  have ha : verticalLine μ ξ - ((-μ : ℝ) : ℂ) = a := by unfold verticalLine a; ring
  rw [Pi.add_apply,Pi.smul_apply,ha]
  change ((𝓕 G) ξ - a • (𝓕 W) ξ) x + a • v x = _
  rw [h₂,Pi.sub_apply,h₃,Pi.smul_apply,h₁,sub_add_cancel]

end PipePoiseuille
