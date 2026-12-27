-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.SourceFourier
public import PipePoiseuille.Proofs.ProjectedResolvent
public import PipePoiseuille.Proofs.ForcedPairing

/-!
# The cutoff of a forced strong trajectory and its transform

The ramped velocity starts at zero and solves the forced equation with the
projected force and the velocity on the first unit of time as source. The
transform of this equation is derived from `equation_fourier`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff SchwartzMap

section Signals
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The transform of square-integrable signals commutes with bounded maps. -/
theorem fourier_map_signal (A : E →L[ℂ] F) (u : TimeSignal E) :
    ∀ᵐ ξ : ℝ, (𝓕 (A.compLp u)) ξ = A ((𝓕 u) ξ) := by
  have h₁ : LocallyIntegrable (fun ξ => (𝓕 (A.compLp u)) ξ) := (Lp.memLp _).locallyIntegrable (by norm_num)
  have h₂ : LocallyIntegrable (fun ξ => A ((𝓕 u) ξ)) := (A.comp_memLp' (Lp.memLp (𝓕 u))).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq h₁ h₂
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ : 𝓢(ℝ,ℂ) := hs'.toSchwartzMap hg'
  have hφ (ξ : ℝ) : φ ξ = (g ξ : ℂ) := rfl
  have p₁ := signal_pairing (A.compLp u) φ
  have p₂ := signal_pairing u φ
  have i₁ := schwartz_product (𝓕 u) φ
  have i₂ := schwartz_product u (𝓕 φ)
  calc
    _ = ∫ ξ, φ ξ • (𝓕 (A.compLp u)) ξ := by simp only [hφ,Complex.coe_smul]
    _ = ∫ t, A ((𝓕 φ : 𝓢(ℝ,ℂ)) t • u t) := by
      rw [p₁]
      apply integral_congr_ae
      filter_upwards [A.coeFn_compLp u] with t ht
      rw [ht,map_smul]
    _ = A (∫ ξ, φ ξ • (𝓕 u) ξ) := by rw [A.integral_comp_comm i₂,p₂]
    _ = _ := by
      rw [← A.integral_comp_comm i₁]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      change A ((g ξ : ℂ) • (𝓕 u) ξ) = g ξ • A ((𝓕 u) ξ)
      rw [map_smul,Complex.coe_smul]

omit [CompleteSpace E] in
/-- A derivative of a curve in a closed subspace stays there. -/
lemma deriv_mem (Y : Submodule ℂ E) [Y.HasOrthogonalProjection] {V : ℝ → E} {t : ℝ} (h : ∀ᶠ r in 𝓝 t, V r ∈ Y)
    (hd : DifferentiableAt ℝ V t) : deriv V t ∈ Y := by
  let P : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - Y.starProjection
  have hP (x : E) : P x = 0 ↔ x ∈ Y := by
    change x - Y.starProjection x = 0 ↔ _
    rw [sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]
  have h₁ := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have h₂ : HasDerivAt (fun _ : ℝ => (0 : E)) (P (deriv V t)) t := by
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [h] with r hr using ((hP _).mpr hr).symm
  exact (hP _).mp (h₂.unique (hasDerivAt_const t (0 : E)))

/-- A closed subspace is kept by the transform of signals. -/
lemma fourier_stays {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (Y : Submodule ℂ E)
    (hY : IsClosed (Y : Set E)) {G : TimeL2 E} (h : ∀ᵐ t : ℝ, G t ∈ Y) : ∀ᵐ ξ : ℝ, (𝓕 G) ξ ∈ Y := by
  have : CompleteSpace Y := hY.completeSpace_coe
  let P : E →L[ℂ] E := Y.starProjection
  have hc : P.compLp G = G := by
    apply Lp.ext
    filter_upwards [P.coeFn_compLp G,h] with t h₁ h₂
    rw [h₁]
    exact Submodule.starProjection_eq_self_iff.mpr h₂
  filter_upwards [fourier_map_signal P G] with ξ hξ
  rw [hc] at hξ
  exact Submodule.starProjection_eq_self_iff.mp hξ.symm

end Signals

variable {Lz ν μ T : ℝ} {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)}

/-- The cutoff rises linearly on the first unit of time. -/
def ramp (s : ℝ) : ℝ := min 1 (max 0 s)

lemma ramp_formula {t : ℝ} (ht : 0 < t) : ramp t = min 1 t := by rw [ramp,max_eq_right ht.le]

lemma ramp_bound (t : ℝ) : |ramp t| ≤ 1 := by
  rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
  exact min_le_left _ _

lemma ramp_continuous : Continuous ramp := by unfold ramp; fun_prop

lemma ramp_deriv {t : ℝ} (ht : 0 < t) (h₁ : t ≠ 1) : HasDerivAt ramp ((Ioc (0 : ℝ) 1).indicator (fun _ => 1) t) t := by
  rcases h₁.lt_or_gt with h | h
  · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht,h.le⟩)]
    refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht h] with r hr
    rw [ramp_formula hr.1,min_eq_right hr.2.le,id_eq]
  · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun hh => h.not_ge hh.2)]
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with r hr
    rw [ramp_formula (zero_lt_one.trans hr),min_eq_left (le_of_lt hr)]

/-- The velocities of a strong trajectory lie in the closed state space at every positive time. -/
lemma orbit_state (hL : 0 < Lz) {V U : ℝ → PipeVelocity Lz} (hc : ContinuousOn V (Ici 0))
    (h : ∀ᵐ t : ℝ, 0 < t → V t = U t ∧ InHPipeC Lz (U t)) : ∀ t, 0 < t → V t ∈ stateSpace Lz := by
  let Y := stateSpace Lz
  let P : PipeVelocity Lz →L[ℂ] PipeVelocity Lz := ContinuousLinearMap.id ℂ _ - Y.starProjection
  have hP (x : PipeVelocity Lz) : P x = 0 ↔ x ∈ Y := by
    change x - Y.starProjection x = 0 ↔ _
    rw [sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]
  have hz : EqOn (fun t => P (V t)) (fun _ => 0) (Ioi 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioi (P.continuous.comp_continuousOn (hc.mono Ioi_subset_Ici_self)) continuousOn_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h] with t ht hh
    obtain ⟨hv,hH⟩ := hh ht
    rw [hv]
    exact (hP _).mpr ((state_iff hL (ae_of_all _ fun _ => rfl)).mpr hH)
  exact fun t ht => (hP _).mp (hz ht)

/-- Cut off a strong forced trajectory, project the force and transform. -/
theorem forced_transform {hL : 0 < Lz} (HL : LinearInputs Lz hL) (hν : 0 < ν)
    (hk : ∀ v, IsResolventSol Lz ν ((-μ : ℝ) : ℂ) 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    (ho : ForcedOrbit Lz ν μ T V U H) :
    ∃ G W : TimeL2 (PipeVelocity Lz),
      (∀ᵐ s : ℝ, ‖G s‖ ≤ ‖H s‖ + (Ioc (0 : ℝ) 1).indicator (fun r => ‖U r‖) s) ∧
      (∀ᵐ s : ℝ, W s = ramp s • U s ∧ (s ∉ Ioc (0 : ℝ) 1 → W s = U s)) ∧
      ∀ᵐ ξ : ℝ, ∃ v : Space3 → Space3C, InHPipeC Lz ((𝓕 G) ξ) ∧
        IsResolventSol Lz ν (verticalLine μ ξ) ((𝓕 G) ξ) v ∧ ∀ᵐ x ∂pipeMeasure Lz, (𝓕 W) ξ x = v x := by
  obtain ⟨hc,hd,_,he⟩ := ho
  let Y := stateSpace Lz
  let Pr : PipeVelocity Lz →L[ℂ] PipeVelocity Lz := Y.starProjection
  have hProj (X : PipeVelocity Lz) : ‖Pr X‖ ≤ ‖X‖ := Y.norm_starProjection_apply_le X
  let g : ℝ → PipeVelocity Lz := fun s => ramp s • Pr (H s) + (Ioc (0 : ℝ) 1).indicator (fun r => U r) s
  have mU := Lp.memLp U
  have mH := Pr.comp_memLp' (Lp.memLp H)
  have mramp {f : ℝ → PipeVelocity Lz} (hf : MemLp f 2 volume) : MemLp (fun s => ramp s • f s) 2 volume := by
    refine hf.of_le (ramp_continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun s => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_bound s)
  have mg : MemLp g 2 volume := (mramp mH).add (mU.indicator measurableSet_Ioc.nullMeasurableSet)
  have mw := mramp mU
  let G : TimeL2 (PipeVelocity Lz) := mg.toLp g
  let W : TimeL2 (PipeVelocity Lz) := mw.toLp _
  have hG : ∀ᵐ s : ℝ, G s = g s := mg.coeFn_toLp
  have hW : ∀ᵐ s : ℝ, W s = ramp s • U s := mw.coeFn_toLp
  have hY : ∀ t, 0 < t → V t ∈ Y := orbit_state hL hc (he.mono fun t ht hp => ⟨(ht.2 hp).1,(ht.2 hp).2.2.1⟩)
  have hD (t : ℝ) (ht : 0 < t) (hT : t ≠ T) : deriv V t ∈ Y :=
    deriv_mem Y (by filter_upwards [Ioi_mem_nhds ht] with r hr using hY r hr) (hd t ht hT)
  have hsol : ∀ᵐ t : ℝ, 0 < t → SobolevResolvent Lz ν ((-μ : ℝ) : ℂ) (Pr (H t) - deriv V t : PipeVelocity Lz) (V t) := by
    have hTne : ∀ᵐ t : ℝ, t ≠ T := Measure.ae_ne volume T
    filter_upwards [he,hTne] with t ht hT hp
    obtain ⟨hv,hdom,hH,hm,P,hP,hper,hq⟩ := ht.2 hp
    rw [← hv] at hdom hH hq
    let f : PipeVelocity Lz := H t - deriv V t
    have hraw : SobolevResolvent Lz ν ((-μ : ℝ) : ℂ) f (V t) := by
      refine ⟨hdom,hH,P,hP,hper,?_⟩
      filter_upwards [hq,Lp.coeFn_sub (H t) (deriv V t)] with x h₁ h₂
      change _ = (H t - deriv V t) x
      rw [h₂,Pi.sub_apply,eq_sub_iff_add_eq,← sub_eq_zero]
      have h₃ := sub_eq_zero.mpr h₁
      rw [← Complex.coe_smul μ] at h₃
      rw [← h₃]
      push_cast
      module
    have hfm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0 := by
      apply (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp
      exact (meanFree Lz).sub_mem ((meanFree_iff hL (ae_of_all _ fun _ => rfl)).mpr hm) (hD t hp hT).1
    obtain ⟨w,hw,hz⟩ := shifted_representative HL hν (Lp.memLp f) hfm hraw
    obtain ⟨X,hX,hs⟩ := projected_solution HL hν (Lp.memLp f) hw
    have hXf : X.val = Pr (H t) - deriv V t := by
      have h₁ : Pr f = X.val := by
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero X.property fun y hy => ?_
        have hh := hX ⟨y,hy⟩
        rwa [Lp.toLp_coeFn] at hh
      rw [← h₁]
      change Pr (H t - deriv V t) = _
      rw [map_sub]
      congr 1
      exact Submodule.starProjection_eq_self_iff.mpr (hD t hp hT)
    rw [← hXf]
    exact hs.congr hH (hz.mono fun x hx => hx.symm)
  let R : ℝ → PipeVelocity Lz := fun t => ramp t • V t
  have hR : ∀ᵐ t : ℝ, (t ≤ 0 → W t = 0 ∧ G t = 0) ∧ (0 < t → W t = R t ∧
      ∃ f : Space3 → Space3C, (∀ᵐ x ∂pipeMeasure Lz, (G t - deriv R t) x = f x) ∧
        (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) ∧ SobolevResolvent Lz ν ((-μ : ℝ) : ℂ) f (R t)) := by
    filter_upwards [he,hsol,hG,hW,Measure.ae_ne volume T,Measure.ae_ne volume (1 : ℝ)] with t ht hs hg hw hT h₁
    constructor
    · intro hp
      obtain ⟨hu,hh⟩ := ht.1 hp
      have hr : ramp t = 0 := by rw [ramp,max_eq_left hp,min_eq_right zero_le_one]
      rw [hw,hg]
      simp [g,hu,hr,not_lt.mpr hp]
    · intro hp
      have hv := (ht.2 hp).1
      have hdr : deriv R t = ramp t • deriv V t + (Ioc (0 : ℝ) 1).indicator (fun r => U r) t := by
        have hdd : HasDerivAt R (ramp t • deriv V t + (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t • V t) t :=
          (ramp_deriv hp h₁).smul (hd t hp hT).hasDerivAt
        rw [hdd.deriv,hv]
        by_cases hi : t ∈ Ioc (0 : ℝ) 1 <;> simp [hi]
      have hgr : G t - deriv R t = (ramp t : ℂ) • (Pr (H t) - deriv V t) := by
        have hsplit : (ramp t : ℂ) • (Pr (H t) - deriv V t) = ramp t • Pr (H t) - ramp t • deriv V t := by
          rw [smul_sub,Complex.coe_smul,Complex.coe_smul]
          rfl
        rw [hg,hdr,hsplit]
        exact add_sub_add_right_eq_sub _ _ _
      have hrv : R t = (ramp t : ℂ) • V t := (Complex.coe_smul _ _).symm
      refine ⟨by rw [hw]; unfold R; rw [hv],_,ae_of_all _ fun _ => rfl,?_,?_⟩
      · apply (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp
        rw [hgr]
        exact ((Y.smul_mem _ (Y.sub_mem (Y.starProjection_apply_mem _) (hD t hp hT)))).1
      · have hh := (hs hp).mix hL (hs hp) (ramp t : ℂ) 0
        rw [zero_smul,add_zero,zero_smul,add_zero] at hh
        obtain ⟨q₁,q₂,P,q₃,q₄,q₅⟩ := hh.congr ((state_iff hL (ae_of_all _ fun _ => rfl)).mp (hrv ▸ Y.smul_mem (ramp t : ℂ) (hY t hp)))
          (show ∀ᵐ x ∂pipeMeasure Lz, ((ramp t : ℂ) • (V t : Space3 → Space3C)) x = (R t) x by rw [hrv]; exact (Lp.coeFn_smul _ _).mono fun x hx => hx.symm)
        refine ⟨q₁,q₂,P,q₃,q₄,?_⟩
        filter_upwards [q₅,Lp.coeFn_smul (ramp t : ℂ) (Pr (H t) - deriv V t)] with x h₂ h₃
        rw [h₂,hgr,h₃]
  have hfour := equation_fourier HL hν hk (S := {T,1}) (by simp) (V := R) (ramp_continuous.continuousOn.smul hc)
    (by simp [R,ramp]) (fun t ht hS => ?_) hR
  · have hstate : ∀ᵐ ξ : ℝ, (𝓕 G) ξ ∈ Y := by
      apply fourier_stays Y (stateSpace_closed Lz)
      filter_upwards [hG,he] with t h₂ h₃
      rw [h₂]
      refine Y.add_mem (Y.smul_of_tower_mem _ (Y.starProjection_apply_mem _)) ?_
      by_cases hi : t ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem hi]
        exact (state_iff hL (ae_of_all _ fun _ => rfl)).mpr (h₃.2 hi.1).2.2.1
      · rw [indicator_of_notMem hi]
        exact Y.zero_mem
    refine ⟨G,W,?_,?_,?_⟩
    · filter_upwards [hG] with s hs
      rw [hs]
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_indicator_eq_indicator_norm _ _).le)
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ramp_bound s)).trans (hProj _)
    · filter_upwards [hW,he] with s hs hh
      refine ⟨hs,fun hi => ?_⟩
      rw [hs]
      rcases le_or_gt s 0 with hp | hp
      · rw [(hh.1 hp).1,smul_zero]
      · have h₁ : 1 < s := lt_of_not_ge fun h => hi ⟨hp,h⟩
        rw [ramp_formula hp,min_eq_left h₁.le,one_smul]
    · filter_upwards [hfour,hstate] with ξ h₁ h₂
      obtain ⟨v,_,hv,hw⟩ := h₁
      exact ⟨v,(state_iff hL (ae_of_all _ fun _ => rfl)).mp h₂,hv,hw⟩
  · simp only [mem_insert_iff,mem_singleton_iff,not_or] at hS
    exact ((ramp_deriv ht hS.2).smul (hd t ht hS.1).hasDerivAt).differentiableAt

end PipePoiseuille
