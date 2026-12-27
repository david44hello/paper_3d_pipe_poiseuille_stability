-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import all PipePoiseuille.Proofs.GeneratorDomain
public import PipePoiseuille.Proofs.GeneratorDomain
public import PipePoiseuille.Proofs.JetSpace

/-!
# The equation after subtracting the heat flow

The forced trajectory and the heat flow start at the same field. Their
difference starts at zero and solves the linear equation whose source is the
force, the heat flow and its projected first-order term.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology

variable {Lz ν μ T : ℝ} {s : ℂ}

/-- Two forcings which agree against every admissible velocity have the same solution. -/
theorem exchange_forcing {hL : 0 < Lz} (HL : LinearInputs Lz hL) (hν : 0 < ν) {f g u : Space3 → Space3C}
    (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) (hm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz g x = 0)
    (hu : SobolevResolvent Lz ν s f u)
    (ho : ∀ w, InHPipeC Lz w → ∫ x in PipeFund Lz, inner ℂ (f x - g x) (w x) = 0) : SobolevResolvent Lz ν s g u := by
  have hh := hu.2.1
  let k := g + (2-s) • u
  have hk : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz k x = 0 := by
    filter_upwards [hm,hh.2,axial_mix hg hh.1.1 1 (2-s)] with x hx hy hz
    simpa only [k,one_smul,hx,hy,smul_zero,add_zero] using hz
  obtain ⟨w,hw⟩ := stokes_to_positive hL hν (HL.stokes_at_two ν hν) k (hg.add (hh.1.1.const_smul (2-s))) hk
  have hd : SobolevResolvent Lz ν 2 (f - g) (u-w) := by
    simpa only [k,neg_smul,one_smul,← sub_eq_add_neg,add_sub_add_right_eq_sub] using
      (hu.shift 2).mix hL hw.sobolev 1 (-1)
  have hz : (∫ x, inner ℝ ((u-w) x) ((f-g) x) ∂pipeMeasure Lz) = 0 := by
    have h₁ : (∫ x, inner ℝ ((u-w) x) ((f-g) x) ∂pipeMeasure Lz) = (∫ x, inner ℂ (f x - g x) ((u-w) x) ∂pipeMeasure Lz).re := by
      refine Eq.trans ?_ (integral_re (pipe_inner_integrable (hf.sub hg) hd.2.1.1.1))
      apply integral_congr_ae
      filter_upwards with x
      rw [real_inner_comm]
      change inner ℝ (f x - g x) ((u-w) x) = (inner ℂ (f x - g x) ((u-w) x)).re
      rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => rfl
    have h₂ : ∫ x, inner ℂ (f x - g x) ((u-w) x) ∂pipeMeasure Lz = 0 := ho _ hd.2.1
    rw [h₁,h₂,Complex.zero_re]
  have he : ∀ᵐ x ∂pipeMeasure Lz, w x = u x := by
    filter_upwards [perpendicular_zero hL hν (hf.sub hg) hd hz] with x hx using (sub_eq_zero.mp hx).symm
  have hr := (hw.sobolev.congr hh he).shift s
  rw [show k + (s-2) • u = g by unfold k; module] at hr
  exact hr

variable {u : RealFlow} {V Y : ℝ → PipeVelocity Lz} {X : TimeL2 (PipeVelocity Lz)} {H U Z B : TimeL2 (H2Data Lz)}

/-- The entries of the source at one time. -/
lemma source_entry (i : JetIndex) : ∀ᵐ t : ℝ, (H + U - B) t i = H t i + U t i - B t i := by
  filter_upwards [Lp.coeFn_sub (H + U) B,Lp.coeFn_add H U] with t h₁ h₂
  rw [h₁,Pi.sub_apply,h₂]
  rfl

theorem remainder_equation {hL : 0 < Lz} (HL : LinearInputs Lz hL) (hν : 0 < ν) (hu : HeatOrbit Lz ν μ u V U Z B)
    (ho : ForcedOrbit Lz ν μ T Y X (fun t => H t none)) :
    ∀ᵐ t : ℝ, (t ≤ 0 → X t - U t none = 0 ∧ (H + U - B) t none = 0) ∧ (0 < t → X t - U t none = (Y - V) t ∧
      ∃ f : Space3 → Space3C, (∀ᵐ x ∂pipeMeasure Lz, ((H + U - B) t none - deriv (Y - V) t) x = f x) ∧
        (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) ∧ SobolevResolvent Lz ν ((-μ : ℝ) : ℂ) f ((Y - V) t)) := by
  obtain ⟨hc,_,hd,he⟩ := hu
  obtain ⟨hc',hd',_,he'⟩ := ho
  have hV := orbit_state hL hc (U := V) (ae_of_all _ fun t ht => ⟨rfl,(hd t ht).2.2.1⟩)
  have hY := orbit_state hL hc' (he'.mono fun t ht hp => ⟨(ht.2 hp).1,(ht.2 hp).2.2.1⟩)
  have near {W : ℝ → PipeVelocity Lz} (hW : ∀ t, 0 < t → W t ∈ stateSpace Lz) {t : ℝ} (ht : 0 < t)
      (hw : DifferentiableAt ℝ W t) : deriv W t ∈ stateSpace Lz :=
    deriv_mem (stateSpace Lz) (by filter_upwards [Ioi_mem_nhds ht] with r hr using hW r hr) hw
  filter_upwards [he,he',source_entry (H := H) (U := U) (B := B) none,Measure.ae_ne volume T] with t h₁ h₂ h₃ hT
  constructor
  · intro hp
    rw [ite_eq_right (not_lt.mpr hp)] at h₁
    obtain ⟨hu₀,_,hb₀⟩ := h₁
    obtain ⟨hx₀,hh₀⟩ := h₂.1 hp
    rw [h₃,hx₀,hh₀,hu₀,hb₀]
    simp
  · intro hp
    rw [ite_eq_left hp] at h₁
    obtain ⟨hB,hBm,_,_,hj⟩ := h₁
    obtain ⟨hyx,hxd,hxs,hHm,P,hP,hPp,hP'⟩ := h₂.2 hp
    obtain ⟨hdv,hvd,hvs,p,hq,hqp,hq'⟩ := hd t hp
    have hdy := hd' t hp hT
    have hUv : U t none = V t := Lp.ext ((hj none).mono fun x hx => hx.1)
    have hder : deriv (Y - V) t = deriv Y t - deriv V t := deriv_sub hdy hdv
    let S : PipeVelocity Lz := H t none + V t - B t none - deriv (Y - V) t
    have hSm : S ∈ meanFree Lz := by
      refine (meanFree Lz).sub_mem ((meanFree Lz).sub_mem ((meanFree Lz).add_mem ?_ (hV t hp).1) ?_) ?_
      · exact (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mpr hHm
      · exact (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mpr hBm
      · rw [hder]
        exact ((stateSpace Lz).sub_mem (near hY hp hdy) (near hV hp hdv)).1
    refine ⟨by rw [hUv,← hyx]; rfl,S,?_,(meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp hSm,?_⟩
    · rw [h₃,hUv]
      exact ae_of_all _ fun _ => rfl
    · let f₁ : PipeVelocity Lz := H t none - deriv Y t
      let f₂ : Space3 → Space3C := fun x => driftField Lz (V t) x - V t x - deriv V t x
      have s₁ : SobolevResolvent Lz ν ((-μ : ℝ) : ℂ) f₁ (Y t) := by
        rw [hyx]
        refine ⟨hxd,hxs,P,hP,hPp,?_⟩
        filter_upwards [hP',Lp.coeFn_sub (H t none) (deriv Y t)] with x h₄ h₅
        change _ = (H t none - deriv Y t) x
        rw [h₅,Pi.sub_apply,eq_sub_iff_add_eq,← sub_eq_zero]
        have h₆ := sub_eq_zero.mpr h₄
        rw [← Complex.coe_smul μ] at h₆
        rw [← h₆]
        push_cast
        module
      have s₂ : SobolevResolvent Lz ν ((-μ : ℝ) : ℂ) f₂ (V t) := by
        refine ⟨hvd,hvs,p,hq,hqp,?_⟩
        filter_upwards [hq'] with x h₄
        have h₆ := sub_eq_zero.mpr h₄
        rw [← Complex.coe_smul (μ - 1)] at h₆
        rw [← sub_eq_zero]
        refine Eq.trans ?_ h₆
        change _ - ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (V t) x + mkSpace3C 0 0 (-2 * WfieldC (V t) x) - V t x - deriv V t x) = _
        push_cast
        module
      have m₂ : MemLp f₂ 2 (pipeMeasure Lz) := ((drift_mem hvd).sub (Lp.memLp _)).sub (Lp.memLp _)
      have hs := s₁.mix hL s₂ 1 (-1)
      have hs' : SobolevResolvent Lz ν ((-μ : ℝ) : ℂ) ((1 : ℂ) • (f₁ : Space3 → Space3C) + (-1 : ℂ) • f₂) ((Y - V) t) := by
        refine hs.congr ((state_iff hL (ae_of_all _ fun _ => rfl)).mp ((stateSpace Lz).sub_mem (hY t hp) (hV t hp))) ?_
        filter_upwards [Lp.coeFn_sub (Y t) (V t)] with x hx
        change _ = (Y t - V t) x
        rw [hx]
        simp [sub_eq_add_neg]
      refine exchange_forcing HL hν (((Lp.memLp f₁).const_smul _).add (m₂.const_smul _)) (Lp.memLp S)
        ((meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp hSm) hs' fun w hw => ?_
      have hproj := hB w hw.1
      have hneg : ∫ x in PipeFund Lz, -inner ℂ (driftField Lz (V t) x - B t none x) (w x) = 0 := by
        rw [integral_neg]
        exact neg_eq_zero.mpr hproj
      refine Eq.trans ?_ hneg
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (H t none + V t - B t none) (deriv (Y - V) t),Lp.coeFn_sub (H t none + V t) (B t none),
        Lp.coeFn_add (H t none) (V t),Lp.coeFn_sub (deriv Y t) (deriv V t),Lp.coeFn_sub (H t none) (deriv Y t)] with x e₁ e₂ e₃ e₄ e₅
      rw [← inner_neg_left]
      congr 1
      have e₆ : S x = H t none x + V t x - B t none x - (deriv Y t x - deriv V t x) := by
        change (H t none + V t - B t none - deriv (Y - V) t) x = _
        rw [e₁,Pi.sub_apply,e₂,Pi.sub_apply,e₃,Pi.add_apply,hder,e₄,Pi.sub_apply]
      have e₇ : f₁ x = H t none x - deriv Y t x := e₅
      rw [e₆,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,e₇]
      change (1 : ℂ) • _ + (-1 : ℂ) • (driftField Lz (V t) x - V t x - deriv V t x) - _ = _
      module

abbrev firstEntry (Lz : ℝ) : H2Data Lz →L[ℂ] PipeVelocity Lz := PiLp.proj 2 (fun _ : JetIndex => PipeVelocity Lz) none

/-- The transform of the remainder solves the resolvent equation, and the
entries of the transformed source are again weak derivatives. -/
theorem remainder_transform {hL : 0 < Lz} (HL : LinearInputs Lz hL) (hν : 0 < ν)
    (hk : ∀ v, IsResolventSol Lz ν ((-μ : ℝ) : ℂ) 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0) (hu : HeatOrbit Lz ν μ u V U Z B)
    (h₀ : Y 0 = V 0) (ho : ForcedOrbit Lz ν μ T Y X (fun t => H t none))
    (hH : ∀ᵐ t : ℝ, JetData Lz (H t)) :
    ∀ᵐ ξ : ℝ, JetData Lz ((𝓕 (H + U - B)) ξ) ∧ ∃ v : Space3 → Space3C,
      (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz ((𝓕 (H + U - B)) ξ none) x = 0) ∧
      IsResolventSol Lz ν (verticalLine μ ξ) ((𝓕 (H + U - B)) ξ none) v ∧
      ∀ᵐ x ∂pipeMeasure Lz, (𝓕 (X - (firstEntry Lz).compLp U)) ξ x = v x := by
  have hjet : ∀ᵐ t : ℝ, (H + U - B) t ∈ jetSpace Lz := by
    filter_upwards [Lp.coeFn_sub (H + U) B,Lp.coeFn_add H U,hH,hu.2.2.2] with t h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,Pi.add_apply]
    have hh : H t ∈ jetSpace Lz := h₃
    rcases le_or_gt t 0 with hp | hp
    · rw [ite_eq_right (not_lt.mpr hp)] at h₄
      rw [h₄.1,h₄.2.2,add_zero,sub_zero]
      exact hh
    · rw [ite_eq_left hp] at h₄
      obtain ⟨_,_,_,hb,hj⟩ := h₄
      have hUv : U t none = V t := Lp.ext ((hj none).mono fun x hx => hx.1)
      refine (jetSpace Lz).sub_mem ((jetSpace Lz).add_mem hh (jet_data (U t) ?_ fun i => ?_)) (jet_data (B t) hb fun i => (hj i).mono fun x hx => hx.2.2)
      · rw [hUv]
        exact (hu.2.2.1 t hp).2.1.1
      · rw [hUv]
        exact (hj i).mono fun x hx => hx.1
  have heq : ∀ᵐ t : ℝ, (t ≤ 0 → (X - (firstEntry Lz).compLp U) t = 0 ∧ ((firstEntry Lz).compLp (H + U - B)) t = 0) ∧
      (0 < t → (X - (firstEntry Lz).compLp U) t = (Y - V) t ∧
        ∃ f : Space3 → Space3C, (∀ᵐ x ∂pipeMeasure Lz, (((firstEntry Lz).compLp (H + U - B)) t - deriv (Y - V) t) x = f x) ∧
          (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) ∧ SobolevResolvent Lz ν ((-μ : ℝ) : ℂ) f ((Y - V) t)) := by
    filter_upwards [remainder_equation HL hν hu ho,Lp.coeFn_sub X ((firstEntry Lz).compLp U),(firstEntry Lz).coeFn_compLp U,
      (firstEntry Lz).coeFn_compLp (H + U - B)] with t h₁ h₂ h₃ h₄
    rw [h₂,Pi.sub_apply,h₃,h₄]
    exact h₁
  have hf := equation_fourier HL hν hk (S := {T}) (countable_singleton T) (ho.1.sub hu.1) (by simp [h₀])
    (fun t ht hs => (ho.2.1 t ht hs).sub (hu.2.2.1 t ht).1) heq
  filter_upwards [hf,fourier_stays (jetSpace Lz) (jetSpace_closed Lz) hjet,fourier_map_signal (firstEntry Lz) (H + U - B)] with ξ h₁ h₂ h₃
  refine ⟨h₂,?_⟩
  rw [h₃] at h₁
  exact h₁

end PipePoiseuille
