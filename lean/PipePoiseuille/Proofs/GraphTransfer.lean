-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RampFTC
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Passing resolvent estimates to the time Fourier transform
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

open scoped QuotientGroup

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {U : ℝ → E} {μ q C M N ξ : ℝ}

/-- The quotient by the closed graph tests all linear relations at once.
Only the closure is needed, since all norm inequalities pass to limits. -/
theorem ramp_mem_closure (S : Submodule ℂ (E × E)) (hc : ContinuousOn U (Ici 0)) (hg : μ < q)
    (hb : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-q * t))
    (hd : ∀ t : ℝ, 0 < t → ∃ D, HasDerivAt U D t ∧
      (verticalLine μ ξ • U t - D, U t) ∈ S) :
    (𝓕 (startSignal μ U) ξ, 𝓕 (rampSignal μ U) ξ) ∈ closure (S : Set (E × E)) := by
  let Q := S.topologicalClosure.mkQL
  have : IsClosed (S.topologicalClosure : Set (E × E)) := S.isClosed_topologicalClosure
  let A := Q.comp (ContinuousLinearMap.inl ℂ E E)
  let B := Q.comp (ContinuousLinearMap.inr ℂ E E)
  have hk (u v : E) : A u + B v = 0 ↔ (u,v) ∈ S.topologicalClosure := by
    change Q (u,0) + Q (0,v) = 0 ↔ _
    rw [← map_add, Prod.mk_add_mk,add_zero,zero_add]
    exact Submodule.Quotient.mk_eq_zero _
  apply (hk _ _).mp
  apply ramp_fourier A B hc hg hb
  intro t ht
  obtain ⟨D,hD,he⟩ := hd t ht
  exact ⟨D,hD,(hk _ _).mpr (S.le_topologicalClosure he)⟩

omit [CompleteSpace F] in
/-- Both resolvent inequalities at a single frequency. No measurability
of a family of inverses and no time integral of a spatial derivative is needed. -/
theorem ramp_frequency_bound (R Z : E →L[ℂ] F)
    (hc : ContinuousOn U (Ici 0)) (hg : μ < q)
    (hb : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-q * t))
    (S : Submodule ℂ (E × E))
    (hd : ∀ t : ℝ, 0 < t → ∃ D, HasDerivAt U D t ∧
      (verticalLine μ ξ • U t - D, U t) ∈ S)
    (hs : ∀ p ∈ S, ‖p.2‖ ≤ M * ‖p.1‖ ∧ ‖R p.2‖ + ‖Z p.2‖ ≤ N * ‖p.1‖) :
    ‖𝓕 (rampSignal μ U) ξ‖ ≤ M * ‖𝓕 (startSignal μ U) ξ‖ ∧
    ‖R (𝓕 (rampSignal μ U) ξ)‖ + ‖Z (𝓕 (rampSignal μ U) ξ)‖ ≤ N * ‖𝓕 (startSignal μ U) ξ‖ := by
  have hclosed : IsClosed {p : E × E | ‖p.2‖ ≤ M * ‖p.1‖ ∧
      ‖R p.2‖ + ‖Z p.2‖ ≤ N * ‖p.1‖} :=
    by
      have h₁ : IsClosed {p : E × E | ‖p.2‖ ≤ M * ‖p.1‖} := isClosed_le (by fun_prop) (by fun_prop)
      have h₂ : IsClosed {p : E × E | ‖R p.2‖ + ‖Z p.2‖ ≤ N * ‖p.1‖} :=
        isClosed_le (by fun_prop) (by fun_prop)
      exact h₁.inter h₂
  exact closure_minimal (fun p hp => hs p hp) hclosed (ramp_mem_closure S hc hg hb hd)

/-- The L² signals required for Plancherel, including the two components. -/
theorem graph_signals (R Z : E →L[ℂ] F)
    (hc : ContinuousOn U (Ici 0)) (hg : μ < q)
    (hb : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-q * t))
    (hs : ∀ ξ : ℝ, ∃ S : Submodule ℂ (E × E),
      (∀ t : ℝ, 0 < t → ∃ D, HasDerivAt U D t ∧ (verticalLine μ ξ • U t - D, U t) ∈ S) ∧
      ∀ p ∈ S, ‖p.2‖ ≤ M * ‖p.1‖ ∧ ‖R p.2‖ + ‖Z p.2‖ ≤ N * ‖p.1‖) :
    ∃ (g w : TimeSignal E) (r z : TimeSignal F),
      (∀ᵐ t : ℝ, g t = startSignal μ U t ∧ w t = rampSignal μ U t ∧
        r t = R (rampSignal μ U t) ∧ z t = Z (rampSignal μ U t)) ∧
      (∀ᵐ ξ : ℝ, ‖(𝓕 w) ξ‖ ≤ M * ‖(𝓕 g) ξ‖ ∧
        ‖(𝓕 r) ξ‖ + ‖(𝓕 z) ξ‖ ≤ N * ‖(𝓕 g) ξ‖) := by
  obtain ⟨⟨ig,mg⟩,⟨iw,mw⟩⟩ := weighted_signals hc hg hb
  have mr := R.comp_memLp' mw
  have mz := Z.comp_memLp' mw
  refine ⟨mg.toLp _,mw.toLp _,mr.toLp _,mz.toLp _,?_,?_⟩
  · exact mg.coeFn_toLp.and (mw.coeFn_toLp.and (mr.coeFn_toLp.and mz.coeFn_toLp))
  filter_upwards [time_fourier_ae ig mg,time_fourier_ae iw mw,
    time_fourier_ae (R.integrable_comp iw) mr,time_fourier_ae (Z.integrable_comp iw) mz]
    with ξ h₁ h₂ h₃ h₄
  obtain ⟨S,hd,hS⟩ := hs ξ
  erw [h₁,h₂,h₃,h₄,fourier_map_time R iw,fourier_map_time Z iw]
  exact ramp_frequency_bound R Z hc hg hb S hd hS

end PipePoiseuille
