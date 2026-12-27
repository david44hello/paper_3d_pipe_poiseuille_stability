-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ProjectedEquation

/-!
# Testing the physical equation on subintervals

An observation gives either the field itself or a directional
derivative. Equality on an open neighborhood suffices for both.
The proof handles ordinary, axial and time differentiated tests.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

namespace Observed

variable {dir : Option (ℝ × Space3)} {p : ℝ × Space3} {f g : Field} {a b : Space3}

lemma add (hf : Observed dir p f a) (hg : Observed dir p g b) :
    Observed dir p (fun y => f y + g y) (a + b) := by
  cases dir
  · exact congrArg₂ (· + ·) hf hg
  · exact HasDerivAt.add hf hg

lemma sub (hf : Observed dir p f a) (hg : Observed dir p g b) :
    Observed dir p (fun y => f y - g y) (a - b) := by
  cases dir
  · exact congrArg₂ (· - ·) hf hg
  · exact HasDerivAt.sub hf hg

lemma scale (hf : Observed dir p f a) (c : ℝ) :
    Observed dir p (fun y => c • f y) (c • a) := by
  cases dir
  · exact congrArg (c • ·) hf
  · exact HasDerivAt.const_smul c hf

lemma eq (hf : Observed dir p f a) (hg : Observed dir p g b) (he : f =ᶠ[𝓝 p] g) : a = b := by
  cases dir with
  | none => exact (show f p = a from hf).symm.trans (he.eq_of_nhds.trans hg)
  | some e =>
    have hc : Continuous (fun t : ℝ => p + t • e) := by fun_prop
    have ht : Tendsto (fun t : ℝ => p + t • e) (𝓝 0) (𝓝 p) := by
      simpa using hc.continuousAt (x := 0) |>.tendsto
    have heq : (fun t : ℝ => f (p + t • e)) =ᶠ[𝓝 0] (fun t => g (p + t • e)) :=
      he.comp_tendsto ht
    exact (HasDerivAt.congr_of_eventuallyEq hf heq.symm).unique hg

end Observed

def SlabEquation (law : SlabLaw) (ν μ : ℝ) : Prop :=
  ∀ ⦃v d l a r q h G⦄, law v d l a r q h G →
    d - ν • l + a + q = μ • v + (2 : ℝ) • r + h

theorem physical_slab {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T < Tmax) (dir : Option (ℝ × Space3)) (bounds : ℝ → ℝ → Prop) :
    SlabEquation (flowSlab Lz μ T u P dir bounds) ν μ := by
  intro v d l a r q h G htest
  obtain ⟨b,c,hb,_,hc,_,hobs⟩ := htest
  apply Lp.ext
  filter_upwards [hobs, Lp.coeFn_add (d - ν • l + a) q, Lp.coeFn_add (d - ν • l) a,
    Lp.coeFn_sub d (ν • l), Lp.coeFn_smul ν l, Lp.coeFn_add (μ • v + (2 : ℝ) • r) h,
    Lp.coeFn_add (μ • v) ((2 : ℝ) • r), Lp.coeFn_smul μ v,
    Lp.coeFn_smul (2 : ℝ) r] with p hp h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  split at hp
  · rename_i hpt
    obtain ⟨hv,hd,hl,ha,hr,hq,hh,_⟩ := hp
    refine (((hd.sub (hl.scale ν)).add ha).add hq).eq (((hv.scale μ).add (hr.scale 2)).add hh) ?_
    have hp' : p ∈ Ioo 0 Tmax ×ˢ PipeOpen :=
      ⟨⟨hb.trans_lt hpt.1.1, hpt.1.2.trans (hc.trans_lt hT)⟩,hpt.2.1⟩
    filter_upwards [(isOpen_Ioo.prod pipeOpen_isOpen).mem_nhds hp'] with y hy
    exact (fluctuation_equation (μ := μ) hL hs hy.1 hy.2).trans (sub_eq_add_neg _ _)
  · obtain ⟨hv,hd,hl,ha,hr,hq,hh,_⟩ := hp
    simp [hv,hd,hl,ha,hr,hq,hh]

end PipePoiseuille
