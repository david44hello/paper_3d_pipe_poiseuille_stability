-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PositiveParameter
public import PipePoiseuille.Proofs.CylindricalMaps

/-!
# A linear graph for strong solutions and their instantaneous forcing
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {s : ℂ} {u₀ : Space3 → Space3C} {u : ℝ → Space3 → Space3C}
  {U : ℝ → PipeVelocity Lz}

/-- The graph lives in two copies of L². Its members still carry the
physical hypotheses needed for the quantitative resolvent bound. -/
def ResolventPair (Lz ν : ℝ) (s : ℂ) (p : PipeVelocity Lz × PipeVelocity Lz) : Prop :=
  ∃ f v, InHPipeC Lz f ∧ SobolevResolvent Lz ν s f v ∧
    (∀ᵐ x ∂pipeMeasure Lz, p.1 x = f x) ∧ (∀ᵐ x ∂pipeMeasure Lz, p.2 x = v x)

lemma lp_mix_ae {w y : PipeVelocity Lz} {f g : Space3 → Space3C}
    (hw : ∀ᵐ x ∂pipeMeasure Lz, w x = f x) (hy : ∀ᵐ x ∂pipeMeasure Lz, y x = g x)
    (a b : ℂ) : ∀ᵐ x ∂pipeMeasure Lz, (a • w + b • y) x = (a • f + b • g) x := by
  filter_upwards [hw,hy,Lp.coeFn_smul a w,Lp.coeFn_smul b y,Lp.coeFn_add (a • w) (b • y)]
    with x h₁ h₂ h₃ h₄ h₅
  simp only [h₅,Pi.add_apply,h₃,h₄,Pi.smul_apply,h₁,h₂]

lemma ResolventPair.mix (hL : 0 < Lz) {p q : PipeVelocity Lz × PipeVelocity Lz}
    (hp : ResolventPair Lz ν s p) (hq : ResolventPair Lz ν s q) (a b : ℂ) :
    ResolventPair Lz ν s (a • p + b • q) := by
  obtain ⟨f,v,hf,hv,h₁,h₂⟩ := hp
  obtain ⟨g,w,hg,hw,h₃,h₄⟩ := hq
  exact ⟨_,_,hf.mix hg a b,hv.mix hL hw a b,lp_mix_ae h₁ h₃ a b,lp_mix_ae h₂ h₄ a b⟩

def resolventGraph (hL : 0 < Lz) {p : PipeVelocity Lz × PipeVelocity Lz}
    (hp : ResolventPair Lz ν s p) : Submodule ℂ (PipeVelocity Lz × PipeVelocity Lz) where
  carrier := {q | ResolventPair Lz ν s q}
  zero_mem' := by simpa using hp.mix hL hp 0 0
  add_mem' := by
    intro a b ha hb
    simpa using ResolventPair.mix hL ha hb 1 1
  smul_mem' := by
    intro a q hq
    simpa using ResolventPair.mix hL hq hp a 0

lemma ResolventPair.estimate {hL : 0 < Lz} (H : LinearInputs Lz hL) (hν : 0 < ν)
    {R Z : PipeVelocity Lz →L[ℂ] PipeScalar Lz}
    (hr : RepresentsComponent Lz compR_C R) (hz : RepresentsComponent Lz compZ_C Z)
    {M N : ℝ} (hres : ∀ g v, InHPipeC Lz g → IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    {p : PipeVelocity Lz × PipeVelocity Lz} (hp : ResolventPair Lz ν s p) :
    ‖p.2‖ ≤ M * ‖p.1‖ ∧ ‖R p.2‖ + ‖Z p.2‖ ≤ N * ‖p.1‖ := by
  obtain ⟨g,v,hg,hv,h₁,h₂⟩ := hp
  obtain ⟨w,hw,he⟩ := shifted_representative H hν hg.1.1 hg.2 hv
  have h₃ : ∀ᵐ x ∂pipeMeasure Lz, p.2 x = w x := by
    filter_upwards [h₂,he] with x hx hy using hx.trans hy
  rw [pipe_norm_ae h₁,pipe_norm_ae h₃,pipe_norm_ae (hr p.2 w h₃),pipe_norm_ae (hz p.2 w h₃)]
  exact (hres g w hg hw).symm

lemma lift_orbit (hu : IsSemigroupSol Lz ν u₀ u) : ∃ V : ℝ → PipeVelocity Lz,
    (∀ t, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, V t x = u t x) ∧ ContinuousOn V (Ici 0) := by
  let V : ℝ → PipeVelocity Lz := fun s => if h : 0 ≤ s then (hu.1 s h).1.1.toLp _ else 0
  have hV (s : ℝ) (h : 0 ≤ s) : ∀ᵐ x ∂pipeMeasure Lz, V s x = u s x := by
    unfold V
    rw [dite_eq_left h]
    exact (hu.1 s h).1.1.coeFn_toLp
  refine ⟨V,hV,fun t ht => Metric.continuousWithinAt_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hu.2.2.1 t ht ε hε
  refine ⟨δ,hδ,fun r hr hrt => ?_⟩
  have he : ∀ᵐ x ∂pipeMeasure Lz, (V r - V t) x = u r x - u t x := by
    filter_upwards [hV r hr,hV t ht,Lp.coeFn_sub (V r) (V t)] with x h₁ h₂ h₃
    simp only [h₃,Pi.sub_apply,h₁,h₂]
  rw [dist_eq_norm,pipe_norm_ae (f := fun x => u r x - u t x) he]
  rw [Real.dist_eq] at hrt
  exact hd r hr hrt

lemma strong_resolvent_pair (hu : IsSemigroupSol Lz ν u₀ u)
    (hU : ∀ t, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, U t x = u t x)
    (s : ℂ) (t : ℝ) (ht : 0 < t) :
    ∃ D, HasDerivAt U D t ∧ ResolventPair Lz ν s (s • U t - D,U t) := by
  obtain ⟨hd,v,p,hv,hp,hper,hder,he⟩ := hu.2.2.2 t ht
  let V := hv.1.1.toLp v
  have hV : ∀ᵐ x ∂pipeMeasure Lz, V x = v x := hv.1.1.coeFn_toLp
  have h := hu.1 t ht.le
  have hm : InHPipeC Lz (s • u t - v) := by
    simpa only [neg_smul,one_smul,← sub_eq_add_neg] using h.mix hv s (-1)
  refine ⟨V,strong_orbit_deriv ht hU hV hder,_,_,hm,⟨hd,h,p,hp,hper,?_⟩,?_,hU t ht.le⟩
  · filter_upwards [he] with x hx
    rw [Pi.sub_apply,Pi.smul_apply]
    exact sub_eq_zero.mp (by rw [← hx]; abel)
  · simpa only [neg_smul,one_smul,← sub_eq_add_neg] using lp_mix_ae (hU t ht.le) hV s (-1)

end PipePoiseuille
