-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.TestedSpatial

/-!
# Space integration for the kinetic tests
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff Classical

lemma restrict_slab {b c Lz : ℝ} {f : ℝ × Space3 → ℝ} (hi : Integrable f)
    (h : ∀ᵐ p : ℝ × Space3, ¬(p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz) → f p = 0) :
    (∫ p, f p) = ∫ t in Ioo b c, ∫ x, f (t,x) ∂pipeMeasure Lz := by
  let s := Ioo b c ×ˢ PipeFund Lz
  have hm : MeasurableSet s := measurableSet_Ioo.prod (fund_measurable _)
  have he : f =ᵐ[volume] s.indicator f := by
    filter_upwards [h] with p hp
    by_cases hs : p ∈ s
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs,hp hs]
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hfi : Integrable f ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) := by
    unfold pipeMeasure
    rw [Measure.prod_restrict]
    exact hi.integrableOn
  rw [← integral_prod _ hfi, integral_congr_ae he,integral_indicator hm]
  unfold pipeMeasure
  rw [Measure.prod_restrict]
  rfl

theorem slab_green {Lz μ T b c : ℝ} {w : Field} {P : ℝ → Space3 → ℝ} {dir : Option (ℝ × Space3)}
    {v l q : SlabVector} {G : SlabTensor}
    (hL : 0 < Lz) (hb : 0 ≤ b) (hc : c ≤ T) (hw : ContDiffOn ℝ ∞ w (Tube T))
    (hp : ∀ t ∈ Ioo (0 : ℝ) T, IsAxialPeriodic Lz (timeSlice w t))
    (hwall : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, radSq3 x = 1 → w (t,x) = 0)
    (hdiv : ∀ y ∈ Tube T, div3R (timeSlice w y.1) y.2 = 0)
    (hd : axialOrTemporal dir) (hreg : KineticSpatial Lz μ b c w P dir)
    (ho : ∀ᵐ p : ℝ × Space3, if p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz then
      Observed dir p w (v p) ∧ Observed dir p (fun y => lap3R (timeSlice w y.1) y.2) (l p) ∧
      Observed dir p (fun y => fluctuation Lz μ y.1 (grad3R (P y.1)) y.2) (q p) ∧
      ∀ i, Observed dir p (fun y => partial3 i (timeSlice w y.1) y.2) (G p i)
    else v p = 0 ∧ l p = 0 ∧ q p = 0 ∧ G p = 0) :
    inner ℝ l v = -‖G‖ ^ 2 ∧ inner ℝ q v = 0 := by
  have hi : Integrable (fun p => ‖G p‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have hi₁ := restrict_slab (b := b) (c := c) (Lz := Lz)
    (hi.add (L2.integrable_inner (𝕜 := ℝ) l v)) (by
      filter_upwards [ho] with p h
      intro hx
      simp only [hx, ↓reduceIte] at h
      simp [h.1,h.2.2.2])
  have hi₂ := restrict_slab (b := b) (c := c) (Lz := Lz)
    (L2.integrable_inner (𝕜 := ℝ) q v) (by
      filter_upwards [ho] with p h
      intro hx
      simp only [hx, ↓reduceIte] at h
      simp [h.1])
  have hboth : ∀ᵐ t ∂volume.restrict (Ioo b c),
      (∫ x, ‖G (t,x)‖ ^ 2 + inner ℝ (l (t,x)) (v (t,x)) ∂pipeMeasure Lz) = 0 ∧
      (∫ x, inner ℝ (q (t,x)) (v (t,x)) ∂pipeMeasure Lz) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae
      (Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) ho)] with t ht ha
    have ht' : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans_lt ht.1,ht.2.trans_le hc⟩
    let z := timeSlice (tested dir w) t
    have hper : IsAxialPeriodic Lz z := tested_periodic dir hp ht'
    have hz : ∀ x, radSq3 x = 1 → z x = 0 := fun _ hx => tested_wall hd hwall ht' hx
    obtain ⟨hsm,p,hp',hpr,hg⟩ := hreg t ht
    have hrep : ∀ᵐ x ∂pipeMeasure Lz, v (t,x) = z x ∧ l (t,x) = lap3R z x ∧
        q (t,x) = grad3R p x ∧ G (t,x) = gradArray z x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz), ae_restrict_of_ae ha] with x hx h
      have hx' : x ∈ PipeOpen := hx.1
      have hy : (t,x) ∈ Tube T := ⟨ht',hx'⟩
      simp only [ht,hx,and_self, ↓reduceIte] at h
      refine ⟨h.1.eq (observed_value hw hy) EventuallyEq.rfl,observed_lap hw hy h.2.1,
        h.2.2.1.eq (hg x hx') EventuallyEq.rfl,?_⟩
      exact PiLp.ext fun i => observed_gradient hw hy (h.2.2.2 i)
    have hvd : ∀ x ∈ PipeOpen, div3R z x = 0 :=
      fun x hx => tested_div hw hdiv dir (p := (t,x)) ⟨ht',hx⟩
    constructor
    · refine Eq.trans (integral_congr_ae ?_) (lap_work_zero hL hsm hper hz).2
      filter_upwards [hrep] with x h
      rw [h.1,h.2.1,h.2.2.2]
      rfl
    · refine Eq.trans (integral_congr_ae ?_) (pressure_work_zero hL hsm hper hz hvd hp' hpr).2
      filter_upwards [hrep] with x h
      rw [h.1,h.2.2.1]
      rfl
  erw [integral_add hi (L2.integrable_inner (𝕜 := ℝ) l v)] at hi₁
  have he : (∫ p, ‖G p‖ ^ 2) = ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := G),L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [he, ← L2.inner_def] at hi₁
  rw [← L2.inner_def] at hi₂
  have hc₁ := hi₁.trans (integral_eq_zero_of_ae (hboth.mono fun _ h => h.1))
  exact ⟨by linarith only [hc₁],hi₂.trans (integral_eq_zero_of_ae (hboth.mono fun _ h => h.2))⟩

end PipePoiseuille
