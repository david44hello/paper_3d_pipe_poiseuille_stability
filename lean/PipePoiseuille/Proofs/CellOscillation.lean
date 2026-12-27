-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.SegmentGradient

/-!
# A uniform Poincaré estimate on convex cells of any shape
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

namespace CompactPipe
open scoped Pointwise

variable {S : Set Space3} {u : Space3 → Space3C}

lemma cell_int {E : Type} [NormedAddCommGroup E] {f : Space3 → E}
    (hK : IsCompact (closure S)) (hf : Continuous f) : IntegrableOn f S :=
  (hf.continuousOn.integrableOn_compact hK).mono_set subset_closure

abbrev squareMeasure (S : Set Space3) := (volume.restrict S).prod (volume.restrict S)

lemma pair_int {f : Space3 × Space3 → ℝ} (hK : IsCompact (closure S)) (hf : Continuous f) :
    Integrable f (squareMeasure S) := by
  unfold squareMeasure
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (hK.prod hK)).mono_set
    (prod_mono subset_closure subset_closure)

lemma shrink_integral (hK : IsCompact (closure S)) (hc : Convex ℝ S)
    {g : Space3 → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {a b : ℝ} (ha : 1/2 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) {y : Space3} (hy : y ∈ S) :
    (∫ x in S, g (a • x + b • y)) ≤ 8 * ∫ x in S, g x := by
  have hp : 0 < a := by linarith
  have ht : MeasurableEmbedding (fun x : Space3 => x + b • y) :=
    (Homeomorph.addRight (b • y)).toMeasurableEquiv.measurableEmbedding
  have hs : (fun x : Space3 => x + b • y) '' (a • S) ⊆ S := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hc hx hy hp.le hb hab
  have hle := setIntegral_mono_set (cell_int hK hg) (ae_of_all _ hn) (ae_of_all _ fun _ => @hs _)
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hd : (a ^ 3)⁻¹ ≤ 8 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) ha 3]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => g (z + b • y)) S hp,hdim,
    smul_eq_mul,← (measurePreserving_add_right volume (b • y)).setIntegral_image_emb ht]
  exact mul_le_mul hd hle (integral_nonneg hn) (by norm_num)

lemma integrated_chord (hK : IsCompact (closure S)) (hm : MeasurableSet S) (hc : Convex ℝ S)
    {g : Space3 → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ p, g (chord p.1 p.2 t) ∂squareMeasure S) ≤ volume.real S * (8 * ∫ x in S, g x) := by
  have hi := pair_int (S := S) (f := fun p => g (chord p.1 p.2 t)) hK
    (hg.comp (by unfold chord; fun_prop))
  rw [← smul_eq_mul,← setIntegral_const]
  have hi' : IntegrableOn (fun _ => 8 * ∫ x in S, g x) S :=
    cell_int hK continuous_const
  unfold squareMeasure at hi ⊢
  rcases le_total t (1/2) with h|h
  · rw [integral_prod_symm _ hi]
    apply setIntegral_mono_on hi.integral_prod_right hi' hm
    intro y hy
    exact shrink_integral hK hc hg hn (a := 1-t) (by linarith) ht.1.le (by ring) hy
  rw [integral_prod _ hi]
  apply setIntegral_mono_on hi.integral_prod_left hi' hm
  intro x hx
  simp only [chord, add_comm ((1-t) • x)]
  exact shrink_integral hK hc hg hn h (sub_nonneg.mpr ht.2) (by ring) hx

lemma cell_oscillation (hK : IsCompact (closure S)) (hm : MeasurableSet S) (hc : Convex ℝ S)
    (hu : ContDiff ℝ ∞ u) {d : ℝ} (hd : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ d) :
    (∫ p, ‖u p.2 - u p.1‖ ^ 2 ∂squareMeasure S) ≤
      3 * d ^ 2 * (volume.real S * (8 * ∫ x in S, density u x)) := by
  let F := fun (p : Space3 × Space3) t => density u (chord p.1 p.2 t)
  have hh : Continuous (Function.uncurry F) := (density_continuous hu).comp (by
    change Continuous (fun p : (Space3 × Space3) × ℝ => chord p.1.1 p.1.2 p.2)
    unfold chord
    fun_prop)
  have hi : Integrable (Function.uncurry F) ((squareMeasure S).prod (volume.restrict (Ioc 0 1))) := by
    unfold squareMeasure
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact (hh.continuousOn.integrableOn_compact ((hK.prod hK).prod isCompact_Icc)).mono_set
      (prod_mono (prod_mono subset_closure subset_closure) Ioc_subset_Icc_self)
  have hu' := hu.continuous
  have hs : ∀ᵐ p ∂squareMeasure S, p.1 ∈ S ∧ p.2 ∈ S := by
    unfold squareMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hm.prod hm)
  have hi' : Integrable (fun p => ‖u p.2 - u p.1‖ ^ 2) (squareMeasure S) :=
    pair_int hK (by fun_prop)
  apply (integral_mono_ae hi' (hi.integral_prod_left.const_mul (3*d^2)) ?_).trans
  · rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    erw [integral_integral_swap hi]
    have hi'' : IntegrableOn (fun _ : ℝ => volume.real S * (8 * ∫ x in S, density u x)) (Ioc 0 1) :=
      integrableOn_const (by simp)
    have hle := setIntegral_mono_on hi.integral_prod_right hi'' measurableSet_Ioc
      (fun t ht => integrated_chord hK hm hc (density_continuous hu) (fun _ => Finset.sum_nonneg
        (fun _ _ => sq_nonneg _)) ht)
    simpa [Measure.real] using hle
  filter_upwards [hs] with p hp
  exact chord_bound hu _ _ (hd _ hp.1 _ hp.2)

end CompactPipe

end PipePoiseuille
