-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PipePoiseuille.Proofs.AppendixWeakDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # Appendix E. Time differentiation of the squared velocity difference

We split a double time integral into two triangles. This gives the energy
increment on each spatial fibre, and only the final scalar primitive needs
the fundamental theorem of calculus. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS
open MeasureTheory Set Filter Topology

private def triangle (f : ℝ → Space3) (t s : ℝ) : ℝ :=
  if s < t then inner ℝ (f t) (f s) else 0

private def work (μ : Measure ℝ) (z : Space3) (f : ℝ → Space3) (t : ℝ) : ℝ :=
  inner ℝ (f t) z + ∫ s, triangle f t s ∂μ

variable {μ : Measure ℝ} {f : ℝ → Space3}

private lemma triangle_left (μ : Measure ℝ) (f : ℝ → Space3) (t : ℝ) :
    (∫ s, triangle f t s ∂μ) = ∫ s in Iio t, inner ℝ (f t) (f s) ∂μ := by
  rw [← integral_indicator measurableSet_Iio]
  simp [triangle, Set.indicator]

private lemma triangle_right (μ : Measure ℝ) (f : ℝ → Space3) (t : ℝ) :
    (∫ s, triangle f s t ∂μ) = ∫ s in Ioi t, inner ℝ (f t) (f s) ∂μ := by
  rw [← integral_indicator measurableSet_Ioi]
  simp [triangle, Set.indicator, real_inner_comm (f t)]

private lemma triangle_integrable (hf : Integrable f μ) :
    Integrable (fun p : ℝ × ℝ => triangle f p.1 p.2) (μ.prod μ) := by
  have hi : Integrable (fun p : ℝ × ℝ => inner ℝ (f p.1) (f p.2)) (μ.prod μ) :=
    Integrable.op_fst_snd (op := inner ℝ) (by fun_prop)
      ⟨1, fun x y => by rw [one_mul]; exact norm_inner_le_norm _ _⟩ hf hf
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  refine (hi.indicator hs).congr (Eventually.of_forall fun p => ?_)
  simp [triangle, Set.indicator]

private lemma inner_integral_left (hf : Integrable f μ) (z : Space3) :
    (∫ t, inner ℝ (f t) z ∂μ) = inner ℝ z (∫ t, f t ∂μ) := by
  simp_rw [real_inner_comm z]
  exact integral_inner hf z

/-- Swapping the two times exchanges the triangles. Atomlessness removes the diagonal. -/
private lemma primitive_sq [IsFiniteMeasure μ] [NullSingletonClass μ] (hf : Integrable f μ) :
    ‖∫ t, f t ∂μ‖ ^ 2 = 2 * ∫ t, ∫ s, triangle f t s ∂μ ∂μ := by
  have hi := triangle_integrable hf
  rw [← real_inner_self_eq_norm_sq, ← inner_integral_left hf, two_mul]
  conv_rhs => rhs; rw [integral_integral_swap (f := triangle f) hi]
  rw [← integral_add hi.integral_prod_left hi.integral_prod_right]
  apply integral_congr_ae
  filter_upwards with t
  change inner ℝ (f t) (∫ s, f s ∂μ) =
    (∫ s, triangle f t s ∂μ) + ∫ s, triangle f s t ∂μ
  rw [triangle_left, triangle_right, ← integral_Ici_eq_integral_Ioi, ← compl_Iio,
    integral_add_compl measurableSet_Iio (hf.const_inner (𝕜 := ℝ) (f t)), integral_inner hf]

private lemma primitive_increment [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hf : Integrable f μ) (z : Space3) :
    ‖z + ∫ t, f t ∂μ‖ ^ 2 - ‖z‖ ^ 2 = 2 * ∫ t, work μ z f t ∂μ := by
  unfold work
  rw [integral_add (hf.inner_const (𝕜 := ℝ) z) (triangle_integrable hf).integral_prod_left,
    inner_integral_left hf, norm_add_sq_real, primitive_sq hf]
  ring

private lemma pair_integrable {α : Type} [MeasurableSpace α] {m : Measure α}
    {g h : α → Space3} (hg : MemLp g 2 m) (hh : MemLp h 2 m) :
    Integrable (fun p => inner ℝ (g p) (h p)) m :=
  (hg.norm.integrable_mul hh.norm).mono' (hg.aestronglyMeasurable.inner hh.aestronglyMeasurable)
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)

/-- Both copies of the derivative are square integrable on the product of
the two time intervals and the pipe. Integrate the earlier time first. -/
private lemma work_integrable [IsFiniteMeasure μ] {ν : Measure Space3} [SFinite ν]
    {z : V} {d : RealFlow} (hz : MemLp z 2 ν) (hd : MemLp (Function.uncurry d) 2 (μ.prod ν)) :
    Integrable (fun p : ℝ × Space3 => work μ (z p.2) (fun s => d s p.2) p.1) (μ.prod ν) := by
  have h₁ : MemLp (fun p : (ℝ × Space3) × ℝ => d p.1.1 p.1.2) 2 ((μ.prod ν).prod μ) :=
    hd.comp_fst μ
  have h₂ : MemLp (fun p : (ℝ × Space3) × ℝ => d p.2 p.1.2) 2 ((μ.prod ν).prod μ) :=
    ((hd.comp_measurePreserving Measure.measurePreserving_swap).comp_snd μ).comp_measurePreserving
      (measurePreserving_prodAssoc μ ν μ)
  have hs : MeasurableSet {p : (ℝ × Space3) × ℝ | p.2 < p.1.1} :=
    measurableSet_lt measurable_snd measurable_fst.fst
  have htri : Integrable (fun p : (ℝ × Space3) × ℝ =>
      triangle (fun s => d s p.1.2) p.1.1 p.2) ((μ.prod ν).prod μ) := by
    refine ((pair_integrable h₁ h₂).indicator hs).congr (Eventually.of_forall fun p => ?_)
    simp [triangle, Set.indicator]
  exact (pair_integrable hd (hz.comp_snd μ)).add htri.integral_prod_left

private lemma time_slices [IsFiniteMeasure μ] {ν : Measure Space3} [SFinite ν]
    {d : RealFlow} (hd : MemLp (Function.uncurry d) 2 (μ.prod ν)) :
    ∀ᵐ x ∂ν, Integrable (fun t => d t x) μ := by
  have hs := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  filter_upwards [hd.aestronglyMeasurable.prodMk_right, hs.prod_left_ae] with x hm hi
  exact ((memLp_two_iff_integrable_sq_norm hm).mpr hi).integrable (by norm_num)

variable {L a b : ℝ} {u v d e : RealFlow}

private lemma time_restrict {t : ℝ} (ht : t ≤ b)
    (hd : MemLp (Function.uncurry d) 2 ((volume.restrict (Ioo a b)).prod (pipeMeasure L))) :
    MemLp (Function.uncurry d) 2 ((volume.restrict (Ioo a t)).prod (pipeMeasure L)) := by
  have : SFinite (pipeMeasure L) := by unfold pipeMeasure; infer_instance
  exact hd.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl) le_rfl)

private lemma trace_difference (hu : Trace L a b u d) (hv : Trace L a b v e) :
    Trace L a b (u - v) (d - e) := by
  have : SFinite (pipeMeasure L) := by unfold pipeMeasure; infer_instance
  refine ⟨fun t ht => (hu.1 t ht).sub (hv.1 t ht), hu.2.1.sub hv.2.1, ?_⟩
  intro t ht
  filter_upwards [hu.2.2 t ht, hv.2.2 t ht, time_slices (time_restrict ht.2 hu.2.1),
    time_slices (time_restrict ht.2 hv.2.1)] with x hux hvx hdx hex
  simp only [Pi.sub_apply, hux, hvx, integral_sub hdx hex, add_sub_add_comm]

private lemma pipe_energy {w : V} (hw : MemLp w 2 (pipeMeasure L)) :
    normL2Pipe L w ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂pipeMeasure L := by
  have hn : ‖hw.toLp w‖ = normL2Pipe L w := Lp.norm_toLp w hw
  rw [← hn, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

private lemma work_eq {t : ℝ} (ht : t ≤ b) (hf : Integrable f (volume.restrict (Ioo a b)))
    (z : Space3) :
    work (volume.restrict (Ioo a b)) z f t = inner ℝ (f t) (z + ∫ s in Ioo a t, f s) := by
  rw [work, triangle_left, integral_inner (hf.restrict (s := Iio t)),
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioo, min_eq_left ht, inner_add_right]

/-- The trace equality may have a different spatial null set at each time.
Use it inside the spatial integral, after establishing joint integrability of work. -/
private lemma trace_increment (hab : a ≤ b) (hu : Trace L a b u d) :
    IntegrableOn (fun t => ∫ x, inner ℝ (d t x) (u t x) ∂pipeMeasure L) (Ioo a b) ∧
    normL2Pipe L (u b) ^ 2 - normL2Pipe L (u a) ^ 2 =
      2 * ∫ t in Ioo a b, ∫ x, inner ℝ (d t x) (u t x) ∂pipeMeasure L := by
  have : SFinite (pipeMeasure L) := by unfold pipeMeasure; infer_instance
  have ha := hu.1 a (left_mem_Icc.mpr hab)
  have hb := hu.1 b (right_mem_Icc.mpr hab)
  let m := volume.restrict (Ioo a b)
  let K : ℝ → Space3 → ℝ := fun t x => work m (u a x) (fun s => d s x) t
  have hi : Integrable (Function.uncurry K) (m.prod (pipeMeasure L)) :=
    work_integrable ha hu.2.1
  have he : (fun t => ∫ x, K t x ∂pipeMeasure L) =ᵐ[m]
      (fun t => ∫ x, inner ℝ (d t x) (u t x) ∂pipeMeasure L) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply integral_congr_ae
    filter_upwards [time_slices hu.2.1, hu.2.2 t (Ioo_subset_Icc_self ht)] with x hd hx
    rw [hx]
    exact work_eq ht.2.le hd _
  refine ⟨hi.integral_prod_left.congr he, ?_⟩
  have hia := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hib := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  rw [pipe_energy hb, pipe_energy ha, ← integral_sub hib hia, ← integral_congr_ae he,
    integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [time_slices hu.2.1, hu.2.2 b (right_mem_Icc.mpr hab)] with x hd hx
  rw [hx]
  exact primitive_increment hd _

private lemma energy_of_increment {E G : ℝ → ℝ} (hab : a < b)
    (hi : IntegrableOn G (Ioo a b))
    (he : ∀ t ∈ Icc a b, E t - E a = 2 * ∫ s in Ioo a t, G s) :
    AbsolutelyContinuousOnInterval E a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), deriv E t = 2 * G t := by
  have hG : IntervalIntegrable G volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hi
  let F := fun t => E a + 2 * ∫ s in a..t, G s
  have hF : EqOn F E (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    intro t ht
    dsimp only [F]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, ← he t ht,
      add_comm, sub_add_cancel]
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => E a) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hp := hG.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  refine ⟨(hc.fun_add (hp.const_mul 2)).congr hF, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hG.ae_hasDerivAt_integral]
    with t ht hd
  have hs : Ioo a b ⊆ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self
  have hder : HasDerivAt F (2 * G t) t :=
    ((hd (hs ht) a left_mem_uIcc).const_mul 2).const_add _
  have heq : E =ᶠ[𝓝 t] F := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hst using (hF (hs hst)).symm
  exact (hder.congr_of_eventuallyEq heq).deriv

/-- Absolute continuity and the energy identity for the difference of two time traces. -/
theorem energy_time (hab : a < b) (hu : Trace L a b u d) (hv : Trace L a b v e) :
    let E := fun t => normL2Pipe L (u t - v t) ^ 2
    AbsolutelyContinuousOnInterval E a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        deriv E t = 2 * ∫ x, inner ℝ (d t x - e t x) (u t x - v t x) ∂pipeMeasure L := by
  have hw := trace_difference hu hv
  refine energy_of_increment (E := fun t => normL2Pipe L (u t - v t) ^ 2)
    hab (trace_increment hab.le hw).1 ?_
  intro t ht
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hw' : Trace L a t (u - v) (d - e) :=
    ⟨fun s h => hw.1 s (hs h), time_restrict ht.2 hw.2.1, fun s h => hw.2.2 s (hs h)⟩
  exact (trace_increment ht.1 hw').2

end PipePoiseuille.WeakNS
