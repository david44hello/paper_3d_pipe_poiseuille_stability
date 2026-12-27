-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AxialProjection
public import PipePoiseuille.Proofs.SlabIntegrals

/-!
# Integration of a coordinate derivative on the pipe

Horizontal lines meet the wall at the ends of a chord. Vertical lines
have periodic endpoints. A flux with the corresponding equal end values
therefore integrates to zero in either case.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

def sliceMap (i : Fin 3) : Horizontal × ℝ ≃ᵐ Space3 :=
  (MeasurableEquiv.prodComm : Horizontal × ℝ ≃ᵐ ℝ × Horizontal).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

lemma slice_preserving (i : Fin 3) : MeasurePreserving (sliceMap i) := by
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : Horizontal × ℝ ≃ᵐ ℝ × Horizontal) :=
    Measure.measurePreserving_swap
  have hi := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm _
  have hl := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm _
  exact hs.trans (hi.trans hl)

lemma slice_coordinates (i : Fin 3) (y : Horizontal) (r : ℝ) :
    sliceMap i (y,r) =
      ![mkSpace3 r (y 0) (y 1), mkSpace3 (y 0) r (y 1), mkSpace3 (y 0) (y 1) r] i := by
  ext j
  fin_cases i <;> fin_cases j <;> rfl

lemma slice_derivative (i : Fin 3) (y : Horizontal) (r : ℝ) :
    HasDerivAt (fun t => sliceMap i (y,t)) (basis3 i) r := by
  have he : (fun t => sliceMap i (y,t)) = (fun t : ℝ => sliceMap i (y,0) + t • basis3 i) := by
    ext t j
    rw [slice_coordinates,slice_coordinates]
    fin_cases i <;> fin_cases j <;> simp [basis3,mkSpace3]
  rw [he]
  simpa using (((hasDerivAt_id' r).smul_const (basis3 i)).const_add (sliceMap i (y,0)))

def SectionEnds (Lz : ℝ) (f : Space3 → ℝ) (g : ℝ → Space3) : Prop :=
  (∀ r, g r ∉ PipeFund Lz) ∨ ∃ a b : ℝ, a ≤ b ∧ (∀ r, g r ∈ PipeFund Lz ↔ r ∈ Ioo a b) ∧
    MapsTo g (Icc a b) closedPipe ∧ f (g a) = f (g b)

lemma chord_ends {Lz k z : ℝ} {g : ℝ → Space3} {f : Space3 → ℝ}
    (hw : ∀ x, radSq3 x = 1 → f x = 0)
    (hr : ∀ r, radSq3 (g r) = r ^ 2 + k ^ 2) (hz : ∀ r, g r 2 = z) :
    SectionEnds Lz f g := by
  by_cases ha : ∃ r, g r ∈ PipeFund Lz
  · obtain ⟨t,ht⟩ := ha
    have htz : 0 < z ∧ z < Lz := by rw [← hz t]; exact ht.2
    have ht' : radSq3 (g t) < 1 := ht.1
    rw [hr] at ht'
    let a := Real.sqrt (1 - k ^ 2)
    have hp : 0 ≤ a := Real.sqrt_nonneg _
    have he : a ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg t])
    right
    refine ⟨-a,a,neg_le_self hp,?_,?_,?_⟩
    · intro r
      change radSq3 (g r) < 1 ∧ 0 < g r 2 ∧ g r 2 < Lz ↔ -a < r ∧ r < a
      rw [hr,hz,and_iff_left htz]
      constructor
      · intro h
        constructor <;> nlinarith
      · intro h
        nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < r + a by linarith [h.1])]
    · intro r h
      change radSq3 (g r) ≤ 1
      rw [hr]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ r + a by linarith [h.1])]
    · rw [hw _ (by rw [hr]; nlinarith), hw _ (by rw [hr]; linarith)]
  · exact Or.inl (not_exists.mp ha)

lemma section_ends {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → ℝ}
    (hw : ∀ x, radSq3 x = 1 → f x = 0) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x)
    (i : Fin 3) (y : Horizontal) : SectionEnds Lz f (fun t => sliceMap i (y,t)) := by
  simp_rw [slice_coordinates]
  fin_cases i
  · exact chord_ends (k := y 0) (z := y 1) hw (fun r => rfl) (fun r => rfl)
  · exact chord_ends (k := y 0) (z := y 1) hw (fun r => add_comm _ _) (fun r => rfl)
  · change SectionEnds Lz f (fun r => mkSpace3 (y 0) (y 1) r)
    by_cases hy : y 0 ^ 2 + y 1 ^ 2 < 1
    · refine Or.inr ⟨0,Lz,hL.le,fun r => ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩,fun _ _ => hy.le,?_⟩
      have h := hp (mkSpace3 (y 0) (y 1) 0) hy
      change f (mkSpace3 (y 0) (y 1) (0 + Lz)) = _ at h
      rw [zero_add] at h
      exact h.symm
    · exact Or.inl (fun _ h => hy h.1)

theorem pipe_derivative_zero {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → ℝ}
    (hw : ∀ x, radSq3 x = 1 → f x = 0) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x)
    (hc : ContinuousOn f closedPipe) (hd : DifferentiableOn ℝ f PipeOpen)
    (i : Fin 3) (hi : Integrable (partial3 i f) (pipeMeasure Lz)) :
    (∫ x, partial3 i f x ∂pipeMeasure Lz) = 0 := by
  let F := (PipeFund Lz).indicator (partial3 i f)
  have hF : Integrable F := (integrable_indicator_iff (fund_measurable Lz)).mpr hi
  have hg := ((slice_preserving i).integrable_comp hF.aestronglyMeasurable).mpr hF
  unfold pipeMeasure
  rw [← integral_indicator (fund_measurable Lz),
    ← (slice_preserving i).integral_comp (sliceMap i).measurableEmbedding F]
  change (∫ x, (F ∘ sliceMap i) x ∂(volume.prod volume)) = 0
  rw [integral_prod _ hg]
  apply integral_eq_zero_of_ae
  filter_upwards [hg.prod_right_ae] with y hy
  let g := fun t => sliceMap i (y,t)
  change (∫ t, F (g t)) = 0
  rcases section_ends hL hw hp i y with he|⟨a,b,hab,he,hm,hwall⟩
  · exact integral_eq_zero_of_ae (ae_of_all _ fun t => indicator_of_notMem (he t) _)
  let d := fun t => partial3 i f (g t)
  have heq : (fun t => F (g t)) = (Ioo a b).indicator d := by
    funext t
    change (PipeFund Lz).indicator _ (sliceMap i (y,t)) = _
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ((he t).mpr ht),indicator_of_mem ht]
    · rw [indicator_of_notMem (mt (he t).mp ht),indicator_of_notMem ht]
  change Integrable (fun t => F (g t)) at hy
  rw [heq] at hy
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    ((integrable_indicator_iff measurableSet_Ioo).mp hy)
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (slice_derivative i y t).continuousAt
  have hder (t) (ht : t ∈ Ioo a b) : HasDerivAt (f ∘ g) (d t) t :=
    (hd.differentiableAt (pipeOpen_isOpen.mem_nhds (show g t ∈ PipeOpen from
      ((he t).mpr ht).1))).hasFDerivAt.comp_hasDerivAt _ (slice_derivative i y t)
  rw [heq,integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc.comp hcont.continuousOn hm) hder hint]
  exact sub_eq_zero.mpr hwall.symm

lemma continuous_pipe_integrable {Lz : ℝ} {f : Space3 → ℝ} (hf : ContinuousOn f closedPipe) :
    Integrable f (pipeMeasure Lz) := by
  let K := closedPipe ∩ {x : Space3 | x 2 ∈ Icc 0 Lz}
  have hc : IsClosed K := by
    refine IsClosed.inter (isClosed_le ?_ continuous_const) (isClosed_Icc.preimage ?_)
    · unfold radSq3
      fun_prop
    · fun_prop
  have hb : K ⊆ Metric.closedBall (0 : Space3) (Real.sqrt (1 + Lz ^ 2)) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    exact add_le_add hx.1 (pow_le_pow_left₀ hx.2.1 hx.2.2 _)
  have hK := (isCompact_closedBall _ _).of_isClosed_subset hc hb
  exact ((hf.mono inter_subset_left).integrableOn_compact hK).mono_set
    (fun x hx => ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩)

lemma smooth_partial_integrable {Lz : ℝ} {f : Space3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (i : Fin 3) :
    Integrable (partial3 i f) (pipeMeasure Lz) := by
  have hc := (hf.continuousOn_fderivWithin closedPipe_unique (by simp)).clm_apply
    (continuousOn_const (c := basis3 i))
  apply (continuous_pipe_integrable hc).congr
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds
    (show x ∈ PipeOpen from hx.1)) open_sub_closed)]
  rfl

end PipePoiseuille
