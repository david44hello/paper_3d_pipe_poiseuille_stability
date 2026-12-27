-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.KineticSlabs
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.Compact

/-!
# Running essential supremum of the forcing

On positive time intervals the spatial energy changes by twice the work of the
time derivative. Both factors in the work are in time L² down to zero, so the
primitive gives a continuous extension without identifying an initial slice.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

private def jetEnergy (Lz : ℝ) (w : Field) (t : ℝ) : ℝ :=
  ∫ x, ‖w (t, x)‖ ^ 2 ∂pipeMeasure Lz

private def jetWork (Lz : ℝ) (w : Field) (t : ℝ) : ℝ :=
  ∫ x, inner ℝ (along Tdirection w (t, x)) (w (t, x)) ∂pipeMeasure Lz

private lemma jetEnergy_increment {Lz Tmax b c : ℝ} {w : Field}
    (hw : ContDiffOn ℝ ∞ w (closedTube Tmax))
    (hb : 0 < b) (hbc : b ≤ c) (hc : c < Tmax) :
    (∫ t in b..c, jetWork Lz w t) = (jetEnergy Lz w c - jetEnergy Lz w b) / 2 := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hsub : Icc b c ⊆ Ioo 0 Tmax := fun _ ht => ⟨hb.trans_le ht.1, ht.2.trans_lt hc⟩
  have hsq (t : ℝ) (ht : t ∈ Icc b c) :
      Integrable (fun x => ‖w (t, x)‖ ^ 2) (pipeMeasure Lz) :=
    continuous_pipe_integrable ((hw.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨hsub ht, hx⟩)).norm.pow 2)
  have hi : Integrable (fun p => inner ℝ (along Tdirection w p) (w p))
      ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) := by
    unfold pipeMeasure
    rw [Measure.prod_restrict]
    have hcont := (alongWithin_smooth hw Tdirection).continuousOn.inner (𝕜 := ℝ) hw.continuousOn
    have hbox := hcont.mono (Set.prod_mono hsub
      (inter_subset_left (s := closedPipe) (t := {x : Space3 | 0 ≤ x 2 ∧ x 2 ≤ Lz})))
    have hboxInt := hbox.integrableOn_compact (μ := volume.prod volume) (slabBox_compact b c Lz)
    refine (hboxInt.mono_set (s := Ioo b c ×ˢ PipeFund Lz) (fun _ hp =>
      ⟨Ioo_subset_Icc_self hp.1, open_sub_closed hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩)).congr_fun
      ?_ (measurableSet_Ioo.prod (fund_measurable Lz))
    intro p hp
    dsimp only
    rw [alongWithin_eq_along (p := p) ⟨hsub (Ioo_subset_Icc_self hp.1), hp.2.1⟩]
  have h := time_work (hw.mono (tube_sub_closedTube Tmax)) hb hbc hc hi
    (hsq b (left_mem_Icc.mpr hbc)) (hsq c (right_mem_Icc.mpr hbc))
  rw [integral_prod _ hi] at h
  rw [intervalIntegral.integral_of_le hbc, integral_Ioc_eq_integral_Ioo]
  exact h

private lemma jetWork_integrable {Lz T Tmax : ℝ} {w : Field} {f : RealFlow}
    (hw : ContDiffOn ℝ ∞ w (Tube Tmax))
    (he : ∀ t ∈ Ioo 0 Tmax, ∀ x ∈ PipeOpen, f t x = w (t, x)) (hT : T ∈ Ioo 0 Tmax)
    {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (PipeSlice Lz)} (hj : jetSlices Lz T f F dF) :
    IntervalIntegrable (jetWork Lz w) volume 0 T := by
  let proj : PipeJet Lz →L[ℝ] PipeSlice Lz := PiLp.proj 2 (fun _ : JetIndex => PipeSlice Lz) none
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.1.le]
  refine (L2.integrable_inner (𝕜 := ℝ) dF (proj.compLp F)).integrableOn.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hj,
    ae_restrict_of_ae (proj.coeFn_compLp F)] with t ht hjt hproj
  have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  simp only [ht, ↓reduceIte] at hjt
  rw [hproj, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (fund_measurable Lz), hjt.1 none, hjt.2] with x hx hF hdF
  have hder : (fun s => f s x) =ᶠ[𝓝 t] fun s => w (s, x) := by
    filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs using he s hs x hx.1
  change inner ℝ (dF t x) (F t none x) = _
  change F t none x = f t x at hF
  rw [hdF, hder.deriv_eq, (tube_rate hw (p := (t, x)) ⟨htm, hx.1⟩).deriv,
    hF, he t htm x hx.1]

/-- Subtracting the primitive leaves a constant on the positive time interval.
Use this same constant to extend the square root of the energy to time zero. -/
private lemma jetEnergy_extension {Lz Tmax : ℝ} {w : Field}
    (hpos : 0 < Tmax) (hw : ContDiffOn ℝ ∞ w (closedTube Tmax))
    (hi : ∀ T ∈ Ioo 0 Tmax, IntervalIntegrable (jetWork Lz w) volume 0 T) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ico 0 Tmax) ∧ (∀ t, 0 ≤ f t) ∧
      ∀ t ∈ Ioo 0 Tmax, f t = Real.sqrt (jetEnergy Lz w t) := by
  let G (t : ℝ) := ∫ s in (0 : ℝ)..t, jetWork Lz w s
  have hG : ContinuousOn G (Ico 0 Tmax) := by
    intro t ht
    obtain ⟨T, htT, hT⟩ := exists_between ht.2
    have hT0 := ht.1.trans_lt htT
    have hc : ContinuousOn G (Icc 0 T) :=
      (intervalIntegral.continuousOn_primitive_interval
        ((intervalIntegrable_iff').mp (hi T ⟨hT0, hT⟩))).mono (by rw [uIcc_of_le hT0.le])
    refine (hc t ⟨ht.1, htT.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htT)] with s hs hst
    exact ⟨hs.1, le_of_lt hst⟩
  let C (t : ℝ) := jetEnergy Lz w t - 2 * G t
  have hC (b c : ℝ) (hb : b ∈ Ioo 0 Tmax) (hc : c ∈ Ioo 0 Tmax) (hbc : b ≤ c) :
      C b = C c := by
    have h : G c - G b = (jetEnergy Lz w c - jetEnergy Lz w b) / 2 :=
      (intervalIntegral.integral_interval_sub_left (hi c hc) (hi b hb)).trans
        (jetEnergy_increment hw hb.1 hbc hc.2)
    unfold C
    linarith only [h]
  obtain ⟨a, ha⟩ := nonempty_Ioo.mpr hpos
  refine ⟨fun t => Real.sqrt (C a + 2 * G t),
    (continuousOn_const.add (continuousOn_const.mul hG)).sqrt, fun _ => Real.sqrt_nonneg _,
    fun t ht => ?_⟩
  have heq : C a = C t := (le_total a t).elim (hC a t ha ht) (fun h => (hC t a ht ha h).symm)
  dsimp only
  rw [heq, show C t = jetEnergy Lz w t - 2 * G t from rfl, sub_add_cancel]

/-- Capping the time argument at the moving endpoint realizes every running
supremum as a supremum over the same compact interval. -/
private lemma jet_running_continuous {Tmax : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Ico 0 Tmax)) :
    ContinuousOn (fun T => sSup (f '' Icc 0 T)) (Ico 0 Tmax) := by
  let g (T : Ico (0 : ℝ) Tmax) (s : ℝ) := f (min T.val (max 0 s))
  have hg : Continuous (Function.uncurry g) :=
    hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).inf
      (continuous_const.sup continuous_snd)) fun p =>
        ⟨le_min p.1.property.1 (le_max_left _ _), (min_le_left _ _).trans_lt p.1.property.2⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (isCompact_Icc.continuous_sSup (f := g) (K := Icc 0 Tmax) hg).congr ?_
  intro T
  change sSup (g T '' Icc 0 Tmax) = sSup (f '' Icc 0 T.val)
  congr 1
  ext y
  constructor
  · rintro ⟨s, _, rfl⟩
    exact ⟨_, ⟨le_min T.property.1 (le_max_left 0 s), min_le_left _ _⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨hs.1, hs.2.trans T.property.2.le⟩, by
      unfold g
      rw [max_eq_right hs.1, min_eq_right hs.2]⟩

/-- The continuous norm on the closed interval determines the essential
supremum of any representative that vanishes outside the open interval. -/
private lemma jet_running_eq {E : Type} [NormedAddCommGroup E] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T)) (hn : 0 ≤ f 0)
    {v : ℝ → E} (hv : ∀ᵐ t : ℝ, ‖v t‖ = (Ioo 0 T).indicator f t) :
    sSup (f '' Icc 0 T) = (eLpNormEssSup v volume).toReal := by
  have hb := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hm : f 0 ∈ f '' Icc 0 T := mem_image_of_mem f (left_mem_Icc.mpr hT.le)
  have hnn := hn.trans (le_csSup hb hm)
  have hu : eLpNormEssSup v volume ≤ ENNReal.ofReal (sSup (f '' Icc 0 T)) := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hv] with t ht
    rw [ht]
    by_cases h : t ∈ Ioo 0 T
    · rw [indicator_of_mem h]
      exact le_csSup hb (mem_image_of_mem f (Ioo_subset_Icc_self h))
    · rw [indicator_of_notMem h]
      exact hnn
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  refine le_antisymm ?_ ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
    (ENNReal.toReal_ofReal hnn))
  let M := (eLpNormEssSup v volume).toReal
  have hae : (fun t => min (f t) M) =ᵐ[volume.restrict (Icc 0 T)] f := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hv,
      ae_restrict_of_ae (ae_le_eLpNormEssSup (f := v) (μ := volume))] with t ht hvt hle
    rw [indicator_of_mem ht] at hvt
    apply min_eq_left
    rw [← hvt, ← ENNReal.toReal_ofReal (norm_nonneg (v t))]
    exact ENNReal.toReal_mono hfin (by simpa [ofReal_norm] using hle)
  have he := Measure.eqOn_Icc_of_ae_eq volume hT.ne hae (hc.inf continuousOn_const) hc
  refine csSup_le ⟨_, hm⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact min_eq_left_iff.mp (he ht)

/-- A single continuous running supremum represents the essential supremum of
the zeroth forcing jet for every choice of the truncated signals. -/
theorem high_jet_sup {Lz μ ν Tmax : ℝ} {u : RealFlow} {u₀ : Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hh : ∀ T ∈ Ioo (0 : ℝ) Tmax, ∃ (F : TimeL2 (PipeJet Lz)) (dF : TimeL2 (PipeSlice Lz)),
      jetSlices Lz T (forcingField Lz μ u) F dF) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Ico 0 Tmax) ∧ (∀ t ∈ Ico 0 Tmax, 0 ≤ p t) ∧
      ∀ T ∈ Ioo (0 : ℝ) Tmax, ∀ (F : TimeL2 (PipeJet Lz)) (dF : TimeL2 (PipeSlice Lz)),
        jetSlices Lz T (forcingField Lz μ u) F dF →
          p T = (eLpNormEssSup (fun t => F t none) volume).toReal := by
  have hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) :=
    hs.2.2.2.2.2.2.1.1
  let w : Field := fun p => -forcingWithin Lz μ Tmax u p
  have hw : ContDiffOn ℝ ∞ w (closedTube Tmax) := (forcingWithin_smooth hL.le hu).neg
  have he (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (x : Space3) (hx : x ∈ PipeOpen) :
      forcingField Lz μ u t x = w (t, x) := by
    unfold w
    rw [forcingWithin_eq hu (p := (t, x)) ⟨ht, hx⟩, neg_neg]
    unfold forcingField nonZeroAxialR weightedConvection fluctuation axialMeanR
    rw [integral_smul, smul_comm, ← smul_sub]
    rfl
  have hi (T : ℝ) (hT : T ∈ Ioo 0 Tmax) : IntervalIntegrable (jetWork Lz w) volume 0 T := by
    obtain ⟨F, dF, hj⟩ := hh T hT
    exact jetWork_integrable (hw.mono (tube_sub_closedTube Tmax)) he hT hj
  obtain ⟨f, hc, hn, hf⟩ := jetEnergy_extension hs.1 hw hi
  refine ⟨fun T => sSup (f '' Icc 0 T), jet_running_continuous hc, ?_, ?_⟩
  · intro t ht
    have hb := (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Ico_right ht.2))).bddAbove
    exact (hn 0).trans (le_csSup hb (mem_image_of_mem f (left_mem_Icc.mpr ht.1)))
  intro T hT F dF hj
  refine jet_running_eq hT.1 (hc.mono (Icc_subset_Ico_right hT.2)) (hn 0) ?_
  filter_upwards [hj] with t hjt
  by_cases ht : t ∈ Ioo 0 T
  · have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    simp only [ht, ↓reduceIte] at hjt
    have heq : jetEnergy Lz w t = ‖F t none‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (x := F t none), L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (fund_measurable Lz), hjt.1 none] with x hx hFx
      change F t none x = forcingField Lz μ u t x at hFx
      rw [real_inner_self_eq_norm_sq, hFx, he t htm x hx.1]
    rw [indicator_of_mem ht, hf t htm, heq, Real.sqrt_sq (norm_nonneg _)]
  · simp only [ht, ↓reduceIte] at hjt
    simp [hjt.1, indicator_of_notMem ht]

end PipePoiseuille
