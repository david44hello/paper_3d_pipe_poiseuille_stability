-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.KineticDataBuild
public import PipePoiseuille.Proofs.IntegratedProjection

/-!
# Time continuity of the forcing jet norms

On every shorter interval, the witnesses agree almost everywhere with the
restrictions of a single pair on a longer interval. Their squared norms are
therefore indefinite integrals of fixed integrable functions.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology

private def jetTimeNorm {E : Type} [NormedAddCommGroup E] (G : TimeL2 E) (t : ℝ) : ℝ :=
  Real.sqrt (∫ s in (0 : ℝ)..t, ‖G s‖ ^ 2)

private lemma jetTimeNorm_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : TimeL2 E} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᵐ s : ℝ, F s = (Ioo 0 t).indicator G s) :
    jetTimeNorm G t = ‖F‖ := by
  have he : (∫ s in (0 : ℝ)..t, ‖G s‖ ^ 2) = ‖F‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h] with s hs
    rw [real_inner_self_eq_norm_sq, hs]
    by_cases hst : s ∈ Ioo (0 : ℝ) t <;> simp [hst]
  rw [jetTimeNorm, he, Real.sqrt_sq (norm_nonneg _)]

private lemma jetTimeNorm_of_slices {Lz t T : ℝ} {f : RealFlow}
    {F G : TimeL2 (PipeJet Lz)} {dF dG : TimeL2 (PipeSlice Lz)}
    (ht : 0 ≤ t) (htT : t ≤ T) (hf : jetSlices Lz t f F dF) (hg : jetSlices Lz T f G dG) :
    jetTimeNorm G t = ‖F‖ ∧ jetTimeNorm dG t = ‖dF‖ := by
  have h : ∀ᵐ s : ℝ, F s = (Ioo 0 t).indicator G s ∧ dF s = (Ioo 0 t).indicator dG s := by
    filter_upwards [hf, hg] with s hs hs'
    by_cases hst : s ∈ Ioo (0 : ℝ) t
    · have hsT : s ∈ Ioo (0 : ℝ) T := ⟨hst.1, hst.2.trans_le htT⟩
      rw [ite_eq_left hst] at hs
      rw [ite_eq_left hsT] at hs'
      rw [indicator_of_mem hst, indicator_of_mem hst]
      refine ⟨PiLp.ext fun i => Lp.ext ?_, Lp.ext ?_⟩
      · filter_upwards [hs.1 i, hs'.1 i] with x hx hx' using hx.trans hx'.symm
      · filter_upwards [hs.2, hs'.2] with x hx hx' using hx.trans hx'.symm
    · simpa only [ite_eq_right hst, indicator_of_notMem hst] using hs
  exact ⟨jetTimeNorm_eq ht (h.mono fun _ hs => hs.1),
    jetTimeNorm_eq ht (h.mono fun _ hs => hs.2)⟩

private lemma jetTimeNorm_continuousOn {E : Type} [NormedAddCommGroup E] {Tmax : ℝ}
    (F : ℝ → TimeL2 E)
    (h : ∀ t ∈ Ioo (0 : ℝ) Tmax, ∀ T ∈ Ioo (0 : ℝ) Tmax, t ≤ T → jetTimeNorm (F T) t = ‖F t‖) :
    ContinuousOn (fun t => jetTimeNorm (F t) t) (Ico 0 Tmax) := by
  intro t ht
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  have hmem : T ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1.trans_lt htT, hT⟩
  have hint : Integrable (fun s => ‖F T s‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (F T))
  have hc : Continuous (jetTimeNorm (F T)) :=
    (intervalIntegral.continuous_primitive (fun _ _ => hint.intervalIntegrable) 0).sqrt
  refine hc.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with s hs hsT
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp [jetTimeNorm]
  · have hs' : s ∈ Ioo (0 : ℝ) Tmax := ⟨hs0, hs.2⟩
    exact (h s hs' s hs' le_rfl).trans (h s hs' T hmem hsT.le).symm

/-- Both time norms of the forcing slices are continuous up to time zero and
independent of the witnesses chosen on each interval. -/
theorem high_jet_time {Lz μ Tmax : ℝ} {u : RealFlow}
    (hh : ∀ T ∈ Ioo (0 : ℝ) Tmax, ∃ (F : TimeL2 (PipeJet Lz)) (dF : TimeL2 (PipeSlice Lz)),
      jetSlices Lz T (forcingField Lz μ u) F dF) :
    ∃ p q : ℝ → ℝ, ContinuousOn p (Ico 0 Tmax) ∧ ContinuousOn q (Ico 0 Tmax) ∧
      p 0 = 0 ∧ q 0 = 0 ∧ (∀ t ∈ Ico 0 Tmax, 0 ≤ p t ∧ 0 ≤ q t) ∧
      ∀ T ∈ Ioo (0 : ℝ) Tmax, ∀ (F : TimeL2 (PipeJet Lz)) (dF : TimeL2 (PipeSlice Lz)),
        jetSlices Lz T (forcingField Lz μ u) F dF → p T = ‖F‖ ∧ q T = ‖dF‖ := by
  choose! F dF hF using hh
  refine ⟨fun t => jetTimeNorm (F t) t, fun t => jetTimeNorm (dF t) t,
    jetTimeNorm_continuousOn F ?_, jetTimeNorm_continuousOn dF ?_,
    by simp [jetTimeNorm], by simp [jetTimeNorm],
    fun _ _ => ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩, ?_⟩
  · exact fun t ht T hT htT => (jetTimeNorm_of_slices ht.1.le htT (hF t ht) (hF T hT)).1
  · exact fun t ht T hT htT => (jetTimeNorm_of_slices ht.1.le htT (hF t ht) (hF T hT)).2
  · exact fun T hT _ _ h => jetTimeNorm_of_slices hT.1.le le_rfl h (hF T hT)

end PipePoiseuille
