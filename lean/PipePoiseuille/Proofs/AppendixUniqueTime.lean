-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.KineticDataBuild
public import PipePoiseuille.Proofs.JetSpace

/-!
# Time regularity for uniqueness in Appendix E

The difference has a continuous L² representative in time through the initial
endpoint. At positive times smooth spatial derivatives represent the weak
derivatives in the H² norm. Its square is integrable down to time zero by
the strong solution hypothesis.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u v : RealFlow} {P Q : ℝ → Space3 → ℝ}

private lemma unique_time_L2 (hu : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    Continuous (fun t : Ico (0 : ℝ) Tmax => (hu.2.1 t t.2.1 t.2.2).2.1.toLp (u t)) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨δ, hδ, h⟩ := hu.2.2.2.1 s s.2.1 s.2.2 ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  exact (normL2Pipe_le_normH1Pipe (Lz := Lz) (u t - u s)).trans_lt
    (h t t.2.1 t.2.2 (by simpa only [Subtype.dist_eq, Real.dist_eq] using ht))

/-- A compact time slab around each positive time supplies a uniform integrable bound. -/
private lemma unique_time_sq {w : Field} {f : RealFlow}
    (hw : ContinuousOn w (closedTube Tmax))
    (ha : ∀ t ∈ Ioo (0 : ℝ) Tmax, f t =ᵐ[pipeMeasure Lz] timeSlice w t) :
    ContinuousOn (fun t => normL2Pipe Lz (f t) ^ 2) (Ioo (0 : ℝ) Tmax) := by
  have hm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) : MemLp (timeSlice w t) 2 (pipeMeasure Lz) := by
    have hc : ContinuousOn (timeSlice w t) closedPipe :=
      hw.comp (f := fun x => (t, x)) (continuousOn_const.prodMk continuousOn_id)
        fun _ hx => ⟨ht, hx⟩
    exact (memLp_two_iff_integrable_sq_norm
      ((hc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hc.norm.pow 2))
  suffices hc : ContinuousOn (fun t => ∫ x, ‖w (t, x)‖ ^ 2 ∂pipeMeasure Lz) (Ioo (0 : ℝ) Tmax) by
    refine hc.congr fun t ht => ?_
    dsimp only
    rw [normL2Pipe_congr_ae (ha t ht), normL2Pipe_sq_eq_integral (hm t ht)]
    rfl
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  intro t ht
  obtain ⟨a, ha₀, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) Tmax := fun _ hs =>
    ⟨ha₀.trans_le hs.1, hs.2.trans_lt hbT⟩
  have hg := hw.norm.pow 2
  obtain ⟨M, hM⟩ := (slabBox_compact a b Lz).exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono hsub Set.inter_subset_left))
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [Icc_mem_nhds hat htb] with s hs
    exact (hm s (hsub hs)).aestronglyMeasurable.norm.pow 2
  · filter_upwards [Icc_mem_nhds hat htb] with s hs
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact hM (s, x) ⟨hs, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩
  · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact (hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs =>
      ⟨hs, open_sub_closed hx.1⟩).continuousAt (isOpen_Ioo.mem_nhds ht)

/-- Identify a spatial derivative both in the open pipe and as a weak derivative. -/
private lemma unique_time_partial {w : Field} {t : ℝ} (hL : 0 < Lz)
    (hw : ContDiffOn ℝ ∞ w (closedTube Tmax)) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hp : ∀ x ∈ PipeOpen, w (t, shiftZ Lz x) = w (t, x)) (i : Fin 3) :
    HasWeakDerivPipe Lz i (timeSlice w t) (timeSlice (alongWithin Tmax (axisDir i) w) t) ∧
    EqOn (timeSlice (alongWithin Tmax (axisDir i) w) t) (partial3 i (timeSlice w t)) PipeOpen := by
  have he (x : Space3) (hx : x ∈ PipeOpen) : partial3 i (timeSlice w t) x =
      alongWithin Tmax (axisDir i) w (t, x) := by
    rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩]
    exact axis_slice (hw.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨ht, hx⟩ i
  have hs {g : Field} (hg : ContDiffOn ℝ ∞ g (closedTube Tmax)) :
      ContDiffOn ℝ ∞ (timeSlice g t) closedPipe :=
    hg.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  exact ⟨real_vector_classical hL (hs hw).continuousOn
    ((hs hw).mono open_sub_closed |>.differentiableOn (by simp))
    (hs (alongWithin_smooth hw (axisDir i))).continuousOn he hp, fun x hx => (he x hx).symm⟩

private lemma unique_time_H2 (hL : 0 < Lz) (hu : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContinuousOn (fun t => normH2Pipe Lz (u t)) (Ioo (0 : ℝ) Tmax) := by
  let U : Field := fun p => u p.1 p.2
  have hU : ContDiffOn ℝ ∞ U (closedTube Tmax) := hu.2.2.2.2.2.2.1.1
  have hp (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) : IsAxialPeriodic Lz (u t) :=
    (hu.2.2.2.2.2.1 t ht.1 ht.2).2.1
  let D (j : Fin 3) := alongWithin Tmax (axisDir j) U
  have hd (j : Fin 3) : ContDiffOn ℝ ∞ (D j) (closedTube Tmax) := alongWithin_smooth hU _
  have hfirst (j : Fin 3) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) :=
    unique_time_partial hL hU ht (fun x _ => hp t ht x) j
  have hval : ContinuousOn (fun t => normL2Pipe Lz (u t) ^ 2) (Ioo (0 : ℝ) Tmax) :=
    unique_time_sq hU.continuousOn (fun _ _ => ae_of_all _ fun _ => rfl)
  have hgrad : ContinuousOn (fun t => normGradL2Pipe Lz (u t)) (Ioo (0 : ℝ) Tmax) := by
    unfold normGradL2Pipe
    exact (continuousOn_finsetSum _ fun j _ => unique_time_sq (hd j).continuousOn
      (fun t ht => real_weakDerivPipe_eq_ae hL (hfirst j t ht).1)).sqrt
  have hhess : ContinuousOn (fun t => normHessL2Pipe Lz (u t)) (Ioo (0 : ℝ) Tmax) := by
    unfold normHessL2Pipe
    refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      unique_time_sq (alongWithin_smooth (hd j) (axisDir i)).continuousOn ?_).sqrt
    intro t ht
    obtain ⟨hw, he⟩ := hfirst j t ht
    have hper (x : Space3) (hx : x ∈ PipeOpen) : D j (t, shiftZ Lz x) = D j (t, x) :=
      (he (show shiftZ Lz x ∈ PipeOpen from hx)).trans
        ((partial3_periodic (hp t ht) j x).trans (he hx).symm)
    have hsecond := (unique_time_partial hL (hd j) ht hper i).1
    exact real_weakDerivPipe_eq_ae hL
      (weak_congr hsecond (real_weakDerivPipe_eq_ae hL hw).symm (ae_of_all _ fun _ => rfl))
  unfold normH2Pipe normH1Pipe
  exact (((hval.add (hgrad.pow 2)).sqrt.pow 2).add (hhess.pow 2)).sqrt

/-- Time hypotheses for the difference energy and a multiple of the H² norm in Appendix E. -/
theorem appendix_unique_time (hL : 0 < Lz) (hu : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hv : IsStrongPertNSSolOn Lz ν u₀ Tmax v Q) (K : ℝ) :
    let E := fun t => normL2Pipe Lz (u t - v t) ^ 2
    let F := fun t => K * normH2Pipe Lz (u t)
    ContinuousOn E (Ico (0 : ℝ) Tmax) ∧ E 0 = 0 ∧
    ContinuousOn F (Ioo (0 : ℝ) Tmax) ∧
    (∀ R ∈ Ioo (0 : ℝ) Tmax, IntegrableOn (fun t => F t ^ 2) (Ioo (0 : ℝ) R)) ∧
    ∀ t ∈ Ico (0 : ℝ) Tmax, E t = 0 → ∀ᵐ x ∂pipeMeasure Lz, u t x = v t x := by
  intro E F
  refine ⟨?_, ?_, continuousOn_const.mul (unique_time_H2 hL hu), ?_, ?_⟩
  · unfold E
    apply ContinuousOn.pow
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((unique_time_L2 hu).sub (unique_time_L2 hv)).norm.congr fun t => ?_
    rw [Pi.sub_apply, ← MemLp.toLp_sub, Lp.norm_toLp]
    rfl
  · have hzero : u 0 - v 0 =ᵐ[pipeMeasure Lz] 0 := by
      filter_upwards [hu.2.2.1, hv.2.2.1] with x hx hy
      exact sub_eq_zero.mpr (hx.trans hy.symm)
    unfold E
    rw [normL2Pipe_congr_ae hzero]
    simp [normL2Pipe, normLpPipe]
  · intro R hR
    simp only [F, mul_pow]
    exact (hu.2.2.2.2.1 R hR.1 hR.2).const_mul (K ^ 2)
  · intro t ht he
    have hm := (hu.2.1 t ht.1 ht.2).2.1.sub (hv.2.1 t ht.1 ht.2).2.1
    have hz : eLpNorm (u t - v t) 2 (pipeMeasure Lz) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp (sq_eq_zero_iff.mp he)).resolve_right hm.eLpNorm_lt_top.ne
    filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).mp hz] with x hx
    exact sub_eq_zero.mp hx

end PipePoiseuille
