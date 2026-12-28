-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import PipePoiseuille.Proofs.AppendixUniqueTime

/-!
# Appendix E. A smooth solution as a Sobolev competitor

On a compact interval of positive times we use the time derivative on the
closed tube for the trace. Spatial derivatives on the same tube supply
periodic representatives even when we differentiate a second time.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace WeakNS

variable {L ν T t a b : ℝ} {u₀ : V} {u : RealFlow} {p : ℝ → Space3 → ℝ}

private lemma closed_memLp {E : Type} [NormedAddCommGroup E] {f : Space3 → E}
    (hf : ContinuousOn f closedPipe) : MemLp f 2 (pipeMeasure L) :=
  (memLp_two_iff_integrable_sq_norm
    ((hf.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable L))).mpr
    (continuous_pipe_integrable (hf.norm.pow 2))

private lemma time_rate {w : Field} (hw : ContDiffOn ℝ ∞ w (closedTube T))
    (ht : t ∈ Ioo 0 T) {x : Space3} (hx : x ∈ PipeOpen) :
    HasDerivAt (fun s => w (s, x)) (alongWithin T Tdirection w (t, x)) t := by
  rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩]
  exact tube_rate (hw.mono (tube_sub_closedTube T)) (p := (t, x)) ⟨ht, hx⟩

private lemma smooth_trace {w : Field} (hw : ContDiffOn ℝ ∞ w (closedTube T))
    (hsub : Icc a b ⊆ Ioo 0 T) (hab : a < b) :
    Trace L a b (timeSlice w) (timeSlice (alongWithin T Tdirection w)) := by
  have hd := (alongWithin_smooth hw Tdirection).continuousOn
  refine ⟨fun s hs => closed_memLp ?_, ?_, ?_⟩
  · exact hw.continuousOn.comp (f := fun x => (s, x)) (continuousOn_const.prodMk continuousOn_id)
      fun _ hx => ⟨hsub hs, hx⟩
  · unfold pipeMeasure
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hm := measurableSet_Ioo (a := a) (b := b) |>.prod (fund_measurable L)
    exact (memLp_indicator_iff_restrict hm.nullMeasurableSet).mp
      (slab_memLp_of_continuousOn (hd.mono (Set.prod_mono hsub Subset.rfl)))
  · intro s hs
    filter_upwards [ae_restrict_mem (fund_measurable L)] with x hx
    have hseg : uIcc a s ⊆ Ioo 0 T :=
      (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hs).trans hsub
    have hc : ContinuousOn (fun r => alongWithin T Tdirection w (r, x)) (uIcc a s) :=
      hd.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr =>
        ⟨hseg hr, open_sub_closed hx.1⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1, add_comm,
      ← sub_eq_iff_eq_add]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => time_rate hw (hseg hr) hx.1) hc.intervalIntegrable).symm

/-- A pressure slice has the classical gradient almost everywhere. -/
private lemma smooth_pressure {q : Space3 → ℝ} (hL : 0 < L)
    (hq : ContDiffOn ℝ ∞ q closedPipe) (hp : IsAxialPeriodic L q) :
    InH1Pipe L q ∧ grad L q =ᵐ[pipeMeasure L] grad3R q := by
  let D (i : Fin 3) (x : Space3) := fderivWithin ℝ q closedPipe x (basis3 i)
  have hc (i) : ContinuousOn (D i) closedPipe :=
    ((hq.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have he (i) (x) (hx : x ∈ PipeOpen) : partial3 i q x = D i x := by
    unfold D partial3
    rw [fderivWithin_of_mem_nhds
      (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hw (i) : HasWeakDerivPipe L i q (D i) := by
    refine ⟨closed_memLp hq.continuousOn, closed_memLp (hc i), fun φ hφ => ?_⟩
    have h := scalar_classical hL hq.continuousOn
      ((hq.mono open_sub_closed).differentiableOn (by simp)) (hc i) (he i) (fun x _ => hp x)
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg, ← integral_complex_ofReal, ← integral_complex_ofReal]
    simpa only [smul_eq_mul, Complex.real_smul, Complex.ofReal_mul] using h.2.2 φ hφ
  refine ⟨⟨(hw 0).1, fun i => ⟨_, hw i⟩⟩, ?_⟩
  have hd (i) : ∀ᵐ x ∂pipeMeasure L, weakDerivPipe L i q x = D i x := by
    have hex : ∃ g, HasWeakDerivPipe L i q g := ⟨_, hw i⟩
    apply weak_unique hL _ (hw i)
    rw [weakDerivPipe, dite_eq_left hex]
    exact hex.choose_spec
  filter_upwards [ae_all_iff.mpr hd, ae_restrict_mem (fund_measurable L)] with x hdx hx
  ext i
  exact (hdx i).trans (he i x hx.1).symm

/-- A smooth spatial representative can itself be differentiated on the closed tube. -/
private lemma smooth_axis {w : Field} (hL : 0 < L) (hw : ContDiffOn ℝ ∞ w (closedTube T))
    (ht : t ∈ Ioo 0 T) (hp : ∀ x ∈ PipeOpen, w (t, shiftZ L x) = w (t, x)) (i : Fin 3) :
    HasWeakDerivPipe L i (timeSlice w t) (timeSlice (alongWithin T (axisDir i) w) t) ∧
    EqOn (timeSlice (alongWithin T (axisDir i) w) t) (partial3 i (timeSlice w t)) PipeOpen := by
  have he (x : Space3) (hx : x ∈ PipeOpen) : partial3 i (timeSlice w t) x =
      alongWithin T (axisDir i) w (t, x) := by
    rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩]
    exact axis_slice (hw.mono (tube_sub_closedTube T)) (p := (t, x)) ⟨ht, hx⟩ i
  have hs {g : Field} (hg : ContDiffOn ℝ ∞ g (closedTube T)) :
      ContDiffOn ℝ ∞ (timeSlice g t) closedPipe :=
    hg.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  exact ⟨real_vector_classical hL (hs hw).continuousOn
    ((hs hw).mono open_sub_closed |>.differentiableOn (by simp))
    (hs (alongWithin_smooth hw (axisDir i))).continuousOn he hp, fun x hx => (he x hx).symm⟩

private lemma smooth_spatial {w : Field} (hL : 0 < L) (hw : ContDiffOn ℝ ∞ w (closedTube T))
    (ht : t ∈ Ioo 0 T) (hp : IsAxialPeriodic L (timeSlice w t)) :
    ∀ᵐ x ∂pipeMeasure L, (∀ i, weakDerivPipe L i (timeSlice w t) x = partial3 i (timeSlice w t) x) ∧
      weakLapPipe L (timeSlice w t) x = lap3R (timeSlice w t) x := by
  let D (i : Fin 3) := alongWithin T (axisDir i) w
  have hfirst := smooth_axis hL hw ht (fun x _ => hp x)
  have h₁ (i) := real_weakDerivPipe_eq_ae hL (hfirst i).1
  have h₂ (i) : ∀ᵐ x ∂pipeMeasure L, weakDerivPipe L i (weakDerivPipe L i (timeSlice w t)) x =
      alongWithin T (axisDir i) (D i) (t, x) := by
    have he := (hfirst i).2
    have hper (x : Space3) (hx : x ∈ PipeOpen) : D i (t, shiftZ L x) = D i (t, x) :=
      (he (show shiftZ L x ∈ PipeOpen from hx)).trans
        ((partial3_periodic hp i x).trans (he hx).symm)
    have hsecond := (smooth_axis hL (alongWithin_smooth hw (axisDir i)) ht hper i).1
    exact real_weakDerivPipe_eq_ae hL (weak_congr hsecond (h₁ i).symm (ae_of_all _ fun _ => rfl))
  filter_upwards [ae_all_iff.mpr h₁, ae_all_iff.mpr h₂,
    ae_restrict_mem (fund_measurable L)] with x hx₁ hx₂ hx
  refine ⟨fun i => (hx₁ i).trans ((hfirst i).2 hx.1), ?_⟩
  exact (Finset.sum_congr rfl fun i _ => hx₂ i).trans
    (lapWithin_eq hw (p := (t, x)) ⟨ht, hx.1⟩)

/-- Every compact positive time interval admits a common trace and momentum derivative. -/
theorem smooth_on (hL : 0 < L) (hu : IsStrongPertNSSolOn L ν u₀ T u p)
    (ha : 0 < a) (hb : b < T) (hab : a < b) :
    ∃ d : RealFlow, Trace L a b u d ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), At L ν (u t) (d t) (p t) (-adv L (u t) (u t)) := by
  obtain ⟨_, hσ, _, _, _, hreg, hjoint, heq⟩ := hu
  let U : Field := Function.uncurry u
  have hU : ContDiffOn ℝ ∞ U (closedTube T) := hjoint.1
  have hsub : Icc a b ⊆ Ioo 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  refine ⟨timeSlice (alongWithin T Tdirection U), smooth_trace hU hsub hab, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := hsub (Ioo_subset_Icc_self ht)
  obtain ⟨_, hper, _, hp, _⟩ := hreg t ht'.1 ht'.2
  obtain ⟨h₂, _, hq⟩ := hjoint.2 t ht'
  obtain ⟨h₁, hg⟩ := smooth_pressure hL hq hp
  refine ⟨hσ t ht'.1.le ht'.2, h₂, h₁, closed_memLp ?_, ?_⟩
  · exact (alongWithin_smooth hU Tdirection).continuousOn.comp (f := fun x => (t, x))
      (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht', hx⟩
  · filter_upwards [ae_restrict_mem (fund_measurable L), smooth_spatial hL hU ht' hper, hg]
      with x hx hsp hgx
    have hdt : deriv (fun s => u s x) t = timeSlice (alongWithin T Tdirection U) t x :=
      (time_rate hU ht' hx.1).deriv
    have hadv : adv L (u t) (u t) x = advect3R (u t) (u t) x :=
      Finset.sum_congr rfl fun i _ => congrArg (u t x i • ·) (hsp.1 i)
    change (∀ i, weakDerivPipe L i (u t) x = partial3 i (u t) x) ∧
      weakLapPipe L (u t) x = lap3R (u t) x at hsp
    rw [Pi.neg_apply, hadv, ← hdt, hsp.2, hsp.1 2, hgx]
    exact (heq t ht'.1 ht'.2 x hx.1).1

/-- The strong solution's H² norm is continuous at positive times. -/
theorem smooth_H2_cont (hL : 0 < L) (hu : IsStrongPertNSSolOn L ν u₀ T u p) :
    ContinuousOn (fun t => normH2Pipe L (u t)) (Ioo 0 T) := by
  simpa only [one_mul] using (appendix_unique_time hL hu hu 1).2.2.1

end WeakNS
end PipePoiseuille
