-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighComparisons
public import PipePoiseuille.Proofs.PipeSobolevLinf
public import PipePoiseuille.Proofs.DiskMeanSlices
public import PipePoiseuille.Proofs.DiskSource
public import PipePoiseuille.Proofs.DiskDivCommute
public import PipePoiseuille.Proofs.DiskScaling
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Unconditional `L^∞(L²)` and `L²(H¹)` Regularity of the Time Derivative `u_t`

Given a strong perturbed Navier--Stokes solution `u` that is continuous in `H²(Ω_L)` on `[0, Tmax)`,
we establish unconditional `L^∞(0, T; L²(Ω_L))` and `L²(0, T; H¹(Ω_L))` regularity of `u_t`,
together with immediate corollaries for the fluctuation time derivative `dtW`, the weighted
horizontal zero-mode time derivative `q = (e^{αt} P_0 u_h)_t` (including its `t → 0+` bound),
and the axial zero-mode time derivative `b_t = (P_0 u_z)_t`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Elementary Helpers: Nonnegativity, `H²` Boundedness, Smooth Extensions, Parametric Integrals -/

private lemma normGradL2Pipe_nonneg (Lz : ℝ) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : Space3 → F) :
    0 ≤ normGradL2Pipe Lz f := Real.sqrt_nonneg _

private lemma normL2Disk_nonneg {F : Type} [NormedAddCommGroup F] (f : Space2 → F) :
    0 ≤ normL2Disk f := ENNReal.toReal_nonneg

private lemma normGradL2Disk_nonneg {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : Space2 → F) :
    0 ≤ normGradL2Disk f := Real.sqrt_nonneg _

private lemma normH1Disk_nonneg {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : Space2 → F) :
    0 ≤ normH1Disk f := Real.sqrt_nonneg _

private lemma H2_bdd_on_Icc {Lz Tmax T : ℝ} {u : RealFlow}
    (hL : 0 < Lz) (hT : T ∈ Ioo 0 Tmax)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0,
      ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ t ∈ Icc 0 T, normH2Pipe Lz (u t) ≤ M₂ := by
  have hc : UpperSemicontinuousOn (fun t => normH2Pipe Lz (u t)) (Icc 0 T) := by
    intro t₀ h₀ b hb
    obtain ⟨δ, hδ, hclose⟩ := hH2_cont t₀ h₀.1 (h₀.2.trans_lt hT.2)
      (b - normH2Pipe Lz (u t₀)) (sub_pos.mpr hb)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ)]
      with t h hd
    rw [Metric.mem_ball, Real.dist_eq] at hd
    refine (normH2Pipe_le_add_sub hL (hH2_all t h.1 (h.2.trans_lt hT.2))
      (hH2_all t₀ h₀.1 (h₀.2.trans_lt hT.2))).trans_lt ?_
    exact lt_sub_iff_add_lt'.mp (hclose t h.1 (h.2.trans_lt hT.2) hd)
  obtain ⟨M, hM⟩ := hc.bddAbove_of_isCompact isCompact_Icc
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩

private lemma pipe_memLp_closed {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : ContinuousOn f closedPipe) :
    MemLp f 2 (pipeMeasure Lz) :=
  (memLp_two_iff_integrable_sq_norm
    ((hf.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
    (continuous_pipe_integrable (hf.norm.pow 2))

private lemma pipe_cont_integral_contOn {Lz Tmax : ℝ} {g : ℝ × Space3 → ℝ}
    (hg : ContinuousOn g (closedTube Tmax)) :
    ContinuousOn (fun t => ∫ x in PipeFund Lz, g (t, x)) (Ioo 0 Tmax) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  intro t0 ht0
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb : Metric.closedBall t0 ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs =>
    hsub (lt_of_le_of_lt (Metric.mem_closedBall.mp hs) (half_lt_self hδ))
  have hK : IsCompact (Metric.closedBall t0 ε ×ˢ compactPipe Lz) :=
    (isCompact_closedBall t0 ε).prod (compactPipe_isCompact Lz)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono hcb fun _ hx => hx.1))
  have hca : ContinuousAt (fun t => ∫ x, g (t, x) ∂pipeMeasure Lz) t0 := by
    refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs
      have hsm := hcb (Metric.ball_subset_closedBall hs)
      have hsc : ContinuousOn (fun x => g (s, x)) closedPipe :=
        hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hsm, hx⟩
      exact (hsc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM (s, x) ⟨Metric.ball_subset_closedBall hs,
        pipeFund_subset_compactPipe Lz hx⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hcont_t : ContinuousOn (fun s => g (s, x)) (Metric.closedBall t0 ε) :=
        hg.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨hcb hs, open_sub_closed hx.1⟩
      exact hcont_t.continuousAt (Metric.closedBall_mem_nhds t0 hε)
  exact hca.continuousWithinAt

private lemma disk_cont_integral_contOn {Tmax : ℝ} {g : ℝ × Space2 → ℝ}
    (hg : ContinuousOn g (Ioo 0 Tmax ×ˢ ClosedDisk)) :
    ContinuousOn (fun t => ∫ y in Disk, g (t, y)) (Ioo 0 Tmax) := by
  have : IsFiniteMeasure diskMeasure := disk_finite
  intro t0 ht0
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb : Metric.closedBall t0 ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs =>
    hsub (lt_of_le_of_lt (Metric.mem_closedBall.mp hs) (half_lt_self hδ))
  have hK : IsCompact (Metric.closedBall t0 ε ×ˢ ClosedDisk) :=
    (isCompact_closedBall t0 ε).prod closedDisk_compact
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono hcb Subset.rfl))
  have hca : ContinuousAt (fun t => ∫ y, g (t, y) ∂diskMeasure) t0 := by
    refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs
      have hsm := hcb (Metric.ball_subset_closedBall hs)
      have hsc : ContinuousOn (fun y => g (s, y)) ClosedDisk :=
        hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨hsm, hy⟩
      exact (hsc.mono disk_sub_closed).aestronglyMeasurable disk_isOpen.measurableSet
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      exact (hM (s, y) ⟨Metric.ball_subset_closedBall hs, disk_sub_closed hy⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      have hcont_t : ContinuousOn (fun s => g (s, y)) (Metric.closedBall t0 ε) :=
        hg.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨hcb hs, disk_sub_closed hy⟩
      exact hcont_t.continuousAt (Metric.closedBall_mem_nhds t0 hε)
  exact hca.continuousWithinAt

private lemma closedTube_hasDerivAt_time {Tmax : ℝ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ × Space3 → E} (hF : ContDiffOn ℝ ∞ F (closedTube Tmax))
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) {x : Space3} (hx : x ∈ closedPipe) :
    HasDerivAt (fun s => F (s, x)) (fderivWithin ℝ F (closedTube Tmax) (t, x) Tdirection) t := by
  have hd := (hF.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hp : HasDerivAt (fun s : ℝ => (s, x)) Tdirection t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hmem : ∀ᶠ s in 𝓝 t, (s, x) ∈ closedTube Tmax := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ⟨hs, hx⟩
  exact hd.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t hp hmem

private lemma hasDerivAt_pipe_integral {Lz Tmax : ℝ} {F : ℝ × Space3 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (closedTube Tmax)) {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    HasDerivAt (fun s => ∫ x in PipeFund Lz, F (s, x))
      (∫ x in PipeFund Lz, fderivWithin ℝ F (closedTube Tmax) (t, x) Tdirection) t := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  let F' : ℝ → Space3 → ℝ := fun s x => fderivWithin ℝ F (closedTube Tmax) (s, x) Tdirection
  have hF'_sm : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => F' q.1 q.2) (closedTube Tmax) :=
    (hF.fderivWithin (closedTube_unique Tmax) (m := ∞) (by simp)).clm_apply contDiffOn_const
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb : Metric.closedBall t ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs =>
    hsub (lt_of_le_of_lt (Metric.mem_closedBall.mp hs) (half_lt_self hδ))
  have hK : IsCompact (Metric.closedBall t ε ×ˢ compactPipe Lz) :=
    (isCompact_closedBall t ε).prod (compactPipe_isCompact Lz)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hF'_sm.continuousOn.mono (Set.prod_mono hcb fun _ hx => hx.1))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := pipeMeasure Lz)
    (F := fun s x => F (s, x)) (F' := F') (bound := fun _ => max M 0)
    (Metric.ball_mem_nhds t hε) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    have hsm := hcb (Metric.ball_subset_closedBall hs)
    have hsc : ContinuousOn (fun x => F (s, x)) closedPipe :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hsm, hx⟩
    exact (hsc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
  · exact continuous_pipe_integrable
      (hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
  · have hsc : ContinuousOn (F' t) closedPipe :=
      hF'_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩
    exact (hsc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
  · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs
    exact (hM (s, x) ⟨Metric.ball_subset_closedBall hs,
      pipeFund_subset_compactPipe Lz hx⟩).trans (le_max_left M 0)
  · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs
    exact closedTube_hasDerivAt_time hF (hcb (Metric.ball_subset_closedBall hs))
      (open_sub_closed hx.1)

/-- Smooth closed-pipe representative of `x ↦ deriv (fun s => u s x) t` at `t ∈ Ioo 0 Tmax`,
extended by `0` outside `closedPipe` so that `IsAxialPeriodic Lz` holds globally on `Space3`. -/
private def uTimeDerivRep (Tmax : ℝ) (u : RealFlow) (t : ℝ) (x : Space3) : Space3 :=
  if x ∈ closedPipe then alongWithin Tmax Tdirection (fun p => u p.1 p.2) (t, x) else 0

private lemma uTimeDerivRep_props {Lz ν Tmax t : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (ht : t ∈ Ioo 0 Tmax) :
    let v := uTimeDerivRep Tmax u t
    ContDiffOn ℝ ∞ v closedPipe ∧
    IsAxialPeriodic Lz v ∧
    (∀ x, radSq3 x = 1 → v x = 0) ∧
    (∀ x ∈ PipeOpen, v x = deriv (fun s => u s x) t) ∧
    (∀ x ∈ PipeOpen, div3R v x = 0) := by
  intro v
  let U : Field := fun p => u p.1 p.2
  have hU : ContDiffOn ℝ ∞ U (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hY : ContDiffOn ℝ ∞ (alongWithin Tmax Tdirection U) (closedTube Tmax) :=
    alongWithin_smooth hU Tdirection
  have hv_on : ∀ x ∈ closedPipe, v x = alongWithin Tmax Tdirection U (t, x) :=
    fun x hx => ite_eq_left hx
  have hv_der : ∀ x ∈ closedPipe, HasDerivAt (fun s => u s x) (v x) t := fun x hx => by
    rw [hv_on x hx]
    exact closedTube_hasDerivAt_time hU ht hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hY.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩).congr
      fun x hx => hv_on x hx
  · intro x
    by_cases hx : x ∈ closedPipe
    · have hsx : shiftZ Lz x ∈ closedPipe := hx
      have h1 := hv_der (shiftZ Lz x) hsx
      have h2 := hv_der x hx
      have heq : (fun s => u s x) =ᶠ[𝓝 t] fun s => u s (shiftZ Lz x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
        exact ((hs.2.2.2.2.2.1 s hs'.1 hs'.2).2.1 x).symm
      exact (h1.congr_of_eventuallyEq heq).unique h2
    · have hsx : shiftZ Lz x ∉ closedPipe := hx
      simp [v, uTimeDerivRep, hx, hsx]
  · intro x hx
    have h1 := hv_der x hx.le
    have heq : (fun _ : ℝ => (0 : Space3)) =ᶠ[𝓝 t] fun s => u s x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      exact ((hs.2.2.2.2.2.1 s hs'.1 hs'.2).2.2.2.2 x hx).symm
    exact (h1.congr_of_eventuallyEq heq).unique (hasDerivAt_const t (0 : Space3))
  · intro x hx
    exact (hv_der x (open_sub_closed hx)).deriv.symm
  · intro x hx
    have hUo : ContDiffOn ℝ ∞ U (Tube Tmax) := hU.mono (tube_sub_closedTube Tmax)
    have hdivU : ∀ p ∈ Tube Tmax, div3R (timeSlice U p.1) p.2 = 0 := fun p hp =>
      (hs.2.2.2.2.2.2.2 p.1 hp.1.1 hp.1.2 p.2 hp.2).2
    have hdiv_t := tested_div hUo hdivU (some Tdirection) (p := (t, x)) ⟨ht, hx⟩
    have hev : v =ᶠ[𝓝 x] timeSlice (tested (some Tdirection) U) t := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      rw [hv_on y (open_sub_closed hy), alongWithin_eq_along (p := (t, y)) ⟨ht, hy⟩]
      rfl
    have heq_div : div3R v x = div3R (timeSlice (tested (some Tdirection) U) t) x := by
      unfold div3R
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev_i : (fun y => v y i) =ᶠ[𝓝 x] fun y => timeSlice (tested (some Tdirection) U) t y i :=
        hev.mono fun y hy => congrArg (fun w : Space3 => w i) hy
      exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) (hev_i.fderiv_eq (𝕜 := ℝ))
    rw [heq_div, hdiv_t]

private lemma pipe_smooth_inH1 {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv_sm : ContDiffOn ℝ ∞ v closedPipe) (hv_per : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) :
    InH1Pipe Lz v :=
  ⟨pipe_memLp_closed hv_sm.continuousOn, fun i => by
    let di : Space3 → Space3 := fun x => fderivWithin ℝ v closedPipe x (basis3 i)
    have hdi_c : ContinuousOn di closedPipe :=
      ((hv_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply
        contDiffOn_const).continuousOn
    have hdi_eq : ∀ x ∈ PipeOpen, partial3 i v x = di x := fun x hx => by
      unfold di partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx)
        open_sub_closed)]
    exact ⟨di, real_vector_classical hL hv_sm.continuousOn
      ((hv_sm.mono open_sub_closed).differentiableOn (by simp))
      hdi_c hdi_eq hv_per⟩⟩

private lemma uTimeDeriv_inH1 {Lz ν Tmax t : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (ht : t ∈ Ioo 0 Tmax) :
    InH1Pipe Lz (fun x => deriv (fun s => u s x) t) := by
  let v := uTimeDerivRep Tmax u t
  obtain ⟨hv_sm, hv_per, _, hv_eq, _⟩ := uTimeDerivRep_props hs ht
  have hv_H1 := pipe_smooth_inH1 hL hv_sm fun x _ => hv_per x
  have hvy : v =ᵐ[pipeMeasure Lz] fun x => deriv (fun s => u s x) t := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hv_eq x hx.1
  exact ⟨hv_H1.1.ae_eq hvy, fun i => ⟨weakDerivPipe Lz i v,
    weak_congr (real_weak hv_H1 i) hvy EventuallyEq.rfl⟩⟩

private lemma hasWeakDerivPipe_add {Lz : ℝ} {i : Fin 3} {u₁ u₂ g₁ g₂ : Space3 → Space3}
    (h₁ : HasWeakDerivPipe Lz i u₁ g₁) (h₂ : HasWeakDerivPipe Lz i u₂ g₂) :
    HasWeakDerivPipe Lz i (fun x => u₁ x + u₂ x) (fun x => g₁ x + g₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hφp : MemLp (partial3 i φ) 2 (pipeMeasure Lz) :=
    pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz
  have hφ0 : MemLp φ 2 (pipeMeasure Lz) := pipe_continuous_l2 hφ.1.1.continuous Lz
  have hi1 : Integrable (fun x => partial3 i φ x • u₁ x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp (hφp.smul h₁.1)
  have hi2 : Integrable (fun x => partial3 i φ x • u₂ x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp (hφp.smul h₂.1)
  have hg1 : Integrable (fun x => φ x • g₁ x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp (hφ0.smul h₁.2.1)
  have hg2 : Integrable (fun x => φ x • g₂ x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp (hφ0.smul h₂.2.1)
  have hl : (fun x => partial3 i φ x • (u₁ x + u₂ x)) =
      fun x => partial3 i φ x • u₁ x + partial3 i φ x • u₂ x := funext fun _ => smul_add _ _ _
  have hr : (fun x => φ x • (g₁ x + g₂ x)) =
      fun x => φ x • g₁ x + φ x • g₂ x := funext fun _ => smul_add _ _ _
  change (∫ x, partial3 i φ x • (u₁ x + u₂ x) ∂pipeMeasure Lz) =
    -(∫ x, φ x • (g₁ x + g₂ x) ∂pipeMeasure Lz)
  rw [hl, hr, integral_add hi1 hi2, integral_add hg1 hg2]
  have e1 := h₁.2.2 φ hφ
  have e2 := h₂.2.2 φ hφ
  change (∫ x, partial3 i φ x • u₁ x ∂pipeMeasure Lz) = -(∫ x, φ x • g₁ x ∂pipeMeasure Lz) at e1
  change (∫ x, partial3 i φ x • u₂ x ∂pipeMeasure Lz) = -(∫ x, φ x • g₂ x ∂pipeMeasure Lz) at e2
  rw [e1, e2, neg_add]

/-- Smooth closed-pipe `H²` derivative bounds. -/
private lemma smooth_closed_H2_bounds {Lz : ℝ} (hL : 0 < Lz) {g : Space3 → Space3}
    (hg : ContDiffOn ℝ ∞ g closedPipe) (hp : ∀ x ∈ PipeOpen, g (shiftZ Lz x) = g x) :
    normL2Pipe Lz g ≤ normH2Pipe Lz g ∧
    (∀ i : Fin 3, MemLp (partial3 i g) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 i g) ≤ normH2Pipe Lz g) ∧
    (∀ i j : Fin 3, MemLp (partial3 i (partial3 j g)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 i (partial3 j g)) ≤ normH2Pipe Lz g) := by
  let d1 (i : Fin 3) (x : Space3) : Space3 := fderivWithin ℝ g closedPipe x (basis3 i)
  have hd1_sm (i : Fin 3) : ContDiffOn ℝ ∞ (d1 i) closedPipe :=
    (hg.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd1_eq (i : Fin 3) : ∀ x ∈ PipeOpen, partial3 i g x = d1 i x := fun x hx => by
    unfold d1 partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hd1_per (i : Fin 3) : ∀ x ∈ PipeOpen, d1 i (shiftZ Lz x) = d1 i x := fun x hx => by
    have hsx : shiftZ Lz x ∈ PipeOpen := hx
    rw [← hd1_eq i _ hsx, ← hd1_eq i _ hx]
    have hev : (fun y => g (shiftZ Lz y)) =ᶠ[𝓝 x] g := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hp y hy
    have hsh : shiftZ Lz = fun y => y + Lz • basis3 2 := by
      funext y; ext c; fin_cases c <;> simp [shiftZ, mkSpace3, basis3]
    unfold partial3
    rw [← hev.fderiv_eq, hsh, fderiv_comp_add_right]
  have hwk1 (i : Fin 3) : HasWeakDerivPipe Lz i g (d1 i) :=
    real_vector_classical hL hg.continuousOn ((hg.mono open_sub_closed).differentiableOn (by simp))
      (hd1_sm i).continuousOn (hd1_eq i) hp
  have hwd1 (i : Fin 3) : weakDerivPipe Lz i g =ᵐ[pipeMeasure Lz] d1 i :=
    real_weakDerivPipe_eq_ae hL (hwk1 i)
  have hp1_ae (i : Fin 3) : d1 i =ᵐ[pipeMeasure Lz] partial3 i g := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hd1_eq i x hx.1).symm
  have hle1 (i : Fin 3) : normL2Pipe Lz (partial3 i g) ≤ normH2Pipe Lz g := by
    rw [← normL2Pipe_congr_ae (hp1_ae i), ← normL2Pipe_congr_ae (hwd1 i)]
    have h1 : normL2Pipe Lz (weakDerivPipe Lz i g) ≤ normGradL2Pipe Lz g :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => normL2Pipe Lz (weakDerivPipe Lz k g) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact h1.trans ((normGradL2Pipe_le_normH1Pipe g).trans (normH1Pipe_le_normH2Pipe g))
  have h2 (i j : Fin 3) : MemLp (partial3 i (partial3 j g)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 i (partial3 j g)) ≤ normH2Pipe Lz g := by
    let d2 (x : Space3) : Space3 := fderivWithin ℝ (d1 j) closedPipe x (basis3 i)
    have hd2_sm : ContDiffOn ℝ ∞ d2 closedPipe :=
      ((hd1_sm j).fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hd2_eq : ∀ x ∈ PipeOpen, partial3 i (d1 j) x = d2 x := fun x hx => by
      unfold d2 partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hd2_eq' : ∀ x ∈ PipeOpen, partial3 i (partial3 j g) x = d2 x := fun x hx => by
      have hev : partial3 j g =ᶠ[𝓝 x] d1 j := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hd1_eq j y hy
      have hfeq : partial3 i (partial3 j g) x = partial3 i (d1 j) x :=
        congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) (hev.fderiv_eq (𝕜 := ℝ))
      exact hfeq.trans (hd2_eq x hx)
    have hwk2 := real_vector_classical hL (hd1_sm j).continuousOn
      (((hd1_sm j).mono open_sub_closed).differentiableOn (by simp))
      hd2_sm.continuousOn hd2_eq (hd1_per j)
    have hwk2' : HasWeakDerivPipe Lz i (weakDerivPipe Lz j g) d2 :=
      weak_congr hwk2 (hwd1 j).symm EventuallyEq.rfl
    have hwd2 : weakDerivPipe Lz i (weakDerivPipe Lz j g) =ᵐ[pipeMeasure Lz] d2 :=
      real_weakDerivPipe_eq_ae hL hwk2'
    have hp2_ae : d2 =ᵐ[pipeMeasure Lz] partial3 i (partial3 j g) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hd2_eq' x hx.1).symm
    refine ⟨hwk2.2.1.ae_eq hp2_ae, ?_⟩
    rw [← normL2Pipe_congr_ae hp2_ae, ← normL2Pipe_congr_ae hwd2]
    have h_hess : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j g)) ≤ normHessL2Pipe Lz g := by
      apply Real.le_sqrt_of_sq_le
      calc normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j g)) ^ 2
          ≤ ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz k g)) ^ 2 :=
            Finset.single_le_sum (f := fun k => normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz k g)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ l : Fin 3, ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz l (weakDerivPipe Lz k g)) ^ 2 :=
            Finset.single_le_sum (f := fun l => ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz l (weakDerivPipe Lz k g)) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact h_hess.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  exact ⟨(normL2Pipe_le_normH1Pipe g).trans (normH1Pipe_le_normH2Pipe g),
    fun i => ⟨(hwk1 i).2.1.ae_eq (hp1_ae i), hle1 i⟩, h2⟩

/-- Pointwise `L²` bound on `advect3R g h` for smooth `Lz`-periodic `g, h` on `closedPipe`. -/
private lemma advect3R_normL2_le_H2 {Lz : ℝ} (hL : 0 < Lz) {g h : Space3 → Space3}
    (hg : ContDiffOn ℝ ∞ g closedPipe) (hgp : ∀ x ∈ PipeOpen, g (shiftZ Lz x) = g x)
    (hh : ContDiffOn ℝ ∞ h closedPipe) (hhp : ∀ x ∈ PipeOpen, h (shiftZ Lz x) = h x) :
    MemLp (advect3R g h) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (advect3R g h) ≤
      3 * sobolevLinfConst Lz * normH2Pipe Lz g * normH2Pipe Lz h := by
  have hlinf : ∀ x ∈ PipeFund Lz, ‖g x‖ ≤ sobolevLinfConst Lz * normH2Pipe Lz g :=
    fun x hx => sobolev_Linf_of_H2_closed hL hg hgp hx
  obtain ⟨_, hH2_1, _⟩ := smooth_closed_H2_bounds hL hh hhp
  have hCg_nn : 0 ≤ sobolevLinfConst Lz * normH2Pipe Lz g :=
    mul_nonneg (sobolevLinfConst_pos Lz).le (normH2Pipe_nonneg Lz g)
  have hterm_mem (i : Fin 3) : MemLp (fun x => g x i • partial3 i h x) 2 (pipeMeasure Lz) := by
    have hm_g : AEStronglyMeasurable (fun x => g x i) (pipeMeasure Lz) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn
        (hg.continuousOn.mono fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable
        (fund_measurable Lz))
    refine ((hH2_1 i).1.const_smul (sobolevLinfConst Lz * normH2Pipe Lz g)).mono
      (hm_g.smul (hH2_1 i).1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hCg_nn]
    exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (g x) i).trans (hlinf x hx)) (norm_nonneg _)
  have hterm_bd (i : Fin 3) : normL2Pipe Lz (fun x => g x i • partial3 i h x) ≤
      sobolevLinfConst Lz * normH2Pipe Lz g * normH2Pipe Lz h := by
    have hle := Lp.norm_le_mul_norm_of_ae_le_mul (f := (hterm_mem i).toLp _)
      (g := (hH2_1 i).1.toLp _) (c := sobolevLinfConst Lz * normH2Pipe Lz g) (by
        filter_upwards [(hterm_mem i).coeFn_toLp, (hH2_1 i).1.coeFn_toLp,
          ae_restrict_mem (fund_measurable Lz)] with x h1 h2 hx
        rw [h1, h2, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (g x) i).trans (hlinf x hx)) (norm_nonneg _))
    rw [Lp.norm_toLp _ (hterm_mem i), Lp.norm_toLp _ (hH2_1 i).1] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hH2_1 i).2 hCg_nn)
  have hadv_mem : MemLp (advect3R g h) 2 (pipeMeasure Lz) := by
    unfold advect3R
    exact memLp_finsetSum Finset.univ fun i _ => hterm_mem i
  refine ⟨hadv_mem, ?_⟩
  have heq : hadv_mem.toLp (advect3R g h) =
      (hterm_mem 0).toLp _ + (hterm_mem 1).toLp _ + (hterm_mem 2).toLp _ := by
    rw [Lp.ext_iff]
    filter_upwards [hadv_mem.coeFn_toLp,
      Lp.coeFn_add ((hterm_mem 0).toLp _ + (hterm_mem 1).toLp _) ((hterm_mem 2).toLp _),
      Lp.coeFn_add ((hterm_mem 0).toLp _) ((hterm_mem 1).toLp _),
      (hterm_mem 0).coeFn_toLp, (hterm_mem 1).coeFn_toLp, (hterm_mem 2).coeFn_toLp]
      with x h1 ha1 ha2 h0 h1' h2'
    rw [h1, ha1, Pi.add_apply, ha2, Pi.add_apply, h0, h1', h2']
    simp [advect3R, Fin.sum_univ_three]
  have hn : normL2Pipe Lz (advect3R g h) = ‖hadv_mem.toLp (advect3R g h)‖ :=
    (Lp.norm_toLp _ hadv_mem).symm
  rw [hn, heq]
  have htri : ‖(hterm_mem 0).toLp _ + (hterm_mem 1).toLp _ + (hterm_mem 2).toLp _‖ ≤
      ‖(hterm_mem 0).toLp _‖ + ‖(hterm_mem 1).toLp _‖ + ‖(hterm_mem 2).toLp _‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [Lp.norm_toLp _ (hterm_mem 0), Lp.norm_toLp _ (hterm_mem 1), Lp.norm_toLp _ (hterm_mem 2)] at htri
  change ‖(hterm_mem 0).toLp _ + (hterm_mem 1).toLp _ + (hterm_mem 2).toLp _‖ ≤
    normL2Pipe Lz (fun x => g x 0 • partial3 0 h x) +
    normL2Pipe Lz (fun x => g x 1 • partial3 1 h x) +
    normL2Pipe Lz (fun x => g x 2 • partial3 2 h x) at htri
  linarith [htri, hterm_bd 0, hterm_bd 1, hterm_bd 2]

private lemma normL2Pipe_add_le {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f g : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (fun x => f x + g x) ≤ normL2Pipe Lz f + normL2Pipe Lz g := by
  have hfg : MemLp (fun x => f x + g x) 2 (pipeMeasure Lz) := hf.add hg
  have heq : hfg.toLp (fun x => f x + g x) = hf.toLp f + hg.toLp g := by
    rw [Lp.ext_iff]
    filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
  have h1 : normL2Pipe Lz (fun x => f x + g x) = ‖hfg.toLp (fun x => f x + g x)‖ :=
    (Lp.norm_toLp _ hfg).symm
  have h2 : normL2Pipe Lz f = ‖hf.toLp f‖ := (Lp.norm_toLp _ hf).symm
  have h3 : normL2Pipe Lz g = ‖hg.toLp g‖ := (Lp.norm_toLp _ hg).symm
  rw [h1, h2, h3, heq]
  exact norm_add_le _ _

private lemma normL2Pipe_sub_le' {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f g : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (fun x => f x - g x) ≤ normL2Pipe Lz f + normL2Pipe Lz g := by
  have hfg : MemLp (fun x => f x - g x) 2 (pipeMeasure Lz) := hf.sub hg
  have heq : hfg.toLp (fun x => f x - g x) = hf.toLp f - hg.toLp g := by
    rw [Lp.ext_iff]
    filter_upwards [hfg.coeFn_toLp, Lp.coeFn_sub (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
  have h1 : normL2Pipe Lz (fun x => f x - g x) = ‖hfg.toLp (fun x => f x - g x)‖ :=
    (Lp.norm_toLp _ hfg).symm
  have h2 : normL2Pipe Lz f = ‖hf.toLp f‖ := (Lp.norm_toLp _ hf).symm
  have h3 : normL2Pipe Lz g = ‖hg.toLp g‖ := (Lp.norm_toLp _ hg).symm
  rw [h1, h2, h3, heq]
  exact norm_sub_le _ _

private lemma normL2Disk_add_le {F : Type} [NormedAddCommGroup F]
    {f g : Space2 → F} (hf : MemLp f 2 diskMeasure) (hg : MemLp g 2 diskMeasure) :
    normL2Disk (fun x => f x + g x) ≤ normL2Disk f + normL2Disk g := by
  have hfg : MemLp (fun x => f x + g x) 2 diskMeasure := hf.add hg
  have heq : hfg.toLp (fun x => f x + g x) = hf.toLp f + hg.toLp g := by
    rw [Lp.ext_iff]
    filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
  have h1 : normL2Disk (fun x => f x + g x) = ‖hfg.toLp (fun x => f x + g x)‖ :=
    (Lp.norm_toLp _ hfg).symm
  have h2 : normL2Disk f = ‖hf.toLp f‖ := (Lp.norm_toLp _ hf).symm
  have h3 : normL2Disk g = ‖hg.toLp g‖ := (Lp.norm_toLp _ hg).symm
  rw [h1, h2, h3, heq]
  exact norm_add_le _ _

private lemma normL2Disk_sub_le' {F : Type} [NormedAddCommGroup F]
    {f g : Space2 → F} (hf : MemLp f 2 diskMeasure) (hg : MemLp g 2 diskMeasure) :
    normL2Disk (fun x => f x - g x) ≤ normL2Disk f + normL2Disk g := by
  have hfg : MemLp (fun x => f x - g x) 2 diskMeasure := hf.sub hg
  have heq : hfg.toLp (fun x => f x - g x) = hf.toLp f - hg.toLp g := by
    rw [Lp.ext_iff]
    filter_upwards [hfg.coeFn_toLp, Lp.coeFn_sub (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
  have h1 : normL2Disk (fun x => f x - g x) = ‖hfg.toLp (fun x => f x - g x)‖ :=
    (Lp.norm_toLp _ hfg).symm
  have h2 : normL2Disk f = ‖hf.toLp f‖ := (Lp.norm_toLp _ hf).symm
  have h3 : normL2Disk g = ‖hg.toLp g‖ := (Lp.norm_toLp _ hg).symm
  rw [h1, h2, h3, heq]
  exact norm_sub_le _ _

private lemma normGradL2Pipe_linear_comb_le {Lz a b : ℝ} (hL : 0 < Lz) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : Space3 → Space3} (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
    InH1Pipe Lz (fun x => a • f x + b • g x) ∧
    normGradL2Pipe Lz (fun x => a • f x + b • g x) ≤
      a * normGradL2Pipe Lz f + b * normGradL2Pipe Lz g := by
  have hsum : InH1Pipe Lz (fun x => a • f x + b • g x) :=
    ⟨(hf.1.const_smul a).add (hg.1.const_smul b), fun i =>
      ⟨_, hasWeakDerivPipe_add (hasWeakDerivPipe_smul a (real_weak hf i))
        (hasWeakDerivPipe_smul b (real_weak hg i))⟩⟩
  refine ⟨hsum, ?_⟩
  have hpart_le (i : Fin 3) :
      normL2Pipe Lz (weakDerivPipe Lz i (fun x => a • f x + b • g x)) ≤
        a * normL2Pipe Lz (weakDerivPipe Lz i f) + b * normL2Pipe Lz (weakDerivPipe Lz i g) := by
    have hwd := real_weakDerivPipe_eq_ae hL
      (hasWeakDerivPipe_add (hasWeakDerivPipe_smul a (real_weak hf i))
        (hasWeakDerivPipe_smul b (real_weak hg i)))
    rw [normL2Pipe_congr_ae hwd]
    have htri := normL2Pipe_add_le
      (f := fun x => a • weakDerivPipe Lz i f x) (g := fun x => b • weakDerivPipe Lz i g x)
      ((real_weak hf i).2.1.const_smul a) ((real_weak hg i).2.1.const_smul b)
    rwa [normL2Pipe_smul, normL2Pipe_smul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  let aV : Space3 := WithLp.toLp 2 (fun i => a * normL2Pipe Lz (weakDerivPipe Lz i f))
  let bV : Space3 := WithLp.toLp 2 (fun i => b * normL2Pipe Lz (weakDerivPipe Lz i g))
  have haV : ‖aV‖ = a * normGradL2Pipe Lz f := by
    rw [EuclideanSpace.norm_eq]; unfold normGradL2Pipe
    rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg a), Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [aV, mul_pow]
  have hbV : ‖bV‖ = b * normGradL2Pipe Lz g := by
    rw [EuclideanSpace.norm_eq]; unfold normGradL2Pipe
    rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg b), Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [bV, mul_pow]
  rw [← haV, ← hbV]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (normL2Pipe_nonneg Lz _) (hpart_le i) 2)).trans ?_
  have hsumV : Real.sqrt (∑ i : Fin 3, (aV i + bV i) ^ 2) = ‖aV + bV‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
  exact hsumV.trans_le (norm_add_le aV bV)

private lemma normGradL2Disk_linear_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {q f g : Space2 → Space2} (hf : InH1Disk f) (hg : InH1Disk g)
    (hae : q =ᵐ[diskMeasure] fun x => a • f x + b • g x) :
    normGradL2Disk q ≤ a * normGradL2Disk f + b * normGradL2Disk g := by
  have hwd (i : Fin 2) : weakDerivDisk i q =ᵐ[diskMeasure]
      fun x => a • weakDerivDisk i f x + b • weakDerivDisk i g x := by
    have hspec1 : HasWeakDerivDisk i f (weakDerivDisk i f) := by
      rw [weakDerivDisk, dite_eq_left (hf.2 i)]; exact (hf.2 i).choose_spec
    have hspec2 : HasWeakDerivDisk i g (weakDerivDisk i g) := by
      rw [weakDerivDisk, dite_eq_left (hg.2 i)]; exact (hg.2 i).choose_spec
    have hwk : HasWeakDerivDisk i q
        (fun x => a • weakDerivDisk i f x + b • weakDerivDisk i g x) := by
      refine ⟨((hf.1.const_smul a).add (hg.1.const_smul b)).ae_eq hae.symm,
        (hspec1.2.1.const_smul a).add (hspec2.2.1.const_smul b), fun φ hφ => ?_⟩
      have : IsFiniteMeasure diskMeasure := disk_finite
      have hφ_c : MemLp (partial2 i φ) 2 diskMeasure :=
        disk_memLp_two (((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply
          contDiff_const).continuous.continuousOn)
      have hφ0 : MemLp φ 2 diskMeasure := disk_memLp_two hφ.1.continuous.continuousOn
      have hia : Integrable (fun x => a • (partial2 i φ x • f x)) diskMeasure :=
        (memLp_one_iff_integrable.mp (hφ_c.smul hf.1)).smul a
      have hib : Integrable (fun x => b • (partial2 i φ x • g x)) diskMeasure :=
        (memLp_one_iff_integrable.mp (hφ_c.smul hg.1)).smul b
      have hga : Integrable (fun x => a • (φ x • weakDerivDisk i f x)) diskMeasure :=
        (memLp_one_iff_integrable.mp (hφ0.smul hspec1.2.1)).smul a
      have hgb : Integrable (fun x => b • (φ x • weakDerivDisk i g x)) diskMeasure :=
        (memLp_one_iff_integrable.mp (hφ0.smul hspec2.2.1)).smul b
      have hl : (∫ x in Disk, partial2 i φ x • q x) =
          a • (∫ x in Disk, partial2 i φ x • f x) + b • (∫ x in Disk, partial2 i φ x • g x) := by
        change (∫ x, partial2 i φ x • q x ∂diskMeasure) = _
        rw [integral_congr_ae (hae.mono fun x hx => by
          rw [hx, smul_add, smul_comm (partial2 i φ x) a, smul_comm (partial2 i φ x) b]),
          integral_add hia hib, integral_smul, integral_smul]
        rfl
      have hr : (∫ x in Disk, φ x • (a • weakDerivDisk i f x + b • weakDerivDisk i g x)) =
          a • (∫ x in Disk, φ x • weakDerivDisk i f x) +
          b • (∫ x in Disk, φ x • weakDerivDisk i g x) := by
        change (∫ x, φ x • _ ∂diskMeasure) = _
        rw [integral_congr_ae (ae_of_all _ fun x => by
          rw [smul_add, smul_comm (φ x) a, smul_comm (φ x) b]),
          integral_add hga hgb, integral_smul, integral_smul]
        rfl
      rw [hl, hr, hspec1.2.2 φ hφ, hspec2.2.2 φ hφ, smul_neg, smul_neg, neg_add]
    have hspecq : HasWeakDerivDisk i q (weakDerivDisk i q) := by
      rw [weakDerivDisk, dite_eq_left ⟨_, hwk⟩]
      exact (⟨_, hwk⟩ : ∃ v, HasWeakDerivDisk i q v).choose_spec
    exact disk_weak_unique hspecq hwk
  have hpart_le (i : Fin 2) : normL2Disk (weakDerivDisk i q) ≤
      a * normL2Disk (weakDerivDisk i f) + b * normL2Disk (weakDerivDisk i g) := by
    have hspec1 : HasWeakDerivDisk i f (weakDerivDisk i f) := by
      rw [weakDerivDisk, dite_eq_left (hf.2 i)]; exact (hf.2 i).choose_spec
    have hspec2 : HasWeakDerivDisk i g (weakDerivDisk i g) := by
      rw [weakDerivDisk, dite_eq_left (hg.2 i)]; exact (hg.2 i).choose_spec
    rw [normL2Disk_congr_ae (hwd i)]
    have htri := normL2Disk_add_le
      (f := fun x => a • weakDerivDisk i f x) (g := fun x => b • weakDerivDisk i g x)
      (hspec1.2.1.const_smul a) (hspec2.2.1.const_smul b)
    rwa [disk_norm_smul ha, disk_norm_smul hb] at htri
  let aV : Space2 := WithLp.toLp 2 (fun i => a * normL2Disk (weakDerivDisk i f))
  let bV : Space2 := WithLp.toLp 2 (fun i => b * normL2Disk (weakDerivDisk i g))
  have haV : ‖aV‖ = a * normGradL2Disk f := by
    rw [EuclideanSpace.norm_eq]; unfold normGradL2Disk
    rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg a), Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [aV, mul_pow]
  have hbV : ‖bV‖ = b * normGradL2Disk g := by
    rw [EuclideanSpace.norm_eq]; unfold normGradL2Disk
    rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg b), Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [bV, mul_pow]
  rw [← haV, ← hbV]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (normL2Disk_nonneg _) (hpart_le i) 2)).trans ?_
  have hsumV : Real.sqrt (∑ i : Fin 2, (aV i + bV i) ^ 2) = ‖aV + bV‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
  exact hsumV.trans_le (norm_add_le aV bV)

private lemma WfieldR_norm_le {v : Space3 → Space3} {x : Space3} (hx : x ∈ PipeOpen) :
    ‖mkSpace3 0 0 (WfieldR v x)‖ ≤ ‖v x‖ := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
  have hnorm : ‖mkSpace3 0 0 (WfieldR v x)‖ = |WfieldR v x| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [mkSpace3, Real.sqrt_sq_eq_abs]
  rw [hnorm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [WfieldR, Real.norm_eq_abs, sq_abs]
  have hcs : (x 0 * v x 0 + x 1 * v x 1) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) * (v x 0 ^ 2 + v x 1 ^ 2) := by
    nlinarith [sq_nonneg (x 0 * v x 1 - x 1 * v x 0)]
  nlinarith [sq_nonneg (v x 0), sq_nonneg (v x 1), sq_nonneg (v x 2)]

/-! ## 2. `u_timeDeriv_LinfL2`: Uniform `L²` Bound on `u_t` on `(0, T)` -/

theorem u_timeDeriv_LinfL2 {Lz ν Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0,
      ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hT : T ∈ Ioo 0 Tmax) :
    let y : ℝ → Space3 → Space3 := fun t x => deriv (fun s => u s x) t
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioo 0 T, normL2Pipe Lz (y t) ≤ M := by
  intro y
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := H2_bdd_on_Icc hL hT hH2_all hH2_cont
  refine ⟨(3 * ν + 3) * M₂ + 3 * sobolevLinfConst Lz * M₂ ^ 2, by
    have := sobolevLinfConst_pos Lz; positivity, fun t ht => ?_⟩
  have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  let v := uTimeDerivRep Tmax u t
  obtain ⟨hv_sm, hv_per, hv_wall, hv_eq, hv_div⟩ := uTimeDerivRep_props hs htm
  have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have hu_per : ∀ x ∈ PipeOpen, u t (shiftZ Lz x) = u t x :=
    fun x _ => (hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x
  have hP_sm : ContDiffOn ℝ ∞ (P t) closedPipe := (hs.2.2.2.2.2.2.1.2 t htm).2.2
  have hP_per : ∀ x ∈ PipeOpen, P t (shiftZ Lz x) = P t x :=
    fun x _ => (hs.2.2.2.2.2.1 t htm.1 htm.2).2.2.2.1 x
  obtain ⟨hH2_0, hH2_1, hH2_2⟩ := smooth_closed_H2_bounds hL hu_sm hu_per
  let t1 : Space3 → Space3 := fun x => ν • lap3R (u t) x
  let t2 : Space3 → Space3 := fun x => poiseuilleV x • partial3 2 (u t) x
  let t3 : Space3 → Space3 := fun x => (2 : ℝ) • mkSpace3 0 0 (WfieldR (u t) x)
  let t4 : Space3 → Space3 := advect3R (u t) (u t)
  let Rt : Space3 → Space3 := fun x => t1 x - t2 x + t3 x - t4 x
  have hlap_ae : lap3R (u t) =ᵐ[pipeMeasure Lz]
      fun x => partial3 0 (partial3 0 (u t)) x + partial3 1 (partial3 1 (u t)) x +
        partial3 2 (partial3 2 (u t)) x := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hu_o := hu_sm.mono open_sub_closed
    rw [lap_vector (hu_o.differentiableOn (by simp))
      (fun i => (partial3_smooth hu_o i).differentiableOn (by simp)) hx.1, Fin.sum_univ_three]
  have hlap_mem : MemLp (lap3R (u t)) 2 (pipeMeasure Lz) :=
    (((hH2_2 0 0).1.add (hH2_2 1 1).1).add (hH2_2 2 2).1).ae_eq hlap_ae.symm
  have hlap_bd : normL2Pipe Lz (lap3R (u t)) ≤ 3 * normH2Pipe Lz (u t) := by
    rw [normL2Pipe_congr_ae hlap_ae]
    have h1 := normL2Pipe_add_le
      (f := fun x => partial3 0 (partial3 0 (u t)) x + partial3 1 (partial3 1 (u t)) x)
      (g := partial3 2 (partial3 2 (u t)))
      ((hH2_2 0 0).1.add (hH2_2 1 1).1) (hH2_2 2 2).1
    have h2 := normL2Pipe_add_le (hH2_2 0 0).1 (hH2_2 1 1).1
    linarith [h1, h2, (hH2_2 0 0).2, (hH2_2 1 1).2, (hH2_2 2 2).2]
  have ht1_mem : MemLp t1 2 (pipeMeasure Lz) := hlap_mem.const_smul ν
  have ht1_bd : normL2Pipe Lz t1 ≤ 3 * ν * normH2Pipe Lz (u t) := by
    change normL2Pipe Lz (fun x => ν • lap3R (u t) x) ≤ _
    rw [normL2Pipe_smul, abs_of_pos hν]
    linarith [mul_le_mul_of_nonneg_left hlap_bd hν.le]
  have ht2_mem : MemLp t2 2 (pipeMeasure Lz) := by
    have hV_c : Continuous (poiseuilleV : Space3 → ℝ) := by
      unfold poiseuilleV radSq3
      exact continuous_const.sub (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).pow 2).add
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2))
    refine (hH2_1 2).1.mono (hV_c.aestronglyMeasurable.smul (hH2_1 2).1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    have hV1 : |poiseuilleV x| ≤ 1 := by
      have h1 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
      have h2 : x 0 ^ 2 + x 1 ^ 2 < 1 := hx.1
      rw [abs_le]; unfold poiseuilleV radSq3; constructor <;> linarith
    exact mul_le_of_le_one_left (norm_nonneg _) hV1
  have ht2_bd : normL2Pipe Lz t2 ≤ normH2Pipe Lz (u t) := by
    have hle := Lp.norm_le_mul_norm_of_ae_le_mul (f := ht2_mem.toLp t2)
      (g := (hH2_1 2).1.toLp (partial3 2 (u t))) (c := 1) (by
        filter_upwards [ht2_mem.coeFn_toLp, (hH2_1 2).1.coeFn_toLp,
          ae_restrict_mem (fund_measurable Lz)] with x h1 h2 hx
        rw [h1, h2, one_mul, norm_smul, Real.norm_eq_abs]
        have hV1 : |poiseuilleV x| ≤ 1 := by
          have h0 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
          have h3 : x 0 ^ 2 + x 1 ^ 2 < 1 := hx.1
          rw [abs_le]; unfold poiseuilleV radSq3; constructor <;> linarith
        exact mul_le_of_le_one_left (norm_nonneg _) hV1)
    rw [one_mul, Lp.norm_toLp _ ht2_mem, Lp.norm_toLp _ (hH2_1 2).1] at hle
    exact hle.trans (hH2_1 2).2
  have hu_mem : MemLp (u t) 2 (pipeMeasure Lz) := pipe_memLp_closed hu_sm.continuousOn
  have ht3_mem : MemLp t3 2 (pipeMeasure Lz) := by
    have h3c : ContinuousOn t3 closedPipe := by
      have hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => mkSpace3 0 0 (WfieldR (u p.1) p.2))
          (closedTube Tmax) := liftField_closed_smooth hs.2.2.2.2.2.2.1.1
      exact ((contDiffOn_const (c := (2 : ℝ))).smul
        (hsm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩)).continuousOn
    exact pipe_memLp_closed h3c
  have ht3_bd : normL2Pipe Lz t3 ≤ 2 * normH2Pipe Lz (u t) := by
    have hle := Lp.norm_le_mul_norm_of_ae_le_mul (f := ht3_mem.toLp t3)
      (g := hu_mem.toLp (u t)) (c := 2) (by
        filter_upwards [ht3_mem.coeFn_toLp, hu_mem.coeFn_toLp,
          ae_restrict_mem (fund_measurable Lz)] with x h1 h2 hx
        rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (WfieldR_norm_le hx.1) (by norm_num))
    rw [Lp.norm_toLp _ ht3_mem, Lp.norm_toLp _ hu_mem] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hH2_0 (by norm_num))
  obtain ⟨ht4_mem, ht4_bd⟩ := advect3R_normL2_le_H2 hL hu_sm hu_per hu_sm hu_per
  have hRt_mem : MemLp Rt 2 (pipeMeasure Lz) := ((ht1_mem.sub ht2_mem).add ht3_mem).sub ht4_mem
  have hRt_bd : normL2Pipe Lz Rt ≤
      (3 * ν + 3) * normH2Pipe Lz (u t) + 3 * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := by
    have h1 := normL2Pipe_sub_le' (f := fun x => t1 x - t2 x + t3 x) (g := t4)
      ((ht1_mem.sub ht2_mem).add ht3_mem) ht4_mem
    have h2 := normL2Pipe_add_le (f := fun x => t1 x - t2 x) (g := t3)
      (ht1_mem.sub ht2_mem) ht3_mem
    have h3 := normL2Pipe_sub_le' (f := t1) (g := t2) ht1_mem ht2_mem
    have ht4_sq : normL2Pipe Lz t4 ≤ 3 * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := by
      dsimp only [t4]; rw [sq]; linarith [ht4_bd]
    change normL2Pipe Lz (fun x => t1 x - t2 x + t3 x - t4 x) ≤ _
    linarith [h1, h2, h3, ht1_bd, ht2_bd, ht3_bd, ht4_sq]
  have hv_mem : MemLp v 2 (pipeMeasure Lz) := pipe_memLp_closed hv_sm.continuousOn
  have hp_zero := pressure_work_zero hL hv_sm hv_per hv_wall hv_div hP_sm hP_per
  have hpde_ae : ∀ᵐ x ∂pipeMeasure Lz,
      inner ℝ (v x) (v x) + inner ℝ (grad3R (P t) x) (v x) = inner ℝ (Rt x) (v x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have heq := (hs.2.2.2.2.2.2.2 t htm.1 htm.2 x hx.1).1
    have hmk : mkSpace3 0 0 (-2 * WfieldR (u t) x) = -((2 : ℝ) • mkSpace3 0 0 (WfieldR (u t) x)) := by
      ext i; fin_cases i <;> simp [mkSpace3]
    have hsum : v x + grad3R (P t) x = Rt x := by
      dsimp only [v]
      rw [hv_eq x hx.1]
      dsimp only [Rt, t1, t2, t3, t4]
      rw [hmk] at heq
      have h1 : deriv (fun s => u s x) t + grad3R (P t) x =
          -advect3R (u t) (u t) x + ν • lap3R (u t) x - poiseuilleV x • partial3 2 (u t) x +
            (2 : ℝ) • mkSpace3 0 0 (WfieldR (u t) x) := by
        calc deriv (fun s => u s x) t + grad3R (P t) x
            = (deriv (fun s => u s x) t - ν • lap3R (u t) x +
                poiseuilleV x • partial3 2 (u t) x +
                -((2 : ℝ) • mkSpace3 0 0 (WfieldR (u t) x)) + grad3R (P t) x) +
              ν • lap3R (u t) x - poiseuilleV x • partial3 2 (u t) x +
              (2 : ℝ) • mkSpace3 0 0 (WfieldR (u t) x) := by abel
          _ = _ := by rw [heq]
      rw [h1]; abel
    rw [← inner_add_left, hsum]
  have hi_vv : Integrable (fun x => inner ℝ (v x) (v x)) (pipeMeasure Lz) := by
    have := (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
    exact this.congr (ae_of_all _ fun x => (real_inner_self_eq_norm_sq (v x)).symm)
  have hpair : normL2Pipe Lz v ^ 2 = inner ℝ (hRt_mem.toLp Rt) (hv_mem.toLp v) := by
    have h1 := integral_congr_ae hpde_ae
    rw [integral_add hi_vv hp_zero.1, hp_zero.2, add_zero] at h1
    rw [normL2Pipe_sq_eq_integral hv_mem, L2.inner_def]
    calc (∫ x, ‖v x‖ ^ 2 ∂pipeMeasure Lz)
        = ∫ x, inner ℝ (v x) (v x) ∂pipeMeasure Lz :=
          integral_congr_ae (ae_of_all _ fun x => (real_inner_self_eq_norm_sq _).symm)
      _ = ∫ x, inner ℝ (Rt x) (v x) ∂pipeMeasure Lz := h1
      _ = ∫ x, inner ℝ ((hRt_mem.toLp Rt) x) ((hv_mem.toLp v) x) ∂pipeMeasure Lz := by
          refine integral_congr_ae ?_
          filter_upwards [hRt_mem.coeFn_toLp, hv_mem.coeFn_toLp] with x h1 h2
          rw [h1, h2]
  have hv_le_Rt : normL2Pipe Lz v ≤ normL2Pipe Lz Rt := by
    rcases (normL2Pipe_nonneg Lz v).eq_or_lt with h0 | hpos
    · rw [← h0]; exact normL2Pipe_nonneg Lz _
    · apply le_of_mul_le_mul_right _ hpos
      rw [← sq, hpair]
      exact (real_inner_le_norm _ _).trans_eq
        (congrArg₂ (· * ·) (Lp.norm_toLp _ hRt_mem) (Lp.norm_toLp _ hv_mem))
  have hy_eq : normL2Pipe Lz (y t) = normL2Pipe Lz v :=
    normL2Pipe_congr_ae (by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hv_eq x hx.1).symm)
  rw [hy_eq]
  have hM₂_t : normH2Pipe Lz (u t) ≤ M₂ := hM₂ t (Ioo_subset_Icc_self ht)
  have hsq_le : normH2Pipe Lz (u t) ^ 2 ≤ M₂ ^ 2 :=
    pow_le_pow_left₀ (normH2Pipe_nonneg Lz _) hM₂_t 2
  calc normL2Pipe Lz v
      ≤ normL2Pipe Lz Rt := hv_le_Rt
    _ ≤ (3 * ν + 3) * normH2Pipe Lz (u t) + 3 * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := hRt_bd
    _ ≤ (3 * ν + 3) * M₂ + 3 * sobolevLinfConst Lz * M₂ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hM₂_t (by positivity))
          (mul_le_mul_of_nonneg_left hsq_le (by have := sobolevLinfConst_pos Lz; positivity))

/-! ## 3. Spatial Integration-by-Parts Identities and `u_timeDeriv_L2H1` -/

/-- Skew-symmetry of Poiseuille transport: `∫ ⟨V ∂_z v, v⟩ = 0` for smooth periodic no-slip `v`. -/
private lemma poiseuille_transport_work_zero {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hp : IsAxialPeriodic Lz v)
    (hw : ∀ x, radSq3 x = 1 → v x = 0) :
    (∫ x in PipeFund Lz, inner ℝ (poiseuilleV x • partial3 2 v x) (v x)) = 0 := by
  let f : Fin 3 → Space3 → ℝ := fun i x =>
    if i = 2 then (1 / 2 : ℝ) * poiseuilleV x * inner ℝ (v x) (v x) else 0
  have hV_sm : ContDiff ℝ ∞ (poiseuilleV : Space3 → ℝ) := by
    unfold poiseuilleV radSq3
    have h0 : ContDiff ℝ ∞ (fun x : Space3 => x 0) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun x : Space3 => x 1) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff
    exact contDiff_const.sub ((h0.pow 2).add (h1.pow 2))
  have hf_sm (i : Fin 3) : ContDiffOn ℝ ∞ (f i) closedPipe := by
    fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (contDiffOn_const.mul hV_sm.contDiffOn).mul (hv.inner ℝ hv)
  have hres := integrate_divergence (f := f) (g := fun x => inner ℝ (poiseuilleV x • partial3 2 v x) (v x))
    hL (fun i x hx => by fin_cases i <;> simp [f, hw x hx])
    (fun i x _ => by
      fin_cases i
      · simp [f]
      · simp [f]
      · dsimp only [f]; rw [hp x]; simp [poiseuilleV, radSq3, shiftZ, mkSpace3])
    hf_sm (fun x hx => by
      have hv_d := ((hv.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
      rw [Fin.sum_univ_three]
      have h0 : partial3 0 (f 0) x = 0 := by simp [f, partial3]
      have h1 : partial3 1 (f 1) x = 0 := by simp [f, partial3]
      rw [h0, h1, zero_add, zero_add]
      have hV_d2 : partial3 2 (poiseuilleV : Space3 → ℝ) x = 0 := by
        have hline : HasDerivAt (fun s : ℝ => poiseuilleV (x + s • basis3 2)) 0 0 := by
          have heq : (fun s : ℝ => poiseuilleV (x + s • basis3 2)) = fun _ => poiseuilleV x := by
            funext s; simp [poiseuilleV, radSq3, basis3]
          rw [heq]; exact hasDerivAt_const 0 _
        have hcomp : HasDerivAt (fun s : ℝ => poiseuilleV (x + s • basis3 2))
            (partial3 2 (poiseuilleV : Space3 → ℝ) x) 0 := by
          have hs : HasDerivAt (fun s : ℝ => x + s • basis3 2) (basis3 2) 0 := by
            simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (basis3 2)).const_add x)
          exact (hV_sm.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)
        exact hcomp.unique hline
      have h2 : partial3 2 (f 2) x = poiseuilleV x * inner ℝ (partial3 2 v x) (v x) := by
        have hf2 : f 2 = fun y => ((1 / 2 : ℝ) * poiseuilleV y) * inner ℝ (v y) (v y) := rfl
        rw [hf2]
        have hdA : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) * poiseuilleV y) x :=
          (hV_sm.differentiable (by simp) x).const_mul _
        have hdB : DifferentiableAt ℝ (fun y => inner ℝ (v y) (v y)) x := hv_d.inner ℝ hv_d
        unfold partial3
        rw [fderiv_fun_mul hdA hdB, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          fderiv_const_mul (hV_sm.differentiable (by simp) x), smul_apply, smul_eq_mul]
        change ((1 / 2 : ℝ) * poiseuilleV x) *
            (fderiv ℝ (fun y => inner ℝ (v y) (v y)) x (basis3 2)) +
          inner ℝ (v x) (v x) * ((1 / 2 : ℝ) * partial3 2 poiseuilleV x) = _
        rw [hV_d2, mul_zero, mul_zero, add_zero, fderiv_inner_apply ℝ hv_d hv_d,
          real_inner_comm (v x)]
        ring
      rw [h2, real_inner_smul_left])
  exact hres.2

/-- Trilinear skew-symmetry: for smooth periodic no-slip `a, b, c` with `div3R a = 0`,
`∫ ⟨a · ∇ b, c⟩ + ∫ ⟨a · ∇ c, b⟩ = 0`. -/
private lemma advect_skew_symm {Lz : ℝ} (hL : 0 < Lz) {a b c : Space3 → Space3}
    (ha : ContDiffOn ℝ ∞ a closedPipe) (hap : IsAxialPeriodic Lz a)
    (haw : ∀ x, radSq3 x = 1 → a x = 0) (hadiv : ∀ x ∈ PipeOpen, div3R a x = 0)
    (hb : ContDiffOn ℝ ∞ b closedPipe) (hbp : IsAxialPeriodic Lz b)
    (hc : ContDiffOn ℝ ∞ c closedPipe) (hcp : IsAxialPeriodic Lz c) :
    (∫ x in PipeFund Lz, (inner ℝ (advect3R a b x) (c x) + inner ℝ (advect3R a c x) (b x))) = 0 := by
  let f : Fin 3 → Space3 → ℝ := fun i x => a x i * inner ℝ (b x) (c x)
  have ha_i (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => a x i) closedPipe :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn ha
  have hres := integrate_divergence (f := f)
    (g := fun x => inner ℝ (advect3R a b x) (c x) + inner ℝ (advect3R a c x) (b x))
    hL (fun i x hx => by simp [f, haw x hx])
    (fun i x _ => by simp [f, hap x, hbp x, hcp x])
    (fun i => (ha_i i).mul (hb.inner ℝ hc))
    (fun x hx => by
      have hnb := pipeOpen_isOpen.mem_nhds hx
      have hda (i : Fin 3) : DifferentiableAt ℝ (fun y => a y i) x :=
        (((ha_i i).mono open_sub_closed).contDiffAt hnb).differentiableAt (by simp)
      have hdb : DifferentiableAt ℝ b x :=
        ((hb.mono open_sub_closed).contDiffAt hnb).differentiableAt (by simp)
      have hdc : DifferentiableAt ℝ c x :=
        ((hc.mono open_sub_closed).contDiffAt hnb).differentiableAt (by simp)
      have hterm (i : Fin 3) : partial3 i (f i) x =
          partial3 i (fun y => a y i) x * inner ℝ (b x) (c x) +
          a x i * inner ℝ (partial3 i b x) (c x) +
          a x i * inner ℝ (partial3 i c x) (b x) := by
        unfold partial3 f
        rw [fderiv_fun_mul (hda i) (hdb.inner ℝ hdc), add_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, fderiv_inner_apply ℝ hdb hdc, real_inner_comm (b x)]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hdz : ∑ i : Fin 3, partial3 i (fun y => a y i) x = 0 := hadiv x hx
      rw [hdz, zero_mul, zero_add]
      unfold advect3R
      rw [sum_inner, sum_inner]
      simp_rw [real_inner_smul_left])
  exact hres.2

/-- Pointwise identity for the time derivative of the smooth PDE RHS `R_closed` on `Tube Tmax`. -/
private lemma timeDeriv_pde_rhs {Lz ν Tmax : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
    let U : Field := fun p => u p.1 p.2
    let R : Field := fun p =>
      ν • lapWithin Tmax U p - poiseuilleV p.2 • alongWithin Tmax Zdirection U p +
      (2 : ℝ) • mkSpace3 0 0 (WfieldR (timeSlice U p.1) p.2) - advectWithin Tmax u p
    let v := uTimeDerivRep Tmax u t
    alongWithin Tmax Tdirection R (t, x) =
      ν • lap3R v x - poiseuilleV x • partial3 2 v x +
      (2 : ℝ) • mkSpace3 0 0 (WfieldR v x) -
      advect3R v (u t) x - advect3R (u t) v x := by
  intro U R v
  have hU : ContDiffOn ℝ ∞ U (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hUo : ContDiffOn ℝ ∞ U (Tube Tmax) := hU.mono (tube_sub_closedTube Tmax)
  have hp : (t, x) ∈ Tube Tmax := ⟨ht, hx⟩
  have hnb := tube_open.mem_nhds hp
  have hR_sm : ContDiffOn ℝ ∞ R (closedTube Tmax) :=
    ((((contDiffOn_const (c := ν)).smul (lapWithin_smooth hU)).sub
      ((poiseuilleV_closed_smooth Tmax).smul (alongWithin_smooth hU Zdirection))).add
      ((contDiffOn_const (c := (2 : ℝ))).smul (liftField_closed_smooth hU))).sub
      (advectWithin_smooth hU)
  have hR_der : HasDerivAt (fun s => R (s, x)) (alongWithin Tmax Tdirection R (t, x)) t :=
    closedTube_hasDerivAt_time hR_sm ht (open_sub_closed hx)
  have hv_on : ∀ y ∈ PipeOpen, v y = along Tdirection U (t, y) := fun y hy => by
    change (if y ∈ closedPipe then alongWithin Tmax Tdirection U (t, y) else 0) = _
    rw [ite_eq_left (open_sub_closed hy), alongWithin_eq_along (p := (t, y)) ⟨ht, hy⟩]
  have hv_partial (i : Fin 3) : partial3 i v x = along (axisDir i) (along Tdirection U) (t, x) := by
    have hev : v =ᶠ[𝓝 x] timeSlice (along Tdirection U) t := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hv_on y hy
    have hfeq : partial3 i v x = partial3 i (timeSlice (along Tdirection U) t) x :=
      congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) (hev.fderiv_eq (𝕜 := ℝ))
    exact hfeq.trans (axis_slice (along_smooth hUo Tdirection) hp i)
  have h1 : HasDerivAt (fun s => ν • lapWithin Tmax U (s, x)) (ν • lap3R v x) t := by
    have hlap_sm := lapWithin_smooth hU
    have hd := closedTube_hasDerivAt_time hlap_sm ht (open_sub_closed hx)
    have heq : alongWithin Tmax Tdirection (lapWithin Tmax U) (t, x) = lap3R v x := by
      rw [alongWithin_eq_along hp]
      have hobs : Observed (some Tdirection) (t, x) (fun y => lap3R (timeSlice U y.1) y.2)
          (along Tdirection (lapWithin Tmax U) (t, x)) := by
        have h1' := observed_value (hlap_sm.mono (tube_sub_closedTube Tmax)) (dir := some Tdirection) hp
        refine h1'.congr_of_eventuallyEq ?_
        have htend : Tendsto (fun r : ℝ => (t, x) + r • Tdirection) (𝓝 0) (𝓝 (t, x)) := by
          simpa using (by fun_prop : Continuous fun r : ℝ => (t, x) + r • Tdirection).continuousAt (x := 0) |>.tendsto
        filter_upwards [htend.eventually hnb] with r hr
        exact (lapWithin_eq hU hr).symm
      have hol := observed_lap hUo hp hobs
      rw [hol]
      have hst := section_smooth (tested_smooth hUo (some Tdirection)) ht
      have hvo : ContDiffOn ℝ ∞ v PipeOpen :=
        (uTimeDerivRep_props hs ht).1.mono open_sub_closed
      rw [lap_vector (hst.differentiableOn (by simp))
            (fun i => (partial3_smooth hst i).differentiableOn (by simp)) hx,
          lap_vector (hvo.differentiableOn (by simp))
            (fun i => (partial3_smooth hvo i).differentiableOn (by simp)) hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev_p : partial3 i (timeSlice (tested (some Tdirection) U) t) =ᶠ[𝓝 x] partial3 i v := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
        have hy' : timeSlice (tested (some Tdirection) U) t =ᶠ[𝓝 y] v := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz using (hv_on z hz).symm
        exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) (hy'.fderiv_eq (𝕜 := ℝ))
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) (hev_p.fderiv_eq (𝕜 := ℝ))
    rw [← heq]
    exact hd.const_smul ν
  have h2 : HasDerivAt (fun s => poiseuilleV x • alongWithin Tmax Zdirection U (s, x))
      (poiseuilleV x • partial3 2 v x) t := by
    have hd := closedTube_hasDerivAt_time (alongWithin_smooth hU Zdirection) ht (open_sub_closed hx)
    have heq : alongWithin Tmax Tdirection (alongWithin Tmax Zdirection U) (t, x) = partial3 2 v x := by
      rw [alongWithin_eq_along hp]
      have hev : alongWithin Tmax Zdirection U =ᶠ[𝓝 (t, x)] along Zdirection U := by
        filter_upwards [hnb] with y hy using alongWithin_eq_along hy
      have hfd : along Tdirection (alongWithin Tmax Zdirection U) (t, x) =
          along Tdirection (along Zdirection U) (t, x) :=
        congrArg (fun L : (ℝ × Space3) →L[ℝ] Space3 => L Tdirection) (hev.fderiv_eq (𝕜 := ℝ))
      rw [hfd, along_commute hUo hp Tdirection Zdirection]
      exact (hv_partial 2).symm
    rw [← heq]
    exact hd.const_smul (poiseuilleV x)
  have h3 : HasDerivAt (fun s => (2 : ℝ) • mkSpace3 0 0 (WfieldR (u s) x))
      ((2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) t := by
    let L : Space3 →L[ℝ] Space3 :=
      ({ toFun := fun w => (2 : ℝ) • mkSpace3 0 0 (x 0 * w 0 + x 1 * w 1)
         map_add' := fun a b => by ext i; fin_cases i <;> simp [mkSpace3]; ring
         map_smul' := fun r a => by ext i; fin_cases i <;> simp [mkSpace3]; ring } :
        Space3 →ₗ[ℝ] Space3).toContinuousLinearMap
    have hu_t : HasDerivAt (fun s => u s x) (v x) t := by
      rw [hv_on x hx]; exact tube_rate hUo hp
    exact L.hasFDerivAt.comp_hasDerivAt t hu_t
  have h4 : HasDerivAt (fun s => advectWithin Tmax u (s, x))
      (advect3R v (u t) x + advect3R (u t) v x) t := by
    have hterm (i : Fin 3) : HasDerivAt
        (fun s => u s x i • alongWithin Tmax (axisDir i) U (s, x))
        (v x i • partial3 i (u t) x + u t x i • partial3 i v x) t := by
      have hu_t : HasDerivAt (fun s => u s x) (v x) t := by
        rw [hv_on x hx]; exact tube_rate hUo hp
      have hcoord : HasDerivAt (fun s => u s x i) (v x i) t :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu_t
      have hsp : HasDerivAt (fun s => alongWithin Tmax (axisDir i) U (s, x))
          (alongWithin Tmax Tdirection (alongWithin Tmax (axisDir i) U) (t, x)) t :=
        closedTube_hasDerivAt_time (alongWithin_smooth hU (axisDir i)) ht (open_sub_closed hx)
      have hsp_val : alongWithin Tmax (axisDir i) U (t, x) = partial3 i (u t) x := by
        rw [alongWithin_eq_along hp, ← axis_slice hUo hp i]; rfl
      have hsp_der : alongWithin Tmax Tdirection (alongWithin Tmax (axisDir i) U) (t, x) =
          partial3 i v x := by
        rw [alongWithin_eq_along hp]
        have hev : alongWithin Tmax (axisDir i) U =ᶠ[𝓝 (t, x)] along (axisDir i) U := by
          filter_upwards [hnb] with y hy using alongWithin_eq_along hy
        have hfd : along Tdirection (alongWithin Tmax (axisDir i) U) (t, x) =
            along Tdirection (along (axisDir i) U) (t, x) :=
          congrArg (fun L : (ℝ × Space3) →L[ℝ] Space3 => L Tdirection) (hev.fderiv_eq (𝕜 := ℝ))
        rw [hfd, along_commute hUo hp Tdirection (axisDir i)]
        exact (hv_partial i).symm
      rw [hsp_der] at hsp
      have hprod := hcoord.smul hsp
      rw [hsp_val] at hprod
      exact hprod.congr_deriv (add_comm _ _)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
    simpa [advectWithin, advect3R, Finset.sum_add_distrib] using hsum
  have hcomb := ((h1.sub h2).add h3).sub h4
  have heq := hR_der.unique hcomb
  rw [heq]; abel

/-- Differential energy inequality for `u_t` at any `t ∈ Ioo 0 T`. -/
private lemma u_timeDeriv_energy_deriv {Lz ν Tmax T M₂ : ℝ} {u_in : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo 0 Tmax)
    (_hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ t ∈ Icc 0 T, normH2Pipe Lz (u t) ≤ M₂)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let y : ℝ → Space3 → Space3 := fun s x => deriv (fun r => u r x) s
    let M_inf : ℝ := sobolevLinfConst Lz * M₂
    let C₀ : ℝ := 2 + M_inf ^ 2 / (2 * ν)
    ∃ D : ℝ,
      HasDerivAt (fun s => normL2Pipe Lz (y s) ^ 2 / 2) D t ∧
      D = ∫ x in PipeFund Lz,
        inner ℝ (alongWithin Tmax Tdirection (alongWithin Tmax Tdirection (fun p => u p.1 p.2)) (t, x))
          (alongWithin Tmax Tdirection (fun p => u p.1 p.2) (t, x)) ∧
      D ≤ -(ν / 2) * normGradL2Pipe Lz (y t) ^ 2 + C₀ * normL2Pipe Lz (y t) ^ 2 := by
  intro y M_inf C₀
  have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  let U : Field := fun p => u p.1 p.2
  have hU : ContDiffOn ℝ ∞ U (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  let Y : Field := alongWithin Tmax Tdirection U
  have hY : ContDiffOn ℝ ∞ Y (closedTube Tmax) := alongWithin_smooth hU Tdirection
  let Yt : Field := alongWithin Tmax Tdirection Y
  let R : Field := fun p =>
    ν • lapWithin Tmax U p - poiseuilleV p.2 • alongWithin Tmax Zdirection U p +
    (2 : ℝ) • mkSpace3 0 0 (WfieldR (timeSlice U p.1) p.2) - advectWithin Tmax u p
  have hR : ContDiffOn ℝ ∞ R (closedTube Tmax) :=
    ((((contDiffOn_const (c := ν)).smul (lapWithin_smooth hU)).sub
      ((poiseuilleV_closed_smooth Tmax).smul (alongWithin_smooth hU Zdirection))).add
      ((contDiffOn_const (c := (2 : ℝ))).smul (liftField_closed_smooth hU))).sub
      (advectWithin_smooth hU)
  let D : ℝ := ∫ x in PipeFund Lz, inner ℝ (Yt (t, x)) (Y (t, x))
  refine ⟨D, ?_, rfl, ?_⟩
  · let F : ℝ × Space3 → ℝ := fun p => inner ℝ (Y p) (Y p) / 2
    have hF : ContDiffOn ℝ ∞ F (closedTube Tmax) := (hY.inner ℝ hY).div_const 2
    have hder_F := hasDerivAt_pipe_integral (Lz := Lz) hF htm
    have hval_eq : (fun s => normL2Pipe Lz (y s) ^ 2 / 2) =ᶠ[𝓝 t]
        fun s => ∫ x in PipeFund Lz, F (s, x) := by
      filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs'
      have hYs_m : MemLp (fun x => Y (s, x)) 2 (pipeMeasure Lz) :=
        pipe_memLp_closed (hY.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx => ⟨hs', hx⟩)
      have hae : y s =ᵐ[pipeMeasure Lz] fun x => Y (s, x) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact (closedTube_hasDerivAt_time hU hs' (open_sub_closed hx.1)).deriv
      rw [normL2Pipe_congr_ae hae, normL2Pipe_sq_eq_integral hYs_m, ← integral_div]
      refine setIntegral_congr_fun (fund_measurable Lz) fun x _ => ?_
      simp only [F, real_inner_self_eq_norm_sq]
    have hF'_eq : ∀ x ∈ PipeFund Lz,
        fderivWithin ℝ F (closedTube Tmax) (t, x) Tdirection = inner ℝ (Yt (t, x)) (Y (t, x)) := by
      intro x hx
      have h1 := closedTube_hasDerivAt_time hF htm (open_sub_closed hx.1)
      have h2 := closedTube_hasDerivAt_time hY htm (open_sub_closed hx.1)
      have h3 : HasDerivAt (fun s => inner ℝ (Y (s, x)) (Y (s, x)) / 2)
          (inner ℝ (Yt (t, x)) (Y (t, x))) t := by
        have hi := (h2.inner ℝ h2).div_const 2
        refine hi.congr_deriv ?_
        have hcomm : inner ℝ (Y (t, x)) (Yt (t, x)) = inner ℝ (Yt (t, x)) (Y (t, x)) :=
          real_inner_comm _ _
        change (inner ℝ (Y (t, x)) (Yt (t, x)) + inner ℝ (Yt (t, x)) (Y (t, x))) / 2 = _
        rw [hcomm]; ring
      exact h1.unique h3
    rw [setIntegral_congr_fun (fund_measurable Lz) hF'_eq] at hder_F
    exact hder_F.congr_of_eventuallyEq hval_eq
  · let v := uTimeDerivRep Tmax u t
    obtain ⟨hv_sm, hv_per, hv_wall, hv_eq, hv_div⟩ := uTimeDerivRep_props hs htm
    have hv_Y (x : Space3) (hx : x ∈ closedPipe) : v x = Y (t, x) := ite_eq_left hx
    let G1 : ℝ × Space3 → ℝ := fun p => inner ℝ (Y p) (v p.2)
    let G2 : ℝ × Space3 → ℝ := fun p => inner ℝ (R p) (v p.2)
    have hG1 : ContDiffOn ℝ ∞ G1 (closedTube Tmax) :=
      hY.inner ℝ (hv_sm.comp contDiffOn_snd fun _ hp => hp.2)
    have hG2 : ContDiffOn ℝ ∞ G2 (closedTube Tmax) :=
      hR.inner ℝ (hv_sm.comp contDiffOn_snd fun _ hp => hp.2)
    have hG_eq : (fun s => ∫ x in PipeFund Lz, G2 (s, x)) =ᶠ[𝓝 t]
        fun s => ∫ x in PipeFund Lz, G1 (s, x) := by
      filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs'
      have hPs_sm : ContDiffOn ℝ ∞ (P s) closedPipe := (hs.2.2.2.2.2.2.1.2 s hs').2.2
      have hPs_per : ∀ x ∈ PipeOpen, P s (shiftZ Lz x) = P s x :=
        fun x _ => (hs.2.2.2.2.2.1 s hs'.1 hs'.2).2.2.2.1 x
      have hp0 := pressure_work_zero hL hv_sm hv_per hv_wall hv_div hPs_sm hPs_per
      have hi1 : Integrable (fun x => G1 (s, x)) (pipeMeasure Lz) :=
        continuous_pipe_integrable (hG1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx => ⟨hs', hx⟩)
      have hae : ∀ᵐ x ∂pipeMeasure Lz, G1 (s, x) + inner ℝ (grad3R (P s) x) (v x) = G2 (s, x) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        have hp_sx : (s, x) ∈ Tube Tmax := ⟨hs', hx.1⟩
        have hYs : Y (s, x) = deriv (fun r => u r x) s :=
          (closedTube_hasDerivAt_time hU hs' (open_sub_closed hx.1)).deriv.symm
        have hRs : R (s, x) = ν • lap3R (u s) x - poiseuilleV x • partial3 2 (u s) x +
            (2 : ℝ) • mkSpace3 0 0 (WfieldR (u s) x) - advect3R (u s) (u s) x := by
          dsimp only [R]
          rw [lapWithin_eq hU hp_sx, alongWithin_eq_along hp_sx,
            ← tube_axial (hU.mono (tube_sub_closedTube Tmax)) hp_sx, advectWithin_eq hU hp_sx]
          rfl
        have hpde := (hs.2.2.2.2.2.2.2 s hs'.1 hs'.2 x hx.1).1
        have hmk : mkSpace3 0 0 (-2 * WfieldR (u s) x) =
            -((2 : ℝ) • mkSpace3 0 0 (WfieldR (u s) x)) := by
          ext i; fin_cases i <;> simp [mkSpace3]
        rw [hmk] at hpde
        have hsum : Y (s, x) + grad3R (P s) x = R (s, x) := by
          rw [hYs, hRs]
          calc deriv (fun r => u r x) s + grad3R (P s) x
              = (deriv (fun r => u r x) s - ν • lap3R (u s) x +
                  poiseuilleV x • partial3 2 (u s) x +
                  -((2 : ℝ) • mkSpace3 0 0 (WfieldR (u s) x)) + grad3R (P s) x) +
                ν • lap3R (u s) x - poiseuilleV x • partial3 2 (u s) x +
                (2 : ℝ) • mkSpace3 0 0 (WfieldR (u s) x) := by abel
            _ = _ := by rw [hpde]; abel
        dsimp only [G1, G2]
        rw [← inner_add_left, hsum]
      symm
      calc (∫ x in PipeFund Lz, G1 (s, x))
          = (∫ x in PipeFund Lz, G1 (s, x)) + ∫ x in PipeFund Lz, inner ℝ (grad3R (P s) x) (v x) := by
            rw [show (∫ x in PipeFund Lz, inner ℝ (grad3R (P s) x) (v x)) = 0 from hp0.2, add_zero]
        _ = ∫ x in PipeFund Lz, (G1 (s, x) + inner ℝ (grad3R (P s) x) (v x)) :=
            (integral_add hi1 hp0.1).symm
        _ = ∫ x in PipeFund Lz, G2 (s, x) := integral_congr_ae hae
    have hd1 := hasDerivAt_pipe_integral (Lz := Lz) hG1 htm
    have hd2 := hasDerivAt_pipe_integral (Lz := Lz) hG2 htm
    have hD_eq : (∫ x in PipeFund Lz, fderivWithin ℝ G1 (closedTube Tmax) (t, x) Tdirection) =
        ∫ x in PipeFund Lz, fderivWithin ℝ G2 (closedTube Tmax) (t, x) Tdirection :=
      (hd1.congr_of_eventuallyEq hG_eq).unique hd2
    have hG1_der : ∀ x ∈ PipeFund Lz,
        fderivWithin ℝ G1 (closedTube Tmax) (t, x) Tdirection = inner ℝ (Yt (t, x)) (Y (t, x)) := by
      intro x hx
      have h1 := closedTube_hasDerivAt_time hG1 htm (open_sub_closed hx.1)
      have h2 := closedTube_hasDerivAt_time hY htm (open_sub_closed hx.1)
      have h3 := (h2.inner ℝ (hasDerivAt_const t (v x))).congr_deriv (by
        rw [inner_zero_right, zero_add])
      rw [h1.unique h3, hv_Y x (open_sub_closed hx.1)]; rfl
    have hG2_der : ∀ x ∈ PipeFund Lz,
        fderivWithin ℝ G2 (closedTube Tmax) (t, x) Tdirection =
          inner ℝ (alongWithin Tmax Tdirection R (t, x)) (v x) := by
      intro x hx
      have h1 := closedTube_hasDerivAt_time hG2 htm (open_sub_closed hx.1)
      have h2 := closedTube_hasDerivAt_time hR htm (open_sub_closed hx.1)
      have h3 := (h2.inner ℝ (hasDerivAt_const t (v x))).congr_deriv (by
        rw [inner_zero_right, zero_add])
      exact h1.unique h3
    rw [setIntegral_congr_fun (fund_measurable Lz) hG1_der,
        setIntegral_congr_fun (fund_measurable Lz) hG2_der] at hD_eq
    have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
      hU.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hu_per : IsAxialPeriodic Lz (u t) := (hs.2.2.2.2.2.1 t htm.1 htm.2).2.1
    have hu_wall : ∀ x, radSq3 x = 1 → u t x = 0 := (hs.2.2.2.2.2.1 t htm.1 htm.2).2.2.2.2
    have hu_div : ∀ x ∈ PipeOpen, div3R (u t) x = 0 := fun x hx =>
      (hs.2.2.2.2.2.2.2 t htm.1 htm.2 x hx).2
    have hgradArr_int : Integrable (fun x => ‖gradArray v x‖ ^ 2) (pipeMeasure Lz) := by
      have hc : ContinuousOn (fun x => ∑ i : Fin 3, ‖fderivWithin ℝ v closedPipe x (basis3 i)‖ ^ 2)
          closedPipe :=
        continuousOn_finsetSum _ fun i _ =>
          (((hv_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply
            contDiffOn_const).continuousOn.norm.pow 2)
      refine (continuous_pipe_integrable hc).congr ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      change fderivWithin ℝ v closedPipe x (basis3 i) = partial3 i v x
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1)
          open_sub_closed))
    have hlap_inner_int : Integrable (fun x => inner ℝ (lap3R v x) (v x)) (pipeMeasure Lz) := by
      have h1 := (lap_work_zero hL hv_sm hv_per hv_wall).1
      refine (h1.sub hgradArr_int).congr (ae_of_all _ fun x => ?_)
      dsimp only [Pi.sub_apply, v]; ring
    have hI_lap : Integrable (fun x => inner ℝ (ν • lap3R v x) (v x)) (pipeMeasure Lz) :=
      (hlap_inner_int.const_mul ν).congr (ae_of_all _ fun x => (real_inner_smul_left _ _ _).symm)
    have hI_V : Integrable (fun x => inner ℝ (poiseuilleV x • partial3 2 v x) (v x))
        (pipeMeasure Lz) := by
      have hV_sm : ContDiffOn ℝ ∞ (poiseuilleV : Space3 → ℝ) closedPipe :=
        (poiseuilleV_closed_smooth Tmax).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
      have hd2 : ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ v closedPipe x (basis3 2)) closedPipe :=
        (hv_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      refine (continuous_pipe_integrable ((hV_sm.continuousOn.smul hd2.continuousOn).inner hv_sm.continuousOn)).congr ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      change inner ℝ (poiseuilleV x • fderivWithin ℝ v closedPipe x (basis3 2)) (v x) = _
      congr 2
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 2))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1)
          open_sub_closed))
    have hI_W : Integrable (fun x => inner ℝ ((2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) (v x))
        (pipeMeasure Lz) := by
      have hW_sm : ContDiffOn ℝ ∞ (fun x => (2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) closedPipe := by
        have he : (fun x => (2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) =
            fun x => (2 * (x 0 * v x 0 + x 1 * v x 1)) • basis3 2 := by
          funext x; ext c; fin_cases c <;> simp [mkSpace3, basis3, WfieldR]
        rw [he]
        have h0 : ContDiffOn ℝ ∞ (fun x : Space3 => x 0) closedPipe :=
          (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.contDiffOn
        have h1 : ContDiffOn ℝ ∞ (fun x : Space3 => x 1) closedPipe :=
          (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.contDiffOn
        have hv0 : ContDiffOn ℝ ∞ (fun x => v x 0) closedPipe :=
          (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv_sm
        have hv1 : ContDiffOn ℝ ∞ (fun x => v x 1) closedPipe :=
          (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv_sm
        exact (contDiffOn_const.mul ((h0.mul hv0).add (h1.mul hv1))).smul contDiffOn_const
      exact continuous_pipe_integrable (hW_sm.continuousOn.inner hv_sm.continuousOn)
    have hadv_int (a b c : Space3 → Space3) (ha : ContDiffOn ℝ ∞ a closedPipe)
        (hb : ContDiffOn ℝ ∞ b closedPipe) (hc : ContDiffOn ℝ ∞ c closedPipe) :
        Integrable (fun x => inner ℝ (advect3R a b x) (c x)) (pipeMeasure Lz) := by
      have hcl : ContinuousOn (fun x =>
          inner ℝ (∑ i : Fin 3, a x i • fderivWithin ℝ b closedPipe x (basis3 i)) (c x)) closedPipe :=
        (continuousOn_finsetSum _ fun i _ =>
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn ha.continuousOn).smul
            (((hb.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply
              contDiffOn_const).continuousOn)).inner hc.continuousOn
      refine (continuous_pipe_integrable hcl).congr ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      congr 1; unfold advect3R
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; unfold partial3
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1)
          open_sub_closed))
    have hI_vu := hadv_int v (u t) v hv_sm hu_sm hv_sm
    have hI_uv := hadv_int (u t) v v hu_sm hv_sm hv_sm
    have hI_vv := hadv_int v v (u t) hv_sm hv_sm hu_sm
    have hsplit : D =
        (∫ x in PipeFund Lz, inner ℝ (ν • lap3R v x) (v x)) -
        (∫ x in PipeFund Lz, inner ℝ (poiseuilleV x • partial3 2 v x) (v x)) +
        (∫ x in PipeFund Lz, inner ℝ ((2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) (v x)) -
        (∫ x in PipeFund Lz, inner ℝ (advect3R v (u t) x) (v x)) -
        (∫ x in PipeFund Lz, inner ℝ (advect3R (u t) v x) (v x)) := by
      rw [show D = ∫ x in PipeFund Lz, inner ℝ (alongWithin Tmax Tdirection R (t, x)) (v x) from hD_eq]
      have hae : ∀ᵐ x ∂pipeMeasure Lz,
          inner ℝ (alongWithin Tmax Tdirection R (t, x)) (v x) =
          inner ℝ (ν • lap3R v x) (v x) -
          inner ℝ (poiseuilleV x • partial3 2 v x) (v x) +
          inner ℝ ((2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) (v x) -
          inner ℝ (advect3R v (u t) x) (v x) -
          inner ℝ (advect3R (u t) v x) (v x) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        rw [timeDeriv_pde_rhs hs htm hx.1, inner_sub_left, inner_sub_left, inner_add_left,
          inner_sub_left]
      have hI1 : Integrable (fun x => inner ℝ (ν • lap3R v x) (v x) -
          inner ℝ (poiseuilleV x • partial3 2 v x) (v x)) (pipeMeasure Lz) := hI_lap.sub hI_V
      have hI2 : Integrable (fun x => inner ℝ (ν • lap3R v x) (v x) -
          inner ℝ (poiseuilleV x • partial3 2 v x) (v x) +
          inner ℝ ((2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) (v x)) (pipeMeasure Lz) := hI1.add hI_W
      have hI3 : Integrable (fun x => inner ℝ (ν • lap3R v x) (v x) -
          inner ℝ (poiseuilleV x • partial3 2 v x) (v x) +
          inner ℝ ((2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) (v x) -
          inner ℝ (advect3R v (u t) x) (v x)) (pipeMeasure Lz) := hI2.sub hI_vu
      change (∫ x, inner ℝ (alongWithin Tmax Tdirection R (t, x)) (v x) ∂pipeMeasure Lz) = _
      rw [integral_congr_ae hae, integral_sub hI3 hI_uv, integral_sub hI2 hI_vu,
        integral_add hI1 hI_W, integral_sub hI_lap hI_V]; rfl
    have hterm1 : (∫ x in PipeFund Lz, inner ℝ (ν • lap3R v x) (v x)) =
        -ν * normGradL2Pipe Lz v ^ 2 := by
      have h1 := (lap_work_zero hL hv_sm hv_per hv_wall).2
      change (∫ x, (‖gradArray v x‖ ^ 2 + inner ℝ (lap3R v x) (v x)) ∂pipeMeasure Lz) = 0 at h1
      rw [integral_add hgradArr_int hlap_inner_int] at h1
      have hgrad_eq : (∫ x, ‖gradArray v x‖ ^ 2 ∂pipeMeasure Lz) = normGradL2Pipe Lz v ^ 2 := by
        rw [normGradL2Pipe_eq_classical hL hv_sm fun x _ => hv_per x]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [PiLp.norm_sq_eq_of_L2]; rfl
      have hlap_eq : (∫ x, inner ℝ (lap3R v x) (v x) ∂pipeMeasure Lz) = -normGradL2Pipe Lz v ^ 2 := by
        linarith only [h1, hgrad_eq]
      calc (∫ x in PipeFund Lz, inner ℝ (ν • lap3R v x) (v x))
          = ∫ x, ν * inner ℝ (lap3R v x) (v x) ∂pipeMeasure Lz :=
            integral_congr_ae (ae_of_all _ fun x => real_inner_smul_left _ _ _)
        _ = ν * ∫ x, inner ℝ (lap3R v x) (v x) ∂pipeMeasure Lz := integral_const_mul _ _
        _ = -ν * normGradL2Pipe Lz v ^ 2 := by rw [hlap_eq]; ring
    have hterm2 : (∫ x in PipeFund Lz, inner ℝ (poiseuilleV x • partial3 2 v x) (v x)) = 0 :=
      poiseuille_transport_work_zero hL hv_sm hv_per hv_wall
    have hterm3 : (∫ x in PipeFund Lz, inner ℝ ((2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) (v x)) ≤
        2 * normL2Pipe Lz v ^ 2 := by
      have hv_m : MemLp v 2 (pipeMeasure Lz) := pipe_memLp_closed hv_sm.continuousOn
      have hv2_i : Integrable (fun x => 2 * ‖v x‖ ^ 2) (pipeMeasure Lz) :=
        ((memLp_two_iff_integrable_sq_norm hv_m.aestronglyMeasurable).mp hv_m).const_mul 2
      calc (∫ x in PipeFund Lz, inner ℝ ((2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) (v x))
          ≤ ∫ x, 2 * ‖v x‖ ^ 2 ∂pipeMeasure Lz := by
            refine integral_mono_ae hI_W hv2_i ?_
            filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
            calc inner ℝ ((2 : ℝ) • mkSpace3 0 0 (WfieldR v x)) (v x)
                ≤ ‖(2 : ℝ) • mkSpace3 0 0 (WfieldR v x)‖ * ‖v x‖ := real_inner_le_norm _ _
              _ = 2 * ‖mkSpace3 0 0 (WfieldR v x)‖ * ‖v x‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              _ ≤ 2 * ‖v x‖ * ‖v x‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (WfieldR_norm_le hx.1) (by norm_num)) (norm_nonneg _)
              _ = 2 * ‖v x‖ ^ 2 := by ring
        _ = 2 * normL2Pipe Lz v ^ 2 := by
            rw [integral_const_mul, normL2Pipe_sq_eq_integral hv_m]
    have hterm5 : (∫ x in PipeFund Lz, inner ℝ (advect3R (u t) v x) (v x)) = 0 := by
      have hsk := advect_skew_symm hL hu_sm hu_per hu_wall hu_div hv_sm hv_per hv_sm hv_per
      change (∫ x, (inner ℝ (advect3R (u t) v x) (v x) + inner ℝ (advect3R (u t) v x) (v x)) ∂pipeMeasure Lz) = 0 at hsk
      rw [integral_add hI_uv hI_uv] at hsk
      change (∫ x, inner ℝ (advect3R (u t) v x) (v x) ∂pipeMeasure Lz) = 0
      linarith only [hsk]
    have hterm4 : -(∫ x in PipeFund Lz, inner ℝ (advect3R v (u t) x) (v x)) ≤
        (ν / 2) * normGradL2Pipe Lz v ^ 2 + (M_inf ^ 2 / (2 * ν)) * normL2Pipe Lz v ^ 2 := by
      have hsk := advect_skew_symm hL hv_sm hv_per hv_wall hv_div hu_sm hu_per hv_sm hv_per
      change (∫ x, (inner ℝ (advect3R v (u t) x) (v x) + inner ℝ (advect3R v v x) (u t x)) ∂pipeMeasure Lz) = 0 at hsk
      rw [integral_add hI_vu hI_vv] at hsk
      have hflip : -(∫ x in PipeFund Lz, inner ℝ (advect3R v (u t) x) (v x)) =
          ∫ x in PipeFund Lz, inner ℝ (advect3R v v x) (u t x) := by
        change -(∫ x, inner ℝ (advect3R v (u t) x) (v x) ∂pipeMeasure Lz) =
          ∫ x, inner ℝ (advect3R v v x) (u t x) ∂pipeMeasure Lz
        linarith only [hsk]
      rw [hflip]
      have hv_m : MemLp v 2 (pipeMeasure Lz) := pipe_memLp_closed hv_sm.continuousOn
      have hgrad_i : Integrable (fun x => ∑ i : Fin 3, ‖partial3 i v x‖ ^ 2) (pipeMeasure Lz) := by
        have hc : ContinuousOn (fun x => ∑ i : Fin 3, ‖fderivWithin ℝ v closedPipe x (basis3 i)‖ ^ 2)
            closedPipe :=
          continuousOn_finsetSum _ fun i _ =>
            (((hv_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply
              contDiffOn_const).continuousOn.norm.pow 2)
        refine (continuous_pipe_integrable hc).congr ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2; unfold partial3
        exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1)
            open_sub_closed))
      have hv2_i : Integrable (fun x => ‖v x‖ ^ 2) (pipeMeasure Lz) :=
        (memLp_two_iff_integrable_sq_norm hv_m.aestronglyMeasurable).mp hv_m
      have hrhs_i : Integrable (fun x => (ν / 2) * (∑ i : Fin 3, ‖partial3 i v x‖ ^ 2) +
          (M_inf ^ 2 / (2 * ν)) * ‖v x‖ ^ 2) (pipeMeasure Lz) :=
        (hgrad_i.const_mul (ν / 2)).add (hv2_i.const_mul (M_inf ^ 2 / (2 * ν)))
      calc (∫ x in PipeFund Lz, inner ℝ (advect3R v v x) (u t x))
          ≤ ∫ x, ((ν / 2) * (∑ i : Fin 3, ‖partial3 i v x‖ ^ 2) +
              (M_inf ^ 2 / (2 * ν)) * ‖v x‖ ^ 2) ∂pipeMeasure Lz := by
            refine integral_mono_ae hI_vv hrhs_i ?_
            filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
            have hu_inf : ‖u t x‖ ≤ M_inf :=
              (sobolev_Linf_of_H2_closed hL hu_sm (fun y _ => hu_per y) hx).trans
                (mul_le_mul_of_nonneg_left (hM₂ t (Ioo_subset_Icc_self ht))
                  (sobolevLinfConst_pos Lz).le)
            set g : ℝ := Real.sqrt (∑ i : Fin 3, ‖partial3 i v x‖ ^ 2)
            have hg_sq : g ^ 2 = ∑ i : Fin 3, ‖partial3 i v x‖ ^ 2 :=
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hadv_le : ‖advect3R v v x‖ ≤ ‖v x‖ * g := by
              have h1 : ‖advect3R v v x‖ ≤ ∑ i : Fin 3, |v x i| * ‖partial3 i v x‖ := by
                unfold advect3R
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                rw [norm_smul, Real.norm_eq_abs]
              refine h1.trans ?_
              apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
              rw [mul_pow, hg_sq, EuclideanSpace.norm_sq_eq]
              simp only [Real.norm_eq_abs, sq_abs]
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |v x i|)
                (fun i => ‖partial3 i v x‖) |>.trans_eq (by
                  congr 1; exact Finset.sum_congr rfl fun i _ => sq_abs _)
            have hprod : inner ℝ (advect3R v v x) (u t x) ≤ M_inf * ‖v x‖ * g := by
              calc inner ℝ (advect3R v v x) (u t x)
                  ≤ ‖advect3R v v x‖ * ‖u t x‖ := real_inner_le_norm _ _
                _ ≤ (‖v x‖ * g) * M_inf :=
                    mul_le_mul hadv_le hu_inf (norm_nonneg _)
                      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
                _ = M_inf * ‖v x‖ * g := by ring
            have hamgm : M_inf * ‖v x‖ * g ≤ (ν / 2) * g ^ 2 + (M_inf ^ 2 / (2 * ν)) * ‖v x‖ ^ 2 := by
              have hsq : 0 ≤ (ν * g - M_inf * ‖v x‖) ^ 2 := sq_nonneg _
              have h2ν : 0 < 2 * ν := by positivity
              have hle2 : (M_inf * ‖v x‖ * g) * (2 * ν) ≤ ν ^ 2 * g ^ 2 + M_inf ^ 2 * ‖v x‖ ^ 2 := by
                nlinarith [hsq]
              have hdiv : M_inf * ‖v x‖ * g ≤ (ν ^ 2 * g ^ 2 + M_inf ^ 2 * ‖v x‖ ^ 2) / (2 * ν) :=
                (le_div_iff₀ h2ν).mpr hle2
              have hrhs : (ν ^ 2 * g ^ 2 + M_inf ^ 2 * ‖v x‖ ^ 2) / (2 * ν) =
                  (ν / 2) * g ^ 2 + (M_inf ^ 2 / (2 * ν)) * ‖v x‖ ^ 2 := by
                field_simp [hν.ne']
              linarith only [hdiv, hrhs]
            rw [hg_sq] at hamgm
            exact hprod.trans hamgm
        _ = (ν / 2) * normGradL2Pipe Lz v ^ 2 + (M_inf ^ 2 / (2 * ν)) * normL2Pipe Lz v ^ 2 := by
            rw [integral_add (hgrad_i.const_mul _) (hv2_i.const_mul _),
              integral_const_mul, integral_const_mul,
              normGradL2Pipe_eq_classical hL hv_sm (fun x _ => hv_per x),
              normL2Pipe_sq_eq_integral hv_m]
    have hy_ae : v =ᵐ[pipeMeasure Lz] y t := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hv_eq x hx.1
    have hv_H1 := pipe_smooth_inH1 hL hv_sm fun x _ => hv_per x
    have hL2_eq : normL2Pipe Lz v = normL2Pipe Lz (y t) := normL2Pipe_congr_ae hy_ae
    have hGrad_eq : normGradL2Pipe Lz v = normGradL2Pipe Lz (y t) :=
      normGradL2Pipe_congr_ae hL hv_H1 hy_ae
    rw [hsplit, hterm1, hterm2, hterm5, hGrad_eq]
    rw [hL2_eq] at hterm3
    rw [hL2_eq, hGrad_eq] at hterm4
    dsimp only [C₀]
    linarith only [hterm3, hterm4]

theorem u_timeDeriv_L2H1 {Lz ν Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0,
      ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hT : T ∈ Ioo 0 Tmax) :
    let y : ℝ → Space3 → Space3 := fun t x => deriv (fun s => u s x) t
    IntegrableOn (fun t => normGradL2Pipe Lz (y t) ^ 2) (Ioo 0 T) ∧
    MemLp (fun t => normL2Pipe Lz (y t)) 2 (volume.restrict (Ioo 0 T)) ∧
    MemLp (fun t => normGradL2Pipe Lz (y t)) 2 (volume.restrict (Ioo 0 T)) := by
  intro y
  obtain ⟨M, hM_nn, hM⟩ := u_timeDeriv_LinfL2 hL hν hs hH2_all hH2_cont hT
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := H2_bdd_on_Icc hL hT hH2_all hH2_cont
  let U : Field := fun p => u p.1 p.2
  have hU : ContDiffOn ℝ ∞ U (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  let Y : Field := alongWithin Tmax Tdirection U
  have hY : ContDiffOn ℝ ∞ Y (closedTube Tmax) := alongWithin_smooth hU Tdirection
  let Yt : Field := alongWithin Tmax Tdirection Y
  have hYt : ContDiffOn ℝ ∞ Yt (closedTube Tmax) := alongWithin_smooth hY Tdirection
  have hL2_cont : ContinuousOn (fun t => normL2Pipe Lz (y t)) (Ioo 0 Tmax) := by
    have heq : ∀ t ∈ Ioo 0 Tmax,
        normL2Pipe Lz (y t) = Real.sqrt (∫ x in PipeFund Lz, ‖Y (t, x)‖ ^ 2) := by
      intro t ht
      have hYm : MemLp (fun x => Y (t, x)) 2 (pipeMeasure Lz) :=
        pipe_memLp_closed (hY.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx => ⟨ht, hx⟩)
      have hae : y t =ᵐ[pipeMeasure Lz] fun x => Y (t, x) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact (closedTube_hasDerivAt_time hU ht (open_sub_closed hx.1)).deriv
      rw [← Real.sqrt_sq (normL2Pipe_nonneg Lz (y t)), normL2Pipe_congr_ae hae,
        normL2Pipe_sq_eq_integral hYm]; rfl
    exact (pipe_cont_integral_contOn (hY.continuousOn.norm.pow 2)).sqrt.congr heq
  have hGrad_cont : ContinuousOn (fun t => normGradL2Pipe Lz (y t)) (Ioo 0 Tmax) := by
    let Gf : ℝ × Space3 → ℝ := fun p => ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) Y p‖ ^ 2
    have hGf : ContinuousOn Gf (closedTube Tmax) :=
      continuousOn_finsetSum _ fun i _ => (alongWithin_smooth hY (axisDir i)).continuousOn.norm.pow 2
    have heq : ∀ t ∈ Ioo 0 Tmax,
        normGradL2Pipe Lz (y t) = Real.sqrt (∫ x in PipeFund Lz, Gf (t, x)) := by
      intro t ht
      let v := uTimeDerivRep Tmax u t
      obtain ⟨hv_sm, hv_per, _, hv_eq, _⟩ := uTimeDerivRep_props hs ht
      have hv_H1 := pipe_smooth_inH1 hL hv_sm fun x _ => hv_per x
      have hae : v =ᵐ[pipeMeasure Lz] y t := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hv_eq x hx.1
      rw [← normGradL2Pipe_congr_ae hL hv_H1 hae,
        ← Real.sqrt_sq (normGradL2Pipe_nonneg Lz v),
        normGradL2Pipe_eq_classical hL hv_sm fun x _ => hv_per x]
      congr 1
      refine setIntegral_congr_fun (fund_measurable Lz) fun x hx => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx.1⟩,
        ← axis_slice (hY.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨ht, hx.1⟩ i]
      have hev : v =ᶠ[𝓝 x] timeSlice Y t := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with z hz using ite_eq_left (open_sub_closed hz)
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) (hev.fderiv_eq (𝕜 := ℝ))
    exact (pipe_cont_integral_contOn hGf).sqrt.congr heq
  let M_inf : ℝ := sobolevLinfConst Lz * M₂
  let C₀ : ℝ := 2 + M_inf ^ 2 / (2 * ν)
  let B : ℝ := (M ^ 2 + 2 * C₀ * T * M ^ 2) / ν
  have hC₀_nn : 0 ≤ C₀ := by positivity
  let Dfn : ℝ → ℝ := fun t => ∫ x in PipeFund Lz, inner ℝ (Yt (t, x)) (Y (t, x))
  have hD_cont : ContinuousOn Dfn (Ioo 0 Tmax) :=
    pipe_cont_integral_contOn (hYt.continuousOn.inner hY.continuousOn)
  have hsub_int (b c : ℝ) (hb : 0 < b) (hbc : b < c) (hc : c < T) :
      (∫ t in Ioo b c, normGradL2Pipe Lz (y t) ^ 2) ≤ B := by
    have hIcc_sub : Icc b c ⊆ Ioo 0 T := fun s hs => ⟨hb.trans_le hs.1, hs.2.trans_lt hc⟩
    have hIcc_sub' : Icc b c ⊆ Ioo 0 Tmax := fun s hs => ⟨hb.trans_le hs.1, (hs.2.trans_lt hc).trans hT.2⟩
    have hder : ∀ s ∈ uIcc b c, HasDerivAt (fun r => normL2Pipe Lz (y r) ^ 2 / 2) (Dfn s) s := by
      intro s hs'
      rw [uIcc_of_le hbc.le] at hs'
      obtain ⟨D, hD1, hD2, _⟩ := u_timeDeriv_energy_deriv hL hν hs hT hM₂_nn hM₂ (hIcc_sub hs')
      rwa [hD2] at hD1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hD_cont.mono hIcc_sub').intervalIntegrable_of_Icc hbc.le)
    rw [intervalIntegral.integral_of_le hbc.le, integral_Ioc_eq_integral_Ioo] at hftc
    have hG_int : IntegrableOn (fun t => normGradL2Pipe Lz (y t) ^ 2) (Ioo b c) :=
      ((hGrad_cont.mono hIcc_sub').pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hL_int : IntegrableOn (fun t => normL2Pipe Lz (y t) ^ 2) (Ioo b c) :=
      ((hL2_cont.mono hIcc_sub').pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hD_int : IntegrableOn Dfn (Ioo b c) :=
      (hD_cont.mono hIcc_sub').integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hineq : (∫ t in Ioo b c, Dfn t) ≤
        ∫ t in Ioo b c, (-(ν / 2) * normGradL2Pipe Lz (y t) ^ 2 + C₀ * normL2Pipe Lz (y t) ^ 2) := by
      refine integral_mono_ae hD_int ((hG_int.const_mul _).add (hL_int.const_mul _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
      obtain ⟨D, _, hD2, hD3⟩ := u_timeDeriv_energy_deriv hL hν hs hT hM₂_nn hM₂
        (hIcc_sub (Ioo_subset_Icc_self hs'))
      dsimp only [Dfn, Yt, Y, U, C₀, M_inf, y]
      rwa [← hD2]
    rw [integral_add (hG_int.const_mul _) (hL_int.const_mul _),
      integral_const_mul, integral_const_mul] at hineq
    have hL_bd : (∫ t in Ioo b c, normL2Pipe Lz (y t) ^ 2) ≤ T * M ^ 2 := by
      calc (∫ t in Ioo b c, normL2Pipe Lz (y t) ^ 2)
          ≤ ∫ _t in Ioo b c, M ^ 2 := by
            refine integral_mono_ae hL_int (integrableOn_const (by simp)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
            exact pow_le_pow_left₀ (normL2Pipe_nonneg Lz _) (hM s (hIcc_sub (Ioo_subset_Icc_self hs'))) 2
        _ = (c - b) * M ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hbc.le)]
        _ ≤ T * M ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg M)
    have hyb : normL2Pipe Lz (y b) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (normL2Pipe_nonneg Lz _) (hM b ⟨hb, hbc.trans hc⟩) 2
    have hyc : 0 ≤ normL2Pipe Lz (y c) ^ 2 := sq_nonneg _
    have hmain : (ν / 2) * (∫ t in Ioo b c, normGradL2Pipe Lz (y t) ^ 2) ≤
        M ^ 2 / 2 + C₀ * T * M ^ 2 := by
      have := mul_le_mul_of_nonneg_left hL_bd hC₀_nn
      linarith only [hftc, hineq, hyb, hyc, this]
    rw [le_div_iff₀ hν]
    linarith only [hmain]
  have hGrad_sq_int : IntegrableOn (fun t => normGradL2Pipe Lz (y t) ^ 2) (Ioo 0 T) := by
    let g : ℝ → ℝ := fun t => normGradL2Pipe Lz (y t) ^ 2
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)) :=
      ((hGrad_cont.mono (Ioo_subset_Ioo le_rfl hT.2.le)).pow 2).aestronglyMeasurable measurableSet_Ioo
    have hg_nn : ∀ t, 0 ≤ g t := fun _ => sq_nonneg _
    let b : ℕ → ℝ := fun n => T / ((n : ℝ) + 3)
    let c : ℕ → ℝ := fun n => T - T / ((n : ℝ) + 3)
    have hb_pos (n : ℕ) : 0 < b n := div_pos hT.1 (by positivity)
    have hbc_lt (n : ℕ) : b n < c n := by
      dsimp only [b, c]
      have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : T / ((n : ℝ) + 3) ≤ T / 3 := div_le_div_of_nonneg_left hT.1.le (by norm_num) h3
      linarith [hT.1]
    have hc_lt (n : ℕ) : c n < T := sub_lt_self T (hb_pos n)
    let f : ℕ → ℝ → ℝ≥0∞ := fun n => (Ioo (b n) (c n)).indicator (fun t => ENNReal.ofReal (g t))
    have hf_meas (n : ℕ) : AEMeasurable (f n) (volume.restrict (Ioo 0 T)) :=
      (hg_meas.aemeasurable.ennreal_ofReal).indicator measurableSet_Ioo
    have hf_mono : Monotone f := fun m n hmn t => by
      dsimp only [f]
      by_cases ht : t ∈ Ioo (b m) (c m)
      · have hbn : b n ≤ b m := div_le_div_of_nonneg_left hT.1.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 3)
        have hcn : c m ≤ c n := sub_le_sub_left hbn T
        have ht' : t ∈ Ioo (b n) (c n) := ⟨hbn.trans_lt ht.1, ht.2.trans_le hcn⟩
        rw [indicator_of_mem ht, indicator_of_mem ht']
      · rw [indicator_of_notMem ht]; exact bot_le
    have hsup : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (⨆ n, f n t) = ENNReal.ofReal (g t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply le_antisymm
      · refine iSup_le fun n => ?_
        dsimp only [f]
        by_cases h : t ∈ Ioo (b n) (c n)
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h]; exact bot_le
      · have hpos : 0 < min t (T - t) := lt_min ht.1 (sub_pos.mpr ht.2)
        obtain ⟨n, hn⟩ := exists_nat_gt (T / min t (T - t))
        have hbn : b n < min t (T - t) := by
          dsimp only [b]
          rw [div_lt_iff₀ (by positivity)]
          have h1 : T / min t (T - t) < (n : ℝ) + 3 := by linarith
          exact (div_lt_iff₀ hpos).mp h1 |>.trans_eq (mul_comm _ _)
        have hmem : t ∈ Ioo (b n) (c n) :=
          ⟨hbn.trans_le (min_le_left _ _), by
            have := hbn.trans_le (min_le_right _ _)
            dsimp only [c]; linarith⟩
        calc ENNReal.ofReal (g t)
            = f n t := by dsimp only [f]; exact (indicator_of_mem hmem (fun s => ENNReal.ofReal (g s))).symm
          _ ≤ ⨆ k, f k t := le_iSup (fun k => f k t) n
    have hlint : ∫⁻ t in Ioo 0 T, ENNReal.ofReal (g t) ≤ ENNReal.ofReal B := by
      rw [← lintegral_congr_ae hsup, lintegral_iSup' hf_meas (ae_of_all _ fun _ _ _ h => hf_mono h _)]
      refine iSup_le fun n => ?_
      have hsub : Ioo (b n) (c n) ⊆ Ioo 0 T := Ioo_subset_Ioo (hb_pos n).le (hc_lt n).le
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr hsub]
      have hint_n : IntegrableOn g (Ioo (b n) (c n)) :=
        ((hGrad_cont.mono (fun s hs => ⟨(hb_pos n).trans_le hs.1,
          (hs.2.trans_lt (hc_lt n)).trans hT.2⟩)).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ => hg_nn _)]
      exact ENNReal.ofReal_le_ofReal (hsub_int (b n) (c n) (hb_pos n) (hbc_lt n) (hc_lt n))
    refine ⟨hg_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hg_nn _)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hL2_mem : MemLp (fun t => normL2Pipe Lz (y t)) 2 (volume.restrict (Ioo 0 T)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    refine MemLp.of_bound
      ((hL2_cont.mono (Ioo_subset_Ioo le_rfl hT.2.le)).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normL2Pipe_nonneg Lz _)]
    exact hM t ht
  have hGrad_mem : MemLp (fun t => normGradL2Pipe Lz (y t)) 2 (volume.restrict (Ioo 0 T)) := by
    refine (memLp_two_iff_integrable_sq_norm
      ((hGrad_cont.mono (Ioo_subset_Ioo le_rfl hT.2.le)).aestronglyMeasurable measurableSet_Ioo)).mpr ?_
    exact hGrad_sq_int.congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
  exact ⟨hGrad_sq_int, hL2_mem, hGrad_mem⟩

/-! ## 4. Corollaries for `dtW`, `q = (e^{αt} P_0 u_h)_t`, and `b_t = (P_0 u_z)_t` -/

private lemma fluctuation_dt_eq {Lz ν μ Tmax t : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (ht : t ∈ Ioo 0 Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
    deriv (fun s => fluctuation Lz μ s (u s) x) t =
      μ • fluctuation Lz μ t (u t) x +
        Real.exp (μ * t) • nonZeroAxialR Lz (fun z => deriv (fun s => u s z) t) x := by
  have hUo : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Tube Tmax) :=
    hs.2.2.2.2.2.2.1.1.mono (tube_sub_closedTube Tmax)
  have hux : HasDerivAt (fun s => u s x) (deriv (fun s => u s x) t) t := by
    have hd : HasDerivAt (fun r => u r x) (along Tdirection (fun p => u p.1 p.2) (t, x)) t :=
      tube_rate hUo (p := (t, x)) ⟨ht, hx⟩
    rw [show deriv (fun s => u s x) t = along Tdirection (fun p => u p.1 p.2) (t, x) from hd.deriv]
    exact hd
  have hmx : HasDerivAt (fun s => axialMeanR Lz (u s) x)
      (axialMeanR Lz (fun z => deriv (fun s => u s z) t) x) t :=
    (mean_time_vector (Lz := Lz) hUo ht (x := mkSpace2 (x 0) (x 1)) hx).2
  have hnz : HasDerivAt (fun s => nonZeroAxialR Lz (u s) x)
      (nonZeroAxialR Lz (fun z => deriv (fun s => u s z) t) x) t := hux.sub hmx
  have hexp : HasDerivAt (fun s => Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul μ).exp
  have hprod := hexp.smul hnz
  have heq_rhs : Real.exp (μ * t) • nonZeroAxialR Lz (fun z => deriv (fun s => u s z) t) x +
      (μ * Real.exp (μ * t)) • nonZeroAxialR Lz (u t) x =
      μ • fluctuation Lz μ t (u t) x +
        Real.exp (μ * t) • nonZeroAxialR Lz (fun z => deriv (fun s => u s z) t) x := by
    unfold fluctuation; rw [mul_smul, add_comm]
  rw [heq_rhs] at hprod
  exact hprod.deriv

private lemma fluctuation_dt_grad_bound {Lz ν μ Tmax T M₂ : ℝ} {u_in : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hμ : 0 ≤ μ) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo 0 Tmax) (hM₂ : ∀ t ∈ Icc 0 T, normH2Pipe Lz (u t) ≤ M₂)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) ≤
      Real.exp (μ * T) * (μ * M₂ + normGradL2Pipe Lz (fun x => deriv (fun s => u s x) t)) := by
  have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  let w := fluctuation Lz μ t (u t)
  let y : Space3 → Space3 := fun x => deriv (fun s => u s x) t
  have hy_H1 : InH1Pipe Lz y := uTimeDeriv_inH1 hL hs htm
  have hw_H1 : InH1Pipe Lz w := by
    have hu1 := (hs.2.1 t ht.1.le htm.2).1.1
    have hnz1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hL hu1.1).1,
        fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu1 i⟩⟩
    change InH1Pipe Lz (fun x => Real.exp (μ * t) • nonZeroAxialR Lz (u t) x)
    exact ⟨hnz1.1.const_smul (Real.exp (μ * t)),
      fun i => ⟨_, hasWeakDerivPipe_smul (Real.exp (μ * t)) (real_weak hnz1 i)⟩⟩
  have hnz_y_H1 : InH1Pipe Lz (nonZeroAxialR Lz y) :=
    ⟨(nonZeroAxialR_memLp_and_norm_le hL hy_H1.1).1,
      fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hy_H1 i⟩⟩
  obtain ⟨hsum_H1, hgrad_tri⟩ := normGradL2Pipe_linear_comb_le hL hμ (Real.exp_pos _).le hw_H1 hnz_y_H1
  have hae : (fun x => μ • w x + Real.exp (μ * t) • nonZeroAxialR Lz y x) =ᵐ[pipeMeasure Lz]
      fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
      (fluctuation_dt_eq hs htm hx.1).symm
  rw [← normGradL2Pipe_congr_ae hL hsum_H1 hae]
  have hnz_grad_le : normGradL2Pipe Lz (nonZeroAxialR Lz y) ≤ normGradL2Pipe Lz y :=
    nonZeroAxialR_normGrad_le hL hy_H1
  have hexp : Real.exp (μ * t) ≤ Real.exp (μ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hμ)
  have hw_g : normGradL2Pipe Lz w ≤ Real.exp (μ * T) * M₂ :=
    (fluctuation_grad_le_H2 (μ := μ) hL hs htm).trans
      (mul_le_mul hexp (hM₂ t (Ioo_subset_Icc_self ht)) (normH2Pipe_nonneg Lz _) (Real.exp_pos _).le)
  have h1 := mul_le_mul_of_nonneg_left hw_g hμ
  have h2 := mul_le_mul hexp hnz_grad_le (normGradL2Pipe_nonneg Lz _) (Real.exp_pos _).le
  linarith only [hgrad_tri, h1, h2]

theorem fluctuation_dt_regularity {Lz ν μ Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0,
      ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hT : T ∈ Ioo 0 Tmax) :
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let dtW : ℝ → Space3 → Space3 := fun t x => deriv (fun s => w s x) t
    BddAbove ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T) ∧
    MemLp (fun t => normL2Pipe Lz (dtW t)) 2 (volume.restrict (Ioo 0 T)) ∧
    MemLp (fun t => normGradL2Pipe Lz (dtW t)) 2 (volume.restrict (Ioo 0 T)) := by
  intro w dtW
  let y : ℝ → Space3 → Space3 := fun t x => deriv (fun s => u s x) t
  obtain ⟨M, hM_nn, hM⟩ := u_timeDeriv_LinfL2 hL hν hs hH2_all hH2_cont hT
  obtain ⟨_, _, hy_grad_mem⟩ := u_timeDeriv_L2H1 hL hν hs hH2_all hH2_cont hT
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := H2_bdd_on_Icc hL hT hH2_all hH2_cont
  have hU : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hW_sm : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hU
  let Wdt : Field := alongWithin Tmax Tdirection (fun p => w p.1 p.2)
  have hWdt_sm : ContDiffOn ℝ ∞ Wdt (closedTube Tmax) := alongWithin_smooth hW_sm Tdirection
  have hL2_cont : ContinuousOn (fun t => normL2Pipe Lz (dtW t)) (Ioo 0 T) := by
    have heq : ∀ t ∈ Ioo 0 T,
        normL2Pipe Lz (dtW t) = Real.sqrt (∫ x in PipeFund Lz, ‖Wdt (t, x)‖ ^ 2) := by
      intro t ht
      have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      have hWm : MemLp (fun x => Wdt (t, x)) 2 (pipeMeasure Lz) :=
        pipe_memLp_closed (hWdt_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx => ⟨htm, hx⟩)
      have hae : dtW t =ᵐ[pipeMeasure Lz] fun x => Wdt (t, x) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact (closedTube_hasDerivAt_time hW_sm htm (open_sub_closed hx.1)).deriv
      rw [← Real.sqrt_sq (normL2Pipe_nonneg Lz (dtW t)), normL2Pipe_congr_ae hae,
        normL2Pipe_sq_eq_integral hWm]; rfl
    exact ((pipe_cont_integral_contOn (hWdt_sm.continuousOn.norm.pow 2)).mono
      (Ioo_subset_Ioo le_rfl hT.2.le)).sqrt.congr heq
  have hGrad_cont : ContinuousOn (fun t => normGradL2Pipe Lz (dtW t)) (Ioo 0 T) := by
    let Gf : ℝ × Space3 → ℝ := fun p => ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) Wdt p‖ ^ 2
    have hGf : ContinuousOn Gf (closedTube Tmax) :=
      continuousOn_finsetSum _ fun i _ =>
        (alongWithin_smooth hWdt_sm (axisDir i)).continuousOn.norm.pow 2
    have heq : ∀ t ∈ Ioo 0 T,
        normGradL2Pipe Lz (dtW t) = Real.sqrt (∫ x in PipeFund Lz, Gf (t, x)) := by
      intro t ht
      have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      let v : Space3 → Space3 := fun x => Wdt (t, x)
      have hv_sm : ContDiffOn ℝ ∞ v closedPipe :=
        hWdt_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
      have hv_eq : ∀ x ∈ PipeOpen, v x = dtW t x := fun x hx =>
        (closedTube_hasDerivAt_time hW_sm htm (open_sub_closed hx)).deriv.symm
      have hv_per : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x := fun x hx => by
        rw [hv_eq (shiftZ Lz x) hx, hv_eq x hx]
        have heq_s : (fun s => w s (shiftZ Lz x)) =ᶠ[𝓝 t] fun s => w s x := by
          filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs'
          dsimp only [w, fluctuation, nonZeroAxialR]
          rw [(hs.2.2.2.2.2.1 s hs'.1 hs'.2).2.1 x]; rfl
        exact heq_s.deriv_eq
      have hv_H1 := pipe_smooth_inH1 hL hv_sm hv_per
      have hae : v =ᵐ[pipeMeasure Lz] dtW t := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hv_eq x hx.1
      rw [← normGradL2Pipe_congr_ae hL hv_H1 hae,
        ← Real.sqrt_sq (normGradL2Pipe_nonneg Lz v),
        normGradL2Pipe_eq_classical hL hv_sm hv_per]
      congr 1
      refine setIntegral_congr_fun (fund_measurable Lz) fun x hx => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩,
        ← axis_slice (hWdt_sm.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨htm, hx.1⟩ i]
      rfl
    exact ((pipe_cont_integral_contOn hGf).mono (Ioo_subset_Ioo le_rfl hT.2.le)).sqrt.congr heq
  have hdtW_L2 (t : ℝ) (ht : t ∈ Ioo 0 T) :
      normL2Pipe Lz (dtW t) ≤ Real.exp (μ * T) * (μ * M₂ + M) := by
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hw_m : MemLp (w t) 2 (pipeMeasure Lz) :=
      pipe_memLp_closed (hW_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx => ⟨htm, hx⟩)
    have hy_m : MemLp (y t) 2 (pipeMeasure Lz) := (uTimeDeriv_inH1 hL hs htm).1
    have hnz_m := (nonZeroAxialR_memLp_and_norm_le hL hy_m).1
    have hae : dtW t =ᵐ[pipeMeasure Lz]
        fun x => μ • w t x + Real.exp (μ * t) • nonZeroAxialR Lz (y t) x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
        fluctuation_dt_eq hs htm hx.1
    rw [normL2Pipe_congr_ae hae]
    have htri := normL2Pipe_add_le
      (f := fun x => μ • w t x) (g := fun x => Real.exp (μ * t) • nonZeroAxialR Lz (y t) x)
      (hw_m.const_smul μ) (hnz_m.const_smul (Real.exp (μ * t)))
    have hsw : normL2Pipe Lz (fun x => μ • w t x) = μ * normL2Pipe Lz (w t) := by
      rw [normL2Pipe_smul, abs_of_nonneg hμ]
    have hsy : normL2Pipe Lz (fun x => Real.exp (μ * t) • nonZeroAxialR Lz (y t) x) =
        Real.exp (μ * t) * normL2Pipe Lz (nonZeroAxialR Lz (y t)) := by
      rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
    rw [hsw, hsy] at htri
    have hexp : Real.exp (μ * t) ≤ Real.exp (μ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hμ)
    have hw_bd : normL2Pipe Lz (w t) ≤ Real.exp (μ * T) * M₂ := by
      change normL2Pipe Lz (fun x => Real.exp (μ * t) • nonZeroAxialR Lz (u t) x) ≤ _
      rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
      have hu_m := (hs.2.1 t ht.1.le htm.2).1.1.1
      have h1 : normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ M₂ :=
        (nonZeroAxialR_memLp_and_norm_le hL hu_m).2.trans
          ((normL2Pipe_le_normH1Pipe _).trans ((normH1Pipe_le_normH2Pipe _).trans
            (hM₂ t (Ioo_subset_Icc_self ht))))
      exact mul_le_mul hexp h1 (normL2Pipe_nonneg Lz _) (Real.exp_pos _).le
    have hnz_bd : normL2Pipe Lz (nonZeroAxialR Lz (y t)) ≤ M :=
      (nonZeroAxialR_memLp_and_norm_le hL hy_m).2.trans (hM t ht)
    have h1 := mul_le_mul_of_nonneg_left hw_bd hμ
    have h2 := mul_le_mul hexp hnz_bd (normL2Pipe_nonneg Lz _) (Real.exp_pos _).le
    linarith only [htri, h1, h2]
  have hbdd : BddAbove ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T) :=
    ⟨Real.exp (μ * T) * (μ * M₂ + M), by rintro _ ⟨t, ht, rfl⟩; exact hdtW_L2 t ht⟩
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hL2_mem : MemLp (fun t => normL2Pipe Lz (dtW t)) 2 (volume.restrict (Ioo 0 T)) := by
    refine MemLp.of_bound (hL2_cont.aestronglyMeasurable measurableSet_Ioo)
      (Real.exp (μ * T) * (μ * M₂ + M)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normL2Pipe_nonneg Lz _)]
    exact hdtW_L2 t ht
  have hGrad_mem : MemLp (fun t => normGradL2Pipe Lz (dtW t)) 2 (volume.restrict (Ioo 0 T)) := by
    have hdom : MemLp (fun t => Real.exp (μ * T) * (μ * M₂ + normGradL2Pipe Lz (y t))) 2
        (volume.restrict (Ioo 0 T)) :=
      ((memLp_const (μ * M₂)).add hy_grad_mem).const_mul (Real.exp (μ * T))
    refine hdom.mono (hGrad_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normGradL2Pipe_nonneg Lz _),
      Real.norm_of_nonneg (by have := normGradL2Pipe_nonneg Lz (y t); positivity)]
    exact fluctuation_dt_grad_bound hL hμ hs hT hM₂ ht
  exact ⟨hbdd, hL2_mem, hGrad_mem⟩

theorem roll_dt_regularity {Lz ν α Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hα : 0 ≤ α)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0,
      ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hT : T ∈ Ioo 0 Tmax) :
    let W : ℝ → Space2 → Space2 := fun t x => Real.exp (α * t) • zeroModeHoriz Lz (u t) x
    let q : ℝ → Space2 → Space2 := fun t x => deriv (fun s => W s x) t
    BddAbove ((fun t => normL2Disk (q t)) '' Ioo 0 T) ∧
    MemLp (fun t => normL2Disk (q t)) 2 (volume.restrict (Ioo 0 T)) ∧
    MemLp (fun t => normGradL2Disk (q t)) 2 (volume.restrict (Ioo 0 T)) := by
  intro W q
  let y : ℝ → Space3 → Space3 := fun t x => deriv (fun s => u s x) t
  obtain ⟨M, hM_nn, hM⟩ := u_timeDeriv_LinfL2 hL hν hs hH2_all hH2_cont hT
  obtain ⟨_, hy_L2_mem, hy_grad_mem⟩ := u_timeDeriv_L2H1 hL hν hs hH2_all hH2_cont hT
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := H2_bdd_on_Icc hL hT hH2_all hH2_cont
  obtain ⟨hm_sm, _, _⟩ := disk_mean_smooth hL hs
  have hW_sm : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => W p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn).smul hm_sm
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk) :=
    isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let Q : ℝ × Space2 → Space2 := fun p =>
    fderivWithin ℝ (fun r : ℝ × Space2 => W r.1 r.2) (Ioo 0 Tmax ×ˢ ClosedDisk) p (1, 0)
  have hQ_sm : ContDiffOn ℝ ∞ Q (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hW_sm.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hQ_eq {t : ℝ} (ht : t ∈ Ioo 0 Tmax) {x : Space2} (hx : x ∈ Disk) :
      Q (t, x) = q t x := by
    have hd := (hW_sm.differentiableOn (by simp) (t, x) ⟨ht, disk_sub_closed hx⟩).hasFDerivWithinAt
    have hp : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hmem : ∀ᶠ s in 𝓝 t, (s, x) ∈ Ioo 0 Tmax ×ˢ ClosedDisk := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using ⟨hs', disk_sub_closed hx⟩
    exact (hd.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t hp hmem).deriv.symm
  have hL2_cont : ContinuousOn (fun t => normL2Disk (q t)) (Ioo 0 T) := by
    have heq : ∀ t ∈ Ioo 0 T,
        normL2Disk (q t) = Real.sqrt (∫ x in Disk, ‖Q (t, x)‖ ^ 2) := by
      intro t ht
      have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      have hQm : MemLp (fun x => Q (t, x)) 2 diskMeasure :=
        disk_memLp_two (hQ_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx => ⟨htm, hx⟩)
      have hae : q t =ᵐ[diskMeasure] fun x => Q (t, x) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using (hQ_eq htm hx).symm
      rw [← Real.sqrt_sq (normL2Disk_nonneg (q t)), normL2Disk_congr_ae hae,
        normL2Disk_sq_eq_integral hQm]
    exact ((disk_cont_integral_contOn (hQ_sm.continuousOn.norm.pow 2)).mono
      (Ioo_subset_Ioo le_rfl hT.2.le)).sqrt.congr heq
  have hGrad_cont : ContinuousOn (fun t => normGradL2Disk (q t)) (Ioo 0 T) := by
    let DQ (i : Fin 2) : ℝ × Space2 → Space2 := fun p =>
      fderivWithin ℝ Q (Ioo 0 Tmax ×ˢ ClosedDisk) p (0, basis2 i)
    have hDQ_sm (i : Fin 2) : ContDiffOn ℝ ∞ (DQ i) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      (hQ_sm.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
    let Gf : ℝ × Space2 → ℝ := fun p => ∑ i : Fin 2, ‖DQ i p‖ ^ 2
    have hGf : ContinuousOn Gf (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      continuousOn_finsetSum _ fun i _ => (hDQ_sm i).continuousOn.norm.pow 2
    have heq : ∀ t ∈ Ioo 0 T,
        normGradL2Disk (q t) = Real.sqrt (∫ x in Disk, Gf (t, x)) := by
      intro t ht
      have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      have hQt_sm : ContDiffOn ℝ ∞ (fun x => Q (t, x)) ClosedDisk :=
        hQ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
      have hae : q t =ᵐ[diskMeasure] fun x => Q (t, x) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using (hQ_eq htm hx).symm
      have hwk (i : Fin 2) : weakDerivDisk i (q t) =ᵐ[diskMeasure] fun x => DQ i (t, x) := by
        have hcl := disk_classical_weakDeriv hQt_sm i
        have h1 : HasWeakDerivDisk i (q t) (partial2 i (fun x => Q (t, x))) :=
          ⟨hcl.1.ae_eq hae.symm, hcl.2.1, fun φ hφ =>
            (integral_congr_ae (hae.mono fun x hx => congrArg (partial2 i φ x • ·) hx)).trans
              (hcl.2.2 φ hφ)⟩
        have hspec : HasWeakDerivDisk i (q t) (weakDerivDisk i (q t)) := by
          rw [weakDerivDisk, dite_eq_left ⟨_, h1⟩]
          exact (⟨_, h1⟩ : ∃ v, HasWeakDerivDisk i (q t) v).choose_spec
        refine (disk_weak_unique hspec h1).trans ?_
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
        have hnb : Ioo 0 Tmax ×ˢ ClosedDisk ∈ 𝓝 (t, x) :=
          mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨htm, hx⟩)
            (Set.prod_mono Subset.rfl disk_sub_closed)
        dsimp only [DQ]
        rw [fderivWithin_of_mem_nhds hnb]
        have hd := ((hQ_sm.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
        have hcomp := hd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
        exact congrArg (fun L : Space2 →L[ℝ] Space2 => L (basis2 i)) hcomp.fderiv
      unfold normGradL2Disk
      congr 1
      have hterm (i : Fin 2) : normL2Disk (weakDerivDisk i (q t)) ^ 2 =
          ∫ x in Disk, ‖DQ i (t, x)‖ ^ 2 := by
        have hm : MemLp (fun x => DQ i (t, x)) 2 diskMeasure :=
          disk_memLp_two ((hDQ_sm i).continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨htm, hx⟩)
        rw [normL2Disk_congr_ae (hwk i), normL2Disk_sq_eq_integral hm]
      simp_rw [hterm]
      exact (integral_finsetSum Finset.univ fun i _ =>
        continuous_disk_integrable (f := fun x => ‖DQ i (t, x)‖ ^ 2)
          (((hDQ_sm i).continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨htm, hx⟩).norm.pow 2)).symm
    exact ((disk_cont_integral_contOn hGf).mono (Ioo_subset_Ioo le_rfl hT.2.le)).sqrt.congr heq
  have hq_eq {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Space2} (hx : x ∈ Disk) :
      q t x = α • W t x + Real.exp (α * t) • zeroModeHoriz Lz (y t) x := by
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hUo : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Tube Tmax) :=
      hs.2.2.2.2.2.2.1.1.mono (tube_sub_closedTube Tmax)
    let pH : Space3 →L[ℝ] Space2 :=
      ({ toFun := fun v => mkSpace2 (v 0) (v 1)
         map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace2]
         map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace2] } :
        Space3 →ₗ[ℝ] Space2).toContinuousLinearMap
    have hm : HasDerivAt (fun s => zeroModeHoriz Lz (u s) x) (zeroModeHoriz Lz (y t) x) t := by
      have h0 := pH.hasFDerivAt.comp_hasDerivAt t (mean_time_vector (Lz := Lz) hUo htm hx).2
      have h1 : (⇑pH ∘ fun r => axialMeanR Lz (u r) (axialLine x 0)) =
          fun s => zeroModeHoriz Lz (u s) x := by
        funext s; ext c; fin_cases c <;> simp [pH, zeroModeHoriz, axialLine, axialMeanR, mkSpace2, mkSpace3]
      have h2 : pH (axialMeanR Lz (y t) (axialLine x 0)) = zeroModeHoriz Lz (y t) x := by
        ext c; fin_cases c <;> simp [pH, zeroModeHoriz, axialLine, axialMeanR, mkSpace2, mkSpace3]
      rw [h1] at h0; rwa [h2] at h0
    have hexp : HasDerivAt (fun s => Real.exp (α * s)) (α * Real.exp (α * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul α).exp
    have hprod := hexp.smul hm
    have heq_rhs : Real.exp (α * t) • zeroModeHoriz Lz (y t) x +
        (α * Real.exp (α * t)) • zeroModeHoriz Lz (u t) x =
        α • W t x + Real.exp (α * t) • zeroModeHoriz Lz (y t) x := by
      dsimp only [W]; rw [mul_smul, add_comm]
    rw [heq_rhs] at hprod
    exact hprod.deriv
  have hq_L2 (t : ℝ) (ht : t ∈ Ioo 0 T) :
      normL2Disk (q t) ≤ Real.exp (α * T) * Lz ^ (-(1 / 2 : ℝ)) * (α * M₂ + M) := by
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hy_m : MemLp (y t) 2 (pipeMeasure Lz) := (uTimeDeriv_inH1 hL hs htm).1
    have hW_m : MemLp (W t) 2 diskMeasure :=
      disk_memLp_two (hW_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx => ⟨htm, hx⟩)
    have hzm_m : MemLp (zeroModeHoriz Lz (y t)) 2 diskMeasure :=
      (zeroMode_H1_identities hL (uTimeDeriv_inH1 hL hs htm)).1.1
    have hae : q t =ᵐ[diskMeasure]
        fun x => α • W t x + Real.exp (α * t) • zeroModeHoriz Lz (y t) x := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using hq_eq ht hx
    rw [normL2Disk_congr_ae hae]
    have htri := normL2Disk_add_le
      (f := fun x => α • W t x) (g := fun x => Real.exp (α * t) • zeroModeHoriz Lz (y t) x)
      (hW_m.const_smul α) (hzm_m.const_smul (Real.exp (α * t)))
    have hW_s : normL2Disk (fun x => α • W t x) = α * normL2Disk (W t) :=
      disk_norm_smul hα (W t)
    have hzm_s : normL2Disk (fun x => Real.exp (α * t) • zeroModeHoriz Lz (y t) x) =
        Real.exp (α * t) * normL2Disk (zeroModeHoriz Lz (y t)) :=
      disk_norm_smul (Real.exp_pos _).le (zeroModeHoriz Lz (y t))
    rw [hW_s, hzm_s] at htri
    have hexp : Real.exp (α * t) ≤ Real.exp (α * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hα)
    have hW_bd : normL2Disk (W t) ≤ Real.exp (α * T) * (Lz ^ (-(1 / 2 : ℝ)) * M₂) := by
      dsimp only [W]
      rw [disk_norm_smul (Real.exp_pos _).le]
      have hu_m := (hs.2.1 t ht.1.le htm.2).1.1.1
      have h1 : normL2Disk (zeroModeHoriz Lz (u t)) ≤ Lz ^ (-(1 / 2 : ℝ)) * M₂ :=
        (disk_norm_axialMeanR_le hL hu_m).1.trans
          (mul_le_mul_of_nonneg_left
            ((normL2Pipe_le_normH1Pipe _).trans ((normH1Pipe_le_normH2Pipe _).trans
              (hM₂ t (Ioo_subset_Icc_self ht)))) (Real.rpow_nonneg hL.le _))
      exact mul_le_mul hexp h1 (normL2Disk_nonneg _) (Real.exp_pos _).le
    have hzm_bd : normL2Disk (zeroModeHoriz Lz (y t)) ≤ Lz ^ (-(1 / 2 : ℝ)) * M :=
      (disk_norm_axialMeanR_le hL hy_m).1.trans
        (mul_le_mul_of_nonneg_left (hM t ht) (Real.rpow_nonneg hL.le _))
    have h1 := mul_le_mul_of_nonneg_left hW_bd hα
    have h2 := mul_le_mul hexp hzm_bd (normL2Disk_nonneg _) (Real.exp_pos _).le
    linarith only [htri, h1, h2]
  have hq_grad (t : ℝ) (ht : t ∈ Ioo 0 T) :
      normGradL2Disk (q t) ≤
        Real.exp (α * T) * Lz ^ (-(1 / 2 : ℝ)) *
          (α * M₂ + normL2Pipe Lz (y t) + normGradL2Pipe Lz (y t)) := by
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hy_H1 : InH1Pipe Lz (y t) := uTimeDeriv_inH1 hL hs htm
    have hWt_sm : ContDiffOn ℝ ∞ (W t) ClosedDisk :=
      hW_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hzm_H1 := (zeroMode_H1_identities hL hy_H1).1
    have hzm_H1_bd := (zeroMode_H1_identities hL hy_H1).2.2.2.2.1
    have hW_H1 : InH1Disk (W t) :=
      ⟨disk_memLp_two hWt_sm.continuousOn, fun i => ⟨_, disk_classical_weakDeriv hWt_sm i⟩⟩
    have hae : q t =ᵐ[diskMeasure]
        fun x => α • W t x + Real.exp (α * t) • zeroModeHoriz Lz (y t) x := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using hq_eq ht hx
    have hgrad_tri := normGradL2Disk_linear_comb_le hα (Real.exp_pos _).le hW_H1 hzm_H1 hae
    have hexp : Real.exp (α * t) ≤ Real.exp (α * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hα)
    have hW_g : normGradL2Disk (W t) ≤ Real.exp (α * T) * (Lz ^ (-(1 / 2 : ℝ)) * M₂) := by
      have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
        hm_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
      dsimp only [W]
      rw [(disk_weight_norms hm_t (Real.exp_pos _).le).1]
      have h1 : normGradL2Disk (zeroModeHoriz Lz (u t)) ≤ Lz ^ (-(1 / 2 : ℝ)) * M₂ :=
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans
          ((zeroMode_H1_identities hL (hs.2.1 t ht.1.le htm.2).1.1).2.2.2.2.1.trans
            (mul_le_mul_of_nonneg_left
              ((normH1Pipe_le_normH2Pipe _).trans (hM₂ t (Ioo_subset_Icc_self ht)))
              (Real.rpow_nonneg hL.le _)))
      exact mul_le_mul hexp h1 (normGradL2Disk_nonneg _) (Real.exp_pos _).le
    have hzm_g : normGradL2Disk (zeroModeHoriz Lz (y t)) ≤
        Lz ^ (-(1 / 2 : ℝ)) * (normL2Pipe Lz (y t) + normGradL2Pipe Lz (y t)) := by
      have h1 : normGradL2Disk (zeroModeHoriz Lz (y t)) ≤ normH1Disk (zeroModeHoriz Lz (y t)) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      have h2 : normH1Pipe Lz (y t) ≤ normL2Pipe Lz (y t) + normGradL2Pipe Lz (y t) := by
        unfold normH1Pipe
        exact Real.sqrt_le_iff.mpr ⟨add_nonneg (normL2Pipe_nonneg Lz _) (normGradL2Pipe_nonneg Lz _), by
          nlinarith [normL2Pipe_nonneg Lz (y t), normGradL2Pipe_nonneg Lz (y t)]⟩
      exact h1.trans (hzm_H1_bd.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hL.le _)))
    have h1 := mul_le_mul_of_nonneg_left hW_g hα
    have h2 := mul_le_mul hexp hzm_g (normGradL2Disk_nonneg _) (Real.exp_pos _).le
    linarith only [hgrad_tri, h1, h2]
  have hbdd : BddAbove ((fun t => normL2Disk (q t)) '' Ioo 0 T) :=
    ⟨Real.exp (α * T) * Lz ^ (-(1 / 2 : ℝ)) * (α * M₂ + M),
      by rintro _ ⟨t, ht, rfl⟩; exact hq_L2 t ht⟩
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hL2_mem : MemLp (fun t => normL2Disk (q t)) 2 (volume.restrict (Ioo 0 T)) := by
    refine MemLp.of_bound (hL2_cont.aestronglyMeasurable measurableSet_Ioo)
      (Real.exp (α * T) * Lz ^ (-(1 / 2 : ℝ)) * (α * M₂ + M)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normL2Disk_nonneg _)]
    exact hq_L2 t ht
  have hGrad_mem : MemLp (fun t => normGradL2Disk (q t)) 2 (volume.restrict (Ioo 0 T)) := by
    have hdom : MemLp (fun t => Real.exp (α * T) * Lz ^ (-(1 / 2 : ℝ)) *
        (α * M₂ + normL2Pipe Lz (y t) + normGradL2Pipe Lz (y t))) 2 (volume.restrict (Ioo 0 T)) :=
      (((memLp_const (α * M₂)).add hy_L2_mem).add hy_grad_mem).const_mul _
    refine hdom.mono (hGrad_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normGradL2Disk_nonneg _), Real.norm_of_nonneg (by
      have h1 := normL2Pipe_nonneg Lz (y t)
      have h2 := normGradL2Pipe_nonneg Lz (y t)
      have h3 : 0 ≤ Lz ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL.le _
      positivity)]
    exact hq_grad t ht
  exact ⟨hbdd, hL2_mem, hGrad_mem⟩

/-- Explicit constant for the `t → 0+` bound on `‖(e^{αt} P_0 u_h)_t‖_{L²(D)}`. -/
def rollInitConst (Lz : ℝ) : ℝ :=
  5 * Lz ^ (-(1 / 2 : ℝ)) * sobolevLinfConst Lz

lemma rollInitConst_pos {Lz : ℝ} (hL : 0 < Lz) : 0 < rollInitConst Lz := by
  unfold rollInitConst
  have h1 : 0 < Lz ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL _
  have h2 : 0 < sobolevLinfConst Lz := sobolevLinfConst_pos Lz
  positivity

private lemma disk_lap2RVec_normL2_le {w : Space2 → Space2} (hw : ContDiffOn ℝ ∞ w ClosedDisk) :
    MemLp (lap2RVec w) 2 diskMeasure ∧ normL2Disk (lap2RVec w) ≤ 2 * normH2Disk w := by
  have hlap_ae : lap2RVec w =ᵐ[diskMeasure]
      fun x => partial2 0 (partial2 0 w) x + partial2 1 (partial2 1 w) x := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    have hwo := hw.mono disk_sub_closed
    have hpart_j (i j : Fin 2) : partial2 i (partial2 i w) x j =
        partial2 i (partial2 i (fun y => w y j)) x := by
      have hd1 : DifferentiableAt ℝ (partial2 i w) x :=
        (((hwo.fderiv_of_isOpen disk_isOpen (m := ∞) (by simp)).clm_apply
          contDiffOn_const).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
      have h1 : partial2 i (partial2 i w) x j = partial2 i (fun y => partial2 i w y j) x := by
        unfold partial2
        have := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp x
          hd1.hasFDerivAt).fderiv
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) this.symm
      have hev : (fun y => partial2 i w y j) =ᶠ[𝓝 x] partial2 i (fun y => w y j) := by
        filter_upwards [disk_isOpen.mem_nhds hx] with y hy
        have hdw := (hwo.contDiffAt (disk_isOpen.mem_nhds hy)).differentiableAt (by simp)
        unfold partial2
        have := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp y
          hdw.hasFDerivAt).fderiv
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) this.symm
      exact h1.trans (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) (hev.fderiv_eq (𝕜 := ℝ)))
    ext j; fin_cases j <;> simp [lap2RVec, lap2R, mkSpace2, Fin.sum_univ_two, hpart_j]
  have hd2 (i : Fin 2) : MemLp (partial2 i (partial2 i w)) 2 diskMeasure ∧
      normL2Disk (partial2 i (partial2 i w)) ≤ normH2Disk w := by
    let d1 : Space2 → Space2 := fun x => fderivWithin ℝ w ClosedDisk x (basis2 i)
    have hd1_sm : ContDiffOn ℝ ∞ d1 ClosedDisk :=
      (hw.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hwd1 : weakDerivDisk i w =ᵐ[diskMeasure] d1 := by
      filter_upwards [disk_weakDeriv_eq_ae hw i, ae_restrict_mem disk_isOpen.measurableSet] with x h1 hx
      rw [h1]; unfold partial2 d1
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed)]
    have hcl2 := disk_classical_weakDeriv hd1_sm i
    have hwk2 : HasWeakDerivDisk i (weakDerivDisk i w) (partial2 i d1) :=
      ⟨hcl2.1.ae_eq hwd1.symm, hcl2.2.1, fun φ hφ =>
        (integral_congr_ae (hwd1.mono fun x hx => congrArg (partial2 i φ x • ·) hx)).trans
          (hcl2.2.2 φ hφ)⟩
    have hspec2 : HasWeakDerivDisk i (weakDerivDisk i w) (weakDerivDisk i (weakDerivDisk i w)) := by
      let u1 := weakDerivDisk i w
      have hex : ∃ v, HasWeakDerivDisk i u1 v := ⟨partial2 i d1, hwk2⟩
      change HasWeakDerivDisk i u1 (weakDerivDisk i u1)
      rw [weakDerivDisk, dite_eq_left hex]
      exact hex.choose_spec
    have hwd2 := disk_weak_unique hspec2 hwk2
    have hp2 : partial2 i d1 =ᵐ[diskMeasure] partial2 i (partial2 i w) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have hev : d1 =ᶠ[𝓝 x] partial2 i w := by
        filter_upwards [disk_isOpen.mem_nhds hx] with y hy
        unfold d1 partial2
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed)]
      exact congrArg (fun L : Space2 →L[ℝ] Space2 => L (basis2 i)) (hev.fderiv_eq (𝕜 := ℝ))
    refine ⟨hcl2.2.1.ae_eq hp2, ?_⟩
    rw [← normL2Disk_congr_ae hp2, ← normL2Disk_congr_ae hwd2]
    have h1 : normL2Disk (weakDerivDisk i (weakDerivDisk i w)) ≤ normHessL2Disk w := by
      apply Real.le_sqrt_of_sq_le
      calc normL2Disk (weakDerivDisk i (weakDerivDisk i w)) ^ 2
          ≤ ∑ k : Fin 2, normL2Disk (weakDerivDisk i (weakDerivDisk k w)) ^ 2 :=
            Finset.single_le_sum (f := fun k => normL2Disk (weakDerivDisk i (weakDerivDisk k w)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ ≤ ∑ l : Fin 2, ∑ k : Fin 2, normL2Disk (weakDerivDisk l (weakDerivDisk k w)) ^ 2 :=
            Finset.single_le_sum (f := fun l => ∑ k : Fin 2, normL2Disk (weakDerivDisk l (weakDerivDisk k w)) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  have hmem : MemLp (lap2RVec w) 2 diskMeasure := ((hd2 0).1.add (hd2 1).1).ae_eq hlap_ae.symm
  refine ⟨hmem, ?_⟩
  rw [normL2Disk_congr_ae hlap_ae]
  linarith [normL2Disk_add_le (hd2 0).1 (hd2 1).1, (hd2 0).2, (hd2 1).2]

theorem roll_dt_init_bound {Lz ν α Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (_hν1 : ν ≤ 1) (hα0 : 0 ≤ α) (hα : α ≤ ν)
    (hu3 : InH3Pipe Lz u_in) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0,
      ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hT : T ∈ Ioo 0 Tmax) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 (min δ T),
      normL2Disk (fun y => deriv (fun s => Real.exp (α * s) • zeroModeHoriz Lz (u s) y) t) ≤
        rollInitConst Lz * (ν * normH3Pipe Lz u_in + normH3Pipe Lz u_in ^ 2) + ε := by
  let W : ℝ → Space2 → Space2 := fun t y => Real.exp (α * t) • zeroModeHoriz Lz (u t) y
  obtain ⟨hm_sm, _, hwall⟩ := disk_mean_smooth hL hs
  have hW_sm : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => W p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn).smul hm_sm
  have hW_div : ∀ s ∈ Ioo 0 Tmax, ∀ y ∈ Disk, div2R (W s) y = 0 := fun s hs' =>
    (mean_disk_slices (α := α) hL hs hs').1
  have hW_wall : ∀ s ∈ Ioo 0 Tmax, ∀ y : Space2, radSq2 y = 1 → W s y = 0 := fun s hs' y hy => by
    dsimp only [W]; rw [(hwall s hs' y hy).1, smul_zero]
  have hslice (t : ℝ) (ht : t ∈ Ioo 0 T) :
      normL2Disk (fun y => deriv (fun s => W s y) t) ≤
        Real.exp (α * t) * rollInitConst Lz *
          (ν * normH2Pipe Lz (u t) + normH2Pipe Lz (u t) ^ 2) := by
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    obtain ⟨d, hd_sm, hd_eq, hd_div, hd_wall⟩ := disk_div_time (h := W) hW_sm hW_div hW_wall htm
    obtain ⟨p, hp_sm, heq⟩ := (mean_disk_slices (α := α) hL hs htm).2
    let n := nonZeroAxialR Lz (u t)
    let m := zeroModeHoriz Lz (u t)
    have hWt_sm : ContDiffOn ℝ ∞ (W t) ClosedDisk :=
      hW_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
    have hm_t : ContDiffOn ℝ ∞ m ClosedDisk :=
      hm_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
    have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
      hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hu_per : ∀ x ∈ PipeOpen, u t (shiftZ Lz x) = u t x :=
      fun x _ => (hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x
    have hn_sm : ContDiffOn ℝ ∞ n closedPipe :=
      (hs.2.2.2.2.2.2.1.1.sub (mean_closed_smooth hL.le hs.2.2.2.2.2.2.1.1)).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hn_per : ∀ x ∈ PipeOpen, n (shiftZ Lz x) = n x := fun x hx => by
      dsimp only [n, nonZeroAxialR]; rw [hu_per x hx]; rfl
    let a1 : Space2 → Space2 := fun y => ν • lap2RVec (W t) y
    let a2 : Space2 → Space2 := fun y => α • W t y
    let a3 : Space2 → Space2 := fun y => Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y
    let a4 : Space2 → Space2 := fun y => ∑ i : Fin 2, m y i • partial2 i (W t) y
    let H : Space2 → Space2 := fun y => a1 y + a2 y - a3 y - a4 y
    have hH_ae : ∀ y ∈ Disk, d y + grad2R p y = H y := fun y hy => by
      have h1 := (heq y hy).1
      rw [hd_eq y hy]
      dsimp only [H, a1, a2, a3, a4]
      calc deriv (fun s => W s y) t + grad2R p y
          = (deriv (fun s => W s y) t + ν • (-lap2RVec (W t) y) - α • W t y) +
              ν • lap2RVec (W t) y + α • W t y + grad2R p y := by simp [smul_neg]; abel
        _ = _ := by rw [h1]; abel
    have hW_H2 : normH2Disk (W t) ≤ Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * normH2Pipe Lz (u t) := by
      dsimp only [W]
      rw [(disk_weight_norms hm_t (Real.exp_pos _).le).2.2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (zeroMode_H2_le_pipe hL (hH2_all t ht.1.le htm.2)).1
        (Real.exp_pos _).le
    obtain ⟨hlap_m, hlap_bd⟩ := disk_lap2RVec_normL2_le hWt_sm
    have ha1_m : MemLp a1 2 diskMeasure := hlap_m.const_smul ν
    have ha1_bd : normL2Disk a1 ≤
        2 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * (ν * normH2Pipe Lz (u t)) := by
      dsimp only [a1]; rw [disk_norm_smul hν.le]
      have := mul_le_mul_of_nonneg_left (hlap_bd.trans (mul_le_mul_of_nonneg_left hW_H2 (by norm_num))) hν.le
      linarith only [this]
    have ha2_m : MemLp a2 2 diskMeasure := (disk_memLp_two hWt_sm.continuousOn).const_smul α
    have ha2_bd : normL2Disk a2 ≤
        Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * (ν * normH2Pipe Lz (u t)) := by
      dsimp only [a2]; rw [disk_norm_smul hα0]
      have hL2_H2 : normL2Disk (W t) ≤ normH2Disk (W t) :=
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans
          (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
      have h1 := mul_le_mul hα (hL2_H2.trans hW_H2) (normL2Disk_nonneg _) hν.le
      linarith only [h1]
    obtain ⟨hadv_n_m, hadv_n_bd⟩ := advect3R_normL2_le_H2 hL hn_sm hn_per hn_sm hn_per
    have hn_H2_le : normH2Pipe Lz n ≤ normH2Pipe Lz (u t) := by
      have hu2 := hH2_all t ht.1.le htm.2
      have h0 : normL2Pipe Lz n ≤ normL2Pipe Lz (u t) :=
        (nonZeroAxialR_memLp_and_norm_le hL hu2.1.1).2
      have h1 (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i n) ≤
          normL2Pipe Lz (weakDerivPipe Lz i (u t)) := by
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (nonZeroAxialR_hasWeakDerivPipe hL hu2.1 i))]
        exact (nonZeroAxialR_memLp_and_norm_le hL (real_weak hu2.1 i).2.1).2
      have h2 (i j : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j n)) ≤
          normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (u t))) := by
        have hwj := real_weakDerivPipe_eq_ae hL (nonZeroAxialR_hasWeakDerivPipe hL hu2.1 j)
        have hwk := weak_congr (nonZeroAxialR_hasWeakDerivPipe hL (hu2.2 j) i) hwj.symm EventuallyEq.rfl
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwk)]
        exact (nonZeroAxialR_memLp_and_norm_le hL (real_weak (hu2.2 j) i).2.1).2
      have hsq_n : normH2Pipe Lz n ^ 2 = normL2Pipe Lz n ^ 2 +
          (∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i n) ^ 2) +
          (∑ i : Fin 3, ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j n)) ^ 2) := by
        unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
        simp (disch := positivity) only [Real.sq_sqrt]
      have hsq_u : normH2Pipe Lz (u t) ^ 2 = normL2Pipe Lz (u t) ^ 2 +
          (∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (u t)) ^ 2) +
          (∑ i : Fin 3, ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (u t))) ^ 2) := by
        unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
        simp (disch := positivity) only [Real.sq_sqrt]
      apply le_of_sq_le_sq _ (normH2Pipe_nonneg Lz _)
      rw [hsq_n, hsq_u]
      refine add_le_add (add_le_add (pow_le_pow_left₀ (normL2Pipe_nonneg Lz _) h0 2)
        (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (normL2Pipe_nonneg Lz _) (h1 i) 2))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (normL2Pipe_nonneg Lz _) (h2 i j) 2)
    have ha3_m : MemLp a3 2 diskMeasure := by
      have hm := (axialMeanR_memLp_and_norm_le hL hadv_n_m).1
      let pH : Space3 →L[ℝ] Space2 :=
        ({ toFun := fun v => mkSpace2 (v 0) (v 1)
           map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace2]
           map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace2] } :
          Space3 →ₗ[ℝ] Space2).toContinuousLinearMap
      have hzm_m : MemLp (zeroModeHoriz Lz (advect3R n n)) 2 diskMeasure :=
        (pipe_disk_fubini_memLp hL (g := zeroModeHoriz Lz (advect3R n n))
          ((pH.comp_memLp' hm).ae_eq (ae_of_all _ fun x => by
            ext c; fin_cases c <;> simp [pH, zeroModeHoriz, axialMeanR, mkSpace2, mkSpace3]))).1
      exact hzm_m.const_smul (Real.exp (α * t))
    have ha3_bd : normL2Disk a3 ≤
        3 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := by
      dsimp only [a3]; rw [disk_norm_smul (Real.exp_pos _).le]
      have h1 := (disk_norm_axialMeanR_le hL hadv_n_m).1.trans
        (mul_le_mul_of_nonneg_left hadv_n_bd (Real.rpow_nonneg hL.le _))
      have h2 : normH2Pipe Lz n * normH2Pipe Lz n ≤ normH2Pipe Lz (u t) ^ 2 := by
        rw [sq]; exact mul_le_mul hn_H2_le hn_H2_le (normH2Pipe_nonneg Lz _) (normH2Pipe_nonneg Lz _)
      have h3 : 3 * sobolevLinfConst Lz * normH2Pipe Lz n * normH2Pipe Lz n ≤
          3 * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := by
        rw [mul_assoc (3 * sobolevLinfConst Lz)]
        exact mul_le_mul_of_nonneg_left h2 (by have := sobolevLinfConst_pos Lz; positivity)
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hL.le _))
      exact (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans_eq (by ring)
    have ha4_m : MemLp a4 2 diskMeasure := disk_transport_mem hm_t hWt_sm
    have hm_inf (y : Space2) (hy : y ∈ Disk) : ‖m y‖ ≤ sobolevLinfConst Lz * normH2Pipe Lz (u t) := by
      have hemb : embedDisk y = mkSpace3 (y 0) (y 1) 0 := rfl
      have h1 : ‖m y‖ ≤ ‖axialMeanR Lz (u t) (embedDisk y)‖ := by
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [hemb, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
        simp only [m, zeroModeHoriz, mkSpace2, Real.norm_eq_abs, sq_abs,
          WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [sq_nonneg (axialMeanR Lz (u t) (mkSpace3 (y 0) (y 1) 0) 2)]
      refine h1.trans ?_
      unfold axialMeanR
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
      have hint_z : IntegrableOn (fun z => ‖u t (mkSpace3 (y 0) (y 1) z)‖) (Ioo 0 Lz) :=
        (axial_integrable Lz (show embedDisk y ∈ PipeOpen from hy)
          (hu_sm.continuousOn.mono open_sub_closed)).norm
      have hbd_z : (∫ z in Ioo 0 Lz, ‖u t (mkSpace3 (y 0) (y 1) z)‖) ≤
          Lz * (sobolevLinfConst Lz * normH2Pipe Lz (u t)) := by
        calc (∫ z in Ioo 0 Lz, ‖u t (mkSpace3 (y 0) (y 1) z)‖)
            ≤ ∫ _z in Ioo 0 Lz, (sobolevLinfConst Lz * normH2Pipe Lz (u t)) := by
              refine integral_mono_ae hint_z (integrableOn_const (by simp)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
              exact sobolev_Linf_of_H2_closed hL hu_sm hu_per ⟨hy, hz⟩
          _ = Lz * (sobolevLinfConst Lz * normH2Pipe Lz (u t)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal hL.le]
      calc Lz⁻¹ * ‖∫ z in Ioo 0 Lz, u t (mkSpace3 (y 0) (y 1) z)‖
          ≤ Lz⁻¹ * ∫ z in Ioo 0 Lz, ‖u t (mkSpace3 (y 0) (y 1) z)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hL.le)
        _ ≤ Lz⁻¹ * (Lz * (sobolevLinfConst Lz * normH2Pipe Lz (u t))) :=
            mul_le_mul_of_nonneg_left hbd_z (inv_nonneg.mpr hL.le)
        _ = sobolevLinfConst Lz * normH2Pipe Lz (u t) := inv_mul_cancel_left₀ hL.ne' _
    have ha4_bd : normL2Disk a4 ≤
        2 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := by
      have hCu_nn : 0 ≤ sobolevLinfConst Lz * normH2Pipe Lz (u t) :=
        mul_nonneg (sobolevLinfConst_pos Lz).le (normH2Pipe_nonneg Lz _)
      have hterm_m (i : Fin 2) : MemLp (fun y => m y i • partial2 i (W t) y) 2 diskMeasure := by
        have hp_m := (disk_classical_weakDeriv hWt_sm i).2.1
        have hm_i : AEStronglyMeasurable (fun y => m y i) diskMeasure :=
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp_continuousOn
            (hm_t.continuousOn.mono disk_sub_closed)).aestronglyMeasurable disk_isOpen.measurableSet
        refine (hp_m.const_smul (sobolevLinfConst Lz * normH2Pipe Lz (u t))).mono
          (hm_i.smul hp_m.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hCu_nn]
        exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (m y) i).trans (hm_inf y hy)) (norm_nonneg _)
      have hterm_bd (i : Fin 2) : normL2Disk (fun y => m y i • partial2 i (W t) y) ≤
          Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := by
        have hp_m := (disk_classical_weakDeriv hWt_sm i).2.1
        have hle := Lp.norm_le_mul_norm_of_ae_le_mul (f := (hterm_m i).toLp _)
          (g := hp_m.toLp (partial2 i (W t))) (c := sobolevLinfConst Lz * normH2Pipe Lz (u t)) (by
            filter_upwards [(hterm_m i).coeFn_toLp, hp_m.coeFn_toLp,
              ae_restrict_mem disk_isOpen.measurableSet] with y h1 h2 hy
            rw [h1, h2, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (m y) i).trans (hm_inf y hy))
              (norm_nonneg _))
        rw [Lp.norm_toLp _ (hterm_m i), Lp.norm_toLp _ hp_m] at hle
        have hpart_le : normL2Disk (partial2 i (W t)) ≤ normH2Disk (W t) := by
          rw [← normL2Disk_congr_ae (disk_weakDeriv_eq_ae hWt_sm i)]
          have h1 : normL2Disk (weakDerivDisk i (W t)) ≤ normGradL2Disk (W t) :=
            Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => normL2Disk (weakDerivDisk k (W t)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          exact h1.trans ((Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans
            (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))))
        exact (hle.trans (mul_le_mul_of_nonneg_left (hpart_le.trans hW_H2) hCu_nn)).trans_eq (by ring)
      have ha4_eq : a4 = fun y => m y 0 • partial2 0 (W t) y + m y 1 • partial2 1 (W t) y := by
        funext y; simp [a4, Fin.sum_univ_two]
      rw [ha4_eq]
      linarith [normL2Disk_add_le (hterm_m 0) (hterm_m 1), hterm_bd 0, hterm_bd 1]
    have hH_m : MemLp H 2 diskMeasure := ((ha1_m.add ha2_m).sub ha3_m).sub ha4_m
    have hH_bd : normL2Disk H ≤
        Real.exp (α * t) * rollInitConst Lz * (ν * normH2Pipe Lz (u t) + normH2Pipe Lz (u t) ^ 2) := by
      have h1 := normL2Disk_sub_le' (f := fun y => a1 y + a2 y - a3 y) (g := a4)
        ((ha1_m.add ha2_m).sub ha3_m) ha4_m
      have h2 := normL2Disk_sub_le' (f := fun y => a1 y + a2 y) (g := a3)
        (ha1_m.add ha2_m) ha3_m
      have h3 := normL2Disk_add_le (f := a1) (g := a2) ha1_m ha2_m
      have hC1 : 1 ≤ sobolevLinfConst Lz := sobolevLinfConst_ge_one Lz
      have h3_le : 3 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * (ν * normH2Pipe Lz (u t)) ≤
          5 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * sobolevLinfConst Lz *
            (ν * normH2Pipe Lz (u t)) := by
        have hnn : 0 ≤ Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * (ν * normH2Pipe Lz (u t)) := by
          have := Real.rpow_nonneg hL.le (-(1 / 2 : ℝ))
          have := normH2Pipe_nonneg Lz (u t)
          positivity
        nlinarith [hC1, hnn]
      unfold rollInitConst
      change normL2Disk (fun y => a1 y + a2 y - a3 y - a4 y) ≤ _
      linarith only [h1, h2, h3, ha1_bd, ha2_bd, ha3_bd, ha4_bd, h3_le]
    have hp_zero : (∫ y in Disk, inner ℝ (d y) (grad2R p y)) = 0 := by
      rw [disk_inner_divFree_grad hd_sm hd_div hp_sm]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro θ _
      have hw1 : d (diskPt 1 θ) = 0 := hd_wall _ (by
        change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1
        nlinarith [Real.sin_sq_add_cos_sq θ])
      simp [hw1]
    have hd_m : MemLp d 2 diskMeasure := disk_memLp_two hd_sm.continuousOn
    have hp_m : MemLp (grad2R p) 2 diskMeasure := by
      refine (disk_memLp_two (grad2R_contDiff hp_sm).continuousOn).ae_eq ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      ext i; fin_cases i <;>
        simp [grad2R, partial2, fderivWithin_of_mem_nhds
          (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed)]
    have hi_dd : Integrable (fun y => inner ℝ (d y) (d y)) diskMeasure :=
      ((memLp_two_iff_integrable_sq_norm hd_m.aestronglyMeasurable).mp hd_m).congr
        (ae_of_all _ fun y => (real_inner_self_eq_norm_sq _).symm)
    have hi_dp : Integrable (fun y => inner ℝ (d y) (grad2R p y)) diskMeasure := by
      have := L2.integrable_inner (𝕜 := ℝ) (hd_m.toLp d) (hp_m.toLp (grad2R p))
      exact this.congr (by filter_upwards [hd_m.coeFn_toLp, hp_m.coeFn_toLp] with y h1 h2; rw [h1, h2])
    have hd_le_H : normL2Disk d ≤ normL2Disk H := by
      have hpair : normL2Disk d ^ 2 = inner ℝ (hd_m.toLp d) (hH_m.toLp H) := by
        rw [normL2Disk_sq_eq_integral hd_m, L2.inner_def]
        have h1 : (∫ y, ‖d y‖ ^ 2 ∂diskMeasure) = ∫ y, inner ℝ (d y) (H y) ∂diskMeasure := by
          calc (∫ y, ‖d y‖ ^ 2 ∂diskMeasure)
              = ∫ y, inner ℝ (d y) (d y) ∂diskMeasure :=
                integral_congr_ae (ae_of_all _ fun y => (real_inner_self_eq_norm_sq _).symm)
            _ = (∫ y, inner ℝ (d y) (d y) ∂diskMeasure) + ∫ y, inner ℝ (d y) (grad2R p y) ∂diskMeasure := by
                rw [show (∫ y, inner ℝ (d y) (grad2R p y) ∂diskMeasure) = 0 from hp_zero, add_zero]
            _ = ∫ y, (inner ℝ (d y) (d y) + inner ℝ (d y) (grad2R p y)) ∂diskMeasure :=
                (integral_add hi_dd hi_dp).symm
            _ = ∫ y, inner ℝ (d y) (H y) ∂diskMeasure := by
                refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
                rw [← inner_add_right, hH_ae y hy]
        change (∫ y, ‖d y‖ ^ 2 ∂diskMeasure) = _
        rw [h1]
        refine integral_congr_ae ?_
        filter_upwards [hd_m.coeFn_toLp, hH_m.coeFn_toLp] with y h1 h2; rw [h1, h2]
      rcases (normL2Disk_nonneg d).eq_or_lt with h0 | hpos
      · rw [← h0]; exact normL2Disk_nonneg _
      · apply le_of_mul_le_mul_left _ hpos
        rw [← sq, hpair]
        exact (real_inner_le_norm _ _).trans_eq
          (congrArg₂ (· * ·) (Lp.norm_toLp _ hd_m) (Lp.norm_toLp _ hH_m))
    have hq_eq_d : normL2Disk (fun y => deriv (fun s => W s y) t) = normL2Disk d :=
      normL2Disk_congr_ae (by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (hd_eq y hy).symm)
    rw [hq_eq_d]
    exact hd_le_H.trans hH_bd
  have hH2_u0_le : normH2Pipe Lz (u 0) ≤ normH3Pipe Lz u_in := by
    have hu0_eq : u 0 =ᵐ[pipeMeasure Lz] u_in := hs.2.2.1
    have hw_eq (i : Fin 3) : weakDerivPipe Lz i (u 0) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i u_in := by
      have h1 : HasWeakDerivPipe Lz i u_in (weakDerivPipe Lz i u_in) := real_weak hu3.1.1 i
      exact real_weakDerivPipe_eq_ae hL (weak_congr h1 hu0_eq.symm EventuallyEq.rfl)
    have hw2_eq (i j : Fin 3) :
        weakDerivPipe Lz i (weakDerivPipe Lz j (u 0)) =ᵐ[pipeMeasure Lz]
          weakDerivPipe Lz i (weakDerivPipe Lz j u_in) := by
      have h1 : HasWeakDerivPipe Lz i (weakDerivPipe Lz j u_in)
          (weakDerivPipe Lz i (weakDerivPipe Lz j u_in)) := real_weak (hu3.1.2 j) i
      exact real_weakDerivPipe_eq_ae hL (weak_congr h1 (hw_eq j).symm EventuallyEq.rfl)
    have heq : normH2Pipe Lz (u 0) = normH2Pipe Lz u_in := by
      unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
      congr 1; refine congrArg₂ (· + ·) ?_ ?_
      · congr 1; congr 1; refine congrArg₂ (· + ·) ?_ ?_
        · rw [normL2Pipe_congr_ae hu0_eq]
        · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [normL2Pipe_congr_ae (hw_eq i)]
      · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [normL2Pipe_congr_ae (hw2_eq i j)]
    rw [heq]; exact normH2Pipe_le_normH3Pipe u_in
  have hH2_upper : ∀ η > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 (min δ T),
      normH2Pipe Lz (u t) ≤ normH2Pipe Lz (u 0) + η := by
    intro η hη
    obtain ⟨δ, hδ, hclose⟩ := hH2_cont 0 le_rfl hs.1 η hη
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have ht_Tmax : t < Tmax := (ht.2.trans_le (min_le_right _ _)).trans hT.2
    have htri := normH2Pipe_le_add_sub hL (hH2_all t ht.1.le ht_Tmax) (hH2_all 0 le_rfl hs.1)
    have hdist : |t - 0| < δ := by
      rw [sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _)
    linarith [htri, hclose t ht.1.le ht_Tmax hdist]
  intro ε hε
  let C : ℝ := rollInitConst Lz
  have hC : 0 < C := rollInitConst_pos hL
  let A : ℝ := normH3Pipe Lz u_in
  have hcont_f : Continuous (fun p : ℝ × ℝ => Real.exp (α * p.1) * C * (ν * p.2 + p.2 ^ 2)) := by
    fun_prop
  have hval0 : Real.exp (α * 0) * C * (ν * A + A ^ 2) < C * (ν * A + A ^ 2) + ε := by
    simp only [mul_zero, Real.exp_zero, one_mul]; linarith
  have hnhds := hcont_f.continuousAt (x := (0, A)) |>.eventually (gt_mem_nhds hval0)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  obtain ⟨δ₁, hδ₁, hclose⟩ := hH2_upper (r / 2) (half_pos hr)
  refine ⟨min δ₁ (r / 2), lt_min hδ₁ (half_pos hr), fun t ht => ?_⟩
  have ht_T : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have ht_d1 : t ∈ Ioo 0 (min δ₁ T) :=
    ⟨ht.1, lt_min (ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) ht_T.2⟩
  have hH2_t : normH2Pipe Lz (u t) ≤ A + r / 2 := (hclose t ht_d1).trans (by linarith [hH2_u0_le])
  have hlt_r : dist (t, A + r / 2) (0, A) < r := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor
    · rw [sub_zero, abs_of_pos ht.1]
      exact (ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (half_lt_self hr)
    · rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]; exact half_lt_self hr
  have hmon : ν * normH2Pipe Lz (u t) + normH2Pipe Lz (u t) ^ 2 ≤
      ν * (A + r / 2) + (A + r / 2) ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left hH2_t hν.le)
      (pow_le_pow_left₀ (normH2Pipe_nonneg Lz _) hH2_t 2)
  exact (hslice t ht_T).trans
    ((mul_le_mul_of_nonneg_left hmon (mul_nonneg (Real.exp_pos _).le hC.le)).trans (hball hlt_r).le)

theorem streak_dt_regularity {Lz ν Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0,
      ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hT : T ∈ Ioo 0 Tmax) :
    let bt : ℝ → Space2 → ℝ := fun t x => deriv (fun s => zeroModeAxial Lz (u s) x) t
    MemLp (fun t => normH1Disk (bt t)) 2 (volume.restrict (Ioo 0 T)) := by
  intro bt
  let y : ℝ → Space3 → Space3 := fun t x => deriv (fun s => u s x) t
  obtain ⟨_, hy_L2_mem, hy_grad_mem⟩ := u_timeDeriv_L2H1 hL hν hs hH2_all hH2_cont hT
  obtain ⟨_, hz_sm, _⟩ := disk_mean_smooth hL hs
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk) :=
    isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let B : ℝ × Space2 → ℝ := fun p =>
    fderivWithin ℝ (fun r : ℝ × Space2 => zeroModeAxial Lz (u r.1) r.2)
      (Ioo 0 Tmax ×ˢ ClosedDisk) p (1, 0)
  have hB_sm : ContDiffOn ℝ ∞ B (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hz_sm.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hB_eq {t : ℝ} (ht : t ∈ Ioo 0 Tmax) {x : Space2} (hx : x ∈ Disk) :
      B (t, x) = bt t x := by
    have hd := (hz_sm.differentiableOn (by simp) (t, x) ⟨ht, disk_sub_closed hx⟩).hasFDerivWithinAt
    have hp : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hmem : ∀ᶠ s in 𝓝 t, (s, x) ∈ Ioo 0 Tmax ×ˢ ClosedDisk := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using ⟨hs', disk_sub_closed hx⟩
    exact (hd.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t hp hmem).deriv.symm
  have hH1_cont : ContinuousOn (fun t => normH1Disk (bt t)) (Ioo 0 T) := by
    let DB (i : Fin 2) : ℝ × Space2 → ℝ := fun p =>
      fderivWithin ℝ B (Ioo 0 Tmax ×ˢ ClosedDisk) p (0, basis2 i)
    have hDB_sm (i : Fin 2) : ContDiffOn ℝ ∞ (DB i) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      (hB_sm.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
    let Gf : ℝ × Space2 → ℝ := fun p => ‖B p‖ ^ 2 + ∑ i : Fin 2, ‖DB i p‖ ^ 2
    have hGf : ContinuousOn Gf (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      (hB_sm.continuousOn.norm.pow 2).add
        (continuousOn_finsetSum _ fun i _ => (hDB_sm i).continuousOn.norm.pow 2)
    have heq : ∀ t ∈ Ioo 0 T,
        normH1Disk (bt t) = Real.sqrt (∫ x in Disk, Gf (t, x)) := by
      intro t ht
      have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      have hBt_sm : ContDiffOn ℝ ∞ (fun x => B (t, x)) ClosedDisk :=
        hB_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
      have hae : bt t =ᵐ[diskMeasure] fun x => B (t, x) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using (hB_eq htm hx).symm
      have hwk (i : Fin 2) : weakDerivDisk i (bt t) =ᵐ[diskMeasure] fun x => DB i (t, x) := by
        have hcl := disk_classical_weakDeriv hBt_sm i
        have h1 : HasWeakDerivDisk i (bt t) (partial2 i (fun x => B (t, x))) :=
          ⟨hcl.1.ae_eq hae.symm, hcl.2.1, fun φ hφ =>
            (integral_congr_ae (hae.mono fun x hx => congrArg (partial2 i φ x • ·) hx)).trans
              (hcl.2.2 φ hφ)⟩
        have hspec : HasWeakDerivDisk i (bt t) (weakDerivDisk i (bt t)) := by
          rw [weakDerivDisk, dite_eq_left ⟨_, h1⟩]
          exact (⟨_, h1⟩ : ∃ v, HasWeakDerivDisk i (bt t) v).choose_spec
        refine (disk_weak_unique hspec h1).trans ?_
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
        have hnb : Ioo 0 Tmax ×ˢ ClosedDisk ∈ 𝓝 (t, x) :=
          mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨htm, hx⟩)
            (Set.prod_mono Subset.rfl disk_sub_closed)
        dsimp only [DB]
        rw [fderivWithin_of_mem_nhds hnb]
        have hd := ((hB_sm.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
        have hcomp := hd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hcomp.fderiv
      have hBm : MemLp (fun x => B (t, x)) 2 diskMeasure := disk_memLp_two hBt_sm.continuousOn
      have hL2_eq : normL2Disk (bt t) ^ 2 = ∫ x in Disk, ‖B (t, x)‖ ^ 2 := by
        rw [normL2Disk_congr_ae hae, normL2Disk_sq_eq_integral hBm]
      have hDB_int (i : Fin 2) : Integrable (fun x => ‖DB i (t, x)‖ ^ 2) diskMeasure :=
        continuous_disk_integrable (f := fun x => ‖DB i (t, x)‖ ^ 2)
          (((hDB_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hx => ⟨htm, hx⟩).norm.pow 2)
      have hGrad_eq : normGradL2Disk (bt t) ^ 2 = ∫ x in Disk, ∑ i : Fin 2, ‖DB i (t, x)‖ ^ 2 := by
        unfold normGradL2Disk
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hterm (i : Fin 2) : normL2Disk (weakDerivDisk i (bt t)) ^ 2 =
            ∫ x in Disk, ‖DB i (t, x)‖ ^ 2 := by
          have hm : MemLp (fun x => DB i (t, x)) 2 diskMeasure :=
            disk_memLp_two ((hDB_sm i).continuousOn.comp
              (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨htm, hx⟩)
          rw [normL2Disk_congr_ae (hwk i), normL2Disk_sq_eq_integral hm]
        simp_rw [hterm]
        exact (integral_finsetSum Finset.univ fun i _ => hDB_int i).symm
      have hB2_int : Integrable (fun x => ‖B (t, x)‖ ^ 2) diskMeasure :=
        continuous_disk_integrable (f := fun x => ‖B (t, x)‖ ^ 2) (hBt_sm.continuousOn.norm.pow 2)
      have hsum_int : Integrable (fun x => ∑ i : Fin 2, ‖DB i (t, x)‖ ^ 2) diskMeasure :=
        integrable_finsetSum Finset.univ fun i _ => hDB_int i
      unfold normH1Disk
      rw [hL2_eq, hGrad_eq]
      congr 1
      exact (integral_add hB2_int hsum_int).symm
    exact ((disk_cont_integral_contOn hGf).mono (Ioo_subset_Ioo le_rfl hT.2.le)).sqrt.congr heq
  have hbt_bd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      normH1Disk (bt t) ≤ Lz ^ (-(1 / 2 : ℝ)) * (normL2Pipe Lz (y t) + normGradL2Pipe Lz (y t)) := by
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hUo : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Tube Tmax) :=
      hs.2.2.2.2.2.2.1.1.mono (tube_sub_closedTube Tmax)
    have hbt_ae : bt t =ᵐ[diskMeasure] zeroModeAxial Lz (y t) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      let pZ : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 2
      have hm := pZ.hasFDerivAt.comp_hasDerivAt t (mean_time_vector (Lz := Lz) hUo htm hx).2
      have h1 : (⇑pZ ∘ fun r => axialMeanR Lz (u r) (axialLine x 0)) =
          fun s => zeroModeAxial Lz (u s) x := by
        funext s; simp [pZ, zeroModeAxial, axialLine, axialMeanR, mkSpace3]
      have h2 : pZ (axialMeanR Lz (y t) (axialLine x 0)) = zeroModeAxial Lz (y t) x := by
        simp [pZ, zeroModeAxial, axialLine, axialMeanR, mkSpace3]
      rw [h1] at hm; rw [h2] at hm
      exact hm.deriv
    have hy_H1 : InH1Pipe Lz (y t) := uTimeDeriv_inH1 hL hs htm
    have hzm_H1 := (zeroMode_H1_identities hL hy_H1).2.1
    have hzm_bd := (zeroMode_H1_identities hL hy_H1).2.2.2.2.2
    have hH1_eq : normH1Disk (bt t) = normH1Disk (zeroModeAxial Lz (y t)) := by
      have hwd (i : Fin 2) : weakDerivDisk i (bt t) =ᵐ[diskMeasure]
          weakDerivDisk i (zeroModeAxial Lz (y t)) := by
        have hspec2 : HasWeakDerivDisk i (zeroModeAxial Lz (y t))
            (weakDerivDisk i (zeroModeAxial Lz (y t))) := by
          rw [weakDerivDisk, dite_eq_left (hzm_H1.2 i)]; exact (hzm_H1.2 i).choose_spec
        have hwk1 : HasWeakDerivDisk i (bt t) (weakDerivDisk i (zeroModeAxial Lz (y t))) :=
          ⟨hspec2.1.ae_eq hbt_ae.symm, hspec2.2.1, fun φ hφ =>
            (integral_congr_ae (hbt_ae.mono fun x hx => congrArg (partial2 i φ x • ·) hx)).trans
              (hspec2.2.2 φ hφ)⟩
        have hspec1 : HasWeakDerivDisk i (bt t) (weakDerivDisk i (bt t)) := by
          rw [weakDerivDisk, dite_eq_left ⟨_, hwk1⟩]
          exact (⟨_, hwk1⟩ : ∃ w, HasWeakDerivDisk i (bt t) w).choose_spec
        exact disk_weak_unique hspec1 hwk1
      unfold normH1Disk normGradL2Disk
      rw [normL2Disk_congr_ae hbt_ae]
      congr 2; congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [normL2Disk_congr_ae (hwd i)]
    have hH1_le : normH1Pipe Lz (y t) ≤ normL2Pipe Lz (y t) + normGradL2Pipe Lz (y t) := by
      unfold normH1Pipe
      exact Real.sqrt_le_iff.mpr ⟨add_nonneg (normL2Pipe_nonneg Lz _) (normGradL2Pipe_nonneg Lz _), by
        nlinarith [normL2Pipe_nonneg Lz (y t), normGradL2Pipe_nonneg Lz (y t)]⟩
    rw [hH1_eq]
    exact hzm_bd.trans (mul_le_mul_of_nonneg_left hH1_le (Real.rpow_nonneg hL.le _))
  have hdom : MemLp (fun t => Lz ^ (-(1 / 2 : ℝ)) *
      (normL2Pipe Lz (y t) + normGradL2Pipe Lz (y t))) 2 (volume.restrict (Ioo 0 T)) :=
    (hy_L2_mem.add hy_grad_mem).const_mul _
  refine hdom.mono (hH1_cont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (normH1Disk_nonneg _), Real.norm_of_nonneg (by
    have h1 := normL2Pipe_nonneg Lz (y t)
    have h2 := normGradL2Pipe_nonneg Lz (y t)
    have h3 : 0 ≤ Lz ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL.le _
    positivity)]
  exact hbt_bd t ht

end PipePoiseuille
