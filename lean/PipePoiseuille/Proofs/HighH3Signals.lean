-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StokesDataBuild

/-!
# Time interpolation at third order

Three weak derivatives of the weighted fluctuation have continuous
spatial L² norms at positive time. The local-theory integral down to zero
then supplies the L² majorants used in the nonlinear product bound.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- Removing the axial mean contracts each weak derivative through order three. -/
theorem high_H3_projection {Lz μ t : ℝ} {f : Space3 → Space3}
    (hL : 0 < Lz) (hf : InH3Pipe Lz f) :
    normH3Pipe Lz (fluctuation Lz μ t f) ≤ Real.exp (μ * t) * normH3Pipe Lz f := by
  -- Allow any representative of the preceding projected derivative.
  have step {u v : Space3 → Space3} (hu : InH1Pipe Lz u)
      (hv : v =ᵐ[pipeMeasure Lz] fluctuation Lz μ t u) (i : Fin 3) :
      weakDerivPipe Lz i v =ᵐ[pipeMeasure Lz] fluctuation Lz μ t (weakDerivPipe Lz i u) :=
    real_weakDerivPipe_eq_ae hL (weak_congr
      (hasWeakDerivPipe_smul (Real.exp (μ * t)) (nonZeroAxialR_hasWeakDerivPipe hL hu i))
      hv.symm (ae_of_all _ fun _ => rfl))
  have term {u v : Space3 → Space3} (hu : MemLp u 2 (pipeMeasure Lz))
      (hv : v =ᵐ[pipeMeasure Lz] fluctuation Lz μ t u) :
      normL2Pipe Lz v ^ 2 ≤ Real.exp (μ * t) ^ 2 * normL2Pipe Lz u ^ 2 := by
    rw [normL2Pipe_congr_ae hv]
    unfold fluctuation
    rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _), mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ENNReal.toReal_nonneg (nonZeroAxialR_memLp_and_norm_le hL hu).2 2)
      (sq_nonneg _)
  have h0 : fluctuation Lz μ t f =ᵐ[pipeMeasure Lz] fluctuation Lz μ t f :=
    ae_of_all _ fun _ => rfl
  have h1 (i : Fin 3) := step hf.1.1 h0 i
  have h2 (i j : Fin 3) := step (hf.2 j).1 (h1 j) i
  have h3 (i j k : Fin 3) := step ((hf.2 k).2 j) (h2 j k) i
  -- Expand the squared H³ norm into the four sums of squared L² norms.
  unfold normH3Pipe
  rw [← Real.sqrt_sq (Real.exp_pos (μ * t)).le, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  simp (disch := positivity) only [normH2Pipe, normH1Pipe, normGradL2Pipe,
    normHessL2Pipe, normD3L2Pipe, Real.sq_sqrt, mul_add, Finset.mul_sum]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact term hf.1.1.1 h0
  · exact Finset.sum_le_sum fun i _ => term (hf.1.2 i).1 (h1 i)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      term ((hf.2 j).2 i).1 (h2 i j)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => term (real_weak ((hf.2 k).2 j) i).2.1 (h3 i j k)


def geomTime (f g : ℝ → ℝ) : ℝ → ℝ := fun t => Real.sqrt (f t * g t)
def quarterTime (f g : ℝ → ℝ) : ℝ → ℝ := geomTime (geomTime f g) g

lemma geomTime_bound {T : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    MemLp (geomTime f g) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
    timeL2 T (geomTime f g) ≤ Real.sqrt (timeL2 T f * timeL2 T g) := by
  have hpos (t : ℝ) := mul_nonneg (hf0 t) (hg0 t)
  have hfg := hf.integrable_mul hg
  have hm : MemLp (geomTime f g) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have he : AEStronglyMeasurable (geomTime f g) (volume.restrict (Ioo (0 : ℝ) T)) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hfg.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm he]
    refine hfg.congr (ae_of_all _ fun t => ?_)
    change f t * g t = ‖Real.sqrt (f t * g t)‖ ^ 2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hpos t)]
  refine ⟨hm, Real.le_sqrt_of_sq_le ?_⟩
  have he : inner ℝ (hf.toLp f) (hg.toLp g) = timeL2 T (geomTime f g) ^ 2 := by
    rw [L2.inner_def, timeL2_sq_eq_integral hm]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht hu
    rw [ht,hu,Real.inner_apply, geomTime, Real.sq_sqrt (hpos t)]
  rw [← he]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _ |>.trans_eq
    (congrArg₂ (· * ·) (Lp.norm_toLp f hf) (Lp.norm_toLp g hg)))

lemma quarterTime_apply {f g : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t)
    (hg0 : ∀ t, 0 ≤ g t) (t : ℝ) :
    quarterTime f g t = (f t) ^ (1 / 4 : ℝ) * (g t) ^ (3 / 4 : ℝ) := by
  unfold quarterTime geomTime
  rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_mul (hf0 t),
    Real.sqrt_mul (Real.sqrt_nonneg _)]
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul (hf0 t), ← Real.rpow_mul (hg0 t)]
  rw [mul_assoc, ← Real.rpow_add_of_nonneg (hg0 t) (by norm_num) (by norm_num)]
  norm_num

theorem quarterTime_bound {T : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    MemLp (quarterTime f g) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
    timeL2 T (quarterTime f g) ≤ timeL2 T f ^ (1 / 4 : ℝ) * timeL2 T g ^ (3 / 4 : ℝ) := by
  obtain ⟨hm, h1⟩ := geomTime_bound hf hg hf0 hg0
  obtain ⟨hn, h2⟩ := geomTime_bound hm hg (fun _ => Real.sqrt_nonneg _) hg0
  have hf' : 0 ≤ timeL2 T f := ENNReal.toReal_nonneg
  have hg' : 0 ≤ timeL2 T g := ENNReal.toReal_nonneg
  refine ⟨hn, h2.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h1 hg')).trans_eq ?_)⟩
  exact quarterTime_apply (f := fun _ => timeL2 T f) (g := fun _ => timeL2 T g)
    (fun _ => hf') (fun _ => hg') 0

lemma extendSignal {T : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∃ x : TimeL2 ℝ, ‖x‖ = timeL2 T f ∧ ∀ᵐ t : ℝ, x t = (Ioo (0 : ℝ) T).indicator f t := by
  have hm : MemLp ((Ioo (0 : ℝ) T).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hf
  refine ⟨hm.toLp _, ?_, hm.coeFn_toLp⟩
  rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
  rfl

/-- Given the three physical signals, construct the time majorants for
the fluctuation part of `UpperProducts` and the disk source.
All spatial embedding constants can be kept in the product constant. -/
theorem high_interpolation_signals {T Lz : ℝ} (v : RealFlow)
    (hG : MemLp (fun t => normGradL2Pipe Lz (v t)) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (h2 : MemLp (fun t => normH2Pipe Lz (v t)) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (h3 : MemLp (fun t => normH3Pipe Lz (v t)) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    let G := fun t => normGradL2Pipe Lz (v t)
    let H := fun t => normH2Pipe Lz (v t)
    let Y := fun t => normH3Pipe Lz (v t)
    ∃ g j w k : TimeL2 ℝ,
      ‖g‖ = timeL2 T Y ∧
      ‖j‖ ≤ timeL2 T H ^ (1 / 4 : ℝ) * timeL2 T Y ^ (3 / 4 : ℝ) ∧
      ‖w‖ ≤ timeL2 T H ^ (1 / 2 : ℝ) * timeL2 T Y ^ (1 / 2 : ℝ) ∧
      ‖k‖ ≤ timeL2 T G ^ (1 / 4 : ℝ) * timeL2 T H ^ (3 / 4 : ℝ) ∧
      ∀ᵐ t : ℝ, if t ∈ Ioo 0 T then
        g t = Y t ∧ j t = H t ^ (1 / 4 : ℝ) * Y t ^ (3 / 4 : ℝ) ∧
        w t = H t ^ (1 / 2 : ℝ) * Y t ^ (1 / 2 : ℝ) ∧
        k t = G t ^ (1 / 4 : ℝ) * H t ^ (3 / 4 : ℝ)
      else g t = 0 ∧ j t = 0 ∧ w t = 0 ∧ k t = 0 := by
  intro G H Y
  have hG0 : ∀ t, 0 ≤ G t := fun _ => Real.sqrt_nonneg _
  have hH0 : ∀ t, 0 ≤ H t := fun _ => Real.sqrt_nonneg _
  have hY0 : ∀ t, 0 ≤ Y t := fun _ => Real.sqrt_nonneg _
  obtain ⟨hj, bj⟩ := quarterTime_bound h2 h3 hH0 hY0
  obtain ⟨hw, bw⟩ := geomTime_bound h2 h3 hH0 hY0
  obtain ⟨hk, bk⟩ := quarterTime_bound hG h2 hG0 hH0
  obtain ⟨g, eg, ag⟩ := extendSignal h3
  obtain ⟨j, ej, aj⟩ := extendSignal hj
  obtain ⟨w, ew, aw⟩ := extendSignal hw
  obtain ⟨k, ek, ak⟩ := extendSignal hk
  refine ⟨g,j,w,k, eg, ej.trans_le bj, ew.trans_le ?_, ek.trans_le bk, ?_⟩
  · rw [Real.sqrt_mul (show 0 ≤ timeL2 T H from ENNReal.toReal_nonneg),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at bw
    exact bw
  · filter_upwards [ag,aj,aw,ak] with t et ut vt st
    rw [et,ut,vt,st]
    split
    next ht =>
      simp only [indicator_of_mem ht]
      refine ⟨rfl, quarterTime_apply hH0 hY0 t, ?_, quarterTime_apply hG0 hH0 t⟩
      rw [geomTime, Real.sqrt_mul (hH0 t), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    next ht => simp only [indicator_of_notMem ht, and_self]

/-- Uniform interpolation needs no choice of a maximizing time. -/
lemma high_quarter_uniform {T Lz : ℝ} (v : RealFlow)
    (h1 : BddAbove ((fun t => normH1Pipe Lz (v t)) '' Icc 0 T))
    (h2 : BddAbove ((fun t => normH2Pipe Lz (v t)) '' Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    normGradL2Pipe Lz (v t) ^ (1 / 4 : ℝ) * normH2Pipe Lz (v t) ^ (3 / 4 : ℝ) ≤
      sSup ((fun t => normH1Pipe Lz (v t)) '' Icc 0 T) ^ (1 / 4 : ℝ) *
      sSup ((fun t => normH2Pipe Lz (v t)) '' Icc 0 T) ^ (3 / 4 : ℝ) := by
  have hG : normGradL2Pipe Lz (v t) ≤ sSup ((fun t => normH1Pipe Lz (v t)) '' Icc 0 T) :=
    (normGradL2Pipe_le_normH1Pipe _).trans (le_csSup h1 (mem_image_of_mem _ (Ioo_subset_Icc_self ht)))
  have hH : normH2Pipe Lz (v t) ≤ sSup ((fun t => normH2Pipe Lz (v t)) '' Icc 0 T) :=
    le_csSup h2 (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
  exact mul_le_mul (Real.rpow_le_rpow (Real.sqrt_nonneg _) hG (by norm_num))
    (Real.rpow_le_rpow (Real.sqrt_nonneg _) hH (by norm_num))
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg ((Real.sqrt_nonneg _).trans hG) _)



private lemma high_time_integral_cont {Lz Tmax : ℝ} (g : ℝ × Space3 → Space3) (hg : ContinuousOn g (Ioo (0 : ℝ) Tmax ×ˢ closedPipe)) :
    ContinuousOn (fun t => ∫ x in PipeFund Lz, ‖g (t, x)‖ ^ 2) (Ioo (0 : ℝ) Tmax) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  intro t0 ht0
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb : Metric.closedBall t0 ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
    rw [Metric.mem_closedBall] at hs_m
    have hε_eq : ε = δ / 2 := rfl
    exact hsub (show dist s t0 < δ by linarith)
  have hK_comp : IsCompact (Metric.closedBall t0 ε ×ˢ compactPipe Lz) :=
    (isCompact_closedBall t0 ε).prod (compactPipe_isCompact Lz)
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
    ((hg.norm.pow 2).mono (Set.prod_mono hcb fun _ hx => hx.1))
  have hca : ContinuousAt (fun t => ∫ x, ‖g (t, x)‖ ^ 2 ∂pipeMeasure Lz) t0 := by
    refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
      have hsm := hcb (Metric.ball_subset_closedBall hs_b)
      exact ((hg.norm.pow 2).comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hsm, hx⟩).mono
        (fun _ hx => open_sub_closed hx.1) |>.aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM (s, x) ⟨Metric.ball_subset_closedBall hs_b, pipeFund_subset_compactPipe Lz hx⟩).trans
        (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact ((hg.norm.pow 2).comp (continuousOn_id.prodMk continuousOn_const) fun s hs_m =>
        ⟨hs_m, open_sub_closed hx.1⟩).continuousAt (isOpen_Ioo.mem_nhds ht0)
  exact hca.continuousWithinAt

private def JetAgreement (Lz Tmax : ℝ) (w : Field) (v : RealFlow) : Prop :=
  ContDiffOn ℝ ∞ w (closedTube Tmax) ∧
  ∀ t ∈ Ioo (0 : ℝ) Tmax, ∃ f : Space3 → Space3,
    IsAxialPeriodic Lz f ∧ (∀ x ∈ PipeOpen, w (t,x) = f x) ∧
    v t =ᵐ[pipeMeasure Lz] timeSlice w t

private lemma JetAgreement.next {Lz Tmax : ℝ} {w : Field} {v : RealFlow}
    (h : JetAgreement Lz Tmax w v) (hL : 0 < Lz) (i : Fin 3) :
    JetAgreement Lz Tmax (alongWithin Tmax (axisDir i) w)
      (fun t => weakDerivPipe Lz i (v t)) := by
  have hd := alongWithin_smooth h.1 (axisDir i)
  refine ⟨hd, ?_⟩
  intro t ht
  obtain ⟨f,hp,he,ha⟩ := h.2 t ht
  have hi (x : Space3) (hx : x ∈ PipeOpen) : partial3 i (timeSlice w t) x =
      alongWithin Tmax (axisDir i) w (t,x) := by
    rw [alongWithin_eq_along (p := (t,x)) ⟨ht,hx⟩]
    exact axis_slice (h.1.mono (tube_sub_closedTube Tmax)) (p := (t,x)) ⟨ht,hx⟩ i
  refine ⟨partial3 i f, partial3_periodic hp i, ?_, ?_⟩
  · intro x hx
    have eq : timeSlice w t =ᶠ[𝓝 x] f := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using he y hy
    rw [← hi x hx]
    exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (eq.fderiv_eq (𝕜 := ℝ))
  · have hs {b : Field} (hb : ContDiffOn ℝ ∞ b (closedTube Tmax)) :
        ContDiffOn ℝ ∞ (timeSlice b t) closedPipe :=
      hb.comp (f := fun x => (t,x)) (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht,hx⟩)
    have hr := real_vector_classical hL (hs h.1).continuousOn
      (((hs h.1).mono open_sub_closed).differentiableOn (by simp)) (hs hd).continuousOn hi
      (fun x hx => (he _ (show shiftZ Lz x ∈ PipeOpen from hx)).trans ((hp x).trans (he x hx).symm))
    exact real_weakDerivPipe_eq_ae hL (weak_congr hr ha.symm (ae_of_all _ fun _ => rfl))

private lemma JetAgreement.continuous_sq {Lz Tmax : ℝ} {w : Field} {v : RealFlow}
    (h : JetAgreement Lz Tmax w v) :
    ContinuousOn (fun t => normL2Pipe Lz (v t) ^ 2) (Ioo 0 Tmax) := by
  refine ContinuousOn.congr (high_time_integral_cont (Lz := Lz) w h.1.continuousOn) ?_
  intro t ht
  obtain ⟨_,_,_,ha⟩ := h.2 t ht
  have hc : ContinuousOn (timeSlice w t) closedPipe :=
    h.1.continuousOn.comp (f := fun x => (t,x)) (continuousOn_const.prodMk continuousOn_id)
      fun _ hx => ⟨ht,hx⟩
  have hm : MemLp (timeSlice w t) 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm ((hc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable
      (fund_measurable Lz))).mpr (continuous_pipe_integrable (hc.norm.pow 2))
  dsimp only
  rw [normL2Pipe_congr_ae ha, normL2Pipe_sq_eq_integral hm]
  rfl

theorem fluctuation_H3_continuous {Lz μ ν Tmax T : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : T ∈ Ioo (0 : ℝ) Tmax) :
    ContinuousOn (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) (Ioo 0 Tmax) := by
  have hj : JetAgreement Lz Tmax (fun p => fluctuation Lz μ p.1 (u p.1) p.2)
      (fun t => fluctuation Lz μ t (u t)) := by
    refine ⟨fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1, ?_⟩
    intro t ht'
    refine ⟨fluctuation Lz μ t (u t), ?_, fun _ _ => rfl, ae_of_all _ fun _ => rfl⟩
    intro x
    unfold fluctuation nonZeroAxialR
    rw [(hs.2.2.2.2.2.1 t ht'.1 ht'.2).2.1 x]
    rfl
  have h2 := (fluctuation_normH2_memLp hL hμ hs ht).1
  unfold normH3Pipe normD3L2Pipe
  refine ((h2.pow 2).add (ContinuousOn.pow (ContinuousOn.sqrt ?_) 2)).sqrt
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun k _ => (((hj.next hL k).next hL j).next hL i).continuous_sq

/-- Integrability of all three fluctuation signals down to time zero.
The H³ clause is used only on the original solution. -/
theorem high_time_signals_memLp {Lz μ ν Tmax T : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hint : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo (0 : ℝ) T)) :
    let v := fun t => fluctuation Lz μ t (u t)
    MemLp (fun t => normGradL2Pipe Lz (v t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
    MemLp (fun t => normH2Pipe Lz (v t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
    MemLp (fun t => normH3Pipe Lz (v t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  intro v
  have h2 := (fluctuation_normH2_memLp hL hμ hs ht).2
  refine ⟨?_, h2, ?_⟩
  · have hc := (fluctuation_normGrad_continuousOn (μ := μ) hL hs ht.2).mono Ioo_subset_Icc_self
    refine h2.mono' (hc.aestronglyMeasurable measurableSet_Ioo) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ normGradL2Pipe Lz (v t) from Real.sqrt_nonneg _)]
    exact (normGradL2Pipe_le_normH1Pipe _).trans (normH1Pipe_le_normH2Pipe _)
  · have hmeas := ((fluctuation_H3_continuous hL hμ hs ht).mono
      (Ioo_subset_Ioo le_rfl ht.2.le)).aestronglyMeasurable (μ := volume) measurableSet_Ioo
    apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
    refine (hint.const_mul (Real.exp (μ * T) ^ 2)).mono' (hmeas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    have ht'' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht'.1, ht'.2.trans ht.2⟩
    have hu := (hs.2.2.2.2.2.2.1.2 t ht'').2.1
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht'.2.le hμ)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ normH3Pipe Lz (v t) from Real.sqrt_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((high_H3_projection (μ := μ) (t := t) hL hu).trans
        (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))) 2

/-- Construct the time factors used for the upper product and disk bounds
from the local theorem. Spatial L⁴ and L∞ estimates for derivatives are separate. -/
theorem high_H3_time_factors {Lz μ ν Tmax T : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ) (hν : 0 < ν)
    (hlocal : LocalTheory Lz) (hinit : InH3Pipe Lz u₀)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : T ∈ Ioo (0 : ℝ) Tmax) :
    let v := fun t => fluctuation Lz μ t (u t)
    let G := fun t => normGradL2Pipe Lz (v t)
    let H := fun t => normH2Pipe Lz (v t)
    let Y := fun t => normH3Pipe Lz (v t)
    ∃ g j w k : TimeL2 ℝ,
      ‖g‖ = timeL2 T Y ∧
      ‖j‖ ≤ timeL2 T H ^ (1 / 4 : ℝ) * timeL2 T Y ^ (3 / 4 : ℝ) ∧
      ‖w‖ ≤ timeL2 T H ^ (1 / 2 : ℝ) * timeL2 T Y ^ (1 / 2 : ℝ) ∧
      ‖k‖ ≤ timeL2 T G ^ (1 / 4 : ℝ) * timeL2 T H ^ (3 / 4 : ℝ) ∧
      ∀ᵐ t : ℝ, if t ∈ Ioo 0 T then
        g t = Y t ∧ j t = H t ^ (1 / 4 : ℝ) * Y t ^ (3 / 4 : ℝ) ∧
        w t = H t ^ (1 / 2 : ℝ) * Y t ^ (1 / 2 : ℝ) ∧
        k t = G t ^ (1 / 4 : ℝ) * H t ^ (3 / 4 : ℝ)
      else g t = 0 ∧ j t = 0 ∧ w t = 0 ∧ k t = 0 := by
  intro v
  have hi := ((hlocal.ns_local_wellposedness ν hν).2.2 u₀ Tmax u P hinit hs).2.2 T ht.1 ht.2
  obtain ⟨hG, h2, h3⟩ := high_time_signals_memLp hL hμ hs ht hi
  exact high_interpolation_signals v hG h2 h3

end PipePoiseuille
