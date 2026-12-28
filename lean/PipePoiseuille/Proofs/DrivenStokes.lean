-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenDefs
public import PipePoiseuille.Proofs.DrivenKinetic
public import PipePoiseuille.Proofs.StokesDataBuild
public import PipePoiseuille.Proofs.HighPipeStokesGen

/-!
# Level 2 Stokes energy for driven fluctuations (Appendix E)

The response supplies the velocity, pressure and initial data. Only the convection
on the right of the fluctuation equation uses the carrier. The equation gives
slice integrability of that term, so no carrier regularity is required.

The time and energy arguments specialize `StokesDataBuild`. For the elliptic step,
apply `pipe_stokes_H2_general` to each smooth pressure in the approximating
sequence from `stokes_pressure_interpolation`, then pass to the projected force.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace Driven
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## Stationary estimate with a smooth pressure -/

/-- Extend the pressure by zero outside the closed pipe. Periodicity reaches
the wall by taking an interior limit along each radius. -/
private lemma periodic_pressure {Lz : ℝ} {p : Space3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p closedPipe) (hper : ∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) :
    ∃ q : Space3 → ℝ, ContDiffOn ℝ ∞ q closedPipe ∧ IsAxialPeriodic Lz q ∧ EqOn q p closedPipe := by
  let q := closedPipe.indicator p
  have hq : EqOn q p closedPipe := fun _ hx => Set.indicator_of_mem hx _
  refine ⟨q, hp.congr hq, ?_, hq⟩
  intro x
  by_cases hx : x ∈ closedPipe
  · have hx' : shiftZ Lz x ∈ closedPipe := hx
    rw [hq hx', hq hx]
    have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨r, hr, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
    have hi (n : ℕ) : r n • x ∈ PipeOpen := by
      change (r n * x 0) ^ 2 + (r n * x 1) ^ 2 < 1
      rw [mul_pow, mul_pow, ← mul_add]
      have hr2 := pow_lt_one₀ (hr n).1.le (hr n).2 (by decide : 2 ≠ 0)
      exact (mul_le_of_le_one_right (sq_nonneg _) (show x 0 ^ 2 + x 1 ^ 2 ≤ 1 from hx)).trans_lt hr2
    have ht : Tendsto (fun n => r n • x) atTop (𝓝[closedPipe] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => open_sub_closed (hi n)⟩
      simpa only [one_smul] using hlim.smul (tendsto_const_nhds (x := x))
    have hshift : Continuous (shiftZ Lz) := by
      have he : shiftZ Lz = fun y => y + mkSpace3 0 0 Lz := by
        funext y
        ext i
        fin_cases i <;> simp [shiftZ, mkSpace3]
      rw [he]
      exact continuous_id.add continuous_const
    have hsp : ContinuousOn (fun y => p (shiftZ Lz y)) closedPipe :=
      hp.continuousOn.comp hshift.continuousOn (fun _ hy => hy)
    exact tendsto_nhds_unique ((hsp x hx).tendsto.comp ht)
      (((hp.continuousOn x hx).tendsto.comp ht).congr fun n => (hper _ (hi n)).symm)
  · have hx' : shiftZ Lz x ∉ closedPipe := hx
    simp [q, hx, hx']

/-- The stationary estimate for one pressure approximant. Only its gradient
on the open pipe enters the norm. -/
private lemma stokes_elliptic_smooth_pressure {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    {w : Space3 → Space3} (hw : ContDiffOn ℝ ∞ w closedPipe) (hw_per : IsAxialPeriodic Lz w)
    (hw_wall : ∀ x, radSq3 x = 1 → w x = 0) (hw_div : ∀ x ∈ PipeOpen, div3R w x = 0)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    (hlap_m : MemLp (lap3R w) 2 (pipeMeasure Lz))
    {p : Space3 → ℝ} (hp : ContDiffOn ℝ ∞ p closedPipe)
    (hper : ∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) (hgp : MemLp (grad3R p) 2 (pipeMeasure Lz)) :
    normH2Pipe Lz w ≤ stokesKe Lz hL HL * ‖-hlap_m.toLp (lap3R w) + hgp.toLp (grad3R p)‖ := by
  obtain ⟨q, hq, hqp, hqe⟩ := periodic_pressure hp hper
  let Δ : Space3 → Space3 := fun x => ∑ i : Fin 3, pipeD i (pipeD i w) x
  let G : Space3 → Space3 := fun x =>
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv (fun i => pipeD i p x)
  let S : Space3 → Space3 := fun x => -Δ x + G x
  have hΔ : ContDiffOn ℝ ∞ Δ closedPipe := ContDiffOn.sum fun i _ => pipeD_smooth (pipeD_smooth hw i) i
  have hG : ContDiffOn ℝ ∞ G closedPipe :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => pipeD_smooth hp i)
  have hS : ContDiffOn ℝ ∞ S closedPipe := hΔ.neg.add hG
  have he (x : Space3) (hx : x ∈ PipeOpen) : -lap3R w x + grad3R p x = S x := by
    have hwo := hw.mono open_sub_closed
    have heΔ : lap3R w x = Δ x := by
      rw [lap_vector (hwo.differentiableOn (by simp))
        (fun i => (partial3_smooth hwo i).differentiableOn (by simp)) hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pipeD_eq_partial3 _ i hx]
      have hi : partial3 i w =ᶠ[𝓝 x] pipeD i w := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using (pipeD_eq_partial3 w i hy).symm
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) hi.fderiv_eq
    have heG : grad3R p x = G x := by
      ext i
      exact (pipeD_eq_partial3 p i hx).symm
    rw [heΔ, heG]
  have heq (x : Space3) (hx : x ∈ PipeOpen) : -((1 : ℝ) • lap3R w x) + grad3R q x = S x := by
    have heqp : q =ᶠ[𝓝 x] p := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hqe (open_sub_closed hy)
    have hgrad : grad3R q x = grad3R p x := by
      ext i
      change partial3 i q x = partial3 i p x
      unfold partial3
      rw [heqp.fderiv_eq]
    rw [one_smul, hgrad, he x hx]
  have hb := (pipe_stokes_H2_general hL HL one_pos hw hq hS hw_per hqp hw_wall hw_div hw_zero heq).1
  rw [one_mul] at hb
  refine hb.trans_eq (congrArg (stokesKe Lz hL HL * ·) ?_)
  rw [Lp.norm_def]
  apply normL2Pipe_congr_ae
  filter_upwards [ae_restrict_mem (fund_measurable Lz),
    Lp.coeFn_add (-hlap_m.toLp (lap3R w)) (hgp.toLp (grad3R p)),
    Lp.coeFn_neg (hlap_m.toLp (lap3R w)), hlap_m.coeFn_toLp, hgp.coeFn_toLp] with x hx ha hn hl hg
  rw [ha, Pi.add_apply, hn, Pi.neg_apply, hl, hg, he x hx.1]

/-! ## Continuity and spatial estimates for the response -/

/-- Continuity of `t ↦ normGradL2Pipe Lz (fluctuation Lz μ t (u t))` on `Icc 0 T`. -/
lemma fluctuation_normGrad_continuousOn {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t))) (Icc 0 T) := by
  have heq : EqOn (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t)))
      (fun t => Real.exp (μ * t) * normGradL2Pipe Lz (nonZeroAxialR Lz (u t))) (Icc 0 T) := by
    intro t ht
    have hu1 : InH1Pipe Lz (u t) := (hs.2.1 t ht.1 (ht.2.trans_lt hT)).1.1
    have hnz1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hL hu1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu1 i⟩⟩
    dsimp only; unfold fluctuation
    rw [normGradL2Pipe_smul hL _ hnz1, abs_of_pos (Real.exp_pos _)]
  refine ContinuousOn.congr ?_ heq
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
  rw [Metric.continuousOn_iff]
  intro t0 ht0 ε hε
  obtain ⟨δ, hδ, hcont⟩ := hs.2.2.2.1 t0 ht0.1 (ht0.2.trans_lt hT) ε hε
  refine ⟨δ, hδ, fun t ht hdt => ?_⟩
  have hu1 : InH1Pipe Lz (u t) := (hs.2.1 t ht.1 (ht.2.trans_lt hT)).1.1
  have hu2 : InH1Pipe Lz (u t0) := (hs.2.1 t0 ht0.1 (ht0.2.trans_lt hT)).1.1
  have hnz1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
    ⟨(nonZeroAxialR_memLp_and_norm_le hL hu1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu1 i⟩⟩
  have hnz2 : InH1Pipe Lz (nonZeroAxialR Lz (u t0)) :=
    ⟨(nonZeroAxialR_memLp_and_norm_le hL hu2.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu2 i⟩⟩
  have hsub_h1 : InH1Pipe Lz (fun x => u t x - u t0 x) :=
    ⟨hu1.1.sub hu2.1, fun i => ⟨_, real_weak_sub (real_weak hu1 i) (real_weak hu2 i)⟩⟩
  have hsub_nz : InH1Pipe Lz (fun x => nonZeroAxialR Lz (u t) x - nonZeroAxialR Lz (u t0) x) :=
    ⟨hnz1.1.sub hnz2.1, fun i => ⟨_, real_weak_sub (real_weak hnz1 i) (real_weak hnz2 i)⟩⟩
  rw [Real.dist_eq]
  calc |normGradL2Pipe Lz (nonZeroAxialR Lz (u t)) - normGradL2Pipe Lz (nonZeroAxialR Lz (u t0))|
      ≤ normGradL2Pipe Lz (fun x => nonZeroAxialR Lz (u t) x - nonZeroAxialR Lz (u t0) x) :=
        normGradL2Pipe_sub_le hL hnz1 hnz2
    _ = normGradL2Pipe Lz (nonZeroAxialR Lz (fun x => u t x - u t0 x)) :=
        normGradL2Pipe_congr_ae hL hsub_nz (nonZeroAxialR_sub hL hu1.1 hu2.1).symm
    _ ≤ normGradL2Pipe Lz (fun x => u t x - u t0 x) := nonZeroAxialR_normGrad_le hL hsub_h1
    _ ≤ normH1Pipe Lz (fun x => u t x - u t0 x) := normGradL2Pipe_le_normH1Pipe _
    _ < ε := hcont t ht.1 (ht.2.trans_lt hT) (by rwa [Real.dist_eq] at hdt)

/-- Continuity of `t ↦ normH1Pipe Lz (fluctuation Lz μ t (u t))` on `Icc 0 T`. -/
lemma fluctuation_normH1_continuousOn {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normH1Pipe Lz (fluctuation Lz μ t (u t))) (Icc 0 T) := by
  unfold normH1Pipe
  exact (((fluctuation_normL2_continuousOn hL hs hT).pow 2).add
    ((fluctuation_normGrad_continuousOn hL hs hT).pow 2)).sqrt

private lemma fluctuation_zero_axial {Lz μ t : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContinuousOn f PipeOpen) {x : Space3} (hx : x ∈ PipeOpen) :
    ∫ z in Ioo (0 : ℝ) Lz, fluctuation Lz μ t f (mkSpace3 (x 0) (x 1) z) = 0 := by
  have hi : IntegrableOn (fun z => f (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    axial_integrable Lz hx hf
  have hmc (z : ℝ) : axialMeanR Lz f (mkSpace3 (x 0) (x 1) z) = axialMeanR Lz f x := by
    unfold axialMeanR; simp [mkSpace3]
  unfold fluctuation nonZeroAxialR
  simp_rw [hmc]
  rw [integral_smul, integral_sub hi (integrableOn_const (by simp)), setIntegral_const,
    Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
  unfold axialMeanR
  rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_self, smul_zero]

private lemma closedPipe_slab_compact (Lz : ℝ) :
    IsCompact {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} := by
  have he : Prod.snd '' (Icc (0 : ℝ) 0 ×ˢ (closedPipe ∩ {x : Space3 | 0 ≤ x 2 ∧ x 2 ≤ Lz})) =
      {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} := by
    ext x
    exact ⟨by rintro ⟨⟨s, y⟩, ⟨_, hy⟩, rfl⟩; exact hy, fun hx => ⟨(0, x), ⟨⟨le_rfl, le_rfl⟩, hx⟩, rfl⟩⟩
  rw [← he]
  exact (slabBox_compact 0 0 Lz).image continuous_snd

private lemma continuous_pipe_integral_time {Lz Tmax : ℝ} {g : ℝ × Space3 → ℝ}
    (hg : ContinuousOn g (closedTube Tmax)) :
    ContinuousOn (fun t => ∫ x, g (t, x) ∂pipeMeasure Lz) (Ioo (0 : ℝ) Tmax) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  intro t0 ht0
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb : Metric.closedBall t0 ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
    rw [Metric.mem_closedBall] at hs_m
    have hε_eq : ε = δ / 2 := rfl
    exact hsub (show dist s t0 < δ by linarith)
  have hK_comp : IsCompact (Metric.closedBall t0 ε ×ˢ {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz}) :=
    (isCompact_closedBall t0 ε).prod (closedPipe_slab_compact Lz)
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono hcb fun _ hx => hx.1))
  have hca : ContinuousAt (fun t => ∫ x, g (t, x) ∂pipeMeasure Lz) t0 := by
    refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
      have hsm := hcb (Metric.ball_subset_closedBall hs_b)
      exact (hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hsm, hx⟩).mono
        (fun _ hx => open_sub_closed hx.1) |>.aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM (s, x) ⟨Metric.ball_subset_closedBall hs_b, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans
        (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hg.comp (continuousOn_id.prodMk continuousOn_const) fun s hs_m =>
        ⟨hs_m, open_sub_closed hx.1⟩).continuousAt (isOpen_Ioo.mem_nhds ht0)
  exact hca.continuousWithinAt

/-! ## Time derivative of `‖∇ w(t)‖² / 2` and slicewise Stokes inequality -/

/-- Work integral for the derivative of half the squared gradient norm.
The integrand uses derivatives within the closed tube to include the wall. -/
private def gradWork (Lz Tmax : ℝ) (w : RealFlow) (t : ℝ) : ℝ :=
  let D := fun i => alongWithin Tmax (axisDir i) (fun q => w q.1 q.2)
  ∫ x, ∑ i : Fin 3, inner ℝ (alongWithin Tmax Tdirection (D i) (t, x)) (D i (t, x)) ∂pipeMeasure Lz

private lemma gradWork_continuousOn {Lz Tmax : ℝ} {w : RealFlow}
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => w q.1 q.2) (closedTube Tmax)) :
    ContinuousOn (gradWork Lz Tmax w) (Ioo (0 : ℝ) Tmax) := by
  let D := fun i => alongWithin Tmax (axisDir i) (fun q => w q.1 q.2)
  have hD (i) : ContDiffOn ℝ ∞ (D i) (closedTube Tmax) := alongWithin_smooth hw _
  exact continuous_pipe_integral_time (g := fun q =>
    ∑ i : Fin 3, inner ℝ (alongWithin Tmax Tdirection (D i) q) (D i q))
    (continuousOn_finsetSum _ fun i _ =>
      (alongWithin_smooth (hD i) Tdirection).continuousOn.inner (hD i).continuousOn)

set_option maxHeartbeats 800000 in
private lemma hasDerivAt_normGrad_sq_half {carrier : RealFlow} {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz)
    (hs : DrivenOn carrier Lz ν u₀ Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hdt_m : MemLp (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) 2 (pipeMeasure Lz))
    (hlap_m : MemLp (lap3R (fluctuation Lz μ t (u t))) 2 (pipeMeasure Lz)) :
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let dt_E : PipeSlice Lz := hdt_m.toLp (fun x => deriv (fun s => w s x) t)
    let lap_E : PipeSlice Lz := hlap_m.toLp (lap3R (w t))
    let dq_E : PipeSlice Lz :=
      haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
        (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
      (closedZeroAxialGradSubmodule Lz).starProjection lap_E
    HasDerivAt (fun s => normGradL2Pipe Lz (w s) ^ 2 / 2) (inner ℝ dt_E (-lap_E + dq_E)) t ∧
      inner ℝ dt_E (-lap_E + dq_E) = gradWork Lz Tmax w t := by
  intro w dt_E lap_E dq_E
  have : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hw_joint : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => w q.1 q.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  -- Smoothness of spatial partial derivatives on `(0, Tmax) × closedPipe`
  have htube_unique : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
  let D_sp (i : Fin 3) : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (0, basis3 i)
  let D_t : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (1, 0)
  let D_tsp (i : Fin 3) : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (D_sp i) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (1, 0)
  have hD_sp_sm (i : Fin 3) : ContDiffOn ℝ ∞ (D_sp i) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    (hw_joint.fderivWithin htube_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD_t_sm : ContDiffOn ℝ ∞ D_t (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    (hw_joint.fderivWithin htube_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD_tsp_sm (i : Fin 3) : ContDiffOn ℝ ∞ (D_tsp i) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    ((hD_sp_sm i).fderivWithin htube_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD_sp_eq (i : Fin 3) {s : ℝ} (hs_m : s ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
      D_sp i (s, x) = partial3 i (w s) x := by
    exact (alongWithin_eq_along (p := (s,x)) (w := fun p => w p.1 p.2)
      (e := axisDir i) (T := Tmax) ⟨hs_m, hx⟩).trans
        (axis_slice (hw_joint.mono (tube_sub_closedTube Tmax)) (p := (s,x)) ⟨hs_m, hx⟩ i).symm
  have hD_t_eq {s : ℝ} (hs_m : s ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ closedPipe) :
      D_t (s, x) = deriv (fun r => w r x) s := by
    have hcd : HasFDerivWithinAt (fun p : ℝ × Space3 => w p.1 p.2)
        (fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) (s, x))
        (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) (s, x) :=
      (hw_joint.differentiableOn (by simp) (s, x) ⟨hs_m, hx⟩).hasFDerivWithinAt
    have hline : HasDerivAt (fun r : ℝ => (r, x)) (1, (0 : Space3)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hmaps : MapsTo (fun r : ℝ => (r, x)) (Ioo (0 : ℝ) Tmax) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
      fun r hr => ⟨hr, hx⟩
    have hcomp := hcd.comp_hasDerivWithinAt s hline.hasDerivWithinAt hmaps
    have hopen : HasDerivAt (fun r => w r x) (D_t (s, x)) s :=
      hcomp.hasDerivAt (isOpen_Ioo.mem_nhds hs_m)
    exact hopen.deriv.symm
  have hD_sp_deriv (i : Fin 3) {s : ℝ} (hs_m : s ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ closedPipe) :
      HasDerivAt (fun r => D_sp i (r, x)) (D_tsp i (s, x)) s := by
    have hcd := ((hD_sp_sm i).differentiableOn (by simp) (s, x) ⟨hs_m, hx⟩).hasFDerivWithinAt
    have hline : HasDerivAt (fun r : ℝ => (r, x)) (1, (0 : Space3)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hmaps : MapsTo (fun r : ℝ => (r, x)) (Ioo (0 : ℝ) Tmax) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
      fun r hr => ⟨hr, hx⟩
    exact (hcd.comp_hasDerivWithinAt s hline.hasDerivWithinAt hmaps).hasDerivAt
      (isOpen_Ioo.mem_nhds hs_m)
  -- Pick `δ > 0` so `closedBall t δ ⊆ Ioo 0 Tmax` and bound `F'(s, x)` uniformly on `closedBall t δ × closedPipe`
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  set ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_sub : Metric.closedBall t ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
    rw [Metric.mem_closedBall] at hs_m
    have hε_eq : ε = δ / 2 := rfl
    exact hδ_sub (show dist s t < δ by linarith)
  let F : ℝ → Space3 → ℝ := fun s x => (∑ i : Fin 3, ‖D_sp i (s, x)‖ ^ 2) / 2
  let F' : ℝ → Space3 → ℝ := fun s x => ∑ i : Fin 3, inner ℝ (D_tsp i (s, x)) (D_sp i (s, x))
  have hF'_cont : ContinuousOn (fun q : ℝ × Space3 => F' q.1 q.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    continuousOn_finsetSum _ fun i _ => (hD_tsp_sm i).continuousOn.inner (hD_sp_sm i).continuousOn
  have hK_comp : IsCompact (Metric.closedBall t ε ×ˢ ({x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz})) :=
    (isCompact_closedBall t ε).prod (closedPipe_slab_compact Lz)
  have hK_sub : Metric.closedBall t ε ×ˢ {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} ⊆
      Ioo (0 : ℝ) Tmax ×ˢ closedPipe :=
    Set.prod_mono hε_sub fun _ hx => hx.1
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF'_cont.mono hK_sub)
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hbd_int : Integrable (fun _ : Space3 => max M 0) (pipeMeasure Lz) := integrable_const (max M 0)
  have hdiff_int : HasDerivAt (fun s => ∫ x, F s x ∂pipeMeasure Lz) (∫ x, F' t x ∂pipeMeasure Lz) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := fun _ => max M 0)
      (Metric.ball_mem_nhds t hε_pos) ?_ ?_ ?_ ?_ hbd_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hε_pos] with s hs_b
      have hsm : s ∈ Ioo (0 : ℝ) Tmax := hε_sub (Metric.ball_subset_closedBall hs_b)
      have hc : ContinuousOn (F s) closedPipe :=
        (continuousOn_finsetSum _ fun i _ =>
          ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hx => ⟨hsm, hx⟩).norm.pow 2).div_const 2
      exact (hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
    · have hc : ContinuousOn (F t) closedPipe :=
        (continuousOn_finsetSum _ fun i _ =>
          ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hx => ⟨ht, hx⟩).norm.pow 2).div_const 2
      exact continuous_pipe_integrable hc
    · have hc : ContinuousOn (F' t) closedPipe :=
        continuousOn_finsetSum _ fun i _ =>
          ((hD_tsp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩).inner
            ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
      exact (hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs_b
      have hs_cb : s ∈ Metric.closedBall t ε := Metric.ball_subset_closedBall hs_b
      have hq_mem : (s, x) ∈ Metric.closedBall t ε ×ˢ {y : Space3 | radSq3 y ≤ 1 ∧ y 2 ∈ Icc (0 : ℝ) Lz} :=
        ⟨hs_cb, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩
      exact (hM (s, x) hq_mem).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs_b
      have hsm : s ∈ Ioo (0 : ℝ) Tmax := hε_sub (Metric.ball_subset_closedBall hs_b)
      have hx_cl : x ∈ closedPipe := open_sub_closed hx.1
      have hterm (i : Fin 3) : HasDerivAt (fun r => ‖D_sp i (r, x)‖ ^ 2)
          (2 * inner ℝ (D_tsp i (s, x)) (D_sp i (s, x))) s := by
        have hd := hD_sp_deriv i hsm hx_cl
        have h1 := hd.inner ℝ hd
        have heq : (fun r => inner ℝ (D_sp i (r, x)) (D_sp i (r, x))) = fun r => ‖D_sp i (r, x)‖ ^ 2 :=
          funext fun r => real_inner_self_eq_norm_sq _
        rw [heq] at h1
        refine h1.congr_deriv ?_
        rw [real_inner_comm (D_sp i (s, x)) (D_tsp i (s, x))]; ring
      have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
      have hdiv := hsum.div_const 2
      refine hdiv.congr_deriv ?_
      dsimp only [F']
      rw [← Finset.mul_sum]; ring
  -- `∫ F s = normGradL2Pipe Lz (w s) ^ 2 / 2` near `t`
  have hfeq : (fun s => ∫ x, F s x ∂pipeMeasure Lz) =ᶠ[𝓝 t]
      fun s => normGradL2Pipe Lz (w s) ^ 2 / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_m
    have hws_sm : ContDiffOn ℝ ∞ (w s) closedPipe :=
      hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hs_m, hx⟩
    have hws_per : ∀ x ∈ PipeOpen, w s (shiftZ Lz x) = w s x := fun x _ => by
      unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.1 x]; rfl
    rw [normGradL2Pipe_eq_classical hL hws_sm hws_per, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    dsimp only [F]; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hD_sp_eq i hs_m hx.1]
  have hd_grad := hdiff_int.congr_of_eventuallyEq hfeq.symm
  -- Identify `∫ F' t = inner ℝ dt_E (-lap_E + dq_E)`
  have hwt_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hwt_per : IsAxialPeriodic Lz (w t) := fun x => by
    unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
  have hwt_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w t (mkSpace3 (x 0) (x 1) z) = 0 := by
    intro x hx
    have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
      hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
    exact fluctuation_zero_axial hL (hu_sm.mono open_sub_closed).continuousOn hx
  let dt_g : Space3 → Space3 := fun x => if radSq3 x ≤ 1 then D_t (t, x) else 0
  have hdt_sm : ContDiffOn ℝ ∞ dt_g closedPipe :=
    (hD_t_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩).congr fun x hx => by
      simp [dt_g, show radSq3 x ≤ 1 from hx]
  have hdt_eq_deriv (x : Space3) (hx : x ∈ closedPipe) : dt_g x = deriv (fun s => w s x) t := by
    simp [dt_g, show radSq3 x ≤ 1 from hx, hD_t_eq ht hx]
  have hdt_per : IsAxialPeriodic Lz dt_g := fun x => by
    have hr : radSq3 (shiftZ Lz x) = radSq3 x := by simp [radSq3, shiftZ, mkSpace3]
    by_cases hx : radSq3 x ≤ 1
    · have hxs : shiftZ Lz x ∈ closedPipe := by simpa [closedPipe, hr] using hx
      rw [hdt_eq_deriv _ hxs, hdt_eq_deriv _ hx]
      have hfun : (fun s => w s (shiftZ Lz x)) =ᶠ[𝓝 t] fun s => w s x := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_m
        unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.1 x]; rfl
      exact hfun.deriv_eq
    · simp [dt_g, hr, hx]
  have hdt_wall : ∀ x, radSq3 x = 1 → dt_g x = 0 := fun x hx => by
    rw [hdt_eq_deriv x (by show radSq3 x ≤ 1; linarith)]
    have hfun : (fun s => w s x) =ᶠ[𝓝 t] fun _ => (0 : Space3) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_m
      have huw := (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.2.2.2
      have he (z : ℝ) : u s (mkSpace3 (x 0) (x 1) z) = 0 := huw _ hx
      simp [w, fluctuation, nonZeroAxialR, axialMeanR, huw x hx, he]
    rw [hfun.deriv_eq, deriv_const]
  have hdt_div : ∀ x ∈ PipeOpen, div3R dt_g x = 0 := fun x hx => by
    have hdiv_all : ∀ q ∈ Tube Tmax, div3R (timeSlice (fun p : ℝ × Space3 => w p.1 p.2) q.1) q.2 = 0 := by
      rintro ⟨s, y⟩ ⟨hs_m, hy⟩
      have hu_open := (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).1
      have hu_per := (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.1
      exact fluctuation_div hL hu_open hu_per (fun z hz => (hs.2.2.2.2.2.2.2 s hs_m.1 hs_m.2 z hz).2) μ s hy
    have hw_open : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (Tube Tmax) :=
      hw_joint.mono (Set.prod_mono Subset.rfl open_sub_closed)
    have htd := tested_div hw_open hdiv_all (some (1, 0)) (p := (t, x)) ⟨ht, hx⟩
    have hcongr : dt_g =ᶠ[𝓝 x] fun y => timeSlice (tested (some (1, 0)) (fun p : ℝ × Space3 => w p.1 p.2)) t y := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      rw [hdt_eq_deriv y (open_sub_closed hy)]
      have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
      have hmem_ty : (t, y) ∈ Ioo (0 : ℝ) Tmax ×ˢ PipeOpen := ⟨ht, hy⟩
      have hd := (hw_open.contDiffAt (hopen.mem_nhds hmem_ty)).differentiableAt (by simp)
      have hline : HasDerivAt (fun r : ℝ => (r, y)) (1, (0 : Space3)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv
    unfold div3R partial3 at htd ⊢
    refine (Finset.sum_congr rfl fun i _ => ?_).trans htd
    have hc_i : (fun y => dt_g y i) =ᶠ[𝓝 x]
        fun y => timeSlice (tested (some (1, 0)) (fun p : ℝ × Space3 => w p.1 p.2)) t y i :=
      hcongr.mono fun y hy => congrArg (fun v : Space3 => v i) hy
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) hc_i.fderiv_eq
  -- Symmetry of mixed partials: `D_tsp i (t, x) = partial3 i dt_g x` on `PipeOpen`
  have hsym (i : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) : D_tsp i (t, x) = partial3 i dt_g x := by
    have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
    have hnhds : Ioo (0 : ℝ) Tmax ×ˢ closedPipe ∈ 𝓝 (t, x) :=
      Filter.mem_of_superset (hopen.mem_nhds ⟨ht, hx⟩) (Set.prod_mono Subset.rfl open_sub_closed)
    have hcd := hw_joint.contDiffAt hnhds
    have hdsym := hcd.isSymmSndFDerivAt (by simp) (1, (0 : Space3)) (0, basis3 i)
    have hfd_sp : D_sp i =ᶠ[𝓝 (t, x)] fun q => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) q (0, basis3 i) := by
      filter_upwards [hopen.mem_nhds ⟨ht, hx⟩] with q hq
      dsimp only [D_sp]
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hq) (Set.prod_mono Subset.rfl open_sub_closed))]
    have hfd_t : D_t =ᶠ[𝓝 (t, x)] fun q => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) q (1, 0) := by
      filter_upwards [hopen.mem_nhds ⟨ht, hx⟩] with q hq
      dsimp only [D_t]
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hq) (Set.prod_mono Subset.rfl open_sub_closed))]
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2)) (t, x) :=
      (hcd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hlhs : D_tsp i (t, x) = fderiv ℝ (fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2)) (t, x) (1, 0) (0, basis3 i) := by
      dsimp only [D_tsp]
      rw [fderivWithin_of_mem_nhds hnhds, hfd_sp.fderiv_eq,
        fderiv_clm_apply hd_fderiv (differentiableAt_const _)]
      simp
    have hrhs : partial3 i dt_g x = fderiv ℝ (fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2)) (t, x) (0, basis3 i) (1, 0) := by
      have hdt_eq : dt_g =ᶠ[𝓝 x] fun y => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) (t, y) (1, 0) := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
        have hmem_y : (t, y) ∈ Ioo (0 : ℝ) Tmax ×ˢ PipeOpen := ⟨ht, hy⟩
        have hnhds_y : Ioo (0 : ℝ) Tmax ×ˢ closedPipe ∈ 𝓝 (t, y) :=
          Filter.mem_of_superset (hopen.mem_nhds hmem_y) (Set.prod_mono Subset.rfl open_sub_closed)
        simp only [dt_g, show radSq3 y ≤ 1 from open_sub_closed hy, ↓reduceIte, D_t]
        rw [fderivWithin_of_mem_nhds hnhds_y]
      unfold partial3
      rw [hdt_eq.fderiv_eq]
      have hinner : DifferentiableAt ℝ (fun q => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) q (1, 0)) (t, x) :=
        hd_fderiv.clm_apply (differentiableAt_const _)
      have hcomp := hinner.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      change fderiv ℝ (fun y => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) (t, y) (1, 0)) x (basis3 i) = _
      erw [hcomp.fderiv]
      change fderiv ℝ (fun q => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) q (1, 0)) (t, x) (0, basis3 i) = _
      rw [fderiv_clm_apply hd_fderiv (differentiableAt_const _)]
      simp
    rw [hlhs, hrhs, hdsym]
  -- Integration by parts: `∫ F' t = -∫ inner (dt_g x) (lap3R (w t) x) = inner dt_E (-lap_E)`
  have hibp : (∫ x, F' t x ∂pipeMeasure Lz) = inner ℝ dt_E (-lap_E) := by
    let f_div (i : Fin 3) (x : Space3) : ℝ := inner ℝ (dt_g x) (D_sp i (t, x))
    have hf_sm (i : Fin 3) : ContDiffOn ℝ ∞ (f_div i) closedPipe :=
      hdt_sm.inner ℝ ((hD_sp_sm i).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩)
    have hf_wall (i : Fin 3) (x : Space3) (hx : radSq3 x = 1) : f_div i x = 0 := by
      simp [f_div, hdt_wall x hx]
    have hf_per (i : Fin 3) (x : Space3) (hx : x ∈ PipeOpen) : f_div i (shiftZ Lz x) = f_div i x := by
      have hxs : shiftZ Lz x ∈ PipeOpen := hx
      dsimp only [f_div]
      rw [hdt_per x, hD_sp_eq i ht hxs, partial3_periodic hwt_per i, ← hD_sp_eq i ht hx]
    have hdiv_zero := integrate_divergence (f := f_div) (g := fun x => F' t x + inner ℝ (dt_g x) (lap3R (w t) x)) hL
      hf_wall hf_per hf_sm fun x hx => by
        have hwt_o := hwt_sm.mono open_sub_closed
        have hdt_o := hdt_sm.mono open_sub_closed
        rw [lap_vector (hwt_o.differentiableOn (by simp)) (fun i => (partial3_smooth hwt_o i).differentiableOn (by simp)) hx,
          inner_sum]
        dsimp only [F']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfeq_i : f_div i =ᶠ[𝓝 x] fun y => inner ℝ (dt_g y) (partial3 i (w t) y) := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
          simp only [f_div, hD_sp_eq i ht hy]
        have hd1 := (hdt_o.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
        have hd2 := ((partial3_smooth hwt_o i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
        have hfd_inner := fderiv_inner_apply ℝ hd1 hd2 (basis3 i)
        change inner ℝ (D_tsp i (t, x)) (D_sp i (t, x)) + inner ℝ (dt_g x) (partial3 i (partial3 i (w t)) x) =
          fderiv ℝ (f_div i) x (basis3 i)
        rw [hfeq_i.fderiv_eq, hfd_inner, hsym i hx, hD_sp_eq i ht hx]
        change inner ℝ (partial3 i dt_g x) (partial3 i (w t) x) + inner ℝ (dt_g x) (partial3 i (partial3 i (w t)) x) =
          inner ℝ (dt_g x) (partial3 i (partial3 i (w t)) x) + inner ℝ (partial3 i dt_g x) (partial3 i (w t) x)
        rw [add_comm]
    have hi_F' : Integrable (fun x => F' t x) (pipeMeasure Lz) :=
      continuous_pipe_integrable (continuousOn_finsetSum _ fun i _ =>
        ((hD_tsp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩).inner
          ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩))
    have hdt_g_m : MemLp dt_g 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hdt_sm.continuousOn.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hdt_sm.continuousOn.norm.pow 2))
    have hi_lap : Integrable (fun x => inner ℝ (dt_g x) (lap3R (w t) x)) (pipeMeasure Lz) :=
      real_inner_integrable hdt_g_m hlap_m
    have hsum0 : (∫ x, (F' t x + inner ℝ (dt_g x) (lap3R (w t) x)) ∂pipeMeasure Lz) = 0 := hdiv_zero.2
    rw [integral_add hi_F' hi_lap] at hsum0
    rw [inner_neg_right, L2.inner_def]
    have hcongr : (∫ x, inner ℝ (dt_E x) (lap_E x) ∂pipeMeasure Lz) =
        ∫ x, inner ℝ (dt_g x) (lap3R (w t) x) ∂pipeMeasure Lz := by
      refine integral_congr_ae ?_
      filter_upwards [hdt_m.coeFn_toLp, hlap_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
      rw [a, b, hdt_eq_deriv x (open_sub_closed hx.1)]
    rw [hcongr]; linarith
  -- Pressure orthogonality: `inner ℝ dt_E dq_E = 0`
  have hdt_dq0 : inner ℝ dt_E dq_E = 0 := by
    obtain ⟨_, p_seq, _, hgp_m, hp_prop, _, hgrad_tend, _⟩ :=
      stokes_pressure_interpolation hL hwt_sm hwt_per hwt_zero hlap_m
    have ht_lim : Tendsto (fun m => inner ℝ dt_E ((hgp_m m).toLp (grad3R (p_seq m)))) atTop (𝓝 (inner ℝ dt_E dq_E)) :=
      tendsto_const_nhds.inner hgrad_tend
    have hz (m : ℕ) : inner ℝ dt_E ((hgp_m m).toLp (grad3R (p_seq m))) = 0 := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans
        (pressure_work_zero hL hdt_sm hdt_per hdt_wall hdt_div (hp_prop m).1 (hp_prop m).2.1).2
      filter_upwards [hdt_m.coeFn_toLp, (hgp_m m).coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
      rw [a, b, hdt_eq_deriv x (open_sub_closed hx.1), real_inner_comm]
    exact tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr fun m => (hz m).symm)
  rw [inner_add_right, ← hibp, hdt_dq0, add_zero]
  exact ⟨hd_grad, rfl⟩

/-- Elementary weighted Young inequality: `a^{4/3} b^{2/3} ≤ (2/3) (B/A)^{2/3} a^2 + (1/3) (A/B)^{4/3} b^2`. -/
private lemma young_four_thirds_two_thirds {a b A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 < A) (hB : 0 < B) :
    a ^ (4 / 3 : ℝ) * b ^ (2 / 3 : ℝ) ≤
      (2 / 3 : ℝ) * (B / A) ^ (2 / 3 : ℝ) * a ^ 2 +
      (1 / 3 : ℝ) * (A / B) ^ (4 / 3 : ℝ) * b ^ 2 := by
  set x := (a / A) ^ (2 / 3 : ℝ)
  set y := (b / B) ^ (2 / 3 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg (div_nonneg ha hA.le) _
  have hy : 0 ≤ y := Real.rpow_nonneg (div_nonneg hb hB.le) _
  have hcubic : 3 * (x ^ 2 * y) ≤ 2 * x ^ 3 + y ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (x - y)) (show 0 ≤ 2 * x + y by linarith)]
  have hx2 : x ^ 2 = (a / A) ^ (4 / 3 : ℝ) := by
    dsimp only [x]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_nonneg ha hA.le)]; norm_num
  have hx3 : x ^ 3 = (a / A) ^ 2 := by
    dsimp only [x]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_nonneg ha hA.le)]; norm_num
  have hy3 : y ^ 3 = (b / B) ^ 2 := by
    dsimp only [y]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_nonneg hb hB.le)]; norm_num
  rw [hx2, hx3, hy3] at hcubic
  have h1 : (a / A) ^ (4 / 3 : ℝ) * (b / B) ^ (2 / 3 : ℝ) ≤
      (2 / 3 : ℝ) * (a / A) ^ 2 + (1 / 3 : ℝ) * (b / B) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg hA.le (4 / 3 : ℝ)) (Real.rpow_nonneg hB.le (2 / 3 : ℝ)))
  have hl : A ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ) * ((a / A) ^ (4 / 3 : ℝ) * (b / B) ^ (2 / 3 : ℝ)) =
      a ^ (4 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
    rw [Real.div_rpow ha hA.le, Real.div_rpow hb hB.le]
    have hA' : A ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    have hB' : B ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    field_simp [hA', hB']
  have hr1 : A ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ) * ((2 / 3 : ℝ) * (a / A) ^ 2) =
      (2 / 3 : ℝ) * (B / A) ^ (2 / 3 : ℝ) * a ^ 2 := by
    rw [div_pow, Real.div_rpow hB.le hA.le]
    have hA2 : A ^ (4 / 3 : ℝ) * A ^ (2 / 3 : ℝ) = A ^ 2 := by
      rw [← Real.rpow_add hA]; norm_num
    have hAp : A ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    have hAn : A ^ 2 ≠ 0 := (pow_pos hA 2).ne'
    field_simp [hAp, hAn]; rw [← hA2]; ring
  have hr2 : A ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ) * ((1 / 3 : ℝ) * (b / B) ^ 2) =
      (1 / 3 : ℝ) * (A / B) ^ (4 / 3 : ℝ) * b ^ 2 := by
    rw [div_pow, Real.div_rpow hA.le hB.le]
    have hB2 : B ^ (2 / 3 : ℝ) * B ^ (4 / 3 : ℝ) = B ^ 2 := by
      rw [← Real.rpow_add hB]; norm_num
    have hBp : B ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have hBn : B ^ 2 ≠ 0 := (pow_pos hB 2).ne'
    field_simp [hBp, hBn]; rw [← hB2]; ring
  rw [hl, mul_add, hr1, hr2] at hmul
  exact hmul

set_option maxHeartbeats 1200000 in
/-- Single-slice Stokes energy differential inequality at `t ∈ Ioo 0 Tmax`. -/
private lemma stokes_slice_ineq {carrier : RealFlow} {Lz ν μ Tmax t D_t R_t H_t : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hDt : normL2Pipe Lz (WfieldR (partial3 2 (fluctuation Lz μ t (u t)))) ≤ D_t)
    (hRt : normL2Pipe Lz (WfieldR (fluctuation Lz μ t (u t))) ≤ R_t)
    (hHt : normL2Pipe Lz (forcingField Lz μ carrier t) ≤ H_t) :
    let w := fun s => fluctuation Lz μ s (u s)
    let G := fun s => normGradL2Pipe Lz (w s)
    let dG2 := 2 * gradWork Lz Tmax w t
    HasDerivAt (fun s => G s ^ 2) dG2 t ∧
      dG2 + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2 ≤
        (16 + 2 * stokesCp Lz hL HL) *
          ((1 + μ) * G t ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * R_t ^ 2 +
           ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
  intro w G dG2
  have : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hu_per : IsAxialPeriodic Lz (u t) := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have hu_wall : ∀ x, radSq3 x = 1 → u t x = 0 := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.2.2
  have hw_joint : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => w q.1 q.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
    unfold w fluctuation nonZeroAxialR; rw [hu_per x]; rfl
  have hw_wall : ∀ x, radSq3 x = 1 → w t x = 0 := fun x hx => by
    unfold w fluctuation nonZeroAxialR axialMeanR
    have he (z : ℝ) : u t (mkSpace3 (x 0) (x 1) z) = 0 := hu_wall _ hx
    simp [hu_wall x hx, he]
  have hw_div : ∀ x ∈ PipeOpen, div3R (w t) x = 0 := fun x hx =>
    fluctuation_div hL (hu_sm.mono open_sub_closed) hu_per (fun y hy => (hs.2.2.2.2.2.2.2 t ht.1 ht.2 y hy).2) μ t hx
  have hw_dz_div : ∀ x ∈ PipeOpen, div3R (partial3 2 (w t)) x = 0 := fun x hx => by
    have hdiv_all : ∀ q ∈ Tube Tmax, div3R (timeSlice (fun p : ℝ × Space3 => w p.1 p.2) q.1) q.2 = 0 := by
      rintro ⟨s, y⟩ ⟨hs_m, hy⟩
      exact fluctuation_div hL (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).1 (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.1
        (fun z hz => (hs.2.2.2.2.2.2.2 s hs_m.1 hs_m.2 z hz).2) μ s hy
    have hw_open := hw_joint.mono (Set.prod_mono Subset.rfl open_sub_closed)
    have htd := tested_div hw_open hdiv_all (some Zdirection) (p := (t, x)) ⟨ht, hx⟩
    have he : partial3 2 (w t) =ᶠ[𝓝 x] timeSlice (tested (some Zdirection) (fun p : ℝ × Space3 => w p.1 p.2)) t := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      exact tube_axial hw_open (p := (t, y)) ⟨ht, hy⟩
    unfold div3R partial3 at htd ⊢
    refine (Finset.sum_congr rfl fun i _ => ?_).trans htd
    have hc_i : (fun y => partial3 2 (w t) y i) =ᶠ[𝓝 x]
        fun y => timeSlice (tested (some Zdirection) (fun p : ℝ × Space3 => w p.1 p.2)) t y i :=
      he.mono fun y hy => congrArg (fun v : Space3 => v i) hy
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) hc_i.fderiv_eq
  have hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w t (mkSpace3 (x 0) (x 1) z) = 0 :=
    fun _ hx => fluctuation_zero_axial hL (hu_sm.mono open_sub_closed).continuousOn hx
  -- MemLp for all terms in `fluctuation_equation`
  have hmem_of_cont {F : Type} [NormedAddCommGroup F] {f g : Space3 → F}
      (hf : ContinuousOn f closedPipe) (hae : ∀ x ∈ PipeOpen, f x = g x) : MemLp g 2 (pipeMeasure Lz) :=
    ((memLp_two_iff_integrable_sq_norm
      ((hf.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.norm.pow 2))).ae_eq
      (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hae x hx.1)
  have hw_m : MemLp (w t) 2 (pipeMeasure Lz) := hmem_of_cont hw_sm.continuousOn fun _ _ => rfl
  have hdt_m : MemLp (fun x => deriv (fun s => w s x) t) 2 (pipeMeasure Lz) := by
    have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) := isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
    let dt_c : Space3 → Space3 := fun x =>
      fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) (t, x) (1, 0)
    have hc : ContinuousOn dt_c closedPipe :=
      ((hw_joint.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩
    refine hmem_of_cont hc fun x hx => ?_
    have hcd := (hw_joint.differentiableOn (by simp) (t, x) ⟨ht, open_sub_closed hx⟩).hasFDerivWithinAt
    have hline : HasDerivAt (fun r : ℝ => (r, x)) (1, (0 : Space3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hmaps : MapsTo (fun r : ℝ => (r, x)) (Ioo (0 : ℝ) Tmax) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
      fun r hr => ⟨hr, open_sub_closed hx⟩
    exact ((hcd.comp_hasDerivWithinAt t hline.hasDerivWithinAt hmaps).hasDerivAt
      (isOpen_Ioo.mem_nhds ht)).deriv.symm
  have hlap_m : MemLp (lap3R (w t)) 2 (pipeMeasure Lz) := by
    let l_c : Space3 → Space3 := fun x => ∑ i : Fin 3,
      fderivWithin ℝ (fun y => fderivWithin ℝ (w t) closedPipe y (basis3 i)) closedPipe x (basis3 i)
    have hc : ContinuousOn l_c closedPipe :=
      continuousOn_finsetSum _ fun i _ =>
        (((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).fderivWithin
          closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const |>.continuousOn
    refine hmem_of_cont hc fun x hx => ?_
    rw [lap_vector ((hw_sm.mono open_sub_closed).differentiableOn (by simp))
      (fun i => (partial3_smooth (hw_sm.mono open_sub_closed) i).differentiableOn (by simp)) hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn := Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed
    rw [fderivWithin_of_mem_nhds hn]
    have he : (fun y => fderivWithin ℝ (w t) closedPipe y (basis3 i)) =ᶠ[𝓝 x] partial3 i (w t) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      unfold partial3; rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
    unfold partial3; rw [he.fderiv_eq]; rfl
  have hadv_m : MemLp (shear (w t)) 2 (pipeMeasure Lz) := by
    let a_c : Space3 → Space3 := fun x => poiseuilleV x • fderivWithin ℝ (w t) closedPipe x (basis3 2)
    have hc : ContinuousOn a_c closedPipe :=
      base_smooth.continuous.continuousOn.smul
        ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    refine hmem_of_cont hc fun x hx => ?_
    unfold a_c shear partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hlift_m : MemLp (fun x => pipeLift x (w t x)) 2 (pipeMeasure Lz) := by
    have hc : ContinuousOn (fun x => pipeLift x (w t x)) closedPipe := by
      have he : (fun x => pipeLift x (w t x)) = fun x => (x 0 * w t x 0 + x 1 * w t x 1) • basis3 2 := by
        funext x; ext i; fin_cases i <;> simp [pipeLift, mkSpace3, basis3]
      rw [he]
      have h0 : ContinuousOn (fun x => w t x 0) closedPipe :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn
      have h1 : ContinuousOn (fun x => w t x 1) closedPipe :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn
      exact ((((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul h0).add
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul h1)).smul continuousOn_const)
    exact hmem_of_cont hc fun _ _ => rfl
  -- Pressure potential `p_P x := exp(μ t) * nonZeroAxialScalar Lz (P t) x` has gradient in `zeroAxialGradSubmodule Lz`.
  have hP_sm : ContDiffOn ℝ ∞ (P t) closedPipe := (hs.2.2.2.2.2.2.1.2 t ht).2.2
  have hP_per : IsAxialPeriodic Lz (P t) := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.2.1
  let p_P : Space3 → ℝ := fun x => Real.exp (μ * t) * nonZeroAxialScalar Lz (P t) x
  have hpP_sm : ContDiffOn ℝ ∞ p_P closedPipe := by
    let p_vec : ℝ → Space3 → Space3 := fun _ x => P t x • basis3 0
    have hpv_sm : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => p_vec q.1 q.2) (closedTube 1) :=
      (hP_sm.comp contDiffOn_snd fun _ hq => hq.2).smul contDiffOn_const
    have hfl_sm := fluctuation_closed_smooth (T := 1) hL.le 0 hpv_sm
    have hcomp : ContDiffOn ℝ ∞ (fun x : Space3 => Real.exp (μ * t) * fluctuation Lz 0 (1 / 2) (p_vec (1 / 2)) x 0) closedPipe :=
      contDiffOn_const.mul (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hfl_sm).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨⟨by norm_num, by norm_num⟩, hx⟩)
    refine hcomp.congr fun x _ => ?_
    unfold p_P nonZeroAxialScalar axialMeanScalar fluctuation nonZeroAxialR axialMeanR p_vec
    simp only [zero_mul, Real.exp_zero, one_smul, integral_smul_const, smul_smul]
    simp [basis3]
  have hpP_per : ∀ x ∈ PipeOpen, p_P (shiftZ Lz x) = p_P x := fun x _ => by
    unfold p_P nonZeroAxialScalar axialMeanScalar; rw [hP_per x]; simp [shiftZ, mkSpace3]
  have hpP_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p_P (mkSpace3 (x 0) (x 1) z) = 0 := fun x hx => by
    have hline_c : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
      have he : (fun z => mkSpace3 (x 0) (x 1) z) = fun z => x 0 • basis3 0 + x 1 • basis3 1 + z • basis3 2 := by
        funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
      rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hi : IntegrableOn (fun z => P t (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
      ((hP_sm.continuousOn.comp hline_c.continuousOn fun z _ => by
        simpa [closedPipe, radSq3, mkSpace3] using open_sub_closed hx).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hmc (z : ℝ) : axialMeanScalar Lz (P t) (mkSpace3 (x 0) (x 1) z) = axialMeanScalar Lz (P t) x := by
      unfold axialMeanScalar; simp [mkSpace3]
    unfold p_P nonZeroAxialScalar; simp_rw [hmc]
    rw [integral_const_mul, integral_sub hi (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
    unfold axialMeanScalar; field_simp [hL.ne']; ring
  have hgradP_ae : ∀ᵐ x ∂pipeMeasure Lz, fluctuation Lz μ t (grad3R (P t)) x = grad3R p_P x := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    ext i
    have hd : DifferentiableAt ℝ (nonZeroAxialScalar Lz (P t)) x :=
      ((hP_sm.mono open_sub_closed).sub (meanScalar_smooth_open Lz (hP_sm.mono open_sub_closed))).differentiableOn
        (by simp) |>.differentiableAt (pipeOpen_isOpen.mem_nhds hx.1)
    change Real.exp (μ * t) * nonZeroAxialR Lz (grad3R (P t)) x i = partial3 i p_P x
    unfold p_P partial3
    rw [fderiv_const_mul hd (Real.exp (μ * t))]
    simpa [partial3] using (congrArg (Real.exp (μ * t) * ·)
      (nonZeroAxialScalar_partial hL (hP_sm.mono open_sub_closed) hP_per hx.1 i)).symm
  have hgradP_m : MemLp (fluctuation Lz μ t (grad3R (P t))) 2 (pipeMeasure Lz) :=
    (grad3R_memLp_closed hpP_sm).ae_eq (hgradP_ae.mono fun _ h => h.symm)
  have hh_m : MemLp (fun x => -fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x) 2 (pipeMeasure Lz) := by
    -- From `fluctuation_equation`, `-fluctuation (advect3R) = dt - ν lap + shear + gradP - μ v - 2 lift`
    have h2lift : MemLp (fun x => (2 : ℝ) • pipeLift x (w t x)) 2 (pipeMeasure Lz) := hlift_m.const_smul (2 : ℝ)
    have hrhs_m : MemLp (fun x => deriv (fun s => w s x) t - ν • lap3R (w t) x + shear (w t) x +
        fluctuation Lz μ t (grad3R (P t)) x - μ • w t x - (2 : ℝ) • pipeLift x (w t x)) 2 (pipeMeasure Lz) :=
      ((((hdt_m.sub (hlap_m.const_smul ν)).add hadv_m).add hgradP_m).sub (hw_m.const_smul μ)).sub h2lift
    refine hrhs_m.ae_eq ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have heq := fluctuation_equation (μ := μ) hL hs ht hx.1
    dsimp only at heq
    change deriv (fun s => w s x) t - ν • lap3R (w t) x + poiseuilleV x • partial3 2 (w t) x +
      fluctuation Lz μ t (grad3R (P t)) x - μ • w t x - (2 : ℝ) • pipeLift x (w t x) =
      -fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x
    rw [← sub_eq_zero] at heq ⊢; rw [← heq]; abel
  -- Build `PipeSlice Lz` elements
  let v_E : PipeSlice Lz := hw_m.toLp (w t)
  let dt_E : PipeSlice Lz := hdt_m.toLp (fun x => deriv (fun s => w s x) t)
  let lap_E : PipeSlice Lz := hlap_m.toLp (lap3R (w t))
  let dq_E : PipeSlice Lz := (closedZeroAxialGradSubmodule Lz).starProjection lap_E
  let A_E : PipeSlice Lz := -lap_E + dq_E
  let adv_E : PipeSlice Lz := hadv_m.toLp (shear (w t))
  let gradP_E : PipeSlice Lz := hgradP_m.toLp (fluctuation Lz μ t (grad3R (P t)))
  let lift_E : PipeSlice Lz := hlift_m.toLp (fun x => pipeLift x (w t x))
  let h_E : PipeSlice Lz := hh_m.toLp (fun x => -fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x)
  -- Momentum equation in `PipeSlice Lz`
  have hmom : dt_E + ν • A_E + adv_E + (gradP_E - ν • dq_E) = μ • v_E + (2 : ℝ) • lift_E + h_E := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (dt_E + ν • A_E + adv_E) (gradP_E - ν • dq_E),
      Lp.coeFn_add (dt_E + ν • A_E) adv_E, Lp.coeFn_add dt_E (ν • A_E),
      Lp.coeFn_smul ν A_E, Lp.coeFn_add (-lap_E) dq_E, Lp.coeFn_neg lap_E,
      Lp.coeFn_sub gradP_E (ν • dq_E), Lp.coeFn_smul ν dq_E,
      Lp.coeFn_add (μ • v_E + (2 : ℝ) • lift_E) h_E, Lp.coeFn_add (μ • v_E) ((2 : ℝ) • lift_E),
      Lp.coeFn_smul μ v_E, Lp.coeFn_smul (2 : ℝ) lift_E,
      hdt_m.coeFn_toLp, hlap_m.coeFn_toLp, hadv_m.coeFn_toLp, hgradP_m.coeFn_toLp,
      hw_m.coeFn_toLp, hlift_m.coeFn_toLp, hh_m.coeFn_toLp,
      ae_restrict_mem (fund_measurable Lz)] with x e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
        fdt flap fadv fgp fv flift fh hx
    simp only [e1, e2, e3, e4, e7, e8, e9, e10, e11, e12, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    have hA_x : A_E x = -(lap3R (w t) x) + dq_E x := by
      change (-lap_E + dq_E) x = _; rw [e5, Pi.add_apply, e6, Pi.neg_apply, flap]
    rw [hA_x,
      show dt_E x = deriv (fun s => w s x) t from fdt,
      show adv_E x = shear (w t) x from fadv,
      show gradP_E x = fluctuation Lz μ t (grad3R (P t)) x from fgp,
      show v_E x = w t x from fv,
      show lift_E x = pipeLift x (w t x) from flift,
      show h_E x = -fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x from fh]
    have heq := fluctuation_equation (μ := μ) hL hs ht hx.1
    dsimp only at heq
    have heq' : deriv (fun s => w s x) t - ν • lap3R (w t) x + shear (w t) x +
        fluctuation Lz μ t (grad3R (P t)) x =
        μ • w t x + (2 : ℝ) • pipeLift x (w t x) + (-fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x) := by
      simpa [shear, sub_eq_add_neg] using heq
    rw [smul_add, smul_neg]
    rw [← sub_eq_zero] at heq' ⊢; rw [← heq']; abel
  -- Pair with `A_E`.
  have hA_orth : ∀ g ∈ closedZeroAxialGradSubmodule Lz, inner ℝ g A_E = 0 := fun g hg => by
    rw [real_inner_comm]
    have hor := Submodule.starProjection_inner_eq_zero lap_E g hg
    have hA_eq : A_E = -(lap_E - dq_E) := by dsimp only [A_E]; abel
    rw [hA_eq, inner_neg_left, hor, neg_zero]
  have hgp_mem : gradP_E ∈ closedZeroAxialGradSubmodule Lz :=
    Submodule.le_topologicalClosure (zeroAxialGradSubmodule Lz)
      ⟨p_P, hpP_sm, hpP_per, hpP_zero, by
        filter_upwards [hgradP_m.coeFn_toLp, hgradP_ae] with x a b; exact a.trans b⟩
  have hdq_mem : dq_E ∈ closedZeroAxialGradSubmodule Lz :=
    (closedZeroAxialGradSubmodule Lz).starProjection_apply_mem lap_E
  have hpress_orth : inner ℝ (gradP_E - ν • dq_E) A_E = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hA_orth gradP_E hgp_mem, hA_orth dq_E hdq_mem]
    simp
  -- Extract `q_t` and `p_seq` from `stokes_pressure_interpolation`
  obtain ⟨q_t, p_seq, hp_m, hgp_m, hp_prop, hq_tend, hgrad_tend, hq_norm⟩ :=
    stokes_pressure_interpolation hL hw_sm hw_per hw_zero hlap_m
  -- Work identities: `⟨v_E, A_E⟩ = G t ^ 2` and `⟨adv_E, A_E⟩ = -2 ⟨M, G_arr⟩ + 2 ⟨N, q_t⟩`
  have hwork_v : inner ℝ v_E A_E = G t ^ 2 := by
    have h_dq0 : inner ℝ v_E dq_E = 0 := by
      have ht_lim : Tendsto (fun m => inner ℝ v_E ((hgp_m m).toLp (grad3R (p_seq m)))) atTop (𝓝 (inner ℝ v_E dq_E)) :=
        tendsto_const_nhds.inner hgrad_tend
      have hz (m : ℕ) : inner ℝ v_E ((hgp_m m).toLp (grad3R (p_seq m))) = 0 := by
        rw [L2.inner_def]
        refine (integral_congr_ae ?_).trans
          (pressure_work_zero hL hw_sm hw_per hw_wall hw_div (hp_prop m).1 (hp_prop m).2.1).2
        filter_upwards [hw_m.coeFn_toLp, (hgp_m m).coeFn_toLp] with x a b; rw [a, b, real_inner_comm]
      exact tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr fun m => (hz m).symm)
    have h_lap : inner ℝ v_E (-lap_E) = G t ^ 2 := by
      rw [inner_neg_right, real_inner_comm, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      have hlz := lap_work_zero hL hw_sm hw_per hw_wall
      have hL_i : Integrable (fun x => inner ℝ (lap3R (w t) x) (w t x)) (pipeMeasure Lz) :=
        real_inner_integrable hlap_m hw_m
      have hG_i : Integrable (fun x => ‖gradArray (w t) x‖ ^ 2) (pipeMeasure Lz) :=
        (hlz.1.sub hL_i).congr (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring)
      have hsum0 := hlz.2; erw [integral_add hG_i hL_i] at hsum0
      have hc1 : (∫ x, inner ℝ (lap_E x) (v_E x) ∂pipeMeasure Lz) = ∫ x, inner ℝ (lap3R (w t) x) (w t x) ∂pipeMeasure Lz :=
        integral_congr_ae (by filter_upwards [hlap_m.coeFn_toLp, hw_m.coeFn_toLp] with x a b; rw [a, b])
      have hc2 : (∫ x, ‖gradArray (w t) x‖ ^ 2 ∂pipeMeasure Lz) = ∫ x, ∑ i : Fin 3, ‖partial3 i (w t) x‖ ^ 2 ∂pipeMeasure Lz :=
        integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [PiLp.norm_sq_eq_of_L2]; rfl)
      rw [hc1, ← hc2]; linarith
    dsimp only [A_E]; rw [inner_add_right, h_lap, h_dq0, add_zero]
  have hGarr_m : MemLp (gradArray (w t)) 2 (pipeMeasure Lz) := by
    let gc : Space3 → PiLp 2 (fun _ : Fin 3 => Space3) := fun x =>
      WithLp.toLp 2 fun i => fderivWithin ℝ (w t) closedPipe x (basis3 i)
    have hc : ContinuousOn gc closedPipe :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → Space3)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i =>
          ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
    refine hmem_of_cont hc fun x hx => ?_
    ext i : 1; change fderivWithin ℝ (w t) closedPipe x (basis3 i) = partial3 i (w t) x
    unfold partial3; rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hM_m : MemLp (fun x => shearTensor x (partial3 2 (w t) x)) 2 (pipeMeasure Lz) := by
    let mc : Space3 → PiLp 2 (fun _ : Fin 3 => Space3) := fun x =>
      shearTensor x (fderivWithin ℝ (w t) closedPipe x (basis3 2))
    have hc : ContinuousOn mc closedPipe :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → Space3)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i => by
          have hco : ContinuousOn (coordH i) closedPipe := by
            unfold coordH; split_ifs
            · exact continuousOn_const
            · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.continuousOn
          exact hco.smul ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
    refine hmem_of_cont hc fun x hx => ?_
    unfold mc partial3; rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hN_m : MemLp (WfieldR (partial3 2 (w t))) 2 (pipeMeasure Lz) := by
    let nc : Space3 → ℝ := fun x =>
      x 0 * fderivWithin ℝ (w t) closedPipe x (basis3 2) 0 + x 1 * fderivWithin ℝ (w t) closedPipe x (basis3 2) 1
    have hd2 : ContinuousOn (fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)) closedPipe :=
      ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hc : ContinuousOn nc closedPipe :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hd2)).add
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hd2))
    refine hmem_of_cont hc fun x hx => ?_
    unfold nc WfieldR partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  let G_E := hGarr_m.toLp (gradArray (w t))
  let M_E := hM_m.toLp (fun x => shearTensor x (partial3 2 (w t) x))
  let N_E := hN_m.toLp (WfieldR (partial3 2 (w t)))
  have hG_E_norm : ‖G_E‖ = G t := by
    apply le_antisymm
    · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [hGarr_m.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]; rfl
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      refine le_of_eq (integral_congr_ae ?_).symm
      filter_upwards [hGarr_m.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]; rfl
  have hM_E_le : ‖M_E‖ ≤ G t := by
    rw [← hG_E_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hM_m.coeFn_toLp, hGarr_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
    rw [a, b]; exact shearTensor_bound hx.1 (gradArray (w t) x)
  have hwork_adv : inner ℝ adv_E A_E = -2 * inner ℝ M_E G_E + 2 * inner ℝ N_E q_t := by
    have ht1 : Tendsto (fun m => inner ℝ adv_E (-lap_E + (hgp_m m).toLp (grad3R (p_seq m))) +
        2 * inner ℝ M_E G_E - 2 * inner ℝ N_E ((hp_m m).toLp (p_seq m))) atTop
        (𝓝 (inner ℝ adv_E A_E + 2 * inner ℝ M_E G_E - 2 * inner ℝ N_E q_t)) :=
      ((tendsto_const_nhds.inner (tendsto_const_nhds.add hgrad_tend)).add tendsto_const_nhds).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.inner hq_tend))
    have hz (m : ℕ) : inner ℝ adv_E (-lap_E + (hgp_m m).toLp (grad3R (p_seq m))) +
        2 * inner ℝ M_E G_E - 2 * inner ℝ N_E ((hp_m m).toLp (p_seq m)) = 0 := by
      have i1 := L2.integrable_inner (𝕜 := ℝ) adv_E (-lap_E + (hgp_m m).toLp (grad3R (p_seq m)))
      have i2 := (L2.integrable_inner (𝕜 := ℝ) M_E G_E).const_mul (2 : ℝ)
      have i3 := (L2.integrable_inner (𝕜 := ℝ) N_E ((hp_m m).toLp (p_seq m))).const_mul (2 : ℝ)
      rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_const_mul]
      erw [← integral_add i1 i2, ← integral_sub (i1.add i2) i3]
      refine (integral_congr_ae ?_).trans
        (shear_work_zero hL hw_sm (hp_prop m).1 hw_per (hp_prop m).2.1 hw_dz_div)
      filter_upwards [hadv_m.coeFn_toLp, Lp.coeFn_add (-lap_E) ((hgp_m m).toLp (grad3R (p_seq m))),
        Lp.coeFn_neg lap_E, hlap_m.coeFn_toLp, (hgp_m m).coeFn_toLp, hM_m.coeFn_toLp, hGarr_m.coeFn_toLp,
        hN_m.coeFn_toLp, (hp_m m).coeFn_toLp] with x a b c d e f g h1 h2
      change inner ℝ (adv_E x) ((-lap_E + (hgp_m m).toLp (grad3R (p_seq m))) x) +
        2 * inner ℝ (M_E x) (G_E x) - 2 * inner ℝ (N_E x) (((hp_m m).toLp (p_seq m)) x) = _
      rw [a, b, Pi.add_apply, c, Pi.neg_apply, d, e, f, g, h1, h2, Real.inner_apply]
    have hlim0 := tendsto_nhds_unique ht1 (tendsto_const_nhds.congr fun m => (hz m).symm)
    linarith
  -- Norm bounds on `N_E`, `lift_E`, `h_E`, `q_t`
  have hN_le : ‖N_E‖ ≤ D_t := by rw [Lp.norm_toLp _ hN_m]; exact hDt
  have hlift_le : ‖lift_E‖ ≤ R_t := by
    refine le_trans ?_ hRt
    rw [Lp.norm_toLp _ hlift_m]
    unfold normL2Pipe normLpPipe
    have hwm : MemLp (WfieldR (w t)) 2 (pipeMeasure Lz) := by
      have hc : ContinuousOn (WfieldR (w t)) closedPipe :=
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn)).add
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
            ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn))
      exact (memLp_two_iff_integrable_sq_norm
        ((hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hc.norm.pow 2))
    refine ENNReal.toReal_mono hwm.eLpNorm_lt_top.ne (eLpNorm_mono_ae hlift_m.aestronglyMeasurable (ae_of_all _ fun x => ?_))
    have he : ‖pipeLift x (w t x)‖ = ‖WfieldR (w t) x‖ := by
      apply le_antisymm <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [pipeLift, mkSpace3, WfieldR]
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [pipeLift, mkSpace3, WfieldR]
    exact he.le
  have hh_le : ‖h_E‖ ≤ H_t := by
    refine le_trans ?_ hHt
    rw [Lp.norm_toLp _ hh_m]
    refine le_of_eq ?_
    have hconv_eq (x : Space3) :
        fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x = forcingField Lz μ carrier t x := by
      unfold forcingField fluctuation weightedConvection nonZeroAxialR axialMeanR
      rw [smul_sub, smul_comm (Real.exp (μ * t)) Lz⁻¹, ← integral_smul]
    unfold normL2Pipe normLpPipe; congr 1
    refine eLpNorm_congr_norm_ae hh_m.aestronglyMeasurable ?_ ?_
    · refine hh_m.neg.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
      change -(-fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x) = forcingField Lz μ carrier t x
      rw [neg_neg, hconv_eq x]
    · exact ae_of_all _ fun x => by rw [norm_neg, hconv_eq x]
  obtain ⟨hdt_deriv, hwork⟩ := hasDerivAt_normGrad_sq_half hL hs ht hdt_m hlap_m
  have hdG2 : dG2 = 2 * inner ℝ dt_E A_E := congrArg (2 * ·) hwork.symm
  have h2_deriv : HasDerivAt (fun s => G s ^ 2) (2 * inner ℝ dt_E A_E) t := by
    have h1 := hdt_deriv.const_mul 2
    have heq : (fun s => 2 * (normGradL2Pipe Lz (w s) ^ 2 / 2)) = fun s => G s ^ 2 := funext fun s => by ring
    rwa [heq] at h1
  -- Approximate the projected gradient in L² and pass the stationary bound to the limit.
  have hell : normH2Pipe Lz (w t) ≤ stokesKe Lz hL HL * ‖A_E‖ := by
    have hlim : Tendsto (fun m => stokesKe Lz hL HL *
        ‖-lap_E + (hgp_m m).toLp (grad3R (p_seq m))‖) atTop (𝓝 (stokesKe Lz hL HL * ‖A_E‖)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hgrad_tend).norm
    exact ge_of_tendsto hlim (Eventually.of_forall fun m =>
      stokes_elliptic_smooth_pressure hL HL hw_sm hw_per hw_wall hw_div hw_zero hlap_m
        (hp_prop m).1 (hp_prop m).2.1 (hgp_m m))
  have hKe_ge1 := stokesKe_ge_one Lz hL HL
  have hKe_pos : 0 < stokesKe Lz hL HL := by linarith
  have hq_bd : ‖q_t‖ ≤ stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ) := by
    have hrpow_le : normH2Pipe Lz (w t) ^ (1 / 2 : ℝ) ≤ (stokesKe Lz hL HL * ‖A_E‖) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hell (by norm_num)
    calc ‖q_t‖ ≤ (5 + 4 * Lz) * G t ^ (1 / 2 : ℝ) * normH2Pipe Lz (w t) ^ (1 / 2 : ℝ) := hq_norm
      _ ≤ (5 + 4 * Lz) * G t ^ (1 / 2 : ℝ) * (stokesKe Lz hL HL * ‖A_E‖) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (by linarith) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      _ = stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow hKe_pos.le (norm_nonneg _)]; unfold stokesPc; ring
  have hG_nn : 0 ≤ G t := Real.sqrt_nonneg _
  have hD_nn : 0 ≤ D_t := ENNReal.toReal_nonneg.trans hDt
  have hR_nn : 0 ≤ R_t := ENNReal.toReal_nonneg.trans hRt
  have hH_nn : 0 ≤ H_t := ENNReal.toReal_nonneg.trans hHt
  have htest := congrArg (fun x => inner ℝ x A_E) hmom
  simp only [inner_add_left, real_inner_smul_left, hwork_v, hwork_adv, hpress_orth,
    real_inner_self_eq_norm_sq, add_zero] at htest
  -- Slicewise identity + Cauchy-Schwarz + Young
  have h1 : inner ℝ M_E G_E ≤ G t ^ 2 := by
    calc inner ℝ M_E G_E ≤ ‖M_E‖ * ‖G_E‖ := real_inner_le_norm _ _
      _ ≤ G t * G t := mul_le_mul hM_E_le hG_E_norm.le (norm_nonneg _) hG_nn
      _ = G t ^ 2 := (sq _).symm
  have h2 : -(inner ℝ N_E q_t) ≤ D_t * (stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ)) := by
    calc -(inner ℝ N_E q_t) ≤ |inner ℝ N_E q_t| := neg_le_abs _
      _ ≤ ‖N_E‖ * ‖q_t‖ := abs_real_inner_le_norm _ _
      _ ≤ D_t * (stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul hN_le hq_bd (norm_nonneg _) hD_nn
  have h3 : inner ℝ lift_E A_E ≤ R_t * ‖A_E‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hlift_le (norm_nonneg _))
  have h4 : inner ℝ h_E A_E ≤ H_t * ‖A_E‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hh_le (norm_nonneg _))
  have hP_young : (2 * stokesPc Lz hL HL * D_t * G t ^ (1 / 2 : ℝ)) * ‖A_E‖ ^ (1 / 2 : ℝ) ≤
      ν / 8 * ‖A_E‖ ^ 2 + stokesCp Lz hL HL * (ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ)) := by
    have hPc := stokesPc_nonneg Lz hL HL
    apply le_trans (young_four_four_thirds (by positivity) (norm_nonneg A_E) hν)
    have hp : (G t ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) = G t ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul hG_nn]; norm_num
    unfold stokesCp
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hG_nn _), hp,
      Real.mul_rpow (by positivity) hD_nn, Real.div_rpow zero_le_two hν.le, Real.rpow_neg hν.le]
    exact le_of_eq (by ring)
  have hR_young : 2 * R_t * ‖A_E‖ ≤ ν / 8 * ‖A_E‖ ^ 2 + 8 * (ν ^ (-(1 : ℝ)) * R_t ^ 2) := by
    rw [Real.rpow_neg_one]; field_simp; nlinarith only [sq_nonneg (ν * ‖A_E‖ - 8 * R_t)]
  have hH_young : H_t * ‖A_E‖ ≤ ν / 8 * ‖A_E‖ ^ 2 + 8 * (ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
    have h1 : 2 * H_t * ‖A_E‖ ≤ ν / 8 * ‖A_E‖ ^ 2 + 8 * (ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
      rw [Real.rpow_neg_one]; field_simp; nlinarith only [sq_nonneg (ν * ‖A_E‖ - 8 * H_t)]
    linarith [mul_nonneg hH_nn (norm_nonneg A_E)]
  have hH2_le_A : (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2 ≤ ν * ‖A_E‖ ^ 2 := by
    have hsq : normH2Pipe Lz (w t) ^ 2 ≤ stokesKe Lz hL HL ^ 2 * ‖A_E‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hell 2
    calc (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2
        ≤ (ν / stokesKe Lz hL HL ^ 2) * (stokesKe Lz hL HL ^ 2 * ‖A_E‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ν * ‖A_E‖ ^ 2 := by field_simp [(pow_pos hKe_pos 2).ne']
  have hCp_nn := stokesCp_nonneg Lz hL HL
  have hbase : 2 * inner ℝ dt_E A_E + ν * ‖A_E‖ ^ 2 ≤
      (16 + 2 * stokesCp Lz hL HL) *
        ((1 + μ) * G t ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * R_t ^ 2 +
         ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
    have hrem : 0 ≤ 2 * stokesCp Lz hL HL *
        ((1 + μ) * G t ^ 2 + ν ^ (-(1 : ℝ)) * R_t ^ 2 + ν ^ (-(1 : ℝ)) * H_t ^ 2) := by positivity
    have hrem2 : 0 ≤ 16 * (ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ)) := by positivity
    have hrem3 : 0 ≤ (12 + 14 * μ) * G t ^ 2 := by positivity
    have hrem4 : 0 ≤ (ν / 4) * ‖A_E‖ ^ 2 := by positivity
    linarith only [htest, h1, h2, h3, h4, hP_young, hR_young, hH_young, hrem, hrem2, hrem3, hrem4]
  rw [hdG2]
  exact ⟨h2_deriv, by linarith only [hbase, hH2_le_A]⟩

/-! ## Integration on `[b, c] ⊆ (0, T)` and limits `b → 0+`, `c → T-` -/

/-- `normH2Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t)` at `t ∈ Ioo 0 Tmax`. -/
lemma fluctuation_normH2_le {carrier : RealFlow} {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    normH2Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t) := by
  have hu_H2 : InH2Pipe Lz (u t) := (hs.2.2.2.2.2.2.1.2 t ht).1
  have hu_H1 := hu_H2.1
  have hnz_H1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
    ⟨(nonZeroAxialR_memLp_and_norm_le hL hu_H1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu_H1 i⟩⟩
  have hH1_le : normH1Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normH1Pipe Lz (u t) := by
    unfold fluctuation
    rw [normH1Pipe_smul hL _ hnz_H1, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (nonZeroAxialR_normH1_le hL hu_H1) (Real.exp_pos _).le
  have hHess_le : normHessL2Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normHessL2Pipe Lz (u t) := by
    have hterm (i j : Fin 3) :
        normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (fluctuation Lz μ t (u t)))) ≤
        Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (u t))) := by
      have hwd_j : weakDerivPipe Lz j (fluctuation Lz μ t (u t)) =ᵐ[pipeMeasure Lz]
          fun x => Real.exp (μ * t) • nonZeroAxialR Lz (weakDerivPipe Lz j (u t)) x := by
        unfold fluctuation
        exact real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_smul (Real.exp (μ * t)) (nonZeroAxialR_hasWeakDerivPipe hL hu_H1 j))
      have hwd_ij : HasWeakDerivPipe Lz i (weakDerivPipe Lz j (fluctuation Lz μ t (u t)))
          (fun x => Real.exp (μ * t) • nonZeroAxialR Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (u t))) x) :=
        weak_congr (hasWeakDerivPipe_smul (Real.exp (μ * t)) (nonZeroAxialR_hasWeakDerivPipe hL (hu_H2.2 j) i))
          hwd_j.symm (ae_of_all _ fun _ => rfl)
      rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwd_ij), normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (nonZeroAxialR_memLp_and_norm_le hL (real_weak (hu_H2.2 j) i).2.1).2 (Real.exp_pos _).le
    unfold normHessL2Pipe
    rw [← Real.sqrt_sq (Real.exp_pos (μ * t)).le, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm i j) 2).trans_eq (mul_pow _ _ _)
  unfold normH2Pipe
  rw [← Real.sqrt_sq (Real.exp_pos (μ * t)).le, ← Real.sqrt_mul (sq_nonneg _), mul_add]
  exact Real.sqrt_le_sqrt (add_le_add
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hH1_le 2).trans_eq (mul_pow _ _ _))
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hHess_le 2).trans_eq (mul_pow _ _ _)))

/-- `t ↦ normH2Pipe Lz (fluctuation Lz μ t (u t))` is continuous on `Ioo 0 Tmax` and `MemLp 2` on `Ioo 0 T`. -/
lemma fluctuation_normH2_memLp {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    ContinuousOn (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) (Ioo (0 : ℝ) Tmax) ∧
    MemLp (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hw_joint := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) := isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
  let D1 (j : Fin 3) : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (fun p : ℝ × Space3 => fluctuation Lz μ p.1 (u p.1) p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (0, basis3 j)
  let D2 (i j : Fin 3) : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (D1 j) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (0, basis3 i)
  have hD1_sm (j : Fin 3) : ContDiffOn ℝ ∞ (D1 j) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    (hw_joint.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD2_sm (i j : Fin 3) : ContDiffOn ℝ ∞ (D2 i j) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    ((hD1_sm j).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hHess_cont : ContinuousOn (fun t => normHessL2Pipe Lz (fluctuation Lz μ t (u t))) (Ioo (0 : ℝ) Tmax) := by
    have heq : EqOn (fun t => normHessL2Pipe Lz (fluctuation Lz μ t (u t)))
        (fun t => Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ∫ x in PipeFund Lz, ‖D2 i j (t, x)‖ ^ 2)) (Ioo (0 : ℝ) Tmax) := by
      intro t ht
      dsimp only; unfold normHessL2Pipe; congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hw_sm : ContDiffOn ℝ ∞ (fluctuation Lz μ t (u t)) closedPipe :=
        hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
      have hw_per : IsAxialPeriodic Lz (fluctuation Lz μ t (u t)) := fun x => by
        unfold fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
      have hD1_eq (x : Space3) (hx : x ∈ PipeOpen) : D1 j (t, x) = partial3 j (fluctuation Lz μ t (u t)) x :=
        (alongWithin_eq_along (T := Tmax) (p := (t,x)) (e := axisDir j)
          (w := fun p => fluctuation Lz μ p.1 (u p.1) p.2) ⟨ht,hx⟩).trans
          (axis_slice (hw_joint.mono (tube_sub_closedTube Tmax)) (p := (t,x)) ⟨ht,hx⟩ j).symm
      have hD2_eq (x : Space3) (hx : x ∈ PipeOpen) :
          D2 i j (t, x) = partial3 i (fun y => D1 j (t, y)) x :=
        (alongWithin_eq_along (T := Tmax) (p := (t,x)) (e := axisDir i) (w := D1 j) ⟨ht,hx⟩).trans
          (axis_slice ((hD1_sm j).mono (tube_sub_closedTube Tmax)) (p := (t,x)) ⟨ht,hx⟩ i).symm
      have hwd_j : weakDerivPipe Lz j (fluctuation Lz μ t (u t)) =ᵐ[pipeMeasure Lz] fun x => D1 j (t, x) := by
        have hcl := real_vector_classical hL hw_sm.continuousOn
          ((hw_sm.mono open_sub_closed).differentiableOn (by simp))
          ((hD1_sm j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
          (fun x hx => (hD1_eq x hx).symm) (fun x _ => hw_per x)
        exact real_weakDerivPipe_eq_ae hL hcl
      have hD1_per (x : Space3) (hx : x ∈ PipeOpen) : D1 j (t, shiftZ Lz x) = D1 j (t, x) := by
        rw [hD1_eq (shiftZ Lz x) hx, hD1_eq x hx, partial3_periodic hw_per j]
      have hcl2 := real_vector_classical hL
        ((hD1_sm j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
        (((hD1_sm j).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩).mono open_sub_closed |>.differentiableOn (by simp))
        ((hD2_sm i j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
        (fun x hx => (hD2_eq x hx).symm) hD1_per
      have hwd_ij := real_weakDerivPipe_eq_ae hL (weak_congr hcl2 hwd_j.symm (ae_of_all _ fun _ => rfl))
      rw [normL2Pipe_congr_ae hwd_ij, normL2Pipe_sq_eq_integral hcl2.2.1]; rfl
    refine ContinuousOn.congr ?_ heq
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuous_pipe_integral_time (Lz := Lz) ((hD2_sm i j).continuousOn.norm.pow 2)).sqrt
  have hH2_cont : ContinuousOn (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) (Ioo (0 : ℝ) Tmax) := by
    have hH1_c : ContinuousOn (fun t => normH1Pipe Lz (fluctuation Lz μ t (u t))) (Ioo (0 : ℝ) Tmax) := by
      intro t ht
      obtain ⟨T', hT'1, hT'2⟩ := exists_between ht.2
      have h1 := (fluctuation_normH1_continuousOn (μ := μ) hL hs hT'2).continuousWithinAt ⟨ht.1.le, hT'1.le⟩
      have hnhds : Icc 0 T' ∈ 𝓝 t := Icc_mem_nhds ht.1 hT'1
      exact (h1.continuousAt hnhds).continuousWithinAt
    unfold normH2Pipe
    exact ((hH1_c.pow 2).add (hHess_cont.pow 2)).sqrt
  refine ⟨hH2_cont, ?_⟩
  have hmeas : AEStronglyMeasurable (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hH2_cont.mono (Ioo_subset_Ioo le_rfl hT.2.le)).aestronglyMeasurable measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : IntegrableOn (fun t => Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2) (Ioo (0 : ℝ) T) :=
    (hs.2.2.2.2.1 T hT.1 hT.2).const_mul _
  refine hdom.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (show 0 ≤ normH2Pipe Lz (fluctuation Lz μ t (u t)) from Real.sqrt_nonneg _)]
  have h1 := fluctuation_normH2_le (μ := μ) hL hs ⟨ht.1, ht.2.trans hT.2⟩
  have hexp : Real.exp (μ * t) ^ 2 ≤ Real.exp (2 * μ * T) := by
    rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
  calc normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ 2
      ≤ (Real.exp (μ * t) * normH2Pipe Lz (u t)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = Real.exp (μ * t) ^ 2 * normH2Pipe Lz (u t) ^ 2 := mul_pow _ _ _
    _ ≤ Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)

set_option maxHeartbeats 1200000 in
/-- Master Level 2 Stokes energy inequality on `[0, T]` for any `MemLp` upper bounds `D, R, H_fn`. -/
theorem stokes_energy_master {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {D R H_fn : ℝ → ℝ}
    (hD_m : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hR_m : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hH_m : MemLp H_fn 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hD_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (WfieldR (partial3 2 (fluctuation Lz μ t (u t)))) ≤ D t)
    (hR_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (WfieldR (fluctuation Lz μ t (u t))) ≤ R t)
    (hH_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (forcingField Lz μ carrier t) ≤ H_fn t) :
    let w := fun t => fluctuation Lz μ t (u t)
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let gradv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤
      (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL) *
        (normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
  intro w v_LinfH1 v_L2H2 gradv_L2
  have hG_cont := fluctuation_normGrad_continuousOn (μ := μ) hL hs hT.2
  have hH1_cont := fluctuation_normH1_continuousOn (μ := μ) hL hs hT.2
  have ⟨hH2_cont, hH2_m⟩ := fluctuation_normH2_memLp (μ := μ) hL hμ hs hT
  have hG_m : MemLp (fun t => normGradL2Pipe Lz (w t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas : AEStronglyMeasurable (fun t => normGradL2Pipe Lz (w t)) (volume.restrict (Ioo (0 : ℝ) T)) :=
      (hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    exact (((hG_cont.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have hKe_pos : 0 < stokesKe Lz hL HL := by linarith [stokesKe_ge_one Lz hL HL]
  have hCp_nn := stokesCp_nonneg Lz hL HL
  set M_c := 16 + 2 * stokesCp Lz hL HL
  have hMc_pos : 0 < M_c := by dsimp only [M_c]; linarith
  -- Step 1: Integrate slicewise bound on `[b, c] ⊆ (0, T)` with `ε > 0` regularization for Young `(3/2, 3)`
  have hbc_eps : ∀ b c ε : ℝ, 0 < b → b < c → c < T → 0 < ε →
      normGradL2Pipe Lz (w c) ^ 2 + (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo b c, normH2Pipe Lz (w t) ^ 2 ≤
        normGradL2Pipe Lz (w b) ^ 2 + M_c *
          ((1 + μ) * gradv_L2 ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * (timeL2 T D + ε) ^ (4 / 3 : ℝ) * (gradv_L2 + ε) ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
           ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
    intro b c ε hb hbc hc hε
    set Aε := timeL2 T D + ε
    set Bε := gradv_L2 + ε
    have hAε : 0 < Aε := by dsimp only [Aε]; linarith [show 0 ≤ timeL2 T D from ENNReal.toReal_nonneg]
    have hBε : 0 < Bε := by dsimp only [Bε]; linarith [show 0 ≤ gradv_L2 from ENNReal.toReal_nonneg]
    -- `t ↦ normGradL2Pipe Lz (w t) ^ 2` is `C^1` on `[b, c]` with continuous derivative `dG2 t`
    have h_exist (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) :=
      stokes_slice_ineq (μ := μ) hL HL hν hμ hs ht le_rfl le_rfl le_rfl
    let dG2 : ℝ → ℝ := fun t => 2 * gradWork Lz Tmax w t
    have hsub_bc : Icc b c ⊆ Ioo (0 : ℝ) Tmax :=
      fun _ ht => ⟨hb.trans_le ht.1, ht.2.trans_lt (hc.trans hT.2)⟩
    have hd_all : ∀ t ∈ Icc b c, HasDerivAt (fun s => normGradL2Pipe Lz (w s) ^ 2) (dG2 t) t :=
      fun t ht => (h_exist t (hsub_bc ht)).1
    have hdG2_cont : ContinuousOn dG2 (Icc b c) :=
      continuousOn_const.mul ((gradWork_continuousOn (w := w)
        (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1)).mono hsub_bc)
    -- FTC on `[b, c]`
    have hftc : (∫ t in Ioo b c, dG2 t) = normGradL2Pipe Lz (w c) ^ 2 - normGradL2Pipe Lz (w b) ^ 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbc.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd_all t (by rwa [uIcc_of_le hbc.le] at ht))
        (hdG2_cont.intervalIntegrable_of_Icc hbc.le)
    -- Pointwise a.e. domination on `Ioo b c` using `stokes_slice_ineq` + `young_four_thirds_two_thirds`
    let RHS : ℝ → ℝ := fun t => M_c *
      ((1 + μ) * normGradL2Pipe Lz (w t) ^ 2 +
       ν ^ (-(1 / 3 : ℝ)) * ((2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ) * D t ^ 2 +
         (1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ) * normGradL2Pipe Lz (w t) ^ 2) +
       ν ^ (-(1 : ℝ)) * R t ^ 2 +
       ν ^ (-(1 : ℝ)) * H_fn t ^ 2)
    have hsub_T : Ioo b c ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo hb.le hc.le
    have hsq_int {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
        IntegrableOn (fun t => g t ^ 2) (Ioo b c) := by
      have hi : IntegrableOn (fun t => g t ^ 2) (Ioo (0 : ℝ) T) :=
        ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).congr
          (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
      exact hi.mono_set hsub_T
    have hLHS_int : IntegrableOn (fun t => dG2 t + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2) (Ioo b c) :=
      (hdG2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add ((hsq_int hH2_m).const_mul _)
    have hRHS_int : IntegrableOn RHS (Ioo b c) := by
      dsimp only [RHS]
      exact ((((hsq_int hG_m).const_mul (1 + μ)).add
        ((((hsq_int hD_m).const_mul _).add ((hsq_int hG_m).const_mul _)).const_mul _)).add
        ((hsq_int hR_m).const_mul _)).add ((hsq_int hH_m).const_mul _) |>.const_mul M_c
    have hae_le : ∀ᵐ t ∂volume.restrict (Ioo b c),
        dG2 t + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2 ≤ RHS t := by
      have hsub_ae {P : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), P t) :
          ∀ᵐ t ∂volume.restrict (Ioo b c), P t :=
        ae_mono (Measure.restrict_mono hsub_T le_rfl) h
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hsub_ae hD_ae, hsub_ae hR_ae, hsub_ae hH_ae]
        with t ht hDt hRt hHt
      have hineq := (stokes_slice_ineq (μ := μ) hL HL hν hμ hs
        ⟨hb.trans ht.1, ht.2.trans (hc.trans hT.2)⟩ hDt hRt hHt).2
      refine hineq.trans (mul_le_mul_of_nonneg_left ?_ hMc_pos.le)
      have hy := young_four_thirds_two_thirds (ENNReal.toReal_nonneg.trans hDt)
        (show 0 ≤ normGradL2Pipe Lz (w t) from Real.sqrt_nonneg _) hAε hBε
      have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hν.le (-(1 / 3 : ℝ)))
      linarith only [hmul]
    have hint_le := integral_mono_ae hLHS_int hRHS_int hae_le
    have hL_split : (∫ t in Ioo b c, (dG2 t + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2)) =
        (normGradL2Pipe Lz (w c) ^ 2 - normGradL2Pipe Lz (w b) ^ 2) +
          (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo b c, normH2Pipe Lz (w t) ^ 2 := by
      rw [integral_add (hdG2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ((hsq_int hH2_m).const_mul _),
        hftc, integral_const_mul]
    have hR_split : (∫ t in Ioo b c, RHS t) ≤ M_c *
        ((1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
      dsimp only [RHS]
      have i1 := (hsq_int hG_m).const_mul (1 + μ)
      have i2a := (hsq_int hD_m).const_mul ((2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ))
      have i2b := (hsq_int hG_m).const_mul ((1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ))
      have i2 := (i2a.add i2b).const_mul (ν ^ (-(1 / 3 : ℝ)))
      have i3 := (hsq_int hR_m).const_mul (ν ^ (-(1 : ℝ)))
      have i4 := (hsq_int hH_m).const_mul (ν ^ (-(1 : ℝ)))
      rw [integral_const_mul]
      erw [integral_add ((i1.add i2).add i3) i4,
        integral_add (i1.add i2) i3, integral_add i1 i2,
        integral_const_mul, integral_const_mul, integral_add i2a i2b,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hMc_pos.le
      have iG := integral_Ioo_le_timeL2_sq hb.le hc.le hG_m
      have iD := integral_Ioo_le_timeL2_sq hb.le hc.le hD_m
      have iR := integral_Ioo_le_timeL2_sq hb.le hc.le hR_m
      have iH := integral_Ioo_le_timeL2_sq hb.le hc.le hH_m
      have hD_le : timeL2 T D ^ 2 ≤ Aε ^ 2 := by
        dsimp only [Aε]; nlinarith [show 0 ≤ timeL2 T D from ENNReal.toReal_nonneg]
      have hG_le : gradv_L2 ^ 2 ≤ Bε ^ 2 := by
        dsimp only [Bε]; nlinarith [show 0 ≤ gradv_L2 from ENNReal.toReal_nonneg]
      have hY_comb : (2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ) * (∫ t in Ioo b c, D t ^ 2) +
          (1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ) * (∫ t in Ioo b c, normGradL2Pipe Lz (w t) ^ 2) ≤
          Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ) := by
        have ht1 : (2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ) * (∫ t in Ioo b c, D t ^ 2) ≤
            (2 / 3 : ℝ) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) := by
          calc _ ≤ (2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ) * Aε ^ 2 :=
                mul_le_mul_of_nonneg_left (iD.trans hD_le) (by positivity)
            _ = (2 / 3 : ℝ) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) := by
                rw [Real.div_rpow hBε.le hAε.le]
                have hA2 : Aε ^ (4 / 3 : ℝ) * Aε ^ (2 / 3 : ℝ) = Aε ^ 2 := by
                  rw [← Real.rpow_add hAε]; norm_num
                have hAp : Aε ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hAε _).ne'
                field_simp [hAp]; rw [← hA2]; ring
        have ht2 : (1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ) * (∫ t in Ioo b c, normGradL2Pipe Lz (w t) ^ 2) ≤
            (1 / 3 : ℝ) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) := by
          calc _ ≤ (1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ) * Bε ^ 2 :=
                mul_le_mul_of_nonneg_left (iG.trans hG_le) (by positivity)
            _ = (1 / 3 : ℝ) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) := by
                rw [Real.div_rpow hAε.le hBε.le]
                have hB2 : Bε ^ (2 / 3 : ℝ) * Bε ^ (4 / 3 : ℝ) = Bε ^ 2 := by
                  rw [← Real.rpow_add hBε]; norm_num
                have hBp : Bε ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hBε _).ne'
                field_simp [hBp]; rw [← hB2]; ring
        linarith
      have h1 := mul_le_mul_of_nonneg_left iG (by linarith : 0 ≤ 1 + μ)
      have h2 := mul_le_mul_of_nonneg_left hY_comb (Real.rpow_nonneg hν.le (-(1 / 3 : ℝ)))
      have h3 := mul_le_mul_of_nonneg_left iR (Real.rpow_nonneg hν.le (-(1 : ℝ)))
      have h4 := mul_le_mul_of_nonneg_left iH (Real.rpow_nonneg hν.le (-(1 : ℝ)))
      linarith
    rw [hL_split] at hint_le
    linarith [hint_le.trans hR_split]
  -- Step 2: Let `ε → 0+`
  set RHS_tot := normH1Pipe Lz u₀ ^ 2 + M_c *
    ((1 + μ) * gradv_L2 ^ 2 +
     ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
     ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
     ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2)
  have hbc : ∀ b c : ℝ, 0 < b → b < c → c < T →
      normGradL2Pipe Lz (w c) ^ 2 + (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo b c, normH2Pipe Lz (w t) ^ 2 ≤
        normGradL2Pipe Lz (w b) ^ 2 + M_c *
          ((1 + μ) * gradv_L2 ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
           ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
    intro b c hb hbc hc
    have hcont_eps : ContinuousAt (fun ε : ℝ => normGradL2Pipe Lz (w b) ^ 2 + M_c *
        ((1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * (timeL2 T D + ε) ^ (4 / 3 : ℝ) * (gradv_L2 + ε) ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2)) 0 := by
      have h1 : ContinuousAt (fun ε : ℝ => (timeL2 T D + ε) ^ (4 / 3 : ℝ)) 0 :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).continuousAt.comp
          (continuousAt_const.add continuousAt_id)
      have h2 : ContinuousAt (fun ε : ℝ => (gradv_L2 + ε) ^ (2 / 3 : ℝ)) 0 :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.comp
          (continuousAt_const.add continuousAt_id)
      exact continuousAt_const.add (continuousAt_const.mul (((continuousAt_const.add
        ((continuousAt_const.mul h1).mul h2)).add continuousAt_const).add continuousAt_const))
    have htend : Tendsto (fun n : ℕ => normGradL2Pipe Lz (w b) ^ 2 + M_c *
        ((1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * (timeL2 T D + 1 / ((n : ℝ) + 1)) ^ (4 / 3 : ℝ) * (gradv_L2 + 1 / ((n : ℝ) + 1)) ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2)) atTop
        (𝓝 (normGradL2Pipe Lz (w b) ^ 2 + M_c *
          ((1 + μ) * gradv_L2 ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
           ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2))) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, add_zero] using hcont_eps.tendsto.comp h0
    exact ge_of_tendsto htend (Eventually.of_forall fun n => hbc_eps b c (1 / ((n : ℝ) + 1)) hb hbc hc (by positivity))
  -- Step 3: Bound `normGradL2Pipe Lz (w 0) ^ 2 ≤ normH1Pipe Lz u₀ ^ 2`
  have hG0_le : normGradL2Pipe Lz (w 0) ^ 2 ≤ normH1Pipe Lz u₀ ^ 2 := by
    have hu0_H1 : InH1Pipe Lz (u 0) := (hs.2.1 0 le_rfl (hT.1.trans hT.2)).1.1
    have hnz0 : InH1Pipe Lz (nonZeroAxialR Lz (u 0)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hL hu0_H1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu0_H1 i⟩⟩
    have hw0_eq : normGradL2Pipe Lz (w 0) = normGradL2Pipe Lz (nonZeroAxialR Lz (u 0)) := by
      unfold w fluctuation; rw [mul_zero, Real.exp_zero, normGradL2Pipe_smul hL 1 hnz0]; simp
    have h1 : normGradL2Pipe Lz (w 0) ≤ normH1Pipe Lz u₀ := by
      rw [hw0_eq]
      calc normGradL2Pipe Lz (nonZeroAxialR Lz (u 0)) ≤ normGradL2Pipe Lz (u 0) := nonZeroAxialR_normGrad_le hL hu0_H1
        _ = normGradL2Pipe Lz u₀ := normGradL2Pipe_congr_ae hL hu0_H1 hs.2.2.1
        _ ≤ normH1Pipe Lz u₀ := normGradL2Pipe_le_normH1Pipe u₀
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  -- Step 4: Let `b → 0+` to get for every `c ∈ Ioo 0 T`:
  -- `normGradL2Pipe Lz (w c) ^ 2 + (ν / K_e^2) * ∫_0^c normH2Pipe Lz (w t)^2 ≤ RHS_tot`
  have hc_bound : ∀ c ∈ Ioo (0 : ℝ) T,
      normGradL2Pipe Lz (w c) ^ 2 + (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo 0 c, normH2Pipe Lz (w t) ^ 2 ≤ RHS_tot := by
    intro c hc
    let b_seq : ℕ → ℝ := fun n => c / ((n : ℝ) + 2)
    have hb_pos (n : ℕ) : 0 < b_seq n := div_pos hc.1 (by positivity)
    have hb_lt (n : ℕ) : b_seq n < c := div_lt_self hc.1 (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    have hb_lim : Tendsto b_seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h0 : Tendsto (fun n : ℕ => c * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (c * 0)) :=
        tendsto_const_nhds.mul h1
      rw [mul_zero] at h0
      exact h0.congr fun n => by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        dsimp only [b_seq]; push_cast; field_simp [hn.ne']; ring
    have hH2_sq_int : IntegrableOn (fun t => normH2Pipe Lz (w t) ^ 2) (Ioo 0 c) := by
      have hi : IntegrableOn (fun t => normH2Pipe Lz (w t) ^ 2) (Ioo 0 T) :=
        ((memLp_two_iff_integrable_sq_norm hH2_m.aestronglyMeasurable).mp hH2_m).congr
          (ae_of_all _ fun t => by simp [Real.norm_eq_abs]; rfl)
      exact hi.mono_set (Ioo_subset_Ioo le_rfl hc.2.le)
    have hL_lim : Tendsto (fun n => normGradL2Pipe Lz (w c) ^ 2 +
        (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo (b_seq n) c, normH2Pipe Lz (w t) ^ 2) atTop
        (𝓝 (normGradL2Pipe Lz (w c) ^ 2 + (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo 0 c, normH2Pipe Lz (w t) ^ 2)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_setIntegral_Ioo_left hc.1 hH2_sq_int hb_pos (fun n => (hb_lt n).le) hb_lim))
    have hGb_lim : Tendsto (fun n => normGradL2Pipe Lz (w (b_seq n)) ^ 2) atTop (𝓝 (normGradL2Pipe Lz (w 0) ^ 2)) := by
      have hcw := (hG_cont.pow 2) 0 ⟨le_rfl, hT.1.le⟩
      have hmem : ∀ n, b_seq n ∈ Icc (0 : ℝ) T := fun n => ⟨(hb_pos n).le, (hb_lt n).le.trans hc.2.le⟩
      exact hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim (Eventually.of_forall hmem))
    have hR_lim : Tendsto (fun n => normGradL2Pipe Lz (w (b_seq n)) ^ 2 + M_c *
        ((1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2)) atTop
        (𝓝 (normGradL2Pipe Lz (w 0) ^ 2 + M_c *
          ((1 + μ) * gradv_L2 ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
           ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2))) :=
      hGb_lim.add tendsto_const_nhds
    have hle := le_of_tendsto_of_tendsto hL_lim hR_lim (Eventually.of_forall fun n =>
      hbc (b_seq n) c (hb_pos n) (hb_lt n) hc.2)
    linarith only [hle, hG0_le]
  -- Step 5: Extract `v_LinfH1 ^ 2 ≤ (1 + Lz ^ 2) * RHS_tot` and `ν * v_L2H2 ^ 2 ≤ stokesKe ^ 2 * RHS_tot`
  have hRHS_nn : 0 ≤ RHS_tot := by
    dsimp only [RHS_tot]
    have h1 : 0 ≤ timeL2 T D := ENNReal.toReal_nonneg
    have h2 : 0 ≤ gradv_L2 := ENNReal.toReal_nonneg
    positivity
  have hH1_sup_sq : v_LinfH1 ^ 2 ≤ (1 + Lz ^ 2) * RHS_tot := by
    have hpt_open : ∀ t ∈ Ioo (0 : ℝ) T, normH1Pipe Lz (w t) ≤ Real.sqrt ((1 + Lz ^ 2) * RHS_tot) := by
      intro t ht
      have hG_le : normGradL2Pipe Lz (w t) ^ 2 ≤ RHS_tot := by
        have hnn : 0 ≤ (ν / stokesKe Lz hL HL ^ 2) * ∫ s in Ioo 0 t, normH2Pipe Lz (w s) ^ 2 :=
          mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
        linarith only [hc_bound t ht, hnn]
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
        (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
      have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
        unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
      have hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w t (mkSpace3 (x 0) (x 1) z) = 0 := by
        intro x hx
        have hu_sm := hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
        exact fluctuation_zero_axial hL (hu_sm.mono open_sub_closed).continuousOn hx
      have hpoin := pipe_axial_poincare_vec hL hw_sm hw_per hw_zero
      unfold normH1Pipe
      refine Real.sqrt_le_sqrt ?_
      have hL2_sq : normL2Pipe Lz (w t) ^ 2 ≤ Lz ^ 2 * normGradL2Pipe Lz (w t) ^ 2 :=
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hpoin 2).trans_eq (mul_pow _ _ _)
      nlinarith [hL2_sq, hG_le, sq_nonneg Lz]
    have hpt_closed : ∀ t ∈ Icc (0 : ℝ) T, normH1Pipe Lz (w t) ≤ Real.sqrt ((1 + Lz ^ 2) * RHS_tot) := by
      intro t ht
      have hmem_cl : t ∈ closure (Ioo (0 : ℝ) T) := by rw [closure_Ioo hT.1.ne]; exact ht
      rw [mem_closure_iff_seq_limit] at hmem_cl
      obtain ⟨s, hs_mem, hs_lim⟩ := hmem_cl
      have hcw := hH1_cont t ht
      have hlim := hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hs_mem n)))
      exact le_of_tendsto hlim (Eventually.of_forall fun n => hpt_open (s n) (hs_mem n))
    have hsup_le : v_LinfH1 ≤ Real.sqrt ((1 + Lz ^ 2) * RHS_tot) := by
      refine csSup_le ⟨normH1Pipe Lz (w 0), ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; exact hpt_closed t ht
    have hsup_nn : 0 ≤ v_LinfH1 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ hsup_nn hsup_le 2).trans_eq (Real.sq_sqrt (by positivity))
  have hH2_sq_le : ν * v_L2H2 ^ 2 ≤ stokesKe Lz hL HL ^ 2 * RHS_tot := by
    let c_seq : ℕ → ℝ := fun n => T * (1 - 1 / ((n : ℝ) + 2))
    have hc_mem (n : ℕ) : c_seq n ∈ Ioo (0 : ℝ) T := by
      dsimp only [c_seq]
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      exact ⟨mul_pos hT.1 (by linarith), by nlinarith [hT.1]⟩
    have hc_lim : Tendsto c_seq atTop (𝓝 T) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun n : ℕ => T * (1 - 1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (T * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
      rw [sub_zero, mul_one] at h1
      exact h1.congr fun n => by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        dsimp only [c_seq]; push_cast; field_simp [hn.ne']; ring
    have hH2_int : IntegrableOn (fun t => normH2Pipe Lz (w t) ^ 2) (Ioo 0 T) :=
      ((memLp_two_iff_integrable_sq_norm hH2_m.aestronglyMeasurable).mp hH2_m).congr
        (ae_of_all _ fun t => by simp [Real.norm_eq_abs]; rfl)
    have hint_lim : Tendsto (fun n => ∫ t in Ioo 0 (c_seq n), normH2Pipe Lz (w t) ^ 2) atTop
        (𝓝 (∫ t in Ioo 0 T, normH2Pipe Lz (w t) ^ 2)) := by
      have heq (n : ℕ) : (∫ t in Ioo 0 (c_seq n), normH2Pipe Lz (w t) ^ 2) =
          ∫ t in Ioo 0 T, (Ioo 0 (c_seq n)).indicator (fun s => normH2Pipe Lz (w s) ^ 2) t := by
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo le_rfl (hc_mem n).2.le)]
      simp_rw [heq]
      refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖normH2Pipe Lz (w t) ^ 2‖) ?_ ?_ hH2_int.norm ?_
      · exact Eventually.of_forall fun n => hH2_int.aestronglyMeasurable.indicator measurableSet_Ioo
      · exact Eventually.of_forall fun n => ae_of_all _ fun t => by
          by_cases h : t ∈ Ioo 0 (c_seq n)
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hev : ∀ᶠ n in atTop, t ∈ Ioo 0 (c_seq n) := by
          filter_upwards [hc_lim.eventually (lt_mem_nhds ht.2)] with n hn using ⟨ht.1, hn⟩
        exact tendsto_const_nhds.congr' (hev.mono fun n hn => (indicator_of_mem hn _).symm)
    have hle_int : (ν / stokesKe Lz hL HL ^ 2) * (∫ t in Ioo 0 T, normH2Pipe Lz (w t) ^ 2) ≤ RHS_tot :=
      le_of_tendsto (tendsto_const_nhds.mul hint_lim) (Eventually.of_forall fun n => by
        linarith only [hc_bound (c_seq n) (hc_mem n), sq_nonneg (normGradL2Pipe Lz (w (c_seq n)))])
    have htm_eq := timeL2_sq_eq_integral hH2_m
    rw [← htm_eq] at hle_int
    have hmul := mul_le_mul_of_nonneg_left hle_int (pow_pos hKe_pos 2).le
    have hlhs : stokesKe Lz hL HL ^ 2 * ((ν / stokesKe Lz hL HL ^ 2) * v_L2H2 ^ 2) = ν * v_L2H2 ^ 2 := by
      field_simp [(pow_pos hKe_pos 2).ne']
    rwa [hlhs] at hmul
  -- Combine `hH1_sup_sq` and `hH2_sq_le`
  have hcomb : v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * RHS_tot := by
    linarith only [hH1_sup_sq, hH2_sq_le]
  have hRHS_le : RHS_tot ≤ M_c *
      (normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2 ^ 2 +
       ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
       ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
       ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
    dsimp only [RHS_tot, M_c]
    nlinarith [sq_nonneg (normH1Pipe Lz u₀), hCp_nn]
  exact hcomb.trans (by
    calc (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * RHS_tot
        ≤ (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (M_c * _) :=
          mul_le_mul_of_nonneg_left hRHS_le (by positivity)
      _ = (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * M_c * _ := by ring)

/-! ## Direct `H³` and `H¹` Stokes energy theorems -/

private lemma compR_R_measurable :
    Measurable (fun p : Space3 × Space3 => compR_R (fun _ => p.2) p.1) := by
  have hrad : Measurable (fun p : Space3 × Space3 => rad3 p.1) := by unfold rad3 radSq3; fun_prop
  have hW : Measurable (fun p : Space3 × Space3 => WfieldR (fun _ => p.2) p.1) := by unfold WfieldR; fun_prop
  exact Measurable.ite (measurableSet_eq_fun hrad measurable_const) measurable_const (hW.div hrad)

private lemma compR_R_memLp {Lz : ℝ} {f : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) :
    MemLp (compR_R f) 2 (pipeMeasure Lz) := by
  have hm_pair : AEStronglyMeasurable (fun x : Space3 => (x, f x)) (pipeMeasure Lz) :=
    measurable_id.aestronglyMeasurable.prodMk hf.aestronglyMeasurable
  exact hf.mono ((compR_R_measurable.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable.congr
    (ae_of_all _ fun _ => rfl))
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact compR_R_norm_le x (f x))

private lemma normL2Pipe_WfieldR_le_compR_R {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (WfieldR f) ≤ normL2Pipe Lz (compR_R f) := by
  have hW_meas : AEStronglyMeasurable (WfieldR f) (pipeMeasure Lz) := by
    have hm_pair : AEStronglyMeasurable (fun x : Space3 => (x, f x)) (pipeMeasure Lz) :=
      measurable_id.aestronglyMeasurable.prodMk hf.aestronglyMeasurable
    have hm_W : Measurable (fun p : Space3 × Space3 => p.1 0 * p.2 0 + p.1 1 * p.2 1) := by fun_prop
    exact (hm_W.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable
  unfold normL2Pipe normLpPipe
  refine ENNReal.toReal_mono (compR_R_memLp hf).eLpNorm_lt_top.ne (eLpNorm_mono_ae hW_meas ?_)
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  unfold compR_R
  split_ifs with hr
  · have hsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      have h1 : rad3 x ^ 2 = 0 := by rw [hr]; simp
      unfold rad3 radSq3 at h1
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    simp [WfieldR, hx0, hx1]
  · have hpos : 0 < rad3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hle1 : rad3 x ≤ 1 := by
      unfold rad3; exact (Real.sqrt_le_sqrt hx.1.le).trans_eq Real.sqrt_one
    rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos]
    exact mul_le_of_le_one_right (abs_nonneg _) hle1

private lemma normL2Pipe_compR_R_le {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (compR_R f) ≤ normL2Pipe Lz f := by
  unfold normL2Pipe normLpPipe
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_ae (compR_R_memLp hf).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact compR_R_norm_le x (f x)))

/-- For the radial component it suffices to measure the square on the product
and bound its spatial norm. This covers both the response and its axial derivative. -/
private lemma compR_R_time_memLp {Lz T : ℝ} {g : RealFlow} {B : ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × Space3 => g p.1 p.2) (Tube T))
    (hB : ContinuousOn B (Icc 0 T))
    (hbound : ∀ t ∈ Ioo (0 : ℝ) T, MemLp (g t) 2 (pipeMeasure Lz) ∧ normL2Pipe Lz (g t) ≤ B t) :
    MemLp (fun t => normL2Pipe Lz (compR_R (g t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hm_pair : AEStronglyMeasurable (fun p : ℝ × Space3 => (p.2, g p.1 p.2))
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) := by
    refine measurable_snd.aestronglyMeasurable.prodMk ?_
    unfold pipeMeasure
    rw [Measure.prod_restrict]
    exact (hg.mono (Set.prod_mono Subset.rfl fun _ hx => hx.1)).aestronglyMeasurable
      (measurableSet_Ioo.prod (fund_measurable Lz))
  have hm : AEStronglyMeasurable (fun p : ℝ × Space3 => ‖compR_R (g p.1) p.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) :=
    (compR_R_measurable.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable.norm.pow 2
  have hmeas : AEStronglyMeasurable (fun t => normL2Pipe Lz (compR_R (g t)))
      (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable hm.integral_prod_right').congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hf := compR_R_memLp (hbound t ht).1
    change Real.sqrt (∫ x, ‖compR_R (g t) x‖ ^ 2 ∂pipeMeasure Lz) = _
    rw [← normL2Pipe_sq_eq_integral hf]
    exact Real.sqrt_sq ENNReal.toReal_nonneg
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((hB.pow 2).integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self).mono'
    (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hnn : 0 ≤ normL2Pipe Lz (compR_R (g t)) := ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn]
  obtain ⟨hmem, hle⟩ := hbound t ht
  exact pow_le_pow_left₀ hnn ((normL2Pipe_compR_R_le hmem).trans hle) 2

private lemma compR_R_fluctuation_memLp {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    MemLp (fun t => normL2Pipe Lz (compR_R (fluctuation Lz μ t (u t)))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
  have hL2_cont := fluctuation_normL2_continuousOn (μ := μ) hL hs hT.2
  have hw := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  refine compR_R_time_memLp (g := w) (hw.continuousOn.mono
    (Set.prod_mono (Ioo_subset_Ioo le_rfl hT.2.le) open_sub_closed)) hL2_cont ?_
  intro t ht
  exact ⟨(nonZeroAxialR_memLp hL (hs.2.1 t ht.1.le (ht.2.trans hT.2)).1.1.1).const_smul
    (Real.exp (μ * t)), le_rfl⟩

private lemma fluctuation_dz_bound {carrier : RealFlow} {Lz ν μ Tmax t : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let v := fluctuation Lz μ t (u t)
    MemLp (partial3 2 v) 2 (pipeMeasure Lz) ∧ normL2Pipe Lz (partial3 2 v) ≤ normGradL2Pipe Lz v := by
  intro v
  have hv : ContDiffOn ℝ ∞ v closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hper : IsAxialPeriodic Lz v := fun x => by
    unfold v fluctuation nonZeroAxialR
    rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]
    rfl
  obtain ⟨hwd, hle⟩ := pipe_classical_partial_le_grad hL hv (fun x _ => hper x) 2
  exact ⟨hwd.2.1, hle⟩

private lemma compR_R_dz_fluctuation_memLp {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    MemLp (fun t => normL2Pipe Lz (compR_R (partial3 2 (fluctuation Lz μ t (u t))))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
  have hw_joint := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hG_cont := fluctuation_normGrad_continuousOn (μ := μ) hL hs hT.2
  have hw : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (Tube T) :=
    hw_joint.mono (Set.prod_mono (Ioo_subset_Ioo le_rfl hT.2.le) open_sub_closed)
  refine compR_R_time_memLp (g := fun t => partial3 2 (w t)) ?_ hG_cont ?_
  · exact (along_smooth hw Zdirection).continuousOn.congr fun _ hp => tube_axial hw hp
  · exact fun t ht => fluctuation_dz_bound (μ := μ) hL hs ⟨ht.1, ht.2.trans hT.2⟩

set_option maxHeartbeats 600000 in
/-- Level 2 Stokes energy with H³ initial data and jet slices
of the carrier forcing. -/
theorem stokes_energy_H3_direct {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (PipeSlice Lz)}
    (hjets : jetSlices Lz T (forcingField Lz μ carrier) F dF) :
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let fl : ℝ → Space3 → Space3C := fun t x => realToComplex (w t x)
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let dzvrz_L2 := timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))) +
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t))))
    let vr_L2L2 := timeL2 T (fun t => normL2Pipe Lz (compR_C (fl t)))
    v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ stokesConst Lz hL HL *
      (normH3Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
       ν ^ (-(1 / 3 : ℝ)) * dzvrz_L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
       ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 +
       ν ^ (-(1 : ℝ)) * ‖F‖ ^ 2) := by
  intro w fl v_LinfH1 v_L2H2 gradv_L2L2 dzvrz_L2 vr_L2L2
  let D : ℝ → ℝ := fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))
  let R : ℝ → ℝ := fun t => normL2Pipe Lz (compR_C (fl t))
  let H_fn : ℝ → ℝ := fun t => ‖F t‖
  have hw_joint := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hD_ae_eq : ∀ t ∈ Ioo (0 : ℝ) T, D t = normL2Pipe Lz (compR_R (partial3 2 (w t))) := by
    intro t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
      hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
      unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
    have hwd := hasWeakDerivPipe_compR_C_two hL hw_sm hw_per
    have hex : ∃ g, HasWeakDerivPipe Lz 2 (compR_C (fl t)) g := ⟨_, hwd⟩
    have hch : HasWeakDerivPipe Lz 2 (compR_C (fl t)) (weakDerivPipe Lz 2 (compR_C (fl t))) := by
      unfold weakDerivPipe; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
    change normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))) = normL2Pipe Lz (compR_R (partial3 2 (w t)))
    rw [normL2Pipe_congr_ae (weak_unique hL hch hwd)]
    unfold normL2Pipe normLpPipe; congr 1
    exact eLpNorm_congr_norm_ae hwd.2.1.aestronglyMeasurable
      ((Complex.reCLM.comp_memLp' hwd.2.1).aestronglyMeasurable.congr (ae_of_all _ fun _ => by simp))
      (ae_of_all _ fun x => by rw [Complex.norm_real])
  have hR_ae_eq : ∀ t ∈ Ioo (0 : ℝ) T, R t = normL2Pipe Lz (compR_R (w t)) := by
    intro t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
      hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
      unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
    have hwd := hasWeakDerivPipe_compR_C_two hL hw_sm hw_per
    change normL2Pipe Lz (compR_C (fl t)) = normL2Pipe Lz (compR_R (w t))
    unfold normL2Pipe normLpPipe; congr 1
    have heq : compR_C (fl t) = fun x => (compR_R (w t) x : ℂ) := funext fun x => by
      unfold compR_C compR_R WfieldC WfieldR fl realToComplex mkSpace3C; split_ifs <;> simp
    have h1 : MemLp (fun x => (compR_R (w t) x : ℂ)) 2 (pipeMeasure Lz) := heq ▸ hwd.1
    rw [heq]
    exact eLpNorm_congr_norm_ae h1.aestronglyMeasurable
      ((Complex.reCLM.comp_memLp' h1).aestronglyMeasurable.congr (ae_of_all _ fun _ => by simp))
      (ae_of_all _ fun x => by rw [Complex.norm_real])
  have hD_m : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (compR_R_dz_fluctuation_memLp (μ := μ) hL hs hT).ae_eq
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hD_ae_eq t ht).symm)
  have hR_m : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (compR_R_fluctuation_memLp (μ := μ) hL hs hT).ae_eq
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hR_ae_eq t ht).symm)
  have hH_m : MemLp H_fn 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp F).norm.restrict (Ioo (0 : ℝ) T)
  have hD_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (WfieldR (partial3 2 (w t))) ≤ D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hD_ae_eq t ht]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    exact normL2Pipe_WfieldR_le_compR_R (fluctuation_dz_bound (μ := μ) hL hs htm).1
  have hR_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (WfieldR (w t)) ≤ R t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hR_ae_eq t ht]
    have hwm := ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t ht.1.le (ht.2.trans hT.2)).1.1.1).1).const_smul (Real.exp (μ * t))
    exact normL2Pipe_WfieldR_le_compR_R hwm
  have hH_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (forcingField Lz μ carrier t) ≤ H_fn t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hjets] with t ht hjt
    simp only [ht, ↓reduceIte] at hjt
    have h1 : normL2Pipe Lz (forcingField Lz μ carrier t) = ‖F t none‖ := by
      rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
      exact eLpNorm_congr_ae ((hjt.1 none).mono fun _ h => h.symm)
    rw [h1]; exact PiLp.norm_apply_le (F t) none
  have hmaster := stokes_energy_master hL HL hν hμ hs hT hD_m hR_m hH_m hD_ae hR_ae hH_ae
  have hD_le : timeL2 T D ≤ dzvrz_L2 := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hH_le : timeL2 T H_fn ≤ ‖F‖ := by
    rw [Lp.norm_def]; unfold timeL2 timeLp H_fn
    refine ENNReal.toReal_mono (Lp.memLp F).eLpNorm_lt_top.ne ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    exact le_of_eq (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable F).norm (Lp.aestronglyMeasurable F)
      (ae_of_all _ fun _ => norm_norm _))
  have hu_le : normH1Pipe Lz u₀ ≤ normH3Pipe Lz u₀ :=
    (normH1Pipe_le_normH2Pipe u₀).trans (normH2Pipe_le_normH3Pipe u₀)
  refine hmaster.trans ?_
  have hC_le : (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL) ≤ stokesConst Lz hL HL := by
    unfold stokesConst
    have hCp := stokesCp_nonneg Lz hL HL
    nlinarith [sq_nonneg Lz, sq_nonneg (stokesKe Lz hL HL)]
  have hterm_le :
      normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
        ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
        ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2 ≤
      normH3Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
        ν ^ (-(1 / 3 : ℝ)) * dzvrz_L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
        ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * ‖F‖ ^ 2 := by
    have h1 : normH1Pipe Lz u₀ ^ 2 ≤ normH3Pipe Lz u₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_le 2
    have h2 : timeL2 T D ^ (4 / 3 : ℝ) ≤ dzvrz_L2 ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hD_le (by norm_num)
    have h3 : timeL2 T H_fn ^ 2 ≤ ‖F‖ ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hH_le 2
    have h2' : ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) ≤
        ν ^ (-(1 / 3 : ℝ)) * dzvrz_L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hν.le _))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    have h3' : ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2 ≤ ν ^ (-(1 : ℝ)) * ‖F‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hν.le _)
    linarith only [h1, h2', h3']
  have hpos_rhs : 0 ≤ normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
      ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
      ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2 := by
    have h1 : 0 ≤ timeL2 T D := ENNReal.toReal_nonneg
    have h2 : 0 ≤ gradv_L2L2 := ENNReal.toReal_nonneg
    positivity
  exact mul_le_mul hC_le hterm_le hpos_rhs (by linarith [stokesConst_ge_one Lz hL HL])

set_option maxHeartbeats 600000 in
/-- Level 2 Stokes energy for Appendix E.1 with a time-dependent L² bound
on the spatial norm of the lift-up coefficient `W = r v_r`. -/
theorem stokes_energy_W {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hs : DrivenOn carrier Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {H : TimeL2 (PipeSlice Lz)}
    (hH_slices : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ∀ᵐ x ∂pipeMeasure Lz, H t x = nonZeroAxialR Lz (weightedConvection μ t (carrier t)) x)
    {R : ℝ → ℝ}
    (hR_m : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hR_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (WfieldR (fluctuation Lz μ t (u t))) ≤ R t) :
    let Y := normH1Pipe Lz u₀ + ‖H‖
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let v_LinfH1 := sSup ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T)
    let v_L2H2 := timeL2 T (fun s => normH2Pipe Lz (w s))
    let gradv_L2 := timeL2 T (fun s => normGradL2Pipe Lz (w s))
    let vrz_L2 := timeL2 T R
    v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ stokesConst Lz hL HL *
      (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
       ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2) := by
  intro Y w v_LinfH1 v_L2H2 gradv_L2 vrz_L2
  let D : ℝ → ℝ := fun t => normGradL2Pipe Lz (w t)
  let H_fn : ℝ → ℝ := fun t => ‖H t‖
  have hG_cont := fluctuation_normGrad_continuousOn (μ := μ) hL hs hT.2
  have hD_m : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas : AEStronglyMeasurable D (volume.restrict (Ioo (0 : ℝ) T)) :=
      (hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    exact ((hG_cont.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hH_m : MemLp H_fn 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp H).norm.restrict (Ioo (0 : ℝ) T)
  have hD_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (WfieldR (partial3 2 (w t))) ≤ D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    obtain ⟨hdz, hgrad⟩ := fluctuation_dz_bound (μ := μ) hL hs htm
    exact (normL2Pipe_WfieldR_le_compR_R hdz).trans ((normL2Pipe_compR_R_le hdz).trans hgrad)
  have hH_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (forcingField Lz μ carrier t) ≤ H_fn t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hH_slices] with t ht hst
    have h1 : normL2Pipe Lz (forcingField Lz μ carrier t) = ‖H t‖ := by
      rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
      exact eLpNorm_congr_ae ((hst ht).mono fun _ h => h.symm)
    exact h1.le
  have hmaster := stokes_energy_master hL HL hν hμ hs hT hD_m hR_m hH_m hD_ae hR_ae hH_ae
  have hH_le : timeL2 T H_fn ≤ Y := by
    have h1 : timeL2 T H_fn ≤ ‖H‖ := by
      rw [Lp.norm_def]; unfold timeL2 timeLp H_fn
      refine ENNReal.toReal_mono (Lp.memLp H).eLpNorm_lt_top.ne ?_
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      exact le_of_eq (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable H).norm (Lp.aestronglyMeasurable H)
        (ae_of_all _ fun _ => norm_norm _))
    exact h1.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hu_le : normH1Pipe Lz u₀ ≤ Y := le_add_of_nonneg_right (norm_nonneg H)
  have hg_pow : gradv_L2 ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) = gradv_L2 ^ 2 := by
    rw [← Real.rpow_add' (show 0 ≤ gradv_L2 from ENNReal.toReal_nonneg) (by norm_num)]; norm_num
  have hνp : 1 ≤ ν ^ (-(1 / 3 : ℝ)) := rpow_one_le_of_nonpos hν hν1 (by norm_num)
  have hcomb_g : (1 + μ) * gradv_L2 ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) ≤
      3 * (ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2) := by
    rw [mul_assoc, hg_pow]
    nlinarith [hμ1, hνp, sq_nonneg gradv_L2]
  have hterm_le :
      normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2 ^ 2 +
        ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
        ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2 ≤
      3 * (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
        ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2) := by
    have h1 : normH1Pipe Lz u₀ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_le 2
    have h3 : timeL2 T H_fn ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hH_le 2
    have h3' := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hν.le (-(1 : ℝ)))
    have hnn1 : 0 ≤ Y ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 := by positivity
    have hnn3 : 0 ≤ ν ^ (-(1 : ℝ)) * Y ^ 2 := by positivity
    linarith only [h1, hcomb_g, h3', hnn1, hnn2, hnn3]
  refine hmaster.trans ?_
  have hC_le : 3 * ((1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL)) ≤ stokesConst Lz hL HL := by
    unfold stokesConst
    have hCp := stokesCp_nonneg Lz hL HL
    nlinarith [sq_nonneg Lz, sq_nonneg (stokesKe Lz hL HL)]
  calc (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL) * _
      ≤ (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL) *
          (3 * (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
            ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2)) :=
        mul_le_mul_of_nonneg_left hterm_le (by have := stokesCp_nonneg Lz hL HL; positivity)
    _ = 3 * ((1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL)) *
          (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
            ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2) := by ring
    _ ≤ stokesConst Lz hL HL *
          (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
            ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)

/-- Level 2 Stokes energy with H¹ initial data and an L² representative
of the carrier forcing. -/
theorem stokes_energy_H1_direct {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hs : DrivenOn carrier Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {H : TimeL2 (PipeSlice Lz)}
    (hH_slices : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ∀ᵐ x ∂pipeMeasure Lz, H t x = nonZeroAxialR Lz (weightedConvection μ t (carrier t)) x) :
    let Y := normH1Pipe Lz u₀ + ‖H‖
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let v_LinfH1 := sSup ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T)
    let v_L2H2 := timeL2 T (fun s => normH2Pipe Lz (w s))
    let gradv_L2 := timeL2 T (fun s => normGradL2Pipe Lz (w s))
    let vrz_L2 := timeL2 T (fun s => normL2Pipe Lz (compR_R (w s))) +
      timeL2 T (fun s => normL2Pipe Lz (fun x => w s x 2))
    v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ stokesConst Lz hL HL *
      (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
       ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2) := by
  intro Y w v_LinfH1 v_L2H2 gradv_L2 vrz_L2
  let R : ℝ → ℝ := fun t => normL2Pipe Lz (compR_R (w t))
  have hR_m : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    compR_R_fluctuation_memLp (μ := μ) hL hs hT
  have hR_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (WfieldR (w t)) ≤ R t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hwm := ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t ht.1.le (ht.2.trans hT.2)).1.1.1).1).const_smul (Real.exp (μ * t))
    exact normL2Pipe_WfieldR_le_compR_R hwm
  have hW := stokes_energy_W hL HL hν hν1 hμ hμ1 hs hT hH_slices hR_m hR_ae
  have hR_le : timeL2 T R ≤ vrz_L2 := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hterm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hR_le 2)
    (Real.rpow_nonneg hν.le (-(1 : ℝ)))
  exact hW.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hterm) le_rfl)
    (zero_le_one.trans (stokesConst_ge_one Lz hL HL)))

end Driven
end PipePoiseuille
