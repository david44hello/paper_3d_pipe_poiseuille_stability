-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixTest
public import PipePoiseuille.Proofs.AppendixUpperCalculus

/-!
# Time regularity for the upper energy estimate

The projection and differentiation arguments here specialize those in
DrivenKinetic and DrivenStokes to the regularity clauses of GeneralOn.
They use no equation for the carrier of a nonlinear source.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace AppendixUpper
open MeasureTheory Set Filter Topology AppendixTest
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

private lemma projected_h1 {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH1Pipe Lz f) : InH1Pipe Lz (nonZeroAxialR Lz f) :=
  ⟨(nonZeroAxialR_memLp_and_norm_le hL hf.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hf i⟩⟩

/-- The same H¹ continuity argument applies to both the L² norm and gradient seminorm. -/
private lemma projected_norm_continuousOn {F : RealFlow} {Lz ν μ T Tmax : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P) (hT : T < Tmax)
    (N : (Space3 → Space3) → ℝ)
    (hsmul : ∀ c : ℝ, ∀ {f}, InH1Pipe Lz f → N (fun x => c • f x) = |c| * N f)
    (hdist : ∀ {f g}, InH1Pipe Lz f → InH1Pipe Lz g →
      |N f - N g| ≤ normH1Pipe Lz (fun x => f x - g x)) :
    ContinuousOn (fun t => N (fluctuation Lz μ t (u t))) (Icc 0 T) := by
  have hu (t) (ht : t ∈ Icc (0 : ℝ) T) : InH1Pipe Lz (u t) :=
    (hs.2.1 t ht.1 (ht.2.trans_lt hT)).1.1
  have heq : EqOn (fun t => N (fluctuation Lz μ t (u t)))
      (fun t => Real.exp (μ * t) * N (nonZeroAxialR Lz (u t))) (Icc 0 T) := by
    intro t ht
    dsimp only
    unfold fluctuation
    rw [hsmul _ (projected_h1 hL (hu t ht)), abs_of_pos (Real.exp_pos _)]
  refine ContinuousOn.congr ?_ heq
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
  rw [Metric.continuousOn_iff]
  intro t0 ht0 ε hε
  obtain ⟨δ, hδ, hcont⟩ := hs.2.2.2.1 t0 ht0.1 (ht0.2.trans_lt hT) ε hε
  refine ⟨δ, hδ, fun t ht hdt => ?_⟩
  have hsub {f g : Space3 → Space3} (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
      InH1Pipe Lz (fun x => f x - g x) :=
    ⟨hf.1.sub hg.1, fun i => ⟨_, real_weak_sub (real_weak hf i) (real_weak hg i)⟩⟩
  have h1 := hu t ht
  have h2 := hu t0 ht0
  have hnz1 := projected_h1 hL h1
  have hnz2 := projected_h1 hL h2
  rw [Real.dist_eq]
  refine (hdist hnz1 hnz2).trans_lt ?_
  rw [normH1Pipe_congr_ae hL (hsub hnz1 hnz2) (nonZeroAxialR_sub hL h1.1 h2.1).symm]
  exact (nonZeroAxialR_normH1_le hL (hsub h1 h2)).trans_lt
    (hcont t ht.1 (ht.2.trans_lt hT) (by rwa [Real.dist_eq] at hdt))

/-- Continuity of `t ↦ normL2Pipe Lz (fluctuation Lz μ t (u t))` on `Icc 0 T`. -/
lemma fluctuation_normL2_continuousOn {F : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normL2Pipe Lz (fluctuation Lz μ t (u t))) (Icc 0 T) :=
  projected_norm_continuousOn hL hs hT (normL2Pipe Lz)
    (fun c _ _ => normL2Pipe_smul c _)
    (fun hf hg => (normL2Pipe_sub_le hf.1 hg.1).trans (normL2Pipe_le_normH1Pipe _))

lemma fluctuation_normGrad_continuousOn {F : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t))) (Icc 0 T) :=
  projected_norm_continuousOn hL hs hT (normGradL2Pipe Lz)
    (fun c _ hf => normGradL2Pipe_smul hL c hf)
    (fun hf hg => (normGradL2Pipe_sub_le hL hf hg).trans (normGradL2Pipe_le_normH1Pipe _))

/-- Continuity of `t ↦ normH1Pipe Lz (fluctuation Lz μ t (u t))` on `Icc 0 T`. -/
lemma fluctuation_normH1_continuousOn {F : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normH1Pipe Lz (fluctuation Lz μ t (u t))) (Icc 0 T) := by
  unfold normH1Pipe
  exact (((fluctuation_normL2_continuousOn hL hs hT).pow 2).add
    ((fluctuation_normGrad_continuousOn hL hs hT).pow 2)).sqrt

lemma fluctuation_zero_axial {Lz μ t : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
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

lemma gradWork_continuousOn {Lz Tmax : ℝ} {w : RealFlow}
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => w q.1 q.2) (closedTube Tmax)) :
    ContinuousOn (gradWork Lz Tmax w) (Ioo (0 : ℝ) Tmax) := by
  let D := fun i => alongWithin Tmax (axisDir i) (fun q => w q.1 q.2)
  have hD (i) : ContDiffOn ℝ ∞ (D i) (closedTube Tmax) := alongWithin_smooth hw _
  exact continuous_pipe_integral_time (g := fun q =>
    ∑ i : Fin 3, inner ℝ (alongWithin Tmax Tdirection (D i) q) (D i q))
    (continuousOn_finsetSum _ fun i _ =>
      (alongWithin_smooth (hD i) Tdirection).continuousOn.inner (hD i).continuousOn)

/-- `normH2Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t)` at `t ∈ Ioo 0 Tmax`. -/
lemma fluctuation_normH2_le {F : RealFlow} {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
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
lemma fluctuation_normH2_memLp {F : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ) (hs : GeneralOn F Lz ν u₀ Tmax u P)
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

/-- Multiplication by the horizontal coordinates defines a contraction on
the unit pipe, including at the axis. -/
lemma Wfield_bound {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    MemLp (WfieldR f) 2 (pipeMeasure Lz) ∧ normL2Pipe Lz (WfieldR f) ≤ normL2Pipe Lz f := by
  have hm_pair : AEStronglyMeasurable (fun x : Space3 => (x, f x)) (pipeMeasure Lz) :=
    measurable_id.aestronglyMeasurable.prodMk hf.aestronglyMeasurable
  have hm_W : Measurable (fun p : Space3 × Space3 => p.1 0 * p.2 0 + p.1 1 * p.2 1) := by fun_prop
  have hm : AEStronglyMeasurable (WfieldR f) (pipeMeasure Lz) :=
    (hm_W.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable
  have hl : ∀ᵐ x ∂pipeMeasure Lz, ‖WfieldR f x‖ ≤ ‖f x‖ := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hsq : x 0 ^ 2 + x 1 ^ 2 < 1 := hx.1
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [WfieldR, Real.norm_eq_abs, sq_abs]
    have hcs : (x 0 * f x 0 + x 1 * f x 1) ^ 2 ≤
        (x 0 ^ 2 + x 1 ^ 2) * (f x 0 ^ 2 + f x 1 ^ 2) := by
      nlinarith only [sq_nonneg (x 0 * f x 1 - x 1 * f x 0)]
    exact hcs.trans ((mul_le_of_le_one_left (by positivity) hsq.le).trans
      (le_add_of_nonneg_right (sq_nonneg _)))
  exact ⟨hf.mono hm hl, ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_ae hm hl)⟩

lemma fluctuation_W_memLp {F : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    MemLp (fun t => normL2Pipe Lz (WfieldR (fluctuation Lz μ t (u t)))) 2
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  apply memLp_of_continuous
  refine projected_norm_continuousOn hL hs hT (fun f => normL2Pipe Lz (WfieldR f)) ?_ ?_
  · intro c f _
    have he : WfieldR (fun x => c • f x) = fun x => c • WfieldR f x := by
      funext x
      simp [WfieldR]
      ring
    rw [he, normL2Pipe_smul]
  · intro f g hf hg
    refine (normL2Pipe_sub_le (Wfield_bound hf.1).1 (Wfield_bound hg.1).1).trans ?_
    have he : (fun x => WfieldR f x - WfieldR g x) = WfieldR (fun x => f x - g x) := by
      funext x
      simp [WfieldR]
      ring
    rw [he]
    exact (Wfield_bound (hf.1.sub hg.1)).2.trans (normL2Pipe_le_normH1Pipe _)

end AppendixUpper
end PipePoiseuille
