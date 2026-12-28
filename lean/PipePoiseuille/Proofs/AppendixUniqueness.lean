-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PipeSobolevLinf
public import PipePoiseuille.Proofs.LowProductsBuild
public import PipePoiseuille.Proofs.ShearFlux

/-!
# Appendix E. Energy of the difference of two strong solutions

On the open time interval the space-time fields are smooth up to the wall.
Differentiate the kinetic energy there and use the pipe Green formulas.
The advecting field in the mixed term is the difference itself, so the
derivative can be transferred off the first solution.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace AppendixUniqueness

variable {Lz T ν t : ℝ} {f g : Space3 → Space3}

/-! ## Differentiation on the closed spatial cylinder

The compact domination argument is the one used for time derivatives in
`HighTimeDeriv`, applied here to an arbitrary smooth field.
-/

private lemma pipe_memLp_closed {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : ContinuousOn f closedPipe) :
    MemLp f 2 (pipeMeasure Lz) :=
  (memLp_two_iff_integrable_sq_norm
    ((hf.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
    (continuous_pipe_integrable (hf.norm.pow 2))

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

private lemma smooth_slice {w : RealFlow}
    (hw : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube T))
    (ht : t ∈ Ioo 0 T) : ContDiffOn ℝ ∞ (w t) closedPipe :=
  hw.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)

private lemma energy_rate {w : RealFlow}
    (hw : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube T))
    (ht : t ∈ Ioo 0 T) :
    let D := fun x => inner ℝ (deriv (fun s => w s x) t) (w t x)
    Integrable D (pipeMeasure Lz) ∧
      HasDerivAt (fun s => normL2Pipe Lz (w s) ^ 2)
        (2 * ∫ x, D x ∂pipeMeasure Lz) t := by
  intro D
  let U : Field := fun p => w p.1 p.2
  let F := fun p => inner ℝ (U p) (U p)
  have hF : ContDiffOn ℝ ∞ F (closedTube T) := hw.inner ℝ hw
  have hD : ContinuousOn D closedPipe := by
    have hc : ContinuousOn (fun x => alongWithin T Tdirection U (t,x)) closedPipe :=
      (alongWithin_smooth hw Tdirection).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)
    refine (hc.inner (𝕜 := ℝ) (smooth_slice hw ht).continuousOn).congr ?_
    intro x hx
    exact congrArg (fun y => inner ℝ y (w t x)) (closedTube_hasDerivAt_time hw ht hx).deriv
  refine ⟨continuous_pipe_integrable hD, ?_⟩
  have he : (fun s => normL2Pipe Lz (w s) ^ 2) =ᶠ[𝓝 t]
      (fun s => ∫ x in PipeFund Lz, F (s,x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [normL2Pipe_sq_eq_integral (pipe_memLp_closed (smooth_slice hw hs).continuousOn)]
    simp only [F, U, real_inner_self_eq_norm_sq, pipeMeasure]
  refine ((hasDerivAt_pipe_integral (Lz := Lz) hF ht).congr_of_eventuallyEq he).congr_deriv ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (fund_measurable Lz) fun x hx => ?_
  have h := (closedTube_hasDerivAt_time hw ht (open_sub_closed hx.1)).differentiableAt.hasDerivAt
  refine (closedTube_hasDerivAt_time hF ht (open_sub_closed hx.1)).unique ?_
  refine (h.inner ℝ h).congr_deriv ?_
  change inner ℝ (w t x) (deriv (fun s => w s x) t) + D x = 2 * D x
  rw [real_inner_comm, two_mul]

/-! ## Linear differential operators on differences, as in `JointDifference` -/

variable {x : Space3}

private lemma sub_partial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Space3 → F} (ha : ContDiffOn ℝ ∞ a PipeOpen) (hb : ContDiffOn ℝ ∞ b PipeOpen)
    (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i (a - b) x = partial3 i a x - partial3 i b x := by
  have h := pipeOpen_isOpen.mem_nhds hx
  unfold partial3
  rw [fderiv_sub ((ha.contDiffAt h).differentiableAt (by simp))
    ((hb.contDiffAt h).differentiableAt (by simp))]
  rfl

private lemma sub_lap (hf : ContDiffOn ℝ ∞ f PipeOpen) (hg : ContDiffOn ℝ ∞ g PipeOpen)
    (hx : x ∈ PipeOpen) : lap3R (f - g) x = lap3R f x - lap3R g x := by
  have hl {a : Space3 → Space3} (ha : ContDiffOn ℝ ∞ a PipeOpen) :
      lap3R a x = ∑ i, partial3 i (partial3 i a) x :=
    lap_vector (ha.differentiableOn (by simp))
      (fun i => (partial3_smooth ha i).differentiableOn (by simp)) hx
  have hd : ContDiffOn ℝ ∞ (f - g) PipeOpen := hf.sub hg
  rw [hl hd, hl hf, hl hg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : partial3 i (f - g) =ᶠ[𝓝 x] partial3 i f - partial3 i g := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using sub_partial hf hg hy i
  exact (congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (he.fderiv_eq (𝕜 := ℝ))).trans
    (sub_partial (partial3_smooth hf i) (partial3_smooth hg i) hx i)

private lemma sub_div (hf : ContDiffOn ℝ ∞ f PipeOpen) (hg : ContDiffOn ℝ ∞ g PipeOpen)
    (hx : x ∈ PipeOpen) : div3R (f - g) x = div3R f x - div3R g x := by
  have h := pipeOpen_isOpen.mem_nhds hx
  have hd := (hf.contDiffAt h).differentiableAt (by simp)
  have he := (hg.contDiffAt h).differentiableAt (by simp)
  rw [div_as_sum (hd.sub he), div_as_sum hd, div_as_sum he, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_partial hf hg hx]
  rfl

private lemma sub_grad {p q : Space3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p PipeOpen) (hq : ContDiffOn ℝ ∞ q PipeOpen)
    (hx : x ∈ PipeOpen) : grad3R (p - q) x = grad3R p x - grad3R q x := by
  ext i
  exact sub_partial hp hq hx i

private lemma sub_time {u v : RealFlow} {t : ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube T))
    (hv : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => v p.1 p.2) (closedTube T))
    (ht : t ∈ Ioo (0 : ℝ) T) (hx : x ∈ PipeOpen) :
    deriv (fun s => (u - v) s x) t = deriv (fun s => u s x) t - deriv (fun s => v s x) t := by
  have hm : (t, x) ∈ Tube T := ⟨ht, hx⟩
  have hdu := (tube_rate (hu.mono (tube_sub_closedTube T)) hm).differentiableAt
  have hdv := (tube_rate (hv.mono (tube_sub_closedTube T)) hm).differentiableAt
  exact (hdu.hasDerivAt.sub hdv.hasDerivAt).deriv

private lemma sub_periodic {F : Type} [Sub F] {a b : Space3 → F}
    (ha : IsAxialPeriodic Lz a) (hb : IsAxialPeriodic Lz b) : IsAxialPeriodic Lz (a - b) := by
  intro y
  rw [Pi.sub_apply, Pi.sub_apply, ha, hb]

/-! ## Vanishing work of fluxes

Keep integrability with each cancellation to allow adding the identities
before splitting any integrals.
-/

private def ZeroWork (Lz : ℝ) (a : Space3 → ℝ) : Prop :=
  Integrable a (pipeMeasure Lz) ∧ (∫ x, a x ∂pipeMeasure Lz) = 0

private lemma ZeroWork.add {a b : Space3 → ℝ} (ha : ZeroWork Lz a) (hb : ZeroWork Lz b) :
    ZeroWork Lz (fun x => a x + b x) := by
  refine ⟨ha.1.add hb.1, ?_⟩
  rw [integral_add ha.1 hb.1, ha.2, hb.2, add_zero]

private lemma ZeroWork.scale {a : Space3 → ℝ} (ha : ZeroWork Lz a) (c : ℝ) :
    ZeroWork Lz (fun x => c * a x) := by
  refine ⟨ha.1.const_mul c, ?_⟩
  rw [integral_const_mul, ha.2, mul_zero]

-- The fluxes below adapt the transport calculations in `HighTimeDeriv`.
private lemma poiseuille_transport_work_zero {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hp : IsAxialPeriodic Lz v)
    (hw : ∀ x, radSq3 x = 1 → v x = 0) :
    ZeroWork Lz (fun x => inner ℝ (poiseuilleV x • partial3 2 v x) (v x)) := by
  let f : Fin 3 → Space3 → ℝ := fun i x =>
    if i = 2 then (1 / 2 : ℝ) * poiseuilleV x * inner ℝ (v x) (v x) else 0
  have hV_sm := base_smooth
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
        simp [base_partial, coordH]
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
  exact hres

private lemma advect_skew_symm {Lz : ℝ} (hL : 0 < Lz) {a b c : Space3 → Space3}
    (ha : ContDiffOn ℝ ∞ a closedPipe) (hap : IsAxialPeriodic Lz a)
    (haw : ∀ x, radSq3 x = 1 → a x = 0) (hadiv : ∀ x ∈ PipeOpen, div3R a x = 0)
    (hb : ContDiffOn ℝ ∞ b closedPipe) (hbp : IsAxialPeriodic Lz b)
    (hc : ContDiffOn ℝ ∞ c closedPipe) (hcp : IsAxialPeriodic Lz c) :
    ZeroWork Lz (fun x => inner ℝ (advect3R a b x) (c x) + inner ℝ (advect3R a c x) (b x)) := by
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
  exact hres

/-! ## The difference equation and its work -/

private lemma advect_sub (hf : ContDiffOn ℝ ∞ f PipeOpen)
    (hg : ContDiffOn ℝ ∞ g PipeOpen) (hx : x ∈ PipeOpen) :
    advect3R f f x - advect3R g g x =
      advect3R (f - g) f x + advect3R g (f - g) x := by
  unfold advect3R
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_partial hf hg hx]
  change _ = (f x i - g x i) • partial3 i f x + _
  rw [sub_smul, smul_sub]
  abel

variable {u₀ : Space3 → Space3} {u v : RealFlow} {P Q : ℝ → Space3 → ℝ}

private lemma difference_eq (hu : IsStrongPertNSSolOn Lz ν u₀ T u P)
    (hv : IsStrongPertNSSolOn Lz ν u₀ T v Q) (ht : t ∈ Ioo 0 T) (hx : x ∈ PipeOpen) :
    let w := u - v
    deriv (fun s => w s x) t - ν • lap3R (w t) x +
      poiseuilleV x • partial3 2 (w t) x + (-2 : ℝ) • pipeLift x (w t x) +
      grad3R (P t - Q t) x =
        -(advect3R (w t) (u t) x + advect3R (v t) (w t) x) := by
  obtain ⟨_, _, _, _, _, hur, huj, hue⟩ := hu
  obtain ⟨_, _, _, _, _, hvr, hvj, hve⟩ := hv
  obtain ⟨hU, _, hP, _, _⟩ := hur t ht.1 ht.2
  obtain ⟨hV, _, hQ, _, _⟩ := hvr t ht.1 ht.2
  have heu := (hue t ht.1 ht.2 x hx).1
  have hev := (hve t ht.1 ht.2 x hx).1
  rw [pipeLift_neg] at heu hev
  dsimp only
  rw [sub_time huj.1 hvj.1 ht hx, Pi.sub_apply, ← advect_sub hU hV hx]
  simp only [Pi.sub_apply, sub_lap hU hV hx, sub_partial hU hV hx, sub_grad hP hQ hx,
    map_sub, smul_sub]
  exact Eq.trans (by abel) ((congrArg₂ (· - ·) heu hev).trans (by abel))

/-- Taking the inner product of the difference equation with the difference
leaves the lift and the transported difference against the first flow. -/
private lemma pointwise_work {w a b d p : Space3} {z l : Space3} {V G : ℝ}
    (he : d - ν • l + V • z + (-2 : ℝ) • pipeLift x w + p = -(a + b)) (c : ℝ) :
    inner ℝ d w + ν * G +
      (-ν * (G + inner ℝ l w) + inner ℝ (V • z) w + inner ℝ p w +
        (1 / 2) * (inner ℝ b w + inner ℝ b w) + (inner ℝ a w + c)) =
      2 * inner ℝ (pipeLift x w) w + c := by
  have h := congrArg (fun y => inner ℝ y w) he
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_neg_left] at h ⊢
  linarith only [h]

/-- The horizontal and axial squares together control the lift with coefficient one. -/
private lemma lift_bound (hx : x ∈ PipeOpen) (w : Space3) :
    2 * inner ℝ (pipeLift x w) w ≤ ‖w‖ ^ 2 := by
  have hr : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := le_of_lt hx
  have hs := mul_le_mul_of_nonneg_right hr (sq_nonneg (w 2))
  change 2 * inner ℝ (mkSpace3 0 0 (x 0 * w 0 + x 1 * w 1)) w ≤ _
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [mkSpace3, Real.norm_eq_abs]
  nlinarith only [hs, sq_nonneg (w 0 - x 0 * w 2), sq_nonneg (w 1 - x 1 * w 2)]

private lemma work_bound (hL : 0 < Lz) (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : IsAxialPeriodic Lz f) (hx : x ∈ PipeFund Lz) (w : Space3 → Space3) :
    2 * inner ℝ (pipeLift x (w x)) (w x) + inner ℝ (advect3R w w x) (f x) ≤
      ‖w x‖ ^ 2 + ‖w x‖ * ‖derivativeField w x‖ * (sobolevLinfConst Lz * normH2Pipe Lz f) :=
  add_le_add (lift_bound hx.1 _) ((real_inner_le_norm _ _).trans
    (mul_le_mul (advect_le w w x) (sobolev_Linf_of_H2_closed hL hf (fun y _ => hp y) hx)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

/-! ## Spatial integration -/

private lemma integrate_work {w : RealFlow} {R Z : Space3 → ℝ}
    (hw : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube T))
    (ht : t ∈ Ioo 0 T) (hp : IsAxialPeriodic Lz (w t)) (hL : 0 < Lz)
    (hZ : ZeroWork Lz Z)
    (he : ∀ x ∈ PipeOpen, inner ℝ (deriv (fun s => w s x) t) (w t x) +
      ν * ‖gradArray (w t) x‖ ^ 2 + Z x = R x) :
    let E := fun s => normL2Pipe Lz (w s) ^ 2
    DifferentiableAt ℝ E t ∧ Integrable R (pipeMeasure Lz) ∧
      (1 / 2) * deriv E t + ν * normGradL2Pipe Lz (w t) ^ 2 =
        ∫ x, R x ∂pipeMeasure Lz := by
  intro E
  obtain ⟨hD, hd⟩ := energy_rate (Lz := Lz) hw ht
  obtain ⟨hm, hnorm, _⟩ := derivativeField_norms hL (smooth_slice hw ht) (fun x _ => hp x)
  have hG := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hR : (fun x => inner ℝ (deriv (fun s => w s x) t) (w t x) +
      ν * ‖derivativeField (w t) x‖ ^ 2 + Z x) =ᵐ[pipeMeasure Lz] R := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using he x hx.1
  have hi : Integrable (fun x => inner ℝ (deriv (fun s => w s x) t) (w t x) +
      ν * ‖derivativeField (w t) x‖ ^ 2) (pipeMeasure Lz) := hD.add (hG.const_mul ν)
  refine ⟨hd.differentiableAt, (hi.add hZ.1).congr hR, ?_⟩
  unfold E
  rw [hd.deriv, ← integral_congr_ae hR, integral_add hi hZ.1, hZ.2, add_zero,
    integral_add hD (hG.const_mul ν), integral_const_mul, ← normL2Pipe_sq_eq_integral hm, hnorm]
  ring

private lemma integrated_bound (hL : 0 < Lz) (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : IsAxialPeriodic Lz f) (hg : ContDiffOn ℝ ∞ g closedPipe)
    (hgp : IsAxialPeriodic Lz g)
    (hi : Integrable (fun x => 2 * inner ℝ (pipeLift x (g x)) (g x) +
      inner ℝ (advect3R g g x) (f x)) (pipeMeasure Lz)) :
    (∫ x, 2 * inner ℝ (pipeLift x (g x)) (g x) + inner ℝ (advect3R g g x) (f x)
        ∂pipeMeasure Lz) ≤
      normL2Pipe Lz g ^ 2 + Real.sqrt (normL2Pipe Lz g ^ 2) * normGradL2Pipe Lz g *
        (sobolevLinfConst Lz * normH2Pipe Lz f) := by
  let F := sobolevLinfConst Lz * normH2Pipe Lz f
  have hF : 0 ≤ F := mul_nonneg (sobolevLinfConst_pos Lz).le (Real.sqrt_nonneg _)
  have hm : MemLp g 2 (pipeMeasure Lz) := pipe_memLp_closed hg.continuousOn
  obtain ⟨hd, hnorm, _⟩ := derivativeField_norms hL hg (fun x _ => hgp x)
  have hE := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hG := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hprod : Integrable (fun x => ‖g x‖ * ‖derivativeField g x‖) (pipeMeasure Lz) :=
    hm.norm.integrable_mul hd.norm
  have hcs := integral_sqrt_mul_le hE hG (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ => sq_nonneg _)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hcs
  rw [← normL2Pipe_sq_eq_integral hm, ← normL2Pipe_sq_eq_integral hd, hnorm,
    Real.sqrt_sq (show 0 ≤ normGradL2Pipe Lz g from Real.sqrt_nonneg _)] at hcs
  refine (integral_mono_ae hi (hE.add (hprod.mul_const F)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using work_bound hL hf hp hx g
  · simp only [Pi.add_apply]
    rw [integral_add hE (hprod.mul_const F), integral_mul_const, ← normL2Pipe_sq_eq_integral hm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcs hF)

end AppendixUniqueness

open AppendixUniqueness

variable {Lz ν Tmax t : ℝ} {u₀ : Space3 → Space3} {u v : RealFlow} {P Q : ℝ → Space3 → ℝ}

/-- Smooth difference energy identity on the open time interval. The pressure,
base transport and transport by the second solution have zero work. -/
theorem appendix_uniqueness_energy_identity (hL : 0 < Lz)
    (hu : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hv : IsStrongPertNSSolOn Lz ν u₀ Tmax v Q) (ht : t ∈ Ioo 0 Tmax) :
    let w := fun s => u s - v s
    let E := fun s => normL2Pipe Lz (w s) ^ 2
    let R := fun x => 2 * inner ℝ (pipeLift x (w t x)) (w t x) +
      inner ℝ (advect3R (w t) (w t) x) (u t x)
    DifferentiableAt ℝ E t ∧ Integrable R (pipeMeasure Lz) ∧
      (1 / 2) * deriv E t + ν * normGradL2Pipe Lz (w t) ^ 2 =
        ∫ x, R x ∂pipeMeasure Lz := by
  intro w E R
  have he (x) (hx : x ∈ PipeOpen) := difference_eq hu hv ht hx
  obtain ⟨_, _, _, _, _, hur, huj, hue⟩ := hu
  obtain ⟨_, _, _, _, _, hvr, hvj, hve⟩ := hv
  obtain ⟨hU, hup, _, hPp, huw⟩ := hur t ht.1 ht.2
  obtain ⟨hV, hvp, _, hQp, hvw⟩ := hvr t ht.1 ht.2
  have hw : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    huj.1.sub hvj.1
  have hws := smooth_slice hw ht
  have hwp : IsAxialPeriodic Lz (w t) := sub_periodic hup hvp
  have hww (x) (hx : radSq3 x = 1) : w t x = 0 := by
    simp only [w, Pi.sub_apply, huw x hx, hvw x hx, sub_zero]
  have hvd (x) (hx : x ∈ PipeOpen) : div3R (v t) x = 0 := (hve t ht.1 ht.2 x hx).2
  have hwd (x) (hx : x ∈ PipeOpen) : div3R (w t) x = 0 := by
    rw [show w t = u t - v t from rfl, sub_div hU hV hx,
      (hue t ht.1 ht.2 x hx).2, hvd x hx, sub_zero]
  have hlap : ZeroWork Lz (fun x => ‖gradArray (w t) x‖ ^ 2 +
      inner ℝ (lap3R (w t) x) (w t x)) := lap_work_zero hL hws hwp hww
  have hbase := poiseuille_transport_work_zero hL hws hwp hww
  have hpress : ZeroWork Lz (fun x => inner ℝ (grad3R (P t - Q t) x) (w t x)) :=
    pressure_work_zero hL hws hwp hww hwd
      ((huj.2 t ht).2.2.sub (hvj.2 t ht).2.2) (fun x _ => sub_periodic hPp hQp x)
  have htr := advect_skew_symm hL (smooth_slice hvj.1 ht) hvp hvw hvd hws hwp hws hwp
  have hmix := advect_skew_symm hL hws hwp hww hwd (smooth_slice huj.1 ht) hup hws hwp
  have hZ := ((((hlap.scale (-ν)).add hbase).add hpress).add (htr.scale (1 / 2))).add hmix
  refine integrate_work hw ht hwp hL hZ ?_
  intro x hx
  exact pointwise_work (G := ‖gradArray (w t) x‖ ^ 2) (he x hx)
    (inner ℝ (advect3R (w t) (w t) x) (u t x))

/-- Appendix E, uniqueness estimate before Young's inequality. Only the first
solution enters the coefficient of the nonlinear term. -/
theorem appendix_uniqueness_energy (hL : 0 < Lz) (hn : 0 < ν)
    (hu : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hv : IsStrongPertNSSolOn Lz ν u₀ Tmax v Q) (ht : t ∈ Ioo 0 Tmax) :
    let w := fun s => u s - v s
    let E := fun s => normL2Pipe Lz (w s) ^ 2
    let G := fun s => normGradL2Pipe Lz (w s)
    let F := fun s => sobolevLinfConst Lz * normH2Pipe Lz (u s)
    DifferentiableAt ℝ E t ∧
      (1 / 2) * deriv E t + ν * G t ^ 2 ≤ E t + Real.sqrt (E t) * G t * F t := by
  -- Positivity is needed at the subsequent Young inequality step.
  clear hn
  intro w E G F
  obtain ⟨hd, hi, he⟩ := appendix_uniqueness_energy_identity hL hu hv ht
  have hU := smooth_slice (w := u) hu.2.2.2.2.2.2.1.1 ht
  have hV := smooth_slice (w := v) hv.2.2.2.2.2.2.1.1 ht
  have hp := (hu.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have hq := (hv.2.2.2.2.2.1 t ht.1 ht.2).2.1
  exact ⟨hd, he.trans_le (integrated_bound hL hU hp (hU.sub hV) (sub_periodic hp hq) hi)⟩

end PipePoiseuille
