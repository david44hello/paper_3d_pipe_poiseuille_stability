-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenDefs
public import PipePoiseuille.Proofs.JointTotal

/-!
# Appendix E. Splitting off the linear flow of the initial data

Subtract the unforced flow before projecting the equation. The difference
has zero initial data and is driven by the original nonlinear convection.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace JointDifference

/-! ## Subtraction of weak derivatives -/

variable {Lz : ℝ} {f g w : Space3 → Space3}

private lemma h1_sub (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
    InH1Pipe Lz (f - g) :=
  ⟨hf.1.sub hg.1, fun i => ⟨_, real_weak_sub (real_weak hf i) (real_weak hg i)⟩⟩

private lemma h1_congr (hf : InH1Pipe Lz f) (he : f =ᵐ[pipeMeasure Lz] w) :
    InH1Pipe Lz w :=
  ⟨hf.1.ae_eq he, fun i => ⟨_, weak_congr (real_weak hf i) he (ae_of_all _ fun _ => rfl)⟩⟩

private lemma h2_sub (hL : 0 < Lz) (hf : InH2Pipe Lz f) (hg : InH2Pipe Lz g) :
    InH2Pipe Lz (f - g) :=
  ⟨h1_sub hf.1 hg.1, fun i => h1_congr (h1_sub (hf.2 i) (hg.2 i))
    (real_weakDerivPipe_eq_ae hL (real_weak_sub (real_weak hf.1 i) (real_weak hg.1 i))).symm⟩

private lemma h2_congr (hL : 0 < Lz) (hf : InH2Pipe Lz f) (he : f =ᵐ[pipeMeasure Lz] w) :
    InH2Pipe Lz w :=
  ⟨h1_congr hf.1 he, fun i => h1_congr (hf.2 i) (real_weakDerivPipe_eq_ae hL
    (weak_congr (real_weak hf.1 i) he (ae_of_all _ fun _ => rfl))).symm⟩

private lemma h3_sub (hL : 0 < Lz) (hf : InH3Pipe Lz f) (hg : InH3Pipe Lz g) :
    InH3Pipe Lz (f - g) :=
  ⟨h2_sub hL hf.1 hg.1, fun i => h2_congr hL (h2_sub hL (hf.2 i) (hg.2 i))
    (real_weakDerivPipe_eq_ae hL (real_weak_sub (real_weak hf.1.1 i) (real_weak hg.1.1 i))).symm⟩

private lemma h1_triangle (hL : 0 < Lz) (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
    normH1Pipe Lz (f - g) ≤ normH1Pipe Lz f + normH1Pipe Lz g := by
  let pair (u : Space3 → Space3) := mkSpace2 (normL2Pipe Lz u) (normGradL2Pipe Lz u)
  have hp (u : Space3 → Space3) : ‖pair u‖ = normH1Pipe Lz u := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hd := h1_sub hf hg
  have hb : ‖pair (f - g) - pair f‖ ≤ normH1Pipe Lz (fun x => (f - g) x - f x) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sqrt_le_sqrt (add_le_add
      (pow_le_pow_left₀ (abs_nonneg _) (normL2Pipe_sub_le hd.1 hf.1) 2)
      (pow_le_pow_left₀ (abs_nonneg _) (normGradL2Pipe_sub_le hL hd hf) 2))
  have h := (norm_sub_norm_le (pair (f - g)) (pair f)).trans hb
  have he : (fun x => (f - g) x - f x) = fun x => (-1 : ℝ) • g x := by
    funext x
    rw [Pi.sub_apply, neg_one_smul]
    abel
  rw [hp, hp, he, normH1Pipe_smul hL _ hg, abs_neg, abs_one, one_mul] at h
  exact sub_le_iff_le_add'.mp h

private lemma h1_sq (Lz : ℝ) (f : Space3 → Space3) :
    normH1Pipe Lz f ^ 2 = normL2Pipe Lz f ^ 2 +
      ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i f) ^ 2 := by
  unfold normH1Pipe normGradL2Pipe
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

-- Group the squared Hessian norm by the inner weak derivative.
private lemma h2_sq (Lz : ℝ) (f : Space3 → Space3) :
    normH2Pipe Lz f ^ 2 = normL2Pipe Lz f ^ 2 +
      ∑ i : Fin 3, normH1Pipe Lz (weakDerivPipe Lz i f) ^ 2 := by
  unfold normH2Pipe normHessL2Pipe
  rw [Real.sq_sqrt (by positivity)]
  simp_rw [h1_sq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_add_distrib, add_assoc, Finset.sum_comm]

private lemma h1_neg_deriv (hL : 0 < Lz) (hg : InH2Pipe Lz g) (i : Fin 3) :
    normH1Pipe Lz (weakDerivPipe Lz i (fun x => (-1 : ℝ) • g x)) =
      normH1Pipe Lz (weakDerivPipe Lz i g) := by
  have hi := hg.2 i
  have hn : InH1Pipe Lz (fun x => (-1 : ℝ) • weakDerivPipe Lz i g x) :=
    ⟨hi.1.const_smul (-1 : ℝ), fun j => ⟨_, hasWeakDerivPipe_smul (-1) (real_weak hi j)⟩⟩
  have hd := real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_smul (-1) (real_weak hg.1 i))
  rw [← normH1Pipe_congr_ae hL hn hd.symm, normH1Pipe_smul hL _ hi, abs_neg, abs_one, one_mul]

private lemma h2_triangle (hL : 0 < Lz) (hf : InH2Pipe Lz f) (hg : InH2Pipe Lz g) :
    normH2Pipe Lz (f - g) ≤ normH2Pipe Lz f + normH2Pipe Lz g := by
  have he : (fun x => (f - g) x - f x) = fun x => (-1 : ℝ) • g x := by
    funext x
    rw [Pi.sub_apply, neg_one_smul]
    abel
  have ht := normH2Pipe_le_add_sub hL (h2_sub hL hf hg) hf
  rw [he] at ht
  refine ht.trans (add_le_add le_rfl (le_of_sq_le_sq ?_ (normH2Pipe_nonneg Lz g)))
  rw [h2_sq, h2_sq, normL2Pipe_smul, abs_neg, abs_one, one_mul]
  simp_rw [h1_neg_deriv hL hg]
  exact le_rfl

/-! ## Boundary and divergence conditions, including the initial time -/

private lemma test_h1 (hL : 0 < Lz) (hf : IsSmoothPeriodicPipeTest Lz f) :
    InH1Pipe Lz f :=
  ⟨pipe_continuous_l2 hf.1.1.continuous Lz, fun i => ⟨partial3 i f,
    real_vector_classical hL hf.1.1.continuous.continuousOn
      (hf.1.1.differentiable (by simp)).differentiableOn
      (test_partial_continuous hf.1.1 i).continuousOn (fun _ _ => rfl) (fun x _ => hf.1.2 x)⟩⟩

private lemma test_sub (hf : IsSmoothPeriodicPipeTest Lz f) (hg : IsSmoothPeriodicPipeTest Lz g) :
    IsSmoothPeriodicPipeTest Lz (f - g) := by
  obtain ⟨⟨hf, hp⟩, a, ha, hfa⟩ := hf
  obtain ⟨⟨hg, hq⟩, b, hb, hgb⟩ := hg
  refine ⟨⟨hf.sub hg, fun x => ?_⟩, max a b, max_lt ha hb, fun x hx => ?_⟩
  · rw [Pi.sub_apply, Pi.sub_apply, hp, hq]
  · rw [Pi.sub_apply, hfa x (le_of_max_le_left hx), hgb x (le_of_max_le_right hx), sub_zero]

private lemma h1_sub_small {a b : Space3 → Space3} {ε : ℝ} (hL : 0 < Lz)
    (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) (ha : InH1Pipe Lz a) (hb : InH1Pipe Lz b)
    (hfa : normH1Pipe Lz (fun x => f x - a x) < ε / 2)
    (hgb : normH1Pipe Lz (fun x => g x - b x) < ε / 2) :
    normH1Pipe Lz (fun x => (f - g) x - (a - b) x) < ε := by
  have he : (fun x => (f - g) x - (a - b) x) = (f - a) - (g - b) := by
    funext x
    simp only [Pi.sub_apply]
    abel
  rw [he]
  exact (h1_triangle hL (h1_sub hf ha) (h1_sub hg hb)).trans_lt
    ((add_lt_add hfa hgb).trans_eq (add_halves ε))

private lemma sigma_sub (hL : 0 < Lz) (hf : InH10SigmaPipeR Lz f) (hg : InH10SigmaPipeR Lz g) :
    InH10SigmaPipeR Lz (f - g) := by
  refine ⟨⟨h1_sub hf.1.1 hg.1.1, ?_⟩, hf.2.1.sub hg.2.1, ?_⟩
  · intro ε hε
    obtain ⟨a, ha, hfa⟩ := hf.1.2 _ (half_pos hε)
    obtain ⟨b, hb, hgb⟩ := hg.1.2 _ (half_pos hε)
    exact ⟨a - b, test_sub ha hb, h1_sub_small hL hf.1.1 hg.1.1
      (test_h1 hL ha) (test_h1 hL hb) hfa hgb⟩
  · intro φ hφ
    have hc : Continuous (grad3R φ) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun i => test_partial_continuous hφ.1 i)
    have hm := pipe_continuous_l2 hc Lz
    simp only [Pi.sub_apply, inner_sub_left]
    erw [integral_sub (real_inner_integrable hf.2.1 hm) (real_inner_integrable hg.2.1 hm),
      hf.2.2 φ hφ, hg.2.2 φ hφ, sub_zero]

/-! ## Time measurability of the squared norm

Use the spatial derivatives within the closed pipe as jointly smooth
representatives. Their agreement with weak derivatives is only a.e. in space.
-/

variable {T : ℝ} {W : Field}

private lemma slice_deriv (hL : 0 < Lz) (hW : ContDiffOn ℝ ∞ W (closedTube T))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T)
    (hp : ∀ x ∈ PipeOpen, W (s, shiftZ Lz x) = W (s, x)) (i : Fin 3) :
    let D := alongWithin T (axisDir i) W
    HasWeakDerivPipe Lz i (timeSlice W s) (timeSlice D s) ∧
      ∀ x ∈ PipeOpen, D (s, shiftZ Lz x) = D (s, x) := by
  intro D
  have he (x) (hx : x ∈ PipeOpen) : partial3 i (timeSlice W s) x = D (s, x) := by
    have hm : (s, x) ∈ Tube T := ⟨hs, hx⟩
    exact (axis_slice (hW.mono (tube_sub_closedTube T)) hm i).trans (alongWithin_eq_along hm).symm
  constructor
  · have hc : ContDiffOn ℝ ∞ (timeSlice W s) closedPipe :=
      hW.comp (f := fun x => (s, x)) (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hs, hx⟩
    have hd : ContDiffOn ℝ ∞ (timeSlice D s) closedPipe :=
      (alongWithin_smooth hW (axisDir i)).comp (f := fun x => (s, x))
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hs, hx⟩
    exact real_vector_classical hL hc.continuousOn
      ((hc.mono open_sub_closed).differentiableOn (by simp)) hd.continuousOn he hp
  · intro x hx
    have hx' : shiftZ Lz x ∈ PipeOpen := hx
    have h := derivativeFieldClosed_periodic (f := timeSlice W s) hp x hx
    rw [derivativeFieldClosed_eq hx', derivativeFieldClosed_eq hx] at h
    rw [← he _ hx', ← he _ hx]
    exact congrArg (fun v : PiLp 2 (fun _ : Fin 3 => Space3) => v i) h

private lemma l2_meas (Lz : ℝ) (hW : ContDiffOn ℝ ∞ W (closedTube T)) :
    AEStronglyMeasurable (fun s => normL2Pipe Lz (timeSlice W s) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hm : AEStronglyMeasurable W ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) := by
    unfold pipeMeasure
    rw [Measure.prod_restrict]
    exact (hW.continuousOn.mono
      (Set.prod_mono Subset.rfl fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable
        (measurableSet_Ioo.prod (fund_measurable Lz))
  refine (hm.norm.pow 2).integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hc : ContinuousOn (timeSlice W s) closedPipe :=
    hW.continuousOn.comp (f := fun x => (s, x))
      (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hs, hx⟩
  exact (normL2Pipe_sq_eq_integral (Lz := Lz) (continuousOn_closedPipe_memLp hc)).symm

private lemma h1_meas (hL : 0 < Lz) (hW : ContDiffOn ℝ ∞ W (closedTube T))
    (hp : ∀ s ∈ Ioo (0 : ℝ) T, ∀ x ∈ PipeOpen, W (s, shiftZ Lz x) = W (s, x)) :
    AEStronglyMeasurable (fun s => normH1Pipe Lz (timeSlice W s) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  simp_rw [h1_sq]
  refine (l2_meas Lz hW).add (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_)
  refine (l2_meas Lz (alongWithin_smooth hW (axisDir i))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have he := real_weakDerivPipe_eq_ae hL (slice_deriv hL hW hs (hp s hs) i).1
  exact congrArg (· ^ 2) (normL2Pipe_congr_ae he).symm

private lemma h2_meas (hL : 0 < Lz) (hW : ContDiffOn ℝ ∞ W (closedTube T))
    (hp : ∀ s ∈ Ioo (0 : ℝ) T, IsAxialPeriodic Lz (timeSlice W s))
    (h2 : ∀ s ∈ Ioo (0 : ℝ) T, InH2Pipe Lz (timeSlice W s)) :
    AEStronglyMeasurable (fun s => normH2Pipe Lz (timeSlice W s) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  simp_rw [h2_sq]
  refine (l2_meas Lz hW).add (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_)
  have hd (s) (hs : s ∈ Ioo (0 : ℝ) T) := slice_deriv hL hW hs (fun x _ => hp s hs x) i
  refine (h1_meas hL (alongWithin_smooth hW (axisDir i)) (fun s hs => (hd s hs).2)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact congrArg (· ^ 2) (normH1Pipe_congr_ae hL ((h2 s hs).2 i)
    (real_weakDerivPipe_eq_ae hL (hd s hs).1)).symm

private lemma h2_integrable {u v : RealFlow} (hL : 0 < Lz)
    (hw : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => (u - v) p.1 p.2) (closedTube T))
    (hp : ∀ s ∈ Ioo (0 : ℝ) T, IsAxialPeriodic Lz ((u - v) s))
    (hu : ∀ s ∈ Ioo (0 : ℝ) T, InH2Pipe Lz (u s))
    (hv : ∀ s ∈ Ioo (0 : ℝ) T, InH2Pipe Lz (v s))
    (hi : IntegrableOn (fun s => normH2Pipe Lz (u s) ^ 2) (Ioo (0 : ℝ) T))
    (hj : IntegrableOn (fun s => normH2Pipe Lz (v s) ^ 2) (Ioo (0 : ℝ) T)) :
    IntegrableOn (fun s => normH2Pipe Lz ((u - v) s) ^ 2) (Ioo (0 : ℝ) T) := by
  have hm := h2_meas hL hw hp (fun s hs => h2_sub hL (hu s hs) (hv s hs))
  refine ((hi.add hj).const_mul (2 : ℝ)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (normH2Pipe_nonneg _ _) (h2_triangle hL (hu s hs) (hv s hs)) 2).trans ?_
  change _ ≤ 2 * (normH2Pipe Lz (u s) ^ 2 + normH2Pipe Lz (v s) ^ 2)
  linarith only [sq_nonneg (normH2Pipe Lz (u s) - normH2Pipe Lz (v s))]

/-! ## Classical derivatives in the open pipe -/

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

end JointDifference

open JointDifference in
/-- Subtracting the unforced linear solution with the same initial data gives
the zero-data response to the full flow's nonlinear forcing. -/
theorem joint_difference {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u v : RealFlow}
    {P Q : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hn : 0 < ν)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hv : DrivenOn 0 Lz ν u₀ Tmax v Q) :
    DrivenOn u Lz ν 0 Tmax (u - v) (P - Q) := by
  -- The physical statement assumes positive viscosity. Subtraction works for any ν.
  clear hn
  obtain ⟨hT, hu1, hu0, huc, hui, hur, huj, hue⟩ := hs
  obtain ⟨_, hv1, hv0, hvc, hvi, hvr, hvj, hve⟩ := hv
  have hw : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => (u - v) p.1 p.2) (closedTube Tmax) :=
    huj.1.sub hvj.1
  have hp (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) Tmax) : IsAxialPeriodic Lz ((u - v) s) :=
    sub_periodic (hur s hs.1 hs.2).2.1 (hvr s hs.1 hs.2).2.1
  refine ⟨hT, fun t h ht => sigma_sub hL (hu1 t h ht) (hv1 t h ht), ?_, ?_, ?_, ?_,
    ⟨hw, ?_⟩, ?_⟩
  · filter_upwards [hu0, hv0] with x hx hy
    simp only [Pi.sub_apply, Pi.zero_apply, hx, hy, sub_self]
  · intro s hs hs' ε hε
    obtain ⟨a, ha, hua⟩ := huc s hs hs' _ (half_pos hε)
    obtain ⟨b, hb, hvb⟩ := hvc s hs hs' _ (half_pos hε)
    refine ⟨min a b, lt_min ha hb, fun t ht ht' h => ?_⟩
    exact h1_sub_small hL (hu1 t ht ht').1.1 (hv1 t ht ht').1.1
      (hu1 s hs hs').1.1 (hv1 s hs hs').1.1
      (hua t ht ht' (lt_min_iff.mp h).1) (hvb t ht ht' (lt_min_iff.mp h).2)
  · intro T h₀ ht
    have hsub : Ioo (0 : ℝ) T ⊆ Ioo 0 Tmax := Ioo_subset_Ioo le_rfl ht.le
    exact h2_integrable hL (hw.mono (Set.prod_mono hsub Subset.rfl))
      (fun s h => hp s (hsub h)) (fun s h => (huj.2 s (hsub h)).1)
      (fun s h => (hvj.2 s (hsub h)).1) (hui T h₀ ht) (hvi T h₀ ht)
  · intro t ht ht'
    obtain ⟨hu, _, hP, hPp, hwu⟩ := hur t ht ht'
    obtain ⟨hv, _, hQ, hQp, hwv⟩ := hvr t ht ht'
    refine ⟨hu.sub hv, hp t ⟨ht, ht'⟩, hP.sub hQ, sub_periodic hPp hQp, fun x hx => ?_⟩
    simp only [Pi.sub_apply, hwu x hx, hwv x hx, sub_zero]
  · intro t ht
    obtain ⟨hu, hu3, hP⟩ := huj.2 t ht
    obtain ⟨hv, hv3, hQ⟩ := hvj.2 t ht
    exact ⟨h2_sub hL hu hv, h3_sub hL hu3 hv3, hP.sub hQ⟩
  · intro t ht ht' x hx
    obtain ⟨hu, _, hP, _, _⟩ := hur t ht ht'
    obtain ⟨hv, _, hQ, _, _⟩ := hvr t ht ht'
    obtain ⟨heu, hdu⟩ := hue t ht ht' x hx
    obtain ⟨hev, hdv⟩ := hve t ht ht' x hx
    constructor
    · have hz : advect3R ((0 : RealFlow) t) ((0 : RealFlow) t) x = 0 := by simp [advect3R]
      rw [hz, neg_zero] at hev
      rw [sub_time huj.1 hvj.1 ⟨ht, ht'⟩ hx]
      simp only [Pi.sub_apply, pipeLift_neg, sub_lap hu hv hx, sub_partial hu hv hx,
        sub_grad hP hQ hx, map_sub, smul_sub]
      rw [pipeLift_neg] at heu hev
      have he := congrArg₂ (· - ·) heu hev
      rw [sub_zero] at he
      exact Eq.trans (by abel) he
    · rw [Pi.sub_apply, sub_div hu hv hx, hdu, hdv, sub_zero]

end PipePoiseuille
