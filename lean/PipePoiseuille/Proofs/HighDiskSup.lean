-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskAnalysis
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A pointwise bound on the disk

Average the second-order Taylor formula along the segments from a fixed
point to the rest of the disk. The weight in the integral remainder
cancels the two-dimensional Jacobian after squaring.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal

namespace HighDiskSup

private lemma disk_ball : Disk = Metric.ball (0 : Space2) 1 := by
  ext z
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg z),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Disk, Real.norm_eq_abs]

private lemma closed_ball : ClosedDisk = Metric.closedBall (0 : Space2) 1 := by
  ext z
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg z),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [ClosedDisk, Real.norm_eq_abs]

private lemma seg {x y : Space2} (hx : x ∈ Disk) (hy : y ∈ Disk)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (y - x) ∈ Disk := by
  rw [disk_ball] at hx hy ⊢
  rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
  exact convex_ball _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

private lemma seg_closed {x y : Space2} (hx : x ∈ ClosedDisk) (hy : y ∈ ClosedDisk)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (y - x) ∈ ClosedDisk := by
  rw [closed_ball] at hx hy ⊢
  rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
  exact convex_closedBall _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f : Space2 → F}

/-- Use the derivative within the closed disk for continuity at the wall. -/
private def D (i : Fin 2) (f : Space2 → F) (y : Space2) : F :=
  fderivWithin ℝ f ClosedDisk y (basis2 i)

private lemma smooth_D (hf : ContDiffOn ℝ ∞ f ClosedDisk) (i : Fin 2) :
    ContDiffOn ℝ ∞ (D i f) ClosedDisk :=
  (hf.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

private lemma D_eq (i : Fin 2) {y : Space2} (hy : y ∈ Disk) :
    D i f y = partial2 i f y := by
  unfold D partial2
  rw [fderivWithin_of_mem_nhds (mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed)]

private lemma D_weak [CompleteSpace F] [FiniteDimensional ℝ F]
    (hf : ContDiffOn ℝ ∞ f ClosedDisk) {g : Space2 → F} (he : f =ᵐ[diskMeasure] g)
    (i : Fin 2) : D i f =ᵐ[diskMeasure] weakDerivDisk i g := by
  have hw := disk_classical_weakDeriv hf i
  have hg : HasWeakDerivDisk i g (partial2 i f) := by
    refine ⟨hw.1.ae_eq he, hw.2.1, fun ψ hψ => ?_⟩
    have h : (∫ y in Disk, partial2 i ψ y • g y) = ∫ y in Disk, partial2 i ψ y • f y :=
      integral_congr_ae (he.mono fun y hy => by dsimp only; rw [hy])
    rw [h]
    exact hw.2.2 ψ hψ
  have hs : HasWeakDerivDisk i g (weakDerivDisk i g) := by
    rw [weakDerivDisk, dite_eq_left ⟨_, hg⟩]
    exact (⟨_, hg⟩ : ∃ v, HasWeakDerivDisk i g v).choose_spec
  refine EventuallyEq.trans ?_ (disk_weak_unique hg hs)
  filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using D_eq i hy

private lemma area : 1 ≤ volume.real Disk := by
  rw [Measure.real, disk_ball, EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
  linarith [Real.one_le_pi_div_two]

private lemma average (hf : ContinuousOn f ClosedDisk) :
    (∫ y in Disk, ‖f y‖) ≤ volume.real Disk * normL2Disk f := by
  have hcs := integral_sqrt_mul_le (μ := diskMeasure) (integrable_const (1 : ℝ))
    (continuous_disk_integrable (hf.norm.pow 2))
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => sq_nonneg _)
  simp only [Real.sqrt_one, one_mul, Pi.pow_apply, Real.sqrt_sq (norm_nonneg _)] at hcs
  refine hcs.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) measureReal_nonneg)
  · rw [integral_const, smul_eq_mul, mul_one, Measure.real, diskMeasure,
      Measure.restrict_apply_univ]
    exact Real.sqrt_le_self_iff.mpr (.inr area)
  · change Real.sqrt (∫ y in Disk, ‖f y‖ ^ 2) ≤ _
    rw [← normL2Disk_sq_eq_integral (disk_memLp_two hf),
      Real.sqrt_sq (show 0 ≤ normL2Disk f from ENNReal.toReal_nonneg)]

/-- The squared weight is exactly the determinant of the contraction. -/
private lemma slice (hf : ContinuousOn f ClosedDisk) {x : Space2} (hx : x ∈ Disk)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ y in Disk, t * ‖f (x + t • (y - x))‖) ≤ volume.real Disk * normL2Disk f := by
  let φ : Space2 → Space2 := fun y => x + t • (y - x)
  let L := t • ContinuousLinearMap.id ℝ Space2
  have hd (y : Space2) (_ : y ∈ Disk) : HasFDerivWithinAt φ L Disk y :=
    ((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul t).const_add x).hasFDerivWithinAt
  have hinj : InjOn φ Disk := by
    intro a _ b _ he
    have h : a - x = b - x := smul_right_injective Space2 ht.1.ne' (add_left_cancel he)
    simpa using congrArg (· + x) h
  have hdet : |L.det| = t ^ 2 := by
    change |LinearMap.det (t • (LinearMap.id : Space2 →ₗ[ℝ] Space2))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one,
      abs_of_nonneg (sq_nonneg _)]
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    disk_isOpen.measurableSet (f' := fun _ => L) hd hinj (fun z => ‖f z‖ ^ 2)
  have hsub : φ '' Disk ⊆ Disk := by
    rintro _ ⟨y, hy, rfl⟩
    exact seg hx hy (Ioo_subset_Icc_self ht)
  have hq : ContinuousOn (fun y => t • f (φ y)) ClosedDisk :=
    (hf.comp (by unfold φ; fun_prop : Continuous φ).continuousOn fun _ hy =>
      seg_closed (disk_sub_closed hx) hy (Ioo_subset_Icc_self ht)).const_smul t
  have hle : normL2Disk (fun y => t • f (φ y)) ≤ normL2Disk f := by
    apply le_of_sq_le_sq _ (show 0 ≤ normL2Disk f from ENNReal.toReal_nonneg)
    rw [normL2Disk_sq_eq_integral (disk_memLp_two hq),
      normL2Disk_sq_eq_integral (disk_memLp_two hf)]
    simp_rw [norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow]
    simp only [hdet, smul_eq_mul] at hcov
    rw [← hcov]
    exact setIntegral_mono_set (continuous_disk_integrable (hf.norm.pow 2))
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hsub)
  have h := (average hq).trans (mul_le_mul_of_nonneg_left hle measureReal_nonneg)
  simpa only [norm_smul, Real.norm_of_nonneg ht.1.le, φ] using h

private def remainder (x : Space2) (f : Space2 → F) (y : Space2) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, t * ‖f (x + t • (y - x))‖

private lemma remainder_average (hf : ContinuousOn f ClosedDisk) {x : Space2} (hx : x ∈ Disk) :
    Integrable (remainder x f) diskMeasure ∧
    (∫ y in Disk, remainder x f y) ≤ volume.real Disk * normL2Disk f := by
  let g := fun p : ℝ × Space2 => p.1 * ‖f (x + p.1 • (p.2 - x))‖
  have hc : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ ClosedDisk) := by
    refine continuousOn_fst.mul (hf.comp ?_ ?_).norm
    · exact (by fun_prop : Continuous fun p : ℝ × Space2 => x + p.1 • (p.2 - x)).continuousOn
    · exact fun _ hp => seg_closed (disk_sub_closed hx) hp.2 hp.1
  have hi : Integrable g ((volume.restrict (Ioo (0 : ℝ) 1)).prod diskMeasure) := by
    rw [diskMeasure, Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)
  refine ⟨hi.integral_prod_right, ?_⟩
  have hswap : (∫ y in Disk, ∫ t in Ioo (0 : ℝ) 1, g (t, y)) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ y in Disk, g (t, y) :=
    (integral_prod_symm g hi).symm.trans (integral_prod g hi)
  refine hswap.le.trans ?_
  calc
    _ ≤ ∫ _t in Ioo (0 : ℝ) 1, volume.real Disk * normL2Disk f := by
      refine integral_mono_ae hi.integral_prod_left (integrableOn_const (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using slice hf hx ht
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul]

private lemma along (hf : ContDiffOn ℝ ∞ f ClosedDisk) (x v : Space2) {t : ℝ}
    (ht : x + t • v ∈ Disk) :
    HasDerivAt (fun s : ℝ => f (x + s • v))
      (∑ i : Fin 2, v i • D i f (x + t • v)) t := by
  have hγ : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hd := ((hf.mono disk_sub_closed).contDiffAt
    (disk_isOpen.mem_nhds ht)).differentiableAt (by simp)
  refine (hd.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
  have hv : v = ∑ i : Fin 2, v i • basis2 i := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_two, basis2]
  refine (congrArg (fderiv ℝ f (x + t • v)) hv).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, D_eq i ht]; rfl

private lemma dir_bound (v : Space2) (hv : ∀ i, |v i| ≤ 2) (u : Fin 2 → F) :
    ‖∑ i : Fin 2, v i • u i‖ ≤ 2 * ∑ i : Fin 2, ‖u i‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)

/-- Integrate the derivative of `t • h' t - h t` for the restriction of
`f` to the segment. Both endpoints are in the open disk. -/
private lemma taylor [CompleteSpace F] (hf : ContDiffOn ℝ ∞ f ClosedDisk)
    {x y : Space2} (hx : x ∈ Disk) (hy : y ∈ Disk) :
    ‖f x‖ ≤ ‖f y‖ + 2 * (∑ j : Fin 2, ‖D j f y‖) +
      4 * ∑ j : Fin 2, ∑ i : Fin 2, remainder x (D i (D j f)) y := by
  let v := y - x
  have hv (i : Fin 2) : |v i| ≤ 2 := by
    have hnorm (z : Space2) (hz : z ∈ Disk) : ‖z‖ < 1 := by
      rwa [disk_ball, Metric.mem_ball, dist_zero_right] at hz
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v i).trans ((norm_sub_le y x).trans
      (by linarith [hnorm x hx, hnorm y hy]))
  let γ : ℝ → Space2 := fun t => x + t • v
  have hγ : MapsTo γ (Icc (0 : ℝ) 1) Disk := fun _ ht => seg hx hy ht
  have hγc : Continuous γ := by unfold γ; fun_prop
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, v]
  let h1 (t : ℝ) := ∑ j : Fin 2, v j • D j f (γ t)
  let h2 (t : ℝ) := ∑ j : Fin 2, v j • (∑ i : Fin 2, v i • D i (D j f) (γ t))
  have hd1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt h1 (h2 t) t :=
    HasDerivAt.fun_sum fun j _ => (along (smooth_D hf j) x v (t := t) (hγ ht)).const_smul (v j)
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s => s • h1 s - f (γ s)) (t • h2 t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    refine (((hasDerivAt_id t).smul (hd1 t ht)).sub
      (along hf x v (t := t) (hγ ht))).congr_deriv ?_
    change t • h2 t + (1 : ℝ) • h1 t - h1 t = _
    rw [one_smul, add_sub_cancel_right]
  have hc (j i : Fin 2) : ContinuousOn (fun t => D i (D j f) (γ t)) (Icc 0 1) :=
    (smooth_D (smooth_D hf j) i).continuousOn.comp hγc.continuousOn
      fun _ ht => disk_sub_closed (hγ ht)
  have h2c : ContinuousOn (fun t => t • h2 t) (Icc 0 1) := by
    refine continuousOn_id.smul (continuousOn_finsetSum _ fun j _ => ?_)
    exact (continuousOn_finsetSum _ fun i _ => (hc j i).const_smul (v i)).const_smul (v j)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (h2c.intervalIntegrable_of_Icc zero_le_one)
  have hformula : f x = f y - h1 1 + ∫ t in Ioo (0 : ℝ) 1, t • h2 t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      hγ0, hγ1, zero_smul, one_smul] at hftc
    rw [hftc]
    abel
  have hfirst : ‖h1 1‖ ≤ 2 * ∑ j : Fin 2, ‖D j f y‖ := by
    unfold h1
    rw [hγ1]
    exact dir_bound v hv (fun j => D j f y)
  have hsecond (t : ℝ) :
      ‖h2 t‖ ≤ 4 * ∑ j : Fin 2, ∑ i : Fin 2, ‖D i (D j f) (γ t)‖ := by
    refine (dir_bound v hv (fun j => ∑ i : Fin 2, v i • D i (D j f) (γ t))).trans ?_
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      dir_bound v hv (fun i => D i (D j f) (γ t))
    rw [← Finset.mul_sum] at h
    linarith only [h]
  have hrest : ‖∫ t in Ioo (0 : ℝ) 1, t • h2 t‖ ≤
      4 * ∑ j : Fin 2, ∑ i : Fin 2, remainder x (D i (D j f)) y := by
    have hint (j i : Fin 2) :
        IntegrableOn (fun t => t * ‖D i (D j f) (γ t)‖) (Ioo (0 : ℝ) 1) :=
      ((continuousOn_id.mul (hc j i).norm).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hsum := integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun i _ => hint j i
    have hm := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae ((h2c.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).norm
        (hsum.const_mul 4) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          simp only [norm_smul, Real.norm_of_nonneg ht.1.le, ← Finset.mul_sum]
          rw [mul_left_comm (4 : ℝ) t]
          exact mul_le_mul_of_nonneg_left (hsecond t) ht.1.le))
    rw [integral_const_mul, integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun i _ => hint j i] at hm
    simp only [integral_finsetSum _ fun i _ => hint _ i] at hm
    exact hm
  rw [hformula]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add le_rfl hfirst)) hrest)

private lemma parts [CompleteSpace F] [FiniteDimensional ℝ F]
    (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normL2Disk f ≤ normH2Disk f ∧
    (∀ j, normL2Disk (D j f) ≤ normH2Disk f) ∧
    (∀ j i, normL2Disk (D i (D j f)) ≤ normH2Disk f) := by
  have hh : normH1Disk f ≤ normH2Disk f :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hw (j : Fin 2) : D j f =ᵐ[diskMeasure] weakDerivDisk j f :=
    D_weak hf EventuallyEq.rfl j
  refine ⟨le_trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))) hh, ?_, ?_⟩
  · intro j
    rw [normL2Disk_congr_ae (hw j)]
    have h : normL2Disk (weakDerivDisk j f) ≤ normGradL2Disk f :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun i => normL2Disk (weakDerivDisk i f) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    exact (h.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))).trans hh
  · intro j i
    rw [normL2Disk_congr_ae (D_weak (smooth_D hf j) (hw j) i)]
    have hhess : normHessL2Disk f ≤ normH2Disk f :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    let a (k l : Fin 2) := normL2Disk (weakDerivDisk k (weakDerivDisk l f)) ^ 2
    have ha (k l : Fin 2) : 0 ≤ a k l := sq_nonneg _
    have hrow : a i j ≤ ∑ l : Fin 2, a i l :=
      Finset.single_le_sum (f := a i) (fun l _ => ha i l) (Finset.mem_univ j)
    have hsum : (∑ l : Fin 2, a i l) ≤ ∑ k : Fin 2, ∑ l : Fin 2, a k l :=
      Finset.single_le_sum (f := fun k => ∑ l : Fin 2, a k l)
        (fun k _ => Finset.sum_nonneg fun l _ => ha k l) (Finset.mem_univ i)
    exact le_trans (Real.le_sqrt_of_sq_le (hrow.trans hsum)) hhess

end HighDiskSup

open HighDiskSup in
/-- Point evaluation on the open disk is bounded by the disk H² norm. -/
theorem high_disk_sup {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F] {f : Space2 → F}
    (hf : ContDiffOn ℝ ∞ f ClosedDisk) {x : Space2} (hx : x ∈ Disk) :
    ‖f x‖ ≤ 100 * normH2Disk f := by
  obtain ⟨h0, h1, h2⟩ := parts hf
  have hd (j : Fin 2) := (smooth_D hf j).continuousOn
  have hr (j i : Fin 2) :=
    remainder_average (smooth_D (smooth_D hf j) i).continuousOn hx
  have hi (j : Fin 2) := continuous_disk_integrable (hd j).norm
  have hir (j : Fin 2) :=
    integrable_finsetSum Finset.univ fun i _ => (hr j i).1
  have hi0 := continuous_disk_integrable hf.continuousOn.norm
  have hi1 := (integrable_finsetSum Finset.univ fun j _ => hi j).const_mul 2
  have hi2 := (integrable_finsetSum Finset.univ fun j _ => hir j).const_mul 4
  have hmono := integral_mono_ae (integrable_const (μ := diskMeasure) ‖f x‖)
    ((hi0.add hi1).add hi2) (by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using taylor hf hx hy)
  have havg : volume.real Disk * ‖f x‖ ≤
      (∫ y in Disk, ‖f y‖) + 2 * (∑ j : Fin 2, ∫ y in Disk, ‖D j f y‖) +
        4 * ∑ j : Fin 2, ∑ i : Fin 2, ∫ y in Disk, remainder x (D i (D j f)) y := by
    rw [integral_add' (hi0.add hi1) hi2, integral_add' hi0 hi1,
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hi j,
      integral_finsetSum _ fun j _ => hir j, integral_const, smul_eq_mul] at hmono
    simp only [integral_finsetSum _ fun i _ => (hr _ i).1] at hmono
    simpa only [Measure.real, diskMeasure, Measure.restrict_apply_univ] using hmono
  have ha := (average hf.continuousOn).trans (mul_le_mul_of_nonneg_left h0 measureReal_nonneg)
  have hb (j : Fin 2) := (average (hd j)).trans
    (mul_le_mul_of_nonneg_left (h1 j) measureReal_nonneg)
  have hc (j i : Fin 2) := (hr j i).2.trans
    (mul_le_mul_of_nonneg_left (h2 j i) measureReal_nonneg)
  have hpos : 0 < volume.real Disk := zero_lt_one.trans_le area
  have hnn : 0 ≤ normH2Disk f := Real.sqrt_nonneg _
  apply le_of_mul_le_mul_left _ hpos
  simp only [Fin.sum_univ_two] at havg
  linarith only [havg, ha, hb 0, hb 1, hc 0 0, hc 0 1, hc 1 0, hc 1 1,
    mul_nonneg hpos.le hnn]

end PipePoiseuille
