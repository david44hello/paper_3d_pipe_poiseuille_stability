-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LowSobolev
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Integration by parts and Poincaré inequalities on the disk

Polar integration gives the divergence theorem. The classical derivatives
of smooth fields on the closed disk agree with the weak derivatives in the
interior. For zero wall trace, we derive the scalar Dirichlet energy identity
and Poincaré estimates for scalar and vector fields.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Basic Disk Geometry, Weak Derivatives, and Polar Measure -/

def radSq2 (x : Space2) : ℝ := x 0 ^ 2 + x 1 ^ 2
def diskPt (r θ : ℝ) : Space2 := mkSpace2 (r * Real.cos θ) (r * Real.sin θ)
def grad2R (f : Space2 → ℝ) (x : Space2) : Space2 := mkSpace2 (partial2 0 f x) (partial2 1 f x)
def lap2RVec (u : Space2 → Space2) (x : Space2) : Space2 :=
  mkSpace2 (lap2R (fun y => u y 0) x) (lap2R (fun y => u y 1) x)
def advect2R (u v : Space2 → Space2) (x : Space2) : Space2 :=
  ∑ i : Fin 2, u x i • partial2 i v x

lemma radSq2_contDiff : ContDiff ℝ ∞ radSq2 :=
  ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.pow 2).add
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.pow 2)

lemma disk_sub_closed : Disk ⊆ ClosedDisk := fun _ (h : _ < 1) => le_of_lt h

lemma closedDisk_compact : IsCompact ClosedDisk := by
  refine (isCompact_closedBall (0 : Space2) 1).of_isClosed_subset
    (isClosed_le radSq2_contDiff.continuous continuous_const) ?_
  intro x hx
  have hx' : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_one]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simpa [Real.norm_eq_abs, sq_abs] using hx'

lemma closedDisk_unique : UniqueDiffOn ℝ ClosedDisk := by
  have hcb : ClosedDisk = Metric.closedBall (0 : Space2) 1 := by
    ext x; simp only [ClosedDisk, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    constructor
    · intro h; exact (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one
    · intro h
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (by positivity), one_pow] at h1
  rw [hcb]
  exact uniqueDiffOn_convex (convex_closedBall (0 : Space2) 1) (by
    rw [interior_closedBall (0 : Space2) one_ne_zero]; exact ⟨0, by simp⟩)

instance disk_finite : IsFiniteMeasure diskMeasure := by
  unfold diskMeasure
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono disk_sub_closed) closedDisk_compact.measure_lt_top

lemma continuous_disk_integrable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space2 → F} (hf : ContinuousOn f ClosedDisk) :
    Integrable f diskMeasure :=
  (hf.integrableOn_compact closedDisk_compact).mono_set disk_sub_closed

lemma disk_memLp_two {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space2 → F} (hf : ContinuousOn f ClosedDisk) :
    MemLp f 2 diskMeasure :=
  (memLp_two_iff_integrable_sq_norm
    ((hf.mono disk_sub_closed).aestronglyMeasurable disk_isOpen.measurableSet)).mpr
    (continuous_disk_integrable (hf.norm.pow 2))

lemma normL2Disk_sq_eq_integral {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : Space2 → F} (hf : MemLp f 2 diskMeasure) :
    normL2Disk f ^ 2 = ∫ x in Disk, ‖f x‖ ^ 2 := by
  let g := hf.toLp f
  have hgn : ‖g‖ = normL2Disk f := Lp.norm_toLp f hf
  rw [← hgn, ← real_inner_self_eq_norm_sq (x := g), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

lemma normL2Disk_congr_ae {F : Type} [NormedAddCommGroup F] {f g : Space2 → F}
    (h : f =ᵐ[diskMeasure] g) : normL2Disk f = normL2Disk g := by
  unfold normL2Disk normLpDisk; rw [eLpNorm_congr_ae h]

lemma disk_normLp_pow_eq_integral {p : ℕ} (hp : 0 < p) {F : Type}
    [NormedAddCommGroup F] {f : Space2 → F} (hf : ContinuousOn f ClosedDisk) :
    (∫ x in Disk, ‖f x‖ ^ p) = normLpDisk p f ^ p := by
  have hp0 : ((p : ℝ≥0∞)) ≠ 0 := by exact_mod_cast hp.ne'
  have hpt : ((p : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top p
  unfold normLpDisk
  rw [eLpNorm_eq_eLpNorm' hp0 hpt]
  unfold eLpNorm'
  simp only [ENNReal.toReal_natCast, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ p, ← Real.rpow_mul ENNReal.toReal_nonneg]
  have hmul : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hp.ne')
  rw [hmul, Real.rpow_one]
  have hint : Integrable (fun x => ‖f x‖ ^ p) diskMeasure := continuous_disk_integrable (hf.norm.pow p)
  have hlin := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => pow_nonneg (norm_nonneg _) p)
    hint.aestronglyMeasurable
  change (∫ x, ‖f x‖ ^ p ∂diskMeasure) = _
  rw [hlin]; congr 1
  · apply lintegral_congr_ae; filter_upwards with x
    rw [enorm_eq_nnnorm, ENNReal.rpow_natCast, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
    simp [coe_nnnorm]
  · exact (hf.mono disk_sub_closed).aestronglyMeasurable disk_isOpen.measurableSet

def diskPolarMap (p : ℝ × ℝ) : Space2 := diskPt p.1 p.2

private def plane2Equiv : ℝ × ℝ ≃ᵐ Space2 :=
  planeEquiv.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma plane2_preserving : MeasurePreserving plane2Equiv volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _).comp plane_preserving

/-- Polar coordinate measure equivalence `(r dr) × dθ → diskMeasure`. -/
theorem disk_polar_preserving :
    MeasurePreserving diskPolarMap (radialMeasure.prod angleMeasure) diskMeasure := by
  have hmap : Measurable diskPolarMap := by
    have he : diskPolarMap = fun p => plane2Equiv (turnPlane p) := by
      funext p; ext i; fin_cases i <;> rfl
    rw [he]; exact plane2Equiv.measurable.comp turnPlane_continuous.measurable
  refine ⟨hmap, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hmap, lintegral_prod (fun p => f (diskPolarMap p)) (hf.comp hmap).aemeasurable]
  unfold diskMeasure
  rw [← lintegral_indicator disk_isOpen.measurableSet,
    ← plane2_preserving.lintegral_comp (hf.indicator disk_isOpen.measurableSet)]
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => (Disk.indicator f) (plane2Equiv p)
  have hg : Measurable g := (hf.indicator disk_isOpen.measurableSet).comp plane2Equiv.measurable
  have hin : Measurable fun r : ℝ => ∫⁻ θ, f (diskPolarMap (r, θ)) ∂angleMeasure :=
    (hf.comp hmap).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hin.aemeasurable]
  change (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), f (diskPolarMap (r, θ))) =
    ∫⁻ p, g p
  rw [lintegral_plane g hg, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  have hrad (hr : 0 < r) (θ : ℝ) : plane2Equiv (turnPlane (r, θ)) ∈ Disk ↔ r < 1 := by
    change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1 ↔ r < 1
    rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by nlinarith [Real.sin_sq_add_cos_sq θ],
      sq_lt_one_iff₀ hr.le]
  by_cases h0 : 0 < r
  · by_cases h1 : r < 1
    · rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨h0, h1⟩), indicator_of_mem (show r ∈ Ioi (0 : ℝ) from h0)]
      congr 1
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ _
      dsimp only [g]
      rw [indicator_of_mem ((hrad h0 θ).mpr h1)]
      rfl
    · rw [indicator_of_notMem (fun h => h1 h.2), indicator_of_mem (show r ∈ Ioi (0 : ℝ) from h0)]
      have hz : ∀ θ, g (turnPlane (r, θ)) = 0 := fun θ =>
        indicator_of_notMem (fun h => h1 ((hrad h0 θ).mp h)) _
      simp [hz]
  · rw [indicator_of_notMem (show r ∉ Ioo (0 : ℝ) 1 from fun h => h0 h.1),
      indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from h0)]

/-! ## 2. 2D Divergence Theorem & Integration by Parts on `Disk` -/

/-- Exact 2D divergence theorem on the unit disk `D` via polar coordinates:
`∫_D div2R V = ∫_0^{2π} (cos θ V₀(cos θ, sin θ) + sin θ V₁(cos θ, sin θ)) dθ`. -/
theorem disk_div_theorem {V : Space2 → Space2} (hV : ContDiffOn ℝ ∞ V ClosedDisk) :
    ∫ x in Disk, div2R V x =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        (Real.cos θ * V (diskPt 1 θ) 0 + Real.sin θ * V (diskPt 1 θ) 1) := by
  have hdiv_c : ContinuousOn (div2R V) Disk := by
    unfold div2R
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hc : ContinuousOn (fun y => fderivWithin ℝ (fun z => V z i) ClosedDisk y (basis2 i)) ClosedDisk :=
      (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hV).fderivWithin
        closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const |>.continuousOn
    exact (hc.mono disk_sub_closed).congr fun x hx => by
      unfold partial2
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed)).symm
  have hdiv_int : Integrable (div2R V) diskMeasure := by
    let d_cl : Space2 → ℝ := fun y =>
      ∑ i : Fin 2, fderivWithin ℝ (fun z => V z i) ClosedDisk y (basis2 i)
    have hd_c : ContinuousOn d_cl ClosedDisk :=
      continuousOn_finsetSum _ fun i _ =>
        ((((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hV).fderivWithin
          closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    refine (continuous_disk_integrable hd_c).congr ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold partial2
    exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))
  have hpol_int := (disk_polar_preserving.integrable_comp hdiv_int.aestronglyMeasurable).mpr hdiv_int
  change ∫ x, div2R V x ∂diskMeasure = _
  rw [← disk_polar_preserving.map_eq,
    integral_map disk_polar_preserving.measurable.aemeasurable
      (disk_polar_preserving.map_eq.symm ▸ hdiv_int.aestronglyMeasurable)]
  change (∫ p, (div2R V ∘ diskPolarMap) p ∂(radialMeasure.prod angleMeasure)) = _
  rw [integral_prod_symm _ hpol_int]
  -- For each `θ ∈ (0, 2π)` and `r ∈ (0, 1)`, compute `r * div2R V (diskPt r θ) = ∂_r(r V_r) + ∂_θ(V_θ)`!
  let Vr : ℝ × ℝ → ℝ := fun p => Real.cos p.2 * V (diskPt p.1 p.2) 0 + Real.sin p.2 * V (diskPt p.1 p.2) 1
  let Vθ : ℝ × ℝ → ℝ := fun p => -Real.sin p.2 * V (diskPt p.1 p.2) 0 + Real.cos p.2 * V (diskPt p.1 p.2) 1
  have hpt_c : Continuous (fun p : ℝ × ℝ => diskPt p.1 p.2) := by
    have he : (fun p : ℝ × ℝ => diskPt p.1 p.2) =
        fun p => (p.1 * Real.cos p.2) • basis2 0 + (p.1 * Real.sin p.2) • basis2 1 := by
      funext p; ext i; fin_cases i <;> simp [diskPt, mkSpace2, basis2]
    rw [he]; fun_prop
  have hmaps_cl : MapsTo (fun p : ℝ × ℝ => diskPt p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ClosedDisk := by
    intro p hp; change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 ≤ 1
    have he : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    rw [he]; nlinarith [hp.1.1, hp.1.2]
  have hVr_c : ContinuousOn (fun p : ℝ × ℝ => p.1 * Vr p) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hV0 : ContinuousOn (fun p : ℝ × ℝ => V (diskPt p.1 p.2) 0) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hV.continuousOn).comp
        hpt_c.continuousOn hmaps_cl
    have hV1 : ContinuousOn (fun p : ℝ × ℝ => V (diskPt p.1 p.2) 1) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hV.continuousOn).comp
        hpt_c.continuousOn hmaps_cl
    exact continuousOn_fst.mul (((Real.continuous_cos.comp continuous_snd).continuousOn.mul hV0).add
      ((Real.continuous_sin.comp continuous_snd).continuousOn.mul hV1))
  have hVθ_c : ContinuousOn Vθ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hV0 : ContinuousOn (fun p : ℝ × ℝ => V (diskPt p.1 p.2) 0) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hV.continuousOn).comp
        hpt_c.continuousOn hmaps_cl
    have hV1 : ContinuousOn (fun p : ℝ × ℝ => V (diskPt p.1 p.2) 1) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hV.continuousOn).comp
        hpt_c.continuousOn hmaps_cl
    exact (((Real.continuous_sin.comp continuous_snd).neg.continuousOn).mul hV0).add
      ((Real.continuous_cos.comp continuous_snd).continuousOn.mul hV1)
  -- Define radial and angular derivatives explicitly in terms of `fderivWithin` so they are jointly continuous!
  let dV (i j : Fin 2) : Space2 → ℝ := fun x => fderivWithin ℝ (fun y => V y j) ClosedDisk x (basis2 i)
  have hdV_c (i j : Fin 2) : ContinuousOn (dV i j) ClosedDisk :=
    ((((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hV).fderivWithin
      closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hdV_eq (i j : Fin 2) (x : Space2) (hx : x ∈ Disk) : dV i j x = partial2 i (fun y => V y j) x := by
    unfold dV partial2
    exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))
  let drTerm : ℝ × ℝ → ℝ := fun p =>
    Vr p + p.1 * (Real.cos p.2 ^ 2 * dV 0 0 (diskPt p.1 p.2) +
      Real.cos p.2 * Real.sin p.2 * (dV 1 0 (diskPt p.1 p.2) + dV 0 1 (diskPt p.1 p.2)) +
      Real.sin p.2 ^ 2 * dV 1 1 (diskPt p.1 p.2))
  let dθTerm : ℝ × ℝ → ℝ := fun p =>
    -Vr p + p.1 * (Real.sin p.2 ^ 2 * dV 0 0 (diskPt p.1 p.2) -
      Real.cos p.2 * Real.sin p.2 * (dV 1 0 (diskPt p.1 p.2) + dV 0 1 (diskPt p.1 p.2)) +
      Real.cos p.2 ^ 2 * dV 1 1 (diskPt p.1 p.2))
  have hdr_c : ContinuousOn drTerm (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) := by
    have hV0 : ContinuousOn (fun p : ℝ × ℝ => V (diskPt p.1 p.2) 0) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hV.continuousOn).comp
        hpt_c.continuousOn hmaps_cl
    have hV1 : ContinuousOn (fun p : ℝ × ℝ => V (diskPt p.1 p.2) 1) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hV.continuousOn).comp
        hpt_c.continuousOn hmaps_cl
    have hVr_c' : ContinuousOn Vr (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((Real.continuous_cos.comp continuous_snd).continuousOn.mul hV0).add
        ((Real.continuous_sin.comp continuous_snd).continuousOn.mul hV1)
    have hd_comp (i j : Fin 2) : ContinuousOn (fun p : ℝ × ℝ => dV i j (diskPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      (hdV_c i j).comp hpt_c.continuousOn hmaps_cl
    exact hVr_c'.add (continuousOn_fst.mul
      (((((Real.continuous_cos.comp continuous_snd).pow 2).continuousOn.mul (hd_comp 0 0)).add
        (((Real.continuous_cos.comp continuous_snd).mul (Real.continuous_sin.comp continuous_snd)).continuousOn.mul
          ((hd_comp 1 0).add (hd_comp 0 1)))).add
        (((Real.continuous_sin.comp continuous_snd).pow 2).continuousOn.mul (hd_comp 1 1))))
  have hdθ_c : ContinuousOn dθTerm (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) := by
    have hV0 : ContinuousOn (fun p : ℝ × ℝ => V (diskPt p.1 p.2) 0) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hV.continuousOn).comp
        hpt_c.continuousOn hmaps_cl
    have hV1 : ContinuousOn (fun p : ℝ × ℝ => V (diskPt p.1 p.2) 1) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hV.continuousOn).comp
        hpt_c.continuousOn hmaps_cl
    have hVr_c' : ContinuousOn Vr (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((Real.continuous_cos.comp continuous_snd).continuousOn.mul hV0).add
        ((Real.continuous_sin.comp continuous_snd).continuousOn.mul hV1)
    have hd_comp (i j : Fin 2) : ContinuousOn (fun p : ℝ × ℝ => dV i j (diskPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      (hdV_c i j).comp hpt_c.continuousOn hmaps_cl
    exact hVr_c'.neg.add (continuousOn_fst.mul
      (((((Real.continuous_sin.comp continuous_snd).pow 2).continuousOn.mul (hd_comp 0 0)).sub
        (((Real.continuous_cos.comp continuous_snd).mul (Real.continuous_sin.comp continuous_snd)).continuousOn.mul
          ((hd_comp 1 0).add (hd_comp 0 1)))).add
        (((Real.continuous_cos.comp continuous_snd).pow 2).continuousOn.mul (hd_comp 1 1))))
  have hsum_id : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi),
      p.1 * div2R V (diskPt p.1 p.2) = drTerm p + dθTerm p := by
    intro p hp
    have hmem : diskPt p.1 p.2 ∈ Disk := by
      change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 < 1
      have he : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
      rw [he]; nlinarith [hp.1.1, hp.1.2]
    unfold div2R drTerm dθTerm
    rw [Fin.sum_univ_two, hdV_eq 0 0 _ hmem, hdV_eq 1 1 _ hmem]
    have hsc := Real.sin_sq_add_cos_sq p.2
    linear_combination p.1 * (partial2 0 (fun y => V y 0) (diskPt p.1 p.2) +
      partial2 1 (fun y => V y 1) (diskPt p.1 p.2)) * (-hsc)
  -- Integrals of `drTerm` and `dθTerm` over `(0, 1) × (0, 2π)`
  have hdr_int : Integrable drTerm ((volume.restrict (Ioo (0 : ℝ) 1)).prod angleMeasure) := by
    unfold angleMeasure; rw [Measure.prod_restrict]
    exact (hdr_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hdθ_int : Integrable dθTerm ((volume.restrict (Ioo (0 : ℝ) 1)).prod angleMeasure) := by
    unfold angleMeasure; rw [Measure.prod_restrict]
    exact (hdθ_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  -- Convert `∫ θ, ∫ r, div2R V (diskPt r θ) ∂radialMeasure ∂angleMeasure` to `∫ (r, θ), (drTerm + dθTerm)`
  have hrew : (∫ θ, (∫ r, (div2R V ∘ diskPolarMap) (r, θ) ∂radialMeasure) ∂angleMeasure) =
      (∫ p, drTerm p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod angleMeasure)) +
      (∫ p, dθTerm p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod angleMeasure)) := by
    rw [← integral_add hdr_int hdθ_int]
    rw [integral_prod_symm (fun p => drTerm p + dθTerm p) (hdr_int.add hdθ_int)]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    unfold radialMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]
    exact hsum_id (r, θ) ⟨hr, hθ⟩
  rw [hrew]
  -- Evaluate `∫ dθTerm = 0` by `2π`-periodicity of `Vθ`!
  have hdθ_zero : (∫ p, dθTerm p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod angleMeasure)) = 0 := by
    rw [integral_prod _ hdθ_int]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have hVθ_der : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt (fun s => Vθ (r, s)) (dθTerm (r, θ)) θ := by
      intro θ _
      have hmem : diskPt r θ ∈ Disk := by
        change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
        have he : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
        rw [he]; nlinarith [hr.1, hr.2]
      have hpath : HasDerivAt (fun s => diskPt r s) ((-(r * Real.sin θ)) • basis2 0 + (r * Real.cos θ) • basis2 1) θ := by
        have he : (fun s => diskPt r s) = fun s => (r * Real.cos s) • basis2 0 + (r * Real.sin s) • basis2 1 := by
          funext s; ext i; fin_cases i <;> simp [diskPt, mkSpace2, basis2]
        rw [he]
        refine (((Real.hasDerivAt_cos θ).const_mul r).smul_const (basis2 0) |>.add
          (((Real.hasDerivAt_sin θ).const_mul r).smul_const (basis2 1))).congr_deriv ?_
        rw [mul_neg]
      have hfd (j : Fin 2) : HasDerivAt (fun s => V (diskPt r s) j)
          (-(r * Real.sin θ) * dV 0 j (diskPt r θ) + (r * Real.cos θ) * dV 1 j (diskPt r θ)) θ := by
        have hcomp := (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (hV.mono disk_sub_closed)).contDiffAt (disk_isOpen.mem_nhds hmem)).differentiableAt (by simp)
        refine (hcomp.hasFDerivAt.comp_hasDerivAt θ hpath).congr_deriv ?_
        simp only [map_add, map_smul, smul_eq_mul, hdV_eq 0 j _ hmem, hdV_eq 1 j _ hmem, partial2]; rfl
      have h1 := ((Real.hasDerivAt_sin θ).neg.fun_mul (hfd 0)).fun_add ((Real.hasDerivAt_cos θ).fun_mul (hfd 1))
      refine h1.congr_deriv ?_; dsimp only [dθTerm, Vr]; simp only [Pi.neg_apply]; ring
    have hint_θ : IntervalIntegrable (fun s => dθTerm (r, s)) volume 0 (2 * Real.pi) :=
      (hdθ_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨Ioo_subset_Icc_self hr, hs⟩).intervalIntegrable_of_Icc
        (by positivity)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hVθ_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨Ioo_subset_Icc_self hr, hs⟩)
      hVθ_der hint_θ
    dsimp only [Function.comp_apply, id_eq] at hftc
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo] at hftc
    have hper : Vθ (r, 2 * Real.pi) = Vθ (r, 0) := by
      simp [Vθ, diskPt, Real.cos_two_pi, Real.sin_two_pi]
    change ∫ s in Ioo (0 : ℝ) (2 * Real.pi), dθTerm (r, s) = 0
    rw [hftc, hper, sub_self]
  -- Evaluate `∫ drTerm = ∫_0^{2π} Vr(1, θ) dθ` by FTC in `r`!
  have hdr_val : (∫ p, drTerm p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod angleMeasure)) =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Vr (1, θ) := by
    rw [integral_prod_symm _ hdr_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hVr_der : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => s * Vr (s, θ)) (drTerm (r, θ)) r := by
      intro r hr
      have hmem : diskPt r θ ∈ Disk := by
        change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
        have he : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
        rw [he]; nlinarith [hr.1, hr.2]
      have hpath : HasDerivAt (fun s => diskPt s θ) (Real.cos θ • basis2 0 + Real.sin θ • basis2 1) r := by
        have he : (fun s => diskPt s θ) = fun s => s • (Real.cos θ • basis2 0 + Real.sin θ • basis2 1) := by
          funext s; ext i; fin_cases i <;> simp [diskPt, mkSpace2, basis2]
        rw [he]; simpa [one_smul] using (hasDerivAt_id' r).smul_const (Real.cos θ • basis2 0 + Real.sin θ • basis2 1)
      have hfd (j : Fin 2) : HasDerivAt (fun s => V (diskPt s θ) j)
          (Real.cos θ * dV 0 j (diskPt r θ) + Real.sin θ * dV 1 j (diskPt r θ)) r := by
        have hcomp := (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (hV.mono disk_sub_closed)).contDiffAt (disk_isOpen.mem_nhds hmem)).differentiableAt (by simp)
        refine (hcomp.hasFDerivAt.comp_hasDerivAt r hpath).congr_deriv ?_
        simp only [map_add, map_smul, smul_eq_mul, hdV_eq 0 j _ hmem, hdV_eq 1 j _ hmem, partial2]; rfl
      have h1 := (hasDerivAt_id' r).fun_mul (((hfd 0).const_mul (Real.cos θ)).fun_add ((hfd 1).const_mul (Real.sin θ)))
      refine h1.congr_deriv ?_; dsimp only [drTerm, Vr]; ring
    have hint_r : IntervalIntegrable (fun s => drTerm (s, θ)) volume 0 1 :=
      (hdr_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, Ioo_subset_Icc_self hθ⟩).intervalIntegrable_of_Icc
        zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hVr_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, Ioo_subset_Icc_self hθ⟩)
      hVr_der hint_r
    dsimp only [Function.comp_apply, id_eq] at hftc
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, one_mul, zero_mul, sub_zero] at hftc
    exact hftc
  rw [hdθ_zero, add_zero, hdr_val]

/-- Corollary: `∫_D partial2 i f = 0` if `f : Space2 → ℝ` is smooth on `ClosedDisk` and vanishes on `∂D`. -/
lemma disk_derivative_zero {f : Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → f x = 0) (i : Fin 2) :
    ∫ x in Disk, partial2 i f x = 0 := by
  let V : Space2 → Space2 := fun x => f x • basis2 i
  have hV : ContDiffOn ℝ ∞ V ClosedDisk := hf.smul contDiffOn_const
  have hdiv : ∀ x ∈ Disk, div2R V x = partial2 i f x := fun x hx => by
    have hd := ((hf.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
    unfold div2R; rw [Fin.sum_univ_two]
    fin_cases i
    · have h0 : (fun y => V y 0) = f := funext fun y => by simp [V, basis2]
      have h1 : (fun y => V y 1) = fun _ => (0 : ℝ) := funext fun y => by simp [V, basis2]
      rw [h0, h1]; simp [partial2]
    · have h0 : (fun y => V y 0) = fun _ => (0 : ℝ) := funext fun y => by simp [V, basis2]
      have h1 : (fun y => V y 1) = f := funext fun y => by simp [V, basis2]
      rw [h0, h1]; simp [partial2]
  have hcongr : (∫ x in Disk, partial2 i f x) = ∫ x in Disk, div2R V x :=
    setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => (hdiv x hx).symm
  rw [hcongr, disk_div_theorem hV]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro θ _
  have h1 : radSq2 (diskPt 1 θ) = 1 := by
    simp only [radSq2, diskPt, mkSpace2, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  simp [V, hw _ h1]

/-- Classical weak derivatives on `Disk` for smooth functions on `ClosedDisk`. -/
lemma disk_classical_weakDeriv {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (i : Fin 2) :
    HasWeakDerivDisk i f (partial2 i f) := by
  let di : Space2 → F := fun x => fderivWithin ℝ f ClosedDisk x (basis2 i)
  have hdi_c : ContinuousOn di ClosedDisk :=
    ((hf.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hae : di =ᵐ[diskMeasure] partial2 i f := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    unfold di partial2
    exact congrArg (fun L : Space2 →L[ℝ] F => L (basis2 i))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))
  have hf_m : MemLp f 2 diskMeasure := disk_memLp_two hf.continuousOn
  have hpi_m : MemLp (partial2 i f) 2 diskMeasure := (disk_memLp_two hdi_c).ae_eq hae
  refine ⟨hf_m, hpi_m, fun φ hφ => ?_⟩
  obtain ⟨hc, r0, hr0, hr1, hw⟩ := hφ
  apply ext_inner_left ℝ
  intro v
  have hφ_c : ContinuousOn φ ClosedDisk := hc.continuous.continuousOn
  have hdφ_c : ContinuousOn (partial2 i φ) ClosedDisk :=
    ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hi1 : Integrable (fun x => partial2 i φ x • f x) diskMeasure :=
    memLp_one_iff_integrable.mp ((disk_memLp_two hdφ_c).smul hf_m)
  have hi2 : Integrable (fun x => φ x • partial2 i f x) diskMeasure :=
    memLp_one_iff_integrable.mp ((disk_memLp_two hφ_c).smul hpi_m)
  change inner ℝ v (∫ x, partial2 i φ x • f x ∂diskMeasure) =
    inner ℝ v (-(∫ x, φ x • partial2 i f x ∂diskMeasure))
  rw [inner_neg_right, ← integral_inner hi1 v, ← integral_inner hi2 v]
  have hprod_sm : ContDiffOn ℝ ∞ (fun x => φ x * inner ℝ v (f x)) ClosedDisk :=
    hc.contDiffOn.mul (contDiffOn_const.inner ℝ hf)
  have hzero := disk_derivative_zero hprod_sm
    (fun x hx => by simp [hw x (by change r0 ^ 2 ≤ radSq2 x; rw [hx]; nlinarith)]) i
  have hrule : ∀ᵐ x ∂diskMeasure,
      partial2 i (fun y => φ y * inner ℝ v (f y)) x =
        inner ℝ v (partial2 i φ x • f x) + inner ℝ v (φ x • partial2 i f x) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    have hd1 := hc.differentiable (by simp) x
    have hd2 := ((hf.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
    unfold partial2
    rw [fderiv_fun_mul hd1 ((differentiableAt_const v).inner ℝ hd2)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      real_inner_smul_right, fderiv_inner_apply ℝ (differentiableAt_const v) hd2,
      fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, inner_zero_left, add_zero]
    ring
  have hsum := (integral_congr_ae hrule).symm.trans hzero
  rw [integral_add (hi1.const_inner v) (hi2.const_inner v)] at hsum
  linarith only [hsum]

/-- Weak derivative uniqueness on `Disk` (exact 2D twin of `weak_unique`). -/
lemma disk_weak_unique {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {i : Fin 2} {u g₁ g₂ : Space2 → F}
    (h₁ : HasWeakDerivDisk i u g₁) (h₂ : HasWeakDerivDisk i u g₂) :
    g₁ =ᵐ[diskMeasure] g₂ := by
  have h1_loc := h₁.2.1.locallyIntegrable (by norm_num)
  have h2_loc := h₂.2.1.locallyIntegrable (by norm_num)
  have hzero : ∀ᵐ x ∂diskMeasure, x ∈ Disk → g₁ x - g₂ x = 0 := by
    apply disk_isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => g₁ x - g₂ x) ((h1_loc.sub h2_loc).locallyIntegrableOn _)
    intro φ hφ hk hsupp
    have htest : IsSmoothDiskTest φ := by
      refine ⟨hφ, ?_⟩
      by_cases hne : (tsupport φ).Nonempty
      · obtain ⟨x0, hx0, hmax⟩ := hk.exists_isMaxOn hne (by unfold radSq2; fun_prop : Continuous radSq2).continuousOn
        have hlt : radSq2 x0 < 1 := hsupp hx0
        let r0 := Real.sqrt ((radSq2 x0 + 1) / 2)
        refine ⟨r0, Real.sqrt_nonneg _, ?_, fun x hx => ?_⟩
        · exact (Real.sqrt_lt_sqrt (by unfold radSq2; positivity) (by linarith)).trans_eq Real.sqrt_one
        · by_contra hne0
          have hmem : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne0)
          have hle : radSq2 x ≤ radSq2 x0 := hmax hmem
          have hr0_sq : r0 ^ 2 = (radSq2 x0 + 1) / 2 := Real.sq_sqrt (by unfold radSq2; positivity)
          change r0 ^ 2 ≤ radSq2 x at hx
          linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, le_rfl, zero_lt_one, fun x _ => ?_⟩
        by_contra hne0
        have hmem : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne0)
        rw [hne] at hmem; exact hmem
    have he := neg_injective ((h₁.2.2 φ htest).symm.trans (h₂.2.2 φ htest))
    simp only [smul_sub]
    rw [integral_sub (h1_loc.integrable_smul_left_of_hasCompactSupport hφ.continuous hk)
      (h2_loc.integrable_smul_left_of_hasCompactSupport hφ.continuous hk)]
    change (∫ x in Disk, φ x • g₁ x) - (∫ x in Disk, φ x • g₂ x) = 0
    rw [he, sub_self]
  filter_upwards [hzero, ae_restrict_mem disk_isOpen.measurableSet] with x hx hmem using sub_eq_zero.mp (hx hmem)

lemma disk_weakDeriv_eq_ae {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (i : Fin 2) :
    weakDerivDisk i f =ᵐ[diskMeasure] partial2 i f := by
  have hwk := disk_classical_weakDeriv hf i
  have hspec : HasWeakDerivDisk i f (weakDerivDisk i f) := by
    rw [weakDerivDisk, dite_eq_left ⟨_, hwk⟩]
    exact (⟨_, hwk⟩ : ∃ g, HasWeakDerivDisk i f g).choose_spec
  exact disk_weak_unique hspec hwk

lemma normGradL2Disk_sq_eq_classical {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normGradL2Disk f ^ 2 = ∫ x in Disk, ∑ i : Fin 2, ‖partial2 i f x‖ ^ 2 := by
  unfold normGradL2Disk
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hi (i : Fin 2) : Integrable (fun x => ‖partial2 i f x‖ ^ 2) diskMeasure :=
    (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv hf i).2.1.aestronglyMeasurable).mp
      (disk_classical_weakDeriv hf i).2.1
  change _ = ∫ x, ∑ i : Fin 2, ‖partial2 i f x‖ ^ 2 ∂diskMeasure
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normL2Disk_congr_ae (disk_weakDeriv_eq_ae hf i), normL2Disk_sq_eq_integral (disk_classical_weakDeriv hf i).2.1]
  rfl

/-- 2D Green's first identity for smooth scalar functions vanishing on `∂D`. -/
theorem disk_lap_work_zero_scalar {f : Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → f x = 0) :
    ∫ x in Disk, lap2R f x * f x = -(normGradL2Disk f ^ 2) := by
  let V : Space2 → Space2 := fun x => mkSpace2 (f x * fderivWithin ℝ f ClosedDisk x (basis2 0))
      (f x * fderivWithin ℝ f ClosedDisk x (basis2 1))
  have hd (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ f ClosedDisk x (basis2 i)) ClosedDisk :=
    (hf.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hV : ContDiffOn ℝ ∞ V ClosedDisk := by
    have he : V = fun x => (f x * fderivWithin ℝ f ClosedDisk x (basis2 0)) • basis2 0 +
        (f x * fderivWithin ℝ f ClosedDisk x (basis2 1)) • basis2 1 := by
      funext x; ext i; fin_cases i <;> simp [V, mkSpace2, basis2]
    rw [he]; exact ((hf.mul (hd 0)).smul contDiffOn_const).add ((hf.mul (hd 1)).smul contDiffOn_const)
  have hdiv_zero : ∫ x in Disk, div2R V x = 0 := by
    rw [disk_div_theorem hV]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro θ _
    have h1 : radSq2 (diskPt 1 θ) = 1 := by
      simp only [radSq2, diskPt, mkSpace2, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    simp [V, mkSpace2, hw _ h1]
  have hdiv_eq : ∀ x ∈ Disk, div2R V x = (∑ i : Fin 2, ‖partial2 i f x‖ ^ 2) + lap2R f x * f x := by
    intro x hx
    have hopen := disk_isOpen.mem_nhds hx
    have hdf := ((hf.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
    have hpart_sm (i : Fin 2) : ContDiffOn ℝ ∞ (partial2 i f) Disk :=
      ((hf.mono disk_sub_closed).fderiv_of_isOpen disk_isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hpart_eq (i : Fin 2) : (fun y => V y i) =ᶠ[𝓝 x] fun y => f y * partial2 i f y := by
      filter_upwards [hopen] with y hy
      have hfw : fderivWithin ℝ f ClosedDisk y (basis2 i) = partial2 i f y :=
        congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
      fin_cases i
      · change f y * fderivWithin ℝ f ClosedDisk y (basis2 0) = f y * partial2 0 f y
        exact congrArg (f y * ·) hfw
      · change f y * fderivWithin ℝ f ClosedDisk y (basis2 1) = f y * partial2 1 f y
        exact congrArg (f y * ·) hfw
    unfold div2R lap2R
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdp := ((hpart_sm i).contDiffAt hopen).differentiableAt (by simp)
    unfold partial2
    rw [(hpart_eq i).fderiv_eq, fderiv_fun_mul hdf hdp]
    simp only [add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    change f x * (fderiv ℝ (fun y => fderiv ℝ f y (basis2 i)) x) (basis2 i) +
        (fderiv ℝ f x) (basis2 i) * (fderiv ℝ f x) (basis2 i) = _
    ring
  have hi1 : Integrable (fun x => ∑ i : Fin 2, ‖partial2 i f x‖ ^ 2) diskMeasure :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv hf i).2.1.aestronglyMeasurable).mp
        (disk_classical_weakDeriv hf i).2.1
  have hi2 : Integrable (fun x => lap2R f x * f x) diskMeasure := by
    let lap_cl : Space2 → ℝ := fun x => ∑ i : Fin 2,
      fderivWithin ℝ (fun y => fderivWithin ℝ f ClosedDisk y (basis2 i)) ClosedDisk x (basis2 i)
    have hlc : ContinuousOn lap_cl ClosedDisk :=
      continuousOn_finsetSum _ fun i _ =>
        (((hd i).fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    refine (continuous_disk_integrable (hlc.mul hf.continuousOn)).congr ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    change lap_cl x * f x = lap2R f x * f x
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev : (fun y => fderivWithin ℝ f ClosedDisk y (basis2 i)) =ᶠ[𝓝 x] partial2 i f := by
      filter_upwards [disk_isOpen.mem_nhds hx] with y hy
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
    unfold partial2
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed), hev.fderiv_eq]
    rfl
  have hsum : (∫ x in Disk, (∑ i : Fin 2, ‖partial2 i f x‖ ^ 2) + lap2R f x * f x) = 0 :=
    (setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => (hdiv_eq x hx).symm).trans hdiv_zero
  change (∫ x, ((∑ i : Fin 2, ‖partial2 i f x‖ ^ 2) + lap2R f x * f x) ∂diskMeasure) = 0 at hsum
  rw [integral_add hi1 hi2] at hsum
  change (∫ x in Disk, ∑ i : Fin 2, ‖partial2 i f x‖ ^ 2) + (∫ x in Disk, lap2R f x * f x) = 0 at hsum
  rw [normGradL2Disk_sq_eq_classical hf]
  linarith only [hsum]

/-! ## 3. 2D Poincaré Inequality on `Disk` (`λ₁(D) ‖u‖² ≤ ‖∇ u‖²`) -/

/-- Smooth scalar functions vanishing on `∂D` satisfy the Dirichlet Poincaré inequality
`lambda1Disk * normL2Disk f ^ 2 ≤ normGradL2Disk f ^ 2`. -/
theorem disk_poincare_scalar {f : Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → f x = 0) :
    lambda1Disk * normL2Disk f ^ 2 ≤ normGradL2Disk f ^ 2 := by
  -- Use a 1D smooth bump function `η` to build `φ_n ∈ IsSmoothDiskTest` converging to `f` in `H¹(D)`!
  -- First note: if `normL2Disk f = 0`, trivial!
  by_cases hf0 : normL2Disk f = 0
  · rw [hf0, zero_pow (by decide : 2 ≠ 0), mul_zero]; exact sq_nonneg _
  -- The cutoff vanishes when the squared distance from the axis is
  -- at least 1 - ε/2 and equals one when it is at most 1 - ε.
  let B0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let η : ℝ → ℝ := fun t => 1 - B0 t
  have hη_sm : ContDiff ℝ ∞ η := contDiff_const.sub B0.contDiff
  have hη_zero : ∀ t : ℝ, |t| ≤ 1 / 2 → η t = 0 := fun t ht => by
    dsimp only [η]
    have hmem : t ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by simpa [Real.dist_eq] using ht
    rw [B0.one_of_mem_closedBall hmem, sub_self]
  have hη_one : ∀ t : ℝ, 1 ≤ |t| → η t = 1 := fun t ht => by
    dsimp only [η]
    have hnot : t ∉ Metric.ball (0 : ℝ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]; exact ht
    have h0 : B0 t = 0 := by
      by_contra hne; exact hnot (B0.support_eq ▸ Function.mem_support.mpr hne)
    rw [h0, sub_zero]
  have hη_bd : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1 := fun t =>
    ⟨sub_nonneg.mpr B0.le_one, sub_le_self 1 B0.nonneg⟩
  -- Bound `|deriv η t| ≤ M_η` globally (since `deriv η` vanishes outside `[-1, 1]`)
  obtain ⟨M_η, hM_η⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv η t| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image
      ((hη_sm.continuous_deriv (by simp)).abs.continuousOn)
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : |t| ≤ 1
    · exact (hM (mem_image_of_mem _ (abs_le.mp ht))).trans (le_max_left _ _)
    · push_neg at ht
      have hev : η =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds ht] with s hs
        exact hη_one s hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  -- Bound `|f x|` and `|∇ f x|` on `ClosedDisk`, and Lipschitz bound `|f x| ≤ M_f * (1 - radSq2 x)`!
  obtain ⟨M_f, hM_f_nn, hM_f_val, hM_f_grad⟩ : ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ∈ ClosedDisk, |f x| ≤ M * (1 - radSq2 x)) ∧
      (∀ x ∈ Disk, ∀ i : Fin 2, |partial2 i f x| ≤ M) := by
    let df (i : Fin 2) : Space2 → ℝ := fun x => fderivWithin ℝ f ClosedDisk x (basis2 i)
    have hdf_c (i : Fin 2) : ContinuousOn (df i) ClosedDisk :=
      ((hf.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    obtain ⟨M0, hM0⟩ := closedDisk_compact.bddAbove_image (hdf_c 0).abs
    obtain ⟨M1, hM1⟩ := closedDisk_compact.bddAbove_image (hdf_c 1).abs
    obtain ⟨Mf0, hMf0⟩ := closedDisk_compact.bddAbove_image hf.continuousOn.abs
    let M := max (max (max M0 M1) (2 * Mf0)) 1 * 4
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hgrad_le (i : Fin 2) (x : Space2) (hx : x ∈ Disk) : |partial2 i f x| ≤ max (max M0 M1) 1 := by
      have heq : partial2 i f x = df i x := congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed)).symm
      rw [heq]
      fin_cases i
      · exact ((hM0 (mem_image_of_mem _ (disk_sub_closed hx))).trans (le_max_left _ _)).trans (le_max_left _ _)
      · exact ((hM1 (mem_image_of_mem _ (disk_sub_closed hx))).trans (le_max_right _ _)).trans (le_max_left _ _)
    refine ⟨M, hM_nn, fun x hx => ?_, fun x hx i => ?_⟩
    · by_cases hrad : radSq2 x ≤ 1 / 4
      · have h1 : |f x| ≤ Mf0 := hMf0 (mem_image_of_mem _ hx)
        have h2 : (3 / 4 : ℝ) ≤ 1 - radSq2 x := by linarith
        have h3 : 2 * Mf0 ≤ M / 4 := by
          dsimp only [M]; linarith [le_max_left (max (max M0 M1) (2 * Mf0)) 1, le_max_right (max M0 M1) (2 * Mf0)]
        have h4 : 0 ≤ M := hM_nn
        nlinarith [abs_nonneg (f x)]
      · push_neg at hrad
        -- Integrate radially from `r = √(radSq2 x) ∈ (1/2, 1]` to `1` along `s ↦ (s / r) • x`!
        let r := Real.sqrt (radSq2 x)
        have hr_pos : 1 / 2 < r := by
          have : (1 / 2 : ℝ) ^ 2 < radSq2 x := by linarith
          calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ < Real.sqrt (radSq2 x) := Real.sqrt_lt_sqrt (by norm_num) this
        have hr_le1 : r ≤ 1 := Real.sqrt_le_one.mpr hx
        have hr_sq : r ^ 2 = radSq2 x := Real.sq_sqrt (by unfold radSq2; positivity)
        let u : Space2 := r⁻¹ • x
        have hu_rad : radSq2 u = 1 := by
          change (r⁻¹ * x 0) ^ 2 + (r⁻¹ * x 1) ^ 2 = 1
          have : (r⁻¹ * x 0) ^ 2 + (r⁻¹ * x 1) ^ 2 = (r ^ 2)⁻¹ * radSq2 x := by unfold radSq2; ring
          rw [this, hr_sq, inv_mul_cancel₀ (by linarith)]
        have hu_abs0 : |u 0| ≤ 1 := by
          have : u 0 ^ 2 ≤ 1 := by unfold radSq2 at hu_rad; linarith [hu_rad, sq_nonneg (u 1)]
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have hu_abs1 : |u 1| ≤ 1 := by
          have : u 1 ^ 2 ≤ 1 := by unfold radSq2 at hu_rad; linarith [hu_rad, sq_nonneg (u 0)]
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have hpath_c : Continuous (fun s : ℝ => s • u) := continuous_id.smul continuous_const
        have hpath_cl : MapsTo (fun s : ℝ => s • u) (Icc r 1) ClosedDisk := fun s hs => by
          change (s * u 0) ^ 2 + (s * u 1) ^ 2 ≤ 1
          have : (s * u 0) ^ 2 + (s * u 1) ^ 2 = s ^ 2 * radSq2 u := by unfold radSq2; ring
          rw [this, hu_rad, mul_one]; nlinarith [hs.1, hs.2, hr_pos]
        have hder (s : ℝ) (hs : s ∈ Ioo r 1) :
            HasDerivAt (fun t => f (t • u)) (u 0 * df 0 (s • u) + u 1 * df 1 (s • u)) s := by
          have hmem : s • u ∈ Disk := by
            change (s * u 0) ^ 2 + (s * u 1) ^ 2 < 1
            have : (s * u 0) ^ 2 + (s * u 1) ^ 2 = s ^ 2 * radSq2 u := by unfold radSq2; ring
            rw [this, hu_rad, mul_one]; nlinarith [hs.1, hs.2, hr_pos]
          have hfd := ((hf.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hmem)).differentiableAt (by simp)
          have hp : HasDerivAt (fun t : ℝ => t • u) u s := by simpa using (hasDerivAt_id' s).smul_const u
          refine (hfd.hasFDerivAt.comp_hasDerivAt s hp).congr_deriv ?_
          have hu_dec : u = u 0 • basis2 0 + u 1 • basis2 1 := by ext c; fin_cases c <;> simp [basis2]
          conv_lhs => arg 2; rw [hu_dec]
          simp only [map_add, map_smul, smul_eq_mul]
          congr 1
          · congr 1; exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 0))
              (fderivWithin_of_mem_nhds (s := ClosedDisk) (f := f) (Filter.mem_of_superset (disk_isOpen.mem_nhds hmem) disk_sub_closed))).symm
          · congr 1; exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 1))
              (fderivWithin_of_mem_nhds (s := ClosedDisk) (f := f) (Filter.mem_of_superset (disk_isOpen.mem_nhds hmem) disk_sub_closed))).symm
        have hint_r : IntervalIntegrable (fun s => u 0 * df 0 (s • u) + u 1 * df 1 (s • u)) volume r 1 :=
          ((continuousOn_const.mul ((hdf_c 0).comp hpath_c.continuousOn hpath_cl)).add
            (continuousOn_const.mul ((hdf_c 1).comp hpath_c.continuousOn hpath_cl))).intervalIntegrable_of_Icc hr_le1
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_le1
          (hf.continuousOn.comp hpath_c.continuousOn hpath_cl) hder hint_r
        have h1_zero : f ((1 : ℝ) • u) = 0 := by rw [one_smul]; exact hw u hu_rad
        have hr_eq : r • u = x := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
        change (∫ s in r..1, u 0 * df 0 (s • u) + u 1 * df 1 (s • u)) = f ((1 : ℝ) • u) - f (r • u) at hftc
        rw [h1_zero, hr_eq, zero_sub] at hftc
        have hbd_int : ∀ s ∈ Ioc r 1, ‖u 0 * df 0 (s • u) + u 1 * df 1 (s • u)‖ ≤ 2 * max (max M0 M1) 1 := by
          intro s hs
          rw [Real.norm_eq_abs]
          have h0 : |df 0 (s • u)| ≤ max (max M0 M1) 1 :=
            ((hM0 (mem_image_of_mem _ (hpath_cl (Ioc_subset_Icc_self hs)))).trans (le_max_left _ _)).trans (le_max_left _ _)
          have h1 : |df 1 (s • u)| ≤ max (max M0 M1) 1 :=
            ((hM1 (mem_image_of_mem _ (hpath_cl (Ioc_subset_Icc_self hs)))).trans (le_max_right _ _)).trans (le_max_left _ _)
          calc |u 0 * df 0 (s • u) + u 1 * df 1 (s • u)|
              ≤ |u 0 * df 0 (s • u)| + |u 1 * df 1 (s • u)| := abs_add_le _ _
            _ = |u 0| * |df 0 (s • u)| + |u 1| * |df 1 (s • u)| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * max (max M0 M1) 1 + 1 * max (max M0 M1) 1 :=
                add_le_add (mul_le_mul hu_abs0 h0 (abs_nonneg _) zero_le_one)
                  (mul_le_mul hu_abs1 h1 (abs_nonneg _) zero_le_one)
            _ = 2 * max (max M0 M1) 1 := by ring
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := 1)
          (C := 2 * max (max M0 M1) 1) (fun s hs => hbd_int s (by rwa [uIoc_of_le hr_le1] at hs))
        rw [hftc, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr_le1)] at hnorm
        have h1mr : 1 - r ≤ 1 - radSq2 x := by rw [← hr_sq]; nlinarith [hr_pos, hr_le1]
        have hM_ge : 2 * max (max M0 M1) 1 ≤ M := by
          dsimp only [M]
          have h1 : max (max M0 M1) 1 ≤ max (max (max M0 M1) (2 * Mf0)) 1 :=
            max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
          linarith [le_max_right (max (max M0 M1) (2 * Mf0)) 1]
        exact hnorm.trans (mul_le_mul hM_ge h1mr (sub_nonneg.mpr hr_le1) hM_nn)
    · exact (hgrad_le i x hx).trans (by
        dsimp only [M]
        have h1 : max (max M0 M1) 1 ≤ max (max (max M0 M1) (2 * Mf0)) 1 :=
          max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
        linarith [le_max_right (max (max M0 M1) (2 * Mf0)) 1])
  -- Now define `φ_n(x) = η((1 - radSq2 x) * (n + 2)) * f x` (extended by `0` outside `Disk`)
  -- Since `η((1 - r²)(n+2)) = 0` for `1 - r² ≤ 1/(2(n+2))`, `φ_n` is globally `C^∞` and `IsSmoothDiskTest φ_n`!
  let φ (n : ℕ) (x : Space2) : ℝ :=
    if radSq2 x < 1 then η ((1 - radSq2 x) * ((n : ℝ) + 2)) * f x else 0
  have hφ_test (n : ℕ) : IsSmoothDiskTest (φ n) := by
    let ε : ℝ := ((n : ℝ) + 2)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have hε_lt1 : ε / 2 < 1 := by
      dsimp only [ε]; have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
      linarith
    have hvan : ∀ x : Space2, 1 - ε / 2 ≤ radSq2 x → φ n x = 0 := fun x hx => by
      dsimp only [φ]
      split_ifs with hlt
      · have harg : |(1 - radSq2 x) * ((n : ℝ) + 2)| ≤ 1 / 2 := by
          rw [abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
          have : 1 - radSq2 x ≤ ε / 2 := by linarith
          calc (1 - radSq2 x) * ((n : ℝ) + 2) ≤ (ε / 2) * ((n : ℝ) + 2) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = 1 / 2 := by dsimp only [ε]; field_simp
        rw [hη_zero _ harg, zero_mul]
      · rfl
    have hsm : ContDiff ℝ ∞ (φ n) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : radSq2 x < 1
      · have hev : φ n =ᶠ[𝓝 x] fun y => η ((1 - radSq2 y) * ((n : ℝ) + 2)) * f y := by
          filter_upwards [disk_isOpen.mem_nhds hx] with y hy
          have hyl : radSq2 y < 1 := hy
          dsimp only [φ]; rw [ite_eq_left hyl]
        exact ((hη_sm.comp ((contDiff_const.sub radSq2_contDiff).mul contDiff_const)).contDiffAt.mul
          ((hf.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx))).congr_of_eventuallyEq hev
      · have hgt : 1 - ε / 2 < radSq2 x := by linarith [not_lt.mp hx]
        have hev : φ n =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const (by unfold radSq2; fun_prop : Continuous radSq2)).mem_nhds hgt]
            with y hy using hvan y hy.le
        exact contDiffAt_const.congr_of_eventuallyEq hev
    refine ⟨hsm, Real.sqrt (1 - ε / 2), Real.sqrt_nonneg _,
      (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one, fun x hx => ?_⟩
    rw [Real.sq_sqrt (by linarith)] at hx
    exact hvan x hx
  -- Show `normL2Disk (φ n) → normL2Disk f` and `normGradL2Disk (φ n) → normGradL2Disk f` as `n → ∞`!
  have hlim_L2 : Tendsto (fun n => normL2Disk (φ n) ^ 2) atTop (𝓝 (normL2Disk f ^ 2)) := by
    have hsq (n : ℕ) : normL2Disk (φ n) ^ 2 = ∫ x in Disk, φ n x ^ 2 := by
      rw [normL2Disk_sq_eq_integral (disk_memLp_two (hφ_test n).1.continuous.continuousOn)]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by simp [Real.norm_eq_abs]
    simp_rw [hsq]
    rw [normL2Disk_sq_eq_integral (disk_memLp_two hf.continuousOn)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2) ?_
      (continuous_disk_integrable (hf.continuousOn.norm.pow 2)) ?_ ?_
    · exact fun n => ((hφ_test n).1.continuous.pow 2).aestronglyMeasurable
    · intro n; filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have hxl : radSq2 x < 1 := hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [φ]; rw [ite_eq_left hxl, mul_pow, Real.norm_eq_abs, sq_abs]
      have h1 := (hη_bd ((1 - radSq2 x) * ((n : ℝ) + 2)))
      have hsq1 : η ((1 - radSq2 x) * ((n : ℝ) + 2)) ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
      exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)).trans_eq (one_mul _)
    · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have hxl : radSq2 x < 1 := hx
      have h1mx : 0 < 1 - radSq2 x := sub_pos.mpr hxl
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ((1 - radSq2 x)⁻¹)
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp only [φ]; rw [ite_eq_left hxl]
      have hge1 : 1 ≤ |(1 - radSq2 x) * ((n : ℝ) + 2)| := by
        rw [abs_of_nonneg (mul_nonneg h1mx.le (by positivity))]
        have hlt : (1 - radSq2 x)⁻¹ < (n : ℝ) + 2 := by linarith [hN, (Nat.cast_le (α := ℝ)).mpr hn]
        have hmul := mul_le_mul_of_nonneg_left hlt.le h1mx.le
        rwa [mul_inv_cancel₀ h1mx.ne'] at hmul
      rw [hη_one _ hge1, one_mul, Real.norm_eq_abs, sq_abs]
  have hlim_Grad : Tendsto (fun n => normGradL2Disk (φ n) ^ 2) atTop (𝓝 (normGradL2Disk f ^ 2)) := by
    have hsq (n : ℕ) : normGradL2Disk (φ n) ^ 2 = ∫ x in Disk, ∑ i : Fin 2, ‖partial2 i (φ n) x‖ ^ 2 :=
      normGradL2Disk_sq_eq_classical (hφ_test n).1.contDiffOn
    simp_rw [hsq]
    rw [normGradL2Disk_sq_eq_classical hf]
    let C_dom : ℝ := 2 * (2 * M_η * M_f + M_f) ^ 2
    have : IsFiniteMeasure (volume.restrict Disk) := disk_finite
    refine tendsto_integral_of_dominated_convergence (fun _ => C_dom) ?_ (integrable_const C_dom) ?_ ?_
    · intro n
      refine (continuous_finsetSum _ fun i _ =>
        (((hφ_test n).1.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).aestronglyMeasurable
    · intro n; filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have hxl : radSq2 x < 1 := hx
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hterm (i : Fin 2) : ‖partial2 i (φ n) x‖ ^ 2 ≤ (2 * M_η * M_f + M_f) ^ 2 := by
        have hev : φ n =ᶠ[𝓝 x] fun y => η ((1 - radSq2 y) * ((n : ℝ) + 2)) * f y := by
          filter_upwards [disk_isOpen.mem_nhds hx] with y hy
          have hyl : radSq2 y < 1 := hy; dsimp only [φ]; rw [ite_eq_left hyl]
        have hd_sub : HasFDerivAt (fun y : Space2 => 1 - radSq2 y)
            (-((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) +
               (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ))) x := by
          have h0 : HasFDerivAt (fun y : Space2 => y 0 ^ 2)
              ((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ)) x := by
            simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).hasFDerivAt.pow 2
          have h1 : HasFDerivAt (fun y : Space2 => y 1 ^ 2)
              ((2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ)) x := by
            simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).hasFDerivAt.pow 2
          have hadd := h0.add h1
          have hsub := (hasFDerivAt_const (1 : ℝ) x).sub hadd
          refine hsub.congr_fderiv ?_
          ext v; simp [smul_eq_mul]
        have hd_arg : HasFDerivAt (fun y : Space2 => (1 - radSq2 y) * ((n : ℝ) + 2))
            (((n : ℝ) + 2) • (-((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) +
                (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ)))) x := by
          have h1 := hd_sub.mul_const ((n : ℝ) + 2)
          refine h1.congr_fderiv ?_; ext v; simp [smul_eq_mul]
        have hcomp_η : HasFDerivAt (fun y : Space2 => η ((1 - radSq2 y) * ((n : ℝ) + 2)))
            (deriv η ((1 - radSq2 x) * ((n : ℝ) + 2)) •
              (((n : ℝ) + 2) • (-((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) +
                  (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ))))) x := by
          have hηd := (hη_sm.differentiable (by simp) ((1 - radSq2 x) * ((n : ℝ) + 2))).hasDerivAt
          have hc := hηd.comp_hasFDerivAt x hd_arg
          refine hc.congr_fderiv ?_; ext v; simp [smul_eq_mul]
        have hdf := ((hf.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
        have hder_val : partial2 i (φ n) x =
            deriv η ((1 - radSq2 x) * ((n : ℝ) + 2)) * (-(2 * x i) * ((n : ℝ) + 2)) * f x +
            η ((1 - radSq2 x) * ((n : ℝ) + 2)) * partial2 i f x := by
          unfold partial2
          have hmul := hcomp_η.fun_mul hdf.hasFDerivAt
          rw [hev.fderiv_eq, hmul.fderiv]
          fin_cases i <;> simp [basis2, smul_eq_mul] <;> ring
        rw [hder_val, Real.norm_eq_abs]
        have hxi : |x i| ≤ 1 := by
          have hrad_lt : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
          have hx0_sq : x 0 ^ 2 ≤ 1 := by linarith [hrad_lt, sq_nonneg (x 1)]
          have hx1_sq : x 1 ^ 2 ≤ 1 := by linarith [hrad_lt, sq_nonneg (x 0)]
          fin_cases i
          · change |x 0| ≤ 1; exact abs_le.mpr ⟨by nlinarith [hx0_sq], by nlinarith [hx0_sq]⟩
          · change |x 1| ≤ 1; exact abs_le.mpr ⟨by nlinarith [hx1_sq], by nlinarith [hx1_sq]⟩
        have h1_bd : |deriv η ((1 - radSq2 x) * ((n : ℝ) + 2)) * (-(2 * x i) * ((n : ℝ) + 2)) * f x| ≤ 2 * M_η * M_f := by
          by_cases hbig : 1 < (1 - radSq2 x) * ((n : ℝ) + 2)
          · have hev1 : η =ᶠ[𝓝 ((1 - radSq2 x) * ((n : ℝ) + 2))] fun _ => (1 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hbig] with s hs
              have hs_pos : (1 : ℝ) < s := hs
              exact hη_one s (by rw [abs_of_nonneg (by linarith)]; exact hs_pos.le)
            rw [hev1.deriv_eq, deriv_const, zero_mul, zero_mul, abs_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) hM_η.1) hM_f_nn
          · push_neg at hbig
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
            have hfx := hM_f_val x (disk_sub_closed hx)
            have hη' := hM_η.2 ((1 - radSq2 x) * ((n : ℝ) + 2))
            have hMη_nn : 0 ≤ M_η := hM_η.1
            calc |deriv η _| * (2 * |x i| * ((n : ℝ) + 2)) * |f x|
                ≤ M_η * (2 * 1 * ((n : ℝ) + 2)) * (M_f * (1 - radSq2 x)) :=
                  mul_le_mul (mul_le_mul hη' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxi (by norm_num))
                    (by positivity)) (by positivity) hMη_nn) hfx (abs_nonneg _) (by positivity)
              _ = 2 * M_η * M_f * ((1 - radSq2 x) * ((n : ℝ) + 2)) := by ring
              _ ≤ 2 * M_η * M_f * 1 := mul_le_mul_of_nonneg_left hbig (mul_nonneg (mul_nonneg (by norm_num) hMη_nn) hM_f_nn)
              _ = 2 * M_η * M_f := mul_one _
        have h2_bd : |η ((1 - radSq2 x) * ((n : ℝ) + 2)) * partial2 i f x| ≤ M_f := by
          rw [abs_mul, abs_of_nonneg (hη_bd _).1]
          exact (mul_le_mul (hη_bd _).2 (hM_f_grad x hx i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have htri : |deriv η ((1 - radSq2 x) * ((n : ℝ) + 2)) * (-(2 * x i) * ((n : ℝ) + 2)) * f x +
            η ((1 - radSq2 x) * ((n : ℝ) + 2)) * partial2 i f x| ≤ 2 * M_η * M_f + M_f :=
          (abs_add_le _ _).trans (add_le_add h1_bd h2_bd)
        exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      rw [Fin.sum_univ_two]
      have h0 := hterm 0; have h1 := hterm 1
      dsimp only [C_dom]; linarith
    · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have hxl : radSq2 x < 1 := hx
      have h1mx : 0 < 1 - radSq2 x := sub_pos.mpr hxl
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (1 - radSq2 x)⁻¹)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hgt1 : 1 < (1 - radSq2 x) * ((n : ℝ) + 2) := by
        have hlt : 2 * (1 - radSq2 x)⁻¹ < (n : ℝ) + 2 := by linarith [hN, (Nat.cast_le (α := ℝ)).mpr hn]
        have := mul_lt_mul_of_pos_left hlt h1mx
        rw [← mul_assoc, mul_comm (1 - radSq2 x) 2, mul_assoc, mul_inv_cancel₀ h1mx.ne', mul_one] at this
        linarith
      have hev : φ n =ᶠ[𝓝 x] f := by
        have hopen_nbhd : IsOpen {y : Space2 | radSq2 y < 1 ∧ 1 < (1 - radSq2 y) * ((n : ℝ) + 2)} :=
          disk_isOpen.inter (isOpen_lt continuous_const
            ((continuous_const.sub radSq2_contDiff.continuous).mul continuous_const))
        filter_upwards [hopen_nbhd.mem_nhds ⟨hx, hgt1⟩] with y hy
        have hyl : radSq2 y < 1 := hy.1
        dsimp only [φ]; rw [ite_eq_left hyl]
        have hge : 1 ≤ |(1 - radSq2 y) * ((n : ℝ) + 2)| := by
          rw [abs_of_nonneg (by linarith [hy.2])]; exact hy.2.le
        rw [hη_one _ hge, one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold partial2; rw [hev.fderiv_eq]
  -- Pass to the limit in `lambda1Disk * normL2Disk (φ n) ^ 2 ≤ normGradL2Disk (φ n) ^ 2`!
  have hray (n : ℕ) : lambda1Disk * normL2Disk (φ n) ^ 2 ≤ normGradL2Disk (φ n) ^ 2 := by
    by_cases h0 : normL2Disk (φ n) = 0
    · rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero]; exact sq_nonneg _
    · have hpos : 0 < normL2Disk (φ n) ^ 2 := sq_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))
      have hmem : normGradL2Disk (φ n) ^ 2 / normL2Disk (φ n) ^ 2 ∈
          { q : ℝ | ∃ ψ : Space2 → ℝ, IsSmoothDiskTest ψ ∧ normL2Disk ψ ≠ 0 ∧
            q = normGradL2Disk ψ ^ 2 / normL2Disk ψ ^ 2 } := ⟨φ n, hφ_test n, h0, rfl⟩
      have hbdd : BddBelow { q : ℝ | ∃ ψ : Space2 → ℝ, IsSmoothDiskTest ψ ∧ normL2Disk ψ ≠ 0 ∧
          q = normGradL2Disk ψ ^ 2 / normL2Disk ψ ^ 2 } :=
        ⟨0, fun q hq => by rcases hq with ⟨ψ, _, _, rfl⟩; positivity⟩
      have hle : lambda1Disk ≤ normGradL2Disk (φ n) ^ 2 / normL2Disk (φ n) ^ 2 := csInf_le hbdd hmem
      exact (le_div_iff₀ hpos).mp hle
  exact le_of_tendsto_of_tendsto (hlim_L2.const_mul lambda1Disk) hlim_Grad (Eventually.of_forall hray)

/-- Vector-valued 2D Poincaré inequality on `Disk`: `λ₁(D) ‖u‖² ≤ ‖∇ u‖²` for `u|_{∂D} = 0`. -/
theorem disk_poincare_vec {u : Space2 → Space2} (hu : ContDiffOn ℝ ∞ u ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → u x = 0) :
    lambda1Disk * normL2Disk u ^ 2 ≤ normGradL2Disk u ^ 2 := by
  have hc (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => u x j) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  have hwj (j : Fin 2) : ∀ x : Space2, radSq2 x = 1 → u x j = 0 := fun x hx => by rw [hw x hx]; rfl
  have hp0 := disk_poincare_scalar (hc 0) (hwj 0)
  have hp1 := disk_poincare_scalar (hc 1) (hwj 1)
  have hL2 : normL2Disk u ^ 2 = normL2Disk (fun x => u x 0) ^ 2 + normL2Disk (fun x => u x 1) ^ 2 := by
    rw [normL2Disk_sq_eq_integral (disk_memLp_two hu.continuousOn),
      normL2Disk_sq_eq_integral (disk_memLp_two (hc 0).continuousOn),
      normL2Disk_sq_eq_integral (disk_memLp_two (hc 1).continuousOn)]
    change (∫ x, ‖u x‖ ^ 2 ∂diskMeasure) = (∫ x, ‖u x 0‖ ^ 2 ∂diskMeasure) + ∫ x, ‖u x 1‖ ^ 2 ∂diskMeasure
    have h0i : Integrable (fun x => ‖u x 0‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((hc 0).continuousOn.norm.pow 2)
    have h1i : Integrable (fun x => ‖u x 1‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((hc 1).continuousOn.norm.pow 2)
    rw [← integral_add h0i h1i]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hGrad : normGradL2Disk u ^ 2 = normGradL2Disk (fun x => u x 0) ^ 2 + normGradL2Disk (fun x => u x 1) ^ 2 := by
    rw [normGradL2Disk_sq_eq_classical hu, normGradL2Disk_sq_eq_classical (hc 0), normGradL2Disk_sq_eq_classical (hc 1)]
    have hi (j : Fin 2) : Integrable (fun x => ∑ i : Fin 2, ‖partial2 i (fun y => u y j) x‖ ^ 2) diskMeasure :=
      integrable_finsetSum _ fun i _ =>
        (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv (hc j) i).2.1.aestronglyMeasurable).mp
          (disk_classical_weakDeriv (hc j) i).2.1
    change (∫ x, ∑ i : Fin 2, ‖partial2 i u x‖ ^ 2 ∂diskMeasure) =
      (∫ x, ∑ i : Fin 2, ‖partial2 i (fun y => u y 0) x‖ ^ 2 ∂diskMeasure) +
      (∫ x, ∑ i : Fin 2, ‖partial2 i (fun y => u y 1) x‖ ^ 2 ∂diskMeasure)
    rw [← integral_add (hi 0) (hi 1)]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => ?_
    have hd := ((hu.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hcomp (i j : Fin 2) : partial2 i u x j = partial2 i (fun y => u y j) x := by
      unfold partial2
      have := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) this.symm
    simp only [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, hcomp]
    ring
  rw [hL2, hGrad]; linarith

end PipePoiseuille
