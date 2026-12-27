-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskAnalysis
import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

private lemma disk_time_parts_aux {Tmax b c : ℝ} {f : ℝ → Space2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => f p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hwall : ∀ t ∈ Ioo 0 Tmax, ∀ y : Space2, radSq2 y = 1 → f t y = 0)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c < Tmax) :
    IntegrableOn (fun t => ∫ y in Disk, deriv (fun s => f s y) t * (-lap2R (f t) y)) (Ioo b c) ∧
    ∫ t in Ioo b c, ∫ y in Disk, deriv (fun s => f s y) t * (-lap2R (f t) y) =
      (normGradL2Disk (f c) ^ 2 - normGradL2Disk (f b) ^ 2) / 2 := by
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk) := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let ft : ℝ × Space2 → ℝ := fun q => fderivWithin ℝ (fun p : ℝ × Space2 => f p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk) q (1, 0)
  let fx (i : Fin 2) : ℝ × Space2 → ℝ := fun q => fderivWithin ℝ (fun p : ℝ × Space2 => f p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk) q (0, basis2 i)
  let ftx (i : Fin 2) : ℝ × Space2 → ℝ := fun q => fderivWithin ℝ (fx i) (Ioo 0 Tmax ×ˢ ClosedDisk) q (1, 0)
  let fxx (i : Fin 2) : ℝ × Space2 → ℝ := fun q => fderivWithin ℝ (fx i) (Ioo 0 Tmax ×ˢ ClosedDisk) q (0, basis2 i)
  have hft_sm : ContDiffOn ℝ ∞ ft (Ioo 0 Tmax ×ˢ ClosedDisk) := (hf.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hfx_sm (i : Fin 2) : ContDiffOn ℝ ∞ (fx i) (Ioo 0 Tmax ×ˢ ClosedDisk) := (hf.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hftx_sm (i : Fin 2) : ContDiffOn ℝ ∞ (ftx i) (Ioo 0 Tmax ×ˢ ClosedDisk) := ((hfx_sm i).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hfxx_sm (i : Fin 2) : ContDiffOn ℝ ∞ (fxx i) (Ioo 0 Tmax ×ˢ ClosedDisk) := ((hfx_sm i).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  -- Restrict the joint derivative to one coordinate at a time. Time slices include the wall.
  have htime {g : ℝ × Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo 0 Tmax ×ˢ ClosedDisk))
      (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ ClosedDisk) :
      HasDerivAt (fun s => g (s, y))
        (fderivWithin ℝ g (Ioo 0 Tmax ×ˢ ClosedDisk) (t, y) (1, 0)) t := by
    have hd := (hg.differentiableOn (by simp) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt
    have hp : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y)
    have hmem : ∀ᶠ s in 𝓝 t, (s, y) ∈ Ioo 0 Tmax ×ˢ ClosedDisk := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ⟨hs, hy⟩
    exact hd.comp_hasDerivAt (f := fun s : ℝ => (s, y)) t hp hmem
  have hspace {g : ℝ × Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo 0 Tmax ×ˢ ClosedDisk))
      (i : Fin 2) (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      partial2 i (fun z => g (t, z)) y =
        fderivWithin ℝ g (Ioo 0 Tmax ×ˢ ClosedDisk) (t, y) (0, basis2 i) := by
    have hd := (hg.differentiableOn (by simp) (t, y) ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
    have hp := HasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) t y) (hasFDerivAt_id y)
    have hcomp := hd.comp_hasFDerivAt y hp
      ((disk_isOpen.eventually_mem hy).mono fun z hz => ⟨ht, disk_sub_closed hz⟩)
    exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hcomp.fderiv
  have hft_eq (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      ft (t, y) = deriv (fun s => f s y) t :=
    (htime hf t ht y (disk_sub_closed hy)).deriv.symm
  have hfx_eq (i : Fin 2) (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      fx i (t, y) = partial2 i (f t) y :=
    (hspace hf i t ht y hy).symm
  have hft_wall (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : radSq2 y = 1) :
      ft (t, y) = 0 := by
    apply (htime hf t ht y hy.le).unique
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ht).mono fun s hs => hwall s hs y hy)
  -- Evaluate the symmetric second derivative on the space and time directions.
  have hschwarz (i : Fin 2) (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      partial2 i (fun z => ft (t, z)) y = ftx i (t, y) := by
    let S := Ioo 0 Tmax ×ˢ ClosedDisk
    let F : ℝ × Space2 → ℝ := fun p => f p.1 p.2
    have hp : (t, y) ∈ S := ⟨ht, disk_sub_closed hy⟩
    have hint : (t, y) ∈ interior S := mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds
        (show (t, y) ∈ Ioo 0 Tmax ×ˢ Disk from ⟨ht, hy⟩)) (Set.prod_mono Subset.rfl disk_sub_closed))
    have hsym := (hf (t, y) hp).isSymmSndFDerivWithinAt (by simp) htu (subset_closure hint) hp
    have hdd := ((hf.fderivWithin htu (m := ∞) (by simp)).differentiableOn
      (by simp) (t, y) hp).hasFDerivWithinAt
    have happ (v w : ℝ × Space2) :
        fderivWithin ℝ (fun p => fderivWithin ℝ F S p w) S (t, y) v =
          fderivWithin ℝ (fderivWithin ℝ F S) S (t, y) v w := by
      have hclm := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasFDerivWithinAt (t, y) hdd
      exact congrArg (fun L : (ℝ × Space2) →L[ℝ] ℝ => L v) (hclm.fderivWithin (htu _ hp))
    rw [hspace hft_sm i t ht y hy]
    exact (happ (0, basis2 i) (1, 0)).trans
      ((hsym.eq _ _).trans (happ (1, 0) (0, basis2 i)).symm)
  -- Green's identity at each `t ∈ Ioo 0 Tmax`: `∫_D ft * (-lap2R f) = ∫_D ∑_i fx_i * ftx_i`!
  have hgreen (t : ℝ) (ht : t ∈ Ioo 0 Tmax) :
      (∫ y in Disk, deriv (fun s => f s y) t * (-lap2R (f t) y)) =
        ∫ y in Disk, (fx 0 (t, y) * ftx 0 (t, y) + fx 1 (t, y) * ftx 1 (t, y)) := by
    have hft_s : ContDiffOn ℝ ∞ (fun y => ft (t, y)) ClosedDisk := hft_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
    let V : Space2 → Space2 := fun y => mkSpace2 (ft (t, y) * fx 0 (t, y)) (ft (t, y) * fx 1 (t, y))
    have hV : ContDiffOn ℝ ∞ V ClosedDisk := by
      have hfx_s (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => fx i (t, y)) ClosedDisk :=
        (hfx_sm i).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
      have he : V = fun y => (ft (t, y) * fx 0 (t, y)) • basis2 0 + (ft (t, y) * fx 1 (t, y)) • basis2 1 := by
        funext y; ext j; fin_cases j <;> simp [V, mkSpace2, basis2]
      rw [he]; exact ((hft_s.mul (hfx_s 0)).smul contDiffOn_const).add ((hft_s.mul (hfx_s 1)).smul contDiffOn_const)
    have hdiv0 : ∫ y in Disk, div2R V y = 0 := by
      rw [disk_div_theorem hV]
      apply setIntegral_eq_zero_of_forall_eq_zero; intro θ _
      have h1 : ft (t, diskPt 1 θ) = 0 := hft_wall t ht _ (by change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1; nlinarith [Real.sin_sq_add_cos_sq θ])
      simp [V, mkSpace2, h1]
    have hdiv_eq : ∀ y ∈ Disk, div2R V y =
        (fx 0 (t, y) * ftx 0 (t, y) + fx 1 (t, y) * ftx 1 (t, y)) + ft (t, y) * lap2R (f t) y := by
      intro y hy
      have hnb := disk_isOpen.mem_nhds hy
      have hdt := ((hft_s.mono disk_sub_closed).contDiffAt hnb).differentiableAt (by simp)
      have hdx (i : Fin 2) : DifferentiableAt ℝ (fun z => fx i (t, z)) y :=
        ((((hfx_sm i).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨ht, hz⟩).mono disk_sub_closed).contDiffAt hnb).differentiableAt (by simp)
      have hpart (i : Fin 2) : partial2 i (fun z => V z i) y = ftx i (t, y) * fx i (t, y) + ft (t, y) * partial2 i (partial2 i (f t)) y := by
        have he_i : (fun z => V z i) = fun z => ft (t, z) * fx i (t, z) := funext fun z => by fin_cases i <;> simp [V, mkSpace2]
        have hev : (fun z => fx i (t, z)) =ᶠ[𝓝 y] partial2 i (f t) := by
          filter_upwards [hnb] with z hz using hfx_eq i t ht z hz
        rw [he_i]
        unfold partial2
        rw [fderiv_fun_mul hdt (hdx i), add_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, hev.fderiv_eq]
        change ft (t, y) * partial2 i (partial2 i (f t)) y +
          fx i (t, y) * partial2 i (fun z => ft (t, z)) y = _
        rw [hschwarz i t ht y hy]
        exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))
      unfold div2R lap2R; rw [Fin.sum_univ_two, Fin.sum_univ_two, hpart 0, hpart 1]; ring
    have hi1 : Integrable (fun y => fx 0 (t, y) * ftx 0 (t, y) + fx 1 (t, y) * ftx 1 (t, y)) diskMeasure :=
      continuous_disk_integrable ((((hfx_sm 0).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩).mul
        ((hftx_sm 0).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩)).add
        (((hfx_sm 1).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩).mul
        ((hftx_sm 1).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩)))
    have hi2 : Integrable (fun y => ft (t, y) * lap2R (f t) y) diskMeasure := by
      have h1 : Integrable (fun y => ft (t, y) * (fxx 0 (t, y) + fxx 1 (t, y))) diskMeasure :=
        continuous_disk_integrable (hft_s.continuousOn.mul
          (((hfxx_sm 0).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩).add
           ((hfxx_sm 1).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩)))
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      congr 1; unfold lap2R; rw [Fin.sum_univ_two]
      have h2 (i : Fin 2) : fxx i (t, y) = partial2 i (partial2 i (f t)) y := by
        have hev : (fun z => fx i (t, z)) =ᶠ[𝓝 y] partial2 i (f t) := by
          filter_upwards [disk_isOpen.mem_nhds hy] with z hz using hfx_eq i t ht z hz
        exact (hspace (hfx_sm i) i t ht y hy).symm.trans
          (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) (hev.fderiv_eq (𝕜 := ℝ)))
      rw [h2 0, h2 1]
    have hsum : (∫ y in Disk, (fx 0 (t, y) * ftx 0 (t, y) + fx 1 (t, y) * ftx 1 (t, y)) + ft (t, y) * lap2R (f t) y) = 0 :=
      (setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => (hdiv_eq y hy).symm).trans hdiv0
    change (∫ y, ((fx 0 (t, y) * ftx 0 (t, y) + fx 1 (t, y) * ftx 1 (t, y)) + ft (t, y) * lap2R (f t) y) ∂diskMeasure) = 0 at hsum
    rw [integral_add hi1 hi2] at hsum
    have hrew : (∫ y in Disk, deriv (fun s => f s y) t * (-lap2R (f t) y)) = -(∫ y in Disk, ft (t, y) * lap2R (f t) y) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
      rw [← hft_eq t ht y hy]; ring
    rw [hrew]; change (∫ y in Disk, (fx 0 (t, y) * ftx 0 (t, y) + fx 1 (t, y) * ftx 1 (t, y))) +
      (∫ y in Disk, ft (t, y) * lap2R (f t) y) = 0 at hsum
    linarith only [hsum]
  -- Integrability on the compact cylinder gives the time integral and permits Fubini.
  have hsub_bc : Icc b c ×ˢ ClosedDisk ⊆ Ioo 0 Tmax ×ˢ ClosedDisk :=
    Set.prod_mono (fun s hs => ⟨hb.trans_le hs.1, hs.2.trans_lt hc⟩) Subset.rfl
  have hint_prod : Integrable (fun q : ℝ × Space2 => fx 0 q * ftx 0 q + fx 1 q * ftx 1 q)
      ((volume.restrict (Ioo b c)).prod (volume.restrict Disk)) := by
    have hcont : ContinuousOn (fun q : ℝ × Space2 => fx 0 q * ftx 0 q + fx 1 q * ftx 1 q) (Icc b c ×ˢ ClosedDisk) :=
      ((((hfx_sm 0).continuousOn.mul (hftx_sm 0).continuousOn).add
        ((hfx_sm 1).continuousOn.mul (hftx_sm 1).continuousOn)).mono hsub_bc)
    rw [Measure.prod_restrict]
    exact (hcont.integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)
  have heq : EqOn (fun t => ∫ y in Disk, deriv (fun s => f s y) t * (-lap2R (f t) y))
      (fun t => ∫ y in Disk, (fx 0 (t, y) * ftx 0 (t, y) + fx 1 (t, y) * ftx 1 (t, y)))
      (Ioo b c) := fun t ht => hgreen t ⟨hb.trans ht.1, ht.2.trans hc⟩
  refine ⟨IntegrableOn.congr_fun hint_prod.integral_prod_left heq.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
  have hftc_y (y : Space2) (hy : y ∈ Disk) :
      (∫ t in Ioo b c, (fx 0 (t, y) * ftx 0 (t, y) + fx 1 (t, y) * ftx 1 (t, y))) =
        ((fx 0 (c, y) ^ 2 + fx 1 (c, y) ^ 2) - (fx 0 (b, y) ^ 2 + fx 1 (b, y) ^ 2)) / 2 := by
    have hder (t : ℝ) (ht : t ∈ Ioo b c) :
        HasDerivAt (fun s => (fx 0 (s, y) ^ 2 + fx 1 (s, y) ^ 2) / 2)
          (fx 0 (t, y) * ftx 0 (t, y) + fx 1 (t, y) * ftx 1 (t, y)) t := by
      have ht_tm : t ∈ Ioo 0 Tmax := ⟨hb.trans ht.1, ht.2.trans hc⟩
      have hd (i : Fin 2) : HasDerivAt (fun s => fx i (s, y)) (ftx i (t, y)) t :=
        htime (hfx_sm i) t ht_tm y (disk_sub_closed hy)
      have hsq := (((hd 0).pow 2).add ((hd 1).pow 2)).div_const 2
      refine hsq.congr_deriv ?_; ring
    have hc_fn : ContinuousOn (fun s => (fx 0 (s, y) ^ 2 + fx 1 (s, y) ^ 2) / 2) (Icc b c) :=
      (((((hfx_sm 0).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨⟨hb.trans_le hs.1, hs.2.trans_lt hc⟩, disk_sub_closed hy⟩).pow 2).add
        (((hfx_sm 1).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨⟨hb.trans_le hs.1, hs.2.trans_lt hc⟩, disk_sub_closed hy⟩).pow 2)).div_const 2)
    have hint_t : IntervalIntegrable (fun s => fx 0 (s, y) * ftx 0 (s, y) + fx 1 (s, y) * ftx 1 (s, y)) volume b c :=
      ((((hfx_sm 0).continuousOn.mul (hftx_sm 0).continuousOn).add
        ((hfx_sm 1).continuousOn.mul (hftx_sm 1).continuousOn)).comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨⟨hb.trans_le hs.1, hs.2.trans_lt hc⟩, disk_sub_closed hy⟩).intervalIntegrable_of_Icc hbc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc hc_fn hder hint_t
    rw [intervalIntegral.integral_of_le hbc, integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc, sub_div]
  rw [setIntegral_congr_fun disk_isOpen.measurableSet hftc_y]
  have hgrad_at (t : ℝ) (ht : t ∈ Ioo 0 Tmax) :
      (∫ y in Disk, (fx 0 (t, y) ^ 2 + fx 1 (t, y) ^ 2)) = normGradL2Disk (f t) ^ 2 := by
    have hf_s : ContDiffOn ℝ ∞ (f t) ClosedDisk := hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
    rw [normGradL2Disk_sq_eq_classical hf_s]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
    rw [Fin.sum_univ_two, hfx_eq 0 t ht y hy, hfx_eq 1 t ht y hy, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hi_c : Integrable (fun y => fx 0 (c, y) ^ 2 + fx 1 (c, y) ^ 2) diskMeasure :=
    continuous_disk_integrable ((((hfx_sm 0).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨⟨hb.trans_le hbc, hc⟩, hy⟩).pow 2).add
      (((hfx_sm 1).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨⟨hb.trans_le hbc, hc⟩, hy⟩).pow 2))
  have hi_b : Integrable (fun y => fx 0 (b, y) ^ 2 + fx 1 (b, y) ^ 2) diskMeasure :=
    continuous_disk_integrable ((((hfx_sm 0).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨⟨hb, hbc.trans_lt hc⟩, hy⟩).pow 2).add
      (((hfx_sm 1).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨⟨hb, hbc.trans_lt hc⟩, hy⟩).pow 2))
  unfold diskMeasure at hi_c hi_b
  rw [integral_div, integral_sub hi_c hi_b, hgrad_at c ⟨hb.trans_le hbc, hc⟩, hgrad_at b ⟨hb, hbc.trans_lt hc⟩]

/-- The spatial integral in the Dirichlet energy identity is integrable in time. -/
lemma disk_time_parts_integrable {Tmax b c : ℝ} {f : ℝ → Space2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => f p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hwall : ∀ t ∈ Ioo 0 Tmax, ∀ y : Space2, radSq2 y = 1 → f t y = 0)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c < Tmax) :
    IntegrableOn (fun t => ∫ y in Disk, deriv (fun s => f s y) t * (-lap2R (f t) y)) (Ioo b c) :=
  (disk_time_parts_aux hf hwall hb hbc hc).1

/-- Time-derivative identity for Dirichlet energy on the disk:
`∫_b^c ∫_D inner (∂_t f) (-Δ f) = (‖∇ f(c)‖² - ‖∇ f(b)‖²) / 2` for jointly smooth `f` vanishing on `∂D`. -/
lemma disk_time_parts_scalar {Tmax b c : ℝ} {f : ℝ → Space2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => f p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hwall : ∀ t ∈ Ioo 0 Tmax, ∀ y : Space2, radSq2 y = 1 → f t y = 0)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c < Tmax) :
    ∫ t in Ioo b c, ∫ y in Disk, deriv (fun s => f s y) t * (-lap2R (f t) y) =
      (normGradL2Disk (f c) ^ 2 - normGradL2Disk (f b) ^ 2) / 2 :=
  (disk_time_parts_aux hf hwall hb hbc hc).2

end PipePoiseuille
