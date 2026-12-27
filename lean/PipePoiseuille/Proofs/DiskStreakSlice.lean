-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskSliceLoss

/-! # The scalar streak estimate at a fixed time -/

public section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

/-- At each interior time the scalar time derivative is square integrable on the disk. -/
lemma disk_scalar_time_mem {Tmax t : ℝ} {z : ℝ → Space2 → ℝ}
    (hz : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => z p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk))
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    MemLp (fun y => deriv (fun s => z s y) t) 2 diskMeasure := by
  let U := Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk
  let Z (p : ℝ × Space2) := z p.1 p.2
  have hu : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  have hsm : ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ Z U p (1, 0)) U :=
    (hz.fderivWithin hu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hv : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ Z U (t, y) (1, 0)) ClosedDisk :=
    hsm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  apply disk_memLp_two
  refine hv.continuousOn.congr ?_
  intro y hy
  have hline : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt
  have hpath : ∀ᶠ s in 𝓝 t, (s, y) ∈ U := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ⟨hs, hy⟩
  exact ((hz.differentiableOn (by simp) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt.comp_hasDerivAt
    t hline hpath).deriv

/-- Test the streak equation against the negative Laplacian of the streak. -/
theorem disk_streak_slice {ν α K X Y : ℝ} {z : Space2 → ℝ} {h m : Space2 → Space2}
    {d f : Space2 → ℝ}
    (hn : 0 < ν) (hk : 13 ≤ K) (ha : 0 ≤ α) (ha' : α ≤ ν / 4) (hl : 1 ≤ lambda1Disk)
    (hz : ContDiffOn ℝ ∞ z ClosedDisk) (hzw : ∀ y : Space2, radSq2 y = 1 → z y = 0)
    (hh : ContDiffOn ℝ ∞ h ClosedDisk)
    (hm : ContDiffOn ℝ ∞ m ClosedDisk) (hmw : ∀ y : Space2, radSq2 y = 1 → m y = 0)
    (hms : normH1Disk m ≤ ν / (8 * K ^ 3)) (hd : MemLp d 2 diskMeasure)
    (hx : normL2Disk f ≤ X) (hy : 2 * normH2Disk h ≤ Y)
    (he : ∀ y ∈ Disk, d y + ν * (-lap2R z y) - α * z y =
        2 * (y 0 * h y 0 + y 1 * h y 1) - f y - (∑ i : Fin 2, m y i • partial2 i z y)) :
    (∫ y in Disk, d y * (-lap2R z y)) + (ν / (4 * K ^ 2)) * normH2Disk z ^ 2 ≤
      (2 / ν) * (X ^ 2 + Y ^ 2) := by
  have hz2 := disk_memLp_two hz.continuousOn
  have hlap := disk_lap_mem hz
  have htr := disk_transport_mem hm hz
  obtain ⟨hb, hb_le⟩ := disk_lift_mem_le hh
  let l := hlap.neg.toLp _
  have htest {g : Space2 → ℝ} (hg : MemLp g 2 diskMeasure) :
      inner ℝ (hg.toLp g) l = ∫ y in Disk, g y * (-lap2R z y) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hlap.neg.coeFn_toLp] with y hgy hly
    rw [hgy, show l y = -lap2R z y from hly, Real.inner_apply, mul_comm]
  rw [← htest hd]
  refine disk_slice_loss hn hk ha ha' (B := normH2Disk z) (Real.sqrt_nonneg _)
    (hd.toLp _) l (hz2.toLp _) (htr.toLp _) 0 (hb.toLp _) l
    ?_ (real_inner_self_eq_norm_sq _) ?_ (inner_zero_left _)
    (disk_trans_small hm hmw hz hms) ?_ ?_
  · have hl_norm : ‖l‖ = normL2Disk (lap2R z) := by
      rw [show l = -hlap.toLp _ from hlap.toLp_neg, norm_neg]
      exact Lp.norm_toLp _ _
    rw [hl_norm]
    refine (disk_H2_le_sqrt3_lap hz hzw hl).trans
      (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    exact (show Real.sqrt 3 ≤ 13 from Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans hk
  · have hwork : inner ℝ (hz2.toLp z) l = normGradL2Disk z ^ 2 := by
      rw [htest]
      have heq : (fun y => z y * (-lap2R z y)) = fun y => -(lap2R z y * z y) := by
        funext y
        rw [mul_neg, mul_comm]
      rw [heq, integral_neg, disk_lap_work_zero_scalar hz hzw, neg_neg]
    rw [hwork, show ‖hz2.toLp z‖ = normL2Disk z from Lp.norm_toLp _ _]
    exact (le_mul_of_one_le_left (sq_nonneg _) hl).trans (disk_poincare_scalar hz hzw)
  · -- The residual has representative f almost everywhere on the disk.
    rw [add_zero, Lp.norm_def]
    refine (normL2Disk_congr_ae ?_).le.trans hx
    have hr := hb.sub (((hd.add (hlap.neg.const_smul ν)).sub (hz2.const_smul α)).add htr)
    refine hr.coeFn_toLp.trans ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy'
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      he y hy', sub_add_cancel, sub_sub_cancel]
  · rw [Lp.norm_toLp]
    exact hb_le.trans hy

end PipePoiseuille
