-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskScaling
public import PipePoiseuille.Proofs.DiskTimeParts

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace


/-! We test each mean equation in the spatial Hilbert space before integrating in time.
The projection is needed only in the roll equation. -/

private lemma disk_young {ν : ℝ} (hn : 0 < ν) (x d : ℝ) :
    x * d ≤ (ν / 8) * d ^ 2 + (2 / ν) * x ^ 2 := by
  field_simp
  linarith only [sq_nonneg (ν * d - 4 * x)]

lemma disk_slice_loss {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν K α B X Y : ℝ} (hn : 0 < ν) (hk : 13 ≤ K) (ha : 0 ≤ α) (ha' : α ≤ ν / 4)
    (hb : 0 ≤ B) (d l w n p b test : E)
    (hell : B ≤ K * ‖test‖) (hdiff : inner ℝ l test = ‖test‖ ^ 2)
    (hw : ‖w‖ ^ 2 ≤ inner ℝ w test) (hp : inner ℝ p test = 0)
    (hadv : ‖n‖ ≤ 13 * (ν / (8 * K ^ 3)) * B)
    (hx : ‖b - (d + ν • l - α • w + n + p)‖ ≤ X) (hy : ‖b‖ ≤ Y) :
    inner ℝ d test + (ν / (4 * K ^ 2)) * B ^ 2 ≤ (2 / ν) * (X ^ 2 + Y ^ 2) := by
  have hk0 : 0 < K := by linarith only [hk]
  have hd := norm_nonneg test
  have hw' : ‖w‖ ≤ ‖test‖ := by
    rcases (norm_nonneg w).eq_or_lt with h|h
    · exact h.symm.le.trans hd
    apply le_of_mul_le_mul_left _ h
    rw [← sq]
    exact hw.trans (real_inner_le_norm _ _)
  have hwB : α * inner ℝ w test ≤ ν / 4 * ‖test‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hw' hd).trans_eq (sq _).symm)) ha).trans
        (mul_le_mul_of_nonneg_right ha' (sq_nonneg _))
  have hcoef : 13 * (ν / (8 * K ^ 3)) * K ≤ ν / 4 := by
    field_simp
    nlinarith only [hk, sq_nonneg (K - 13)]
  have hnB : ‖n‖ ≤ ν / 4 * ‖test‖ :=
    hadv.trans ((mul_le_mul_of_nonneg_left hell (by positivity)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hcoef hd)))
  have hnI := (neg_le_abs (inner ℝ n test)).trans ((abs_real_inner_le_norm n test).trans
    (mul_le_mul_of_nonneg_right hnB hd))
  have hfI := (neg_le_abs (inner ℝ (b - (d + ν • l - α • w + n + p)) test)).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx hd))
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hp, hdiff] at hfI
  have hbI := (real_inner_le_norm b test).trans (mul_le_mul_of_nonneg_right hy hd)
  have hpen : ν / (4 * K ^ 2) * B ^ 2 ≤ ν / 4 * ‖test‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hell 2) (by positivity : 0 ≤ ν / (4 * K ^ 2))).trans_eq ?_
    field_simp
  linarith only [hpen, hfI, hnI, hwB, hbI, disk_young hn X ‖test‖, disk_young hn Y ‖test‖]

lemma disk_trans_small {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F] {u : Space2 → Space2} {v : Space2 → F}
    {ν K : ℝ} (hu : ContDiffOn ℝ ∞ u ClosedDisk) (huw : ∀ x : Space2, radSq2 x = 1 → u x = 0)
    (hv : ContDiffOn ℝ ∞ v ClosedDisk) (hs : normH1Disk u ≤ ν / (8 * K ^ 3)) :
    ‖(disk_transport_mem hu hv).toLp _‖ ≤ 13 * (ν / (8 * K ^ 3)) * normH2Disk v := by
  rw [Lp.norm_toLp]
  exact (disk_advect_L2_le hu huw hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (Real.sqrt_nonneg _))

lemma disk_lift_mem_le {u : Space2 → Space2} (hu : ContDiffOn ℝ ∞ u ClosedDisk) :
    let b := fun y : Space2 => 2 * (y 0 * u y 0 + y 1 * u y 1)
    MemLp b 2 diskMeasure ∧ normL2Disk b ≤ 2 * normH2Disk u := by
  intro b
  have he : b = fun y => 2 * inner ℝ (u y) y := by
    funext y
    simp [b, PiLp.inner_apply, Fin.sum_univ_two]
  have hc : ContinuousOn b ClosedDisk := by
    rw [he]; exact continuousOn_const.mul (hu.continuousOn.inner continuousOn_id)
  have hb := disk_memLp_two hc
  refine ⟨hb, ?_⟩
  have hle : normL2Disk b ≤ normL2Disk (fun y => (2 : ℝ) • u y) := by
    apply ENNReal.toReal_mono (show eLpNorm (fun y => (2 : ℝ) • u y) 2 diskMeasure ≠ ⊤ from
      ((disk_memLp_two hu.continuousOn).const_smul (2 : ℝ)).eLpNorm_ne_top)
    apply eLpNorm_mono_ae hb.aestronglyMeasurable
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    have hy' : ‖y‖ ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, one_pow]
      exact disk_sub_closed hy
    rw [he, norm_mul, norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hy')) (norm_nonneg _)
  rw [disk_norm_smul (show (0 : ℝ) ≤ 2 by norm_num)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left
    ((show normL2Disk u ≤ normH1Disk u from Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))) (by norm_num))

end PipePoiseuille
