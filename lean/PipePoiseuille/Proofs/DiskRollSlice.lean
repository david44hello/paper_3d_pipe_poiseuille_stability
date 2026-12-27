-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskSliceLoss
public import PipePoiseuille.Proofs.DiskDivCommute
public import PipePoiseuille.Proofs.DiskStokesLift

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace


/-! Test the horizontal equation by the projected negative Laplacian on each
positive time slice. Both velocity and its time derivative have zero trace,
so projecting the test leaves their pairings unchanged. -/

private lemma closed_lap_div {w : Space2 → Space2} (hw : ContDiffOn ℝ ∞ w ClosedDisk)
    (hd : ∀ y ∈ Disk, div2R w y = 0) :
    ∀ y ∈ Disk, div2R (negLap2RVecClosed w) y = 0 := by
  intro y hy
  have hi (i : Fin 2) : partial2 i (fun z => negLap2RVecClosed w z i) y =
      -partial2 i (fun z => lap2RVec w z i) y := by
    have he : (fun z => negLap2RVecClosed w z i) =ᶠ[𝓝 y] fun z => -(lap2RVec w z i) := by
      filter_upwards [disk_isOpen.mem_nhds hy] with z hz
      rw [negLap2RVecClosed_eq hw hz]; rfl
    unfold partial2
    rw [he.fderiv_eq, fderiv_fun_neg]; rfl
  unfold div2R
  simp_rw [hi, Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr (disk_div_neg_lap hw hd hy)

def diskRollWork (d w : Space2 → Space2) : ℝ :=
  ∑ j : Fin 2, ∫ y in Disk, d y j * (-lap2R (fun z => w z j) y)

private lemma roll_pair {w v : Space2 → Space2}
    (hw : ContDiffOn ℝ ∞ w ClosedDisk)
    (hv : ContDiffOn ℝ ∞ v ClosedDisk)
    (hdiv : ∀ x ∈ Disk, div2R v x = 0)
    (hwall : ∀ x : Space2, radSq2 x = 1 → v x = 0) :
    inner ℝ ((disk_memLp_two hv.continuousOn).toLp v)
      (diskLeray ((disk_memLp_two (negLap2RVecClosed_smooth hw).continuousOn).toLp
        (negLap2RVecClosed w))) = diskRollWork v w := by
  rw [diskLeray, inner_sub_right, inner_zeroBC_divFree_harmProj hv hdiv hwall,
    sub_zero, L2.inner_def, diskRollWork]
  have hi (j : Fin 2) : Integrable (fun y => v y j * (-lap2R (fun z => w z j) y)) diskMeasure := by
    let e : Space2 →L[ℝ] ℝ := PiLp.proj 2 _ j
    have hm : MemLp (fun y => v y j) 2 diskMeasure :=
      disk_memLp_two (e.continuous.comp_continuousOn hv.continuousOn)
    have hl : MemLp (lap2R (fun z => w z j)) 2 diskMeasure :=
      disk_lap_mem (e.contDiff.comp_contDiffOn hw)
    exact memLp_one_iff_integrable.mp (hm.mul hl.neg)
  unfold diskMeasure at hi
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j)]
  refine integral_congr_ae ?_
  filter_upwards [(disk_memLp_two hv.continuousOn).coeFn_toLp,
    (disk_memLp_two (negLap2RVecClosed_smooth hw).continuousOn).coeFn_toLp,
    ae_restrict_mem disk_isOpen.measurableSet] with y hv' hw' hy
  rw [hv', hw', negLap2RVecClosed_eq hw hy, PiLp.inner_apply]
  simp [Fin.sum_univ_two, lap2RVec, mkSpace2, mul_comm]

private lemma roll_diagonal {w : Space2 → Space2}
    (hw : ContDiffOn ℝ ∞ w ClosedDisk) (hwall : ∀ x : Space2, radSq2 x = 1 → w x = 0) :
    diskRollWork w w = normGradL2Disk w ^ 2 := by
  have hj (j : Fin 2) : (∫ y in Disk, w y j * (-lap2R (fun z => w z j) y)) =
      normGradL2Disk (fun z => w z j) ^ 2 := by
    have hc : ContDiffOn ℝ ∞ (fun z => w z j) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
    have he := disk_lap_work_zero_scalar hc (fun x hx => by rw [hwall x hx]; rfl)
    simp_rw [mul_neg, mul_comm (w _ j), integral_neg, he, neg_neg]
  rw [diskRollWork, Fin.sum_univ_two, hj, hj, disk_grad_split hw]

lemma disk_roll_slice {ν α K X : ℝ} {w m d : Space2 → Space2} {p : Space2 → ℝ} {f : Space2 → Space2}
    (hn : 0 < ν) (hk : 13 ≤ K) (ha : 0 ≤ α) (ha' : α ≤ ν / 4) (hl : 1 ≤ lambda1Disk)
    (hw : ContDiffOn ℝ ∞ w ClosedDisk) (hwall : ∀ y : Space2, radSq2 y = 1 → w y = 0)
    (hd : ∀ y ∈ Disk, div2R w y = 0)
    (hm : ContDiffOn ℝ ∞ m ClosedDisk) (hmw : ∀ y : Space2, radSq2 y = 1 → m y = 0)
    (hms : normH1Disk m ≤ ν / (8 * K ^ 3))
    (hdt : ContDiffOn ℝ ∞ d ClosedDisk) (hdtd : ∀ y ∈ Disk, div2R d y = 0)
    (hdtw : ∀ y : Space2, radSq2 y = 1 → d y = 0)
    (hp : ContDiffOn ℝ ∞ p ClosedDisk) (hx : normL2Disk f ≤ X)
    (hell : normH2Disk w ≤ K * ‖diskLeray ((disk_memLp_two
      (negLap2RVecClosed_smooth hw).continuousOn).toLp (negLap2RVecClosed w))‖)
    (he : ∀ y ∈ Disk, d y + ν • (-lap2RVec w y) - α • w y =
        -(f y) - (∑ i : Fin 2, m y i • partial2 i w y) - grad2R p y) :
    diskRollWork d w + (ν / (4 * K ^ 2)) * normH2Disk w ^ 2 ≤ (2 / ν) * X ^ 2 := by
  let a := (disk_memLp_two hdt.continuousOn).toLp d
  let l := (disk_memLp_two (negLap2RVecClosed_smooth hw).continuousOn).toLp (negLap2RVecClosed w)
  let u := (disk_memLp_two hw.continuousOn).toLp w
  let n := (disk_transport_mem hm hw).toLp _
  let pg := (disk_memLp_two (grad2R_contDiff hp).continuousOn).toLp _
  have hp0 : inner ℝ pg (diskLeray l) = 0 := by
    rw [real_inner_comm]
    exact diskLeray_orth_grad (negLap2RVecClosed_smooth hw) (closed_lap_div hw hd) hp
  have hpoin : ‖u‖ ^ 2 ≤ inner ℝ u (diskLeray l) := by
    rw [roll_pair hw hw hd hwall, roll_diagonal hw hwall, Lp.norm_toLp]
    exact (le_mul_of_one_le_left (sq_nonneg _) hl).trans (disk_poincare_vec hw hwall)
  have hf : ‖(0 : DiskSlice) - (a + ν • l - α • u + n + pg)‖ ≤ X := by
    let r := a + ν • l - α • u + n + pg
    rw [zero_sub, norm_neg]
    have hr : r =ᵐ[diskMeasure] fun y => -f y := by
      filter_upwards [Lp.coeFn_add (a + ν • l - α • u + n) pg, Lp.coeFn_add (a + ν • l - α • u) n,
        Lp.coeFn_sub (a + ν • l) (α • u), Lp.coeFn_add a (ν • l), Lp.coeFn_smul ν l, Lp.coeFn_smul α u,
        (disk_memLp_two hdt.continuousOn).coeFn_toLp, (disk_memLp_two hw.continuousOn).coeFn_toLp,
        (disk_memLp_two (negLap2RVecClosed_smooth hw).continuousOn).coeFn_toLp,
        (disk_transport_mem hm hw).coeFn_toLp, (disk_memLp_two (grad2R_contDiff hp).continuousOn).coeFn_toLp,
        ae_restrict_mem disk_isOpen.measurableSet] with y h1 h2 h3 h4 h5 h6 hd' hw' hl' hn' hp' hy
      dsimp only [r]
      rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.sub_apply, h4, Pi.add_apply,
        h5, h6, Pi.smul_apply, Pi.smul_apply, hd', hl', hw', hn', hp', negLap2RVecClosed_eq hw hy, he y hy]
      simp only [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed),
        grad2R, partial2]
      abel
    change normL2Disk (fun y => r y) ≤ X
    rw [normL2Disk_congr_ae hr]
    change (eLpNorm (-f) 2 diskMeasure).toReal ≤ X
    rw [eLpNorm_neg]
    exact hx
  have hres := disk_slice_loss hn hk ha ha' (show 0 ≤ normH2Disk w from Real.sqrt_nonneg _)
    a l u n pg 0 (diskLeray l) hell (diskLeray_inner_self _) hpoin hp0
    (disk_trans_small hm hmw hw hms) hf (le_of_eq norm_zero)
  rw [roll_pair hw hdt hdtd hdtw, zero_pow (by decide : 2 ≠ 0), add_zero] at hres
  exact hres

end PipePoiseuille
