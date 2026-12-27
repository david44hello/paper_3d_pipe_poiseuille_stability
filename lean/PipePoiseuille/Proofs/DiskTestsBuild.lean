-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskRollTime
public import PipePoiseuille.Proofs.DiskStreakSlice
public import PipePoiseuille.Proofs.DiskSource
public import PipePoiseuille.Proofs.DiskMeanSlices

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace


/-!
# Dissipation of the two axial means for the H¹ estimate

Apply the spatial tests on each time slice. The transport coefficient is
small on the bootstrap interval. The horizontal pressure disappears under
the disk projection, and the axial equation includes the lift from the roll.
The scalar work integrals can then be integrated on positive-time intervals
without constructing a space-time representative of the Leray projection.
-/

private lemma disk_roll_work_congr {d v w : Space2 → Space2}
    (h : ∀ y ∈ Disk, d y = v y) : diskRollWork d w = diskRollWork v w := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => by rw [h y hy]

set_option maxHeartbeats 700000 in
theorem disk_H1_dissipation {Lz ν μ c0 T Tmax K : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν) (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 1 / 4) (hc0μ : c0 * ν ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hK : diskTestsConst Lz hL HL ≤ K)
    {p q r : TimeL2 ℝ} {H : TimeL2 (PipeSlice Lz)}
    (hslices : ProductSlices Lz μ T u p q r H)
    (hsmall : 8 * K ^ 3 * zeroRollEnergy Lz ν c0 u T ≤ ν) :
    let R := zeroRollEnergy Lz ν c0 u T
    let Z := zeroStreakEnergy Lz ν c0 u T
    R ≤ 8 * K ^ 3 * (normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * ‖p‖) ∧
    Z ≤ 8 * K ^ 3 * (normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * (ν ^ (-(1 / 2 : ℝ)) * R + ‖p‖)) := by
  intro R Z
  let α := c0 * ν
  let m := fun t => zeroModeHoriz Lz (u t)
  let a := fun t => zeroModeAxial Lz (u t)
  let h := fun t y => Real.exp (α * t) • m t y
  let z := fun t y => Real.exp (α * t) * a t y
  let B := fun t => Real.exp (α * t) * normH2Disk (m t)
  let n := fun t => nonZeroAxialR Lz (u t)
  let f := fun t => advect3R (n t) (n t)
  have hα : 0 ≤ α := mul_nonneg hc0 hν.le
  have hα' : α ≤ ν / 4 := by
    unfold α; linarith only [mul_le_mul_of_nonneg_right hc0' hν.le]
  have h13 : 13 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hK))
  have hK1 : 1 ≤ K := (diskTestsConst_ge_one Lz hL HL).trans hK
  have hK2 : 2 ≤ K := by linarith only [h13]
  have hKS : diskStokesConst Lz hL HL ≤ K := (le_max_left _ _).trans hK
  have hKL : Lz ^ (-(1 / 2 : ℝ)) ≤ K := by
    have he : 2 + Lz ^ (-(1 / 2 : ℝ)) ≤ K :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hK)))
    linarith only [he]
  have hLam : 1 ≤ lambda1Disk := by linarith only [HL.lambda1_disk_gt]
  have h0 : InH1Pipe Lz (u 0) := (hs.2.1 0 le_rfl hs.1).1.1
  have h0eq := normH1Pipe_congr_ae hL h0 hs.2.2.1
  have ha0 : 0 ≤ normH1Pipe Lz u₀ := Real.sqrt_nonneg _
  have hinit := (zeroMode_H1_identities hL h0).2.2.2.2
  rw [h0eq] at hinit
  have h0h := hinit.1.trans (mul_le_mul_of_nonneg_right hKL ha0)
  have h0z := hinit.2.trans (mul_le_mul_of_nonneg_right hKL ha0)
  obtain ⟨hm, ha, hw⟩ := disk_mean_smooth hL hs
  have hexp : ContDiff ℝ ∞ (fun q : ℝ × Space2 => Real.exp (α * q.1)) := by fun_prop
  have hh : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => h q.1 q.2) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    hexp.contDiffOn.smul hm
  have hz : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => z q.1 q.2) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    hexp.contDiffOn.mul ha
  have hhw (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : radSq2 y = 1) : h t y = 0 := by
    dsimp only [h, m]; rw [(hw t ht y hy).1, smul_zero]
  have hzw (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : radSq2 y = 1) : z t y = 0 := by
    dsimp only [z, a]; rw [(hw t ht y hy).2, mul_zero]
  have hm_t (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ContDiffOn ℝ ∞ (m t) ClosedDisk :=
    hm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hh_t (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ContDiffOn ℝ ∞ (h t) ClosedDisk :=
    hh.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hz_t (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ContDiffOn ℝ ∞ (z t) ClosedDisk :=
    hz.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hdiv (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ∀ y ∈ Disk, div2R (h t) y = 0 :=
    (mean_disk_slices (α := α) hL hs ht).1
  have hms (t : ℝ) (ht : t ∈ Ioo 0 T) : normH1Disk (m t) ≤ ν / (8 * K ^ 3) := by
    have he : 1 ≤ Real.exp (α * t) := Real.one_le_exp (mul_nonneg hα ht.1.le)
    have hmR : normH1Disk (m t) ≤ R :=
      (le_mul_of_one_le_left (show 0 ≤ normH1Disk (m t) from Real.sqrt_nonneg _) he).trans
        ((zeroRollEnergy_properties hL hν hc0 hs).2.2.1 T hT t (Ioo_subset_Icc_self ht))
    refine hmR.trans ((le_div_iff₀ (by positivity : 0 < 8 * K ^ 3)).mpr ?_)
    rw [mul_comm]; exact hsmall
  have hG := zeroMode_grad_continuousOn hL hs
  have hA := zeroMode_H1_continuousOn hL hs
  have hBc := zeroMode_H2_continuousOn hL hs
  have hBi := zeroMode_H2_sq_integrable hL hc0 hν hs hT
  have hBh := disk_B_mem hT hBc.1 hBi.1
  have hBz := disk_B_mem hT hBc.2 hBi.2
  have hsrc := disk_source_bound hL hc0μ hs hT hslices
  constructor
  · let J := fun t => diskRollWork (fun y => deriv (fun s => h s y) t) (h t)
    obtain ⟨hqi, hq⟩ := disk_forcing_integral (K := K) (T := T) p
    refine disk_weighted_loss (f := m) (J := J) (α := α) hT hν hK1 ha0 (norm_nonneg _) hLam hm hG.1 hA.1
      (fun t ht => disk_poincare_vec (hm_t t ht) (fun y hy => (hw t ht y hy).1))
      h0h hBh hqi (fun _ => sq_nonneg _) hq ?_ ?_
    · intro b c hb hbc hc
      exact disk_roll_parts (h := h) hh hhw hb hbc (hc.trans_lt hT.2)
    · filter_upwards [hsrc] with t hst ht
      have ht' : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      obtain ⟨π₀, hπ, heq⟩ := (mean_disk_slices (α := α) hL hs ht').2
      obtain ⟨d, hd, hde, hdd, hdw⟩ := disk_div_time (h := h) hh hdiv hhw ht'
      have hSt := disk_stokes_H2_le hL HL (hh_t t ht') (hdiv t ht') (hhw t ht')
      have hx : normL2Disk (fun y => Real.exp (α * t) • zeroModeHoriz Lz (f t) y) ≤ K * ‖p t‖ := by
        rw [disk_norm_smul (Real.exp_pos _).le]
        exact (hst ht).1.trans (mul_le_mul_of_nonneg_right hKL (norm_nonneg _))
      dsimp only [J]
      rw [← disk_roll_work_congr (w := h t) hde]
      refine disk_roll_slice hν h13 hα hα' hLam (hh_t t ht') (hhw t ht') (hdiv t ht')
        (hm_t t ht') (fun y hy => (hw t ht' y hy).1) (hms t ht) hd hdd hdw hπ hx
        (hSt.trans (mul_le_mul_of_nonneg_right hKS (norm_nonneg _))) ?_
      intro y hy
      rw [hde y hy]
      exact (heq y hy).1
  · let J := fun t => ∫ y in Disk, deriv (fun s => z s y) t * (-lap2R (z t) y)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hRB : ν * timeL2 T B ^ 2 ≤ R ^ 2 := by
      dsimp only [R, zeroRollEnergy]
      rw [Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    obtain ⟨hqi, hq⟩ := disk_streak_forcing p hK2 hν hR hBh hRB
    refine disk_weighted_loss (f := a) (J := J) (α := α) hT hν hK1 ha0 (by positivity) hLam ha hG.2 hA.2
      (fun t ht => disk_poincare_scalar (ha.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hy => ⟨ht, hy⟩)) (fun y hy => (hw t ht y hy).2))
      h0z hBz hqi (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hq ?_ ?_
    · intro b c hb hbc hc
      exact ⟨disk_time_parts_integrable (f := z) hz hzw hb hbc.le (hc.trans_lt hT.2),
        disk_time_parts_scalar (f := z) hz hzw hb hbc.le (hc.trans_lt hT.2)⟩
    · filter_upwards [hsrc] with t hst ht
      have ht' : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      obtain ⟨π₀, _, heq⟩ := (mean_disk_slices (α := α) hL hs ht').2
      have hx : normL2Disk (fun y => Real.exp (α * t) • zeroModeAxial Lz (f t) y) ≤ K * ‖p t‖ := by
        rw [disk_norm_smul (Real.exp_pos _).le]
        exact (hst ht).2.trans (mul_le_mul_of_nonneg_right hKL (norm_nonneg _))
      have hy : 2 * normH2Disk (h t) ≤ 2 * B t :=
        le_of_eq (congrArg ((2 : ℝ) * ·) (disk_weight_norms (hm_t t ht') (Real.exp_pos (α * t)).le).2.2)
      exact disk_streak_slice hν h13 hα hα' hLam (hz_t t ht') (hzw t ht') (hh_t t ht')
        (hm_t t ht') (fun y hy => (hw t ht' y hy).1) (hms t ht) (disk_scalar_time_mem (z := z) hz ht')
        hx hy (fun y hy' => (heq y hy').2)

end PipePoiseuille
