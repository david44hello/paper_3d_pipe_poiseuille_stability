-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskTestsBuild
public import PipePoiseuille.Proofs.JointPhysical

/-!
# Appendix E, Lemma E.7 (axial mean)

The unit-period lift supplies the fixed disk Stokes bound. Both slice tests
absorb the transport using only this bound. We may then weaken the positive
dissipation coefficient to allow for the axial averaging cost in the data
and forcing estimates.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- The fixed disk bound used before integration in time. -/
def appendixMeanDiskConst (D : LinearInputs 1 zero_lt_one) : ℝ :=
  max 13 (diskStokesConst 1 zero_lt_one D)

/-- The smallness threshold is independent of the actual axial period. -/
def appendixMeanCns (D : LinearInputs 1 zero_lt_one) : ℝ :=
  1 / (8 * appendixMeanDiskConst D ^ 3)

/-- The constant used after absorption accounts for the cost of axial averaging. -/
def appendixMeanK (D : LinearInputs 1 zero_lt_one) (Lz : ℝ) : ℝ :=
  max (appendixMeanDiskConst D) (Lz ^ (-(1 / 2 : ℝ)))

lemma appendixMeanDiskConst_ge (D : LinearInputs 1 zero_lt_one) :
    13 ≤ appendixMeanDiskConst D := le_max_left _ _

lemma appendixMeanCns_pos (D : LinearInputs 1 zero_lt_one) :
    0 < appendixMeanCns D := by
  have hd : 0 < appendixMeanDiskConst D := lt_of_lt_of_le (by norm_num) (appendixMeanDiskConst_ge D)
  unfold appendixMeanCns
  positivity

private lemma appendixMean_weaken {d K ν J B F : ℝ} (hn : 0 < ν) (hd : 0 < d) (hk : d ≤ K)
    (h : J + ν / (4 * d ^ 2) * B ^ 2 ≤ F) :
    J + ν / (4 * K ^ 2) * B ^ 2 ≤ F := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg B))) h
  exact div_le_div_of_nonneg_left hn.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hk 2) (by norm_num))

private lemma appendixMean_roll_work_congr {d v w : Space2 → Space2}
    (h : ∀ y ∈ Disk, d y = v y) : diskRollWork d w = diskRollWork v w := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => by rw [h y hy]

set_option maxHeartbeats 900000 in
/-- Dissipation in the project's square-sum convention with the first product signal.
Only the time integration uses the period-dependent constant. -/
theorem appendix_mean_product_slices (D : LinearInputs 1 zero_lt_one) {Lz ν μ c0 T Tmax : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 1 / 4) (hc0μ : c0 * ν ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {p q r : TimeL2 ℝ} {H : TimeL2 (PipeSlice Lz)}
    (hslices : ProductSlices Lz μ T u p q r H)
    (hsmall : zeroRollEnergy Lz ν c0 u T ≤ appendixMeanCns D * ν) :
    let K := appendixMeanK D Lz
    let R := zeroRollEnergy Lz ν c0 u T
    let Z := zeroStreakEnergy Lz ν c0 u T
    R ≤ 8 * K ^ 3 * (normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * ‖p‖) ∧
    Z ≤ 8 * K ^ 3 * (normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * (ν ^ (-(1 / 2 : ℝ)) * R + ‖p‖)) := by
  intro K R Z
  let d := appendixMeanDiskConst D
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
  have h13 : 13 ≤ d := appendixMeanDiskConst_ge D
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) h13
  have hdk : d ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := (show 1 ≤ (13 : ℝ) by norm_num).trans (h13.trans hdk)
  have hK2 : 2 ≤ K := (show 2 ≤ (13 : ℝ) by norm_num).trans (h13.trans hdk)
  have hKS : diskStokesConst 1 zero_lt_one D ≤ d := le_max_right _ _
  have hKL : Lz ^ (-(1 / 2 : ℝ)) ≤ K := le_max_right _ _
  have hLam : 1 ≤ lambda1Disk := by linarith only [D.lambda1_disk_gt]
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
  have hms (t : ℝ) (ht : t ∈ Ioo 0 T) : normH1Disk (m t) ≤ ν / (8 * d ^ 3) := by
    have he : 1 ≤ Real.exp (α * t) := Real.one_le_exp (mul_nonneg hα ht.1.le)
    have hmR : normH1Disk (m t) ≤ R :=
      (le_mul_of_one_le_left (show 0 ≤ normH1Disk (m t) from Real.sqrt_nonneg _) he).trans
        ((zeroRollEnergy_properties hL hν hc0 hs).2.2.1 T hT t (Ioo_subset_Icc_self ht))
    refine (hmR.trans hsmall).trans_eq ?_
    change 1 / (8 * d ^ 3) * ν = ν / (8 * d ^ 3)
    rw [div_mul_eq_mul_div, one_mul]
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
      obtain ⟨dt, hdt, hde, hdd, hdw⟩ := disk_div_time (h := h) hh hdiv hhw ht'
      have hSt := disk_stokes_H2_le zero_lt_one D (hh_t t ht') (hdiv t ht') (hhw t ht')
      have hx : normL2Disk (fun y => Real.exp (α * t) • zeroModeHoriz Lz (f t) y) ≤ K * ‖p t‖ := by
        rw [disk_norm_smul (Real.exp_pos _).le]
        exact (hst ht).1.trans (mul_le_mul_of_nonneg_right hKL (norm_nonneg _))
      dsimp only [J]
      rw [← appendixMean_roll_work_congr (w := h t) hde]
      apply appendixMean_weaken hν hd hdk
      refine disk_roll_slice hν h13 hα hα' hLam (hh_t t ht') (hhw t ht') (hdiv t ht')
        (hm_t t ht') (fun y hy => (hw t ht' y hy).1) (hms t ht) hdt hdd hdw hπ hx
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
      apply appendixMean_weaken hν hd hdk
      exact disk_streak_slice hν h13 hα hα' hLam (hz_t t ht') (hzw t ht') (hh_t t ht')
        (hm_t t ht') (fun y hy => (hw t ht' y hy).1) (hms t ht) (disk_scalar_time_mem (z := z) hz ht')
        hx hy (fun y hy' => (heq y hy').2)

/-- The unattenuated fluctuation self-advection in Lemma E.7. -/
def appendixMeanSelf (Lz σ : ℝ) (u : RealFlow) (t : ℝ) : Space3 → Space3 :=
  let v := fluctuation Lz σ t (u t)
  advect3R v v

/-- The paper's quadratic norm, with no exponential factor outside the product. -/
def appendixMeanQ (Lz σ : ℝ) (u : RealFlow) (T : ℝ) : ℝ :=
  timeL2 T (fun t => normL2Pipe Lz (appendixMeanSelf Lz σ u t))

/-- Taking product slices at twice the weight cancels the attenuation of
the self-interaction exactly. The spatial derivative leaves the weight fixed. -/
private lemma appendixMean_double {Lz σ t : ℝ} {u : RealFlow} {x : Space3}
    (hd : DifferentiableAt ℝ (fluctuation Lz σ t (u t)) x) :
    weightedSelf Lz (2 * σ) u t x = appendixMeanSelf Lz σ u t x := by
  let v := fluctuation Lz σ t (u t)
  let a := Real.exp (σ * t)
  have hw : fluctuation Lz (2 * σ) t (u t) = fun y => a • v y := by
    funext y
    unfold a v fluctuation
    rw [show 2 * σ * t = σ * t + σ * t by ring, Real.exp_add, mul_smul]
  have ha : Real.exp (-(2 * σ * t)) * (a * a) = 1 := by
    unfold a
    rw [← Real.exp_add, ← Real.exp_add, show -(2 * σ * t) + (σ * t + σ * t) = 0 by ring,
      Real.exp_zero]
  change Real.exp (-(2 * σ * t)) • advect3R (fluctuation Lz (2 * σ) t (u t))
    (fluctuation Lz (2 * σ) t (u t)) x = advect3R v v x
  rw [hw]
  simp only [advect3R, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpartial : partial3 i (fun y => a • v y) x = a • partial3 i v x := by
    unfold partial3
    rw [fderiv_fun_const_smul (show DifferentiableAt ℝ v x from hd) a]
    rfl
  rw [hpartial, show (a • v x) i = a * v x i by rfl, mul_smul, smul_comm (v x i) a,
    smul_smul a a, smul_smul, ha, one_smul]

/-- Construct the signal used in the disk tests and identify its norm with
the exact quadratic cost. The time support comes from `LowSpatial`. -/
theorem appendix_mean_quadratic_slices {Lz ν σ T Tmax : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hσ : 0 ≤ σ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    ∃ (p q r : TimeL2 ℝ) (H : TimeL2 (PipeSlice Lz)),
      ProductSlices Lz (2 * σ) T u p q r H ∧ ‖p‖ = appendixMeanQ Lz σ u T ∧
      MemLp (fun t => normL2Pipe Lz (appendixMeanSelf Lz σ u t)) 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo 0 T → MemLp (appendixMeanSelf Lz σ u t) 2 (pipeMeasure Lz) := by
  obtain ⟨_, hg, hv, hb⟩ := joint_fluctuation_bounds (σ := 2 * σ) hL hν hs hT
  have hm := zeroRollEnergy_properties (c0 := 0) hL hν le_rfl hs
  obtain ⟨H, p, q, r, _, hsl, hlow, _⟩ := build_low_products (K := lowSpatialConst Lz)
    hL hν (show 0 ≤ 2 * σ by positivity) le_rfl hs hT le_rfl hg hv hb
    (hm.2.2.1 T hT) (hm.2.2.2 T hT)
  obtain ⟨_, _, _, _, _, _, _, _, hout, _⟩ := hlow
  let f := fun t => normL2Pipe Lz (appendixMeanSelf Lz σ u t)
  have hin : ∀ᵐ t : ℝ, t ∈ Ioo 0 T →
      ‖p t‖ = f t ∧ MemLp (appendixMeanSelf Lz σ u t) 2 (pipeMeasure Lz) := by
    filter_upwards [hsl] with t h ht
    rw [ite_eq_left ht] at h
    obtain ⟨Pt, _, _, hpt, _, _, hx⟩ := h
    have he : ⇑Pt =ᵐ[pipeMeasure Lz] appendixMeanSelf Lz σ u t := by
      filter_upwards [hx, ae_restrict_mem (fund_measurable Lz)] with x hx' hx
      have hu := (hs.2.2.2.2.2.1 t ht.1 (ht.2.trans hT.2)).1
      have ho : x ∈ PipeOpen := hx.1
      have hd : DifferentiableAt ℝ (nonZeroAxialR Lz (u t)) x :=
        ((hu.contDiffAt (pipeOpen_isOpen.mem_nhds ho)).differentiableAt (by simp)).sub
          (mean_derivative Lz hu ho).differentiableAt
      exact hx'.2.1.trans (appendixMean_double (hd.const_smul (Real.exp (σ * t))))
    refine ⟨?_, (Lp.memLp Pt).ae_eq he⟩
    rw [← hpt, Lp.norm_def]
    exact normL2Pipe_congr_ae he
  have he : (fun t => ‖p t‖) =ᵐ[volume] (Ioo 0 T).indicator f := by
    filter_upwards [hin, hout] with t hi ho
    by_cases ht : t ∈ Ioo 0 T
    · rw [indicator_of_mem ht, (hi ht).1]
    · rw [indicator_of_notMem ht, (ho ht).1, norm_zero]
  have hI : NullMeasurableSet (Ioo (0 : ℝ) T) volume := measurableSet_Ioo.nullMeasurableSet
  refine ⟨p, q, r, H, hsl, ?_, (memLp_indicator_iff_restrict hI).mp ((Lp.memLp p).norm.ae_eq he),
    hin.mono fun _ ht ht' => (ht ht').2⟩
  rw [Lp.norm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable p), eLpNorm_congr_ae he,
    eLpNorm_indicator_eq_eLpNorm_restrict hI]
  rfl

/-- Lemma E.7 in the square-sum convention of `zeroRollEnergy` and
`zeroStreakEnergy`. The weight need only satisfy the sign condition on the
exponential multiplying the quadratic term. -/
theorem appendix_mean_square (D : LinearInputs 1 zero_lt_one) {Lz ν σ c0 T Tmax : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 1 / 4)
    (hσ : c0 * ν ≤ 2 * σ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hsmall : zeroRollEnergy Lz ν c0 u T ≤ appendixMeanCns D * ν) :
    let K := appendixMeanK D Lz
    let R := zeroRollEnergy Lz ν c0 u T
    let Z := zeroStreakEnergy Lz ν c0 u T
    let Q := appendixMeanQ Lz σ u T
    R ≤ 8 * K ^ 3 * (normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * Q) ∧
    Z ≤ 8 * K ^ 3 * (ν⁻¹ * R + normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * Q) := by
  intro K R Z Q
  have hσ₀ : 0 ≤ σ := by linarith only [hσ, mul_nonneg hc0 hν.le]
  obtain ⟨p, q, r, H, hsl, hp, _⟩ := appendix_mean_quadratic_slices hL hν hσ₀ hs hT
  obtain ⟨hr, hz⟩ := appendix_mean_product_slices D hL hν hc0 hc0' hσ hs hT hsl hsmall
  rw [hp] at hr hz
  have hhalf : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) = ν⁻¹ := by
    rw [← Real.rpow_add hν, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [mul_add (ν ^ (-(1 / 2 : ℝ))), ← mul_assoc (ν ^ (-(1 / 2 : ℝ))), hhalf,
    ← add_assoc, add_comm (normH1Pipe Lz u₀)] at hz
  exact ⟨hr, hz⟩

/-- The paper uses the sum of the weighted supremum and the weighted
time norm. Both are computed using the unweighted disk fields. -/
def appendixMeanEnergy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ν c0 T : ℝ) (f : ℝ → Space2 → E) : ℝ :=
  sSup ((fun s => Real.exp (c0 * ν * s) * normH1Disk (f s)) '' Icc 0 T) +
    Real.sqrt ν * timeL2 T (fun s => Real.exp (c0 * ν * s) * normH2Disk (f s))

def appendixMeanRoll (Lz ν c0 : ℝ) (u : RealFlow) (T : ℝ) : ℝ :=
  appendixMeanEnergy ν c0 T (fun t => zeroModeHoriz Lz (u t))

def appendixMeanStreak (Lz ν c0 : ℝ) (u : RealFlow) (T : ℝ) : ℝ :=
  appendixMeanEnergy ν c0 T (fun t => zeroModeAxial Lz (u t))

private lemma appendixMean_compare {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ν : ℝ} (hν : 0 < ν) (c0 T : ℝ) (f : ℝ → Space2 → E) :
    let S := sSup ((fun s => Real.exp (c0 * ν * s) * normH1Disk (f s)) '' Icc 0 T)
    let B := timeL2 T (fun s => Real.exp (c0 * ν * s) * normH2Disk (f s))
    Real.sqrt (S ^ 2 + ν * B ^ 2) ≤ appendixMeanEnergy ν c0 T f ∧
    appendixMeanEnergy ν c0 T f ≤ 2 * Real.sqrt (S ^ 2 + ν * B ^ 2) := by
  intro S B
  have hs : 0 ≤ S := Real.sSup_nonneg (by
    rintro _ ⟨_, _, rfl⟩
    exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  change Real.sqrt (S ^ 2 + ν * B ^ 2) ≤ S + Real.sqrt ν * B ∧
    S + Real.sqrt ν * B ≤ 2 * Real.sqrt (S ^ 2 + ν * B ^ 2)
  constructor
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, mul_pow, Real.sq_sqrt hν.le]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  · rw [two_mul]
    refine add_le_add (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)))
      (Real.le_sqrt_of_sq_le ?_)
    rw [mul_pow, Real.sq_sqrt hν.le]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma appendixMeanRoll_compare {ν : ℝ} (hν : 0 < ν) (Lz c0 : ℝ) (u : RealFlow) (T : ℝ) :
    zeroRollEnergy Lz ν c0 u T ≤ appendixMeanRoll Lz ν c0 u T ∧
    appendixMeanRoll Lz ν c0 u T ≤ 2 * zeroRollEnergy Lz ν c0 u T :=
  appendixMean_compare hν c0 T (fun t => zeroModeHoriz Lz (u t))

lemma appendixMeanStreak_compare {ν : ℝ} (hν : 0 < ν) (Lz c0 : ℝ) (u : RealFlow) (T : ℝ) :
    zeroStreakEnergy Lz ν c0 u T ≤ appendixMeanStreak Lz ν c0 u T ∧
    appendixMeanStreak Lz ν c0 u T ≤ 2 * zeroStreakEnergy Lz ν c0 u T :=
  appendixMean_compare hν c0 T (fun t => zeroModeAxial Lz (u t))

/-- Common output constant for the two estimates in the sum convention. -/
def appendixMeanConst (D : LinearInputs 1 zero_lt_one) (Lz : ℝ) : ℝ :=
  2 * (8 * appendixMeanK D Lz ^ 3)

lemma appendixMeanK_ge (D : LinearInputs 1 zero_lt_one) (Lz : ℝ) :
    13 ≤ appendixMeanK D Lz :=
  (appendixMeanDiskConst_ge D).trans (le_max_left _ _)

lemma appendixMeanConst_pos (D : LinearInputs 1 zero_lt_one) (Lz : ℝ) :
    0 < appendixMeanConst D Lz := by
  have hK : 0 < appendixMeanK D Lz := lt_of_lt_of_le (by norm_num) (appendixMeanK_ge D Lz)
  unfold appendixMeanConst
  positivity

/-- The exact sum energies and quadratic cost in Lemma E.7, with an explicit
choice of constants. This form also covers the initial time. -/
theorem appendix_mean (D : LinearInputs 1 zero_lt_one) {Lz ν σ c0 T Tmax : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 1 / 4)
    (hσ : c0 * ν ≤ 2 * σ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ico (0 : ℝ) Tmax)
    (hsmall : appendixMeanRoll Lz ν c0 u T ≤ appendixMeanCns D * ν) :
    let C := appendixMeanConst D Lz
    let R := appendixMeanRoll Lz ν c0 u T
    let Z := appendixMeanStreak Lz ν c0 u T
    let Q := appendixMeanQ Lz σ u T
    R ≤ C * (normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * Q) ∧
    Z ≤ C * (ν⁻¹ * R + normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * Q) := by
  have hK : 1 ≤ appendixMeanK D Lz := (show 1 ≤ (13 : ℝ) by norm_num).trans (appendixMeanK_ge D Lz)
  rcases hT.1.eq_or_lt with ht | ht
  · subst T
    have h0 : InH1Pipe Lz (u 0) := (hs.2.1 0 le_rfl hs.1).1.1
    have hinit := (zeroMode_H1_identities hL h0).2.2.2.2
    rw [normH1Pipe_congr_ae hL h0 hs.2.2.1] at hinit
    have hk : Lz ^ (-(1 / 2 : ℝ)) ≤ appendixMeanConst D Lz := by
      have hk1 : Lz ^ (-(1 / 2 : ℝ)) ≤ appendixMeanK D Lz := le_max_right _ _
      have hk2 : appendixMeanK D Lz ≤ appendixMeanK D Lz ^ 3 := le_self_pow₀ hK (by decide)
      unfold appendixMeanConst
      linarith only [hk1, hk2, hK]
    have ha := mul_le_mul_of_nonneg_right hk (normH1Pipe_nonneg Lz u₀)
    have hr : 0 ≤ normH1Disk (zeroModeHoriz Lz (u 0)) := Real.sqrt_nonneg _
    simp only [appendixMeanRoll, appendixMeanStreak, appendixMeanEnergy, appendixMeanQ,
      Icc_self, image_singleton, csSup_singleton, mul_zero, Real.exp_zero, one_mul]
    have ht0 (f : ℝ → ℝ) : timeL2 0 f = 0 := by unfold timeL2 timeLp; simp
    simp only [ht0, mul_zero, add_zero]
    exact ⟨hinit.1.trans ha, (hinit.2.trans ha).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (appendixMeanConst_pos D Lz).le)⟩
  intro C R Z Q
  obtain ⟨hr, hr'⟩ := appendixMeanRoll_compare hν Lz c0 u T
  have hz := (appendixMeanStreak_compare hν Lz c0 u T).2
  obtain ⟨hroll, hstreak⟩ :=
    appendix_mean_square D hL hν hc0 hc0' hσ hs ⟨ht, hT.2⟩ (hr.trans hsmall)
  have hroll' := hr'.trans (mul_le_mul_of_nonneg_left hroll (by norm_num : (0 : ℝ) ≤ 2))
  have hstreak' := hz.trans (mul_le_mul_of_nonneg_left hstreak (by norm_num : (0 : ℝ) ≤ 2))
  rw [← mul_assoc] at hroll' hstreak'
  refine ⟨hroll', hstreak'.trans (mul_le_mul_of_nonneg_left ?_ (appendixMeanConst_pos D Lz).le)⟩
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity)) le_rfl) le_rfl

/-- Lemma E.7. The same threshold works for all periods, viscosities and
weights for which the exponent of the quadratic force is nonpositive. -/
theorem lemma_E_7 (D : LinearInputs 1 zero_lt_one) :
    ∃ (c_ns : ℝ) (C : ℝ → ℝ), 0 < c_ns ∧ (∀ Lz, 0 < C Lz) ∧
      ∀ {Lz ν σ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ},
        0 < Lz → 0 < ν → c0Const * ν ≤ 2 * σ →
        IsStrongPertNSSolOn Lz ν u₀ Tmax u P → T ∈ Ico (0 : ℝ) Tmax →
        appendixMeanRoll Lz ν c0Const u T ≤ c_ns * ν →
        let R := appendixMeanRoll Lz ν c0Const u T
        let Z := appendixMeanStreak Lz ν c0Const u T
        let Q := appendixMeanQ Lz σ u T
        R ≤ C Lz * (normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * Q) ∧
        Z ≤ C Lz * (ν⁻¹ * R + normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * Q) := by
  refine ⟨appendixMeanCns D, appendixMeanConst D, appendixMeanCns_pos D, appendixMeanConst_pos D, ?_⟩
  intro Lz ν σ T Tmax u₀ u P hL hν hσ hs hT hsmall
  exact appendix_mean D hL hν (c0Const_pos_and_lt D).1.le
    (mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1)) hσ hs hT hsmall

/-- Both weights in the paper meet the sign condition. The last entry in
the minimum defining `nu0Of` suffices for the enhanced weight. -/
lemma appendix_mean_weight (D : LinearInputs 1 zero_lt_one) (hCWZ : CWZ2023Inputs)
    {Lz ν σ : ℝ} (hL : 0 < Lz) (hν : 0 < ν) (hν₀ : ν ≤ nu0Of hCWZ Lz)
    (hσ : σ = c0Const * ν ∨ σ = muOf hCWZ Lz ν) : c0Const * ν ≤ 2 * σ := by
  have hc := (c0Const_pos_and_lt D).1
  have hcν := mul_pos hc hν
  rcases hσ with rfl | rfl
  · linarith only [hcν]
  have hstar := cStarOf_pos hCWZ
  have hν' : ν ≤ cStarOf hCWZ ^ 2 / (c0Const ^ 2 * Lz) :=
    hν₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb := (le_div_iff₀ (by positivity : 0 < c0Const ^ 2 * Lz)).mp hν'
  have hsq : (c0Const * ν) ^ 2 ≤ (muOf hCWZ Lz ν) ^ 2 := by
    unfold muOf
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((ν / Lz) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one, mul_div_assoc', le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right hb hν.le]
  have hμ : 0 < muOf hCWZ Lz ν := by unfold muOf; positivity
  have h := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_sq hμ.le] at h
  linarith only [h, hμ]

/-- Specialization to the two weights of Appendix E in the viscosity range
of the paper. The constants are independent of the choice of weight. -/
theorem lemma_E_7_paper (D : LinearInputs 1 zero_lt_one) (hCWZ : CWZ2023Inputs)
    {Lz ν σ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hν₀ : ν ≤ nu0Of hCWZ Lz)
    (hσ : σ = c0Const * ν ∨ σ = muOf hCWZ Lz ν)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ico (0 : ℝ) Tmax)
    (hsmall : appendixMeanRoll Lz ν c0Const u T ≤ appendixMeanCns D * ν) :
    let C := appendixMeanConst D Lz
    let R := appendixMeanRoll Lz ν c0Const u T
    let Z := appendixMeanStreak Lz ν c0Const u T
    let Q := appendixMeanQ Lz σ u T
    R ≤ C * (normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * Q) ∧
    Z ≤ C * (ν⁻¹ * R + normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * Q) :=
  appendix_mean D hL hν (c0Const_pos_and_lt D).1.le
    (mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1))
    (appendix_mean_weight D hCWZ hL hν hν₀ hσ) hs hT hsmall

end PipePoiseuille
