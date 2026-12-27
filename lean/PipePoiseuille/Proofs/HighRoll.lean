-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskRollTime
public import PipePoiseuille.Proofs.DiskSource
public import PipePoiseuille.Proofs.DiskMeanSlices

/-!
# Horizontal mean estimate for the H³ argument

The weighted fluctuation controls the horizontal forcing directly. Put the
disk weight on its gradient and use the uniform bound on its velocity.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter
open scoped ContDiff ENNReal

private lemma high_roll_source {Lz ν μ α Tmax t K A : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hα : 0 ≤ α) (hαμ : α ≤ μ) (hKL : Lz ^ (-(1 / 2 : ℝ)) ≤ K)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hv : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A) :
    let n := nonZeroAxialR Lz (u t)
    normL2Disk (fun y => Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y) ≤
      K * A * normGradL2Pipe Lz (fluctuation Lz μ t (u t)) := by
  intro n
  obtain ⟨hu, hp, _, _, hw⟩ := hs.2.2.2.2.2.1 t ht.1 ht.2
  have hj := hs.2.2.2.2.2.2.1.1
  have hn : ContDiffOn ℝ ∞ n closedPipe :=
    (hj.sub (mean_closed_smooth hL.le hj)).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hper : IsAxialPeriodic Lz n := by
    intro x
    unfold n nonZeroAxialR
    rw [hp x]
    rfl
  have hwall (x : Space3) (hx : radSq3 x = 1) : n x = 0 := by
    have hz (z : ℝ) : u t (mkSpace3 (x 0) (x 1) z) = 0 := hw _ hx
    simp [n, nonZeroAxialR, axialMeanR, hw x hx, hz]
  have hzero (x : Space3) (hx : x ∈ PipeOpen) :
      ∫ z in Ioo (0 : ℝ) Lz, n (mkSpace3 (x 0) (x 1) z) = 0 := by
    have hi : IntegrableOn (fun z => u t (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) :=
      axial_integrable Lz hx hu.continuousOn
    have he (z : ℝ) : axialMeanR Lz (u t) (mkSpace3 (x 0) (x 1) z) = axialMeanR Lz (u t) x := rfl
    unfold n nonZeroAxialR
    simp_rw [he]
    rw [integral_sub hi (integrableOn_const (by simp)), setIntegral_const,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
    unfold axialMeanR
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_self]
  -- Agmon gives the L∞ membership needed for the spatial Hölder estimate.
  have hinf := (pipe_Linf_sq_le_grad_H2 hL hn hper hwall hzero).1
  have hp' : ∀ x ∈ PipeOpen, n (shiftZ Lz x) = n x := fun x _ => hper x
  obtain ⟨hD, hDe, _⟩ := derivativeField_norms hL hn hp'
  have hf := (advect_L2_sq_le_H1_H2 hL hn hp' hwall hn hp').1
  have hprod := product_bound (p := ∞) (q := 2) (F := hf.toLp (advect3R n n)) hinf hD
    (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])
  rw [Lp.norm_toLp _ hf] at hprod
  change normL2Pipe Lz (advect3R n n) ≤ normLinfPipe Lz n * normL2Pipe Lz (derivativeField n) at hprod
  rw [hDe] at hprod
  have hvel : normLinfPipe Lz n ≤ A := by
    have he := Real.one_le_exp (mul_nonneg (hα.trans hαμ) ht.1.le)
    change (eLpNorm (Real.exp (μ * t) • n) ⊤ (pipeMeasure Lz)).toReal ≤ A at hv
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hv
    exact (le_mul_of_one_le_left ENNReal.toReal_nonneg he).trans hv
  have hu1 := (hs.2.1 t ht.1.le ht.2).1.1
  have hn1 : InH1Pipe Lz n :=
    ⟨(nonZeroAxialR_memLp_and_norm_le hL hu1.1).1,
      fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu1 i⟩⟩
  have hgrad : Real.exp (α * t) * normGradL2Pipe Lz n ≤
      normGradL2Pipe Lz (fluctuation Lz μ t (u t)) := by
    unfold fluctuation
    rw [normGradL2Pipe_smul hL _ hn1, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hαμ ht.1.le)) (Real.sqrt_nonneg _)
  have hK : 0 ≤ K := (Real.rpow_nonneg hL.le _).trans hKL
  rw [disk_norm_smul (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (α * t) * (K * (normLinfPipe Lz n * normGradL2Pipe Lz n)) :=
      mul_le_mul_of_nonneg_left ((disk_norm_axialMeanR_le hL hf).1.trans
        (mul_le_mul hKL hprod ENNReal.toReal_nonneg hK)) (Real.exp_pos _).le
    _ = K * (normLinfPipe Lz n * (Real.exp (α * t) * normGradL2Pipe Lz n)) := by ring
    _ ≤ _ := by
      rw [mul_assoc K A]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hvel hgrad
        (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
        (ENNReal.toReal_nonneg.trans hvel)) hK

private lemma high_roll_integral {T K A V : ℝ} {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 T)) (hV : timeL2 T g ≤ V) :
    IntegrableOn (fun t => (K * A * g t) ^ 2) (Ioo 0 T) ∧
    (∫ t in Ioo 0 T, (K * A * g t) ^ 2) ≤ (K * (A * V)) ^ 2 := by
  have hi : IntegrableOn (fun t => g t ^ 2) (Ioo 0 T) :=
    (hc.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg : MemLp g 2 (volume.restrict (Ioo 0 T)) := by
    apply (memLp_two_iff_integrable_sq_norm
      ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
    exact hi.congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
  simp_rw [← mul_assoc K A V, mul_pow (K * A)]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, ← timeL2_sq_eq_integral hg]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hV 2) (sq_nonneg _)

/-- The horizontal zero mode is controlled by the initial H¹ data and the
product of the uniform fluctuation bound with its time-L² gradient bound. -/
theorem high_roll_bound {Lz ν μ c0 T Tmax K A V : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν) (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 1 / 4) (hc0μ : c0 * ν ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hK : diskTestsConst Lz hL HL ≤ K) (hsmall : 8 * K ^ 3 * zeroRollEnergy Lz ν c0 u T ≤ ν)
    (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hv : ∀ t ∈ Ioo (0 : ℝ) T, normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A)
    (hgrad : timeL2 T (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t))) ≤ V) :
    zeroRollEnergy Lz ν c0 u T ≤ 8 * K ^ 3 * (normH1Pipe Lz u₀ + ν ^ (-(1 / 2 : ℝ)) * (A * V)) := by
  let α := c0 * ν
  let m := fun t => zeroModeHoriz Lz (u t)
  let h := fun t y => Real.exp (α * t) • m t y
  let J := fun t => diskRollWork (fun y => deriv (fun s => h s y) t) (h t)
  have hα : 0 ≤ α := mul_nonneg hc0 hν.le
  have hα' : α ≤ ν / 4 := by
    unfold α
    linarith only [mul_le_mul_of_nonneg_right hc0' hν.le]
  have hK1 := (diskTestsConst_ge_one Lz hL HL).trans hK
  simp only [diskTestsConst, max_le_iff] at hK
  obtain ⟨hKS, _, h13, hL2, _⟩ := hK
  have hKL : Lz ^ (-(1 / 2 : ℝ)) ≤ K := by linarith only [hL2]
  have hLam : 1 ≤ lambda1Disk := by linarith only [HL.lambda1_disk_gt]
  have h0 : InH1Pipe Lz (u 0) := (hs.2.1 0 le_rfl hs.1).1.1
  have ha0 : 0 ≤ normH1Pipe Lz u₀ := Real.sqrt_nonneg _
  have hinit := (zeroMode_H1_identities hL h0).2.2.2.2.1
  rw [normH1Pipe_congr_ae hL h0 hs.2.2.1] at hinit
  have h0h := hinit.trans (mul_le_mul_of_nonneg_right hKL ha0)
  obtain ⟨hm, _, hw⟩ := disk_mean_smooth hL hs
  have hexp : ContDiff ℝ ∞ (fun q : ℝ × Space2 => Real.exp (α * q.1)) := by fun_prop
  have hh : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => h q.1 q.2) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    hexp.contDiffOn.smul hm
  have hhw (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : radSq2 y = 1) : h t y = 0 := by
    dsimp only [h, m]
    rw [(hw t ht y hy).1, smul_zero]
  have hm_t (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ContDiffOn ℝ ∞ (m t) ClosedDisk :=
    hm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hdiv (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ∀ y ∈ Disk, div2R (h t) y = 0 :=
    (mean_disk_slices (α := α) hL hs ht).1
  have hB := disk_B_mem hT (zeroMode_H2_continuousOn hL hs).1
    (zeroMode_H2_sq_integrable hL hc0 hν hs hT).1
  obtain ⟨hqi, hq⟩ := high_roll_integral (K := K) (A := A)
    (fluctuation_normGrad_continuousOn (μ := μ) hL hs hT.2) hgrad
  refine disk_weighted_loss (f := m) (J := J) (α := α) hT hν hK1 ha0 (mul_nonneg hA hV)
    hLam hm (zeroMode_grad_continuousOn hL hs).1 (zeroMode_H1_continuousOn hL hs).1
    (fun t ht => disk_poincare_vec (hm_t t ht) (fun y hy => (hw t ht y hy).1))
    h0h hB hqi (fun _ => sq_nonneg _) hq ?_ ?_
  · intro b c hb hbc hc
    exact disk_roll_parts (h := h) hh hhw hb hbc (hc.trans_lt hT.2)
  refine ae_of_all _ fun t ht => ?_
  have ht' : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  have hms : normH1Disk (m t) ≤ ν / (8 * K ^ 3) := by
    have he := Real.one_le_exp (mul_nonneg hα ht.1.le)
    have hmR : normH1Disk (m t) ≤ zeroRollEnergy Lz ν c0 u T :=
      (le_mul_of_one_le_left (show 0 ≤ normH1Disk (m t) from Real.sqrt_nonneg _) he).trans
        ((zeroRollEnergy_properties hL hν hc0 hs).2.2.1 T hT t (Ioo_subset_Icc_self ht))
    refine hmR.trans ((le_div_iff₀ (by positivity : 0 < 8 * K ^ 3)).mpr ?_)
    rw [mul_comm]
    exact hsmall
  have hht : ContDiffOn ℝ ∞ (h t) ClosedDisk :=
    hh.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
  obtain ⟨π₀, hπ, heq⟩ := (mean_disk_slices (α := α) hL hs ht').2
  obtain ⟨d, hd, hde, hdd, hdw⟩ := disk_div_time (h := h) hh hdiv hhw ht'
  have hSt := disk_stokes_H2_le hL HL hht (hdiv t ht') (hhw t ht')
  have hx := high_roll_source hL hα hc0μ hKL hs ht' (hv t ht)
  have hwork : J t = diskRollWork d (h t) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => by rw [hde y hy]
  rw [hwork]
  refine disk_roll_slice hν h13 hα hα' hLam hht (hhw t ht') (hdiv t ht')
    (hm_t t ht') (fun y hy => (hw t ht' y hy).1) hms hd hdd hdw hπ hx
    (hSt.trans (mul_le_mul_of_nonneg_right hKS (norm_nonneg _))) ?_
  intro y hy
  rw [hde y hy]
  exact (heq y hy).1

end PipePoiseuille
