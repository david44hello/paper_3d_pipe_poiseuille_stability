-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskAnalysis
public import PipePoiseuille.Proofs.DiskGrisvardL4
public import PipePoiseuille.Proofs.DiskStokesRegularity
public import PipePoiseuille.Proofs.DiskStokesLift
public import PipePoiseuille.Proofs.LowProductsBuild
public import PipePoiseuille.Proofs.MeanEquation
public import PipePoiseuille.Proofs.MeanLaplacian

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Running-Sup Continuity and Zero-Mode Energies `E0h`, `E0z1` -/

/-- A common bound for the horizontal and axial disk estimates. -/
def diskTestsConst (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max (diskStokesConst Lz hL HL)
    (max (Real.sqrt 3) (max 13 (max (2 + Lz ^ (-(1 / 2 : ℝ))) 2)))

lemma diskTestsConst_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ diskTestsConst Lz hL HL :=
  (diskStokesConst_ge_one Lz hL HL).trans (le_max_left _ _)

/-- Zero-mode axial (streak) energy `E0z1` on `[0, T]`. -/
def zeroStreakEnergy (Lz ν c0 : ℝ) (u : ℝ → Space3 → Space3) (T : ℝ) : ℝ :=
  Real.sqrt (sSup ((fun s => Real.exp (c0 * ν * s) * normH1Disk (zeroModeAxial Lz (u s))) '' Icc 0 T) ^ 2 +
    ν * timeL2 T (fun s => Real.exp (c0 * ν * s) * normH2Disk (zeroModeAxial Lz (u s))) ^ 2)

lemma zeroRollEnergy_nonneg (Lz ν c0 : ℝ) (u : ℝ → Space3 → Space3) (T : ℝ) :
    0 ≤ zeroRollEnergy Lz ν c0 u T := Real.sqrt_nonneg _

lemma zeroStreakEnergy_nonneg (Lz ν c0 : ℝ) (u : ℝ → Space3 → Space3) (T : ℝ) :
    0 ≤ zeroStreakEnergy Lz ν c0 u T := Real.sqrt_nonneg _

/-- Running supremum `T ↦ sSup (f '' Icc 0 T)` of a continuous function on `[0, Tmax)` is continuous on `[0, Tmax)`. -/
lemma continuousOn_running_sup {Tmax : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ico 0 Tmax)) :
    ContinuousOn (fun T => sSup (f '' Icc 0 T)) (Ico 0 Tmax) := by
  intro t0 ht0
  obtain ⟨T1, ht0_lt, hT1_lt⟩ := exists_between ht0.2
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hf.mono (Icc_subset_Ico_right hT1_lt))
  have hbdd (T : ℝ) (hT : T ∈ Icc 0 T1) : BddAbove (f '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (hf.mono ((Icc_subset_Icc_right hT.2).trans (Icc_subset_Ico_right hT1_lt)))).bddAbove
  have hne (T : ℝ) (hT : T ∈ Icc 0 T1) : (f '' Icc 0 T).Nonempty := ⟨f 0, 0, ⟨le_rfl, hT.1⟩, rfl⟩
  have hmono : ∀ a b, a ∈ Icc 0 T1 → b ∈ Icc 0 T1 → a ≤ b → sSup (f '' Icc 0 a) ≤ sSup (f '' Icc 0 b) :=
    fun a b ha hb hab => csSup_le_csSup (hbdd b hb) (hne a ha) (image_mono (Icc_subset_Icc_right hab))
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ (T1 - t0), lt_min hδ (sub_pos.mpr ht0_lt), fun t ht hdist => ?_⟩
  have ht_le : t ≤ T1 := by
    have h1 : |t - t0| < T1 - t0 := by rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  have ht_icc : t ∈ Icc 0 T1 := ⟨ht.1, ht_le⟩
  have ht0_icc : t0 ∈ Icc 0 T1 := ⟨ht0.1, ht0_lt.le⟩
  have hdist_δ : |t - t0| < δ := by rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hstep (a b : ℝ) (ha : a ∈ Icc 0 T1) (hb : b ∈ Icc 0 T1) (hab : a ≤ b) (hba : b - a < δ) :
      sSup (f '' Icc 0 b) - sSup (f '' Icc 0 a) ≤ ε / 2 := by
    have hle : sSup (f '' Icc 0 b) ≤ sSup (f '' Icc 0 a) + ε / 2 := by
      refine csSup_le (hne b hb) ?_
      rintro y ⟨s, hs, rfl⟩
      by_cases hsa : s ≤ a
      · exact (le_csSup (hbdd a ha) ⟨s, ⟨hs.1, hsa⟩, rfl⟩).trans (le_add_of_nonneg_right (half_pos hε).le)
      · push Not at hsa
        have hd : dist s a < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsa)]; linarith [hs.2]
        have hc := hclose s ⟨hs.1, hs.2.trans hb.2⟩ a ha hd
        rw [Real.dist_eq] at hc
        have hfa : f a ≤ sSup (f '' Icc 0 a) := le_csSup (hbdd a ha) ⟨a, ⟨ha.1, le_rfl⟩, rfl⟩
        linarith [(abs_lt.mp hc).2]
    linarith
  rw [Real.dist_eq]
  rcases le_total t t0 with hle | hge
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono t t0 ht_icc ht0_icc hle)), neg_sub]
    exact (hstep t t0 ht_icc ht0_icc hle (by linarith [(abs_lt.mp hdist_δ).1])).trans_lt (half_lt_self hε)
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono t0 t ht0_icc ht_icc hge))]
    exact (hstep t0 t ht0_icc ht_icc hge (by linarith [(abs_lt.mp hdist_δ).2])).trans_lt (half_lt_self hε)

/-- A joint spatial derivative on the closed disk represents the weak derivative of
any almost everywhere equal time slice. -/
private lemma diskEnergy_partial_ae {Tmax t : ℝ} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {g : ℝ × Space2 → F} (hg : ContDiffOn ℝ ∞ g (Ioo 0 Tmax ×ˢ ClosedDisk))
    (ht : t ∈ Ioo 0 Tmax) {w : Space2 → F} (hw : w =ᵐ[diskMeasure] fun y => g (t, y))
    (i : Fin 2) :
    weakDerivDisk i w =ᵐ[diskMeasure] fun y =>
      fderivWithin ℝ g (Ioo 0 Tmax ×ˢ ClosedDisk) (t, y) (0, basis2 i) := by
  have hslice : ContDiffOn ℝ ∞ (fun y => g (t, y)) ClosedDisk :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hcl := disk_classical_weakDeriv hslice i
  have hwk : HasWeakDerivDisk i w (partial2 i (fun y => g (t, y))) :=
    ⟨hcl.1.ae_eq hw.symm, hcl.2.1, fun φ hφ =>
      (integral_congr_ae (hw.mono fun y hy => congrArg (partial2 i φ y • ·) hy)).trans
        (hcl.2.2 φ hφ)⟩
  have hspec : HasWeakDerivDisk i w (weakDerivDisk i w) := by
    rw [weakDerivDisk, dite_eq_left ⟨_, hwk⟩]
    exact (⟨_, hwk⟩ : ∃ v, HasWeakDerivDisk i w v).choose_spec
  refine (disk_weak_unique hspec hwk).trans ?_
  filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
  have hnb : Ioo 0 Tmax ×ˢ ClosedDisk ∈ 𝓝 (t, y) :=
    mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨ht, hy⟩)
      (Set.prod_mono Subset.rfl disk_sub_closed)
  rw [fderivWithin_of_mem_nhds hnb]
  have hd := ((hg.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hd.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  exact congrArg (fun L : Space2 →L[ℝ] F => L (basis2 i)) hcomp.fderiv

/-- The horizontal and axial zero-mode H² norms are continuous at positive times. -/
lemma zeroMode_H2_continuousOn {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContinuousOn (fun t => normH2Disk (zeroModeHoriz Lz (u t))) (Ioo 0 Tmax) ∧
    ContinuousOn (fun t => normH2Disk (zeroModeAxial Lz (u t))) (Ioo 0 Tmax) := by
  have : IsFiniteMeasure diskMeasure := disk_finite
  have hm_j : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => axialMeanR Lz (u p.1) p.2) (Ioo 0 Tmax ×ˢ closedPipe) :=
    mean_closed_smooth hL.le hs.2.2.2.2.2.2.1.1
  let emb : ℝ × Space2 → ℝ × Space3 := fun p => (p.1, embedDisk p.2)
  have hemb_sm : ContDiff ℝ ∞ emb :=
    contDiff_fst.prodMk (embedDisk.contDiff.comp contDiff_snd)
  have hemb_maps : MapsTo emb (Ioo 0 Tmax ×ˢ ClosedDisk) (Ioo 0 Tmax ×ˢ closedPipe) := fun p hp =>
    ⟨hp.1, by change (p.2 0) ^ 2 + (p.2 1) ^ 2 ≤ 1; exact hp.2⟩
  let pH : Space3 →L[ℝ] Space2 :=
    ({ toFun := fun v => mkSpace2 (v 0) (v 1)
       map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace2]
       map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace2] } : Space3 →ₗ[ℝ] Space2).toContinuousLinearMap
  let pZ : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
  have hH_j : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => zeroModeHoriz Lz (u p.1) p.2) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    pH.contDiff.comp_contDiffOn (hm_j.comp hemb_sm.contDiffOn hemb_maps)
  have hZ_j : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => zeroModeAxial Lz (u p.1) p.2) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    pZ.contDiff.comp_contDiffOn (hm_j.comp hemb_sm.contDiffOn hemb_maps)
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk) := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  have hcont_H2 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [FiniteDimensional ℝ F]
      (f : ℝ → Space2 → F) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => f p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk)) :
      ContinuousOn (fun t => normH2Disk (f t)) (Ioo 0 Tmax) := by
    let D1 (j : Fin 2) : ℝ × Space2 → F := fun q =>
      fderivWithin ℝ (fun p : ℝ × Space2 => f p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk) q (0, basis2 j)
    let D2 (i j : Fin 2) : ℝ × Space2 → F := fun q =>
      fderivWithin ℝ (D1 j) (Ioo 0 Tmax ×ˢ ClosedDisk) q (0, basis2 i)
    have hD1_sm (j : Fin 2) : ContDiffOn ℝ ∞ (D1 j) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      (hf.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hD2_sm (i j : Fin 2) : ContDiffOn ℝ ∞ (D2 i j) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      ((hD1_sm j).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hcont_int (g : ℝ × Space2 → F) (hg : ContinuousOn g (Ioo 0 Tmax ×ˢ ClosedDisk)) :
        ContinuousOn (fun t => ∫ y in Disk, ‖g (t, y)‖ ^ 2) (Ioo 0 Tmax) := by
      intro t0 ht0
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
      set ε := δ / 2
      have hε : 0 < ε := half_pos hδ
      have hcb : Metric.closedBall t0 ε ⊆ Ioo (0 : ℝ) Tmax :=
        (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hsub
      obtain ⟨M, hM⟩ := ((isCompact_closedBall t0 ε).prod closedDisk_compact).exists_bound_of_continuousOn
        ((hg.norm.pow 2).mono (Set.prod_mono hcb Subset.rfl))
      have hca : ContinuousAt (fun t => ∫ y, ‖g (t, y)‖ ^ 2 ∂diskMeasure) t0 := by
        refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
        · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
          have hsm := hcb (Metric.ball_subset_closedBall hs_b)
          exact ((hg.norm.pow 2).comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨hsm, hy⟩).mono
            disk_sub_closed |>.aestronglyMeasurable disk_isOpen.measurableSet
        · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
          filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
          exact (hM (s, y) ⟨Metric.ball_subset_closedBall hs_b, disk_sub_closed hy⟩).trans (le_max_left _ _)
        · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
          exact ((hg.norm.pow 2).comp (continuousOn_id.prodMk continuousOn_const) fun s hs_m =>
            ⟨hs_m, disk_sub_closed hy⟩).continuousAt (isOpen_Ioo.mem_nhds ht0)
      exact hca.continuousWithinAt
    have hsum_c : ContinuousOn (fun t => Real.sqrt ((∫ y in Disk, ‖f t y‖ ^ 2) +
        (∑ j : Fin 2, ∫ y in Disk, ‖D1 j (t, y)‖ ^ 2) +
        (∑ i : Fin 2, ∑ j : Fin 2, ∫ y in Disk, ‖D2 i j (t, y)‖ ^ 2))) (Ioo 0 Tmax) :=
      (((hcont_int (fun p => f p.1 p.2) hf.continuousOn).add
        (continuousOn_finsetSum _ fun j _ => hcont_int (D1 j) (hD1_sm j).continuousOn)).add
        (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hcont_int (D2 i j) (hD2_sm i j).continuousOn)).sqrt
    refine hsum_c.congr fun t ht => ?_
    have hft_sm : ContDiffOn ℝ ∞ (f t) ClosedDisk :=
      hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
    have hD1_eq (j : Fin 2) :
        weakDerivDisk j (f t) =ᵐ[diskMeasure] fun y => D1 j (t, y) :=
      diskEnergy_partial_ae hf ht EventuallyEq.rfl j
    have hL2 : normL2Disk (f t) ^ 2 = ∫ y in Disk, ‖f t y‖ ^ 2 := normL2Disk_sq_eq_integral (disk_memLp_two hft_sm.continuousOn)
    have hG : normGradL2Disk (f t) ^ 2 = ∑ j : Fin 2, ∫ y in Disk, ‖D1 j (t, y)‖ ^ 2 := by
      unfold normGradL2Disk; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hslice : ContinuousOn (fun y => D1 j (t, y)) ClosedDisk :=
        (hD1_sm j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩
      rw [normL2Disk_congr_ae (hD1_eq j), normL2Disk_sq_eq_integral (disk_memLp_two hslice)]
    have hHe : normHessL2Disk (f t) ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ∫ y in Disk, ‖D2 i j (t, y)‖ ^ 2 := by
      unfold normHessL2Disk; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hD2_eq : weakDerivDisk i (weakDerivDisk j (f t)) =ᵐ[diskMeasure] fun y => D2 i j (t, y) :=
        diskEnergy_partial_ae (hD1_sm j) ht (hD1_eq j) i
      have hslice : ContinuousOn (fun y => D2 i j (t, y)) ClosedDisk :=
        (hD2_sm i j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩
      rw [normL2Disk_congr_ae hD2_eq, normL2Disk_sq_eq_integral (disk_memLp_two hslice)]
    unfold normH2Disk normH1Disk
    rw [Real.sq_sqrt (by positivity), hL2, hG, hHe]
  exact ⟨hcont_H2 (fun t => zeroModeHoriz Lz (u t)) hH_j, hcont_H2 (fun t => zeroModeAxial Lz (u t)) hZ_j⟩

private lemma diskEnergy_scale_sq {Lz : ℝ} (hL : 0 < Lz) :
    (Lz ^ (-(1 / 2 : ℝ))) ^ 2 = Lz⁻¹ := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le,
    show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

/-- Both weighted zero-mode H² norms are square integrable up to any interior time. -/
lemma zeroMode_H2_sq_integrable {Lz ν c0 Tmax T : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hc0 : 0 ≤ c0) (hν : 0 < ν)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    IntegrableOn (fun s => (Real.exp (c0 * ν * s) * normH2Disk (zeroModeHoriz Lz (u s))) ^ 2) (Ioo 0 T) ∧
    IntegrableOn (fun s => (Real.exp (c0 * ν * s) * normH2Disk (zeroModeAxial Lz (u s))) ^ 2) (Ioo 0 T) := by
  have hcont := zeroMode_H2_continuousOn hL hs
  have hbd (s : ℝ) (hs' : s ∈ Ioo 0 Tmax) :=
    zeroMode_H2_le_pipe hL (hs.2.2.2.2.2.2.1.2 s hs').1
  have hweighted (g : ℝ → ℝ) (hg : ContinuousOn g (Ioo 0 Tmax)) (hn : ∀ s, 0 ≤ g s)
      (hle : ∀ s ∈ Ioo 0 Tmax, g s ≤ Lz ^ (-(1 / 2 : ℝ)) * normH2Pipe Lz (u s)) :
      IntegrableOn (fun s => (Real.exp (c0 * ν * s) * g s) ^ 2) (Ioo 0 T) := by
    have hc : ContinuousOn (fun s => Real.exp (c0 * ν * s) * g s) (Ioo 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hg.mono (Ioo_subset_Ioo le_rfl hT.2.le))
    have hdom := (hs.2.2.2.2.1 T hT.1 hT.2).const_mul ((Real.exp (c0 * ν * T)) ^ 2 * Lz⁻¹)
    refine hdom.mono' ((hc.pow 2).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
    have hsq := pow_le_pow_left₀ (hn s) (hle s ⟨hs'.1, hs'.2.trans hT.2⟩) 2
    rw [mul_pow, diskEnergy_scale_sq hL] at hsq
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs'.2.le (mul_nonneg hc0 hν.le))
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_assoc _ Lz⁻¹]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) hsq (sq_nonneg _) (sq_nonneg _)
  exact ⟨hweighted _ hcont.1 (fun _ => Real.sqrt_nonneg _) (fun s h => (hbd s h).1),
    hweighted _ hcont.2 (fun _ => Real.sqrt_nonneg _) (fun s h => (hbd s h).2)⟩

/-- `zeroRollEnergy Lz ν c0 u` is continuous on `Ico 0 Tmax`, bounded at `0`, and dominates `e^{c0 ν t} ‖u_{0,h}(t)‖_{H¹}`. -/
lemma zeroRollEnergy_properties {Lz ν c0 Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hν : 0 < ν) (hc0 : 0 ≤ c0)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContinuousOn (zeroRollEnergy Lz ν c0 u) (Ico 0 Tmax) ∧
    zeroRollEnergy Lz ν c0 u 0 ≤ Lz ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz u₀ ∧
    (∀ T ∈ Ioo (0 : ℝ) Tmax, ∀ t ∈ Icc (0 : ℝ) T,
      Real.exp (c0 * ν * t) * normH1Disk (zeroModeHoriz Lz (u t)) ≤ zeroRollEnergy Lz ν c0 u T) ∧
    (∀ T ∈ Ioo (0 : ℝ) Tmax, ∀ t ∈ Icc (0 : ℝ) T,
      Real.exp (c0 * ν * t) * normH1Disk (zeroModeAxial Lz (u t)) ≤ zeroStreakEnergy Lz ν c0 u T) := by
  have hH1_c := zeroMode_H1_continuousOn hL hs
  have hH2_c := zeroMode_H2_continuousOn hL hs
  let fH : ℝ → ℝ := fun s => Real.exp (c0 * ν * s) * normH1Disk (zeroModeHoriz Lz (u s))
  let fZ : ℝ → ℝ := fun s => Real.exp (c0 * ν * s) * normH1Disk (zeroModeAxial Lz (u s))
  let gH : ℝ → ℝ := fun s => Real.exp (c0 * ν * s) * normH2Disk (zeroModeHoriz Lz (u s))
  have hfH_c : ContinuousOn fH (Ico 0 Tmax) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hH1_c.1
  have hfZ_c : ContinuousOn fZ (Ico 0 Tmax) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hH1_c.2
  have hgH_c : ContinuousOn gH (Ioo 0 Tmax) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hH2_c.1
  have hgH_int (T1 : ℝ) (hT1 : T1 ∈ Ioo (0 : ℝ) Tmax) : IntegrableOn (fun s => gH s ^ 2) (Ioo 0 T1) :=
    (zeroMode_H2_sq_integrable hL hc0 hν hs hT1).1
  -- Continuity of `T ↦ timeL2 T gH ^ 2` on `Ico 0 Tmax`
  have htime_c : ContinuousOn (fun T => timeL2 T gH ^ 2) (Ico 0 Tmax) := by
    intro t0 ht0
    obtain ⟨T1, ht0_lt, hT1_lt⟩ := exists_between ht0.2
    have hT1_pos : 0 < T1 := lt_of_le_of_lt ht0.1 ht0_lt
    have hint := hgH_int T1 ⟨hT1_pos, hT1_lt⟩
    have hint_uicc : IntegrableOn (fun s => gH s ^ 2) (uIcc 0 T1) volume := by
      rw [uIcc_of_le hT1_pos.le]
      exact hint.congr_set_ae Ioo_ae_eq_Icc.symm
    have hprim : ContinuousOn (fun T => ∫ s in (0 : ℝ)..T, gH s ^ 2) (Icc 0 T1) :=
      (intervalIntegral.continuousOn_primitive_interval hint_uicc).mono (by rw [uIcc_of_le hT1_pos.le])
    have heq : EqOn (fun T => timeL2 T gH ^ 2) (fun T => ∫ s in (0 : ℝ)..T, gH s ^ 2) (Icc 0 T1) := by
      intro T hT
      have hm2 : MemLp gH 2 (volume.restrict (Ioo 0 T)) :=
        (memLp_two_iff_integrable_sq_norm
          ((hgH_c.mono (Ioo_subset_Ioo le_rfl (hT.2.trans_lt hT1_lt).le)).aestronglyMeasurable measurableSet_Ioo)).mpr
          ((hint.mono_set (Ioo_subset_Ioo le_rfl hT.2)).congr (ae_of_all _ fun s => by
            dsimp only; rw [Real.norm_eq_abs, sq_abs]))
      dsimp only
      rw [timeL2_sq_eq_integral hm2, intervalIntegral.integral_of_le hT.1, integral_Ioc_eq_integral_Ioo]
    have hcont_t0 := (hprim.congr heq) t0 ⟨ht0.1, ht0_lt.le⟩
    refine hcont_t0.mono_of_mem_nhdsWithin ?_
    have hmem : Iio T1 ∈ 𝓝 t0 := isOpen_Iio.mem_nhds ht0_lt
    exact mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hmem))
      fun s ⟨hs1, hs2⟩ => ⟨hs1.1, hs2.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((continuousOn_running_sup hfH_c).pow 2).add (continuousOn_const.mul htime_c)).sqrt
  · unfold zeroRollEnergy
    have h0_t : timeL2 0 gH = 0 := by unfold timeL2 timeLp; simp
    have hsup0 : sSup (fH '' Icc 0 0) = normH1Disk (zeroModeHoriz Lz (u 0)) := by
      rw [Icc_self, image_singleton, csSup_singleton]; dsimp only [fH]; rw [mul_zero, Real.exp_zero, one_mul]
    rw [h0_t, hsup0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
      Real.sqrt_sq (show 0 ≤ normH1Disk (zeroModeHoriz Lz (u 0)) from Real.sqrt_nonneg _)]
    have hu0_H1 : InH1Pipe Lz (u 0) := (hs.2.1 0 le_rfl hs.1).1.1
    have hle := (zeroMode_H1_identities hL hu0_H1).2.2.2.2.1
    have hu0_eq : normH1Pipe Lz (u 0) = normH1Pipe Lz u₀ := normH1Pipe_congr_ae hL hu0_H1 hs.2.2.1
    rwa [hu0_eq] at hle
  · intro T hT t ht
    have hbdd : BddAbove (fH '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn (hfH_c.mono (Icc_subset_Ico_right hT.2))).bddAbove
    have hle : fH t ≤ sSup (fH '' Icc 0 T) := le_csSup hbdd ⟨t, ht, rfl⟩
    refine hle.trans (Real.le_sqrt_of_sq_le ?_)
    exact le_add_of_nonneg_right (mul_nonneg hν.le (sq_nonneg _))
  · intro T hT t ht
    have hbdd : BddAbove (fZ '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn (hfZ_c.mono (Icc_subset_Ico_right hT.2))).bddAbove
    have hle : fZ t ≤ sSup (fZ '' Icc 0 T) := le_csSup hbdd ⟨t, ht, rfl⟩
    refine hle.trans (Real.le_sqrt_of_sq_le ?_)
    exact le_add_of_nonneg_right (mul_nonneg hν.le (sq_nonneg _))

/-! ## 2. Zero-mode gradient continuity and bounds on subintervals -/

/-- Helper: `L²(Disk)` bound for `axialMeanR Lz f` from `L²(PipeFund Lz)` of `f`. -/
lemma disk_norm_axialMeanR_le {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Disk (zeroModeHoriz Lz f) ≤ Lz ^ (-(1 / 2 : ℝ)) * normL2Pipe Lz f ∧
    normL2Disk (zeroModeAxial Lz f) ≤ Lz ^ (-(1 / 2 : ℝ)) * normL2Pipe Lz f := by
  have h1 := axialMeanR_normL2_sq_eq_disk hL hf
  have h2 := (axialMeanR_memLp_and_norm_le hL hf).2
  have hsq : Lz * (normL2Disk (zeroModeHoriz Lz f) ^ 2 + normL2Disk (zeroModeAxial Lz f) ^ 2) ≤ normL2Pipe Lz f ^ 2 := by
    rw [← h1]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
  have hsum := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hL.le)
  rw [inv_mul_cancel_left₀ hL.ne'] at hsum
  have hnn : 0 ≤ Lz ^ (-(1 / 2 : ℝ)) * normL2Pipe Lz f :=
    mul_nonneg (Real.rpow_nonneg hL.le _) ENNReal.toReal_nonneg
  constructor
  · apply le_of_sq_le_sq _ hnn
    rw [mul_pow, diskEnergy_scale_sq hL]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hsum
  · apply le_of_sq_le_sq _ hnn
    rw [mul_pow, diskEnergy_scale_sq hL]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hsum

private lemma diskEnergy_sub_ae {Lz : ℝ} {f g : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    ((fun y => zeroModeHoriz Lz f y - zeroModeHoriz Lz g y) =ᵐ[diskMeasure]
      zeroModeHoriz Lz (fun x => f x - g x)) ∧
    ((fun y => zeroModeAxial Lz f y - zeroModeAxial Lz g y) =ᵐ[diskMeasure]
      zeroModeAxial Lz (fun x => f x - g x)) := by
  have hmp := pipe_preserving Lz
  let eD : Horizontal ≃ᵐ Space2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hmpD : MeasurePreserving eD (volume.restrict splitDisk) diskMeasure := by
    have h1 : MeasurePreserving eD volume volume := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _
    have hpre : eD ⁻¹' Disk = splitDisk := by ext xh; rfl
    rw [← hpre]; exact h1.restrict_preimage_emb eD.measurableEmbedding Disk
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hline {v : Space3 → Space3} (hv : MemLp v 2 (pipeMeasure Lz)) :
      ∀ᵐ y ∂diskMeasure, IntegrableOn (fun z => v (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz) := by
    have hi := hv.integrable one_le_two
    have hprod := (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
    filter_upwards [hmpD.symm.quasiMeasurePreserving.ae hprod.prod_right_ae] with y hy
    exact hy.congr (ae_of_all _ fun z => by simp [Function.comp_apply, assemble_point, mkSpace3, eD])
  have hmean : ∀ᵐ y ∂diskMeasure,
      axialMeanR Lz (fun x => f x - g x) (mkSpace3 (y 0) (y 1) 0) =
      axialMeanR Lz f (mkSpace3 (y 0) (y 1) 0) - axialMeanR Lz g (mkSpace3 (y 0) (y 1) 0) := by
    filter_upwards [hline hf, hline hg] with y hfy hgy
    change Lz⁻¹ • (∫ z in Ioo 0 Lz, (f (mkSpace3 (y 0) (y 1) z) - g (mkSpace3 (y 0) (y 1) z))) = _
    rw [integral_sub hfy hgy, smul_sub]
    rfl
  constructor
  · filter_upwards [hmean] with y hy
    unfold zeroModeHoriz
    rw [hy]
    ext i
    fin_cases i <;> simp [mkSpace2]
  · filter_upwards [hmean] with y hy
    unfold zeroModeAxial
    rw [hy]
    rfl

/-- Continuity of `t ↦ normGradL2Disk (zeroModeHoriz Lz (u t))` and `t ↦ normGradL2Disk (zeroModeAxial Lz (u t))` on `Ico 0 Tmax`. -/
lemma zeroMode_grad_continuousOn {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContinuousOn (fun t => normGradL2Disk (zeroModeHoriz Lz (u t))) (Ico 0 Tmax) ∧
    ContinuousOn (fun t => normGradL2Disk (zeroModeAxial Lz (u t))) (Ico 0 Tmax) := by
  have hH1 := zeroMode_H1_continuousOn hL hs
  have hmem (t : ℝ) (ht : t ∈ Ico 0 Tmax) := (hs.2.1 t ht.1 ht.2).1.1
  have hdisk (t : ℝ) (ht : t ∈ Ico 0 Tmax) := zeroMode_H1_identities hL (hmem t ht)
  have hdiff (s t : ℝ) (hs' : s ∈ Ico 0 Tmax) (ht : t ∈ Ico 0 Tmax) :=
    diskEnergy_sub_ae (hmem s hs').1 (hmem t ht).1
  have hgrad {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (mode : (Space3 → Space3) → Space2 → F)
      (hc : ContinuousOn (fun t => normH1Disk (mode (u t))) (Ico 0 Tmax))
      (hm : ∀ t ∈ Ico 0 Tmax, MemLp (mode (u t)) 2 diskMeasure)
      (hsub : ∀ s t, s ∈ Ico 0 Tmax → t ∈ Ico 0 Tmax →
        (fun y => mode (u s) y - mode (u t) y) =ᵐ[diskMeasure] mode (fun x => u s x - u t x))
      (hbound : ∀ f, MemLp f 2 (pipeMeasure Lz) →
        normL2Disk (mode f) ≤ Lz ^ (-(1 / 2 : ℝ)) * normL2Pipe Lz f) :
      ContinuousOn (fun t => normGradL2Disk (mode (u t))) (Ico 0 Tmax) := by
    have hL2 : ContinuousOn (fun t => normL2Disk (mode (u t))) (Ico 0 Tmax) := by
      intro t ht
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hpos : 0 < Lz ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL _
      obtain ⟨δ, hδ, hclose⟩ := hs.2.2.2.1 t ht.1 ht.2 _ (div_pos hε hpos)
      refine ⟨δ, hδ, fun s hs' hdist => ?_⟩
      rw [Real.dist_eq]
      have hrev := abs_norm_sub_norm_le ((hm s hs').toLp _) ((hm t ht).toLp _)
      rw [← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at hrev
      have hle : |normL2Disk (mode (u s)) - normL2Disk (mode (u t))| ≤
          normL2Disk (fun y => mode (u s) y - mode (u t) y) := hrev
      rw [normL2Disk_congr_ae (hsub s t hs' ht)] at hle
      have hbd := hbound (fun x => u s x - u t x) ((hmem s hs').1.sub (hmem t ht).1)
      have hlt := hclose s hs'.1 hs'.2 (by rwa [← Real.dist_eq])
      exact (hle.trans hbd).trans_lt ((lt_div_iff₀' hpos).mp
        ((normL2Pipe_le_normH1Pipe _).trans_lt hlt))
    -- Recover the gradient norm from the two continuous norms, including at time zero.
    refine ((hc.pow 2).sub (hL2.pow 2)).sqrt.congr fun t _ => ?_
    change _ = Real.sqrt (normH1Disk (mode (u t)) ^ 2 - normL2Disk (mode (u t)) ^ 2)
    rw [normH1Disk, Real.sq_sqrt (by positivity), add_sub_cancel_left,
      Real.sqrt_sq (show 0 ≤ normGradL2Disk (mode (u t)) from Real.sqrt_nonneg _)]
  exact ⟨hgrad (zeroModeHoriz Lz) hH1.1 (fun t ht => (hdisk t ht).1.1)
      (fun s t hs' ht => (hdiff s t hs' ht).1) (fun _ hf => (disk_norm_axialMeanR_le hL hf).1),
    hgrad (zeroModeAxial Lz) hH1.2 (fun t ht => (hdisk t ht).2.1.1)
      (fun s t hs' ht => (hdiff s t hs' ht).2) (fun _ hf => (disk_norm_axialMeanR_le hL hf).2)⟩

end PipePoiseuille
