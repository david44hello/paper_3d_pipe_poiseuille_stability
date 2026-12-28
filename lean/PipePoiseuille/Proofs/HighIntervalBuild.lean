-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighH3Signals
public import PipePoiseuille.Proofs.HighPipeInterp
public import PipePoiseuille.Proofs.HighDiskH3
public import PipePoiseuille.Proofs.HighTimeDeriv
public import PipePoiseuille.Proofs.HighPipeStokesH3
public import PipePoiseuille.Proofs.HighDiskElliptic
public import PipePoiseuille.Proofs.HighDiskTests
public import PipePoiseuille.Proofs.HighProductsBuild
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Assembly of `HighInterval` from the physical strong solution

Combines the nine higher-order proof modules (`HighH3Signals`, `HighPipeInterp`, `HighDiskH3`,
`HighPipeStokesGen`, `HighTimeDeriv`, `HighPipeStokesH3`, `HighDiskElliptic`,
`HighDiskTests`, `HighProductsBuild`) to construct `HighInterval` on every
`T ∈ (0, Tmax)` directly from `LinearInputs` and `LocalTheory`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-- Common disk constant for all higher disk tests, stationary disk estimates, and streak rate. -/
def highIntervalK (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max (max (highDiskEllipticK Lz hL HL) (highDiskTestsK Lz hL HL)) (rollInitConst Lz)

lemma highIntervalK_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ highIntervalK Lz hL HL :=
  (highDiskEllipticK_ge_one Lz hL HL).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Unified PDE constant for `HighInterval`, depending only on `Lz` and `LinearInputs`. -/
def highIntervalC (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  let K := highIntervalK Lz hL HL
  max (max HL.C_pde (max (upperProductsConst Lz) (4 * pipeEllipticK Lz hL HL ^ 2)))
      (16 * (8 * K ^ 3) ^ 3)

lemma highIntervalC_ge_Cpde (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    HL.C_pde ≤ highIntervalC Lz hL HL :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma highIntervalC_ge_6400 (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    6400 ≤ highIntervalC Lz hL HL :=
  HL.constant_large.trans (highIntervalC_ge_Cpde Lz hL HL)

lemma highIntervalC_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ highIntervalC Lz hL HL :=
  (by norm_num : (1 : ℝ) ≤ 6400).trans (highIntervalC_ge_6400 Lz hL HL)

/-- Combined roll coefficient dominating both `highIntervalC` and the direct roll test constant. -/
def highIntervalRollCost (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max (highIntervalC Lz hL HL) (8 * diskTestsConst Lz hL HL ^ 3)

lemma highIntervalRollCost_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ highIntervalRollCost Lz hL HL :=
  (highIntervalC_ge_one Lz hL HL).trans (le_max_left _ _)

/-- Combined interval cost constant replacing `highCost` with `highIntervalC`. -/
def highIntervalCost (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max (4 * highIntervalRollCost Lz hL HL ^ 2) (max (Real.sqrt (agmonConst Lz)) (Lz ^ (-(1 / 2 : ℝ))))

lemma highIntervalC_le_cost (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    highIntervalC Lz hL HL ≤ highIntervalCost Lz hL HL := by
  have h1 : 1 ≤ highIntervalRollCost Lz hL HL := highIntervalRollCost_ge_one Lz hL HL
  have h2 : highIntervalC Lz hL HL ≤ highIntervalRollCost Lz hL HL := le_max_left _ _
  have h3 : highIntervalRollCost Lz hL HL ≤ 4 * highIntervalRollCost Lz hL HL ^ 2 := by nlinarith only [h1]
  exact h2.trans (h3.trans (le_max_left _ _))

/-- Small-roll threshold paired with `highIntervalK` and `highIntervalC`. -/
def highIntervalCns (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hLoc : LocalTheory Lz) : ℝ :=
  let K := highIntervalK Lz hL HL
  min hLoc.c_ns (8 * K ^ 3)⁻¹

lemma highIntervalCns_bounds (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hLoc : LocalTheory Lz) :
    0 < highIntervalCns Lz hL HL hLoc ∧ highIntervalCns Lz hL HL hLoc ≤ 1 := by
  have hK : 1 ≤ highIntervalK Lz hL HL := highIntervalK_ge_one Lz hL HL
  exact ⟨lt_min hLoc.hc_ns.1 (by positivity), (min_le_left _ _).trans hLoc.hc_ns.2⟩

lemma highInterval_diskConstants (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hLoc : LocalTheory Lz) :
    DiskConstants (highIntervalK Lz hL HL) (highIntervalC Lz hL HL) (highIntervalCns Lz hL HL hLoc) := by
  set K := highIntervalK Lz hL HL
  have hK : 1 ≤ K := highIntervalK_ge_one Lz hL HL
  have hK3 : 0 < 8 * K ^ 3 := by positivity
  refine ⟨hK, ?_, le_max_right _ _⟩
  calc 8 * K ^ 3 * highIntervalCns Lz hL HL hLoc
      ≤ 8 * K ^ 3 * (8 * K ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hK3.le
    _ = 1 := mul_inv_cancel₀ hK3.ne'

/-! ## Unweighted roll time-derivative bounds from weighted `q = (e^{α t} m)_t` -/

private lemma disk_normL2_sub_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : Space2 → F} (hf : MemLp f 2 diskMeasure) (hg : MemLp g 2 diskMeasure) :
    normL2Disk (fun y => f y - g y) ≤ normL2Disk f + normL2Disk g := by
  let fp := hf.toLp f
  let gp := hg.toLp g
  have h1 : normL2Disk (fun y => f y - g y) = ‖fp - gp‖ := by
    rw [Lp.norm_def]; unfold normL2Disk normLpDisk; congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub fp gp, hf.coeFn_toLp, hg.coeFn_toLp] with y hsub hfp hgp
    rw [hsub, Pi.sub_apply, hfp, hgp]
  rw [h1]
  exact (norm_sub_le fp gp).trans_eq (by rw [Lp.norm_toLp f hf, Lp.norm_toLp g hg]; rfl)

private lemma disk_normGrad_smul {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    {c : ℝ} (hc : 0 ≤ c) {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normGradL2Disk (fun y => c • f y) = c * normGradL2Disk f := by
  have hcf : ContDiffOn ℝ ∞ (fun y => c • f y) ClosedDisk := hf.const_smul c
  have hterm (i : Fin 2) : normL2Disk (weakDerivDisk i (fun y => c • f y)) =
      c * normL2Disk (weakDerivDisk i f) := by
    have h1 : weakDerivDisk i (fun y => c • f y) =ᵐ[diskMeasure] fun y => c • diskD i f y := by
      filter_upwards [disk_weakDeriv_eq_ae hcf i, ae_restrict_mem disk_isOpen.measurableSet] with y hy hmem
      rw [hy, ← diskD_eq_partial2 hmem i]
      have hfd := (hf.differentiableOn (by simp) y (disk_sub_closed hmem)).hasFDerivWithinAt
      unfold diskD
      change fderivWithin ℝ (c • f) ClosedDisk y (basis2 i) = _
      rw [(hfd.const_smul c).fderivWithin (closedDisk_unique y (disk_sub_closed hmem)),
        smul_apply]
    have h2 : weakDerivDisk i f =ᵐ[diskMeasure] diskD i f := by
      filter_upwards [disk_weakDeriv_eq_ae hf i, ae_restrict_mem disk_isOpen.measurableSet] with y hy hmem
      rw [hy, ← diskD_eq_partial2 hmem i]
    rw [normL2Disk_congr_ae h1, normL2Disk_congr_ae h2, disk_norm_smul hc]
  unfold normGradL2Disk
  conv_rhs => rw [← Real.sqrt_sq hc]
  rw [← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm i, mul_pow]

private lemma disk_normGrad_sub_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    {f g : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    normGradL2Disk (fun y => f y - g y) ≤ normGradL2Disk f + normGradL2Disk g := by
  have hsub : ContDiffOn ℝ ∞ (fun y => f y - g y) ClosedDisk := hf.sub hg
  have hterm (i : Fin 2) :
      normL2Disk (weakDerivDisk i (fun y => f y - g y)) ≤
        normL2Disk (weakDerivDisk i f) + normL2Disk (weakDerivDisk i g) := by
    have h1 : weakDerivDisk i (fun y => f y - g y) =ᵐ[diskMeasure]
        fun y => diskD i f y - diskD i g y := by
      filter_upwards [disk_weakDeriv_eq_ae hsub i, ae_restrict_mem disk_isOpen.measurableSet] with y hy hmem
      rw [hy, ← diskD_eq_partial2 hmem i]
      have hfd1 := (hf.differentiableOn (by simp) y (disk_sub_closed hmem)).hasFDerivWithinAt
      have hfd2 := (hg.differentiableOn (by simp) y (disk_sub_closed hmem)).hasFDerivWithinAt
      unfold diskD
      rw [(hfd1.fun_sub hfd2).fderivWithin (closedDisk_unique y (disk_sub_closed hmem)),
        sub_apply]
    have h2 : weakDerivDisk i f =ᵐ[diskMeasure] diskD i f := by
      filter_upwards [disk_weakDeriv_eq_ae hf i, ae_restrict_mem disk_isOpen.measurableSet] with y hy hmem
      rw [hy, ← diskD_eq_partial2 hmem i]
    have h3 : weakDerivDisk i g =ᵐ[diskMeasure] diskD i g := by
      filter_upwards [disk_weakDeriv_eq_ae hg i, ae_restrict_mem disk_isOpen.measurableSet] with y hy hmem
      rw [hy, ← diskD_eq_partial2 hmem i]
    rw [normL2Disk_congr_ae h1, normL2Disk_congr_ae h2, normL2Disk_congr_ae h3]
    exact disk_normL2_sub_le
      (disk_memLp_two ((hf.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
      (disk_memLp_two ((hg.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
  let a : Space2 := mkSpace2 (normL2Disk (weakDerivDisk 0 f)) (normL2Disk (weakDerivDisk 1 f))
  let b : Space2 := mkSpace2 (normL2Disk (weakDerivDisk 0 g)) (normL2Disk (weakDerivDisk 1 g))
  have ha : ‖a‖ = normGradL2Disk f := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; unfold normGradL2Disk
    rw [Fin.sum_univ_two]; simp [a, mkSpace2, Real.norm_eq_abs, sq_abs]
  have hb : ‖b‖ = normGradL2Disk g := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; unfold normGradL2Disk
    rw [Fin.sum_univ_two]; simp [b, mkSpace2, Real.norm_eq_abs, sq_abs]
  have hle : normGradL2Disk (fun y => f y - g y) ≤ ‖a + b‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; unfold normGradL2Disk
    rw [Fin.sum_univ_two]
    apply Real.sqrt_le_sqrt
    refine add_le_add ?_ ?_
    · simp only [a, b, mkSpace2, PiLp.add_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm 0) 2
    · simp only [a, b, mkSpace2, PiLp.add_apply, WithLp.equiv_symm_apply, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm 1) 2
  exact hle.trans ((norm_add_le a b).trans_eq (by rw [ha, hb]))

private lemma unweighted_roll_dt_bounds {Lz ν c0 Tmax T U₀ : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hc0 : 0 < c0)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0,
      ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (_hU₀ : 0 ≤ U₀)
    (hq_sup : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Disk (fun y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t) ≤ U₀)
    (hq_grad_mem : MemLp (fun t => normGradL2Disk
      (fun y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hq_grad_bd : timeL2 T (fun t => normGradL2Disk
      (fun y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t)) ≤ ν ^ (-(1 / 2 : ℝ)) * U₀) :
    let E0h := zeroRollEnergy Lz ν c0 u T
    let E0h_dt := U₀ + c0 * ν * E0h
    (∀ t ∈ Ioo (0 : ℝ) T, normL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t) ≤ E0h_dt) ∧
    MemLp (fun t => normGradL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)) ∧
    timeL2 T (fun t => normGradL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) ≤
      ν ^ (-(1 / 2 : ℝ)) * E0h_dt := by
  intro E0h E0h_dt
  set α := c0 * ν
  have hα : 0 ≤ α := mul_nonneg hc0.le hν.le
  obtain ⟨hm, _, _⟩ := disk_mean_smooth hL hs
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk) :=
    isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  have hexp_sm : ContDiff ℝ ∞ (fun p : ℝ × Space2 => Real.exp (α * p.1)) := by fun_prop
  have hW_sm : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => Real.exp (α * p.1) • zeroModeHoriz Lz (u p.1) p.2)
      (Ioo 0 Tmax ×ˢ ClosedDisk) := hexp_sm.contDiffOn.smul hm
  let q_cl : ℝ × Space2 → Space2 := fun p =>
    fderivWithin ℝ (fun r : ℝ × Space2 => Real.exp (α * r.1) • zeroModeHoriz Lz (u r.1) r.2)
      (Ioo 0 Tmax ×ˢ ClosedDisk) p (1, 0)
  have hq_cl_sm : ContDiffOn ℝ ∞ q_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hW_sm.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  let m_t (t : ℝ) (y : Space2) : Space2 := deriv (fun s => zeroModeHoriz Lz (u s) y) t
  let W (t : ℝ) (y : Space2) : Space2 := Real.exp (α * t) • zeroModeHoriz Lz (u t) y
  let q (t : ℝ) (y : Space2) : Space2 := deriv (fun s => W s y) t
  have hrel (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (y : Space2) (hy : y ∈ Disk) :
      m_t t y = Real.exp (-(α * t)) • (q_cl (t, y) - α • W t y) ∧ q t y = q_cl (t, y) := by
    have hm_d : DifferentiableAt ℝ (fun s => zeroModeHoriz Lz (u s) y) t := by
      have hc : ContDiffOn ℝ ∞ (fun s => zeroModeHoriz Lz (u s) y) (Ioo 0 Tmax) :=
        hm.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs' => ⟨hs', disk_sub_closed hy⟩
      exact (hc.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (α * s)) (α * Real.exp (α * t)) t := by
      have h1 := ((hasDerivAt_id t).const_mul α).exp
      simpa [mul_comm] using h1
    have hprod := hexp_d.fun_smul hm_d.hasDerivAt
    have hq_eq_cl : q t y = q_cl (t, y) := by
      have hd := (hW_sm.differentiableOn (by simp) (t, y) ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
      have hp : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
        HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y)
      have hmem : ∀ᶠ s in 𝓝 t, (s, y) ∈ Ioo 0 Tmax ×ˢ ClosedDisk := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using ⟨hs', disk_sub_closed hy⟩
      exact (hd.comp_hasDerivAt (f := fun s : ℝ => (s, y)) t hp hmem).deriv
    have hq_val : q_cl (t, y) = α • W t y + Real.exp (α * t) • m_t t y := by
      rw [← hq_eq_cl]
      change deriv (fun s => Real.exp (α * s) • zeroModeHoriz Lz (u s) y) t = _
      rw [hprod.deriv]; unfold W m_t; rw [mul_smul]; abel
    refine ⟨?_, hq_eq_cl⟩
    rw [hq_val, add_sub_cancel_left, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hmt_mem := (roll_dt_regularity (α := 0) hL hν le_rfl hs hH2_all hH2_cont hT).2.2
  have hmt_mem' : MemLp (fun t => normGradL2Disk (m_t t)) 2 (volume.restrict (Ioo 0 T)) := by
    refine hmt_mem.ae_eq (ae_of_all _ fun t => ?_)
    dsimp only [m_t]; simp [zero_mul, Real.exp_zero, one_smul]
  -- Pointwise L² and Grad bounds for `m_t` on `Ioo 0 T`
  have hpt_L2 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : normL2Disk (m_t t) ≤ E0h_dt := by
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hae_m : m_t t =ᵐ[diskMeasure] fun y => Real.exp (-(α * t)) • (q_cl (t, y) - α • W t y) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (hrel t htm y hy).1
    have hae_q : q t =ᵐ[diskMeasure] fun y => q_cl (t, y) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (hrel t htm y hy).2
    have hq_sm_t : ContDiffOn ℝ ∞ (fun y => q_cl (t, y)) ClosedDisk :=
      hq_cl_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
    have hW_sm_t : ContDiffOn ℝ ∞ (W t) ClosedDisk :=
      hW_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
    have hexp_le : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα, ht.1])
    rw [normL2Disk_congr_ae hae_m, disk_norm_smul (Real.exp_pos _).le]
    have hsub := disk_normL2_sub_le (disk_memLp_two hq_sm_t.continuousOn)
      (disk_memLp_two (hW_sm_t.continuousOn.const_smul α))
    change normL2Disk (fun y => q_cl (t, y) - α • W t y) ≤
      normL2Disk (fun y => q_cl (t, y)) + normL2Disk (fun y => α • W t y) at hsub
    rw [← normL2Disk_congr_ae hae_q, disk_norm_smul hα] at hsub
    have hW_le : normL2Disk (W t) ≤ E0h := by
      have h1 : normL2Disk (W t) = Real.exp (α * t) * normL2Disk (zeroModeHoriz Lz (u t)) :=
        disk_norm_smul (Real.exp_pos _).le (zeroModeHoriz Lz (u t))
      have h2 : normL2Disk (zeroModeHoriz Lz (u t)) ≤ normH1Disk (zeroModeHoriz Lz (u t)) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      have h3 := (zeroRollEnergy_properties hL hν hc0.le hs).2.2.1 T hT t (Ioo_subset_Icc_self ht)
      rw [h1]
      exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h3
    calc Real.exp (-(α * t)) * normL2Disk (fun y => q_cl (t, y) - α • W t y)
        ≤ 1 * (normL2Disk (q t) + α * normL2Disk (W t)) :=
          mul_le_mul hexp_le hsub ENNReal.toReal_nonneg zero_le_one
      _ = normL2Disk (q t) + α * normL2Disk (W t) := one_mul _
      _ ≤ U₀ + α * E0h := add_le_add (hq_sup t ht) (mul_le_mul_of_nonneg_left hW_le hα)
  have hpt_grad (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normGradL2Disk (m_t t) ≤
        normGradL2Disk (q t) + α * (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) := by
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hq_sm_t : ContDiffOn ℝ ∞ (fun y => q_cl (t, y)) ClosedDisk :=
      hq_cl_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
    have hW_sm_t : ContDiffOn ℝ ∞ (W t) ClosedDisk :=
      hW_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
    have hm_sm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
      hm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
    have hae_m : m_t t =ᵐ[diskMeasure] fun y => Real.exp (-(α * t)) • (q_cl (t, y) - α • W t y) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (hrel t htm y hy).1
    have hae_q : q t =ᵐ[diskMeasure] fun y => q_cl (t, y) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (hrel t htm y hy).2
    have hgrad_congr {f g : Space2 → Space2} (he : f =ᵐ[diskMeasure] g) :
        normGradL2Disk f = normGradL2Disk g := by
      unfold normGradL2Disk; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hwk : weakDerivDisk i f =ᵐ[diskMeasure] weakDerivDisk i g := by
        by_cases hex : ∃ v, HasWeakDerivDisk i f v
        · obtain ⟨v, hv⟩ := hex
          have hv' : HasWeakDerivDisk i g v := ⟨hv.1.ae_eq he, hv.2.1, fun ψ hψ => by
            have hL' : (∫ y in Disk, partial2 i ψ y • g y) = ∫ y in Disk, partial2 i ψ y • f y :=
              integral_congr_ae (he.mono fun y hy => by dsimp only; rw [hy])
            rw [hL']; exact hv.2.2 ψ hψ⟩
          have hf_w : HasWeakDerivDisk i f (weakDerivDisk i f) := by
            unfold weakDerivDisk; rw [dite_eq_left ⟨v, hv⟩]; exact (⟨v, hv⟩ : ∃ v, HasWeakDerivDisk i f v).choose_spec
          have hg_w : HasWeakDerivDisk i g (weakDerivDisk i g) := by
            unfold weakDerivDisk; rw [dite_eq_left ⟨v, hv'⟩]; exact (⟨v, hv'⟩ : ∃ v, HasWeakDerivDisk i g v).choose_spec
          exact (disk_weak_unique hf_w hv).trans (disk_weak_unique hg_w hv').symm
        · have hex' : ¬∃ v, HasWeakDerivDisk i g v := fun ⟨v, hv'⟩ => hex ⟨v, hv'.1.ae_eq he.symm, hv'.2.1,
            fun ψ hψ => by
              have hL' : (∫ y in Disk, partial2 i ψ y • f y) = ∫ y in Disk, partial2 i ψ y • g y :=
                integral_congr_ae (he.mono fun y hy => by dsimp only; rw [hy])
              rw [hL']; exact hv'.2.2 ψ hψ⟩
          unfold weakDerivDisk; rw [dite_eq_right hex, dite_eq_right hex']
      rw [normL2Disk_congr_ae hwk]
    rw [hgrad_congr hae_m]
    have hsm1 := disk_normGrad_smul (Real.exp_pos (-(α * t))).le (hq_sm_t.sub (hW_sm_t.const_smul α))
    change normGradL2Disk (fun y => Real.exp (-(α * t)) • (q_cl (t, y) - α • W t y)) ≤ _
    rw [hsm1]
    have hexp_le : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα, ht.1])
    have hsub := disk_normGrad_sub_le hq_sm_t (hW_sm_t.const_smul α)
    have hsm2 := disk_normGrad_smul hα hW_sm_t
    have hsm3 := disk_normGrad_smul (Real.exp_pos (α * t)).le hm_sm_t
    change normGradL2Disk (fun y => q_cl (t, y) - α • W t y) ≤
      normGradL2Disk (fun y => q_cl (t, y)) + normGradL2Disk (fun y => α • W t y) at hsub
    rw [← hgrad_congr hae_q, hsm2, hsm3] at hsub
    have hgh2 : normGradL2Disk (zeroModeHoriz Lz (u t)) ≤ normH2Disk (zeroModeHoriz Lz (u t)) :=
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
    calc Real.exp (-(α * t)) * normGradL2Disk (fun y => q_cl (t, y) - α • W t y)
        ≤ 1 * (normGradL2Disk (q t) + α * (Real.exp (α * t) * normGradL2Disk (zeroModeHoriz Lz (u t)))) :=
          mul_le_mul hexp_le hsub (Real.sqrt_nonneg _) zero_le_one
      _ = normGradL2Disk (q t) + α * (Real.exp (α * t) * normGradL2Disk (zeroModeHoriz Lz (u t))) := one_mul _
      _ ≤ normGradL2Disk (q t) + α * (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgh2 (Real.exp_pos _).le) hα)
  refine ⟨hpt_L2, hmt_mem', ?_⟩
  let g_r (t : ℝ) : ℝ := Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))
  have hg_mem : MemLp g_r 2 (volume.restrict (Ioo 0 T)) := by
    have hc : ContinuousOn g_r (Ioo 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((zeroMode_H2_continuousOn hL hs).1.mono (Ioo_subset_Ioo le_rfl hT.2.le))
    refine (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Ioo)).mpr ?_
    exact (zeroMode_H2_sq_integrable hL hc0.le hν hs hT).1.congr (ae_of_all _ fun t => by
      dsimp only [g_r, α]; simp [Real.norm_eq_abs, mul_pow, sq_abs])
  have hg_bd : timeL2 T g_r ≤ ν ^ (-(1 / 2 : ℝ)) * E0h := by
    have hsq : ν * timeL2 T g_r ^ 2 ≤ E0h ^ 2 := by
      dsimp only [E0h, zeroRollEnergy, g_r, α]
      rw [Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hpow : (ν ^ (-(1 / 2 : ℝ))) ^ 2 = ν⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hν.le,
        show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have h1 : timeL2 T g_r ^ 2 ≤ (ν ^ (-(1 / 2 : ℝ)) * E0h) ^ 2 := by
      rw [mul_pow, hpow]
      have := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hν.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul] at this
    exact le_of_sq_le_sq h1 (mul_nonneg (Real.rpow_nonneg hν.le _) (zeroRollEnergy_nonneg _ _ _ _ _))
  have hle_lp : timeL2 T (fun t => normGradL2Disk (m_t t)) ≤
      timeL2 T (fun t => normGradL2Disk (q t)) + α * timeL2 T g_r := by
    have h1 : ‖hmt_mem'.toLp _‖ ≤ ‖hq_grad_mem.toLp _ + α • hg_mem.toLp _‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hmt_mem'.coeFn_toLp,
        Lp.coeFn_add (hq_grad_mem.toLp _) (α • hg_mem.toLp _),
        Lp.coeFn_smul α (hg_mem.toLp _), hq_grad_mem.coeFn_toLp, hg_mem.coeFn_toLp]
        with t ht hmt hadd hsm hq' hg'
      rw [hmt, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hq', hg',
        Real.norm_of_nonneg (show 0 ≤ normGradL2Disk (m_t t) from Real.sqrt_nonneg _)]
      change normGradL2Disk (m_t t) ≤ ‖normGradL2Disk (q t) + α * g_r t‖
      have hnn : 0 ≤ normGradL2Disk (q t) + α * g_r t :=
        add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hα (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)))
      rw [Real.norm_of_nonneg hnn]
      exact hpt_grad t ht
    have h2 : ‖hq_grad_mem.toLp _ + α • hg_mem.toLp _‖ ≤
        ‖hq_grad_mem.toLp _‖ + α * ‖hg_mem.toLp _‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hα]
    have h3 := h1.trans h2
    rwa [Lp.norm_toLp _ hmt_mem', Lp.norm_toLp _ hq_grad_mem, Lp.norm_toLp _ hg_mem] at h3
  calc timeL2 T (fun t => normGradL2Disk (m_t t))
      ≤ timeL2 T (fun t => normGradL2Disk (q t)) + α * timeL2 T g_r := hle_lp
    _ ≤ ν ^ (-(1 / 2 : ℝ)) * U₀ + α * (ν ^ (-(1 / 2 : ℝ)) * E0h) :=
        add_le_add hq_grad_bd (mul_le_mul_of_nonneg_left hg_bd hα)
    _ = ν ^ (-(1 / 2 : ℝ)) * E0h_dt := by dsimp only [E0h_dt, α]; ring

/-! ## `MemLp 2` of weighted `normH3Disk (zeroModeAxial Lz (u t))` on `Ioo 0 T` -/

private lemma zeroModeAxial_H3_memLp {Lz ν c0 Tmax T : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hc0 : 0 ≤ c0)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo 0 T)) :
    MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) 2
      (volume.restrict (Ioo 0 T)) := by
  have hα : 0 ≤ c0 * ν := mul_nonneg hc0 hν.le
  obtain ⟨_, hz, _⟩ := disk_mean_smooth hL hs
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk) :=
    isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let D1 (i : Fin 2) : ℝ × Space2 → ℝ := fun q =>
    fderivWithin ℝ (fun p : ℝ × Space2 => zeroModeAxial Lz (u p.1) p.2)
      (Ioo 0 Tmax ×ˢ ClosedDisk) q (0, basis2 i)
  let D2 (i j : Fin 2) : ℝ × Space2 → ℝ := fun q =>
    fderivWithin ℝ (D1 j) (Ioo 0 Tmax ×ˢ ClosedDisk) q (0, basis2 i)
  let D3 (i j k : Fin 2) : ℝ × Space2 → ℝ := fun q =>
    fderivWithin ℝ (D2 j k) (Ioo 0 Tmax ×ˢ ClosedDisk) q (0, basis2 i)
  have hD1_sm (i : Fin 2) : ContDiffOn ℝ ∞ (D1 i) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hz.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD2_sm (i j : Fin 2) : ContDiffOn ℝ ∞ (D2 i j) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    ((hD1_sm j).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD3_sm (i j k : Fin 2) : ContDiffOn ℝ ∞ (D3 i j k) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    ((hD2_sm j k).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hcont_int (g : ℝ × Space2 → ℝ) (hg : ContinuousOn g (Ioo 0 Tmax ×ˢ ClosedDisk)) :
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
        exact ((hg.norm.pow 2).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy => ⟨hcb (Metric.ball_subset_closedBall hs_b), hy⟩).mono disk_sub_closed
          |>.aestronglyMeasurable disk_isOpen.measurableSet
      · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
        exact (hM (s, y) ⟨Metric.ball_subset_closedBall hs_b, disk_sub_closed hy⟩).trans (le_max_left _ _)
      · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
        exact ((hg.norm.pow 2).comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs_m => ⟨hs_m, disk_sub_closed hy⟩).continuousAt (isOpen_Ioo.mem_nhds ht0)
    exact hca.continuousWithinAt
  have hD1_eq (i : Fin 2) (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      D1 i (t, y) = diskD i (zeroModeAxial Lz (u t)) y := by
    have hd := (hz.differentiableOn (by simp) (t, y) ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
    have hp := HasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) t y) (hasFDerivAt_id y)
    have hcomp := hd.comp_hasFDerivAt y hp
      ((disk_isOpen.eventually_mem hy).mono fun z hz' => ⟨ht, disk_sub_closed hz'⟩)
    rw [diskD_eq_partial2 hy i]; unfold partial2 D1
    exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hcomp.fderiv).symm
  have hD2_eq (i j : Fin 2) (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      D2 i j (t, y) = diskD i (diskD j (zeroModeAxial Lz (u t))) y := by
    have hd := ((hD1_sm j).differentiableOn (by simp) (t, y) ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
    have hp := HasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) t y) (hasFDerivAt_id y)
    have hcomp := hd.comp_hasFDerivAt y hp
      ((disk_isOpen.eventually_mem hy).mono fun z hz' => ⟨ht, disk_sub_closed hz'⟩)
    have hev : (fun z => D1 j (t, z)) =ᶠ[𝓝 y] diskD j (zeroModeAxial Lz (u t)) := by
      filter_upwards [disk_isOpen.mem_nhds hy] with z hz' using hD1_eq j t ht z hz'
    rw [diskD_eq_partial2 hy i]; unfold partial2 D2
    rw [← hev.fderiv_eq]
    exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hcomp.fderiv).symm
  have hD3_eq (i j k : Fin 2) (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      D3 i j k (t, y) = diskD i (diskD j (diskD k (zeroModeAxial Lz (u t)))) y := by
    have hd := ((hD2_sm j k).differentiableOn (by simp) (t, y) ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
    have hp := HasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) t y) (hasFDerivAt_id y)
    have hcomp := hd.comp_hasFDerivAt y hp
      ((disk_isOpen.eventually_mem hy).mono fun z hz' => ⟨ht, disk_sub_closed hz'⟩)
    have hev : (fun z => D2 j k (t, z)) =ᶠ[𝓝 y] diskD j (diskD k (zeroModeAxial Lz (u t))) := by
      filter_upwards [disk_isOpen.mem_nhds hy] with z hz' using hD2_eq j k t ht z hz'
    rw [diskD_eq_partial2 hy i]; unfold partial2 D3
    rw [← hev.fderiv_eq]
    exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hcomp.fderiv).symm
  have hcont_H3 : ContinuousOn (fun t => normH3Disk (zeroModeAxial Lz (u t))) (Ioo 0 Tmax) := by
    have hD3_c : ContinuousOn (fun t => normD3L2Disk (zeroModeAxial Lz (u t)) ^ 2) (Ioo 0 Tmax) := by
      refine (continuousOn_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ =>
        continuousOn_finsetSum (Finset.univ : Finset (Fin 2)) fun j _ =>
        continuousOn_finsetSum (Finset.univ : Finset (Fin 2)) fun k _ =>
          hcont_int (D3 i j k) (hD3_sm i j k).continuousOn).congr ?_
      intro t ht
      dsimp only
      have hz_t : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
        hz.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
      rw [normD3L2Disk_sq_eq_classical hz_t]
      have hint (i j k : Fin 2) : IntegrableOn (fun y => ‖D3 i j k (t, y)‖ ^ 2) Disk :=
        continuous_disk_integrable (((hD3_sm i j k).continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩).norm.pow 2)
      have heq_int : (∫ x in Disk, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          ‖diskD i (diskD j (diskD k (zeroModeAxial Lz (u t)))) x‖ ^ 2) =
          ∫ y in Disk, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖D3 i j k (t, y)‖ ^ 2 :=
        setIntegral_congr_fun disk_isOpen.measurableSet fun y hy =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by rw [hD3_eq i j k t ht y hy]
      rw [heq_int, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => hint i j k]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint i j k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => hint i j k]
    unfold normH3Disk
    exact (((zeroMode_H2_continuousOn hL hs).2.pow 2).add hD3_c).sqrt
  have hmeas : AEStronglyMeasurable
      (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t)))
      (volume.restrict (Ioo 0 T)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hcont_H3.mono (Ioo_subset_Ioo le_rfl hT.2.le))).aestronglyMeasurable measurableSet_Ioo
  -- Pointwise bound by `Lz^{-1/2} * exp(c0 ν T) * normH3Pipe Lz (u t)` on `Ioo 0 T`
  have hpt_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH3Disk (zeroModeAxial Lz (u t)) ≤ Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t) := by
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hu_H3 : InH3Pipe Lz (u t) := (hs.2.2.2.2.2.2.1.2 t htm).2.1
    have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
      hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hu_per : IsAxialPeriodic Lz (u t) := (hs.2.2.2.2.2.1 t htm.1 htm.2).2.1
    have hH2 := (zeroMode_H2_le_pipe hL hu_H3.1).2
    have hLz_inv : (Lz ^ (-(1 / 2 : ℝ))) ^ 2 = Lz⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le,
        show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hz_t : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
      hz.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
    have hpart {v : Space3 → Space3} (hv : ContDiffOn ℝ ∞ v PipeOpen) (hpv : IsAxialPeriodic Lz v)
        {y : Space2} (hy : y ∈ Disk) (i : Fin 2) :
        diskD i (zeroModeAxial Lz v) y = zeroModeAxial Lz (partial3 i.castSucc v) y := by
      rw [diskD_eq_partial2 hy i]
      have hx : embedDisk y ∈ PipeOpen := hy
      have hd := (mean_derivative Lz hv hx).differentiableAt.hasFDerivAt
      let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
      have he := (e.hasFDerivAt.comp _ hd).comp y embedDisk.hasFDerivAt
      unfold partial2 zeroModeAxial
      erw [he.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, embedDisk_basis]
      exact congrArg e (mean_partial hL hv hpv hx i.castSucc)
    have hu_o : ContDiffOn ℝ ∞ (u t) PipeOpen := hu_sm.mono open_sub_closed
    have hD3_pipe (i j k : Fin 2) :
        diskD i (diskD j (diskD k (zeroModeAxial Lz (u t)))) =ᵐ[diskMeasure]
          zeroModeAxial Lz (partial3 i.castSucc (partial3 j.castSucc (partial3 k.castSucc (u t)))) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      have h1 : ∀ z ∈ Disk, diskD k (zeroModeAxial Lz (u t)) z =
          zeroModeAxial Lz (partial3 k.castSucc (u t)) z := fun z hz' => hpart hu_o hu_per hz' k
      have h2 : ∀ z ∈ Disk, diskD j (diskD k (zeroModeAxial Lz (u t))) z =
          zeroModeAxial Lz (partial3 j.castSucc (partial3 k.castSucc (u t))) z := fun z hz' => by
        rw [diskD_congr_disk h1 hz' j]
        exact hpart (partial3_smooth hu_o _) (partial3_periodic hu_per _) hz' j
      rw [diskD_congr_disk h2 hy i]
      exact hpart (partial3_smooth (partial3_smooth hu_o _) _)
        (partial3_periodic (partial3_periodic hu_per _) _) hy i
    have hD3p_wk {f g : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe)
        (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) (he : f =ᵐ[pipeMeasure Lz] g) (a : Fin 3) :
        pipeD a f =ᵐ[pipeMeasure Lz] weakDerivPipe Lz a g := by
      have hw := (pipe_classical_partial_le_grad hL hf hp a).1
      have hg : HasWeakDerivPipe Lz a g (partial3 a f) := by
        refine ⟨hw.1.ae_eq he, hw.2.1, fun φ hφ => ?_⟩
        have h : (∫ x in PipeFund Lz, partial3 a φ x • g x) = ∫ x in PipeFund Lz, partial3 a φ x • f x :=
          integral_congr_ae (he.mono fun x hx => by dsimp only; rw [hx])
        rw [h]; exact hw.2.2 φ hφ
      refine EventuallyEq.trans ?_ (real_weakDerivPipe_eq_ae hL hg).symm
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using pipeD_eq_partial3 f a hx.1
    have hterm (i j k : Fin 2) :
        normL2Disk (diskD i (diskD j (diskD k (zeroModeAxial Lz (u t))))) ^ 2 ≤
          Lz⁻¹ * normL2Pipe Lz (weakDerivPipe Lz i.castSucc
            (weakDerivPipe Lz j.castSucc (weakDerivPipe Lz k.castSucc (u t)))) ^ 2 := by
      let f3 := pipeD i.castSucc (pipeD j.castSucc (pipeD k.castSucc (u t)))
      have hf3_sm : ContDiffOn ℝ ∞ f3 closedPipe :=
        pipeD_smooth (pipeD_smooth (pipeD_smooth hu_sm k.castSucc) j.castSucc) i.castSucc
      have hf3_eq : ∀ x ∈ PipeOpen, f3 x =
          partial3 i.castSucc (partial3 j.castSucc (partial3 k.castSucc (u t))) x := fun x hx => by
        have h2 : pipeD j.castSucc (pipeD k.castSucc (u t)) =ᶠ[𝓝 x]
            partial3 j.castSucc (partial3 k.castSucc (u t)) := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
          rw [pipeD_eq_partial3 _ j.castSucc hy]; unfold partial3
          have h1y : pipeD k.castSucc (u t) =ᶠ[𝓝 y] partial3 k.castSucc (u t) := by
            filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz' using pipeD_eq_partial3 _ k.castSucc hz'
          rw [h1y.fderiv_eq]; rfl
        dsimp only [f3]
        rw [pipeD_eq_partial3 _ i.castSucc hx]; unfold partial3; rw [h2.fderiv_eq]; rfl
      have hf3_mem : MemLp f3 2 (pipeMeasure Lz) :=
        (memLp_two_iff_integrable_sq_norm
          ((hf3_sm.continuousOn.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable
            (fund_measurable Lz))).mpr (continuous_pipe_integrable (hf3_sm.continuousOn.norm.pow 2))
      have hz_ae : diskD i (diskD j (diskD k (zeroModeAxial Lz (u t)))) =ᵐ[diskMeasure]
          zeroModeAxial Lz f3 := by
        filter_upwards [hD3_pipe i j k, ae_restrict_mem disk_isOpen.measurableSet] with y hy hmem
        rw [hy]; unfold zeroModeAxial axialMeanR
        exact congrArg (fun v : Space3 => v 2)
          (congrArg (Lz⁻¹ • ·) (setIntegral_congr_fun measurableSet_Ioo fun z _ =>
            (hf3_eq (mkSpace3 (y 0) (y 1) z) hmem).symm))
      have hw1 : pipeD k.castSucc (u t) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz k.castSucc (u t) :=
        hD3p_wk hu_sm (fun x _ => hu_per x) EventuallyEq.rfl k.castSucc
      have hw2 : pipeD j.castSucc (pipeD k.castSucc (u t)) =ᵐ[pipeMeasure Lz]
          weakDerivPipe Lz j.castSucc (weakDerivPipe Lz k.castSucc (u t)) :=
        hD3p_wk (pipeD_smooth hu_sm k.castSucc) (fun x _ => pipeD_periodic hu_per k.castSucc x) hw1 j.castSucc
      have hw3 : f3 =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i.castSucc
          (weakDerivPipe Lz j.castSucc (weakDerivPipe Lz k.castSucc (u t))) :=
        hD3p_wk (pipeD_smooth (pipeD_smooth hu_sm k.castSucc) j.castSucc)
          (fun x _ => pipeD_periodic (pipeD_periodic hu_per k.castSucc) j.castSucc x) hw2 i.castSucc
      rw [normL2Disk_congr_ae hz_ae, ← normL2Pipe_congr_ae hw3]
      have hdisk := (disk_norm_axialMeanR_le hL hf3_mem).2
      have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hdisk 2
      rwa [mul_pow, hLz_inv] at hsq
    have hD3_le : normD3L2Disk (zeroModeAxial Lz (u t)) ^ 2 ≤ Lz⁻¹ * normD3L2Pipe Lz (u t) ^ 2 := by
      rw [normD3L2Disk_sq_eq_diskD hz_t]
      unfold normD3L2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hsub3 (F : Fin 3 → ℝ) (hF : ∀ i, 0 ≤ F i) :
          (∑ i : Fin 2, F i.castSucc) ≤ ∑ i : Fin 3, F i := by
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one]
        linarith [hF 2]
      calc ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
              normL2Disk (diskD i (diskD j (diskD k (zeroModeAxial Lz (u t))))) ^ 2
          ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
              Lz⁻¹ * normL2Pipe Lz (weakDerivPipe Lz i.castSucc
                (weakDerivPipe Lz j.castSucc (weakDerivPipe Lz k.castSucc (u t)))) ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => hterm i j k
        _ = Lz⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
              normL2Pipe Lz (weakDerivPipe Lz i.castSucc
                (weakDerivPipe Lz j.castSucc (weakDerivPipe Lz k.castSucc (u t)))) ^ 2 := by
            simp_rw [← Finset.mul_sum]
        _ ≤ Lz⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (weakDerivPipe Lz k (u t)))) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hL.le)
            refine (Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ =>
              hsub3 (fun k => normL2Pipe Lz
                (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc (weakDerivPipe Lz k (u t)))) ^ 2)
                (fun _ => sq_nonneg _)).trans
              (hsub3 (fun j => ∑ k : Fin 3, normL2Pipe Lz
                (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j (weakDerivPipe Lz k (u t)))) ^ 2)
                (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans ?_
            exact hsub3 (fun i => ∑ j : Fin 3, ∑ k : Fin 3, normL2Pipe Lz
              (weakDerivPipe Lz i (weakDerivPipe Lz j (weakDerivPipe Lz k (u t)))) ^ 2)
              (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    unfold normH3Disk normH3Pipe
    rw [← Real.sqrt_sq (Real.rpow_nonneg hL.le (-(1 / 2 : ℝ))), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [hLz_inv, mul_add]
    have hH2_sq : normH2Disk (zeroModeAxial Lz (u t)) ^ 2 ≤ Lz⁻¹ * normH2Pipe Lz (u t) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hH2 2
      rwa [mul_pow, hLz_inv] at hsq
    exact add_le_add hH2_sq hD3_le
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hdom : IntegrableOn (fun t => (Real.exp (c0 * ν * T) * Lz ^ (-(1 / 2 : ℝ))) ^ 2 *
      normH3Pipe Lz (u t) ^ 2) (Ioo 0 T) := hH3_int.const_mul _
  refine hdom.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t)) from
      mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), ← mul_pow]
  have hexp : Real.exp (c0 * ν * t) ≤ Real.exp (c0 * ν * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hα)
  exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    ((mul_le_mul hexp (hpt_le t ht) (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)) 2

/-! ## Master Theorem: Complete `HighInterval` construction from `LinearInputs` + `LocalTheory` -/

set_option maxHeartbeats 1200000 in
/-- Constructs `HighInterval` on every `T ∈ (0, Tmax)` directly from `LinearInputs` and `LocalTheory`. -/
theorem high_interval_build {Lz : ℝ} (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (hLoc : LocalTheory Lz)
    {ν μ c0 Tmax : ℝ} {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hc0 : 0 < c0) (hc0' : c0 ≤ (1 / 4 : ℝ) * min lambda1Disk 1) (hc0μ : c0 * ν ≤ μ)
    (_hTmax : 0 < Tmax) (hu3 : InH3Pipe Lz u_in) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) :
    ∀ T ∈ Set.Ioo (0 : ℝ) Tmax, ∃ h dth hsup : ℝ,
      HighInterval Lz ν μ c0 T Tmax (highIntervalC Lz hL HL) (highIntervalCns Lz hL HL hLoc) u_in u P h dth hsup := by
  intro T hT
  obtain ⟨hH2_all, hH2_cont, hH3_int_all⟩ := (hLoc.ns_local_wellposedness ν hν).2.2 u_in Tmax u P hu3 hs
  have hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo 0 T) := hH3_int_all T hT.1 hT.2
  have hC1 : 1 ≤ highIntervalC Lz hL HL := highIntervalC_ge_one Lz hL HL
  set K_disk := highIntervalK Lz hL HL
  set C_hi := highIntervalC Lz hL HL
  set c_hi := highIntervalCns Lz hL HL hLoc
  have hK_ell : highDiskEllipticK Lz hL HL ≤ K_disk := (le_max_left _ _).trans (le_max_left _ _)
  have hK_tst : highDiskTestsK Lz hL HL ≤ K_disk := (le_max_right _ _).trans (le_max_left _ _)
  have hK_ini : rollInitConst Lz ≤ K_disk := le_max_right _ _
  have hC_prod : upperProductsConst Lz ≤ C_hi :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hC_pipe : 4 * pipeEllipticK Lz hL HL ^ 2 ≤ C_hi :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hα : 0 ≤ c0 * ν := mul_nonneg hc0.le hν.le
  have hα_le_ν : c0 * ν ≤ ν := by
    have hc1 : c0 ≤ 1 := by linarith only [hc0', min_le_right lambda1Disk 1]
    exact mul_le_of_le_one_left hν.le hc1
  -- 1. Unconditional time-derivative regularity (`HighTimeDeriv`)
  obtain ⟨hdtW_bdd, hdtW_mem, hdtW_grad_mem⟩ :=
    fluctuation_dt_regularity (μ := μ) hL hν hμ.le hs hH2_all hH2_cont hT
  obtain ⟨hq_bdd, _, hq_grad_mem⟩ :=
    roll_dt_regularity (α := c0 * ν) hL hν hα hs hH2_all hH2_cont hT
  have hq_init := roll_dt_init_bound hL hν hν1 hα hα_le_ν hu3 hs hH2_all hH2_cont hT
  have hbt_mem := streak_dt_regularity hL hν hs hH2_all hH2_cont hT
  -- 2. H³ time-signal integrability (`HighH3Signals`)
  have hH3_mem := (high_time_signals_memLp hL hμ.le hs hT hH3_int).2.2
  -- 3. Higher disk tests `.rollTime` and `.streakGradient` (`HighDiskTests`)
  obtain ⟨hU₀_nn, hU₀_le, hE0hdt_le, hq_sup, hq_grad_bd, hroll_tests⟩ :=
    build_rollTime_diskTests hL HL hν hν1 hμ hμ1 hc0 hc0' hc0μ hK_tst hK_ini
      hs hT hH2_all hH2_cont hH3_int hq_bdd hq_grad_mem hq_init hdtW_bdd hdtW_grad_mem
  obtain ⟨hE0z2_nn, hZ_Icc, hZ_H3_bd, hstreak_tests⟩ :=
    build_streakGradient_diskTests hL HL hν hμ hc0 hc0' hc0μ hK_tst
      hs hT hH2_all hH2_cont hH3_int
  set w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
  set dtW : ℝ → Space3 → Space3 := fun t x => deriv (fun s => w s x) t
  set E0h := zeroRollEnergy Lz ν c0 u T
  set q_roll : ℝ → Space2 → Space2 := fun t y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t
  set U₀ := Real.sqrt (sSup ((fun t => normL2Disk (q_roll t) ^ 2) '' Ioo 0 T) +
    ν * timeL2 T (fun t => normGradL2Disk (q_roll t)) ^ 2)
  set E0h_dt := U₀ + c0 * ν * E0h
  set Z_w : ℝ → Space2 → ℝ := fun t y => Real.exp (c0 * ν * t) * zeroModeAxial Lz (u t) y
  set A_lap := sSup ((fun t => normL2Disk (lap2R (Z_w t)) ^ 2) '' Ioo 0 T)
  set Z_lap := timeL2 T (fun t => normGradL2Disk (lap2R (Z_w t))) ^ 2
  set E0z2 := 60 * Real.sqrt (A_lap + ν * Z_lap)
  have hE0h_dt_nn : 0 ≤ E0h_dt := hU₀_nn.trans hU₀_le
  have hq_sup_dt : ∀ t ∈ Ioo 0 T, normL2Disk (q_roll t) ≤ E0h_dt :=
    fun t ht => (hq_sup t ht).trans hU₀_le
  have hq_grad_bd_dt : timeL2 T (fun t => normGradL2Disk (q_roll t)) ≤ ν ^ (-(1 / 2 : ℝ)) * E0h_dt :=
    hq_grad_bd.trans (mul_le_mul_of_nonneg_left hU₀_le (Real.rpow_nonneg hν.le _))
  -- 4. Unweighted roll time-derivative bounds + `zeroModeAxial` H³ integrability
  obtain ⟨hmt_sup, hmt_grad_mem, hmt_grad_bd⟩ :=
    unweighted_roll_dt_bounds hL hν hc0 hs hT hH2_all hH2_cont hU₀_nn hq_sup hq_grad_mem hq_grad_bd
  have hZ_H3_mem := zeroModeAxial_H3_memLp hL hν hc0.le hs hT hH3_int
  have hZ_Ioo : ∀ t ∈ Ioo (0 : ℝ) T, Real.exp (c0 * ν * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2 :=
    fun t ht => hZ_Icc t (Ioo_subset_Icc_self ht)
  -- 5. Stationary disk `EllipticTest`s and `StreakRate` (`HighDiskElliptic`)
  have hdisk_H2 := build_disk_elliptic_H2 hL HL hν hμ hc0 hc0μ hK_ell hs hT hH2_all hH2_cont
    hE0h_dt_nn hq_sup_dt
  obtain ⟨hwh3_mem, hdisk_H3⟩ := build_disk_elliptic_H3 hL HL hν hμ hc0 hc0μ hK_ell hs hT
    hH2_all hH2_cont hH3_int hE0h_dt_nn hq_grad_mem hq_grad_bd_dt
  have hstreak_rate := build_streak_rate hL HL hν hμ hc0 hc0μ hK_ell hs hT
    hH2_all hH2_cont hH3_int hE0z2_nn hZ_Ioo hZ_H3_bd hbt_mem
  -- 6. Higher products `UpperProducts` (`HighProductsBuild`)
  obtain ⟨F, dth, hsup, hupper⟩ := build_upper_products hL hν hμ hμ1 hc0 hc0μ hC_prod hs hT
    hH2_all hH2_cont hH3_int hE0h_dt_nn hE0z2_nn hdtW_bdd hdtW_grad_mem
    hmt_sup hmt_grad_mem hmt_grad_bd hbt_mem hwh3_mem hZ_Ioo hZ_H3_mem hZ_H3_bd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dF, hF_jet, _⟩ := id hupper
  -- 7. Stationary 3D pipe H³ Stokes `EllipticTest PipeFirst` (`HighPipeStokesH3`)
  have hpipe_H3 := build_pipe_elliptic_H3 hL HL hν hμ hμ1 hs hT hF_jet hdtW_mem hdtW_grad_mem hH3_mem
  -- 8. Assemble `HighInterval`!
  set v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
  set v_LinfH2 := sSup ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T)
  set gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
  set v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
  set v_L2H3 := timeL2 T (fun t => normH3Pipe Lz (w t))
  set dv_LinfL4 := v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ)
  set dv_L2L4 := gradv_L2L2 ^ (1 / 4 : ℝ) * v_L2H2 ^ (3 / 4 : ℝ)
  set d2v_L2L4 := v_L2H2 ^ (1 / 4 : ℝ) * v_L2H3 ^ (3 / 4 : ℝ)
  set dv_L2Linf := v_L2H2 ^ (1 / 2 : ℝ) * v_L2H3 ^ (1 / 2 : ℝ)
  set wh_H3 := timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t)))
  set dtuz := timeL2 T (fun t => normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t))
  have hv1_nn : 0 ≤ v_LinfH1 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
  have hv2_nn : 0 ≤ v_LinfH2 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
  have hgv_nn : 0 ≤ gradv_L2L2 := ENNReal.toReal_nonneg
  have hv22_nn : 0 ≤ v_L2H2 := ENNReal.toReal_nonneg
  have hv32_nn : 0 ≤ v_L2H3 := ENNReal.toReal_nonneg
  have hdv_inf4_nn : 0 ≤ dv_LinfL4 := mul_nonneg (Real.rpow_nonneg hv1_nn _) (Real.rpow_nonneg hv2_nn _)
  have hdv_24_nn : 0 ≤ dv_L2L4 := mul_nonneg (Real.rpow_nonneg hgv_nn _) (Real.rpow_nonneg hv22_nn _)
  have hd2v_24_nn : 0 ≤ d2v_L2L4 := mul_nonneg (Real.rpow_nonneg hv22_nn _) (Real.rpow_nonneg hv32_nn _)
  have hdv_2inf_nn : 0 ≤ dv_L2Linf := mul_nonneg (Real.rpow_nonneg hv22_nn _) (Real.rpow_nonneg hv32_nn _)
  have hwh3_nn : 0 ≤ wh_H3 := ENNReal.toReal_nonneg
  have hdtuz_nn : 0 ≤ dtuz := ENNReal.toReal_nonneg
  refine ⟨‖F‖, dth, hsup, v_L2H3, dv_LinfL4, dv_L2L4, d2v_L2L4, dv_L2Linf, E0h_dt, wh_H3, E0z2, dtuz, F,
    ⟨hv32_nn, hdv_inf4_nn, hdv_24_nn, hd2v_24_nn, hdv_2inf_nn, hE0h_dt_nn, hwh3_nn, hE0z2_nn, hdtuz_nn⟩,
    rfl,
    ⟨pipeEllipticK Lz hL HL, pipeEllipticK_ge_one Lz hL HL, hC_pipe, hpipe_H3⟩,
    ?_, ?_, ?_, ?_,
    ⟨K_disk, U₀, highInterval_diskConstants Lz hL HL hLoc,
      hroll_tests, hU₀_nn, hU₀_le, hE0hdt_le, hstreak_tests, hdisk_H2, hdisk_H3, hstreak_rate⟩,
    hupper, hZ_Icc⟩
  · simpa only [mul_assoc] using le_mul_of_one_le_left hdv_inf4_nn hC1
  · simpa only [mul_assoc] using le_mul_of_one_le_left hdv_24_nn hC1
  · simpa only [mul_assoc] using le_mul_of_one_le_left hd2v_24_nn hC1
  · simpa only [mul_assoc] using le_mul_of_one_le_left hdv_2inf_nn hC1

end PipePoiseuille
