-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighDiskH3
public import PipePoiseuille.Proofs.HighPipeInterp
public import PipePoiseuille.Proofs.HighDiskSup
public import PipePoiseuille.Proofs.HighH3Signals
public import PipePoiseuille.Proofs.DiskMeanSlices
public import PipePoiseuille.Proofs.DiskStokesLift
public import PipePoiseuille.Proofs.DiskStokesRegularity
public import PipePoiseuille.Proofs.DiskGrisvardL4
public import PipePoiseuille.Proofs.DiskWeighted
public import PipePoiseuille.Proofs.StreakRate
public import PipePoiseuille.Proofs.HighAgmonSup

/-!
# Disk `H²`, `H³`, and Streak-Rate Elliptic Witnesses

Constructs the three disk elliptic witnesses required in `HighInterval`:
1. `build_disk_elliptic_H2`: `EllipticTest DiskSlice` for `wh_H2`.
2. `build_disk_elliptic_H3`: `MemLp` of `wh_H3` and `EllipticTest DiskFirst` for `wh_H3`.
3. `build_streak_rate`: `StreakRate` for `dtuz`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 0. Explicit Common Constant `highDiskEllipticK` -/

/-- Explicit common constant for the disk `H²`, `H³`, and streak-rate witnesses. -/
def highDiskEllipticK (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max (max 300 (diskStokesH3Const Lz hL HL))
      (Lz ^ (-(1 / 2 : ℝ)) * max 12 (9 * pipeL4Const Lz ^ 2))

lemma highDiskEllipticK_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ highDiskEllipticK Lz hL HL := by
  unfold highDiskEllipticK
  exact le_trans (by norm_num : (1 : ℝ) ≤ 300) ((le_max_left _ _).trans (le_max_left _ _))

/-! ## 1. Nonnegativity, `timeL2`, Disk Norm, and Space-Time `Lp` Helpers -/

private lemma normL2Disk_nonneg {F : Type*} [NormedAddCommGroup F] (f : Space2 → F) :
    0 ≤ normL2Disk f := ENNReal.toReal_nonneg

private lemma normGradL2Disk_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space2 → F) : 0 ≤ normGradL2Disk f := Real.sqrt_nonneg _

private lemma normH1Disk_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space2 → F) : 0 ≤ normH1Disk f := Real.sqrt_nonneg _

private lemma normH2Disk_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space2 → F) : 0 ≤ normH2Disk f := Real.sqrt_nonneg _

private lemma normD3L2Disk_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space2 → F) : 0 ≤ normD3L2Disk f := Real.sqrt_nonneg _

private lemma normH3Disk_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space2 → F) : 0 ≤ normH3Disk f := Real.sqrt_nonneg _

private lemma normLinfPipe_nonneg {Lz : ℝ} {F : Type*} [NormedAddCommGroup F] (f : Space3 → F) :
    0 ≤ normLinfPipe Lz f := ENNReal.toReal_nonneg

private lemma timeL2_nonneg (T : ℝ) (f : ℝ → ℝ) : 0 ≤ timeL2 T f := ENNReal.toReal_nonneg

private lemma timeL2_const_mul {T c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
    timeL2 T (fun t => c * f t) = c * timeL2 T f := by
  unfold timeL2 timeLp
  have h1 : (fun t => c * f t) = c • f := rfl
  rw [h1, eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg c), Real.norm_of_nonneg hc]

private lemma timeL2_add_le {T : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    timeL2 T (fun t => f t + g t) ≤ timeL2 T f + timeL2 T g := by
  unfold timeL2 timeLp
  have htri : eLpNorm (f + g) 2 (volume.restrict (Ioo (0 : ℝ) T)) ≤
      eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) T)) + eLpNorm g 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    eLpNorm_add_le (f := f) (g := g) (by norm_num)
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) htri).trans_eq
    (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma timeL2_mono_on {T : ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hle : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ f t ∧ f t ≤ g t) :
    timeL2 T f ≤ timeL2 T g := by
  unfold timeL2 timeLp
  refine ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ⟨h0, hfg⟩ := hle t ht
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hfg)]
  exact hfg

private lemma timeL2_congr_on {T : ℝ} {f g : ℝ → ℝ}
    (heq : ∀ t ∈ Ioo (0 : ℝ) T, f t = g t) :
    timeL2 T f = timeL2 T g := by
  unfold timeL2 timeLp
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using heq t ht

private lemma disk_integrable_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : Space2 → ℝ} (hψ : ContinuousOn ψ ClosedDisk) {w : Space2 → F} (hw : MemLp w 2 diskMeasure) :
    Integrable (fun x => ψ x • w x) diskMeasure :=
  ((disk_memLp_two hψ).norm.integrable_mul hw.norm).mono'
    ((disk_memLp_two hψ).aestronglyMeasurable.smul hw.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_smul]; rfl)

private lemma normL2Disk_add_sq_le_real {u v : Space2 → ℝ}
    (hu : ContinuousOn u ClosedDisk) (hv : ContinuousOn v ClosedDisk) :
    normL2Disk (fun x => u x + v x) ^ 2 ≤ 2 * normL2Disk u ^ 2 + 2 * normL2Disk v ^ 2 := by
  have huv : ContinuousOn (fun x => u x + v x) ClosedDisk := hu.add hv
  have hsq (w : Space2 → ℝ) (hw : ContinuousOn w ClosedDisk) :
      normL2Disk w ^ 2 = ∫ x in Disk, w x ^ 2 := by
    rw [normL2Disk_sq_eq_integral (disk_memLp_two hw)]
    exact setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by simp [Real.norm_eq_abs]
  rw [hsq _ huv, hsq _ hu, hsq _ hv]
  have i1 : Integrable (fun x => u x ^ 2) diskMeasure := continuous_disk_integrable (hu.pow 2)
  have i2 : Integrable (fun x => v x ^ 2) diskMeasure := continuous_disk_integrable (hv.pow 2)
  have hrhs : (∫ x, (2 * u x ^ 2 + 2 * v x ^ 2) ∂diskMeasure) =
      2 * (∫ x in Disk, u x ^ 2) + 2 * (∫ x in Disk, v x ^ 2) := by
    rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]; rfl
  rw [← hrhs]
  refine setIntegral_mono_on (continuous_disk_integrable (huv.pow 2))
    ((i1.const_mul 2).add (i2.const_mul 2)) disk_isOpen.measurableSet fun x _ => ?_
  nlinarith [sq_nonneg (u x - v x)]

private lemma normH1Disk_congr_ae {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    {f g : Space2 → F} (h : f =ᵐ[diskMeasure] g) :
    normH1Disk f = normH1Disk g := by
  unfold normH1Disk
  rw [normL2Disk_congr_ae h, normGradL2Disk_congr_ae h]

private lemma normH2Disk_congr_ae {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    {f g : Space2 → F} (h : f =ᵐ[diskMeasure] g) :
    normH2Disk f = normH2Disk g := by
  unfold normH2Disk
  rw [normH1Disk_congr_ae h, normHessL2Disk_congr_ae h]

private lemma normH1Disk_smul_inH1 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    {g : Space2 → E} (hg : InH1Disk g) (a : ℝ) :
    normH1Disk (fun y => a • g y) = |a| * normH1Disk g := by
  have hwk (i : Fin 2) : weakDerivDisk i (fun y => a • g y) =ᵐ[diskMeasure]
      fun y => a • weakDerivDisk i g y := by
    have hs' : HasWeakDerivDisk i g (weakDerivDisk i g) := by
      rw [weakDerivDisk, dite_eq_left (hg.2 i)]; exact (hg.2 i).choose_spec
    have h : HasWeakDerivDisk i (fun y => a • g y) (fun y => a • weakDerivDisk i g y) := by
      refine ⟨hg.1.const_smul a, hs'.2.1.const_smul a, fun φ hφ => ?_⟩
      have hl : (fun y => partial2 i φ y • a • g y) = fun y => a • partial2 i φ y • g y :=
        funext fun _ => smul_comm _ _ _
      have hr : (fun y => φ y • a • weakDerivDisk i g y) = fun y => a • φ y • weakDerivDisk i g y :=
        funext fun _ => smul_comm _ _ _
      change (∫ y in Disk, partial2 i φ y • a • g y) = -(∫ y in Disk, φ y • a • weakDerivDisk i g y)
      rw [hl, hr, integral_smul, integral_smul, hs'.2.2 φ hφ, smul_neg]
    have hex : ∃ v, HasWeakDerivDisk i (fun y => a • g y) v := ⟨_, h⟩
    rw [weakDerivDisk, dite_eq_left hex]; exact disk_weak_unique hex.choose_spec h
  have hL2 : normL2Disk (fun y => a • g y) = |a| * normL2Disk g := by
    unfold normL2Disk normLpDisk; change (eLpNorm (a • g) 2 diskMeasure).toReal = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg a), Real.norm_eq_abs]
  have hG : normGradL2Disk (fun y => a • g y) = |a| * normGradL2Disk g := by
    unfold normGradL2Disk
    have h1 (i : Fin 2) : normL2Disk (weakDerivDisk i (fun y => a • g y)) = |a| * normL2Disk (weakDerivDisk i g) := by
      rw [normL2Disk_congr_ae (hwk i)]
      unfold normL2Disk normLpDisk; change (eLpNorm (a • _) 2 diskMeasure).toReal = _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg a), Real.norm_eq_abs]
    simp_rw [h1, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg a)]
  unfold normH1Disk
  rw [hL2, hG, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg a)]

private lemma disk_H1_add_le {f g : Space2 → Space2}
    (hf : ContDiffOn ℝ ∞ f ClosedDisk) (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    normH1Disk (fun y => f y + g y) ≤ normH1Disk f + normH1Disk g := by
  let mkH1 (u : Space2 → Space2) (hu : ContDiffOn ℝ ∞ u ClosedDisk) : PiLp 2 (fun _ : Fin 3 => DiskSlice) :=
    WithLp.toLp 2 fun k : Fin 3 => match k with
      | 0 => (disk_memLp_two hu.continuousOn).toLp u
      | 1 => (disk_memLp_two (diskD_contDiffOn hu 0).continuousOn).toLp (diskD 0 u)
      | 2 => (disk_memLp_two (diskD_contDiffOn hu 1).continuousOn).toLp (diskD 1 u)
  have hn (u : Space2 → Space2) (hu : ContDiffOn ℝ ∞ u ClosedDisk) : ‖mkH1 u hu‖ = normH1Disk u := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ (normH1Disk_nonneg u)
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [mkH1, Lp.norm_toLp]
      unfold normH1Disk; rw [Real.sq_sqrt (by positivity), normGradL2Disk_sq_eq_diskD hu, Fin.sum_univ_two]
      change normL2Disk u ^ 2 + normL2Disk (diskD 0 u) ^ 2 + normL2Disk (diskD 1 u) ^ 2 ≤ _; linarith
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [mkH1, Lp.norm_toLp]
      unfold normH1Disk; rw [Real.sq_sqrt (by positivity), normGradL2Disk_sq_eq_diskD hu, Fin.sum_univ_two]
      change _ ≤ normL2Disk u ^ 2 + normL2Disk (diskD 0 u) ^ 2 + normL2Disk (diskD 1 u) ^ 2; linarith
  have hadd_v : mkH1 (fun y => f y + g y) (hf.add hg) = mkH1 f hf + mkH1 g hg := by
    ext k; fin_cases k
    · filter_upwards [(disk_memLp_two (hf.add hg).continuousOn).coeFn_toLp,
        Lp.coeFn_add ((disk_memLp_two hf.continuousOn).toLp f) ((disk_memLp_two hg.continuousOn).toLp g),
        (disk_memLp_two hf.continuousOn).coeFn_toLp, (disk_memLp_two hg.continuousOn).coeFn_toLp] with y h1 h2 h3 h4
      simp only [mkH1, PiLp.add_apply] at h2 ⊢; rw [h1, h2, Pi.add_apply, h3, h4]
    · filter_upwards [(disk_memLp_two (diskD_contDiffOn (hf.add hg) 0).continuousOn).coeFn_toLp,
        Lp.coeFn_add ((disk_memLp_two (diskD_contDiffOn hf 0).continuousOn).toLp _)
          ((disk_memLp_two (diskD_contDiffOn hg 0).continuousOn).toLp _),
        (disk_memLp_two (diskD_contDiffOn hf 0).continuousOn).coeFn_toLp,
        (disk_memLp_two (diskD_contDiffOn hg 0).continuousOn).coeFn_toLp,
        ae_restrict_mem disk_isOpen.measurableSet] with y h1 h2 h3 h4 hy
      simp only [mkH1, PiLp.add_apply] at h2 ⊢; rw [h1, h2, Pi.add_apply, h3, h4, diskD_add hf hg hy 0]
    · filter_upwards [(disk_memLp_two (diskD_contDiffOn (hf.add hg) 1).continuousOn).coeFn_toLp,
        Lp.coeFn_add ((disk_memLp_two (diskD_contDiffOn hf 1).continuousOn).toLp _)
          ((disk_memLp_two (diskD_contDiffOn hg 1).continuousOn).toLp _),
        (disk_memLp_two (diskD_contDiffOn hf 1).continuousOn).coeFn_toLp,
        (disk_memLp_two (diskD_contDiffOn hg 1).continuousOn).coeFn_toLp,
        ae_restrict_mem disk_isOpen.measurableSet] with y h1 h2 h3 h4 hy
      simp only [mkH1, PiLp.add_apply] at h2 ⊢; rw [h1, h2, Pi.add_apply, h3, h4, diskD_add hf hg hy 1]
  rw [← hn _ (hf.add hg), ← hn f hf, ← hn g hg, hadd_v]; exact norm_add_le _ _

private lemma disk_H1_neg {f : Space2 → Space2} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normH1Disk (fun y => -f y) = normH1Disk f := by
  have hL2 : normL2Disk (fun y => -f y) = normL2Disk f := by
    unfold normL2Disk normLpDisk; change (eLpNorm (-f) 2 diskMeasure).toReal = _; rw [eLpNorm_neg]
  have hG : normGradL2Disk (fun y => -f y) ^ 2 = normGradL2Disk f ^ 2 := by
    rw [normGradL2Disk_sq_eq_diskD hf.neg, normGradL2Disk_sq_eq_diskD hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hae : diskD i (fun y => -f y) =ᵐ[diskMeasure] fun y => -(diskD i f y) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using diskD_neg hy i
    rw [normL2Disk_congr_ae hae]
    have : normL2Disk (fun y => -(diskD i f y)) = normL2Disk (diskD i f) := by
      unfold normL2Disk normLpDisk; change (eLpNorm (-_) 2 diskMeasure).toReal = _; rw [eLpNorm_neg]
    rw [this]
  unfold normH1Disk; rw [hL2, hG]

private lemma disk_H1_sub_le {f g : Space2 → Space2}
    (hf : ContDiffOn ℝ ∞ f ClosedDisk) (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    normH1Disk (fun y => f y - g y) ≤ normH1Disk f + normH1Disk g := by
  have he : (fun y => f y - g y) = fun y => f y + (-g y) := funext fun y => sub_eq_add_neg _ _
  rw [he, ← disk_H1_neg hg]; exact disk_H1_add_le hf hg.neg

private lemma disk_normH3_smul {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) {a : ℝ} (ha : 0 ≤ a) :
    normH3Disk (fun x => a • f x) = a * normH3Disk f := by
  have hD3_sq : normD3L2Disk (fun x => a • f x) ^ 2 = (a * normD3L2Disk f) ^ 2 := by
    rw [mul_pow, normD3L2Disk_sq_eq_diskD (hf.const_smul a), normD3L2Disk_sq_eq_diskD hf,
      Finset.mul_sum]
    have hterm (i j k : Fin 2) :
        normL2Disk (diskD i (diskD j (diskD k (fun x => a • f x)))) ^ 2 =
          a ^ 2 * normL2Disk (diskD i (diskD j (diskD k f))) ^ 2 := by
      have hae : diskD i (diskD j (diskD k (fun x => a • f x))) =ᵐ[diskMeasure]
          fun x => a • diskD i (diskD j (diskD k f)) x := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
        rw [diskD_congr_disk (fun y hy =>
          diskD_congr_disk (fun z hz => diskD_const_smul a hz k) hy j) hx i,
          diskD_congr_disk (fun y hy => diskD_const_smul a hy j) hx i,
          diskD_const_smul a hx i]
      rw [normL2Disk_congr_ae hae, disk_norm_smul ha, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum]
  have hD3 : normD3L2Disk (fun x => a • f x) = a * normD3L2Disk f := by
    have h := congrArg Real.sqrt hD3_sq
    rwa [Real.sqrt_sq (normD3L2Disk_nonneg _), Real.sqrt_sq (mul_nonneg ha (normD3L2Disk_nonneg _))] at h
  unfold normH3Disk
  rw [(disk_weight_norms hf ha).2.2, hD3, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private lemma disk_rollEnergy_L2_le {Lz ν c0 T : ℝ} {u : RealFlow} (hν : 0 < ν) :
    timeL2 T (fun t => Real.exp (c0 * ν * t) * normH2Disk (zeroModeHoriz Lz (u t))) ≤
      ν ^ (-(1 / 2 : ℝ)) * zeroRollEnergy Lz ν c0 u T := by
  have hsq : ν * timeL2 T (fun t => Real.exp (c0 * ν * t) * normH2Disk (zeroModeHoriz Lz (u t))) ^ 2 ≤
      zeroRollEnergy Lz ν c0 u T ^ 2 := by
    unfold zeroRollEnergy
    rw [Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hnn : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * zeroRollEnergy Lz ν c0 u T :=
    mul_nonneg (Real.rpow_nonneg hν.le _) (zeroRollEnergy_nonneg _ _ _ _ _)
  apply le_of_sq_le_sq _ hnn
  rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν.le,
    show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  exact (le_inv_mul_iff₀ hν).mpr hsq

/-- Reverse triangle inequality for `normH2Disk` on `InH2Disk` functions. -/
private lemma abs_normH2Disk_sub_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    {f g : Space2 → F} (hf : InH2Disk f) (hg : InH2Disk g) :
    |normH2Disk f - normH2Disk g| ≤ normH2Disk (fun x => f x - g x) := by
  have hwk_spec {u : Space2 → F} (hu : InH1Disk u) (i : Fin 2) :
      HasWeakDerivDisk i u (weakDerivDisk i u) := by
    change HasWeakDerivDisk i u (if h : ∃ g, HasWeakDerivDisk i u g then Classical.choose h else 0)
    rw [dite_eq_left (hu.2 i)]; exact (hu.2 i).choose_spec
  have hsub_has {u v : Space2 → F} (hu : InH1Disk u) (hv : InH1Disk v) (i : Fin 2) :
      HasWeakDerivDisk i (fun x => u x - v x) (fun x => weakDerivDisk i u x - weakDerivDisk i v x) := by
    have hsu := hwk_spec hu i
    have hsv := hwk_spec hv i
    refine ⟨hu.1.sub hv.1, hsu.2.1.sub hsv.2.1, fun φ hφ => ?_⟩
    have h1 : (fun x => partial2 i φ x • (u x - v x)) =
        fun x => partial2 i φ x • u x - partial2 i φ x • v x := funext fun x => smul_sub _ _ _
    have h2 : (fun x => φ x • (weakDerivDisk i u x - weakDerivDisk i v x)) =
        fun x => φ x • weakDerivDisk i u x - φ x • weakDerivDisk i v x := funext fun x => smul_sub _ _ _
    have hφ_c : ContinuousOn φ ClosedDisk := hφ.1.continuous.continuousOn
    have hdφ_c : ContinuousOn (partial2 i φ) ClosedDisk :=
      ((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.continuousOn
    change (∫ x, (partial2 i φ x • (u x - v x)) ∂diskMeasure) =
      -(∫ x, (φ x • (weakDerivDisk i u x - weakDerivDisk i v x)) ∂diskMeasure)
    rw [h1, h2, integral_sub (disk_integrable_smul hdφ_c hu.1) (disk_integrable_smul hdφ_c hv.1),
      integral_sub (disk_integrable_smul hφ_c hsu.2.1) (disk_integrable_smul hφ_c hsv.2.1)]
    change (∫ x in Disk, partial2 i φ x • u x) - (∫ x in Disk, partial2 i φ x • v x) =
      -((∫ x in Disk, φ x • weakDerivDisk i u x) - (∫ x in Disk, φ x • weakDerivDisk i v x))
    rw [hsu.2.2 φ hφ, hsv.2.2 φ hφ]; abel
  have hsub_wk {u v : Space2 → F} (hu : InH1Disk u) (hv : InH1Disk v) (i : Fin 2) :
      weakDerivDisk i (fun x => u x - v x) =ᵐ[diskMeasure]
        fun x => weakDerivDisk i u x - weakDerivDisk i v x := by
    have hsub := hsub_has hu hv i
    have hex : ∃ w, HasWeakDerivDisk i (fun x => u x - v x) w := ⟨_, hsub⟩
    rw [weakDerivDisk, dite_eq_left hex]
    exact disk_weak_unique hex.choose_spec hsub
  have hsub_wk2 (i j : Fin 2) :
      weakDerivDisk i (weakDerivDisk j (fun x => f x - g x)) =ᵐ[diskMeasure]
        fun x => weakDerivDisk i (weakDerivDisk j f) x - weakDerivDisk i (weakDerivDisk j g) x :=
    (weakDerivDisk_congr_ae (hsub_wk hf.1 hg.1 j) i).trans (hsub_wk (hf.2 j) (hg.2 j) i)
  have hfg : InH2Disk (fun x => f x - g x) := by
    refine ⟨⟨hf.1.1.sub hg.1.1, fun i => ⟨_, hsub_has hf.1 hg.1 i⟩⟩, fun j => ?_⟩
    have h1 := hsub_wk hf.1 hg.1 j
    have hsub2 (i : Fin 2) := hsub_has (hf.2 j) (hg.2 j) i
    refine ⟨((hf.2 j).1.sub (hg.2 j).1).ae_eq h1.symm, fun i => ?_⟩
    refine ⟨_, (hsub2 i).1.ae_eq h1.symm, (hsub2 i).2.1, fun φ hφ => ?_⟩
    exact (integral_congr_ae (h1.mono fun x hx => congrArg (partial2 i φ x • ·) hx)).trans ((hsub2 i).2.2 φ hφ)
  have hwk2_mem (u : Space2 → F) (hu : InH2Disk u) (i j : Fin 2) :
      MemLp (weakDerivDisk i (weakDerivDisk j u)) 2 diskMeasure := (hwk_spec (hu.2 j) i).2.1
  let Ix := Unit ⊕ (Fin 2 ⊕ (Fin 2 × Fin 2))
  let mkVec (u : Space2 → F) (hu : InH2Disk u) : PiLp 2 (fun _ : Ix => Lp F 2 diskMeasure) :=
    WithLp.toLp 2 fun idx => match idx with
      | Sum.inl () => hu.1.1.toLp u
      | Sum.inr (Sum.inl i) => (hu.2 i).1.toLp (weakDerivDisk i u)
      | Sum.inr (Sum.inr (i, j)) => (hwk2_mem u hu i j).toLp (weakDerivDisk i (weakDerivDisk j u))
  have hnorm_sq (u : Space2 → F) (hu : InH2Disk u) : ‖mkVec u hu‖ ^ 2 = normH2Disk u ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    unfold normH2Disk normH1Disk normGradL2Disk normHessL2Disk
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      mkVec, Lp.norm_toLp]
    unfold normL2Disk normLpDisk
    ring
  have hnorm_eq (u : Space2 → F) (hu : InH2Disk u) : ‖mkVec u hu‖ = normH2Disk u := by
    have h := congrArg Real.sqrt (hnorm_sq u hu)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (normH2Disk_nonneg _)] at h
  have hdiff : mkVec f hf - mkVec g hg = mkVec (fun x => f x - g x) hfg := by
    ext idx
    rcases idx with ⟨⟩ | i | ⟨i, j⟩
    · filter_upwards [Lp.coeFn_sub (hf.1.1.toLp f) (hg.1.1.toLp g),
        hf.1.1.coeFn_toLp, hg.1.1.coeFn_toLp, hfg.1.1.coeFn_toLp] with x h1 h2 h3 h4
      simp only [mkVec, PiLp.sub_apply] at h1 ⊢
      rw [h1, Pi.sub_apply, h2, h3, h4]
    · filter_upwards [Lp.coeFn_sub ((hf.2 i).1.toLp _) ((hg.2 i).1.toLp _),
        (hf.2 i).1.coeFn_toLp, (hg.2 i).1.coeFn_toLp, (hfg.2 i).1.coeFn_toLp, hsub_wk hf.1 hg.1 i] with x h1 h2 h3 h4 h5
      simp only [mkVec, PiLp.sub_apply] at h1 ⊢
      rw [h1, Pi.sub_apply, h2, h3, h4, h5]
    · filter_upwards [Lp.coeFn_sub ((hwk2_mem f hf i j).toLp _) ((hwk2_mem g hg i j).toLp _),
        (hwk2_mem f hf i j).coeFn_toLp, (hwk2_mem g hg i j).coeFn_toLp,
        (hwk2_mem _ hfg i j).coeFn_toLp, hsub_wk2 i j] with x h1 h2 h3 h4 h5
      simp only [mkVec, PiLp.sub_apply] at h1 ⊢
      rw [h1, Pi.sub_apply, h2, h3, h4, h5]
  rw [← hnorm_eq f hf, ← hnorm_eq g hg, ← hnorm_eq _ hfg, ← hdiff]
  exact abs_norm_sub_norm_le _ _

/-- `zeroModeHoriz Lz u` lies in `InH2Disk` whenever `InH2Pipe Lz u`. -/
private lemma zeroModeHoriz_inH2Disk {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3}
    (hu : InH2Pipe Lz u) : InH2Disk (zeroModeHoriz Lz u) := by
  have h1 := (zeroMode_H1_identities hL hu.1).1
  refine ⟨h1, fun j => ?_⟩
  have hwk_d := (pipe_weakDeriv_to_disk hL j (axialMeanR_hasWeakDerivPipe hL hu.1 j.castSucc)).1
  have hwd : weakDerivDisk j (zeroModeHoriz Lz u) =ᵐ[diskMeasure]
      zeroModeHoriz Lz (weakDerivPipe Lz j.castSucc u) := by
    have hex : ∃ g, HasWeakDerivDisk j (zeroModeHoriz Lz u) g := ⟨_, hwk_d⟩
    have hspec : HasWeakDerivDisk j (zeroModeHoriz Lz u) (weakDerivDisk j (zeroModeHoriz Lz u)) := by
      rw [weakDerivDisk, dite_eq_left hex]; exact hex.choose_spec
    exact disk_weak_unique hspec hwk_d
  refine ⟨hwk_d.2.1.ae_eq hwd.symm, fun i => ?_⟩
  have hwk_d2 := (pipe_weakDeriv_to_disk hL i (axialMeanR_hasWeakDerivPipe hL (hu.2 j.castSucc) i.castSucc)).1
  refine ⟨_, hwk_d2.1.ae_eq hwd.symm, hwk_d2.2.1, fun φ hφ => ?_⟩
  exact (integral_congr_ae (hwd.mono fun y hy => congrArg (partial2 i φ y • ·) hy)).trans (hwk_d2.2.2 φ hφ)

/-- Continuity of `t ↦ normH2Disk (zeroModeHoriz Lz (u t))` on `Ico 0 Tmax` under `H²` continuity of `u`. -/
private lemma zeroModeHoriz_normH2_continuousOn_Ico {Lz Tmax : ℝ} {u : RealFlow}
    (hL : 0 < Lz)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ →
      normH2Pipe Lz (fun x => u t x - u t0 x) < ε) :
    ContinuousOn (fun t => normH2Disk (zeroModeHoriz Lz (u t))) (Ico 0 Tmax) := by
  intro t0 ht0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hpos : 0 < Lz ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL _
  obtain ⟨δ, hδ, hclose⟩ := hH2_cont t0 ht0.1 ht0.2 (ε / Lz ^ (-(1 / 2 : ℝ))) (div_pos hε hpos)
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hut := hH2_all t ht.1 ht.2
  have hut0 := hH2_all t0 ht0.1 ht0.2
  have hdiff_H2 : InH2Pipe Lz (fun x => u t x - u t0 x) := by
    refine ⟨⟨hut.1.1.sub hut0.1.1, fun i => ⟨_, real_weak_sub (real_weak hut.1 i) (real_weak hut0.1 i)⟩⟩, fun j => ?_⟩
    have hd := real_weakDerivPipe_eq_ae hL (real_weak_sub (real_weak hut.1 j) (real_weak hut0.1 j))
    refine ⟨((hut.2 j).1.sub (hut0.2 j).1).ae_eq hd.symm, fun i => ?_⟩
    exact ⟨_, weak_congr (real_weak_sub (real_weak (hut.2 j) i) (real_weak (hut0.2 j) i)) hd.symm (ae_of_all _ fun _ => rfl)⟩
  have hsub_ae : (fun y => zeroModeHoriz Lz (u t) y - zeroModeHoriz Lz (u t0) y) =ᵐ[diskMeasure]
      zeroModeHoriz Lz (fun x => u t x - u t0 x) := by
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
    filter_upwards [hline hut.1.1, hline hut0.1.1] with y h1 h2
    have hm : axialMeanR Lz (fun x => u t x - u t0 x) (mkSpace3 (y 0) (y 1) 0) =
        axialMeanR Lz (u t) (mkSpace3 (y 0) (y 1) 0) - axialMeanR Lz (u t0) (mkSpace3 (y 0) (y 1) 0) := by
      change Lz⁻¹ • (∫ z in Ioo 0 Lz, (u t (mkSpace3 (y 0) (y 1) z) - u t0 (mkSpace3 (y 0) (y 1) z))) = _
      rw [integral_sub h1 h2, smul_sub]; rfl
    unfold zeroModeHoriz; rw [hm]; ext c; fin_cases c <;> simp [mkSpace2]
  have h1 := abs_normH2Disk_sub_le (zeroModeHoriz_inH2Disk hL hut) (zeroModeHoriz_inH2Disk hL hut0)
  rw [normH2Disk_congr_ae hsub_ae] at h1
  have h2 := (zeroMode_H2_le_pipe hL hdiff_H2).1
  have h3 := hclose t ht.1 ht.2 hdist
  exact (h1.trans h2).trans_lt ((lt_div_iff₀' hpos).mp h3)

/-- Continuity of `t ↦ ∫_D ‖g(t, y)‖²` on `Ioo 0 T` for continuous `g` on `Ioo 0 Tmax ×ˢ ClosedDisk`. -/
private lemma disk_int_sq_continuousOn {T Tmax : ℝ} (hT : T ∈ Ioo (0 : ℝ) Tmax) {E : Type}
    [NormedAddCommGroup E] (g : ℝ × Space2 → E) (hg : ContinuousOn g (Ioo 0 Tmax ×ˢ ClosedDisk)) :
    ContinuousOn (fun t => ∫ y in Disk, ‖g (t, y)‖ ^ 2) (Ioo 0 T) := by
  have : IsFiniteMeasure diskMeasure := disk_finite
  intro t0 ht0
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb : Metric.closedBall t0 ε ⊆ Ioo (0 : ℝ) T :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hsub
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t0 ε).prod closedDisk_compact).exists_bound_of_continuousOn
    ((hg.norm.pow 2).mono (Set.prod_mono (hcb.trans (Ioo_subset_Ioo le_rfl hT.2.le)) Subset.rfl))
  have hca : ContinuousAt (fun t => ∫ y, ‖g (t, y)‖ ^ 2 ∂diskMeasure) t0 := by
    refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
      have hsm := hcb (Metric.ball_subset_closedBall hs_b)
      exact ((hg.norm.pow 2).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hy => ⟨⟨hsm.1, hsm.2.trans hT.2⟩, hy⟩).mono disk_sub_closed |>.aestronglyMeasurable
        disk_isOpen.measurableSet
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      exact (hM (s, y) ⟨Metric.ball_subset_closedBall hs_b, disk_sub_closed hy⟩).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      exact ((hg.norm.pow 2).comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs_m => ⟨⟨hs_m.1, hs_m.2.trans hT.2⟩, disk_sub_closed hy⟩).continuousAt
        (isOpen_Ioo.mem_nhds ht0)
  exact hca.continuousWithinAt

/-- Continuity of `t ↦ normH1Disk (fun y => G (t, y))` on `Ioo 0 T` for smooth `G` on `Ioo 0 Tmax ×ˢ ClosedDisk`. -/
private lemma disk_normH1_continuousOn {T Tmax : ℝ} (hT : T ∈ Ioo (0 : ℝ) Tmax) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (G : ℝ × Space2 → E) (hG : ContDiffOn ℝ ∞ G (Ioo 0 Tmax ×ˢ ClosedDisk)) :
    ContinuousOn (fun t => normH1Disk (fun y => G (t, y))) (Ioo 0 T) := by
  let U := Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk
  have htu : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let D1 (i : Fin 2) (q : ℝ × Space2) : E := fderivWithin ℝ G U q (0, basis2 i)
  have hD1_sm (i : Fin 2) : ContDiffOn ℝ ∞ (D1 i) U :=
    (hG.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hc_sum : ContinuousOn (fun t => (∫ y in Disk, ‖G (t, y)‖ ^ 2) +
      ∑ i : Fin 2, ∫ y in Disk, ‖D1 i (t, y)‖ ^ 2) (Ioo 0 T) :=
    (disk_int_sq_continuousOn hT G hG.continuousOn).add
      (continuousOn_finsetSum Finset.univ fun i _ => disk_int_sq_continuousOn hT (D1 i) (hD1_sm i).continuousOn)
  refine hc_sum.sqrt.congr fun t ht => ?_
  have hGt : ContDiffOn ℝ ∞ (fun y => G (t, y)) ClosedDisk :=
    hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩
  unfold normH1Disk
  rw [normL2Disk_sq_eq_integral (disk_memLp_two hGt.continuousOn), normGradL2Disk_sq_eq_diskD hGt]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hae : diskD i (fun y => G (t, y)) =ᵐ[diskMeasure] fun y => D1 i (t, y) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    have hnb : U ∈ 𝓝 (t, y) :=
      mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩)
        (Set.prod_mono Subset.rfl disk_sub_closed)
    rw [diskD_eq_partial2 hy i]; dsimp only [D1]; rw [fderivWithin_of_mem_nhds hnb]
    have hd := ((hG.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    exact congrArg (fun L : Space2 →L[ℝ] E => L (basis2 i)) hcomp.fderiv
  have hsc : ContinuousOn (fun y => D1 i (t, y)) ClosedDisk :=
    (hD1_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy => ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩
  rw [normL2Disk_congr_ae hae, normL2Disk_sq_eq_integral (disk_memLp_two hsc)]

/-- Continuity of `t ↦ normH3Disk (f t)` on `Ioo 0 T` for jointly smooth `f` on `Ioo 0 Tmax ×ˢ ClosedDisk`. -/
private lemma disk_normH3_continuousOn {T Tmax : ℝ} (hT : T ∈ Ioo (0 : ℝ) Tmax) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    (f : ℝ → Space2 → F)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => f p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk)) :
    ContinuousOn (fun t => normH3Disk (f t)) (Ioo 0 T) := by
  let U := Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk
  have htu : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let D1 (i : Fin 2) (q : ℝ × Space2) : F := fderivWithin ℝ (fun p : ℝ × Space2 => f p.1 p.2) U q (0, basis2 i)
  let D2 (i j : Fin 2) (q : ℝ × Space2) : F := fderivWithin ℝ (D1 j) U q (0, basis2 i)
  let D3 (i j k : Fin 2) (q : ℝ × Space2) : F := fderivWithin ℝ (D2 j k) U q (0, basis2 i)
  have hD1_sm (i : Fin 2) : ContDiffOn ℝ ∞ (D1 i) U :=
    (hf.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD2_sm (i j : Fin 2) : ContDiffOn ℝ ∞ (D2 i j) U :=
    ((hD1_sm j).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD3_sm (i j k : Fin 2) : ContDiffOn ℝ ∞ (D3 i j k) U :=
    ((hD2_sm j k).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hsum_c : ContinuousOn (fun t => Real.sqrt (((∫ y in Disk, ‖f t y‖ ^ 2) +
      (∑ j : Fin 2, ∫ y in Disk, ‖D1 j (t, y)‖ ^ 2) +
      (∑ i : Fin 2, ∑ j : Fin 2, ∫ y in Disk, ‖D2 i j (t, y)‖ ^ 2)) +
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∫ y in Disk, ‖D3 i j k (t, y)‖ ^ 2))) (Ioo 0 T) :=
    ((((disk_int_sq_continuousOn hT (fun p => f p.1 p.2) hf.continuousOn).add
      (continuousOn_finsetSum Finset.univ fun j _ => disk_int_sq_continuousOn hT (D1 j) (hD1_sm j).continuousOn)).add
      (continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ =>
        disk_int_sq_continuousOn hT (D2 i j) (hD2_sm i j).continuousOn)).add
      (continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ =>
        continuousOn_finsetSum Finset.univ fun k _ => disk_int_sq_continuousOn hT (D3 i j k) (hD3_sm i j k).continuousOn)).sqrt
  refine hsum_c.congr fun t ht => ?_
  have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  have hft_sm : ContDiffOn ℝ ∞ (f t) ClosedDisk :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
  have hslice_eq {g : ℝ × Space2 → F} (hg : ContDiffOn ℝ ∞ g U) {y : Space2} (hy : y ∈ Disk) (i : Fin 2) :
      diskD i (fun z => g (t, z)) y = fderivWithin ℝ g U (t, y) (0, basis2 i) := by
    have hnb : U ∈ 𝓝 (t, y) :=
      mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨ht', hy⟩)
        (Set.prod_mono Subset.rfl disk_sub_closed)
    rw [diskD_eq_partial2 hy i, fderivWithin_of_mem_nhds hnb]
    have hd := ((hg.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    exact congrArg (fun L : Space2 →L[ℝ] F => L (basis2 i)) hcomp.fderiv
  have h1_ae (j : Fin 2) : diskD j (f t) =ᵐ[diskMeasure] fun y => D1 j (t, y) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hslice_eq hf hy j
  have h2_ae (i j : Fin 2) : diskD i (diskD j (f t)) =ᵐ[diskMeasure] fun y => D2 i j (t, y) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    rw [diskD_congr_disk (fun z hz => hslice_eq hf hz j) hy i]
    exact hslice_eq (hD1_sm j) hy i
  have h3_ae (i j k : Fin 2) : diskD i (diskD j (diskD k (f t))) =ᵐ[diskMeasure] fun y => D3 i j k (t, y) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    have hjk : ∀ z ∈ Disk, diskD j (diskD k (f t)) z = D2 j k (t, z) := fun z hz => by
      rw [diskD_congr_disk (fun w hw => hslice_eq hf hw k) hz j]
      exact hslice_eq (hD1_sm k) hz j
    rw [diskD_congr_disk hjk hy i]
    exact hslice_eq (hD2_sm j k) hy i
  have hint_eq (g : ℝ × Space2 → F) (hg : ContDiffOn ℝ ∞ g U) :
      normL2Disk (fun y => g (t, y)) ^ 2 = ∫ y in Disk, ‖g (t, y)‖ ^ 2 :=
    normL2Disk_sq_eq_integral (disk_memLp_two (hg.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht', hy⟩))
  unfold normH3Disk normH2Disk normH1Disk
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    normGradL2Disk_sq_eq_diskD hft_sm, normHessL2Disk_sq_eq_diskD hft_sm, normD3L2Disk_sq_eq_diskD hft_sm,
    normL2Disk_sq_eq_integral (disk_memLp_two hft_sm.continuousOn)]
  congr 1
  have s1 : (∑ j : Fin 2, normL2Disk (diskD j (f t)) ^ 2) = ∑ j : Fin 2, ∫ y in Disk, ‖D1 j (t, y)‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [normL2Disk_congr_ae (h1_ae j), hint_eq (D1 j) (hD1_sm j)]
  have s2 : (∑ i : Fin 2, ∑ j : Fin 2, normL2Disk (diskD i (diskD j (f t))) ^ 2) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∫ y in Disk, ‖D2 i j (t, y)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [normL2Disk_congr_ae (h2_ae i j), hint_eq (D2 i j) (hD2_sm i j)]
  have s3 : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, normL2Disk (diskD i (diskD j (diskD k (f t)))) ^ 2) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∫ y in Disk, ‖D3 i j k (t, y)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [normL2Disk_congr_ae (h3_ae i j k), hint_eq (D3 i j k) (hD3_sm i j k)]
  rw [s1, s2, s3]

/-- `H³(D)` norm of `zeroModeAxial Lz u` is bounded by `Lz^{-1/2} * normH3Pipe Lz u` for smooth periodic `u`. -/
private lemma zeroModeAxial_H3_le_pipe {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3}
    (hu_sm : ContDiffOn ℝ ∞ u closedPipe) (hu_per : IsAxialPeriodic Lz u) (hu_H3 : InH3Pipe Lz u) :
    normH3Disk (zeroModeAxial Lz u) ≤ Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz u := by
  have hH2 := (zeroMode_H2_le_pipe hL hu_H3.1).2
  have hLz_inv : (Lz ^ (-(1 / 2 : ℝ))) ^ 2 = Lz⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le,
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hm_sm : ContDiffOn ℝ ∞ (axialMeanR Lz u) closedPipe := by
    have hconst : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.2) (closedTube 1) :=
      hu_sm.comp contDiffOn_snd fun _ hp => hp.2
    have hmean := mean_closed_smooth (u := fun _ => u) hL.le hconst
    exact hmean.comp (contDiffOn_const (c := (1 / 2 : ℝ)).prodMk contDiffOn_id)
      fun _ hx => ⟨⟨by norm_num, by norm_num⟩, hx⟩
  have hz_sm : ContDiffOn ℝ ∞ (zeroModeAxial Lz u) ClosedDisk :=
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm_sm).comp
      embedDisk.contDiff.contDiffOn fun _ hy => hy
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
  have hu_o : ContDiffOn ℝ ∞ u PipeOpen := hu_sm.mono open_sub_closed
  have hp1 (k : Fin 2) : ContDiffOn ℝ ∞ (partial3 k.castSucc u) PipeOpen := partial3_smooth hu_o _
  have hpp1 (k : Fin 2) : IsAxialPeriodic Lz (partial3 k.castSucc u) := partial3_periodic hu_per _
  have hp2 (j k : Fin 2) : ContDiffOn ℝ ∞ (partial3 j.castSucc (partial3 k.castSucc u)) PipeOpen :=
    partial3_smooth (hp1 k) _
  have hpp2 (j k : Fin 2) : IsAxialPeriodic Lz (partial3 j.castSucc (partial3 k.castSucc u)) :=
    partial3_periodic (hpp1 k) _
  have hD3_pipe (i j k : Fin 2) :
      diskD i (diskD j (diskD k (zeroModeAxial Lz u))) =ᵐ[diskMeasure]
        zeroModeAxial Lz (partial3 i.castSucc (partial3 j.castSucc (partial3 k.castSucc u))) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    have h1 : ∀ z ∈ Disk, diskD k (zeroModeAxial Lz u) z = zeroModeAxial Lz (partial3 k.castSucc u) z :=
      fun z hz => hpart hu_o hu_per hz k
    have h2 : ∀ z ∈ Disk, diskD j (diskD k (zeroModeAxial Lz u)) z =
        zeroModeAxial Lz (partial3 j.castSucc (partial3 k.castSucc u)) z := fun z hz => by
      rw [diskD_congr_disk h1 hz j]
      exact hpart (hp1 k) (hpp1 k) hz j
    rw [diskD_congr_disk h2 hy i]
    exact hpart (hp2 j k) (hpp2 j k) hy i
  let D3p (a : Fin 3) (f : Space3 → Space3) (x : Space3) : Space3 :=
    fderivWithin ℝ f closedPipe x (basis3 a)
  have hD3p_sm {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe) (a : Fin 3) :
      ContDiffOn ℝ ∞ (D3p a f) closedPipe :=
    (hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD3p_eq {f : Space3 → Space3} (a : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
      D3p a f x = partial3 a f x := by
    unfold D3p partial3
    rw [fderivWithin_of_mem_nhds (mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hD3p_per {f : Space3 → Space3} (hp : IsAxialPeriodic Lz f) (a : Fin 3) :
      ∀ x ∈ PipeOpen, D3p a f (shiftZ Lz x) = D3p a f x := fun x hx => by
    rw [hD3p_eq a hx, hD3p_eq a (show shiftZ Lz x ∈ PipeOpen from hx)]
    exact partial3_periodic hp a x
  have hD3p_wk {f g : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe)
      (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) (he : f =ᵐ[pipeMeasure Lz] g) (a : Fin 3) :
      D3p a f =ᵐ[pipeMeasure Lz] weakDerivPipe Lz a g := by
    have hw := (pipe_classical_partial_le_grad hL hf hp a).1
    have hg : HasWeakDerivPipe Lz a g (partial3 a f) := by
      refine ⟨hw.1.ae_eq he, hw.2.1, fun φ hφ => ?_⟩
      have h : (∫ x in PipeFund Lz, partial3 a φ x • g x) = ∫ x in PipeFund Lz, partial3 a φ x • f x :=
        integral_congr_ae (he.mono fun x hx => by dsimp only; rw [hx])
      rw [h]; exact hw.2.2 φ hφ
    refine EventuallyEq.trans ?_ (real_weakDerivPipe_eq_ae hL hg).symm
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hD3p_eq a hx.1
  have hterm (i j k : Fin 2) :
      normL2Disk (diskD i (diskD j (diskD k (zeroModeAxial Lz u)))) ^ 2 ≤
        Lz⁻¹ * normL2Pipe Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc (weakDerivPipe Lz k.castSucc u))) ^ 2 := by
    let f3 := D3p i.castSucc (D3p j.castSucc (D3p k.castSucc u))
    have hf3_sm : ContDiffOn ℝ ∞ f3 closedPipe :=
      hD3p_sm (hD3p_sm (hD3p_sm hu_sm k.castSucc) j.castSucc) i.castSucc
    have hf3_eq : ∀ x ∈ PipeOpen, f3 x = partial3 i.castSucc (partial3 j.castSucc (partial3 k.castSucc u)) x := by
      intro x hx
      have h2 : D3p j.castSucc (D3p k.castSucc u) =ᶠ[𝓝 x] partial3 j.castSucc (partial3 k.castSucc u) := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
        rw [hD3p_eq j.castSucc hy]
        have h1y : D3p k.castSucc u =ᶠ[𝓝 y] partial3 k.castSucc u := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz using hD3p_eq k.castSucc hz
        exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 j.castSucc)) h1y.fderiv_eq
      dsimp only [f3]; rw [hD3p_eq i.castSucc hx]
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i.castSucc)) h2.fderiv_eq
    have hmean_eq : zeroModeAxial Lz (partial3 i.castSucc (partial3 j.castSucc (partial3 k.castSucc u))) =ᵐ[diskMeasure]
        zeroModeAxial Lz f3 := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      have hme : axialMeanR Lz (partial3 i.castSucc (partial3 j.castSucc (partial3 k.castSucc u))) (embedDisk y) =
          axialMeanR Lz f3 (embedDisk y) := by
        unfold axialMeanR; congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun z _ => (hf3_eq _ ?_).symm
        change y 0 ^ 2 + y 1 ^ 2 < 1; exact hy
      unfold zeroModeAxial
      exact congrArg (fun v : Space3 => v 2) hme
    have hf3_mem : MemLp f3 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hf3_sm.continuousOn.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hf3_sm.continuousOn.norm.pow 2))
    have hwk_k := hD3p_wk hu_sm (fun x _ => hu_per x) EventuallyEq.rfl k.castSucc
    have hwk_jk := hD3p_wk (hD3p_sm hu_sm k.castSucc) (hD3p_per hu_per k.castSucc) hwk_k j.castSucc
    have hper_jk : ∀ x ∈ PipeOpen, D3p j.castSucc (D3p k.castSucc u) (shiftZ Lz x) = D3p j.castSucc (D3p k.castSucc u) x := by
      intro x hx
      rw [hD3p_eq j.castSucc (show shiftZ Lz x ∈ PipeOpen from hx), hD3p_eq j.castSucc hx]
      have hper_k : ∀ y ∈ PipeOpen, D3p k.castSucc u (shiftZ Lz y) = D3p k.castSucc u y := hD3p_per hu_per k.castSucc
      have hev : (fun y => D3p k.castSucc u (y + mkSpace3 0 0 Lz)) =ᶠ[𝓝 x] D3p k.castSucc u := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
        have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
        rw [hsh]; exact hper_k y hy
      have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      have hfd := hev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp_add_right, hsh] at hfd
      exact congrArg (fun L => L (basis3 j.castSucc)) hfd
    have hwk_ijk := hD3p_wk (hD3p_sm (hD3p_sm hu_sm k.castSucc) j.castSucc) hper_jk hwk_jk i.castSucc
    rw [normL2Disk_congr_ae ((hD3_pipe i j k).trans hmean_eq)]
    have hle := (disk_norm_axialMeanR_le hL hf3_mem).2
    rw [normL2Pipe_congr_ae hwk_ijk] at hle
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
    rwa [mul_pow, hLz_inv] at hsq
  have hD3_le : normD3L2Disk (zeroModeAxial Lz u) ^ 2 ≤ Lz⁻¹ * normD3L2Pipe Lz u ^ 2 := by
    rw [normD3L2Disk_sq_eq_diskD hz_sm]
    unfold normD3L2Pipe
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsum1 : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        normL2Disk (diskD i (diskD j (diskD k (zeroModeAxial Lz u)))) ^ 2) ≤
        Lz⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          normL2Pipe Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc (weakDerivPipe Lz k.castSucc u))) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hterm i j k
    refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hL.le))
    have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, hc0, hc1]
    have hnn (a b c : Fin 3) : 0 ≤ normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (weakDerivPipe Lz c u))) ^ 2 :=
      sq_nonneg _
    linarith [hnn 0 0 2, hnn 0 1 2, hnn 0 2 0, hnn 0 2 1, hnn 0 2 2,
      hnn 1 0 2, hnn 1 1 2, hnn 1 2 0, hnn 1 2 1, hnn 1 2 2,
      hnn 2 0 0, hnn 2 0 1, hnn 2 0 2, hnn 2 1 0, hnn 2 1 1, hnn 2 1 2,
      hnn 2 2 0, hnn 2 2 1, hnn 2 2 2]
  have hH3_nn : 0 ≤ normH3Pipe Lz u := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hL.le _) hH3_nn)
  have hL_sq : normH3Disk (zeroModeAxial Lz u) ^ 2 =
      normH2Disk (zeroModeAxial Lz u) ^ 2 + normD3L2Disk (zeroModeAxial Lz u) ^ 2 := by
    unfold normH3Disk; rw [Real.sq_sqrt (by positivity)]
  have hR_sq : normH3Pipe Lz u ^ 2 = normH2Pipe Lz u ^ 2 + normD3L2Pipe Lz u ^ 2 := by
    unfold normH3Pipe; rw [Real.sq_sqrt (by positivity)]
  rw [hL_sq, mul_pow, hLz_inv, hR_sq, mul_add]
  have hH2_sq : normH2Disk (zeroModeAxial Lz u) ^ 2 ≤ Lz⁻¹ * normH2Pipe Lz u ^ 2 := by
    have h := pow_le_pow_left₀ (normH2Disk_nonneg _) hH2 2
    rwa [mul_pow, hLz_inv] at h
  linarith

/-- Tonelli identity for the `L²(ℝ × Space2)` norm of a function supported on `Ioo 0 T ×ˢ Disk`. -/
private lemma eLpNorm_indicator_disk_eq {T : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × Space2 → E}
    (hF_cont : ContinuousOn F (Ioo (0 : ℝ) T ×ˢ Disk))
    (hF_slice : ∀ t ∈ Ioo (0 : ℝ) T, ContinuousOn (fun y => F (t, y)) ClosedDisk)
    (hnorm_meas : AEStronglyMeasurable (fun t => normL2Disk (fun y => F (t, y))) (volume.restrict (Ioo (0 : ℝ) T))) :
    let Ω : Set (ℝ × Space2) := Ioo (0 : ℝ) T ×ˢ Disk
    AEStronglyMeasurable (Ω.indicator F) volume ∧
    eLpNorm (Ω.indicator F) 2 volume =
      eLpNorm (fun t => normL2Disk (fun y => F (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  intro Ω
  have hΩ_m : MeasurableSet Ω := measurableSet_Ioo.prod disk_isOpen.measurableSet
  have hmeas : AEStronglyMeasurable (Ω.indicator F) volume :=
    (aestronglyMeasurable_indicator_iff hΩ_m).mpr (hF_cont.aestronglyMeasurable hΩ_m)
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmeas,
    eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hnorm_meas]
  unfold eLpNorm'
  simp only [ENNReal.toReal_ofNat]
  congr 1
  rw [Measure.volume_eq_prod]
  have hae_m : AEMeasurable (fun p : ℝ × Space2 => ‖Ω.indicator F p‖ₑ ^ (2 : ℝ)) (volume.prod volume) :=
    ((Measure.volume_eq_prod (α := ℝ) (β := Space2) ▸ hmeas).enorm).pow_const (2 : ℝ)
  rw [lintegral_prod _ hae_m]
  have hinner (t : ℝ) :
      (∫⁻ y : Space2, ‖Ω.indicator F (t, y)‖ₑ ^ (2 : ℝ)) =
        (Ioo (0 : ℝ) T).indicator (fun s => ‖normL2Disk (fun y => F (s, y))‖ₑ ^ (2 : ℝ)) t := by
    by_cases ht : t ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem ht]
      have hrew : (fun y : Space2 => ‖Ω.indicator F (t, y)‖ₑ ^ (2 : ℝ)) =
          Disk.indicator (fun y => ‖F (t, y)‖ₑ ^ (2 : ℝ)) := by
        funext y
        by_cases hy : y ∈ Disk
        · rw [indicator_of_mem hy, indicator_of_mem (show (t, y) ∈ Ω from ⟨ht, hy⟩)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (show (t, y) ∉ Ω from fun h => hy h.2),
            enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [hrew, lintegral_indicator disk_isOpen.measurableSet]
      have hmem := disk_memLp_two (hF_slice t ht)
      have he : eLpNorm (fun y => F (t, y)) 2 diskMeasure =
          (∫⁻ y in Disk, ‖F (t, y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmem.aestronglyMeasurable]
        unfold eLpNorm'; simp only [ENNReal.toReal_ofNat]; rfl
      have hsq : (∫⁻ y in Disk, ‖F (t, y)‖ₑ ^ (2 : ℝ)) =
          eLpNorm (fun y => F (t, y)) 2 diskMeasure ^ (2 : ℝ) := by
        rw [he, ← ENNReal.rpow_mul]; norm_num
      rw [hsq]
      have hof : ‖normL2Disk (fun y => F (t, y))‖ₑ = eLpNorm (fun y => F (t, y)) 2 diskMeasure := by
        rw [Real.enorm_eq_ofReal (normL2Disk_nonneg _)]
        exact ENNReal.ofReal_toReal hmem.eLpNorm_ne_top
      rw [hof]
    · rw [indicator_of_notMem ht]
      have hzero : (fun y : Space2 => ‖Ω.indicator F (t, y)‖ₑ ^ (2 : ℝ)) = fun _ => 0 := by
        funext y
        rw [indicator_of_notMem (show (t, y) ∉ Ω from fun h => ht h.1), enorm_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [hzero, lintegral_zero]
  simp_rw [hinner]
  exact lintegral_indicator measurableSet_Ioo _

/-- Build a `DiskFirst` element from a smooth `Space2`-valued field on `Ioo 0 Tmax ×ˢ ClosedDisk`,
with exact norm equal to `timeL2 T (fun t => normH1Disk (fun y => G (t, y)))`. -/
private lemma mkDiskFirst {T Tmax : ℝ} (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (G : ℝ × Space2 → Space2)
    (hG : ContDiffOn ℝ ∞ G (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hmem_H1 : MemLp (fun t => normH1Disk (fun y => G (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∃ X : DiskFirst,
      ‖X‖ = timeL2 T (fun t => normH1Disk (fun y => G (t, y))) ∧
      (∀ᵐ p : ℝ × Space2, if p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Disk then
        X 0 p = G p ∧ X 1 p = partial2 0 (fun y => G (p.1, y)) p.2 ∧
        X 2 p = partial2 1 (fun y => G (p.1, y)) p.2
      else X 0 p = 0 ∧ X 1 p = 0 ∧ X 2 p = 0) := by
  let U := Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk
  let Ω := Ioo (0 : ℝ) T ×ˢ Disk
  have htu : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let D : Fin 3 → ℝ × Space2 → Space2
    | 0 => G
    | 1 => fun q => fderivWithin ℝ G U q (0, basis2 0)
    | 2 => fun q => fderivWithin ℝ G U q (0, basis2 1)
  have hD_sm (k : Fin 3) : ContDiffOn ℝ ∞ (D k) U := by
    fin_cases k
    · exact hG
    · exact (hG.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
    · exact (hG.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD_eq (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) {y : Space2} (hy : y ∈ Disk) :
      fderivWithin ℝ G U (t, y) (0, basis2 i) = partial2 i (fun z => G (t, z)) y := by
    have hnb : U ∈ 𝓝 (t, y) :=
      mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨ht, hy⟩)
        (Set.prod_mono Subset.rfl disk_sub_closed)
    rw [fderivWithin_of_mem_nhds hnb]
    have hd := ((hG.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    exact (congrArg (fun L : Space2 →L[ℝ] Space2 => L (basis2 i)) hcomp.fderiv).symm
  have hslice_L2 (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
      normL2Disk (fun y => D k (t, y)) ≤ normH1Disk (fun y => G (t, y)) := by
    have hGt : ContDiffOn ℝ ∞ (fun y => G (t, y)) ClosedDisk :=
      hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩
    fin_cases k
    · exact normL2Disk_le_normH1Disk _
    · have hae : (fun y => D 1 (t, y)) =ᵐ[diskMeasure] diskD 0 (fun y => G (t, y)) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
        rw [diskD_eq_partial2 hy 0]; exact hD_eq 0 ⟨ht.1, ht.2.trans hT.2⟩ hy
      rw [normL2Disk_congr_ae hae]
      have h1 : normL2Disk (diskD 0 (fun y => G (t, y))) ≤ normGradL2Disk (fun y => G (t, y)) := by
        apply le_of_sq_le_sq _ (normGradL2Disk_nonneg _)
        rw [normGradL2Disk_sq_eq_diskD hGt, Fin.sum_univ_two]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact h1.trans (normGradL2Disk_le_normH1Disk _)
    · have hae : (fun y => D 2 (t, y)) =ᵐ[diskMeasure] diskD 1 (fun y => G (t, y)) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
        rw [diskD_eq_partial2 hy 1]; exact hD_eq 1 ⟨ht.1, ht.2.trans hT.2⟩ hy
      rw [normL2Disk_congr_ae hae]
      have h1 : normL2Disk (diskD 1 (fun y => G (t, y))) ≤ normGradL2Disk (fun y => G (t, y)) := by
        apply le_of_sq_le_sq _ (normGradL2Disk_nonneg _)
        rw [normGradL2Disk_sq_eq_diskD hGt, Fin.sum_univ_two]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact h1.trans (normGradL2Disk_le_normH1Disk _)
  have hmem_k (k : Fin 3) :
      MemLp (Ω.indicator (D k)) 2 volume ∧
      MemLp (fun t => normL2Disk (fun y => D k (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
      eLpNorm (Ω.indicator (D k)) 2 volume =
        eLpNorm (fun t => normL2Disk (fun y => D k (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hcont : ContinuousOn (D k) Ω :=
      (hD_sm k).continuousOn.mono (Set.prod_mono (Ioo_subset_Ioo le_rfl hT.2.le) disk_sub_closed)
    have hsc (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : ContinuousOn (fun y => D k (t, y)) ClosedDisk :=
      (hD_sm k).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hy => ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩
    have hnorm_c : ContinuousOn (fun t => normL2Disk (fun y => D k (t, y))) (Ioo (0 : ℝ) T) := by
      refine (disk_int_sq_continuousOn hT (D k) (hD_sm k).continuousOn).sqrt.congr fun t ht => ?_
      dsimp only
      rw [← normL2Disk_sq_eq_integral (disk_memLp_two (hsc t ht)), Real.sqrt_sq (normL2Disk_nonneg _)]
    obtain ⟨_, heLp⟩ := eLpNorm_indicator_disk_eq hcont hsc (hnorm_c.aestronglyMeasurable measurableSet_Ioo)
    have hm_t : MemLp (fun t => normL2Disk (fun y => D k (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
      refine hmem_H1.mono' (hnorm_c.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (normL2Disk_nonneg _)]
      exact hslice_L2 k ht
    have hm_om : MemLp (Ω.indicator (D k)) 2 volume := heLp.trans_lt hm_t.eLpNorm_lt_top
    exact ⟨hm_om, hm_t, heLp⟩
  let X : DiskFirst := WithLp.toLp 2 fun k : Fin 3 => (hmem_k k).1.toLp (Ω.indicator (D k))
  refine ⟨X, ?_, ?_⟩
  · have hsq : ‖X‖ ^ 2 = timeL2 T (fun t => normH1Disk (fun y => G (t, y))) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, timeL2_sq_eq_integral hmem_H1]
      have hterm (k : Fin 3) : ‖X k‖ ^ 2 = ∫ t in Ioo (0 : ℝ) T, normL2Disk (fun y => D k (t, y)) ^ 2 := by
        change ‖(hmem_k k).1.toLp (Ω.indicator (D k))‖ ^ 2 = _
        rw [Lp.norm_toLp, (hmem_k k).2.2]
        exact timeL2_sq_eq_integral (hmem_k k).2.1
      simp_rw [hterm]
      have hi (k : Fin 3) : IntegrableOn (fun t => normL2Disk (fun y => D k (t, y)) ^ 2) (Ioo (0 : ℝ) T) :=
        ((memLp_two_iff_integrable_sq_norm (hmem_k k).2.1.aestronglyMeasurable).mp (hmem_k k).2.1).congr
          (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
      rw [← integral_finsetSum _ fun k _ => hi k]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hGt : ContDiffOn ℝ ∞ (fun y => G (t, y)) ClosedDisk :=
        hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩
      have hae0 : (fun y => D 1 (t, y)) =ᵐ[diskMeasure] diskD 0 (fun y => G (t, y)) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
        rw [diskD_eq_partial2 hy 0]; exact hD_eq 0 ⟨ht.1, ht.2.trans hT.2⟩ hy
      have hae1 : (fun y => D 2 (t, y)) =ᵐ[diskMeasure] diskD 1 (fun y => G (t, y)) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
        rw [diskD_eq_partial2 hy 1]; exact hD_eq 1 ⟨ht.1, ht.2.trans hT.2⟩ hy
      rw [Fin.sum_univ_three, normL2Disk_congr_ae hae0, normL2Disk_congr_ae hae1]
      unfold normH1Disk
      rw [Real.sq_sqrt (by positivity), normGradL2Disk_sq_eq_diskD hGt, Fin.sum_univ_two]
      change normL2Disk (fun y => G (t, y)) ^ 2 + normL2Disk (diskD 0 (fun y => G (t, y))) ^ 2 +
        normL2Disk (diskD 1 (fun y => G (t, y))) ^ 2 = _
      ring
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (timeL2_nonneg _ _)] at h
  · filter_upwards [(hmem_k 0).1.coeFn_toLp, (hmem_k 1).1.coeFn_toLp, (hmem_k 2).1.coeFn_toLp] with p h0 h1 h2
    split_ifs with hp
    · have hpΩ : p ∈ Ω := hp
      simp only [X]
      rw [h0, h1, h2, indicator_of_mem hpΩ, indicator_of_mem hpΩ, indicator_of_mem hpΩ]
      exact ⟨rfl, hD_eq 0 ⟨hp.1.1, hp.1.2.trans hT.2⟩ hp.2, hD_eq 1 ⟨hp.1.1, hp.1.2.trans hT.2⟩ hp.2⟩
    · have hpΩ : p ∉ Ω := hp
      simp only [X]
      rw [h0, h1, h2, indicator_of_notMem hpΩ, indicator_of_notMem hpΩ, indicator_of_notMem hpΩ]
      exact ⟨rfl, rfl, rfl⟩

/-- Build a `StreakVector` element from a smooth scalar field on `Ioo 0 Tmax ×ˢ ClosedDisk`,
with exact norm equal to `timeL2 T (fun t => normH1Disk (fun y => G (t, y)))`. -/
private lemma mkStreakVector {T Tmax : ℝ} (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (G : ℝ × Space2 → ℝ)
    (hG : ContDiffOn ℝ ∞ G (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hmem_H1 : MemLp (fun t => normH1Disk (fun y => G (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∃ V : StreakVector,
      ‖V‖ = timeL2 T (fun t => normH1Disk (fun y => G (t, y))) ∧
      (∀ᵐ p : ℝ × Space2, if p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Disk then
        V p = streakJet (fun y => G (p.1, y)) p.2
      else V p = 0) := by
  let U := Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk
  let Ω := Ioo (0 : ℝ) T ×ˢ Disk
  have htu : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let D0 : ℝ × Space2 → ℝ := fun q => fderivWithin ℝ G U q (0, basis2 0)
  let D1 : ℝ × Space2 → ℝ := fun q => fderivWithin ℝ G U q (0, basis2 1)
  have hD0_sm : ContDiffOn ℝ ∞ D0 U := (hG.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD1_sm : ContDiffOn ℝ ∞ D1 U := (hG.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  let J : ℝ × Space2 → Space3 := fun q => mkSpace3 (G q) (D0 q) (D1 q)
  have hJ_sm : ContDiffOn ℝ ∞ J U := by
    have he : J = fun q => G q • basis3 0 + D0 q • basis3 1 + D1 q • basis3 2 := by
      funext q; ext c; fin_cases c <;> simp [J, mkSpace3, basis3]
    rw [he]
    exact ((hG.smul contDiffOn_const).add (hD0_sm.smul contDiffOn_const)).add (hD1_sm.smul contDiffOn_const)
  have hD_eq (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) {y : Space2} (hy : y ∈ Disk) :
      fderivWithin ℝ G U (t, y) (0, basis2 i) = partial2 i (fun z => G (t, z)) y := by
    have hnb : U ∈ 𝓝 (t, y) :=
      mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨ht, hy⟩)
        (Set.prod_mono Subset.rfl disk_sub_closed)
    rw [fderivWithin_of_mem_nhds hnb]
    have hd := ((hG.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hcomp.fderiv).symm
  have hJ_cont : ContinuousOn J Ω :=
    hJ_sm.continuousOn.mono (Set.prod_mono (Ioo_subset_Ioo le_rfl hT.2.le) disk_sub_closed)
  have hJ_sc (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : ContinuousOn (fun y => J (t, y)) ClosedDisk :=
    hJ_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy => ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩
  have hslice_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normL2Disk (fun y => J (t, y)) = normH1Disk (fun y => G (t, y)) := by
    have hGt : ContDiffOn ℝ ∞ (fun y => G (t, y)) ClosedDisk :=
      hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩
    have hsq : normL2Disk (fun y => J (t, y)) ^ 2 = normH1Disk (fun y => G (t, y)) ^ 2 := by
      rw [normL2Disk_sq_eq_integral (disk_memLp_two (hJ_sc t ht))]
      unfold normH1Disk
      rw [Real.sq_sqrt (by positivity), normL2Disk_sq_eq_integral (disk_memLp_two hGt.continuousOn),
        normGradL2Disk_sq_eq_diskD hGt, Fin.sum_univ_two,
        normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn hGt 0).continuousOn),
        normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn hGt 1).continuousOn)]
      have hi0 : Integrable (fun y => ‖G (t, y)‖ ^ 2) diskMeasure :=
        continuous_disk_integrable (hGt.continuousOn.norm.pow 2)
      have hi1 : Integrable (fun y => ‖diskD 0 (fun z => G (t, z)) y‖ ^ 2) diskMeasure :=
        continuous_disk_integrable ((diskD_contDiffOn hGt 0).continuousOn.norm.pow 2)
      have hi2 : Integrable (fun y => ‖diskD 1 (fun z => G (t, z)) y‖ ^ 2) diskMeasure :=
        continuous_disk_integrable ((diskD_contDiffOn hGt 1).continuousOn.norm.pow 2)
      have hadd12 : Integrable (fun y => ‖diskD 0 (fun z => G (t, z)) y‖ ^ 2 +
          ‖diskD 1 (fun z => G (t, z)) y‖ ^ 2) diskMeasure := hi1.add hi2
      have hrhs : (∫ y in Disk, ‖G (t, y)‖ ^ 2) +
          ((∫ y in Disk, ‖diskD 0 (fun z => G (t, z)) y‖ ^ 2) +
           (∫ y in Disk, ‖diskD 1 (fun z => G (t, z)) y‖ ^ 2)) =
          ∫ y in Disk, (‖G (t, y)‖ ^ 2 + (‖diskD 0 (fun z => G (t, z)) y‖ ^ 2 +
            ‖diskD 1 (fun z => G (t, z)) y‖ ^ 2)) := by
        change (∫ y, ‖G (t, y)‖ ^ 2 ∂diskMeasure) +
            ((∫ y, ‖diskD 0 (fun z => G (t, z)) y‖ ^ 2 ∂diskMeasure) +
             (∫ y, ‖diskD 1 (fun z => G (t, z)) y‖ ^ 2 ∂diskMeasure)) =
          ∫ y, (‖G (t, y)‖ ^ 2 + (‖diskD 0 (fun z => G (t, z)) y‖ ^ 2 +
            ‖diskD 1 (fun z => G (t, z)) y‖ ^ 2)) ∂diskMeasure
        rw [← integral_add hi1 hi2, ← integral_add hi0 hadd12]
      rw [hrhs]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [J, mkSpace3, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, D0, D1]
      rw [hD_eq 0 ⟨ht.1, ht.2.trans hT.2⟩ hy, hD_eq 1 ⟨ht.1, ht.2.trans hT.2⟩ hy,
        diskD_eq_partial2 hy 0, diskD_eq_partial2 hy 1]
      ring
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (normL2Disk_nonneg _), Real.sqrt_sq (normH1Disk_nonneg _)] at h
  have hnorm_meas : AEStronglyMeasurable (fun t => normL2Disk (fun y => J (t, y))) (volume.restrict (Ioo (0 : ℝ) T)) :=
    hmem_H1.aestronglyMeasurable.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hslice_eq t ht).symm)
  obtain ⟨_, heLp⟩ := eLpNorm_indicator_disk_eq hJ_cont hJ_sc hnorm_meas
  have heLp' : eLpNorm (Ω.indicator J) 2 volume =
      eLpNorm (fun t => normH1Disk (fun y => G (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [heLp]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hslice_eq t ht
  have hmem : MemLp (Ω.indicator J) 2 volume := heLp'.trans_lt hmem_H1.eLpNorm_lt_top
  refine ⟨hmem.toLp (Ω.indicator J), ?_, ?_⟩
  · rw [Lp.norm_toLp, heLp']; rfl
  · filter_upwards [hmem.coeFn_toLp] with p hp
    split_ifs with hpm
    · rw [hp, indicator_of_mem (show p ∈ Ω from hpm)]
      dsimp only [J, D0, D1, streakJet]
      rw [hD_eq 0 ⟨hpm.1.1, hpm.1.2.trans hT.2⟩ hpm.2, hD_eq 1 ⟨hpm.1.1, hpm.1.2.trans hT.2⟩ hpm.2]
    · rw [hp, indicator_of_notMem (show p ∉ Ω from hpm)]

/-! ## 2. Shared Nonlinear, Laplacian, and Lift `H¹(D)` Estimates -/

/-- 2D disk `H¹(D)` advection bound: for smooth `u : Space2 → Space2` and `v : Space2 → F`,
`normH1Disk (fun x => ∑ i, u x i • partial2 i v x) ≤ 300 * normH2Disk u * normH2Disk v`. -/
private lemma disk_advect_H1_le {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {u : Space2 → Space2} {v : Space2 → F}
    (hu : ContDiffOn ℝ ∞ u ClosedDisk) (hv : ContDiffOn ℝ ∞ v ClosedDisk) :
    normH1Disk (fun x => ∑ i : Fin 2, u x i • partial2 i v x) ≤
      300 * normH2Disk u * normH2Disk v := by
  let B : Space2 → F := fun x => ∑ i : Fin 2, u x i • diskD i v x
  have hu_c (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => u x i) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  have hdv_sm (i : Fin 2) : ContDiffOn ℝ ∞ (diskD i v) ClosedDisk := diskD_contDiffOn hv i
  have hB_sm : ContDiffOn ℝ ∞ B ClosedDisk :=
    ContDiffOn.sum fun i _ => (hu_c i).smul (hdv_sm i)
  have hB_ae : (fun x => ∑ i : Fin 2, u x i • partial2 i v x) =ᵐ[diskMeasure] B := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    exact Finset.sum_congr rfl fun i _ => by rw [diskD_eq_partial2 hx i]
  rw [normH1Disk_congr_ae hB_ae]
  have hL4_d1 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] [FiniteDimensional ℝ E]
      {f : Space2 → E} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (i : Fin 2) :
      Real.sqrt (∫ x in Disk, ‖diskD i f x‖ ^ 4) ≤ 40 * normH2Disk f ^ 2 := by
    have h1 := disk_L4_sq_le_L2_H1 (diskD_contDiffOn hf i)
    have hL2 : normL2Disk (diskD i f) ≤ normH2Disk f := by
      have hG : normL2Disk (diskD i f) ≤ normGradL2Disk f := by
        apply le_of_sq_le_sq _ (normGradL2Disk_nonneg f)
        rw [normGradL2Disk_sq_eq_diskD hf]
        exact Finset.single_le_sum (f := fun k => normL2Disk (diskD k f) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact (hG.trans (normGradL2Disk_le_normH1Disk f)).trans
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
    have hH1 : normH1Disk (diskD i f) ≤ normH2Disk f := by
      apply le_of_sq_le_sq _ (normH2Disk_nonneg f)
      have h1' : normH1Disk (diskD i f) ^ 2 = normL2Disk (diskD i f) ^ 2 + normGradL2Disk (diskD i f) ^ 2 := by
        unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
      have h2' : normH2Disk f ^ 2 = normH1Disk f ^ 2 + normHessL2Disk f ^ 2 := by
        unfold normH2Disk; rw [Real.sq_sqrt (by positivity)]
      rw [h1', h2']
      have hG_sq : normL2Disk (diskD i f) ^ 2 ≤ normH1Disk f ^ 2 := by
        have hG : normL2Disk (diskD i f) ^ 2 ≤ normGradL2Disk f ^ 2 := by
          rw [normGradL2Disk_sq_eq_diskD hf]
          exact Finset.single_le_sum (f := fun k => normL2Disk (diskD k f) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact hG.trans (pow_le_pow_left₀ (normGradL2Disk_nonneg f) (normGradL2Disk_le_normH1Disk f) 2)
      have hHe_sq : normGradL2Disk (diskD i f) ^ 2 ≤ normHessL2Disk f ^ 2 := by
        rw [normHessL2Disk_sq_eq_grad_diskD hf]
        exact Finset.single_le_sum (f := fun k => normGradL2Disk (diskD k f) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith
    have hbd : 1600 * normL2Disk (diskD i f) ^ 2 * normH1Disk (diskD i f) ^ 2 ≤ (40 * normH2Disk f ^ 2) ^ 2 := by
      have ha2 : normL2Disk (diskD i f) ^ 2 ≤ normH2Disk f ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hL2 2
      have hb2 : normH1Disk (diskD i f) ^ 2 ≤ normH2Disk f ^ 2 := pow_le_pow_left₀ (normH1Disk_nonneg _) hH1 2
      nlinarith [sq_nonneg (normH2Disk f)]
    exact (Real.sqrt_le_sqrt (h1.trans hbd)).trans_eq (Real.sqrt_sq (by positivity))
  -- Step 1: `normL2Disk B ^ 2 ≤ 20000 * normH2Disk u ^ 2 * normH2Disk v ^ 2`
  have hB_L2_sq : normL2Disk B ^ 2 ≤ 20000 * normH2Disk u ^ 2 * normH2Disk v ^ 2 := by
    rw [normL2Disk_sq_eq_integral (disk_memLp_two hB_sm.continuousOn)]
    have hi_d0 : Integrable (fun x => ‖diskD 0 v x‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((hdv_sm 0).continuousOn.norm.pow 2)
    have hi_d1 : Integrable (fun x => ‖diskD 1 v x‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((hdv_sm 1).continuousOn.norm.pow 2)
    have hi_rhs : Integrable (fun x => (20000 * normH2Disk u ^ 2) * (‖diskD 0 v x‖ ^ 2 + ‖diskD 1 v x‖ ^ 2)) diskMeasure :=
      (hi_d0.add hi_d1).const_mul _
    have hmono : (∫ x in Disk, ‖B x‖ ^ 2) ≤
        ∫ x in Disk, (20000 * normH2Disk u ^ 2) * (‖diskD 0 v x‖ ^ 2 + ‖diskD 1 v x‖ ^ 2) := by
      refine integral_mono_ae (continuous_disk_integrable (hB_sm.continuousOn.norm.pow 2)) hi_rhs ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have hsup : ‖u x‖ ≤ 100 * normH2Disk u := high_disk_sup hu hx
      have hu0 : |u x 0| ≤ 100 * normH2Disk u :=
        (show |u x 0| ≤ ‖u x‖ by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (u x) 0).trans hsup
      have hu1 : |u x 1| ≤ 100 * normH2Disk u :=
        (show |u x 1| ≤ ‖u x‖ by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (u x) 1).trans hsup
      have h1 : ‖B x‖ ≤ |u x 0| * ‖diskD 0 v x‖ + |u x 1| * ‖diskD 1 v x‖ := by
        dsimp only [B]; rw [Fin.sum_univ_two]
        exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
      have h2 : ‖B x‖ ≤ (100 * normH2Disk u) * (‖diskD 0 v x‖ + ‖diskD 1 v x‖) := by
        nlinarith [norm_nonneg (diskD 0 v x), norm_nonneg (diskD 1 v x)]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖diskD 0 v x‖ - ‖diskD 1 v x‖), sq_nonneg (normH2Disk u)]
    refine hmono.trans ?_
    change (∫ x, (20000 * normH2Disk u ^ 2) * (‖diskD 0 v x‖ ^ 2 + ‖diskD 1 v x‖ ^ 2) ∂diskMeasure) ≤ _
    rw [integral_const_mul, integral_add hi_d0 hi_d1]
    have hgrad : (∫ x in Disk, ‖diskD 0 v x‖ ^ 2) + (∫ x in Disk, ‖diskD 1 v x‖ ^ 2) = normGradL2Disk v ^ 2 := by
      rw [normGradL2Disk_sq_eq_diskD hv, Fin.sum_univ_two,
        normL2Disk_sq_eq_integral (disk_memLp_two (hdv_sm 0).continuousOn),
        normL2Disk_sq_eq_integral (disk_memLp_two (hdv_sm 1).continuousOn)]
    change (20000 * normH2Disk u ^ 2) * ((∫ x in Disk, ‖diskD 0 v x‖ ^ 2) + ∫ x in Disk, ‖diskD 1 v x‖ ^ 2) ≤ _
    rw [hgrad]
    have hG_H2 : normGradL2Disk v ^ 2 ≤ normH2Disk v ^ 2 :=
      pow_le_pow_left₀ (normGradL2Disk_nonneg v) ((normGradL2Disk_le_normH1Disk v).trans
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))) 2
    nlinarith [sq_nonneg (normH2Disk u)]
  -- Step 2: `normGradL2Disk B ^ 2 ≤ 65600 * normH2Disk u ^ 2 * normH2Disk v ^ 2`
  have hB_grad_sq : normGradL2Disk B ^ 2 ≤ 65600 * normH2Disk u ^ 2 * normH2Disk v ^ 2 := by
    rw [normGradL2Disk_sq_eq_diskD hB_sm]
    have hB_two : B = fun x => u x 0 • diskD 0 v x + u x 1 • diskD 1 v x :=
      funext fun x => Fin.sum_univ_two (fun i => u x i • diskD i v x)
    have hterm_k (k : Fin 2) :
        normL2Disk (diskD k B) ^ 2 ≤
          4 * (3200 * normH2Disk u ^ 2 * normH2Disk v ^ 2 +
            10000 * normH2Disk u ^ 2 * (normL2Disk (diskD k (diskD 0 v)) ^ 2 + normL2Disk (diskD k (diskD 1 v)) ^ 2)) := by
      rw [normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn hB_sm k).continuousOn)]
      have hdk_eq : ∀ x ∈ Disk, diskD k B x =
          (diskD k (fun y => u y 0) x • diskD 0 v x + u x 0 • diskD k (diskD 0 v) x) +
          (diskD k (fun y => u y 1) x • diskD 1 v x + u x 1 • diskD k (diskD 1 v) x) := fun x hx => by
        have hs0 : ContDiffOn ℝ ∞ (fun y => u y 0 • diskD 0 v y) ClosedDisk := (hu_c 0).smul (hdv_sm 0)
        have hs1 : ContDiffOn ℝ ∞ (fun y => u y 1 • diskD 1 v y) ClosedDisk := (hu_c 1).smul (hdv_sm 1)
        rw [hB_two, diskD_add hs0 hs1 hx k,
          diskD_smul (hu_c 0) (hdv_sm 0) hx k, diskD_smul (hu_c 1) (hdv_sm 1) hx k]
      have hpt : ∀ x ∈ Disk, ‖diskD k B x‖ ^ 2 ≤
          4 * (‖diskD k u x‖ ^ 2 * ‖diskD 0 v x‖ ^ 2 + ‖diskD k u x‖ ^ 2 * ‖diskD 1 v x‖ ^ 2 +
            (100 * normH2Disk u) ^ 2 * ‖diskD k (diskD 0 v) x‖ ^ 2 +
            (100 * normH2Disk u) ^ 2 * ‖diskD k (diskD 1 v) x‖ ^ 2) := fun x hx => by
        rw [hdk_eq x hx]
        have hsup : ‖u x‖ ≤ 100 * normH2Disk u := high_disk_sup hu hx
        have hdu_c (i : Fin 2) : |diskD k (fun y => u y i) x| ≤ ‖diskD k u x‖ := by
          rw [← diskD_comp_vec hu hx k i, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
        have hu_b (i : Fin 2) : |u x i| ≤ 100 * normH2Disk u :=
          (show |u x i| ≤ ‖u x‖ by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (u x) i).trans hsup
        have htri : ‖(diskD k (fun y => u y 0) x • diskD 0 v x + u x 0 • diskD k (diskD 0 v) x) +
            (diskD k (fun y => u y 1) x • diskD 1 v x + u x 1 • diskD k (diskD 1 v) x)‖ ≤
            ‖diskD k u x‖ * ‖diskD 0 v x‖ + (100 * normH2Disk u) * ‖diskD k (diskD 0 v) x‖ +
            ‖diskD k u x‖ * ‖diskD 1 v x‖ + (100 * normH2Disk u) * ‖diskD k (diskD 1 v) x‖ := by
          have h1 := norm_add_le (diskD k (fun y => u y 0) x • diskD 0 v x + u x 0 • diskD k (diskD 0 v) x)
            (diskD k (fun y => u y 1) x • diskD 1 v x + u x 1 • diskD k (diskD 1 v) x)
          have h2 := norm_add_le (diskD k (fun y => u y 0) x • diskD 0 v x) (u x 0 • diskD k (diskD 0 v) x)
          have h3 := norm_add_le (diskD k (fun y => u y 1) x • diskD 1 v x) (u x 1 • diskD k (diskD 1 v) x)
          simp only [norm_smul, Real.norm_eq_abs] at h2 h3
          have a0 := mul_le_mul_of_nonneg_right (hdu_c 0) (norm_nonneg (diskD 0 v x))
          have a1 := mul_le_mul_of_nonneg_right (hdu_c 1) (norm_nonneg (diskD 1 v x))
          have b0 := mul_le_mul_of_nonneg_right (hu_b 0) (norm_nonneg (diskD k (diskD 0 v) x))
          have b1 := mul_le_mul_of_nonneg_right (hu_b 1) (norm_nonneg (diskD k (diskD 1 v) x))
          linarith
        have h4 : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
          nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
            sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
        have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (h4 _ _ _ _)
        nlinarith
      have hI1 (i : Fin 2) : Integrable (fun x => ‖diskD k u x‖ ^ 2 * ‖diskD i v x‖ ^ 2) diskMeasure :=
        continuous_disk_integrable (((diskD_contDiffOn hu k).continuousOn.norm.pow 2).mul
          ((hdv_sm i).continuousOn.norm.pow 2))
      have hI2 (i : Fin 2) : Integrable (fun x => (100 * normH2Disk u) ^ 2 * ‖diskD k (diskD i v) x‖ ^ 2) diskMeasure :=
        (continuous_disk_integrable ((diskD_contDiffOn (hdv_sm i) k).continuousOn.norm.pow 2)).const_mul _
      have hI101 : Integrable (fun x => ‖diskD k u x‖ ^ 2 * ‖diskD 0 v x‖ ^ 2 + ‖diskD k u x‖ ^ 2 * ‖diskD 1 v x‖ ^ 2) diskMeasure :=
        (hI1 0).add (hI1 1)
      have hI12 : Integrable (fun x => (‖diskD k u x‖ ^ 2 * ‖diskD 0 v x‖ ^ 2 + ‖diskD k u x‖ ^ 2 * ‖diskD 1 v x‖ ^ 2) +
          (100 * normH2Disk u) ^ 2 * ‖diskD k (diskD 0 v) x‖ ^ 2) diskMeasure := hI101.add (hI2 0)
      have hmono := integral_mono_ae
        (continuous_disk_integrable ((diskD_contDiffOn hB_sm k).continuousOn.norm.pow 2))
        ((hI12.add (hI2 1)).const_mul 4)
        (by filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using hpt x hx)
      change (∫ x, ‖diskD k B x‖ ^ 2 ∂diskMeasure) ≤
        ∫ x, 4 * (((‖diskD k u x‖ ^ 2 * ‖diskD 0 v x‖ ^ 2 + ‖diskD k u x‖ ^ 2 * ‖diskD 1 v x‖ ^ 2) +
          (100 * normH2Disk u) ^ 2 * ‖diskD k (diskD 0 v) x‖ ^ 2) +
          (100 * normH2Disk u) ^ 2 * ‖diskD k (diskD 1 v) x‖ ^ 2) ∂diskMeasure at hmono
      rw [integral_const_mul, integral_add hI12 (hI2 1), integral_add hI101 (hI2 0),
        integral_add (hI1 0) (hI1 1), integral_const_mul, integral_const_mul] at hmono
      have hcs (i : Fin 2) : (∫ x in Disk, ‖diskD k u x‖ ^ 2 * ‖diskD i v x‖ ^ 2) ≤
          1600 * normH2Disk u ^ 2 * normH2Disk v ^ 2 := by
        have h1 := integral_sqrt_mul_le
          (continuous_disk_integrable ((diskD_contDiffOn hu k).continuousOn.norm.pow 4))
          (continuous_disk_integrable ((hdv_sm i).continuousOn.norm.pow 4))
          (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) 4)
          (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) 4)
        have heq : (∫ x in Disk, ‖diskD k u x‖ ^ 2 * ‖diskD i v x‖ ^ 2) =
            ∫ x, Real.sqrt (‖diskD k u x‖ ^ 4) * Real.sqrt (‖diskD i v x‖ ^ 4) ∂diskMeasure :=
          integral_congr_ae (ae_of_all _ fun x => by
            dsimp only
            rw [show ‖diskD k u x‖ ^ 4 = (‖diskD k u x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
              show ‖diskD i v x‖ ^ 4 = (‖diskD i v x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)])
        rw [heq]
        refine h1.trans ?_
        exact (mul_le_mul (hL4_d1 hu k) (hL4_d1 hv i) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
      have hL2_d2 (i : Fin 2) : (∫ x in Disk, ‖diskD k (diskD i v) x‖ ^ 2) =
          normL2Disk (diskD k (diskD i v)) ^ 2 :=
        (normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn (hdv_sm i) k).continuousOn)).symm
      change (∫ x in Disk, ‖diskD k B x‖ ^ 2) ≤
        4 * ((∫ x in Disk, ‖diskD k u x‖ ^ 2 * ‖diskD 0 v x‖ ^ 2) +
          (∫ x in Disk, ‖diskD k u x‖ ^ 2 * ‖diskD 1 v x‖ ^ 2) +
          (100 * normH2Disk u) ^ 2 * (∫ x in Disk, ‖diskD k (diskD 0 v) x‖ ^ 2) +
          (100 * normH2Disk u) ^ 2 * (∫ x in Disk, ‖diskD k (diskD 1 v) x‖ ^ 2)) at hmono
      rw [hL2_d2 0, hL2_d2 1] at hmono
      have hc0 := hcs 0; have hc1 := hcs 1
      linarith
    rw [Fin.sum_univ_two]
    have h0 := hterm_k 0
    have h1 := hterm_k 1
    have hhess : (normL2Disk (diskD 0 (diskD 0 v)) ^ 2 + normL2Disk (diskD 0 (diskD 1 v)) ^ 2) +
        (normL2Disk (diskD 1 (diskD 0 v)) ^ 2 + normL2Disk (diskD 1 (diskD 1 v)) ^ 2) ≤ normH2Disk v ^ 2 := by
      have hEq : (normL2Disk (diskD 0 (diskD 0 v)) ^ 2 + normL2Disk (diskD 0 (diskD 1 v)) ^ 2) +
          (normL2Disk (diskD 1 (diskD 0 v)) ^ 2 + normL2Disk (diskD 1 (diskD 1 v)) ^ 2) =
          normHessL2Disk v ^ 2 := by
        rw [normHessL2Disk_sq_eq_diskD hv]; simp only [Fin.sum_univ_two]
      rw [hEq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (normHessL2Disk_le_normH2Disk v) 2
    nlinarith [sq_nonneg (normH2Disk u)]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) (normH2Disk_nonneg u)) (normH2Disk_nonneg v))
  have hsq : normH1Disk B ^ 2 = normL2Disk B ^ 2 + normGradL2Disk B ^ 2 := by
    unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
  rw [hsq]
  nlinarith [hB_L2_sq, hB_grad_sq, sq_nonneg (normH2Disk u * normH2Disk v)]

/-- 3D pipe `H¹` bound for self-advection `advect3R v v` of a smooth `Lz`-periodic field `v`. -/
private lemma pipe_advect_H1_le {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hp : IsAxialPeriodic Lz v) :
    InH1Pipe Lz (advect3R v v) ∧
    normH1Pipe Lz (advect3R v v) ≤
      12 * normLinfPipe Lz v * normH2Pipe Lz v +
        9 * pipeL4Const Lz ^ 2 *
          (normGradL2Pipe Lz v ^ (1 / 4 : ℝ) * normH2Pipe Lz v ^ (3 / 4 : ℝ)) ^ 2 := by
  let D3p (i : Fin 3) (f : Space3 → Space3) (x : Space3) : Space3 :=
    fderivWithin ℝ f closedPipe x (basis3 i)
  have hD3p_sm {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe) (i : Fin 3) :
      ContDiffOn ℝ ∞ (D3p i f) closedPipe :=
    (hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD3p_eq {f : Space3 → Space3} (i : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
      D3p i f x = partial3 i f x := by
    unfold D3p partial3
    rw [fderivWithin_of_mem_nhds (mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  let A : Space3 → Space3 := fun x => ∑ i : Fin 3, v x i • D3p i v x
  have hv_c (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => v x i) closedPipe :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  have hA_sm : ContDiffOn ℝ ∞ A closedPipe :=
    ContDiffOn.sum fun i _ => (hv_c i).smul (hD3p_sm hv i)
  have hA_eq : ∀ x ∈ PipeOpen, A x = advect3R v v x := fun x hx =>
    Finset.sum_congr rfl fun i _ => by rw [hD3p_eq i hx]
  have hA_ae : advect3R v v =ᵐ[pipeMeasure Lz] A := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hA_eq x hx.1).symm
  have hA_per : ∀ x ∈ PipeOpen, A (shiftZ Lz x) = A x := fun x hx => by
    rw [hA_eq _ (show shiftZ Lz x ∈ PipeOpen from hx), hA_eq x hx]
    unfold advect3R
    exact Finset.sum_congr rfl fun i _ => by rw [hp x, partial3_periodic hp i x]
  have hm_c {g : Space3 → Space3} (hg : ContinuousOn g closedPipe) : MemLp g 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hg.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hg.norm.pow 2))
  have hA_H1 : InH1Pipe Lz A :=
    ⟨hm_c hA_sm.continuousOn, fun k => ⟨_, (pipe_classical_partial_le_grad hL hA_sm hA_per k).1⟩⟩
  have hadv_H1 : InH1Pipe Lz (advect3R v v) :=
    ⟨hA_H1.1.ae_eq hA_ae.symm, fun k =>
      ⟨_, weak_congr (pipe_classical_partial_le_grad hL hA_sm hA_per k).1 hA_ae.symm (ae_of_all _ fun _ => rfl)⟩⟩
  refine ⟨hadv_H1, ?_⟩
  rw [normH1Pipe_congr_ae hL hadv_H1 hA_ae]
  have hv_inf : MemLp v ∞ (pipeMeasure Lz) := (pipe_Linf_le_H1_H2 hL hv (fun x _ => hp x)).1
  have hv_ae_inf : ∀ᵐ x ∂pipeMeasure Lz, ‖v x‖ ≤ normLinfPipe Lz v := by
    filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := pipeMeasure Lz)] with x hx
    have h1 : eLpNormEssSup v (pipeMeasure Lz) = eLpNorm v ∞ (pipeMeasure Lz) :=
      (eLpNorm_exponent_top hv_inf.aestronglyMeasurable).symm
    rw [h1] at hx
    have := ENNReal.toReal_mono hv_inf.eLpNorm_ne_top hx
    rwa [toReal_enorm] at this
  have hD1_le (i : Fin 3) : normL2Pipe Lz (D3p i v) ≤ normH2Pipe Lz v := by
    have hw := (pipe_classical_partial_le_grad hL hv (fun x _ => hp x) i).1
    have hae : D3p i v =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i v := by
      refine EventuallyEq.trans ?_ (real_weakDerivPipe_eq_ae hL hw).symm
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hD3p_eq i hx.1
    rw [normL2Pipe_congr_ae hae]
    have hG : normL2Pipe Lz (weakDerivPipe Lz i v) ≤ normGradL2Pipe Lz v :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => normL2Pipe Lz (weakDerivPipe Lz j v) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact (hG.trans (normGradL2Pipe_le_normH1Pipe v)).trans (normH1Pipe_le_normH2Pipe v)
  have hD2_le (k i : Fin 3) : normL2Pipe Lz (D3p k (D3p i v)) ≤ normH2Pipe Lz v := by
    have hper_i : ∀ x ∈ PipeOpen, D3p i v (shiftZ Lz x) = D3p i v x := fun x hx => by
      rw [hD3p_eq i (show shiftZ Lz x ∈ PipeOpen from hx), hD3p_eq i hx]; exact partial3_periodic hp i x
    have hw1 := (pipe_classical_partial_le_grad hL hv (fun x _ => hp x) i).1
    have hae1 : D3p i v =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i v := by
      refine EventuallyEq.trans ?_ (real_weakDerivPipe_eq_ae hL hw1).symm
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hD3p_eq i hx.1
    have hw2 := (pipe_classical_partial_le_grad hL (hD3p_sm hv i) hper_i k).1
    have hw2' : HasWeakDerivPipe Lz k (weakDerivPipe Lz i v) (partial3 k (D3p i v)) :=
      weak_congr hw2 hae1 (ae_of_all _ fun _ => rfl)
    have hae2 : D3p k (D3p i v) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz k (weakDerivPipe Lz i v) := by
      refine EventuallyEq.trans ?_ (real_weakDerivPipe_eq_ae hL hw2').symm
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hD3p_eq k hx.1
    rw [normL2Pipe_congr_ae hae2]
    have hHe : normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz i v)) ≤ normHessL2Pipe Lz v := by
      apply Real.le_sqrt_of_sq_le
      have h1 : normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz i v)) ^ 2 ≤
          ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz j v)) ^ 2 :=
        Finset.single_le_sum (f := fun j => normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz j v)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact h1.trans (Finset.single_le_sum (f := fun a => ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz j v)) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    exact hHe.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  have hmul_inf {g : Space3 → Space3} (hg : ContinuousOn g closedPipe) (i : Fin 3) :
      normL2Pipe Lz (fun x => v x i • g x) ≤ normLinfPipe Lz v * normL2Pipe Lz g := by
    have hg_m := hm_c hg
    have hvg_m : MemLp (fun x => v x i • g x) 2 (pipeMeasure Lz) := hm_c ((hv_c i).continuousOn.smul hg)
    have h1 : eLpNorm (fun x => v x i • g x) 2 (pipeMeasure Lz) ≤
        eLpNorm (fun x => normLinfPipe Lz v • g x) 2 (pipeMeasure Lz) := by
      refine eLpNorm_mono_ae hvg_m.aestronglyMeasurable ?_
      filter_upwards [hv_ae_inf] with x hx
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (normLinfPipe_nonneg v)]
      exact mul_le_mul_of_nonneg_right
        ((show |v x i| ≤ ‖v x‖ by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (v x) i).trans hx)
        (norm_nonneg _)
    have h2 : normL2Pipe Lz (fun x => v x i • g x) ≤ normL2Pipe Lz (fun x => normLinfPipe Lz v • g x) :=
      ENNReal.toReal_mono (hg_m.const_smul (normLinfPipe Lz v)).eLpNorm_ne_top h1
    rwa [normL2Pipe_smul, abs_of_nonneg (normLinfPipe_nonneg v)] at h2
  have hA_L2 : normL2Pipe Lz A ≤ 3 * normLinfPipe Lz v * normH2Pipe Lz v := by
    have hm (i : Fin 3) : MemLp (fun x => v x i • D3p i v x) 2 (pipeMeasure Lz) :=
      hm_c ((hv_c i).continuousOn.smul (hD3p_sm hv i).continuousOn)
    have htri : normL2Pipe Lz A ≤ ∑ i : Fin 3, normL2Pipe Lz (fun x => v x i • D3p i v x) := by
      have hlp : (hA_H1.1.toLp A) = ∑ i : Fin 3, (hm i).toLp (fun x => v x i • D3p i v x) := by
        apply Lp.ext
        rw [Fin.sum_univ_three]
        filter_upwards [hA_H1.1.coeFn_toLp,
          Lp.coeFn_add ((hm 0).toLp _ + (hm 1).toLp _) ((hm 2).toLp _),
          Lp.coeFn_add ((hm 0).toLp _) ((hm 1).toLp _),
          (hm 0).coeFn_toLp, (hm 1).coeFn_toLp, (hm 2).coeFn_toLp] with x hA' h1 h2 a0 a1 a2
        rw [hA', h1, Pi.add_apply, h2, Pi.add_apply, a0, a1, a2]
        dsimp only [A]; rw [Fin.sum_univ_three]
      rw [show normL2Pipe Lz A = ‖hA_H1.1.toLp A‖ from (Lp.norm_toLp A hA_H1.1).symm, hlp]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq (Lp.norm_toLp _ (hm i)))
    refine htri.trans ?_
    have hle (i : Fin 3) : normL2Pipe Lz (fun x => v x i • D3p i v x) ≤ normLinfPipe Lz v * normH2Pipe Lz v :=
      (hmul_inf (hD3p_sm hv i).continuousOn i).trans
        (mul_le_mul_of_nonneg_left (hD1_le i) (normLinfPipe_nonneg v))
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hle i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith
  have hA_d (k : Fin 3) :
      normL2Pipe Lz (weakDerivPipe Lz k A) ≤
        3 * normLinfPipe Lz v * normH2Pipe Lz v +
          3 * pipeL4Const Lz ^ 2 *
            (normGradL2Pipe Lz v ^ (1 / 4 : ℝ) * normH2Pipe Lz v ^ (3 / 4 : ℝ)) ^ 2 := by
    have hwk := real_weakDerivPipe_eq_ae hL (pipe_classical_partial_le_grad hL hA_sm hA_per k).1
    rw [normL2Pipe_congr_ae hwk]
    have hprod_eq : partial3 k A =ᵐ[pipeMeasure Lz]
        fun x => ∑ i : Fin 3, (D3p k v x i • D3p i v x + v x i • D3p k (D3p i v) x) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hopen := pipeOpen_isOpen.mem_nhds hx.1
      have hd_v : DifferentiableAt ℝ v x := ((hv.mono open_sub_closed).contDiffAt hopen).differentiableAt (by simp)
      have hd_vi (i : Fin 3) : DifferentiableAt ℝ (fun y => v y i) x :=
        (((hv_c i).mono open_sub_closed).contDiffAt hopen).differentiableAt (by simp)
      have hd_di (i : Fin 3) : DifferentiableAt ℝ (D3p i v) x :=
        (((hD3p_sm hv i).mono open_sub_closed).contDiffAt hopen).differentiableAt (by simp)
      have hfd := HasFDerivAt.fun_sum (u := Finset.univ) fun i : Fin 3 => fun _ =>
        (hd_vi i).hasFDerivAt.smul (hd_di i).hasFDerivAt
      have hA_fun : A = fun y => ∑ i : Fin 3, ((fun z => v z i) • D3p i v) y := rfl
      change fderiv ℝ A x (basis3 k) = _
      rw [hA_fun, hfd.fderiv]
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : fderiv ℝ (fun y => v y i) x (basis3 k) = D3p k v x i := by
        rw [hD3p_eq k hx.1]; unfold partial3
        exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 k))
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x hd_v.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (D3p i v) x (basis3 k) = D3p k (D3p i v) x := (hD3p_eq k hx.1).symm
      rw [h1, h2, add_comm]
    rw [normL2Pipe_congr_ae hprod_eq]
    have hcont_t1 (i : Fin 3) : ContinuousOn (fun x => D3p k v x i • D3p i v x) closedPipe :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
        (hD3p_sm hv k).continuousOn).smul (hD3p_sm hv i).continuousOn
    have hcont_t2 (i : Fin 3) : ContinuousOn (fun x => v x i • D3p k (D3p i v) x) closedPipe :=
      (hv_c i).continuousOn.smul (hD3p_sm (hD3p_sm hv i) k).continuousOn
    have htri : normL2Pipe Lz (fun x => ∑ i : Fin 3, (D3p k v x i • D3p i v x + v x i • D3p k (D3p i v) x)) ≤
        ∑ i : Fin 3, (normL2Pipe Lz (fun x => D3p k v x i • D3p i v x) +
          normL2Pipe Lz (fun x => v x i • D3p k (D3p i v) x)) := by
      have hmS : MemLp (fun x => ∑ i : Fin 3, (D3p k v x i • D3p i v x + v x i • D3p k (D3p i v) x)) 2 (pipeMeasure Lz) :=
        hm_c (continuousOn_finsetSum Finset.univ fun i _ => (hcont_t1 i).add (hcont_t2 i))
      have hm1 (i : Fin 3) : MemLp (fun x => D3p k v x i • D3p i v x) 2 (pipeMeasure Lz) := hm_c (hcont_t1 i)
      have hm2 (i : Fin 3) : MemLp (fun x => v x i • D3p k (D3p i v) x) 2 (pipeMeasure Lz) := hm_c (hcont_t2 i)
      have hlp : hmS.toLp _ = ∑ i : Fin 3, ((hm1 i).toLp _ + (hm2 i).toLp _) := by
        apply Lp.ext
        rw [Fin.sum_univ_three]
        filter_upwards [hmS.coeFn_toLp,
          Lp.coeFn_add (((hm1 0).toLp _ + (hm2 0).toLp _) + ((hm1 1).toLp _ + (hm2 1).toLp _))
            ((hm1 2).toLp _ + (hm2 2).toLp _),
          Lp.coeFn_add ((hm1 0).toLp _ + (hm2 0).toLp _) ((hm1 1).toLp _ + (hm2 1).toLp _),
          Lp.coeFn_add ((hm1 0).toLp _) ((hm2 0).toLp _),
          Lp.coeFn_add ((hm1 1).toLp _) ((hm2 1).toLp _),
          Lp.coeFn_add ((hm1 2).toLp _) ((hm2 2).toLp _),
          (hm1 0).coeFn_toLp, (hm1 1).coeFn_toLp, (hm1 2).coeFn_toLp,
          (hm2 0).coeFn_toLp, (hm2 1).coeFn_toLp, (hm2 2).coeFn_toLp] with x hS h1 h2 ha0 ha1 ha2 a0 a1 a2 b0 b1 b2
        rw [hS, h1, Pi.add_apply, h2, Pi.add_apply, ha0, ha1, ha2, Pi.add_apply, Pi.add_apply, Pi.add_apply,
          a0, a1, a2, b0, b1, b2, Fin.sum_univ_three]
      rw [show normL2Pipe Lz (fun x => ∑ i : Fin 3, (D3p k v x i • D3p i v x + v x i • D3p k (D3p i v) x)) =
          ‖hmS.toLp _‖ from (Lp.norm_toLp _ hmS).symm, hlp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (norm_add_le _ _).trans (add_le_add (le_of_eq (Lp.norm_toLp _ (hm1 i))) (le_of_eq (Lp.norm_toLp _ (hm2 i))))
    have ht1_le (i : Fin 3) :
        normL2Pipe Lz (fun x => D3p k v x i • D3p i v x) ≤
          pipeL4Const Lz ^ 2 * (normGradL2Pipe Lz v ^ (1 / 4 : ℝ) * normH2Pipe Lz v ^ (3 / 4 : ℝ)) ^ 2 := by
      obtain ⟨hmk, hbk⟩ := pipe_partial_L4_le hL hv (fun x _ => hp x) k
      obtain ⟨hmi, hbi⟩ := pipe_partial_L4_le hL hv (fun x _ => hp x) i
      obtain ⟨hmp, hbp⟩ := pipe_L4_norm_mul_le hmk hmi
      have hdom : eLpNorm (fun x => D3p k v x i • D3p i v x) 2 (pipeMeasure Lz) ≤
          eLpNorm (fun x => ‖partial3 k v x‖ * ‖partial3 i v x‖) 2 (pipeMeasure Lz) := by
        refine eLpNorm_mono_ae (hm_c (hcont_t1 i)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        rw [hD3p_eq k hx.1, hD3p_eq i hx.1, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i) (norm_nonneg _)
      have h1 : normL2Pipe Lz (fun x => D3p k v x i • D3p i v x) ≤
          normL2Pipe Lz (fun x => ‖partial3 k v x‖ * ‖partial3 i v x‖) :=
        ENNReal.toReal_mono hmp.eLpNorm_ne_top hdom
      refine (h1.trans hbp).trans ?_
      have hpos : 0 ≤ pipeL4Const Lz * normGradL2Pipe Lz v ^ (1 / 4 : ℝ) * normH2Pipe Lz v ^ (3 / 4 : ℝ) :=
        mul_nonneg (mul_nonneg (pipeL4Const_pos hL).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      exact (mul_le_mul hbk hbi ENNReal.toReal_nonneg hpos).trans_eq (by ring)
    have ht2_le (i : Fin 3) :
        normL2Pipe Lz (fun x => v x i • D3p k (D3p i v) x) ≤ normLinfPipe Lz v * normH2Pipe Lz v :=
      (hmul_inf (hD3p_sm (hD3p_sm hv i) k).continuousOn i).trans
        (mul_le_mul_of_nonneg_left (hD2_le k i) (normLinfPipe_nonneg v))
    refine htri.trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => add_le_add (ht1_le i) (ht2_le i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith
  have hH1_le : normH1Pipe Lz A ≤ normL2Pipe Lz A + ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz k A) := by
    apply le_of_sq_le_sq _ (add_nonneg (normL2Pipe_nonneg Lz A) (Finset.sum_nonneg fun _ _ => normL2Pipe_nonneg Lz _))
    unfold normH1Pipe normGradL2Pipe
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_three,
      Fin.sum_univ_three]
    nlinarith [normL2Pipe_nonneg Lz A, normL2Pipe_nonneg Lz (weakDerivPipe Lz 0 A),
      normL2Pipe_nonneg Lz (weakDerivPipe Lz 1 A), normL2Pipe_nonneg Lz (weakDerivPipe Lz 2 A)]
  have hsum_d := Finset.sum_le_sum (s := Finset.univ) fun k _ => hA_d k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum_d
  linarith

/-- Closed-tube smooth extension of `advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))`. -/
private def fluctAdvClosed (Lz Tmax : ℝ) (u : RealFlow) (t : ℝ) (x : Space3) : Space3 :=
  let Dn (i : Fin 3) (p : ℝ × Space3) : Space3 :=
    fderivWithin ℝ (fun q : ℝ × Space3 => nonZeroAxialR Lz (u q.1) q.2) (closedTube Tmax) p (0, basis3 i)
  nonZeroAxialR Lz (u t) x 0 • Dn 0 (t, x) +
  nonZeroAxialR Lz (u t) x 1 • Dn 1 (t, x) +
  nonZeroAxialR Lz (u t) x 2 • Dn 2 (t, x)

/-- Smooth closed-disk extensions of `-(e^{c₀ ν t} zeroModeHoriz (advect3R n n))` and
`zeroModeAxial (advect3R n n)` on `Ioo 0 Tmax ×ˢ ClosedDisk`. -/
private lemma fluct_source_smooth_ext {Lz ν c0 Tmax : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) :
    ∃ (Fh : ℝ × Space2 → Space2) (Fz : ℝ × Space2 → ℝ),
      ContDiffOn ℝ ∞ Fh (Ioo 0 Tmax ×ˢ ClosedDisk) ∧
      ContDiffOn ℝ ∞ Fz (Ioo 0 Tmax ×ˢ ClosedDisk) ∧
      ∀ t ∈ Ioo (0 : ℝ) Tmax, ∀ y ∈ Disk,
        Fh (t, y) = -(Real.exp (c0 * ν * t) •
          zeroModeHoriz Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) y) ∧
        Fz (t, y) = zeroModeAxial Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) y := by
  have hj := hs.2.2.2.2.2.2.1.1
  have hnt : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => nonZeroAxialR Lz (u p.1) p.2) (closedTube Tmax) :=
    hj.sub (mean_closed_smooth hL.le hj)
  have htu3 : UniqueDiffOn ℝ (closedTube Tmax) := isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
  have hDn_sm (i : Fin 3) : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 =>
      fderivWithin ℝ (fun q : ℝ × Space3 => nonZeroAxialR Lz (u q.1) q.2) (closedTube Tmax) p (0, basis3 i))
      (closedTube Tmax) :=
    (hnt.fderivWithin htu3 (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hadvN_sm : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => fluctAdvClosed Lz Tmax u p.1 p.2) (closedTube Tmax) := by
    have ht (i : Fin 3) : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => nonZeroAxialR Lz (u p.1) p.2 i •
        fderivWithin ℝ (fun q : ℝ × Space3 => nonZeroAxialR Lz (u q.1) q.2) (closedTube Tmax) p (0, basis3 i))
        (closedTube Tmax) :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hnt).smul (hDn_sm i)
    exact ((ht 0).add (ht 1)).add (ht 2)
  have hm_advN : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => axialMeanR Lz (fluctAdvClosed Lz Tmax u p.1) p.2) (closedTube Tmax) :=
    mean_closed_smooth hL.le hadvN_sm
  let emb : ℝ × Space2 → ℝ × Space3 := fun q => (q.1, embedDisk q.2)
  have hemb_sm : ContDiff ℝ ∞ emb := contDiff_fst.prodMk (embedDisk.contDiff.comp contDiff_snd)
  have hemb_maps : MapsTo emb (Ioo 0 Tmax ×ˢ ClosedDisk) (closedTube Tmax) := fun _ hq => ⟨hq.1, hq.2⟩
  have hm_disk := hm_advN.comp hemb_sm.contDiffOn hemb_maps
  let horiz : Space3 →L[ℝ] Space2 :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).smulRight (basis2 0) +
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).smulRight (basis2 1)
  have hhoriz (v : Space3) : horiz v = mkSpace2 (v 0) (v 1) := by
    ext i; fin_cases i <;> simp [horiz, mkSpace2, basis2]
  let axial : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
  have hexp_sm : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => Real.exp (c0 * ν * q.1))
      (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn
  have hFh_sm := (hexp_sm.smul (horiz.contDiff.comp_contDiffOn hm_disk)).neg
  have hFz_sm := axial.contDiff.comp_contDiffOn hm_disk
  refine ⟨_, _, hFh_sm, hFz_sm, ?_⟩
  intro t ht y hy
  have hadvN_eq (x : Space3) (hx : x ∈ PipeOpen) :
      fluctAdvClosed Lz Tmax u t x = advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t)) x := by
    have hD (i : Fin 3) :
        fderivWithin ℝ (fun q : ℝ × Space3 => nonZeroAxialR Lz (u q.1) q.2) (closedTube Tmax) (t, x) (0, basis3 i) =
          partial3 i (nonZeroAxialR Lz (u t)) x := by
      have hnb : closedTube Tmax ∈ 𝓝 (t, x) :=
        mem_of_superset ((isOpen_Ioo.prod pipeOpen_isOpen).mem_nhds ⟨ht, hx⟩)
          (Set.prod_mono Subset.rfl open_sub_closed)
      rw [fderivWithin_of_mem_nhds hnb]
      have hd := ((hnt.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      exact (congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) hcomp.fderiv).symm
    unfold advect3R fluctAdvClosed; dsimp only; rw [Fin.sum_univ_three, hD 0, hD 1, hD 2]
  have hme : axialMeanR Lz (fluctAdvClosed Lz Tmax u t) (embedDisk y) =
      axialMeanR Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) (embedDisk y) := by
    unfold axialMeanR
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ => hadvN_eq _ ?_
    change y 0 ^ 2 + y 1 ^ 2 < 1; exact hy
  refine ⟨?_, ?_⟩
  · change -(Real.exp (c0 * ν * t) • horiz (axialMeanR Lz (fluctAdvClosed Lz Tmax u t) (embedDisk y))) = _
    rw [hme, hhoriz]; rfl
  · change axial (axialMeanR Lz (fluctAdvClosed Lz Tmax u t) (embedDisk y)) = _
    rw [hme]; rfl

/-- Smooth closed-disk extensions of `zeroModeHoriz Lz (advect3R n n)` and `zeroModeAxial Lz (advect3R n n)`
together with their `L²(0, T; H¹(D))` bounds. -/
private lemma fluct_source_H1_bounds {Lz ν μ c0 Tmax T : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (_hν : 0 < ν) (hμ : 0 < μ) (_hc0 : 0 < c0) (hc0μ : c0 * ν ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ →
      normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo 0 T)) :
    let w := fun t => fluctuation Lz μ t (u t)
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfH2 := sSup ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfLinf := sSup ((fun t => normLinfPipe Lz (w t)) '' Ioo 0 T)
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let dv_LinfL4 := v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ)
    let dv_L2L4 := gradv_L2L2 ^ (1 / 4 : ℝ) * v_L2H2 ^ (3 / 4 : ℝ)
    let Csrc := Lz ^ (-(1 / 2 : ℝ)) * max 12 (9 * pipeL4Const Lz ^ 2)
    ∃ (Fh : ℝ × Space2 → Space2) (Fz : ℝ × Space2 → ℝ),
      ContDiffOn ℝ ∞ Fh (Ioo 0 Tmax ×ˢ ClosedDisk) ∧
      ContDiffOn ℝ ∞ Fz (Ioo 0 Tmax ×ˢ ClosedDisk) ∧
      (∀ t ∈ Ioo (0 : ℝ) Tmax, ∀ y ∈ Disk,
        Fh (t, y) = -(Real.exp (c0 * ν * t) •
          zeroModeHoriz Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) y) ∧
        Fz (t, y) = zeroModeAxial Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) y) ∧
      MemLp (fun t => normH1Disk (fun y => Fh (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
      timeL2 T (fun t => normH1Disk (fun y => Fh (t, y))) ≤ Csrc * (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) ∧
      MemLp (fun t => normH1Disk (fun y => Fz (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
      timeL2 T (fun t => normH1Disk (fun y => Fz (t, y))) ≤ Csrc * (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) := by
  intro w v_LinfH1 v_LinfH2 v_LinfLinf gradv_L2L2 v_L2H2 dv_LinfL4 dv_L2L4 Csrc
  have hj := hs.2.2.2.2.2.2.1.1
  obtain ⟨Fh, Fz, hFh_sm, hFz_sm, hmatch⟩ := fluct_source_smooth_ext (c0 := c0) hL hs
  obtain ⟨hG_mem, h2_mem, _⟩ := high_time_signals_memLp hL hμ.le hs hT hH3_int
  obtain ⟨hq_mem, hq_bd⟩ := quarterTime_bound hG_mem h2_mem (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  obtain ⟨hinf_bd, _, _⟩ := high_agmon_sup (μ := μ) hL hs hT hH2_all hH2_cont
  have hc1 := fluctuation_normH1_continuousOn (μ := μ) hL hs hT.2
  have hc2 : ContinuousOn (fun t => normH2Pipe Lz (w t)) (Icc 0 T) :=
    (high_H2_continuous (μ := μ) hL hs hH2_all hH2_cont).mono fun _ ht => ⟨ht.1, ht.2.trans_lt hT.2⟩
  have h1_bdd : BddAbove ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T) := isCompact_Icc.bddAbove_image hc1
  have h2_bdd : BddAbove ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T) := isCompact_Icc.bddAbove_image hc2
  have hinf_nn : 0 ≤ v_LinfLinf := by
    obtain ⟨t0, ht0⟩ := nonempty_Ioo.mpr hT.1
    exact ENNReal.toReal_nonneg.trans (hinf_bd t0 ht0)
  have hH1_nn : 0 ≤ v_LinfH1 :=
    (normH1Pipe_nonneg _ _).trans (le_csSup h1_bdd ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩)
  have hH2_nn : 0 ≤ v_LinfH2 :=
    (normH2Pipe_nonneg _ _).trans (le_csSup h2_bdd ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩)
  have hdv_nn : 0 ≤ dv_LinfL4 := mul_nonneg (Real.rpow_nonneg hH1_nn _) (Real.rpow_nonneg hH2_nn _)
  have hCsrc_nn : 0 ≤ Csrc := mul_nonneg (Real.rpow_nonneg hL.le _) (le_trans (by norm_num) (le_max_left _ _))
  let Maj : ℝ → ℝ := fun t => Csrc * (v_LinfLinf * normH2Pipe Lz (w t) +
    dv_LinfL4 * quarterTime (fun s => normGradL2Pipe Lz (w s)) (fun s => normH2Pipe Lz (w s)) t)
  have hMaj_mem : MemLp Maj 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    ((h2_mem.const_mul v_LinfLinf).add (hq_mem.const_mul dv_LinfL4)).const_mul Csrc
  have hMaj_bd : timeL2 T Maj ≤ Csrc * (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) := by
    dsimp only [Maj]
    rw [timeL2_const_mul hCsrc_nn]
    refine mul_le_mul_of_nonneg_left ((timeL2_add_le (h2_mem.const_mul v_LinfLinf) (hq_mem.const_mul dv_LinfL4)).trans ?_) hCsrc_nn
    rw [timeL2_const_mul hinf_nn, timeL2_const_mul hdv_nn]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_bd hdv_nn)
  have hslice_bd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH1Disk (fun y => Fh (t, y)) ≤ Maj t ∧ normH1Disk (fun y => Fz (t, y)) ≤ Maj t := by
    have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
      (fluctuation_closed_smooth hL.le μ hj).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht', hx⟩
    have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
      dsimp only [w, fluctuation, nonZeroAxialR]
      rw [(hs.2.2.2.2.2.1 t ht'.1 ht'.2).2.1 x]; rfl
    obtain ⟨hadv_H1, hadv_bd⟩ := pipe_advect_H1_le hL hw_sm hw_per
    have hzm := zeroMode_H1_identities hL hadv_H1
    have hadv_rel : ∀ x ∈ PipeOpen,
        advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t)) x =
          Real.exp (-(2 * μ * t)) • advect3R (w t) (w t) x := fun x hx => by
      have hu_o := (hs.2.2.2.2.2.1 t ht'.1 ht'.2).1
      have hd_n : DifferentiableAt ℝ (nonZeroAxialR Lz (u t)) x :=
        ((hu_o.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)).sub
          (mean_derivative Lz hu_o hx).differentiableAt
      unfold advect3R
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp_w : partial3 i (w t) x = Real.exp (μ * t) • partial3 i (nonZeroAxialR Lz (u t)) x := by
        change fderiv ℝ (fun y => Real.exp (μ * t) • nonZeroAxialR Lz (u t) y) x (basis3 i) = _
        rw [fderiv_fun_const_smul hd_n (Real.exp (μ * t))]; rfl
      have hwi : w t x i = Real.exp (μ * t) * nonZeroAxialR Lz (u t) x i := rfl
      rw [hp_w, hwi, smul_smul, smul_smul]
      congr 1
      rw [show -(2 * μ * t) = -(μ * t) + -(μ * t) by ring, Real.exp_add, Real.exp_neg]
      have hne := (Real.exp_pos (μ * t)).ne'
      field_simp [hne]
    have hmean_rel (y : Space2) (hy : y ∈ Disk) :
        axialMeanR Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) (embedDisk y) =
          Real.exp (-(2 * μ * t)) • axialMeanR Lz (advect3R (w t) (w t)) (embedDisk y) := by
      unfold axialMeanR
      have hi : (∫ z in Ioo (0 : ℝ) Lz, advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))
          (mkSpace3 ((embedDisk y) 0) ((embedDisk y) 1) z)) =
          Real.exp (-(2 * μ * t)) • ∫ z in Ioo (0 : ℝ) Lz, advect3R (w t) (w t)
            (mkSpace3 ((embedDisk y) 0) ((embedDisk y) 1) z) := by
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioo fun z _ => hadv_rel _ ?_
        change y 0 ^ 2 + y 1 ^ 2 < 1; exact hy
      rw [hi, smul_comm]
    have hFh_ae : (fun y => Fh (t, y)) =ᵐ[diskMeasure]
        fun y => (-Real.exp ((c0 * ν - 2 * μ) * t)) • zeroModeHoriz Lz (advect3R (w t) (w t)) y := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      rw [(hmatch t ht' y hy).1]
      have hm_rel : zeroModeHoriz Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) y =
          Real.exp (-(2 * μ * t)) • zeroModeHoriz Lz (advect3R (w t) (w t)) y := by
        change mkSpace2 (axialMeanR Lz _ (embedDisk y) 0) (axialMeanR Lz _ (embedDisk y) 1) =
          Real.exp (-(2 * μ * t)) • mkSpace2 (axialMeanR Lz _ (embedDisk y) 0) (axialMeanR Lz _ (embedDisk y) 1)
        rw [hmean_rel y hy]; ext c; fin_cases c <;> simp [mkSpace2]
      rw [hm_rel, smul_smul, ← neg_smul, ← Real.exp_add]
      congr 2; ring
    have hFz_ae : (fun y => Fz (t, y)) =ᵐ[diskMeasure]
        fun y => Real.exp (-(2 * μ * t)) • zeroModeAxial Lz (advect3R (w t) (w t)) y := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      rw [(hmatch t ht' y hy).2]
      unfold zeroModeAxial
      change axialMeanR Lz _ (embedDisk y) 2 = _
      rw [hmean_rel y hy]; rfl
    have hpipe_le : Lz ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz (advect3R (w t) (w t)) ≤ Maj t := by
      have hq_unif := high_quarter_uniform w h1_bdd h2_bdd ht
      have hq_app := quarterTime_apply (f := fun s => normGradL2Pipe Lz (w s)) (g := fun s => normH2Pipe Lz (w s))
        (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) t
      have hq_sq : (normGradL2Pipe Lz (w t) ^ (1 / 4 : ℝ) * normH2Pipe Lz (w t) ^ (3 / 4 : ℝ)) ^ 2 ≤
          dv_LinfL4 * quarterTime (fun s => normGradL2Pipe Lz (w s)) (fun s => normH2Pipe Lz (w s)) t := by
        rw [sq, hq_app]
        exact mul_le_mul_of_nonneg_right hq_unif
          (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      have h12 : (12 : ℝ) ≤ max 12 (9 * pipeL4Const Lz ^ 2) := le_max_left _ _
      have h9 : 9 * pipeL4Const Lz ^ 2 ≤ max 12 (9 * pipeL4Const Lz ^ 2) := le_max_right _ _
      have hnn1 : 0 ≤ v_LinfLinf * normH2Pipe Lz (w t) := mul_nonneg hinf_nn (normH2Pipe_nonneg _ _)
      have hnn2 : 0 ≤ dv_LinfL4 * quarterTime (fun s => normGradL2Pipe Lz (w s)) (fun s => normH2Pipe Lz (w s)) t :=
        mul_nonneg hdv_nn (Real.sqrt_nonneg _)
      have hstep : normH1Pipe Lz (advect3R (w t) (w t)) ≤
          max 12 (9 * pipeL4Const Lz ^ 2) * (v_LinfLinf * normH2Pipe Lz (w t) +
            dv_LinfL4 * quarterTime (fun s => normGradL2Pipe Lz (w s)) (fun s => normH2Pipe Lz (w s)) t) := by
        have ha : 12 * normLinfPipe Lz (w t) * normH2Pipe Lz (w t) ≤
            max 12 (9 * pipeL4Const Lz ^ 2) * (v_LinfLinf * normH2Pipe Lz (w t)) := by
          have : normLinfPipe Lz (w t) * normH2Pipe Lz (w t) ≤ v_LinfLinf * normH2Pipe Lz (w t) :=
            mul_le_mul_of_nonneg_right (hinf_bd t ht) (normH2Pipe_nonneg _ _)
          nlinarith [h12, hnn1]
        have hb : 9 * pipeL4Const Lz ^ 2 * (normGradL2Pipe Lz (w t) ^ (1 / 4 : ℝ) * normH2Pipe Lz (w t) ^ (3 / 4 : ℝ)) ^ 2 ≤
            max 12 (9 * pipeL4Const Lz ^ 2) * (dv_LinfL4 * quarterTime (fun s => normGradL2Pipe Lz (w s)) (fun s => normH2Pipe Lz (w s)) t) := by
          have h1 := mul_le_mul_of_nonneg_left hq_sq (by positivity : 0 ≤ 9 * pipeL4Const Lz ^ 2)
          have h2 := mul_le_mul_of_nonneg_right h9 hnn2
          linarith
        linarith
      exact (mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hL.le _)).trans_eq (by dsimp only [Maj, Csrc]; ring)
    have hexp1 : Real.exp ((c0 * ν - 2 * μ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le)
    have hexp2 : Real.exp (-(2 * μ * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hμ])
    constructor
    · rw [normH1Disk_congr_ae hFh_ae, normH1Disk_smul_inH1 hzm.1, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_of_le_one_left (normH1Disk_nonneg _) hexp1).trans hzm.2.2.2.2.1).trans hpipe_le
    · rw [normH1Disk_congr_ae hFz_ae, normH1Disk_smul_inH1 hzm.2.1, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_of_le_one_left (normH1Disk_nonneg _) hexp2).trans hzm.2.2.2.2.2).trans hpipe_le
  have hFh_mem : MemLp (fun t => normH1Disk (fun y => Fh (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine hMaj_mem.mono' ((disk_normH1_continuousOn hT Fh hFh_sm).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normH1Disk_nonneg _)]
    exact (hslice_bd t ht).1
  have hFz_mem : MemLp (fun t => normH1Disk (fun y => Fz (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine hMaj_mem.mono' ((disk_normH1_continuousOn hT Fz hFz_sm).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normH1Disk_nonneg _)]
    exact (hslice_bd t ht).2
  refine ⟨Fh, Fz, hFh_sm, hFz_sm, hmatch, hFh_mem,
    (timeL2_mono_on hFh_mem.aestronglyMeasurable hMaj_mem fun t ht => ⟨normH1Disk_nonneg _, (hslice_bd t ht).1⟩).trans hMaj_bd,
    hFz_mem,
    (timeL2_mono_on hFz_mem.aestronglyMeasurable hMaj_mem fun t ht => ⟨normH1Disk_nonneg _, (hslice_bd t ht).2⟩).trans hMaj_bd⟩

/-- `H¹(D)` norm of `lap2RClosed z` is bounded by `√2 * normH3Disk z`. -/
private lemma disk_lap_H1_le_H3 {z : Space2 → ℝ} (hz : ContDiffOn ℝ ∞ z ClosedDisk) :
    normH1Disk (lap2RClosed z) ≤ Real.sqrt 2 * normH3Disk z := by
  have hd0 := diskD_contDiffOn hz 0
  have hd1 := diskD_contDiffOn hz 1
  have hd00 := diskD_contDiffOn hd0 0
  have hd11 := diskD_contDiffOn hd1 1
  have hL2_sq : normL2Disk (lap2RClosed z) ^ 2 ≤ 2 * normH2Disk z ^ 2 := by
    have h1 := normL2Disk_add_sq_le_real hd00.continuousOn hd11.continuousOn
    have h2 : normL2Disk (diskD 0 (diskD 0 z)) ^ 2 + normL2Disk (diskD 1 (diskD 1 z)) ^ 2 ≤ normHessL2Disk z ^ 2 := by
      rw [normHessL2Disk_sq_eq_diskD hz]; simp only [Fin.sum_univ_two]
      linarith [sq_nonneg (normL2Disk (diskD 0 (diskD 1 z))), sq_nonneg (normL2Disk (diskD 1 (diskD 0 z)))]
    have h3 : normHessL2Disk z ^ 2 ≤ normH2Disk z ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (normHessL2Disk_le_normH2Disk z) 2
    change normL2Disk (fun x => diskD 0 (diskD 0 z) x + diskD 1 (diskD 1 z) x) ^ 2 ≤ _
    linarith
  have hG_sq : normGradL2Disk (lap2RClosed z) ^ 2 ≤ 2 * normD3L2Disk z ^ 2 := by
    rw [normGradL2Disk_sq_eq_diskD (lap2RClosed_contDiffOn hz), normD3L2Disk_sq_eq_diskD hz, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hae : diskD k (lap2RClosed z) =ᵐ[diskMeasure]
        fun x => diskD k (diskD 0 (diskD 0 z)) x + diskD k (diskD 1 (diskD 1 z)) x := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      exact diskD_add hd00 hd11 hx k
    rw [normL2Disk_congr_ae hae]
    have h1 := normL2Disk_add_sq_le_real (diskD_contDiffOn hd00 k).continuousOn (diskD_contDiffOn hd11 k).continuousOn
    simp only [Fin.sum_univ_two]
    linarith [sq_nonneg (normL2Disk (diskD k (diskD 0 (diskD 1 z)))),
      sq_nonneg (normL2Disk (diskD k (diskD 1 (diskD 0 z))))]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (normH3Disk_nonneg z))
  have hL_sq : normH1Disk (lap2RClosed z) ^ 2 = normL2Disk (lap2RClosed z) ^ 2 + normGradL2Disk (lap2RClosed z) ^ 2 := by
    unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
  have hR_sq : normH3Disk z ^ 2 = normH2Disk z ^ 2 + normD3L2Disk z ^ 2 := by
    unfold normH3Disk; rw [Real.sq_sqrt (by positivity)]
  rw [hL_sq, mul_pow, Real.sq_sqrt (by norm_num), hR_sq]
  linarith

/-- `H¹(D)` norm of the streak lift `y ↦ 2 (y₀ m₀ + y₁ m₁)` is bounded by `4 * normH2Disk m`. -/
private lemma disk_lift_H1_le {m : Space2 → Space2} (hm : ContDiffOn ℝ ∞ m ClosedDisk) :
    normH1Disk (fun y : Space2 => 2 * (y 0 * m y 0 + y 1 * m y 1)) ≤ 4 * normH2Disk m := by
  let L : Space2 → ℝ := fun y => 2 * (y 0 * m y 0 + y 1 * m y 1)
  have hm0 : ContDiffOn ℝ ∞ (fun y => m y 0) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm
  have hm1 : ContDiffOn ℝ ∞ (fun y => m y 1) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm
  have hy0 : ContDiffOn ℝ ∞ (fun y : Space2 => y 0) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hy1 : ContDiffOn ℝ ∞ (fun y : Space2 => y 1) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hL_sm : ContDiffOn ℝ ∞ L ClosedDisk := contDiffOn_const.mul ((hy0.mul hm0).add (hy1.mul hm1))
  have hL2_sq : normL2Disk L ^ 2 ≤ 4 * normL2Disk m ^ 2 := by
    rw [normL2Disk_sq_eq_integral (disk_memLp_two hL_sm.continuousOn),
      normL2Disk_sq_eq_integral (disk_memLp_two hm.continuousOn), ← integral_const_mul]
    refine integral_mono_ae (continuous_disk_integrable (hL_sm.continuousOn.norm.pow 2))
      ((continuous_disk_integrable (hm.continuousOn.norm.pow 2)).const_mul 4) ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    have hr : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := le_of_lt hy
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, L]
    nlinarith [sq_nonneg (y 0 * m y 1 - y 1 * m y 0), sq_nonneg (m y 0), sq_nonneg (m y 1)]
  have hG_sq : normGradL2Disk L ^ 2 ≤ 8 * normL2Disk m ^ 2 + 8 * normGradL2Disk m ^ 2 := by
    rw [normGradL2Disk_sq_eq_diskD hL_sm, Fin.sum_univ_two,
      normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn hL_sm 0).continuousOn),
      normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn hL_sm 1).continuousOn)]
    have hiL0 : Integrable (fun y => ‖diskD 0 L y‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((diskD_contDiffOn hL_sm 0).continuousOn.norm.pow 2)
    have hiL1 : Integrable (fun y => ‖diskD 1 L y‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((diskD_contDiffOn hL_sm 1).continuousOn.norm.pow 2)
    have him : Integrable (fun y => ‖m y‖ ^ 2) diskMeasure :=
      continuous_disk_integrable (hm.continuousOn.norm.pow 2)
    have hid0 : Integrable (fun y => ‖diskD 0 m y‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((diskD_contDiffOn hm 0).continuousOn.norm.pow 2)
    have hid1 : Integrable (fun y => ‖diskD 1 m y‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((diskD_contDiffOn hm 1).continuousOn.norm.pow 2)
    have hrad_m : Integrable (fun y => 8 * ‖m y‖ ^ 2 + 8 * (‖diskD 0 m y‖ ^ 2 + ‖diskD 1 m y‖ ^ 2)) diskMeasure :=
      (him.const_mul 8).add ((hid0.add hid1).const_mul 8)
    change (∫ y, ‖diskD 0 L y‖ ^ 2 ∂diskMeasure) + (∫ y, ‖diskD 1 L y‖ ^ 2 ∂diskMeasure) ≤ _
    rw [← integral_add hiL0 hiL1]
    have hmono : (∫ y in Disk, (‖diskD 0 L y‖ ^ 2 + ‖diskD 1 L y‖ ^ 2)) ≤
        ∫ y in Disk, (8 * ‖m y‖ ^ 2 + 8 * (‖diskD 0 m y‖ ^ 2 + ‖diskD 1 m y‖ ^ 2)) := by
      refine integral_mono_ae (hiL0.add hiL1) hrad_m ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      have hr : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := le_of_lt hy
      have hdk (k : Fin 2) : diskD k L y =
          2 * ((if k = 0 then 1 else 0) * m y 0 + y 0 * diskD k (fun z => m z 0) y +
               ((if k = 1 then 1 else 0) * m y 1 + y 1 * diskD k (fun z => m z 1) y)) := by
        dsimp only [L]
        change diskD k (fun z => (2 : ℝ) • (z 0 * m z 0 + z 1 * m z 1)) y = _
        rw [diskD_const_smul (2 : ℝ) hy k, smul_eq_mul,
          diskD_add (hy0.mul hm0) (hy1.mul hm1) hy k,
          diskD_mul hy0 hm0 hy k, diskD_mul hy1 hm1 hy k,
          diskD_coord hy k 0, diskD_coord hy k 1]
      have h0 : diskD 0 L y = 2 * (m y 0 + (y 0 * diskD 0 m y 0 + y 1 * diskD 0 m y 1)) := by
        rw [hdk 0, diskD_comp_vec hm hy 0 0, diskD_comp_vec hm hy 0 1]; simp; ring
      have h1 : diskD 1 L y = 2 * (m y 1 + (y 0 * diskD 1 m y 0 + y 1 * diskD 1 m y 1)) := by
        rw [hdk 1, diskD_comp_vec hm hy 1 0, diskD_comp_vec hm hy 1 1]; simp; ring
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, h0, h1,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hc0 : (y 0 * diskD 0 m y 0 + y 1 * diskD 0 m y 1) ^ 2 ≤
          diskD 0 m y 0 ^ 2 + diskD 0 m y 1 ^ 2 := by
        nlinarith [sq_nonneg (y 0 * diskD 0 m y 1 - y 1 * diskD 0 m y 0),
          sq_nonneg (diskD 0 m y 0), sq_nonneg (diskD 0 m y 1)]
      have hc1 : (y 0 * diskD 1 m y 0 + y 1 * diskD 1 m y 1) ^ 2 ≤
          diskD 1 m y 0 ^ 2 + diskD 1 m y 1 ^ 2 := by
        nlinarith [sq_nonneg (y 0 * diskD 1 m y 1 - y 1 * diskD 1 m y 0),
          sq_nonneg (diskD 1 m y 0), sq_nonneg (diskD 1 m y 1)]
      nlinarith [sq_nonneg (m y 0 - (y 0 * diskD 0 m y 0 + y 1 * diskD 0 m y 1)),
        sq_nonneg (m y 1 - (y 0 * diskD 1 m y 0 + y 1 * diskD 1 m y 1))]
    refine hmono.trans_eq ?_
    have hid01 : Integrable (fun y => ‖diskD 0 m y‖ ^ 2 + ‖diskD 1 m y‖ ^ 2) diskMeasure := hid0.add hid1
    change (∫ y, (8 * ‖m y‖ ^ 2 + 8 * (‖diskD 0 m y‖ ^ 2 + ‖diskD 1 m y‖ ^ 2)) ∂diskMeasure) = _
    rw [integral_add (him.const_mul 8) (hid01.const_mul 8),
      integral_const_mul, integral_const_mul, integral_add hid0 hid1]
    change 8 * (∫ y in Disk, ‖m y‖ ^ 2) + 8 * ((∫ y in Disk, ‖diskD 0 m y‖ ^ 2) + ∫ y in Disk, ‖diskD 1 m y‖ ^ 2) = _
    rw [← normL2Disk_sq_eq_integral (disk_memLp_two hm.continuousOn),
      ← normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn hm 0).continuousOn),
      ← normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn hm 1).continuousOn),
      normGradL2Disk_sq_eq_diskD hm, Fin.sum_univ_two]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (normH2Disk_nonneg m))
  have hsq : normH1Disk L ^ 2 = normL2Disk L ^ 2 + normGradL2Disk L ^ 2 := by
    unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
  have h12 : normL2Disk m ^ 2 + normGradL2Disk m ^ 2 ≤ normH2Disk m ^ 2 := by
    have h0 : normH1Disk m ≤ normH2Disk m :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg (normHessL2Disk m)))
    have h := pow_le_pow_left₀ (normH1Disk_nonneg m) h0 2
    unfold normH1Disk at h; rwa [Real.sq_sqrt (by positivity)] at h
  rw [hsq]
  nlinarith [hL2_sq, hG_sq, h12, sq_nonneg (normL2Disk m), sq_nonneg (normGradL2Disk m), sq_nonneg (normH2Disk m)]

/-! ## 3. Theorem 1: `build_disk_elliptic_H2` -/

theorem build_disk_elliptic_H2 {Lz ν μ c0 Tmax T K E0h_dt : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν) (hμ : 0 < μ)
    (hc0 : 0 < c0) (hc0μ : c0 * ν ≤ μ) (hK : highDiskEllipticK Lz hL HL ≤ K)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ →
      normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hE0h_dt_nn : 0 ≤ E0h_dt)
    (hq_sup : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Disk (fun y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t) ≤ E0h_dt) :
    let w := fun t => fluctuation Lz μ t (u t)
    let E0h := zeroRollEnergy Lz ν c0 u T
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfLinf := sSup ((fun t => normLinfPipe Lz (w t)) '' Ioo 0 T)
    let wh_H2 := sSup ((fun t => Real.exp (c0 * ν * t) * normH2Disk (zeroModeHoriz Lz (u t))) '' Icc 0 T)
    EllipticTest DiskSlice K ν (c0 * ν) E0h_dt E0h (E0h * wh_H2) 0 (v_LinfLinf * v_LinfH1) wh_H2 := by
  intro w E0h v_LinfH1 v_LinfLinf wh_H2
  let α := c0 * ν
  have hα : 0 < α := mul_pos hc0 hν
  have hK1 : 1 ≤ K := (highDiskEllipticK_ge_one Lz hL HL).trans hK
  have hK_nn : 0 ≤ K := by linarith
  have hK_stokes : 2 * diskStokesConst Lz hL HL ≤ K := by
    have h1 : 2 * diskStokesConst Lz hL HL ≤ diskStokesH3Const Lz hL HL := by
      unfold diskStokesH3Const; linarith [diskStokesConst_ge_one Lz hL HL]
    exact h1.trans (((le_max_right _ _).trans (le_max_left _ _)).trans hK)
  have hK_13 : 13 ≤ K :=
    (by norm_num : (13 : ℝ) ≤ 300).trans (((le_max_left _ _).trans (le_max_left _ _)).trans hK)
  have hK_Lz : Lz ^ (-(1 / 2 : ℝ)) ≤ K := by
    have h1 : Lz ^ (-(1 / 2 : ℝ)) ≤ Lz ^ (-(1 / 2 : ℝ)) * max 12 (9 * pipeL4Const Lz ^ 2) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hL.le _) (le_trans (by norm_num) (le_max_left _ _))
    exact h1.trans ((le_max_right _ _).trans hK)
  let f : ℝ → ℝ := fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (zeroModeHoriz_normH2_continuousOn_Ico hL hH2_all hH2_cont)).mono (Icc_subset_Ico_right hT.2)
  have hf_bdd : BddAbove (f '' Icc 0 T) := isCompact_Icc.bddAbove_image hf_cont
  have hf_ne : (f '' Icc 0 T).Nonempty := ⟨f 0, 0, ⟨le_rfl, hT.1.le⟩, rfl⟩
  have hwh_nn : 0 ≤ wh_H2 :=
    (mul_nonneg (Real.exp_pos _).le (normH2Disk_nonneg _)).trans (le_csSup hf_bdd ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩)
  have hE0h_nn : 0 ≤ E0h := zeroRollEnergy_nonneg _ _ _ _ _
  have hc1 := fluctuation_normH1_continuousOn (μ := μ) hL hs hT.2
  have h1_bdd : BddAbove ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T) := isCompact_Icc.bddAbove_image hc1
  have hv1_nn : 0 ≤ v_LinfH1 :=
    (normH1Pipe_nonneg _ _).trans (le_csSup h1_bdd ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩)
  obtain ⟨hinf_bd, _, _⟩ := high_agmon_sup (μ := μ) hL hs hT hH2_all hH2_cont
  have hinf_nn : 0 ≤ v_LinfLinf := by
    obtain ⟨t0, ht0⟩ := nonempty_Ioo.mpr hT.1
    exact ENNReal.toReal_nonneg.trans (hinf_bd t0 ht0)
  rcases hwh_nn.eq_or_lt with hwh_zero | hwh_pos
  · refine ⟨0, 0, 0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · rw [← hwh_zero, mul_zero, norm_zero, mul_zero]
    · rw [norm_zero]; exact mul_nonneg hK_nn hE0h_dt_nn
    · rw [norm_zero]; exact mul_nonneg hK_nn hE0h_nn
    · rw [norm_zero]; exact mul_nonneg hK_nn (mul_nonneg hE0h_nn hwh_nn)
    · rw [norm_zero, mul_zero]
    · rw [norm_zero]; exact mul_nonneg hK_nn (mul_nonneg hinf_nn hv1_nn)
  · have hex_t : ∃ t ∈ Ioo (0 : ℝ) T, wh_H2 / 2 < f t := by
      have hlt : wh_H2 / 2 < sSup (f '' Icc 0 T) := by change wh_H2 / 2 < wh_H2; linarith
      obtain ⟨_, ⟨t0, ht0, rfl⟩, hft0⟩ := exists_lt_of_lt_csSup hf_ne hlt
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hf_cont t0 ht0)
        (f t0 - wh_H2 / 2) (sub_pos.mpr hft0)
      by_cases ht0_0 : t0 = 0
      · rw [ht0_0] at hclose hft0
        refine ⟨min (T / 2) (δ / 2), ⟨lt_min (half_pos hT.1) (half_pos hδ),
          (min_le_left _ _).trans_lt (half_lt_self hT.1)⟩, ?_⟩
        have hm : min (T / 2) (δ / 2) ∈ Icc 0 T :=
          ⟨le_min (half_pos hT.1).le (half_pos hδ).le, (min_le_left _ _).trans (half_lt_self hT.1).le⟩
        have hd : dist (min (T / 2) (δ / 2)) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hT.1) (half_pos hδ))]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ)
        have hc := hclose hm hd
        rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).1]
      · by_cases ht0_T : t0 = T
        · rw [ht0_T] at hclose hft0
          refine ⟨max (T / 2) (T - δ / 2), ⟨(half_pos hT.1).trans_le (le_max_left _ _),
            max_lt (half_lt_self hT.1) (by linarith)⟩, ?_⟩
          have hm : max (T / 2) (T - δ / 2) ∈ Icc 0 T :=
            ⟨(half_pos hT.1).le.trans (le_max_left _ _), (max_lt (half_lt_self hT.1) (by linarith)).le⟩
          have hd : dist (max (T / 2) (T - δ / 2)) T < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (max_lt (half_lt_self hT.1) (by linarith)))]
            linarith [le_max_right (T / 2) (T - δ / 2)]
          have hc := hclose hm hd
          rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).1]
        · exact ⟨t0, ⟨lt_of_le_of_ne ht0.1 (Ne.symm ht0_0), lt_of_le_of_ne ht0.2 ht0_T⟩, hft0⟩
    obtain ⟨t, ht, hft⟩ := hex_t
    have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    obtain ⟨hm_j, _, hw_j⟩ := disk_mean_smooth hL hs
    let m : Space2 → Space2 := zeroModeHoriz Lz (u t)
    let h_flow : ℝ → Space2 → Space2 := fun s y => Real.exp (α * s) • zeroModeHoriz Lz (u s) y
    let W : Space2 → Space2 := h_flow t
    have hexp_j : ContDiff ℝ ∞ (fun q : ℝ × Space2 => Real.exp (α * q.1)) := by fun_prop
    have hW_j : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => h_flow q.1 q.2) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      hexp_j.contDiffOn.smul hm_j
    have hm_sm : ContDiffOn ℝ ∞ m ClosedDisk :=
      hm_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hm_wall : ∀ y : Space2, radSq2 y = 1 → m y = 0 := fun y hy => (hw_j t ht' y hy).1
    have hW_sm : ContDiffOn ℝ ∞ W ClosedDisk :=
      hW_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hW_wall : ∀ y : Space2, radSq2 y = 1 → W y = 0 := fun y hy => by
      dsimp only [W, h_flow]; rw [(hw_j t ht' y hy).1, smul_zero]
    have hW_div_all : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ y ∈ Disk, div2R (h_flow s) y = 0 :=
      fun s hs' => (mean_disk_slices (α := α) hL hs hs').1
    have hW_wall_all : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ y : Space2, radSq2 y = 1 → h_flow s y = 0 :=
      fun s hs' y hy => by dsimp only [h_flow]; rw [(hw_j s hs' y hy).1, smul_zero]
    obtain ⟨q_fn, hq_sm, hq_eq, _, _⟩ := disk_div_time (h := h_flow) hW_j hW_div_all hW_wall_all ht'
    obtain ⟨p_fn, hp_sm, heq_slice⟩ := (mean_disk_slices (α := α) hL hs ht').2
    let n : Space3 → Space3 := nonZeroAxialR Lz (u t)
    have hn_sm : ContDiffOn ℝ ∞ n closedPipe :=
      (hs.2.2.2.2.2.2.1.1.sub (mean_closed_smooth hL.le hs.2.2.2.2.2.2.1.1)).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht', hx⟩
    have hn_per : IsAxialPeriodic Lz n := fun x => by
      dsimp only [n, nonZeroAxialR]; rw [(hs.2.2.2.2.2.1 t ht'.1 ht'.2).2.1 x]; rfl
    have hn_wall : ∀ x : Space3, radSq3 x = 1 → n x = 0 := fun x hx => by
      have hz (z : ℝ) : u t (mkSpace3 (x 0) (x 1) z) = 0 := (hs.2.2.2.2.2.1 t ht'.1 ht'.2).2.2.2.2 _ hx
      simp [n, nonZeroAxialR, axialMeanR, (hs.2.2.2.2.2.1 t ht'.1 ht'.2).2.2.2.2 x hx, hz]
    have hadv_n_mem : MemLp (advect3R n n) 2 (pipeMeasure Lz) :=
      (advect_L2_sq_le_H1_H2 hL hn_sm (fun x _ => hn_per x) hn_wall hn_sm (fun x _ => hn_per x)).1
    have hsrc_mem : MemLp (fun y => -(Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y)) 2 diskMeasure := by
      let Dn3 (i : Fin 3) (x : Space3) : Space3 := fderivWithin ℝ n closedPipe x (basis3 i)
      have hDn3_sm (i : Fin 3) : ContDiffOn ℝ ∞ (Dn3 i) closedPipe :=
        (hn_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      let adv_cl : Space3 → Space3 := fun x => ∑ i : Fin 3, n x i • Dn3 i x
      have hadv_cl_sm : ContDiffOn ℝ ∞ adv_cl closedPipe :=
        ContDiffOn.sum fun i _ =>
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hn_sm).smul (hDn3_sm i)
      have hm_cl : ContDiffOn ℝ ∞ (zeroModeHoriz Lz adv_cl) ClosedDisk := by
        have hconst : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => adv_cl p.2) (closedTube 1) :=
          hadv_cl_sm.comp contDiffOn_snd fun _ hp => hp.2
        have hm1 := (mean_closed_smooth (u := fun _ => adv_cl) hL.le hconst).comp
          (contDiffOn_const (c := (1 / 2 : ℝ)).prodMk contDiffOn_id) fun _ hx => ⟨⟨by norm_num, by norm_num⟩, hx⟩
        let horiz : Space3 →L[ℝ] Space2 :=
          ({ toFun := fun v => mkSpace2 (v 0) (v 1)
             map_add' := fun a b => by ext i; fin_cases i <;> simp [mkSpace2]
             map_smul' := fun r a => by ext i; fin_cases i <;> simp [mkSpace2] } : Space3 →ₗ[ℝ] Space2).toContinuousLinearMap
        exact (horiz.contDiff.comp_contDiffOn hm1).comp embedDisk.contDiff.contDiffOn fun _ hy => hy
      have hm_z : MemLp (zeroModeHoriz Lz (advect3R n n)) 2 diskMeasure := by
        refine (disk_memLp_two hm_cl.continuousOn).ae_eq ?_
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
        have hi : axialMeanR Lz adv_cl (embedDisk y) = axialMeanR Lz (advect3R n n) (embedDisk y) := by
          unfold axialMeanR; congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun z _ => Finset.sum_congr rfl fun i _ => ?_
          congr 1; unfold Dn3 partial3
          have hmem : mkSpace3 ((embedDisk y) 0) ((embedDisk y) 1) z ∈ PipeOpen := by
            change y 0 ^ 2 + y 1 ^ 2 < 1; exact hy
          rw [fderivWithin_of_mem_nhds (mem_of_superset (pipeOpen_isOpen.mem_nhds hmem) open_sub_closed)]
        unfold zeroModeHoriz
        change mkSpace2 (axialMeanR Lz adv_cl (embedDisk y) 0) (axialMeanR Lz adv_cl (embedDisk y) 1) =
          mkSpace2 (axialMeanR Lz (advect3R n n) (embedDisk y) 0) (axialMeanR Lz (advect3R n n) (embedDisk y) 1)
        rw [hi]
      exact (hm_z.const_smul (Real.exp (α * t))).neg
    let dt_el : DiskSlice := (disk_memLp_two hq_sm.continuousOn).toLp q_fn
    let v_el : DiskSlice := (disk_memLp_two hW_sm.continuousOn).toLp W
    let adv_el : DiskSlice := (disk_transport_mem hm_sm hW_sm).toLp (fun y => ∑ i : Fin 2, m y i • partial2 i W y)
    let h_el : DiskSlice := hsrc_mem.toLp (fun y => -(Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y))
    let uL2 : DiskSlice := (disk_memLp_two (negLap2RVecClosed_smooth hW_sm).continuousOn).toLp (negLap2RVecClosed W)
    let gpL2 : DiskSlice := (disk_memLp_two (grad2RClosed_contDiffOn hp_sm).continuousOn).toLp (grad2RClosed p_fn)
    let S_el : DiskSlice := ν • uL2 + gpL2
    have hS_eq : S_el = -dt_el + α • v_el - adv_el + (2 : ℝ) • (0 : DiskSlice) + h_el := by
      rw [smul_zero, add_zero]
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (ν • uL2) gpL2, Lp.coeFn_smul ν uL2,
        Lp.coeFn_add (-dt_el + α • v_el - adv_el) h_el, Lp.coeFn_sub (-dt_el + α • v_el) adv_el,
        Lp.coeFn_add (-dt_el) (α • v_el), Lp.coeFn_neg dt_el, Lp.coeFn_smul α v_el,
        (disk_memLp_two (negLap2RVecClosed_smooth hW_sm).continuousOn).coeFn_toLp,
        (disk_memLp_two (grad2RClosed_contDiffOn hp_sm).continuousOn).coeFn_toLp,
        (disk_memLp_two hq_sm.continuousOn).coeFn_toLp,
        (disk_memLp_two hW_sm.continuousOn).coeFn_toLp,
        (disk_transport_mem hm_sm hW_sm).coeFn_toLp, hsrc_mem.coeFn_toLp,
        ae_restrict_mem disk_isOpen.measurableSet] with y
          h1 h2 h3 h4 h5 h6 h7 hu' hgp' hq' hv' hadv' hh' hy
      simp only [S_el, uL2, gpL2, dt_el, v_el, adv_el, h_el, h1, h2, h3, h4, h5, h6, h7,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, hu', hgp', hq', hv', hadv', hh',
        negLap2RVecClosed_eq hW_sm hy, grad2RClosed_eq hy, hq_eq y hy]
      have hsum : deriv (fun s => h_flow s y) t + ν • (-lap2RVec W y) - α • W y + grad2R p_fn y =
          -(Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y) -
            ∑ i : Fin 2, m y i • partial2 i W y := by
        rw [(heq_slice y hy).1]; abel
      calc ν • (-lap2RVec W y) + grad2R p_fn y
          = (deriv (fun s => h_flow s y) t + ν • (-lap2RVec W y) - α • W y + grad2R p_fn y) +
              (-deriv (fun s => h_flow s y) t + α • W y) := by abel
        _ = (-(Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y) -
              ∑ i : Fin 2, m y i • partial2 i W y) +
              (-deriv (fun s => h_flow s y) t + α • W y) := by rw [hsum]
        _ = _ := by abel
    have hS_bd : ν * wh_H2 ≤ K * ‖S_el‖ := by
      have hdiv_nl : ∀ y ∈ Disk, div2R (negLap2RVecClosed W) y = 0 := fun y hy => by
        have hi (i : Fin 2) : partial2 i (fun z => negLap2RVecClosed W z i) y =
            -partial2 i (fun z => lap2RVec W z i) y := by
          have he : (fun z => negLap2RVecClosed W z i) =ᶠ[𝓝 y] fun z => -(lap2RVec W z i) := by
            filter_upwards [disk_isOpen.mem_nhds hy] with z hz
            rw [negLap2RVecClosed_eq hW_sm hz]; rfl
          unfold partial2; rw [he.fderiv_eq, fderiv_fun_neg]; rfl
        unfold div2R; simp_rw [hi, Finset.sum_neg_distrib]
        exact neg_eq_zero.mpr (disk_div_neg_lap hW_sm (hW_div_all t ht') hy)
      have horth : inner ℝ (diskLeray uL2) gpL2 = 0 :=
        diskLeray_orth_grad (negLap2RVecClosed_smooth hW_sm) hdiv_nl hp_sm
      have hν_leray : ν * ‖diskLeray uL2‖ ≤ ‖S_el‖ := by
        have hin : inner ℝ S_el (diskLeray uL2) = ν * ‖diskLeray uL2‖ ^ 2 := by
          dsimp only [S_el]
          rw [inner_add_left, real_inner_smul_left, diskLeray_inner_self, real_inner_comm, horth, add_zero]
        have hcs : ν * ‖diskLeray uL2‖ ^ 2 ≤ ‖S_el‖ * ‖diskLeray uL2‖ := by
          rw [← hin]; exact real_inner_le_norm S_el (diskLeray uL2)
        rcases (norm_nonneg (diskLeray uL2)).eq_or_lt with h0 | hpos
        · rw [← h0, mul_zero]; exact norm_nonneg _
        · exact le_of_mul_le_mul_right (by linarith [sq ‖diskLeray uL2‖]) hpos
      have hstokes := disk_stokes_H2_le hL HL hW_sm (hW_div_all t ht') hW_wall
      have hW_H2_eq : normH2Disk W = f t := (disk_weight_norms hm_sm (Real.exp_pos _).le).2.2
      calc ν * wh_H2 ≤ ν * (2 * f t) := mul_le_mul_of_nonneg_left (by linarith) hν.le
        _ = 2 * (ν * normH2Disk W) := by rw [hW_H2_eq]; ring
        _ ≤ 2 * (ν * (diskStokesConst Lz hL HL * ‖diskLeray uL2‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstokes hν.le) (by norm_num)
        _ = (2 * diskStokesConst Lz hL HL) * (ν * ‖diskLeray uL2‖) := by ring
        _ ≤ K * ‖S_el‖ := mul_le_mul hK_stokes hν_leray (mul_nonneg hν.le (norm_nonneg _)) hK_nn
    have hdt_bd : ‖dt_el‖ ≤ K * E0h_dt := by
      dsimp only [dt_el]; rw [Lp.norm_toLp]
      have hae : q_fn =ᵐ[diskMeasure] fun y => deriv (fun s => h_flow s y) t := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hq_eq y hy
      change normL2Disk q_fn ≤ _
      rw [normL2Disk_congr_ae hae]
      exact (hq_sup t ht).trans (le_mul_of_one_le_left hE0h_dt_nn hK1)
    have hv_bd : ‖v_el‖ ≤ K * E0h := by
      dsimp only [v_el]; rw [Lp.norm_toLp]
      change normL2Disk W ≤ _
      have h1 : normL2Disk W ≤ normH1Disk W := normL2Disk_le_normH1Disk W
      rw [(disk_weight_norms hm_sm (Real.exp_pos _).le).2.1] at h1
      have h2 := (zeroRollEnergy_properties hL hν hc0.le hs).2.2.1 T hT t (Ioo_subset_Icc_self ht)
      exact (h1.trans h2).trans (le_mul_of_one_le_left hE0h_nn hK1)
    have hadv_bd : ‖adv_el‖ ≤ K * (E0h * wh_H2) := by
      dsimp only [adv_el]; rw [Lp.norm_toLp]
      have h1 := disk_advect_L2_le hm_sm hm_wall hW_sm
      have hm_E0h : normH1Disk m ≤ E0h :=
        (le_mul_of_one_le_left (normH1Disk_nonneg _) (Real.one_le_exp (mul_nonneg hα.le ht.1.le))).trans
          ((zeroRollEnergy_properties hL hν hc0.le hs).2.2.1 T hT t (Ioo_subset_Icc_self ht))
      have hW_wh : normH2Disk W ≤ wh_H2 := by
        rw [(disk_weight_norms hm_sm (Real.exp_pos _).le).2.2]
        exact le_csSup hf_bdd ⟨t, Ioo_subset_Icc_self ht, rfl⟩
      calc normL2Disk (fun y => ∑ i : Fin 2, m y i • partial2 i W y)
          ≤ 13 * normH1Disk m * normH2Disk W := h1
        _ ≤ 13 * E0h * wh_H2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_E0h (by norm_num)) hW_wh (normH2Disk_nonneg _) (by positivity)
        _ = 13 * (E0h * wh_H2) := by ring
        _ ≤ K * (E0h * wh_H2) := mul_le_mul_of_nonneg_right hK_13 (mul_nonneg hE0h_nn hwh_nn)
    have hh_bd : ‖h_el‖ ≤ K * (v_LinfLinf * v_LinfH1) := by
      dsimp only [h_el]; rw [Lp.norm_toLp]
      change normL2Disk (fun y => -(Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y)) ≤ _
      have hneg : normL2Disk (fun y => -(Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y)) =
          Real.exp (α * t) * normL2Disk (zeroModeHoriz Lz (advect3R n n)) := by
        have h1 : normL2Disk (fun y => -(Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y)) =
            normL2Disk (fun y => Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y) := by
          unfold normL2Disk normLpDisk; change (eLpNorm (-_) 2 diskMeasure).toReal = _; rw [eLpNorm_neg]
        rw [h1, disk_norm_smul (Real.exp_pos _).le]
      rw [hneg]
      have hzero_n (x : Space3) (hx : x ∈ PipeOpen) :
          ∫ z in Ioo (0 : ℝ) Lz, n (mkSpace3 (x 0) (x 1) z) = 0 := by
        have hi : IntegrableOn (fun z => u t (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) :=
          axial_integrable Lz hx (hs.2.2.2.2.2.1 t ht'.1 ht'.2).1.continuousOn
        have he (z : ℝ) : axialMeanR Lz (u t) (mkSpace3 (x 0) (x 1) z) = axialMeanR Lz (u t) x := rfl
        dsimp only [n, nonZeroAxialR]; simp_rw [he]
        rw [integral_sub hi (integrableOn_const (by simp)), setIntegral_const,
          Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
        unfold axialMeanR; rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_self]
      have hinf_n := (pipe_Linf_sq_le_grad_H2 hL hn_sm hn_per hn_wall hzero_n).1
      obtain ⟨hD, hDe, _⟩ := derivativeField_norms hL hn_sm (fun x _ => hn_per x)
      have hprod := product_bound (p := ∞) (q := 2) (F := hadv_n_mem.toLp (advect3R n n)) hinf_n hD
        (by filter_upwards [hadv_n_mem.coeFn_toLp] with x hx; rw [hx])
      rw [Lp.norm_toLp _ hadv_n_mem] at hprod
      change normL2Pipe Lz (advect3R n n) ≤ normLinfPipe Lz n * normL2Pipe Lz (derivativeField n) at hprod
      rw [hDe] at hprod
      have hvel : normLinfPipe Lz n ≤ v_LinfLinf := by
        have he := Real.one_le_exp (mul_nonneg hμ.le ht.1.le)
        have hwt := hinf_bd t ht
        change (eLpNorm (Real.exp (μ * t) • n) ⊤ (pipeMeasure Lz)).toReal ≤ v_LinfLinf at hwt
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
          ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hwt
        exact (le_mul_of_one_le_left ENNReal.toReal_nonneg he).trans hwt
      have hu1 := (hs.2.1 t ht'.1.le ht'.2).1.1
      have hn1 : InH1Pipe Lz n :=
        ⟨(nonZeroAxialR_memLp_and_norm_le hL hu1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu1 i⟩⟩
      have hgrad : Real.exp (α * t) * normGradL2Pipe Lz n ≤ v_LinfH1 := by
        have h1 : Real.exp (α * t) * normGradL2Pipe Lz n ≤ normGradL2Pipe Lz (w t) := by
          change Real.exp (α * t) * normGradL2Pipe Lz n ≤ normGradL2Pipe Lz (fun x => Real.exp (μ * t) • n x)
          rw [normGradL2Pipe_smul hL _ hn1, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hc0μ ht.1.le)) (Real.sqrt_nonneg _)
        exact (h1.trans (normGradL2Pipe_le_normH1Pipe _)).trans
          (le_csSup h1_bdd ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
      calc Real.exp (α * t) * normL2Disk (zeroModeHoriz Lz (advect3R n n))
          ≤ Real.exp (α * t) * (K * (normLinfPipe Lz n * normGradL2Pipe Lz n)) :=
            mul_le_mul_of_nonneg_left ((disk_norm_axialMeanR_le hL hadv_n_mem).1.trans
              (mul_le_mul hK_Lz hprod ENNReal.toReal_nonneg hK_nn)) (Real.exp_pos _).le
        _ = K * (normLinfPipe Lz n * (Real.exp (α * t) * normGradL2Pipe Lz n)) := by ring
        _ ≤ K * (v_LinfLinf * v_LinfH1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hvel hgrad
              (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hinf_nn) hK_nn
    exact ⟨dt_el, v_el, adv_el, 0, h_el, S_el, hS_eq, hS_bd, hdt_bd, hv_bd, hadv_bd,
      by rw [norm_zero, mul_zero], hh_bd⟩

/-! ## 4. Theorem 2: `build_disk_elliptic_H3` -/

set_option maxHeartbeats 600000 in
theorem build_disk_elliptic_H3 {Lz ν μ c0 Tmax T K E0h_dt : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν) (hμ : 0 < μ)
    (hc0 : 0 < c0) (hc0μ : c0 * ν ≤ μ) (hK : highDiskEllipticK Lz hL HL ≤ K)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ →
      normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo 0 T))
    (hE0h_dt_nn : 0 ≤ E0h_dt)
    (hq_grad_mem : MemLp (fun t => normGradL2Disk (fun y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hq_grad_bd : timeL2 T (fun t => normGradL2Disk (fun y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t)) ≤ ν ^ (-(1 / 2 : ℝ)) * E0h_dt) :
    let w := fun t => fluctuation Lz μ t (u t)
    let E0h := zeroRollEnergy Lz ν c0 u T
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfH2 := sSup ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfLinf := sSup ((fun t => normLinfPipe Lz (w t)) '' Ioo 0 T)
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let wh_H2 := sSup ((fun t => Real.exp (c0 * ν * t) * normH2Disk (zeroModeHoriz Lz (u t))) '' Icc 0 T)
    let wh_H3 := timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t)))
    let dv_LinfL4 := v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ)
    let dv_L2L4 := gradv_L2L2 ^ (1 / 4 : ℝ) * v_L2H2 ^ (3 / 4 : ℝ)
    MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t))) 2 (volume.restrict (Ioo 0 T)) ∧
    EllipticTest DiskFirst K ν (c0 * ν) (ν ^ (-(1 / 2 : ℝ)) * E0h_dt) (ν ^ (-(1 / 2 : ℝ)) * E0h)
      (ν ^ (-(1 / 2 : ℝ)) * E0h * wh_H2) 0 (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) wh_H3 := by
  intro w E0h v_LinfH1 v_LinfH2 v_LinfLinf gradv_L2L2 v_L2H2 wh_H2 wh_H3 dv_LinfL4 dv_L2L4
  have _ := hE0h_dt_nn
  let α := c0 * ν
  have hα : 0 < α := mul_pos hc0 hν
  have hK1 : 1 ≤ K := (highDiskEllipticK_ge_one Lz hL HL).trans hK
  have hK_300 : 300 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK_sqrt2 : Real.sqrt 2 ≤ K :=
    (show Real.sqrt 2 ≤ 300 by apply le_of_sq_le_sq _ (by norm_num); rw [Real.sq_sqrt (by norm_num)]; norm_num).trans hK_300
  have hK_stokesH3 : diskStokesH3Const Lz hL HL ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK_src : Lz ^ (-(1 / 2 : ℝ)) * max 12 (9 * pipeL4Const Lz ^ 2) ≤ K := (le_max_right _ _).trans hK
  have hLam : 1 ≤ lambda1Disk := by linarith [HL.lambda1_disk_gt]
  let U := Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk
  have htu : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  obtain ⟨hm_j, _, hw_j⟩ := disk_mean_smooth hL hs
  have hexp_j : ContDiff ℝ ∞ (fun q : ℝ × Space2 => Real.exp (α * q.1)) := by fun_prop
  let W_fn : ℝ × Space2 → Space2 := fun q => Real.exp (α * q.1) • zeroModeHoriz Lz (u q.1) q.2
  have hW_j : ContDiffOn ℝ ∞ W_fn U := hexp_j.contDiffOn.smul hm_j
  let dt_fn : ℝ × Space2 → Space2 := fun q => fderivWithin ℝ W_fn U q (1, 0)
  have hdt_j : ContDiffOn ℝ ∞ dt_fn U := (hW_j.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  let adv_fn : ℝ × Space2 → Space2 := fun q =>
    ∑ i : Fin 2, zeroModeHoriz Lz (u q.1) q.2 i • fderivWithin ℝ W_fn U q (0, basis2 i)
  have hadv_j : ContDiffOn ℝ ∞ adv_fn U :=
    ContDiffOn.sum fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm_j).smul
        ((hW_j.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const)
  obtain ⟨h_fn, _, hh_j, _, hmatch, hh_mem, hh_bd, _, _⟩ :=
    fluct_source_H1_bounds hL hν hμ hc0 hc0μ hs hT hH2_all hH2_cont hH3_int
  let S_fn : ℝ × Space2 → Space2 := fun q => -dt_fn q + α • W_fn q - adv_fn q + h_fn q
  have hS_j : ContDiffOn ℝ ∞ S_fn U := ((hdt_j.neg.add (hW_j.const_smul α)).sub hadv_j).add hh_j
  have hW_div_all : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ y ∈ Disk, div2R (fun z => W_fn (s, z)) y = 0 :=
    fun s hs' => (mean_disk_slices (α := α) hL hs hs').1
  have hW_wall_all : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ y : Space2, radSq2 y = 1 → W_fn (s, y) = 0 :=
    fun s hs' y hy => by dsimp only [W_fn]; rw [(hw_j s hs' y hy).1, smul_zero]
  have hdt_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (y : Space2) (hy : y ∈ ClosedDisk) :
      dt_fn (t, y) = deriv (fun s => W_fn (s, y)) t := by
    have hpath : ∀ᶠ s in 𝓝 t, (s, y) ∈ U := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using ⟨hs', hy⟩
    have hline : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt
    exact ((hW_j.differentiableOn (by simp) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt.comp_hasDerivAt t hline hpath).deriv.symm
  have hdt_wall (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (y : Space2) (hy : radSq2 y = 1) :
      dt_fn (t, y) = 0 := by
    rw [hdt_eq t ht y hy.le]
    have hev : (fun s => W_fn (s, y)) =ᶠ[𝓝 t] fun _ => (0 : Space2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using hW_wall_all s hs' y hy
    rw [hev.deriv_eq, deriv_const]
  have hadv_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (y : Space2) (hy : y ∈ Disk) :
      adv_fn (t, y) = ∑ i : Fin 2, zeroModeHoriz Lz (u t) y i • partial2 i (fun z => W_fn (t, z)) y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hnb : U ∈ 𝓝 (t, y) :=
      mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨ht, hy⟩)
        (Set.prod_mono Subset.rfl disk_sub_closed)
    rw [fderivWithin_of_mem_nhds hnb]
    have hd := ((hW_j.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    exact (congrArg (fun L : Space2 →L[ℝ] Space2 => L (basis2 i)) hcomp.fderiv).symm
  -- 1. `MemLp` and bound for `dt_fn`
  have hdt_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH1Disk (fun y => dt_fn (t, y)) ≤
        Real.sqrt 2 * normGradL2Disk (fun y => deriv (fun s => W_fn (s, y)) t) := by
    have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hdt_t : ContDiffOn ℝ ∞ (fun y => dt_fn (t, y)) ClosedDisk :=
      hdt_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hpoin := (le_mul_of_one_le_left (sq_nonneg _) hLam).trans (disk_poincare_vec hdt_t (hdt_wall t ht'))
    have h1 : normH1Disk (fun y => dt_fn (t, y)) ≤ Real.sqrt 2 * normGradL2Disk (fun y => dt_fn (t, y)) := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (normGradL2Disk_nonneg _))
      unfold normH1Disk; rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hae : (fun y => dt_fn (t, y)) =ᵐ[diskMeasure] fun y => deriv (fun s => W_fn (s, y)) t := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hdt_eq t ht' y (disk_sub_closed hy)
    rwa [normGradL2Disk_congr_ae hae] at h1
  have hdt_mem : MemLp (fun t => normH1Disk (fun y => dt_fn (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (hq_grad_mem.const_mul (Real.sqrt 2)).mono'
      ((disk_normH1_continuousOn hT dt_fn hdt_j).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normH1Disk_nonneg _)]
    exact hdt_slice t ht
  have hdt_bd : timeL2 T (fun t => normH1Disk (fun y => dt_fn (t, y))) ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0h_dt) := by
    have h1 := timeL2_mono_on hdt_mem.aestronglyMeasurable (hq_grad_mem.const_mul (Real.sqrt 2))
      fun t ht => ⟨normH1Disk_nonneg _, hdt_slice t ht⟩
    rw [timeL2_const_mul (Real.sqrt_nonneg _)] at h1
    exact h1.trans (mul_le_mul hK_sqrt2 hq_grad_bd ENNReal.toReal_nonneg (by linarith))
  -- 2. `MemLp` and bound for `W_fn`
  have hB_mem : MemLp (fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    disk_B_mem hT (zeroMode_H2_continuousOn hL hs).1 (zeroMode_H2_sq_integrable hL hc0.le hν hs hT).1
  have hB_bd : timeL2 T (fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) ≤ ν ^ (-(1 / 2 : ℝ)) * E0h :=
    disk_rollEnergy_L2_le hν
  have hW_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH1Disk (fun y => W_fn (t, y)) ≤ Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t)) := by
    have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
      hm_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩
    have h1 : normH1Disk (fun y => Real.exp (α * t) • zeroModeHoriz Lz (u t) y) ≤
        normH2Disk (fun y => Real.exp (α * t) • zeroModeHoriz Lz (u t) y) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    exact h1.trans_eq (disk_weight_norms hm_t (Real.exp_pos _).le).2.2
  have hW_mem : MemLp (fun t => normH1Disk (fun y => W_fn (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine hB_mem.mono' ((disk_normH1_continuousOn hT W_fn hW_j).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normH1Disk_nonneg _)]
    exact hW_slice t ht
  have hW_bd : timeL2 T (fun t => normH1Disk (fun y => W_fn (t, y))) ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0h) :=
    (timeL2_mono_on hW_mem.aestronglyMeasurable hB_mem fun t ht => ⟨normH1Disk_nonneg _, hW_slice t ht⟩).trans
      (hB_bd.trans (le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hν.le _) (zeroRollEnergy_nonneg _ _ _ _ _)) hK1))
  -- 3. `MemLp` and bound for `adv_fn`
  have hf_cont : ContinuousOn (fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (zeroModeHoriz_normH2_continuousOn_Ico hL hH2_all hH2_cont)).mono (Icc_subset_Ico_right hT.2)
  have hf_bdd : BddAbove ((fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image hf_cont
  have hwh_nn : 0 ≤ wh_H2 :=
    (mul_nonneg (Real.exp_pos _).le (normH2Disk_nonneg _)).trans (le_csSup hf_bdd ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩)
  have hadv_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH1Disk (fun y => adv_fn (t, y)) ≤
        300 * wh_H2 * (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) := by
    have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
      hm_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hW_t : ContDiffOn ℝ ∞ (fun y => W_fn (t, y)) ClosedDisk :=
      hW_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hae : (fun y => adv_fn (t, y)) =ᵐ[diskMeasure]
        fun y => ∑ i : Fin 2, zeroModeHoriz Lz (u t) y i • partial2 i (fun z => W_fn (t, z)) y := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hadv_eq t ht' y hy
    rw [normH1Disk_congr_ae hae]
    have h1 := disk_advect_H1_le hm_t hW_t
    dsimp only [W_fn] at h1
    rw [(disk_weight_norms hm_t (Real.exp_pos _).le).2.2] at h1
    have hm_le : normH2Disk (zeroModeHoriz Lz (u t)) ≤ wh_H2 :=
      (le_mul_of_one_le_left (normH2Disk_nonneg _) (Real.one_le_exp (mul_nonneg hα.le ht.1.le))).trans
        (le_csSup hf_bdd ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by norm_num))
      (mul_nonneg (Real.exp_pos _).le (normH2Disk_nonneg _)))
  have hadv_mem : MemLp (fun t => normH1Disk (fun y => adv_fn (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (hB_mem.const_mul (300 * wh_H2)).mono'
      ((disk_normH1_continuousOn hT adv_fn hadv_j).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normH1Disk_nonneg _)]
    exact hadv_slice t ht
  have hadv_bd : timeL2 T (fun t => normH1Disk (fun y => adv_fn (t, y))) ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0h * wh_H2) := by
    have h1 := timeL2_mono_on hadv_mem.aestronglyMeasurable (hB_mem.const_mul (300 * wh_H2))
      fun t ht => ⟨normH1Disk_nonneg _, hadv_slice t ht⟩
    rw [timeL2_const_mul (mul_nonneg (by norm_num) hwh_nn)] at h1
    calc timeL2 T (fun t => normH1Disk (fun y => adv_fn (t, y)))
        ≤ 300 * wh_H2 * timeL2 T (fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) := h1
      _ ≤ 300 * wh_H2 * (ν ^ (-(1 / 2 : ℝ)) * E0h) := mul_le_mul_of_nonneg_left hB_bd (by positivity)
      _ = 300 * (ν ^ (-(1 / 2 : ℝ)) * E0h * wh_H2) := by ring
      _ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0h * wh_H2) :=
          mul_le_mul_of_nonneg_right hK_300 (mul_nonneg (mul_nonneg (Real.rpow_nonneg hν.le _) (zeroRollEnergy_nonneg _ _ _ _ _)) hwh_nn)
  -- 4. Build the five `DiskFirst` elements
  obtain ⟨dt_el, hdt_norm, hdt_ae⟩ := mkDiskFirst hT dt_fn hdt_j hdt_mem
  obtain ⟨v_el, hv_norm, hv_ae⟩ := mkDiskFirst hT W_fn hW_j hW_mem
  obtain ⟨adv_el, hadv_norm, hadv_ae⟩ := mkDiskFirst hT adv_fn hadv_j hadv_mem
  obtain ⟨h_el, hh_norm, hh_ae⟩ := mkDiskFirst hT h_fn hh_j hh_mem
  have hS_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH1Disk (fun y => S_fn (t, y)) ≤
        normH1Disk (fun y => dt_fn (t, y)) + α * normH1Disk (fun y => W_fn (t, y)) +
        normH1Disk (fun y => adv_fn (t, y)) + normH1Disk (fun y => h_fn (t, y)) := by
    have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hmk (G : ℝ × Space2 → Space2) (hG : ContDiffOn ℝ ∞ G U) : ContDiffOn ℝ ∞ (fun y => G (t, y)) ClosedDisk :=
      hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have h1 := disk_H1_add_le (((hmk dt_fn hdt_j).neg.add ((hmk W_fn hW_j).const_smul α)).sub (hmk adv_fn hadv_j)) (hmk h_fn hh_j)
    have h2 := disk_H1_sub_le ((hmk dt_fn hdt_j).neg.add ((hmk W_fn hW_j).const_smul α)) (hmk adv_fn hadv_j)
    have h3 := disk_H1_add_le (hmk dt_fn hdt_j).neg ((hmk W_fn hW_j).const_smul α)
    rw [disk_H1_neg (hmk dt_fn hdt_j), (disk_weight_norms (hmk W_fn hW_j) hα.le).2.1] at h3
    dsimp only [S_fn]; linarith
  have hS_mem : MemLp (fun t => normH1Disk (fun y => S_fn (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hMaj := ((hdt_mem.add (hW_mem.const_mul α)).add hadv_mem).add hh_mem
    refine hMaj.mono' ((disk_normH1_continuousOn hT S_fn hS_j).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normH1Disk_nonneg _)]
    exact hS_slice t ht
  obtain ⟨S_el, hS_norm, hS_ae⟩ := mkDiskFirst hT S_fn hS_j hS_mem
  have hS_eq : S_el = -dt_el + α • v_el - adv_el + (2 : ℝ) • (0 : DiskFirst) + h_el := by
    rw [smul_zero, add_zero]
    ext k
    filter_upwards [hS_ae, hdt_ae, hv_ae, hadv_ae, hh_ae,
      Lp.coeFn_add (-dt_el k + α • v_el k - adv_el k) (h_el k),
      Lp.coeFn_sub (-dt_el k + α • v_el k) (adv_el k),
      Lp.coeFn_add (-dt_el k) (α • v_el k),
      Lp.coeFn_neg (dt_el k), Lp.coeFn_smul α (v_el k)] with p hSp hdtp hvp hadvp hhp h1 h2 h3 h4 h5
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply]
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, Pi.neg_apply, h5, Pi.smul_apply]
    split_ifs at hSp hdtp hvp hadvp hhp with hp
    · have ht' : p.1 ∈ Ioo (0 : ℝ) Tmax := ⟨hp.1.1, hp.1.2.trans hT.2⟩
      have hopen := disk_isOpen.mem_nhds hp.2
      have hd_sl (G : ℝ × Space2 → Space2) (hG : ContDiffOn ℝ ∞ G U) :
          DifferentiableAt ℝ (fun y => G (p.1, y)) p.2 :=
        (((hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩).mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
      have hpart_S (i : Fin 2) : partial2 i (fun y => S_fn (p.1, y)) p.2 =
          -partial2 i (fun y => dt_fn (p.1, y)) p.2 + α • partial2 i (fun y => W_fn (p.1, y)) p.2 -
          partial2 i (fun y => adv_fn (p.1, y)) p.2 + partial2 i (fun y => h_fn (p.1, y)) p.2 := by
        have hfd := ((((hd_sl dt_fn hdt_j).hasFDerivAt.neg).add ((hd_sl W_fn hW_j).hasFDerivAt.const_smul α)).sub
          (hd_sl adv_fn hadv_j).hasFDerivAt).add (hd_sl h_fn hh_j).hasFDerivAt
        change fderiv ℝ ((((-fun y => dt_fn (p.1, y)) + α • fun y => W_fn (p.1, y)) -
          fun y => adv_fn (p.1, y)) + fun y => h_fn (p.1, y)) p.2 (basis2 i) = _
        rw [hfd.fderiv]; rfl
      fin_cases k
      · change S_el 0 p = -dt_el 0 p + α • v_el 0 p - adv_el 0 p + h_el 0 p
        rw [hSp.1, hdtp.1, hvp.1, hadvp.1, hhp.1]
      · change S_el 1 p = -dt_el 1 p + α • v_el 1 p - adv_el 1 p + h_el 1 p
        rw [hSp.2.1, hdtp.2.1, hvp.2.1, hadvp.2.1, hhp.2.1, hpart_S 0]
      · change S_el 2 p = -dt_el 2 p + α • v_el 2 p - adv_el 2 p + h_el 2 p
        rw [hSp.2.2, hdtp.2.2, hvp.2.2, hadvp.2.2, hhp.2.2, hpart_S 1]
    · fin_cases k
      · change S_el 0 p = -dt_el 0 p + α • v_el 0 p - adv_el 0 p + h_el 0 p
        rw [hSp.1, hdtp.1, hvp.1, hadvp.1, hhp.1]; simp
      · change S_el 1 p = -dt_el 1 p + α • v_el 1 p - adv_el 1 p + h_el 1 p
        rw [hSp.2.1, hdtp.2.1, hvp.2.1, hadvp.2.1, hhp.2.1]; simp
      · change S_el 2 p = -dt_el 2 p + α • v_el 2 p - adv_el 2 p + h_el 2 p
        rw [hSp.2.2, hdtp.2.2, hvp.2.2, hadvp.2.2, hhp.2.2]; simp
  -- 5. Apply `disk_stokes_H3_le` slicewise to get `MemLp` of `wh_H3` and `ν * wh_H3 ≤ K * ‖S_el‖`
  have hstokes_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      ν * (Real.exp (α * t) * normH3Disk (zeroModeHoriz Lz (u t))) ≤
        diskStokesH3Const Lz hL HL * normH1Disk (fun y => S_fn (t, y)) := by
    have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
      hm_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hW_t : ContDiffOn ℝ ∞ (fun y => W_fn (t, y)) ClosedDisk :=
      hW_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hS_t : ContDiffOn ℝ ∞ (fun y => S_fn (t, y)) ClosedDisk :=
      hS_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    obtain ⟨p_fn, hp_sm, heq_slice⟩ := (mean_disk_slices (α := α) hL hs ht').2
    have heq_t : ∀ y ∈ Disk,
        -(ν • mkSpace2 (lap2R (fun z => W_fn (t, z) 0) y) (lap2R (fun z => W_fn (t, z) 1) y)) + grad2R p_fn y =
          S_fn (t, y) := fun y hy => by
      have hpe := (heq_slice y hy).1
      dsimp only [S_fn]
      rw [hdt_eq t ht' y (disk_sub_closed hy), hadv_eq t ht' y hy, (hmatch t ht' y hy).1]
      change -(ν • lap2RVec (fun z => W_fn (t, z)) y) + grad2R p_fn y = _
      rw [← smul_neg]
      have hsum : deriv (fun s => W_fn (s, y)) t + ν • (-lap2RVec (fun z => W_fn (t, z)) y) - α • W_fn (t, y) + grad2R p_fn y =
          -(Real.exp (α * t) • zeroModeHoriz Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) y) -
            ∑ i : Fin 2, zeroModeHoriz Lz (u t) y i • partial2 i (fun z => W_fn (t, z)) y := by
        rw [hpe]; abel
      calc ν • (-lap2RVec (fun z => W_fn (t, z)) y) + grad2R p_fn y
          = (deriv (fun s => W_fn (s, y)) t + ν • (-lap2RVec (fun z => W_fn (t, z)) y) - α • W_fn (t, y) + grad2R p_fn y) +
              (-deriv (fun s => W_fn (s, y)) t + α • W_fn (t, y)) := by abel
        _ = _ := by rw [hsum]; abel
    have hst := disk_stokes_H3_le hL HL hν hW_t hp_sm hS_t (hW_div_all t ht') (hW_wall_all t ht') heq_t
    dsimp only [W_fn] at hst
    rwa [disk_normH3_smul hm_t (Real.exp_pos _).le] at hst
  have hwh3_cont : ContinuousOn (fun t => Real.exp (α * t) * normH3Disk (zeroModeHoriz Lz (u t))) (Ioo 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (disk_normH3_continuousOn hT (fun t => zeroModeHoriz Lz (u t)) hm_j)
  have hwh3_mem : MemLp (fun t => Real.exp (α * t) * normH3Disk (zeroModeHoriz Lz (u t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (hS_mem.const_mul (diskStokesH3Const Lz hL HL / ν)).mono' (hwh3_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (normH3Disk_nonneg _)),
      div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm _ ν]
    exact hstokes_slice t ht
  have hS_bd : ν * wh_H3 ≤ K * ‖S_el‖ := by
    rw [hS_norm, ← timeL2_const_mul hν.le]
    have h1 := timeL2_mono_on (hwh3_mem.const_mul ν).aestronglyMeasurable
      (hS_mem.const_mul (diskStokesH3Const Lz hL HL))
      fun t ht => ⟨mul_nonneg hν.le (mul_nonneg (Real.exp_pos _).le (normH3Disk_nonneg _)), hstokes_slice t ht⟩
    rw [timeL2_const_mul (diskStokesH3Const_pos Lz hL HL).le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hK_stokesH3 ENNReal.toReal_nonneg)
  have hh_bd' : ‖h_el‖ ≤ K * (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) := by
    rw [hh_norm]
    have hsrc_nn : 0 ≤ v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4 := by
      obtain ⟨hinf_bd, _, _⟩ := high_agmon_sup (μ := μ) hL hs hT hH2_all hH2_cont
      obtain ⟨t0, ht0⟩ := nonempty_Ioo.mpr hT.1
      have hinf_nn : 0 ≤ v_LinfLinf := ENNReal.toReal_nonneg.trans (hinf_bd t0 ht0)
      have hc1 := fluctuation_normH1_continuousOn (μ := μ) hL hs hT.2
      have hc2 : ContinuousOn (fun t => normH2Pipe Lz (w t)) (Icc 0 T) :=
        (high_H2_continuous (μ := μ) hL hs hH2_all hH2_cont).mono fun _ ht => ⟨ht.1, ht.2.trans_lt hT.2⟩
      have hv1_nn : 0 ≤ v_LinfH1 := (normH1Pipe_nonneg _ _).trans (le_csSup (isCompact_Icc.bddAbove_image hc1) ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩)
      have hv2_nn : 0 ≤ v_LinfH2 := (normH2Pipe_nonneg _ _).trans (le_csSup (isCompact_Icc.bddAbove_image hc2) ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩)
      exact add_nonneg (mul_nonneg hinf_nn ENNReal.toReal_nonneg)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hv1_nn _) (Real.rpow_nonneg hv2_nn _))
          (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)))
    exact hh_bd.trans (mul_le_mul_of_nonneg_right hK_src hsrc_nn)
  exact ⟨hwh3_mem, dt_el, v_el, adv_el, 0, h_el, S_el, hS_eq, hS_bd,
    hdt_norm.le.trans hdt_bd, hv_norm.le.trans hW_bd, hadv_norm.le.trans hadv_bd,
    by rw [norm_zero, mul_zero], hh_bd'⟩

/-! ## 5. Theorem 3: `build_streak_rate` -/

theorem build_streak_rate {Lz ν μ c0 Tmax T K E0z2 : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν) (hμ : 0 < μ)
    (hc0 : 0 < c0) (hc0μ : c0 * ν ≤ μ) (hK : highDiskEllipticK Lz hL HL ≤ K)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ →
      normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo 0 T))
    (hE0z2_nn : 0 ≤ E0z2)
    (hZ_sup : ∀ t ∈ Ioo (0 : ℝ) T, Real.exp (c0 * ν * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2)
    (hZ_H3 : timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) ≤ ν ^ (-(1 / 2 : ℝ)) * E0z2)
    (hbt_mem : MemLp (fun t => normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T))) :
    let w := fun t => fluctuation Lz μ t (u t)
    let E0h := zeroRollEnergy Lz ν c0 u T
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfH2 := sSup ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfLinf := sSup ((fun t => normLinfPipe Lz (w t)) '' Ioo 0 T)
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let dv_LinfL4 := v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ)
    let dv_L2L4 := gradv_L2L2 ^ (1 / 4 : ℝ) * v_L2H2 ^ (3 / 4 : ℝ)
    let dtuz := timeL2 T (fun t => normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t))
    StreakRate Lz T u K ν E0h E0z2 (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) dtuz := by
  intro w E0h v_LinfH1 v_LinfH2 v_LinfLinf gradv_L2L2 v_L2H2 dv_LinfL4 dv_L2L4 dtuz
  let α := c0 * ν
  have hα : 0 < α := mul_pos hc0 hν
  have hK_300 : 300 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK_4 : 4 ≤ K := (by norm_num : (4 : ℝ) ≤ 300).trans hK_300
  have hK_sqrt2 : Real.sqrt 2 ≤ K :=
    (show Real.sqrt 2 ≤ 300 by apply le_of_sq_le_sq _ (by norm_num); rw [Real.sq_sqrt (by norm_num)]; norm_num).trans hK_300
  have hK_src : Lz ^ (-(1 / 2 : ℝ)) * max 12 (9 * pipeL4Const Lz ^ 2) ≤ K := (le_max_right _ _).trans hK
  let U := Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk
  have htu : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  obtain ⟨hm_j, hz_j, _⟩ := disk_mean_smooth hL hs
  let a_fn : ℝ × Space2 → ℝ := fun q => fderivWithin ℝ (fun p : ℝ × Space2 => zeroModeAxial Lz (u p.1) p.2) U q (1, 0)
  have ha_j : ContDiffOn ℝ ∞ a_fn U := (hz_j.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  let Dz1 (i : Fin 2) (q : ℝ × Space2) : ℝ :=
    fderivWithin ℝ (fun p : ℝ × Space2 => zeroModeAxial Lz (u p.1) p.2) U q (0, basis2 i)
  have hDz1_j (i : Fin 2) : ContDiffOn ℝ ∞ (Dz1 i) U :=
    (hz_j.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  let d_fn : ℝ × Space2 → ℝ := fun q =>
    fderivWithin ℝ (Dz1 0) U q (0, basis2 0) + fderivWithin ℝ (Dz1 1) U q (0, basis2 1)
  have hd_j : ContDiffOn ℝ ∞ d_fn U :=
    (((hDz1_j 0).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const).add
      (((hDz1_j 1).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const)
  let l_fn : ℝ × Space2 → ℝ := fun q => 2 * (q.2 0 * zeroModeHoriz Lz (u q.1) q.2 0 + q.2 1 * zeroModeHoriz Lz (u q.1) q.2 1)
  have hl_j : ContDiffOn ℝ ∞ l_fn U := by
    have hq0 : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => q.2 0) U :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
    have hq1 : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => q.2 1) U :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
    have hm0 : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => zeroModeHoriz Lz (u q.1) q.2 0) U :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm_j
    have hm1 : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => zeroModeHoriz Lz (u q.1) q.2 1) U :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm_j
    exact contDiffOn_const.mul ((hq0.mul hm0).add (hq1.mul hm1))
  let w_fn : ℝ × Space2 → ℝ := fun q => ∑ i : Fin 2, zeroModeHoriz Lz (u q.1) q.2 i • Dz1 i q
  have hw_j : ContDiffOn ℝ ∞ w_fn U :=
    ContDiffOn.sum fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm_j).smul (hDz1_j i)
  obtain ⟨_, f_fn, _, hf_j, hmatch, _, _, hf_mem, hf_bd⟩ :=
    fluct_source_H1_bounds hL hν hμ hc0 hc0μ hs hT hH2_all hH2_cont hH3_int
  have ha_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (y : Space2) (hy : y ∈ Disk) :
      a_fn (t, y) = deriv (fun s => zeroModeAxial Lz (u s) y) t := by
    have hpath : ∀ᶠ s in 𝓝 t, (s, y) ∈ U := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using ⟨hs', disk_sub_closed hy⟩
    have hline : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt
    exact ((hz_j.differentiableOn (by simp) (t, y) ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt.comp_hasDerivAt t hline hpath).deriv.symm
  have hDz1_eq (i : Fin 2) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (y : Space2) (hy : y ∈ Disk) :
      Dz1 i (t, y) = partial2 i (zeroModeAxial Lz (u t)) y := by
    have hnb : U ∈ 𝓝 (t, y) :=
      mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨ht, hy⟩)
        (Set.prod_mono Subset.rfl disk_sub_closed)
    dsimp only [Dz1]; rw [fderivWithin_of_mem_nhds hnb]
    have hd := ((hz_j.contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hcomp.fderiv).symm
  have hd_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (y : Space2) (hy : y ∈ Disk) :
      d_fn (t, y) = lap2R (zeroModeAxial Lz (u t)) y := by
    have hstep (i : Fin 2) : fderivWithin ℝ (Dz1 i) U (t, y) (0, basis2 i) =
        partial2 i (partial2 i (zeroModeAxial Lz (u t))) y := by
      have hnb : U ∈ 𝓝 (t, y) :=
        mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨ht, hy⟩)
          (Set.prod_mono Subset.rfl disk_sub_closed)
      rw [fderivWithin_of_mem_nhds hnb]
      have hd := (((hDz1_j i).contDiffAt hnb).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hd.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
      have hev : (fun z => Dz1 i (t, z)) =ᶠ[𝓝 y] partial2 i (zeroModeAxial Lz (u t)) := by
        filter_upwards [disk_isOpen.mem_nhds hy] with z hz using hDz1_eq i t ht z hz
      change (fderiv ℝ (Dz1 i) (t, y)) (0, basis2 i) = (fderiv ℝ (partial2 i (zeroModeAxial Lz (u t))) y) (basis2 i)
      rw [← hev.fderiv_eq]
      exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hcomp.fderiv).symm
    dsimp only [d_fn]; unfold lap2R; rw [Fin.sum_univ_two, hstep 0, hstep 1]
  have hw_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (y : Space2) (hy : y ∈ Disk) :
      w_fn (t, y) = ∑ i : Fin 2, zeroModeHoriz Lz (u t) y i • partial2 i (zeroModeAxial Lz (u t)) y :=
    Finset.sum_congr rfl fun i _ => by rw [hDz1_eq i t ht y hy]
  -- 1. `a`: `MemLp` and norm `= dtuz`
  have ha_congr (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH1Disk (fun y => a_fn (t, y)) = normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t) :=
    normH1Disk_congr_ae (by filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using ha_eq t ⟨ht.1, ht.2.trans hT.2⟩ y hy)
  have ha_mem : MemLp (fun t => normH1Disk (fun y => a_fn (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    hbt_mem.ae_eq (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (ha_congr t ht).symm)
  obtain ⟨a_vec, ha_norm, ha_ae⟩ := mkStreakVector hT a_fn ha_j ha_mem
  have ha_dtuz : dtuz = ‖a_vec‖ := by rw [ha_norm]; exact timeL2_congr_on fun t ht => (ha_congr t ht).symm
  -- 2. `d`: `MemLp` and bound `‖d‖ ≤ K * (ν^{-1/2} * E0z2)`
  have hZ3_cont : ContinuousOn (fun t => Real.exp (α * t) * normH3Disk (zeroModeAxial Lz (u t))) (Ioo 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (disk_normH3_continuousOn hT (fun t => zeroModeAxial Lz (u t)) hz_j)
  have hZ3_mem : MemLp (fun t => Real.exp (α * t) * normH3Disk (zeroModeAxial Lz (u t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas := hZ3_cont.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hdom := hH3_int.const_mul ((Real.exp (α * T) * Lz ^ (-(1 / 2 : ℝ))) ^ 2)
    refine hdom.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
      hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht', hx⟩
    have hu_per : IsAxialPeriodic Lz (u t) := (hs.2.2.2.2.2.1 t ht'.1 ht'.2).2.1
    have hu_H3 : InH3Pipe Lz (u t) := (hs.2.2.2.2.2.2.1.2 t ht').2.1
    have hle := zeroModeAxial_H3_le_pipe hL hu_sm hu_per hu_H3
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hα.le)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (normH3Disk_nonneg _)), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (normH3Disk_nonneg _))
      ((mul_le_mul hexp hle (normH3Disk_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)) 2
  have hd_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH1Disk (fun y => d_fn (t, y)) ≤ Real.sqrt 2 * (Real.exp (α * t) * normH3Disk (zeroModeAxial Lz (u t))) := by
    have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hz_t : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
      hz_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hae : (fun y => d_fn (t, y)) =ᵐ[diskMeasure] lap2RClosed (zeroModeAxial Lz (u t)) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      rw [hd_eq t ht' y hy, lap2RClosed_eq hy]
    rw [normH1Disk_congr_ae hae]
    exact (disk_lap_H1_le_H3 hz_t).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (normH3Disk_nonneg _) (Real.one_le_exp (mul_nonneg hα.le ht.1.le))) (Real.sqrt_nonneg _))
  have hd_mem : MemLp (fun t => normH1Disk (fun y => d_fn (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (hZ3_mem.const_mul (Real.sqrt 2)).mono'
      ((disk_normH1_continuousOn hT d_fn hd_j).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normH1Disk_nonneg _)]
    exact hd_slice t ht
  obtain ⟨d_vec, hd_norm, hd_ae⟩ := mkStreakVector hT d_fn hd_j hd_mem
  have hd_bd : ‖d_vec‖ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0z2) := by
    rw [hd_norm]
    have h1 := timeL2_mono_on hd_mem.aestronglyMeasurable (hZ3_mem.const_mul (Real.sqrt 2))
      fun t ht => ⟨normH1Disk_nonneg _, hd_slice t ht⟩
    rw [timeL2_const_mul (Real.sqrt_nonneg _)] at h1
    exact h1.trans (mul_le_mul hK_sqrt2 hZ_H3 ENNReal.toReal_nonneg (by linarith))
  -- 3. `l`: `MemLp` and bound `‖l‖ ≤ K * (ν^{-1/2} * E0h)`
  have hB_mem : MemLp (fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    disk_B_mem hT (zeroMode_H2_continuousOn hL hs).1 (zeroMode_H2_sq_integrable hL hc0.le hν hs hT).1
  have hB_bd : timeL2 T (fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) ≤ ν ^ (-(1 / 2 : ℝ)) * E0h :=
    disk_rollEnergy_L2_le hν
  have hl_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH1Disk (fun y => l_fn (t, y)) ≤ 4 * (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) := by
    have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
      hm_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨⟨ht.1, ht.2.trans hT.2⟩, hy⟩
    exact (disk_lift_H1_le hm_t).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (normH2Disk_nonneg _) (Real.one_le_exp (mul_nonneg hα.le ht.1.le))) (by norm_num))
  have hl_mem : MemLp (fun t => normH1Disk (fun y => l_fn (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (hB_mem.const_mul 4).mono'
      ((disk_normH1_continuousOn hT l_fn hl_j).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normH1Disk_nonneg _)]
    exact hl_slice t ht
  obtain ⟨l_vec, hl_norm, hl_ae⟩ := mkStreakVector hT l_fn hl_j hl_mem
  have hl_bd : ‖l_vec‖ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0h) := by
    rw [hl_norm]
    have h1 := timeL2_mono_on hl_mem.aestronglyMeasurable (hB_mem.const_mul 4)
      fun t ht => ⟨normH1Disk_nonneg _, hl_slice t ht⟩
    rw [timeL2_const_mul (by norm_num)] at h1
    exact h1.trans (mul_le_mul hK_4 hB_bd ENNReal.toReal_nonneg (by linarith))
  -- 4. `w`: `MemLp` and bound `‖w‖ ≤ K * (ν^{-1/2} * E0h * E0z2)`
  have hw_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normH1Disk (fun y => w_fn (t, y)) ≤
        300 * E0z2 * (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) := by
    have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
      hm_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hz_t : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
      hz_j.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
    have hae : (fun y => w_fn (t, y)) =ᵐ[diskMeasure]
        fun y => ∑ i : Fin 2, zeroModeHoriz Lz (u t) y i • partial2 i (zeroModeAxial Lz (u t)) y := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hw_eq t ht' y hy
    rw [normH1Disk_congr_ae hae]
    refine (disk_advect_H1_le hm_t hz_t).trans ?_
    have hz_le : normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2 :=
      (le_mul_of_one_le_left (normH2Disk_nonneg _) (Real.one_le_exp (mul_nonneg hα.le ht.1.le))).trans (hZ_sup t ht)
    have hm_le : normH2Disk (zeroModeHoriz Lz (u t)) ≤ Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t)) :=
      le_mul_of_one_le_left (normH2Disk_nonneg _) (Real.one_le_exp (mul_nonneg hα.le ht.1.le))
    calc 300 * normH2Disk (zeroModeHoriz Lz (u t)) * normH2Disk (zeroModeAxial Lz (u t))
        ≤ 300 * (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) * E0z2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hz_le (normH2Disk_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (normH2Disk_nonneg _)))
      _ = 300 * E0z2 * (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) := by ring
  have hw_mem : MemLp (fun t => normH1Disk (fun y => w_fn (t, y))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (hB_mem.const_mul (300 * E0z2)).mono'
      ((disk_normH1_continuousOn hT w_fn hw_j).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (normH1Disk_nonneg _)]
    exact hw_slice t ht
  obtain ⟨w_vec, hw_norm, hw_ae⟩ := mkStreakVector hT w_fn hw_j hw_mem
  have hw_bd : ‖w_vec‖ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0h * E0z2) := by
    rw [hw_norm]
    have h1 := timeL2_mono_on hw_mem.aestronglyMeasurable (hB_mem.const_mul (300 * E0z2))
      fun t ht => ⟨normH1Disk_nonneg _, hw_slice t ht⟩
    rw [timeL2_const_mul (mul_nonneg (by norm_num) hE0z2_nn)] at h1
    calc timeL2 T (fun t => normH1Disk (fun y => w_fn (t, y)))
        ≤ 300 * E0z2 * timeL2 T (fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) := h1
      _ ≤ 300 * E0z2 * (ν ^ (-(1 / 2 : ℝ)) * E0h) := mul_le_mul_of_nonneg_left hB_bd (by positivity)
      _ = 300 * (ν ^ (-(1 / 2 : ℝ)) * E0h * E0z2) := by ring
      _ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0h * E0z2) :=
          mul_le_mul_of_nonneg_right hK_300 (mul_nonneg (mul_nonneg (Real.rpow_nonneg hν.le _) (zeroRollEnergy_nonneg _ _ _ _ _)) hE0z2_nn)
  -- 5. `f`: `MemLp` and bound `‖f‖ ≤ K * (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4)`
  obtain ⟨f_vec, hf_norm, hf_ae⟩ := mkStreakVector hT f_fn hf_j hf_mem
  have hf_bd' : ‖f_vec‖ ≤ K * (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) := by
    rw [hf_norm]
    have hsrc_nn : 0 ≤ v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4 := by
      obtain ⟨hinf_bd, _, _⟩ := high_agmon_sup (μ := μ) hL hs hT hH2_all hH2_cont
      obtain ⟨t0, ht0⟩ := nonempty_Ioo.mpr hT.1
      have hinf_nn : 0 ≤ v_LinfLinf := ENNReal.toReal_nonneg.trans (hinf_bd t0 ht0)
      have hc1 := fluctuation_normH1_continuousOn (μ := μ) hL hs hT.2
      have hc2 : ContinuousOn (fun t => normH2Pipe Lz (w t)) (Icc 0 T) :=
        (high_H2_continuous (μ := μ) hL hs hH2_all hH2_cont).mono fun _ ht => ⟨ht.1, ht.2.trans_lt hT.2⟩
      have hv1_nn : 0 ≤ v_LinfH1 := (normH1Pipe_nonneg _ _).trans (le_csSup (isCompact_Icc.bddAbove_image hc1) ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩)
      have hv2_nn : 0 ≤ v_LinfH2 := (normH2Pipe_nonneg _ _).trans (le_csSup (isCompact_Icc.bddAbove_image hc2) ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩)
      exact add_nonneg (mul_nonneg hinf_nn ENNReal.toReal_nonneg)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hv1_nn _) (Real.rpow_nonneg hv2_nn _))
          (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)))
    exact hf_bd.trans (mul_le_mul_of_nonneg_right hK_src hsrc_nn)
  have hslices : StreakSlices Lz T u a_vec d_vec l_vec w_vec f_vec := by
    have hjet_congr {g₁ g₂ : Space2 → ℝ} {x : Space2} (hx : x ∈ Disk) (h : ∀ y ∈ Disk, g₁ y = g₂ y) :
        streakJet g₁ x = streakJet g₂ x := by
      have hev : g₁ =ᶠ[𝓝 x] g₂ := by filter_upwards [disk_isOpen.mem_nhds hx] with y hy using h y hy
      unfold streakJet partial2; rw [h x hx, hev.fderiv_eq]
    filter_upwards [ha_ae, hd_ae, hl_ae, hw_ae, hf_ae] with p hap hdp hlp hwp hfp
    split_ifs at hap hdp hlp hwp hfp ⊢ with hp
    · have ht' : p.1 ∈ Ioo (0 : ℝ) Tmax := ⟨hp.1.1, hp.1.2.trans hT.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hap]; exact hjet_congr hp.2 fun y hy => ha_eq p.1 ht' y hy
      · rw [hdp]; exact hjet_congr hp.2 fun y hy => hd_eq p.1 ht' y hy
      · rw [hlp]
      · rw [hwp]; exact hjet_congr hp.2 fun y hy => hw_eq p.1 ht' y hy
      · rw [hfp]; exact hjet_congr hp.2 fun y hy => (hmatch p.1 ht' y hy).2
    · exact ⟨hap, hdp, hlp, hwp, hfp⟩
  exact ⟨a_vec, d_vec, l_vec, w_vec, f_vec, ha_dtuz, hslices, hd_bd, hl_bd, hw_bd, hf_bd'⟩

end PipePoiseuille
