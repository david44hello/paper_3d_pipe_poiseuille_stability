-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighContinuity
import PipePoiseuille.Proofs.MeanConvection

/-!
# Uniform Agmon estimate for the weighted fluctuation

The H¹ and H² norms are continuous on the closed time interval. Their
suprema give a single Agmon bound on the open interval of smooth slices.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ContDiff

-- Use weak derivatives throughout so the identity holds at the initial time.
private lemma agmon_normH2_smul {Lz c : ℝ} (hL : 0 < Lz) (hc : 0 < c)
    {f : Space3 → Space3} (hf : InH2Pipe Lz f) :
    normH2Pipe Lz (fun x => c • f x) = c * normH2Pipe Lz f := by
  have hd (j : Fin 3) := real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_smul c (real_weak hf.1 j))
  have hh : normHessL2Pipe Lz (fun x => c • f x) = c * normHessL2Pipe Lz f := by
    unfold normHessL2Pipe
    conv_rhs => lhs; rw [← Real.sqrt_sq hc.le]
    rw [← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdd := weak_congr (hasWeakDerivPipe_smul c (real_weak (hf.2 j) i))
      (hd j).symm (ae_of_all _ fun _ => rfl)
    rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hdd), normL2Pipe_smul,
      abs_of_pos hc, mul_pow]
  unfold normH2Pipe
  rw [hh, normH1Pipe_smul hL c hf.1, abs_of_pos hc, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]

private lemma agmon_nonZero_H2 {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH2Pipe Lz f) : InH2Pipe Lz (nonZeroAxialR Lz f) := by
  have hd := nonZeroAxialR_hasWeakDerivPipe hL hf.1
  refine ⟨⟨(hd 0).1, fun j => ⟨_, hd j⟩⟩, fun j => ?_⟩
  have he := real_weakDerivPipe_eq_ae hL (hd j)
  exact ⟨(hd j).2.1.ae_eq he.symm, fun i =>
    ⟨_, weak_congr (nonZeroAxialR_hasWeakDerivPipe hL (hf.2 j) i) he.symm
      (ae_of_all _ fun _ => rfl)⟩⟩

private lemma agmon_fluctuation_sq {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let w := fluctuation Lz μ t (u t)
    normLinfPipe Lz w ^ 2 ≤ agmonConst Lz * (normGradL2Pipe Lz w * normH2Pipe Lz w) := by
  intro w
  obtain ⟨hu, hp, _, _, hw⟩ := hs.2.2.2.2.2.1 t ht.1 ht.2
  have hsm : ContDiffOn ℝ ∞ w closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hper : IsAxialPeriodic Lz w := fun x => by
    unfold w fluctuation nonZeroAxialR
    rw [hp x]
    rfl
  have hwall (x : Space3) (hx : radSq3 x = 1) : w x = 0 := by
    have hz (z : ℝ) : u t (mkSpace3 (x 0) (x 1) z) = 0 := hw _ hx
    simp [w, fluctuation, nonZeroAxialR, axialMeanR, hw x hx, hz]
  have hzero (x : Space3) (hx : x ∈ PipeOpen) :
      ∫ z in Ioo (0 : ℝ) Lz, w (mkSpace3 (x 0) (x 1) z) = 0 := by
    have hz := (smul_eq_zero.mp (mean_nonzero_zero hL hu.continuousOn hx)).resolve_left
      (inv_ne_zero hL.ne')
    unfold w fluctuation
    rw [integral_smul, hz, smul_zero]
  exact (pipe_Linf_sq_le_grad_H2 hL hsm hper hwall hzero).2

/-- Agmon's inequality with the time suprema of the two Sobolev norms. -/
theorem high_agmon_sup {Lz ν μ Tmax T : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε) :
    let v := fun t => fluctuation Lz μ t (u t)
    let A := sSup ((fun t => normLinfPipe Lz (v t)) '' Ioo 0 T)
    let H1 := sSup ((fun t => normH1Pipe Lz (v t)) '' Icc 0 T)
    let H2 := sSup ((fun t => normH2Pipe Lz (v t)) '' Icc 0 T)
    (∀ t ∈ Ioo 0 T, normLinfPipe Lz (v t) ≤ A) ∧
    (∀ t ∈ Icc 0 T, Real.exp (μ*t) * normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ H2) ∧
    A ≤ Real.sqrt (agmonConst Lz) * H1 ^ (1 / 2 : ℝ) * H2 ^ (1 / 2 : ℝ) := by
  intro v A H1 H2
  have hc1 := fluctuation_normH1_continuousOn (μ := μ) hL hs hT.2
  have hc2 : ContinuousOn (fun t => normH2Pipe Lz (v t)) (Icc 0 T) :=
    (high_H2_continuous (μ := μ) hL hs hH2_all hH2_cont).mono
      fun _ ht => ⟨ht.1, ht.2.trans_lt hT.2⟩
  have h1 (t : ℝ) (ht : t ∈ Icc 0 T) : normH1Pipe Lz (v t) ≤ H1 :=
    le_csSup (isCompact_Icc.bddAbove_image hc1) (mem_image_of_mem _ ht)
  have h2 (t : ℝ) (ht : t ∈ Icc 0 T) : normH2Pipe Lz (v t) ≤ H2 :=
    le_csSup (isCompact_Icc.bddAbove_image hc2) (mem_image_of_mem _ ht)
  have hbound : Real.sqrt (agmonConst Lz) * H1 ^ (1 / 2 : ℝ) * H2 ^ (1 / 2 : ℝ) ∈
      upperBounds ((fun t => normLinfPipe Lz (v t)) '' Ioo 0 T) := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' := Ioo_subset_Icc_self ht
    have hg := (normGradL2Pipe_le_normH1Pipe (v t)).trans (h1 t ht')
    have h1nn := (normH1Pipe_nonneg _ _).trans (h1 t ht')
    have hC : 0 ≤ agmonConst Lz := sq_nonneg _
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul h1nn,
      ← Real.sqrt_mul hC]
    apply Real.le_sqrt_of_sq_le
    exact (agmon_fluctuation_sq (μ := μ) hL hs ⟨ht.1, ht.2.trans hT.2⟩).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hg (h2 t ht') (normH2Pipe_nonneg _ _) h1nn) hC)
  refine ⟨fun _ ht => le_csSup ⟨_, hbound⟩ (mem_image_of_mem _ ht), ?_,
    csSup_le ((nonempty_Ioo.mpr hT.1).image _) hbound⟩
  intro t ht
  have hn := agmon_nonZero_H2 hL (hH2_all t ht.1 (ht.2.trans_lt hT.2))
  rw [← agmon_normH2_smul hL (Real.exp_pos (μ * t)) hn]
  exact h2 t ht

end PipePoiseuille
