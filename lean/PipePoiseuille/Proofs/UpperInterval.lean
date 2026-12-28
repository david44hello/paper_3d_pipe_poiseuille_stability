-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.All
public import PipePoiseuille.Proofs.EllipticBounds
public import PipePoiseuille.Proofs.UpperProducts
public import PipePoiseuille.Proofs.ZeroModes
public import PipePoiseuille.Proofs.HighEstimates
public import PipePoiseuille.Proofs.HighConstants
public import PipePoiseuille.Proofs.StreakWall
public import PipePoiseuille.Proofs.InitialTrace
public import PipePoiseuille.Proofs.KineticEnergy
public import PipePoiseuille.Proofs.KineticDataBuild
public import PipePoiseuille.Proofs.PipeSobolevLinf
public import PipePoiseuille.Proofs.AdvectiveDataBuild
public import PipePoiseuille.Proofs.AdvectivePressure
public import PipePoiseuille.Proofs.StokesDataBuild
public import PipePoiseuille.Proofs.HeatTransfer
public import PipePoiseuille.Proofs.HeatFlow
public import PipePoiseuille.Proofs.ForceJets
public import PipePoiseuille.Proofs.Section5Nonlinear
public import PipePoiseuille.Proofs.HighIntervalBuild

/-!
# Local a priori estimates in the H³ argument of Theorem 1.2
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set

/-! ## Helper: Section 4--5 Closed A Priori Estimates on `[0, Tmax)` -/

set_option maxHeartbeats 2000000 in
/-- Given a strong solution `u` on `[0, Tmax)` with `u_in ∈ H³ ∩ H¹_{0,σ}` and uniform
    Theorem 1.1(i) resolvent bounds (`C_lin`), derives the closed Section 4--5 bootstrap
    inequalities on any `[0, T]` (`T ∈ (0, Tmax)`). -/

lemma route2_step_on_interval (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : HighInputs Lz hLz)
    {ν C_lin : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz) (hClin : 1 ≤ C_lin)
    (hker2 : ∀ (s : ℂ), -2 * muOf hCWZ Lz ν ≤ s.re → ∀ (v : Space3 → Space3C),
      IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    (hres1 : H2Resolvent Lz ν (muOf hCWZ Lz ν)
      (C_lin * ν ^ (-(5 / 8 : ℝ))) (C_lin * ν ^ (-(27 / 32 : ℝ)))
      (C_lin * ν ^ (-(5 / 4 : ℝ))) (C_lin * ν ^ (-(17 / 16 : ℝ))))
    (hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -muOf hCWZ Lz ν ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ C_lin * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ C_lin * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g)
    {Tmax : ℝ} (hTmax : 0 < Tmax) {u_in : Space3 → Space3}
    {u : ℝ → Space3 → Space3} {P : ℝ → Space3 → ℝ}
    (hu3 : InH3Pipe Lz u_in) (hu_le_nu : normH3Pipe Lz u_in ≤ ν) (hsol : IsStrongPertNSSolOn Lz ν u_in Tmax u P) :
    let μ := muOf hCWZ Lz ν
    let C_hi := highIntervalC Lz hLz hPDE.toLinearInputs
    let c_hi := highIntervalCns Lz hLz hPDE.toLinearInputs hPDE.toLocalTheory
    let c_mu := max 1 (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
    let C0 := max (max (heatConst Lz hLz hPDE.toLinearInputs * C_lin) (highIntervalCost Lz hLz hPDE.toLinearInputs)) c_mu
    let C1 := 2 * C0 ^ 2
    let C2 := 6 * C0 ^ 2 * C1
    let C4 := max C2 (max (5 * C2 ^ 3) (max (2 * (120 * C2 ^ 8) ^ (1 / 2 : ℝ)) (2 * (4 * C2 ^ 4) ^ (1 / 2 : ℝ))))
    let C_cat := 5 * C0 * C4
    let C_s4 := max (max C_cat (C_cat ^ 2)) (2 * C0 * C4)
    let C_51 := 12 * C_s4 ^ 5
    let C_52 := 11 * (max C_s4 C_51) ^ 4
    let C_53 := 16 * (max C_s4 (max C_51 C_52)) ^ 3
    let Cstar := max C_53 (max C_52 (max C_51 (max C_s4 C_hi)))
    ∃ (X E0h : ℝ → ℝ),
      ContinuousOn X (Ico 0 Tmax) ∧ ContinuousOn E0h (Ico 0 Tmax) ∧
      X 0 ≤ normH3Pipe Lz u_in + 3 * Cstar * normH3Pipe Lz u_in ^ 2 ∧ E0h 0 ≤ Cstar * normH3Pipe Lz u_in ∧
      (∀ T ∈ Ico 0 Tmax, 0 ≤ X T ∧ 0 ≤ E0h T) ∧
      ∀ T ∈ Ioo (0 : ℝ) Tmax, E0h T ≤ highSmall Lz hLz hPDE.toLinearInputs c_hi * ν →
        (X T ≤ normH3Pipe Lz u_in + Cstar * (ν ^ (-(135 / 32 : ℝ)) * X T ^ 2 +
            ν ^ (-(57 / 16 : ℝ)) * normH3Pipe Lz u_in * X T + ν ^ (-(233 / 32 : ℝ)) * X T ^ 3) ∧
         E0h T ≤ Cstar * normH3Pipe Lz u_in + Cstar * ν ^ (-(105 / 32 : ℝ)) * X T ^ 2 ∧
         ∀ t ∈ Icc (0 : ℝ) T,
           Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ Cstar * ν ^ (-(5 / 4 : ℝ)) * X T ∧
           Real.exp (μ * t) * normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ Cstar * ν ^ (-(33 / 16 : ℝ)) * X T ∧
           Real.exp (c0Const * ν * t) * normH1Disk (zeroModeHoriz Lz (u t)) ≤ E0h T ∧
           Real.exp (c0Const * ν * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤
             Cstar * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(137 / 32 : ℝ)) * X T ^ 2) ∧
           normH1Pipe Lz (u t) ≤ (1 + Real.sqrt Lz) * (Cstar * ν ^ (-(5 / 4 : ℝ)) * X T + E0h T +
             Cstar * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(137 / 32 : ℝ)) * X T ^ 2)) ∧
           normLinfPipe Lz (u t) ≤ C_hi * (Real.exp (-(c0Const * ν * t)) *
             (Cstar * (normH3Pipe Lz u_in + ν ^ (-(151 / 32 : ℝ)) * X T ^ 2) +
              Cstar * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(137 / 32 : ℝ)) * X T ^ 2)) +
             Real.exp (-μ * t) * (Cstar * ν ^ (-(53 / 32 : ℝ)) * X T))) := by
  intro μ C_hi c_hi c_mu C0 C1 C2 C4 C_cat C_s4 C_51 C_52 C_53 Cstar
  have hChi_ge1 : 1 ≤ C_hi := highIntervalC_ge_one Lz hLz hPDE.toLinearInputs
  have hChi_6400 : 6400 ≤ C_hi := highIntervalC_ge_6400 Lz hLz hPDE.toLinearInputs
  have hchi_bds : 0 < c_hi ∧ c_hi ≤ 1 := highIntervalCns_bounds Lz hLz hPDE.toLinearInputs hPDE.toLocalTheory
  have hν1 : ν ≤ 1 := (hν.trans_lt (nu0Of_pos_and_lt_one hCWZ hLz hPDE.toLinearInputs).2).le
  have hnu := nu0_properties hCWZ hLz hPDE.toLinearInputs hν0 hν (l := 2 * Real.pi / Lz) (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hLz)])
  have hc0_pos : 0 < c0Const := (c0Const_pos_and_lt hPDE.toLinearInputs).1
  have hμ_pos : 0 < μ := by
    dsimp only [μ, muOf]; exact mul_pos (cStarOf_pos hCWZ) (Real.rpow_pos_of_pos (div_pos hν0 hLz) _)
  have hμ_le_half : μ ≤ 1 / 2 := hnu.2.2.1
  have hc0_le : c0Const ≤ (1 / 4 : ℝ) * min lambda1Disk 1 := le_refl _
  have hc0ν_le : c0Const * ν ≤ μ := hnu.2.2.2.1
  have hMr_ge1 : 1 ≤ C_lin * ν ^ (-(5 / 8 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hMu_ge1 : 1 ≤ C_lin * ν ^ (-(27 / 32 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hMp_ge1 : 1 ≤ C_lin * ν ^ (-(5 / 4 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hMd_ge1 : 1 ≤ C_lin * ν ^ (-(17 / 16 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  obtain ⟨hH2_all, hH2_cont, _⟩ := (hPDE.ns_local_wellposedness ν hν0).2.2 u_in Tmax u P hu3 hsol
  obtain ⟨h_L2H2, dth_L2L2, h_LinfL2, E0h, hc1, hc2, hc3, hc4, h01, h02, h04, hnn, hT⟩ :=
    high_interval_estimates hLz hPDE.toLinearInputs hν0 hμ_pos hμ_le_half hc0_pos hc0_le hc0ν_le hsol
      hH2_all hH2_cont (high_interval_build hLz hPDE.toLinearInputs hPDE.toLocalTheory
        hν0 hν1 hμ_pos hμ_le_half hc0_pos hc0_le hc0ν_le hTmax hu3 hsol)
  have hcost0 : highIntervalCost Lz hLz hPDE.toLinearInputs ≤ C0 := (le_max_right _ _).trans (le_max_left _ _)
  have hrollCost : 4 * highIntervalRollCost Lz hLz hPDE.toLinearInputs ^ 2 ≤ C0 := (le_max_left _ _).trans hcost0
  have hagmCost : Real.sqrt (agmonConst Lz) ≤ C0 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hcost0)
  have hinitCost : Lz ^ (-(1 / 2 : ℝ)) ≤ C0 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hcost0)
  let X : ℝ → ℝ := fun T => normH3Pipe Lz u_in + h_L2H2 T + ν * dth_L2L2 T + ν ^ (17 / 16 : ℝ) * h_LinfL2 T
  have hC0_ge1 : 1 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have hCpde_le_C0 : C_hi ≤ C0 :=
    (highIntervalC_le_cost Lz hLz hPDE.toLinearInputs).trans hcost0
  have hSob_le_C0 : sobolevLinfConst Lz ≤ C0 :=
    ((heatConst_ge_sobolev Lz hLz hPDE.toLinearInputs).trans
      (le_mul_of_one_le_right (by linarith only [heatConst_ge_one Lz hLz hPDE.toLinearInputs]) hClin)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hStokes_le_C0 : stokesConst Lz hLz hPDE.toLinearInputs ≤ C0 :=
    ((heatConst_ge_stokes Lz hLz hPDE.toLinearInputs).trans
      (le_mul_of_one_le_right (by linarith only [heatConst_ge_one Lz hLz hPDE.toLinearInputs]) hClin)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hC1_ge1 : 1 ≤ C1 := by dsimp only [C1]; nlinarith only [(one_le_pow₀ hC0_ge1 : (1 : ℝ) ≤ C0 ^ 2)]
  have hC2_ge1 : 1 ≤ C2 := by dsimp only [C2]; nlinarith only [hC1_ge1, (one_le_pow₀ hC0_ge1 : (1 : ℝ) ≤ C0 ^ 2)]
  have hC4_ge1 : 1 ≤ C4 := hC2_ge1.trans (le_max_left _ _)
  have hCcat_ge1 : 1 ≤ C_cat := by dsimp only [C_cat]; nlinarith only [hC0_ge1, hC4_ge1]
  have hCs4_ge1 : 1 ≤ C_s4 := (hCcat_ge1.trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC51_ge1 : 1 ≤ C_51 := by dsimp only [C_51]; nlinarith only [(one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 5)]
  have hC52_ge1 : 1 ≤ C_52 := by
    have hm : 1 ≤ max C_s4 C_51 := hCs4_ge1.trans (le_max_left _ _)
    dsimp only [C_52]; nlinarith only [(one_le_pow₀ hm : (1 : ℝ) ≤ max C_s4 C_51 ^ 4)]
  have hCstar_ge_pde : C_hi ≤ Cstar :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCstar_ge_Cs4 : C_s4 ≤ Cstar :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC0_le_Cstar : C0 ≤ Cstar := by
    have h1 : C0 ≤ C2 := by dsimp only [C2]; nlinarith only [hC0_ge1, hC1_ge1, (one_le_pow₀ hC0_ge1 : (1 : ℝ) ≤ C0 ^ 2)]
    have h2 : C2 ≤ C_cat := by dsimp only [C_cat]; nlinarith only [hC0_ge1, hC4_ge1, (le_max_left C2 _ : C2 ≤ C4)]
    have h3 : C_cat ≤ C_s4 := (le_max_left _ _).trans (le_max_left _ _)
    exact h1.trans (h2.trans (h3.trans hCstar_ge_Cs4))
  have hCstar_ge_C51 : C_51 ≤ Cstar := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCstar_ge_C52 : C_52 ≤ Cstar := (le_max_left _ _).trans (le_max_right _ _)
  have hCstar_ge_C53 : C_53 ≤ Cstar := le_max_left _ _
  have h_init_bd : h_LinfL2 0 ≤ 3 * C0 * normH3Pipe Lz u_in ^ 2 := by
    have h_raw := initial_forcing_bound (μ := μ) hLz hu3 hsol hH2_all hH2_cont hc3 fun T' hT' M hM hbd => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, F', _, _, _, _, _, _, _, _, _, hsec5', _⟩ := hT T' hT'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF', _, _, _, _, _, _, _, _, _, _, _, _, _, hYs', _, _⟩ := hsec5'
      have hae_le : ∀ᵐ t : ℝ, ‖F' t none‖ ≤ M := by
        filter_upwards [hF'] with t ht
        by_cases hmem : t ∈ Ioo (0 : ℝ) T'
        · simp only [hmem, ↓reduceIte] at ht
          have hnorm_eq : ‖F' t none‖ = normL2Pipe Lz (forcingField Lz μ u t) := by
            rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
            exact eLpNorm_congr_ae (ht.1 none)
          rw [hnorm_eq]; exact hbd t hmem
        · simp only [hmem, ↓reduceIte] at ht
          rw [ht.1]; simp [hM]
      rw [hYs']
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hae_le)).trans_eq
        (ENNReal.toReal_ofReal hM)
    exact h_raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSob_le_C0 (by norm_num)) (sq_nonneg _))
  have hX_cont : ContinuousOn X (Ico 0 Tmax) :=
    ((continuousOn_const.add hc1).add (continuousOn_const.mul hc2)).add (continuousOn_const.mul hc3)
  have hX0 : X 0 ≤ normH3Pipe Lz u_in + 3 * Cstar * normH3Pipe Lz u_in ^ 2 := by
    have hl := (hnn 0 ⟨le_rfl,hTmax⟩).2.2.1
    have hpow : ν ^ (17 / 16 : ℝ) ≤ 1 := Real.rpow_le_one hν0.le hν1 (by norm_num)
    dsimp only [X]
    rw [h01, h02, add_zero, mul_zero, add_zero]
    exact add_le_add le_rfl (((mul_le_of_le_one_left hl hpow).trans h_init_bd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC0_le_Cstar (by norm_num)) (sq_nonneg _)))
  have hE0h0 : E0h 0 ≤ Cstar * normH3Pipe Lz u_in :=
    h04.trans (mul_le_mul_of_nonneg_right (hinitCost.trans hC0_le_Cstar) (normH3Pipe_nonneg _ _))
  have hnn_XE : ∀ T ∈ Ico 0 Tmax, 0 ≤ X T ∧ 0 ≤ E0h T := fun T hTm => by
    have hn := hnn T hTm
    refine ⟨?_, hn.2.2.2⟩
    dsimp only [X]
    have ha := normH3Pipe_nonneg Lz u_in
    linarith only [ha, hn.1, mul_nonneg hν0.le hn.2.1, mul_nonneg (Real.rpow_nonneg hν0.le (17 / 16 : ℝ)) hn.2.2.1]
  refine ⟨X, E0h, hX_cont, hc4, hX0, hE0h0, hnn_XE, ?_⟩
  intro T hTm hE0h_boot
  obtain ⟨hE0h_small,hE0h_direct⟩ := highSmall_roll hE0h_boot hν0
  have hTm_ico : T ∈ Ico 0 Tmax := ⟨hTm.1.le, hTm.2⟩
  have hnnT := hnn T hTm_ico
  have hXT_nn : 0 ≤ X T := (hnn_XE T hTm_ico).1
  have hu0_nn : 0 ≤ normH3Pipe Lz u_in := normH3Pipe_nonneg _ _
  obtain ⟨v_LinfH2, v_L2H3,
    v_LinfLinf, dv_LinfL4, dv_L2L4, d2v_L2L4, dv_L2Linf,
    E0h_dt, wh_H2, wh_H3, E0z2, dtuz, F,
    hv_nn, hforce,
    hellip, hagm1, hgn1, hgn2, hgn3, hagm2, hdisk, hsec5, hpt⟩ := hT T hTm
  set w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
  set dtW : ℝ → Space3 → Space3 := fun t x => deriv (fun s => w s x) t
  set fl : ℝ → Space3 → Space3C := fun t x => realToComplex (w t x)
  set vr_L2L2 := timeL2 T (fun t => normL2Pipe Lz (compR_C (fl t)))
  set v_L2L2 := timeL2 T (fun t => normL2Pipe Lz (fl t))
  set prod_L1 := ∑' p : ℤ × ℤ, ∫ t in Set.Ioo (0 : ℝ) T,
    radL2Norm (modeHatR Lz (fl t) p.1 p.2) * radL2Norm (modeHatZ Lz (fl t) p.1 p.2)
  set dzvrz_L2 := timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))) +
    timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t))))
  set v_LinfL2 := sSup ((fun t => normL2Pipe Lz (w t)) '' Icc 0 T)
  set v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
  set gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
  set v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
  set dzv_LinfL2 := sSup ((fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (w t))) '' Icc 0 T)
  set grad_dzv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)))
  set dtv_L2 := timeL2 T (fun t => normL2Pipe Lz (dtW t))
  set dtvrz_L2 := timeL2 T (fun t => normL2Pipe Lz (fun x => selectRZ x (dtW t x)))
  set dtv_LinfL2 := sSup ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T)
  set grad_dtv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (dtW t))
  have hCpde_pos : 0 < C_hi := zero_lt_one.trans_le hChi_ge1
  have hE0_nn := hnnT.2.2.2
  have hh_nn := hnnT.1
  have hdth_nn := hnnT.2.1
  have hn_v_L2L2 : 0 ≤ v_L2L2 := ENNReal.toReal_nonneg
  have hn_vr_L2L2 : 0 ≤ vr_L2L2 := ENNReal.toReal_nonneg
  have hn_prod_L1 : 0 ≤ prod_L1 :=
    tsum_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hn_dzvrz_L2 : 0 ≤ dzvrz_L2 := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hn_v_LinfL2 : 0 ≤ v_LinfL2 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
  have hn_v_LinfH1 : 0 ≤ v_LinfH1 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
  have hn_gradv_L2L2 : 0 ≤ gradv_L2L2 := ENNReal.toReal_nonneg
  have hn_v_L2H2 : 0 ≤ v_L2H2 := ENNReal.toReal_nonneg
  have hn_dzv_LinfL2 : 0 ≤ dzv_LinfL2 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
  have hn_grad_dzv_L2 : 0 ≤ grad_dzv_L2 := ENNReal.toReal_nonneg
  have hn_dtv_L2 : 0 ≤ dtv_L2 := ENNReal.toReal_nonneg
  have hn_dtvrz_L2 : 0 ≤ dtvrz_L2 := ENNReal.toReal_nonneg
  have hn_dtv_LinfL2 : 0 ≤ dtv_LinfL2 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
  have hn_grad_dtv_L2 : 0 ≤ grad_dtv_L2 := ENNReal.toReal_nonneg
  obtain ⟨hn_v_LinfH2, hn_v_L2H3,
    hn_v_LinfLinf, hn_dv_LinfL4, hn_dv_L2L4, hn_d2v_L2L4, hn_dv_L2Linf,
    hn_E0h_dt, hn_wh_H2, hn_wh_H3, hn_E0z2, hn_dtuz⟩ := hv_nn
  have hX0_le : normH3Pipe Lz u_in + h_L2H2 T ≤ X T := by
    dsimp only [X]; linarith only [mul_nonneg hν0.le hnnT.2.1, mul_nonneg (Real.rpow_nonneg hν0.le (17 / 16 : ℝ)) hnnT.2.2.1]
  have hu0_le_X : normH3Pipe Lz u_in ≤ X T := by linarith only [hX0_le, hnnT.1]
  have hh_le_X : h_L2H2 T ≤ X T := by linarith only [hX0_le, hu0_nn]
  have hdth_le_X : ν * dth_L2L2 T ≤ X T := by
    dsimp only [X]; linarith only [hu0_nn, hnnT.1, mul_nonneg (Real.rpow_nonneg hν0.le (17 / 16 : ℝ)) hnnT.2.2.1]
  have hhinf_le_X : ν ^ (17 / 16 : ℝ) * h_LinfL2 T ≤ X T := by
    dsimp only [X]; linarith only [hu0_nn, hnnT.1, mul_nonneg hν0.le hnnT.2.1]
  have hμ_le_C0 : μ ≤ C0 * ν ^ (1 / 2 : ℝ) := by
    have h1 : μ = (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ))) * ν ^ (1 / 2 : ℝ) := by
      dsimp only [μ, muOf]; rw [Real.div_rpow hν0.le hLz.le, div_eq_mul_inv, ← Real.rpow_neg hLz.le]; ring
    rw [h1]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hν0.le _)
  have hMu_le : C_lin * ν ^ (-(27 / 32 : ℝ)) ≤ C_lin * ν ^ (-(5 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)) (zero_le_one.trans hClin)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dF, hjets, _, _, _, _, _, _, _, _, _, _, _, _, hdth_eq, _, _, _⟩ := id hsec5
  have hheat := build_heat_response hPDE.toLinearInputs hν0 hμ_pos hμ_le_half hres2 hu3 hsol hTm hjets
  obtain ⟨hP_vr, hP_v, hP_prod, hP_dz, hrate⟩ :=
    transfer_H2 hPDE.toLinearInputs hν0 hμ_le_half hu0_nn hh_nn
      (hker2 ((-μ : ℝ) : ℂ) (by rw [Complex.ofReal_re]; linarith only [hμ_pos])) hMr_ge1 hMu_ge1 hMp_ge1 hMd_ge1 hMu_le hforce
      (force_jets hLz hsol hTm.2 hjets) hheat hres1
  -- Plancherel bounds -> `C0`
  have hX0_nn := add_nonneg hu0_nn hnnT.1
  have hC_pl : heatConst Lz hLz hPDE.toLinearInputs * C_lin ≤ C0 := (le_max_left _ _).trans (le_max_left _ _)
  have hvr_X : vr_L2L2 ≤ C0 * ν ^ (-(5 / 8 : ℝ)) * X T :=
    (by linarith only [hP_vr] : vr_L2L2 ≤ (heatConst Lz hLz hPDE.toLinearInputs * C_lin) * ν ^ (-(5 / 8 : ℝ)) * (normH3Pipe Lz u_in + h_L2H2 T)).trans (by gcongr)
  have hv_X : v_L2L2 ≤ C0 * ν ^ (-(27 / 32 : ℝ)) * X T :=
    (by linarith only [hP_v] : v_L2L2 ≤ (heatConst Lz hLz hPDE.toLinearInputs * C_lin) * ν ^ (-(27 / 32 : ℝ)) * (normH3Pipe Lz u_in + h_L2H2 T)).trans (by gcongr)
  have hprod_X : prod_L1 ≤ C0 * ν ^ (-(5 / 4 : ℝ)) * X T ^ 2 := by
    have hsq : (normH3Pipe Lz u_in + h_L2H2 T) ^ 2 ≤ X T ^ 2 := by nlinarith only [hX0_le, hu0_nn, hnnT.1, hXT_nn]
    exact (by linarith only [hP_prod] : prod_L1 ≤ (heatConst Lz hLz hPDE.toLinearInputs * C_lin) * ν ^ (-(5 / 4 : ℝ)) * (normH3Pipe Lz u_in + h_L2H2 T) ^ 2).trans (by gcongr)
  have hdz_X : dzvrz_L2 ≤ C0 * ν ^ (-(17 / 16 : ℝ)) * X T :=
    (by linarith only [hP_dz] : dzvrz_L2 ≤ (heatConst Lz hLz hPDE.toLinearInputs * C_lin) * ν ^ (-(17 / 16 : ℝ)) * (normH3Pipe Lz u_in + h_L2H2 T)).trans (by gcongr)
  -- Proposition 4.3 Level 1 & Level 2 (Level 1 `KineticData` built directly via `build_kinetic_data_none`)
  have heq := kinetic_equation (μ := μ) hLz hsol hTm.2
  have hv_L2L2_eq : timeL2 T (fun t => normL2Pipe Lz (w t)) = v_L2L2 := by
    dsimp only [v_L2L2, fl, timeL2]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
      have hw_m : MemLp (w t) 2 (pipeMeasure Lz) := by
        unfold w fluctuation
        exact ((nonZeroAxialR_memLp_and_norm_le hLz (hsol.2.1 t htm.1.le htm.2).1.1.1).1).const_smul (Real.exp (μ * t))
      exact (real_to_complex_normL2 hw_m).symm))
  let projNone : PipeJet Lz →L[ℝ] PipeSlice Lz :=
    PiLp.proj 2 (fun _ : JetIndex => PipeSlice Lz) none
  let F_none : TimeL2 (PipeSlice Lz) := projNone.compLp F
  have hF_none_le : ‖F_none‖ ≤ h_L2H2 T := by
    rw [hforce]
    exact Lp.norm_le_norm_of_ae_le (by
      filter_upwards [projNone.coeFn_compLp F] with t ht
      rw [ht]; exact PiLp.norm_apply_le (F t) none)
  have hF_none_slices : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ∀ᵐ x ∂pipeMeasure Lz, F_none t x = nonZeroAxialR Lz (weightedConvection μ t (u t)) x := by
    filter_upwards [hjets, projNone.coeFn_compLp F] with t hjt hpt ht_mem
    rw [hpt]; simp only [ht_mem, ↓reduceIte] at hjt; exact hjt.1 none
  have hC0_kin : 32 * (max 1 (2 * Real.pi * Lz)) ^ 2 ≤ C0 :=
    ((heatConst_ge_kinetic Lz hLz hPDE.toLinearInputs).trans
      (le_mul_of_one_le_right (by linarith only [heatConst_ge_one Lz hLz hPDE.toLinearInputs]) hClin)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hkin_raw := build_kinetic_data_none (μ := μ) (K := max 1 (2 * Real.pi * Lz)) (C := C0)
    (a := normH3Pipe Lz u_in) (B := prod_L1) (H := h_L2H2 T)
    hLz hν0 hμ_pos.le hsol hTm (le_max_left _ _) hC0_kin (2 * Real.pi * Lz) (le_max_right _ _)
    (((normL2Pipe_le_normH1Pipe u_in).trans ((normH1Pipe_le_normH2Pipe u_in).trans (normH2Pipe_le_normH3Pipe u_in))).trans
      (le_mul_of_one_le_left hu0_nn (le_max_left _ _))) hu0_nn (F_sig := F_none) hF_none_le hF_none_slices
  have hkin : KineticData (kineticSlabLaw Lz μ T u P none) (some (2 * Real.pi * Lz)) C0 ν μ
      (normH3Pipe Lz u_in) v_L2L2 prod_L1 (h_L2H2 T) (2 * (v_LinfL2 ^ 2 + ν * gradv_L2L2 ^ 2)) := by
    dsimp only at hkin_raw
    rwa [hv_L2L2_eq] at hkin_raw
  have hL1_2 := kinetic_energy hν0 hμ_pos.le hn_prod_L1 hn_v_L2L2 hh_nn hkin (heq none (by simp [axialOrTemporal]))
    (fun _ hp => Option.some.inj hp ▸ heat_lift hLz hheat) (by simp)
  have hL1 : v_LinfL2 ^ 2 + ν * gradv_L2L2 ^ 2 ≤ C0 * (normH3Pipe Lz u_in ^ 2 + μ * v_L2L2 ^ 2 + prod_L1 + h_L2H2 T * v_L2L2) := by
    have hnn_lhs : 0 ≤ v_LinfL2 ^ 2 + ν * gradv_L2L2 ^ 2 := by positivity
    linarith only [hL1_2, hnn_lhs]
  have hL1' : v_LinfL2 ^ 2 + ν * gradv_L2L2 ^ 2 ≤ C0 * (X T ^ 2 + μ * v_L2L2 ^ 2 + prod_L1 + h_L2H2 T * v_L2L2) := by
    have hu2 : normH3Pipe Lz u_in ^ 2 ≤ X T ^ 2 := by nlinarith only [hu0_le_X, hu0_nn, hXT_nn]
    exact hL1.trans (mul_le_mul_of_nonneg_left (by linarith only [hu2]) (by positivity))
  obtain ⟨hv_L1, hgrad_L1⟩ := prop_4_3_level1_derivation hν0 hν1 hXT_nn hC0_ge1 hμ_le_C0
    hn_v_LinfL2 hn_gradv_L2L2 hn_v_L2L2 hv_X hprod_X hh_le_X hL1'
  have hL2 := stokes_energy_H3_direct hLz hPDE.toLinearInputs hν0 hμ_pos.le hsol hTm hjets
  rw [← hforce] at hL2
  have hL2' : v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ C0 * (X T ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
      ν ^ (-(1 / 3 : ℝ)) * dzvrz_L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
      ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * h_L2H2 T ^ 2) := by
    have hu2 : normH3Pipe Lz u_in ^ 2 ≤ X T ^ 2 := by nlinarith only [hu0_le_X, hu0_nn, hXT_nn]
    have hpos : 0 ≤ normH3Pipe Lz u_in ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
        ν ^ (-(1 / 3 : ℝ)) * dzvrz_L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
        ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * h_L2H2 T ^ 2 := by
      positivity
    exact hL2.trans (mul_le_mul hStokes_le_C0 (by linarith only [hu2]) hpos (by positivity))
  obtain ⟨hv_L2, hvH2_L2⟩ := prop_4_3_level2_derivation hν0 hν1 hXT_nn hC0_ge1 hC1_ge1 hμ_le_C0
    hn_v_LinfH1 hn_v_L2H2 hn_vr_L2L2 hn_gradv_L2L2 hn_dzvrz_L2 hnnT.1
    hvr_X hgrad_L1 hdz_X hh_le_X hL2'
  -- Lemma 4.4 & Proposition 4.5
  have hC0_le_C2 : C0 ≤ C2 := by dsimp only [C2]; nlinarith only [hC0_ge1, hC1_ge1, (one_le_pow₀ hC0_ge1 : (1 : ℝ) ≤ C0 ^ 2)]
  have hC1_le_C2 : C1 ≤ C2 := by dsimp only [C2]; nlinarith only [hC1_ge1, (one_le_pow₀ hC0_ge1 : (1 : ℝ) ≤ C0 ^ 2)]
  have hCpde_C2 : C_hi ≤ C2 := hCpde_le_C0.trans hC0_le_C2
  have hvr_C2 : vr_L2L2 ≤ C2 * ν ^ (-(5 / 8 : ℝ)) * X T := hvr_X.trans (by gcongr)
  have hv_C2 : v_L2L2 ≤ C2 * ν ^ (-(27 / 32 : ℝ)) * X T := hv_X.trans (by gcongr)
  have hg_C2 : gradv_L2L2 ≤ C2 * ν ^ (-(9 / 8 : ℝ)) * X T := hgrad_L1.trans (by gcongr)
  have hH2_C2 : v_L2H2 ≤ C2 * ν ^ (-(7 / 4 : ℝ)) * X T := hvH2_L2.trans (by gcongr; dsimp only [C2]; linarith only [show 0 ≤ C0 ^ 2 * C1 by positivity])
  have hdz_C2 : dzvrz_L2 ≤ C2 * ν ^ (-(17 / 16 : ℝ)) * X T := hdz_X.trans (by gcongr)
  have hμ_C2 : μ ≤ C2 * ν ^ (1 / 2 : ℝ) := hμ_le_C0.trans (by gcongr)
  obtain ⟨hdtv_raw0, hdtvrz_raw0⟩ := build_time_derivative_estimates (μ := μ) (C := C_hi)
    hLz hν0 hμ_pos.le (by linarith only [hChi_6400]) hsol hTm hjets
  have hdtv_raw : dtv_L2 ≤ (C_hi + 8 * Lz) * (ν * v_L2H2 + μ * v_L2L2 + gradv_L2L2 + vr_L2L2 + h_L2H2 T) := by
    dsimp only at hdtv_raw0; rwa [← hforce] at hdtv_raw0
  have hdtvrz_raw : dtvrz_L2 ≤ (C_hi + 8 * Lz) * (ν * v_L2H2 + μ * v_L2L2 + dzvrz_L2 + vr_L2L2 + h_L2H2 T) := by
    dsimp only at hdtvrz_raw0; rwa [← hforce] at hdtvrz_raw0
  have hdzkin_raw := build_kinetic_data_axial (μ := μ) (C := C_hi) (B := dzvrz_L2 ^ 2)
    hLz hν0 hμ_pos.le hsol hH2_cont hTm (by linarith only [hChi_6400]) hjets
  have hdzkin : KineticData (kineticSlabLaw Lz μ T u P (some (0, basis3 2))) (some 1) C_hi ν μ
      (normH3Pipe Lz u_in) gradv_L2L2 (dzvrz_L2 ^ 2) (h_L2H2 T) (dzv_LinfL2 ^ 2 + ν * grad_dzv_L2 ^ 2) := by
    rw [hforce]; exact hdzkin_raw
  have hdz_en := kinetic_energy hν0 hμ_pos.le (sq_nonneg _) hn_gradv_L2L2 hh_nn hdzkin
    (heq (some (0,basis3 2)) (by simp [axialOrTemporal,basis3]))
    (fun _ hp => Option.some.inj hp ▸ heat_axial_lift hLz hsol hTm.2 hheat hrate) (by simp)
  have hC2_dt : 32 * (8 + 3 * C0) ^ 2 ≤ C2 := by
    have hC0_big : 6400 ≤ C0 := hChi_6400.trans hCpde_le_C0
    have h1 : 8 + 3 * C0 ≤ 4 * C0 := by linarith only [hC0_big]
    have h2 : 32 * (8 + 3 * C0) ^ 2 ≤ 512 * C0 ^ 2 := by
      have : (8 + 3 * C0) ^ 2 ≤ (4 * C0) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      linarith
    have h3 : 512 * C0 ^ 2 ≤ 12 * C0 ^ 4 := by
      have : (512 : ℝ) ≤ 12 * C0 ^ 2 := by nlinarith only [hC0_big]
      nlinarith only [this, sq_nonneg C0]
    dsimp only [C2, C1]; linarith
  have hforce_sup : ∀ T' ∈ Ioo (0 : ℝ) Tmax, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T'),
      normL2Pipe Lz (forcingField Lz μ u t) ≤ h_LinfL2 T' := by
    intro T' hT'
    obtain ⟨_, _, A', _, _, _, _, _, D', _, Z', _, F', _, _, _, _, _, _, _, _, _, hsec5', _⟩ := hT T' hT'
    let L' := sSup ((fun t => normH1Pipe Lz (fluctuation Lz μ t (u t))) '' Icc 0 T')
    obtain ⟨_, _, _, _, _, _, _, _, _, p', q', s', dp', dq', ds', dF', hF', hp', hq', hs',
      _, _, _, _, _, _, _, _, _, _, hYs', _, hmax'⟩ := hsec5'
    obtain ⟨_, _, hsup'⟩ := integrated_projection hLz hT'.2 hsol hF' hp' hq' hs'
    have hbd_ae : ∀ᵐ t : ℝ, ‖F' t none‖ ≤ C_hi * (A' * L' + (Z' + D') * L') := by
      filter_upwards [hsup', hmax'] with t h1 h2
      have h3 : ‖p' t none + q' t none + s' t none‖ ≤ C_hi * A' * L' + C_hi * Z' * L' + C_hi * D' * L' :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h2.1 h2.2.1)) h2.2.2)
      exact (h1.trans h3).trans_eq (by ring)
    have hess_lt : eLpNormEssSup (fun t => F' t none) volume ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hbd_ae)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hF',
      ae_restrict_of_ae (ae_le_eLpNormEssSup (f := fun t => F' t none) (μ := volume))] with t ht hFt hle
    simp only [ht, ↓reduceIte] at hFt
    have hnorm_eq : normL2Pipe Lz (forcingField Lz μ u t) = ‖F' t none‖ := by
      rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
      exact eLpNorm_congr_ae ((hFt.1 none).mono fun _ h => h.symm)
    rw [hnorm_eq, hYs', ← ENNReal.toReal_ofReal (norm_nonneg (F' t none))]
    exact ENNReal.toReal_mono hess_lt (by simpa [ofReal_norm] using hle)
  obtain ⟨hdt_bdd, _, hdtkin_raw⟩ := build_kinetic_data_time (μ := μ) (C_pde := C0) (C := C2)
    hLz hν0 hν1 hμ_pos.le hμ_le_half hC0_ge1 hC2_dt hu3 hu_le_nu hsol hH2_all hH2_cont hTm
    hc3 h_init_bd hforce_sup hjets
  have hdtkin : KineticData (kineticSlabLaw Lz μ T u P (some (1, 0))) none C2 ν μ
      (normH3Pipe Lz u_in) dtv_L2 (dtvrz_L2 ^ 2) (dth_L2L2 T) (dtv_LinfL2 ^ 2 + ν * grad_dtv_L2 ^ 2) := by
    rw [hdth_eq]; exact hdtkin_raw
  have hdt_en := kinetic_energy hν0 hμ_pos.le (sq_nonneg _) hn_dtv_L2 hdth_nn hdtkin
    (heq (some (1,0)) (by simp [axialOrTemporal])) (by simp) (fun _ => time_lift)
  have hcat2 := hellip.1 (hforce_sup T hTm) hdt_bdd
  clear hkin_raw hkin hdzkin_raw hdzkin hdtkin_raw hdtkin hforce_sup hF_none_le hF_none_slices F_none projNone hv_L2L2_eq hdtv_raw0 hdtvrz_raw0
  clear_value v_LinfL2 gradv_L2L2 v_L2H2 dzv_LinfL2 grad_dzv_L2 dtv_L2 dtvrz_L2 dtv_LinfL2 grad_dtv_L2 vr_L2L2 v_L2L2 prod_L1 dzvrz_L2
  have hCpde_Lz_C2 : C_hi + 8 * Lz ≤ C2 := by
    have h8 : 8 * Lz ≤ C0 :=
      ((heatConst_ge_eight_Lz Lz hLz hPDE.toLinearInputs).trans
        (le_mul_of_one_le_right (by linarith only [heatConst_ge_one Lz hLz hPDE.toLinearInputs]) hClin)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    have h2C0 : 2 * C0 ≤ C2 := by
      dsimp only [C2]; nlinarith only [hC0_ge1, hC1_ge1, (one_le_pow₀ hC0_ge1 : (1 : ℝ) ≤ C0 ^ 2)]
    linarith only [hCpde_le_C0, h8, h2C0]
  have hdtv_raw' : dtv_L2 ≤ C2 * (ν * v_L2H2 + μ * v_L2L2 + gradv_L2L2 + vr_L2L2 + h_L2H2 T) :=
    hdtv_raw.trans (mul_le_mul_of_nonneg_right hCpde_Lz_C2 (by
      positivity))
  have hdtvrz_raw' : dtvrz_L2 ≤ C2 * (ν * v_L2H2 + μ * v_L2L2 + dzvrz_L2 + vr_L2L2 + h_L2H2 T) :=
    hdtvrz_raw.trans (mul_le_mul_of_nonneg_right hCpde_Lz_C2 (by
      positivity))
  have hdz_en' : dzv_LinfL2 ^ 2 + ν * grad_dzv_L2 ^ 2 ≤
      C2 * (X T ^ 2 + μ * gradv_L2L2 ^ 2 + dzvrz_L2 ^ 2 + X T * gradv_L2L2) := by
    have hu2 : normH3Pipe Lz u_in ^ 2 ≤ X T ^ 2 := by nlinarith only [hu0_le_X, hu0_nn, hXT_nn]
    have hhg : h_L2H2 T * gradv_L2L2 ≤ X T * gradv_L2L2 := mul_le_mul_of_nonneg_right hh_le_X hn_gradv_L2L2
    have hpos : 0 ≤ normH3Pipe Lz u_in ^ 2 + μ * gradv_L2L2 ^ 2 + dzvrz_L2 ^ 2 + h_L2H2 T * gradv_L2L2 := by
      positivity
    exact hdz_en.trans (mul_le_mul hCpde_C2 (by linarith only [hu2, hhg]) hpos (by positivity))
  have hdt_en' : dtv_LinfL2 ^ 2 + ν * grad_dtv_L2 ^ 2 ≤
      C2 * (X T ^ 2 + μ * dtv_L2 ^ 2 + dtvrz_L2 ^ 2 + dth_L2L2 T * dtv_L2) := by
    have hu2 : normH3Pipe Lz u_in ^ 2 ≤ X T ^ 2 := by nlinarith only [hu0_le_X, hu0_nn, hXT_nn]
    exact hdt_en.trans (mul_le_mul_of_nonneg_left (by linarith only [hu2]) (by positivity))
  obtain ⟨hdtv_bd, _, hdz_bd, hdt_bd⟩ := lem_4_4_prop_4_5_derivation hν0 hν1 hXT_nn hC2_ge1 hμ_C2 hμ_pos.le
    hvr_C2 hv_C2 hg_C2 hH2_C2 hdz_C2 hh_le_X hdth_le_X hn_gradv_L2L2 hn_dzvrz_L2
    hn_dtvrz_L2 hn_dtv_L2
    hn_dzv_LinfL2 hn_grad_dzv_L2
    hn_dtv_LinfL2 hn_grad_dtv_L2
    hdtv_raw' hdtvrz_raw' hdz_en' hdt_en'
  -- Extract Cattabriga `H²/H³` bounds (`ν v_LinfH2 ≤ C_cat ν^{-17/16} X`, `ν v_L2H3 ≤ C_cat ν^{-25/16} X`)
  have hdtv_inf : dtv_LinfL2 ≤ C4 * ν ^ (-(17 / 16 : ℝ)) * X T := by
    have h1 : dtv_LinfL2 ≤ 2 * (120 * C2 ^ 8) ^ (1 / 2 : ℝ) * ν ^ (-(17 / 16 : ℝ)) * X T := by
      linarith only [hdt_bd, mul_nonneg (Real.rpow_nonneg hν0.le (1 / 2 : ℝ)) hn_grad_dtv_L2]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (Real.rpow_nonneg hν0.le _)) hXT_nn)
  have hdzv_inf : dzv_LinfL2 ≤ C4 * ν ^ (-(17 / 16 : ℝ)) * X T := by
    have h1 : dzv_LinfL2 ≤ 2 * (4 * C2 ^ 4) ^ (1 / 2 : ℝ) * ν ^ (-(17 / 16 : ℝ)) * X T := by
      linarith only [hdz_bd, mul_nonneg (Real.rpow_nonneg hν0.le (1 / 2 : ℝ)) hn_grad_dzv_L2]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (Real.rpow_nonneg hν0.le _)) hXT_nn)
  have hgrad_dtv : grad_dtv_L2 ≤ C4 * ν ^ (-(25 / 16 : ℝ)) * X T := by
    have h1 : ν ^ (1 / 2 : ℝ) * grad_dtv_L2 ≤ C4 * ν ^ (-(17 / 16 : ℝ)) * X T := by
      have h0 : ν ^ (1 / 2 : ℝ) * grad_dtv_L2 ≤ 2 * (120 * C2 ^ 8) ^ (1 / 2 : ℝ) * ν ^ (-(17 / 16 : ℝ)) * X T := by
        linarith only [hdt_bd, hn_dtv_LinfL2]
      exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (Real.rpow_nonneg hν0.le _)) hXT_nn)
    calc grad_dtv_L2 = ν ^ (-(1 / 2 : ℝ)) * (ν ^ (1 / 2 : ℝ) * grad_dtv_L2) := by rw [← mul_assoc, ← Real.rpow_add hν0]; norm_num
      _ ≤ ν ^ (-(1 / 2 : ℝ)) * (C4 * ν ^ (-(17 / 16 : ℝ)) * X T) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hν0.le _)
      _ = C4 * (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(17 / 16 : ℝ))) * X T := by ring
      _ = C4 * ν ^ (-(25 / 16 : ℝ)) * X T := by rw [← Real.rpow_add hν0]; norm_num
  have hgrad_dzv : grad_dzv_L2 ≤ C4 * ν ^ (-(25 / 16 : ℝ)) * X T := by
    have h1 : ν ^ (1 / 2 : ℝ) * grad_dzv_L2 ≤ C4 * ν ^ (-(17 / 16 : ℝ)) * X T := by
      have h0 : ν ^ (1 / 2 : ℝ) * grad_dzv_L2 ≤ 2 * (4 * C2 ^ 4) ^ (1 / 2 : ℝ) * ν ^ (-(17 / 16 : ℝ)) * X T := by
        linarith only [hdz_bd, hn_dzv_LinfL2]
      exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (Real.rpow_nonneg hν0.le _)) hXT_nn)
    calc grad_dzv_L2 = ν ^ (-(1 / 2 : ℝ)) * (ν ^ (1 / 2 : ℝ) * grad_dzv_L2) := by rw [← mul_assoc, ← Real.rpow_add hν0]; norm_num
      _ ≤ ν ^ (-(1 / 2 : ℝ)) * (C4 * ν ^ (-(17 / 16 : ℝ)) * X T) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hν0.le _)
      _ = C4 * (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(17 / 16 : ℝ))) * X T := by ring
      _ = C4 * ν ^ (-(25 / 16 : ℝ)) * X T := by rw [← Real.rpow_add hν0]; norm_num
  have hv_infL2_C4 : v_LinfL2 ≤ C4 * ν ^ (-(17 / 16 : ℝ)) * X T := by
    have h1 : v_LinfL2 ≤ (4 * C0 ^ 2) * ν ^ (-(5 / 8 : ℝ)) * X T := by
      linarith only [hv_L1, mul_nonneg (Real.rpow_nonneg hν0.le (1 / 2 : ℝ)) hn_gradv_L2L2]
    have hC : 4 * C0 ^ 2 ≤ C4 := (by dsimp only [C2]; nlinarith only [hC1_ge1, (one_le_pow₀ hC0_ge1 : (1 : ℝ) ≤ C0 ^ 2)] : 4 * C0 ^ 2 ≤ C2).trans (le_max_left _ _)
    have hp : ν ^ (-(5 / 8 : ℝ)) ≤ ν ^ (-(17 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    exact h1.trans (by gcongr)
  have hhinf_C4 : h_LinfL2 T ≤ C4 * ν ^ (-(17 / 16 : ℝ)) * X T := by
    have h1 : h_LinfL2 T ≤ ν ^ (-(17 / 16 : ℝ)) * X T := by
      calc h_LinfL2 T = ν ^ (-(17 / 16 : ℝ)) * (ν ^ (17 / 16 : ℝ) * h_LinfL2 T) := by rw [← mul_assoc, ← Real.rpow_add hν0]; norm_num
        _ ≤ ν ^ (-(17 / 16 : ℝ)) * X T := mul_le_mul_of_nonneg_left hhinf_le_X (Real.rpow_nonneg hν0.le _)
    exact h1.trans (by calc ν ^ (-(17 / 16 : ℝ)) * X T = 1 * ν ^ (-(17 / 16 : ℝ)) * X T := by ring
        _ ≤ C4 * ν ^ (-(17 / 16 : ℝ)) * X T := by gcongr)
  obtain ⟨Kpipe,hKpipe,hcost,hst3⟩ := hellip.2
  have hμ_le_one : μ ≤ 1 := by linarith only [hμ_le_half]
  have hcat3 := elliptic_pipe hKpipe hcost hμ_pos.le hμ_le_one
    (add_nonneg hn_dtv_L2 hn_grad_dtv_L2) hn_gradv_L2L2 hn_grad_dzv_L2 hh_nn hst3
  have hcat2' : ν * v_LinfH2 ≤ C_cat * ν ^ (-(17 / 16 : ℝ)) * X T := by
    have hsum : dtv_LinfL2 + dzv_LinfL2 + v_LinfL2 + h_LinfL2 T ≤ 5 * C4 * ν ^ (-(17 / 16 : ℝ)) * X T := by
      have : 0 ≤ C4 * ν ^ (-(17 / 16 : ℝ)) * X T := by positivity
      linarith only [this, hdtv_inf, hdzv_inf, hv_infL2_C4, hhinf_C4]
    calc ν * v_LinfH2 ≤ stokesConst Lz hLz hPDE.toLinearInputs * (5 * C4 * ν ^ (-(17 / 16 : ℝ)) * X T) :=
          hcat2.trans (mul_le_mul_of_nonneg_left hsum (by linarith only [stokesConst_ge_one Lz hLz hPDE.toLinearInputs]))
      _ ≤ C0 * (5 * C4 * ν ^ (-(17 / 16 : ℝ)) * X T) := mul_le_mul_of_nonneg_right hStokes_le_C0 (by positivity)
      _ = C_cat * ν ^ (-(17 / 16 : ℝ)) * X T := by dsimp only [C_cat]; ring
  have hcat3' : ν * v_L2H3 ≤ C_cat * ν ^ (-(25 / 16 : ℝ)) * X T := by
    have hdtv_C4 : dtv_L2 ≤ C4 * ν ^ (-(25 / 16 : ℝ)) * X T := by
      have hC : 5 * C2 ^ 3 ≤ C4 := (le_max_left _ _).trans (le_max_right _ _)
      have hp : ν ^ (-(9 / 8 : ℝ)) ≤ ν ^ (-(25 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      exact hdtv_bd.trans (by gcongr)
    have hgrad_C4 : gradv_L2L2 ≤ C4 * ν ^ (-(25 / 16 : ℝ)) * X T := by
      have hC : C2 ≤ C4 := le_max_left _ _
      have hp : ν ^ (-(9 / 8 : ℝ)) ≤ ν ^ (-(25 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      exact hg_C2.trans (by gcongr)
    have hh_C4 : h_L2H2 T ≤ C4 * ν ^ (-(25 / 16 : ℝ)) * X T := by
      have hp : (1 : ℝ) ≤ ν ^ (-(25 / 16 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
      exact hh_le_X.trans (by calc X T = 1 * 1 * X T := by ring
          _ ≤ C4 * ν ^ (-(25 / 16 : ℝ)) * X T := by gcongr)
    have hsum : dtv_L2 + grad_dtv_L2 + grad_dzv_L2 + gradv_L2L2 + h_L2H2 T ≤ 5 * C4 * ν ^ (-(25 / 16 : ℝ)) * X T := by
      linarith only [hdtv_C4, hgrad_dtv, hgrad_C4, hgrad_dzv, hh_C4]
    calc ν * v_L2H3 ≤ C_hi * (5 * C4 * ν ^ (-(25 / 16 : ℝ)) * X T) :=
          hcat3.trans (mul_le_mul_of_nonneg_left hsum (by linarith only [hChi_ge1]))
      _ ≤ C0 * (5 * C4 * ν ^ (-(25 / 16 : ℝ)) * X T) := mul_le_mul_of_nonneg_right hCpde_le_C0 (by positivity)
      _ = C_cat * ν ^ (-(25 / 16 : ℝ)) * X T := by dsimp only [C_cat]; ring
  -- Theorem 4.6 elliptic + 3D Agmon/GN hierarchy
  have hC2_le_Ccat : C2 ≤ C_cat := (show C2 ≤ C4 from le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) (by linarith only [hC0_ge1] : 1 ≤ 5 * C0))
  have hCpde_Ccat : C_hi ≤ C_cat := hCpde_C2.trans hC2_le_Ccat
  have hv1_Ccat : v_LinfH1 ≤ C_cat * ν ^ (-(5 / 4 : ℝ)) * X T := by
    have h1 : v_LinfH1 ≤ C2 * ν ^ (-(5 / 4 : ℝ)) * X T := by
      dsimp only [C2]; linarith only [hv_L2, mul_nonneg (Real.rpow_nonneg hν0.le (1 / 2 : ℝ)) hn_v_L2H2]
    exact h1.trans (by gcongr)
  have hv2_Ccat : v_L2H2 ≤ C_cat * ν ^ (-(7 / 4 : ℝ)) * X T := hH2_C2.trans (by gcongr)
  have hg_Ccat : gradv_L2L2 ≤ C_cat * ν ^ (-(9 / 8 : ℝ)) * X T := hg_C2.trans (by gcongr)
  obtain ⟨hH2_t46, hH3_t46, hLinf_t46, hdv4i_t46, hdv42_t46, hd2v4_t46, hdvinf_t46⟩ :=
    thm_4_6_elliptic_interp_derivation hν0 hν1 hXT_nn hCcat_ge1
      hn_v_LinfH1 hn_v_L2H2 hn_gradv_L2L2 hn_v_LinfH2 hn_v_L2H3
      hv1_Ccat hv2_Ccat hg_Ccat hcat2' hcat3'
      (hagm1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hagmCost.trans (hC0_le_C2.trans hC2_le_Ccat)) (by positivity)) (by positivity)))
      (hgn1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpde_Ccat (by positivity)) (by positivity)))
      (hgn2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpde_Ccat (by positivity)) (by positivity)))
      (hgn3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpde_Ccat (by positivity)) (by positivity)))
      (hagm2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpde_Ccat (by positivity)) (by positivity)))
  -- Unify all Section 4 bounds under `C_s4`
  have hCcat_Cs4 : C_cat ≤ C_s4 := (le_max_left _ _).trans (le_max_left _ _)
  have hCcat2_Cs4 : C_cat ^ 2 ≤ C_s4 := (le_max_right _ _).trans (le_max_left _ _)
  have hCpde_Cs4 : C_hi ≤ C_s4 := hCpde_Ccat.trans hCcat_Cs4
  have hC4_Cs4 : C4 ≤ C_s4 := (by dsimp only [C_cat]; nlinarith only [hC0_ge1, hC4_ge1] : C4 ≤ C_cat).trans hCcat_Cs4
  have hv1_s4 : v_LinfH1 ≤ C_s4 * ν ^ (-(5 / 4 : ℝ)) * X T := hv1_Ccat.trans (by gcongr)
  have hv2_s4 : v_L2H2 ≤ C_s4 * ν ^ (-(7 / 4 : ℝ)) * X T := hv2_Ccat.trans (by gcongr)
  have hg_s4 : gradv_L2L2 ≤ C_s4 * ν ^ (-(9 / 8 : ℝ)) * X T := hg_Ccat.trans (by gcongr)
  have hH2_s4 : v_LinfH2 ≤ C_s4 * ν ^ (-(33 / 16 : ℝ)) * X T := hH2_t46.trans (by gcongr)
  have hH3_s4 : v_L2H3 ≤ C_s4 * ν ^ (-(41 / 16 : ℝ)) * X T := hH3_t46.trans (by gcongr)
  have hLinf_s4 : v_LinfLinf ≤ C_s4 * ν ^ (-(53 / 32 : ℝ)) * X T := hLinf_t46.trans (by gcongr)
  have hdv4i_s4 : dv_LinfL4 ≤ C_s4 * ν ^ (-(119 / 64 : ℝ)) * X T := hdv4i_t46.trans (by gcongr)
  have hdv42_s4 : dv_L2L4 ≤ C_s4 * ν ^ (-(51 / 32 : ℝ)) * X T := hdv42_t46.trans (by gcongr)
  have hd2v4_s4 : d2v_L2L4 ≤ C_s4 * ν ^ (-(151 / 64 : ℝ)) * X T := hd2v4_t46.trans (by gcongr)
  have hdvinf_s4 : dv_L2Linf ≤ C_s4 * ν ^ (-(69 / 32 : ℝ)) * X T := hdvinf_t46.trans (by gcongr)
  have hdtvinf_s4 : dtv_LinfL2 ≤ C_s4 * ν ^ (-(17 / 16 : ℝ)) * X T := hdtv_inf.trans (by gcongr)
  have hgraddtv_s4 : grad_dtv_L2 ≤ C_s4 * ν ^ (-(25 / 16 : ℝ)) * X T := hgrad_dtv.trans (by gcongr)
  -- Section 5: Lemmas 5.1, 5.2, and Proposition 5.3!
  obtain ⟨Kdisk,U₀,hKdisk,hroll,hdiff,hU₀,_,hweight,hstreak,hroll2,hroll3,hzrate⟩ := hdisk
  have hwall := streak_wall hLz hν0 hsol
  have hLam : 4 * c0Const ≤ lambda1Disk := by
    linarith only [(c0Const_pos_and_lt hPDE.toLinearInputs).2]
  have hcone : c0Const ≤ 1 := by linarith only [hc0_le, min_le_right lambda1Disk 1]
  let Mroll := highIntervalRollCost Lz hLz hPDE.toLinearInputs
  have hMroll : 1 ≤ Mroll := highIntervalRollCost_ge_one Lz hLz hPDE.toLinearInputs
  have hC0_s4 : C0 ≤ C_s4 := hC0_le_C2.trans (hC2_le_Ccat.trans hCcat_Cs4)
  have hroll_s4 : 4 * Mroll ^ 2 ≤ C_s4 := hrollCost.trans hC0_s4
  have hroll_s4' : 8 * diskTestsConst Lz hLz hPDE.toLinearInputs ^ 3 ≤ C_s4 :=
    (show 8 * diskTestsConst Lz hLz hPDE.toLinearInputs ^ 3 ≤ Mroll from le_max_right _ _).trans
      ((show Mroll ≤ 4 * Mroll ^ 2 by nlinarith only [hMroll]).trans hroll_s4)
  have hs_E0h := hroll hE0h_direct
  obtain ⟨hs_E0hdt,hs_E0z⟩ :=
    roll_and_streak_H3 hKdisk hchi_bds.2 hν0 hc0_pos.le hcone hLam hc0ν_le hu0_nn hu_le_nu
      (by positivity) (by positivity) (by positivity) hE0_nn hU₀ hn_E0z2 hE0h_small (show C_hi ≤ Mroll from le_max_left _ _)
      (hs_E0h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) hdiff hweight (hstreak hwall)
      (disk_equation hLz hsol hTm.2 .rollTime)
      (disk_equation hLz hsol hTm.2 .streakGradient)
  rw [← mul_assoc (ν ^ (-(1 / 2 : ℝ)))] at hs_E0h
  rw [← mul_assoc μ, ← add_assoc] at hs_E0hdt
  have hE0h_le_nu : E0h T ≤ ν := hE0h_small.trans (mul_le_of_le_one_left hν0.le hchi_bds.2)
  have hs_wh2 := elliptic_roll hKdisk hν0 hc0_pos.le hcone hE0_nn hn_E0h_dt (by positivity)
    hn_wh_H2 hE0h_small hroll2
  have hs_wh3 := elliptic_roll_H3 hKdisk hν0 hc0_pos.le hcone hE0_nn hn_E0h_dt (by positivity)
    hn_wh_H2 hE0h_le_nu hroll3
  have hs_dtuz := axial_time_estimate hKdisk hν0 hE0_nn hn_E0z2 (by positivity) hLz hsol hTm.2 hzrate
  rw [← mul_assoc (ν ^ (-(1 : ℝ)))] at hs_wh2
  rw [← add_assoc] at hs_dtuz
  obtain ⟨hs_hH2, hs_dth, hs_hinf⟩ := upper_products hCpde_pos.le hμ_pos.le hn_v_LinfLinf hn_dv_LinfL4
    hn_wh_H2 hn_E0z2 hn_E0h_dt hn_dtv_LinfL2 hLz hTm.2 hsol hforce hsec5
  have hmu_v_grad : μ * v_LinfLinf * gradv_L2L2 ≤
      ν ^ (1 / 2 : ℝ) * (C_s4 * ν ^ (-(53 / 32 : ℝ)) * X T) * (C_s4 * ν ^ (-(9 / 8 : ℝ)) * X T) := by
    have h1 : μ * v_LinfLinf ≤ (C0 * ν ^ (1 / 2 : ℝ)) * (C_cat ^ 2 * ν ^ (-(53 / 32 : ℝ)) * X T) :=
      mul_le_mul hμ_le_C0 hLinf_t46 hn_v_LinfLinf (by positivity)
    have hC0cat : C0 * C_cat ≤ C_s4 := by
      have : C0 ≤ C_cat := hC0_le_C2.trans hC2_le_Ccat
      have : C0 * C_cat ≤ C_cat ^ 2 := by nlinarith only [this, hCcat_ge1]
      exact this.trans hCcat2_Cs4
    calc μ * v_LinfLinf * gradv_L2L2
        ≤ (C0 * ν ^ (1 / 2 : ℝ)) * (C_cat ^ 2 * ν ^ (-(53 / 32 : ℝ)) * X T) * (C_cat * ν ^ (-(9 / 8 : ℝ)) * X T) := by
          exact mul_le_mul h1 hg_Ccat hn_gradv_L2L2 (by positivity)
      _ = ν ^ (1 / 2 : ℝ) * ((C0 * C_cat) * ν ^ (-(53 / 32 : ℝ)) * X T) * (C_cat ^ 2 * ν ^ (-(9 / 8 : ℝ)) * X T) := by ring
      _ ≤ ν ^ (1 / 2 : ℝ) * (C_s4 * ν ^ (-(53 / 32 : ℝ)) * X T) * (C_s4 * ν ^ (-(9 / 8 : ℝ)) * X T) := by gcongr
  -- Apply Lemma 5.1 (`lem_5_1_wh_derivation`)
  obtain ⟨h51_E0h, h51_dt, h51_H2, h51_H3⟩ := lem_5_1_wh_derivation hν0 hν1 hu0_nn hXT_nn hCs4_ge1
    hnnT.2.2.2 hn_E0h_dt hE0h_le_nu
    (hs_E0h.trans (mul_le_mul hroll_s4' (add_le_add le_rfl (by
      have h1 := mul_le_mul hLinf_s4 hg_s4 hn_gradv_L2L2 (by positivity)
      calc ν ^ (-(1 / 2 : ℝ)) * v_LinfLinf * gradv_L2L2 = ν ^ (-(1 / 2 : ℝ)) * (v_LinfLinf * gradv_L2L2) := by ring
        _ ≤ ν ^ (-(1 / 2 : ℝ)) * ((C_s4 * ν ^ (-(53 / 32 : ℝ)) * X T) * (C_s4 * ν ^ (-(9 / 8 : ℝ)) * X T)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hν0.le _)
        _ = _ := by ring)) (by positivity) (by positivity)))
    (hs_E0hdt.trans (mul_le_mul hroll_s4 (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hmu_v_grad (mul_le_mul hdtvinf_s4 hdvinf_s4 hn_dv_L2Linf (by positivity)))
        (mul_le_mul hLinf_s4 hgraddtv_s4 hn_grad_dtv_L2 (by positivity)))
      (Real.rpow_nonneg hν0.le _))) (by positivity) (by positivity)))
    (hs_wh2.trans (mul_le_mul hCpde_Cs4 (add_le_add le_rfl (by
      have h1 := mul_le_mul hLinf_s4 hv1_s4 hn_v_LinfH1 (by positivity)
      calc ν ^ (-(1 : ℝ)) * v_LinfLinf * v_LinfH1 = ν ^ (-(1 : ℝ)) * (v_LinfLinf * v_LinfH1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hν0.le _)
        _ = _ := by ring)) (by positivity) (by positivity)))
    (hs_wh3.trans (mul_le_mul hCpde_Cs4 (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hLinf_s4 hv2_s4 hn_v_L2H2 (by positivity))
        (mul_le_mul hdv4i_s4 hdv42_s4 hn_dv_L2L4 (by positivity)))
      (Real.rpow_nonneg hν0.le _))) (by positivity) (by positivity)))
  -- Apply Lemma 5.2 (`lem_5_2_wz_derivation`) with `C_52_in := max C_s4 C_51`
  set M52 := max C_s4 C_51
  have hM52_ge1 : 1 ≤ M52 := hCs4_ge1.trans (le_max_left _ _)
  have hCs4_M52 : C_s4 ≤ M52 := le_max_left _ _
  have hC51_M52 : C_51 ≤ M52 := le_max_right _ _
  have hCpde_M52 : C_hi ≤ M52 := hCpde_Cs4.trans hCs4_M52
  have hE0h_M52 : E0h T ≤ M52 * (normH3Pipe Lz u_in + ν ^ (-(105 / 32 : ℝ)) * X T ^ 2) := by
    have hC3 : C_s4 ^ 3 ≤ C_51 := by dsimp only [C_51]; nlinarith only [(one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 2), (one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 3)]
    exact h51_E0h.trans (mul_le_mul_of_nonneg_right (hC3.trans hC51_M52) (by positivity))
  have hvv_M52 : v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4 ≤
      (M52 * ν ^ (-(53 / 32 : ℝ)) * X T) * (M52 * ν ^ (-(7 / 4 : ℝ)) * X T) +
      (M52 * ν ^ (-(119 / 64 : ℝ)) * X T) * (M52 * ν ^ (-(51 / 32 : ℝ)) * X T) :=
    add_le_add (mul_le_mul (hLinf_s4.trans (by gcongr)) (hv2_s4.trans (by gcongr)) hn_v_L2H2 (by positivity))
      (mul_le_mul (hdv4i_s4.trans (by gcongr)) (hdv42_s4.trans (by gcongr)) hn_dv_L2L4 (by positivity))
  obtain ⟨h52_E0z, h52_dtuz⟩ := lem_5_2_wz_derivation hν0 hν1 hu0_nn hXT_nn hM52_ge1
    hn_E0z2 hE0h_M52 hE0h_le_nu
    (hs_E0z.trans (mul_le_mul hCpde_M52 (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvv_M52 (Real.rpow_nonneg hν0.le _)))
      (by positivity) (by positivity)))
    (hs_dtuz.trans (mul_le_mul hCpde_M52 (by linarith only [hvv_M52])
      (by positivity) (by positivity)))
  -- Apply Proposition 5.3 (`prop_5_3_nonlinear_H3_derivation`) with `M53 := max C_s4 (max C_51 C_52)`
  set M53 := max C_s4 (max C_51 C_52)
  have hM53_ge1 : 1 ≤ M53 := hCs4_ge1.trans (le_max_left _ _)
  have hCs4_M53 : C_s4 ≤ M53 := le_max_left _ _
  have hC51_M53 : C_51 ≤ M53 := (le_max_left _ _).trans (le_max_right _ _)
  have hC52_M53 : C_52 ≤ M53 := (le_max_right _ _).trans (le_max_right _ _)
  have hCpde_M53 : C_hi ≤ M53 := hCpde_Cs4.trans hCs4_M53
  have hE0z_M53 : E0z2 ≤ M53 * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(137 / 32 : ℝ)) * X T ^ 2) := by
    have hC : 4 * M52 ^ 3 ≤ C_52 := by change 4 * M52 ^ 3 ≤ 11 * M52 ^ 4; nlinarith only [hM52_ge1, (one_le_pow₀ hM52_ge1 : (1 : ℝ) ≤ M52 ^ 3)]
    exact h52_E0z.trans (mul_le_mul_of_nonneg_right (hC.trans hC52_M53) (by positivity))
  have hdtuz_M53 : dtuz ≤ M53 * (ν ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(121 / 32 : ℝ)) * X T ^ 2) :=
    h52_dtuz.trans (mul_le_mul_of_nonneg_right hC52_M53 (by positivity))
  have hwh2_M53 : wh_H2 ≤ M53 * (normH3Pipe Lz u_in + ν ^ (-(151 / 32 : ℝ)) * X T ^ 2) := by
    have hC : 5 * C_s4 ^ 4 ≤ C_51 := by dsimp only [C_51]; nlinarith only [hCs4_ge1, (one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 4)]
    exact h51_H2.trans (mul_le_mul_of_nonneg_right (hC.trans hC51_M53) (by positivity))
  have hwh3_M53 : wh_H3 ≤ M53 * (ν ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(167 / 32 : ℝ)) * X T ^ 2) :=
    h51_H3.trans (mul_le_mul_of_nonneg_right hC51_M53 (by positivity))
  have hE0hdt_M53 : E0h_dt ≤ M53 * (ν * normH3Pipe Lz u_in + ν ^ (-(119 / 32 : ℝ)) * X T ^ 2) := by
    have hC : 3 * C_s4 ^ 3 ≤ C_51 := by dsimp only [C_51]; nlinarith only [(one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 3), (one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 2)]
    exact h51_dt.trans (mul_le_mul_of_nonneg_right (hC.trans hC51_M53) (by positivity))
  have hdtvv_M53 : μ * v_LinfLinf * gradv_L2L2 + dtv_LinfL2 * dv_L2Linf + v_LinfLinf * grad_dtv_L2 ≤
      3 * C_s4 ^ 2 * ν ^ (-(103 / 32 : ℝ)) * X T ^ 2 := by
    have hp1 : ν ^ (1 / 2 : ℝ) * ν ^ (-(53 / 32 : ℝ)) * ν ^ (-(9 / 8 : ℝ)) ≤ ν ^ (-(103 / 32 : ℝ)) := by
      rw [← Real.rpow_add hν0, ← Real.rpow_add hν0]; norm_num; exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hp2 : ν ^ (-(17 / 16 : ℝ)) * ν ^ (-(69 / 32 : ℝ)) = ν ^ (-(103 / 32 : ℝ)) := by
      rw [← Real.rpow_add hν0]; norm_num
    have hp3 : ν ^ (-(53 / 32 : ℝ)) * ν ^ (-(25 / 16 : ℝ)) = ν ^ (-(103 / 32 : ℝ)) := by
      rw [← Real.rpow_add hν0]; norm_num
    have ht1 : μ * v_LinfLinf * gradv_L2L2 ≤ C_s4 ^ 2 * ν ^ (-(103 / 32 : ℝ)) * X T ^ 2 := by
      calc μ * v_LinfLinf * gradv_L2L2
          ≤ C_s4 ^ 2 * (ν ^ (1 / 2 : ℝ) * ν ^ (-(53 / 32 : ℝ)) * ν ^ (-(9 / 8 : ℝ))) * X T ^ 2 := hmu_v_grad.trans_eq (by ring)
        _ ≤ C_s4 ^ 2 * ν ^ (-(103 / 32 : ℝ)) * X T ^ 2 := by gcongr
    have ht2 : dtv_LinfL2 * dv_L2Linf ≤ C_s4 ^ 2 * ν ^ (-(103 / 32 : ℝ)) * X T ^ 2 := by
      calc dtv_LinfL2 * dv_L2Linf
          ≤ (C_s4 * ν ^ (-(17 / 16 : ℝ)) * X T) * (C_s4 * ν ^ (-(69 / 32 : ℝ)) * X T) :=
            mul_le_mul hdtvinf_s4 hdvinf_s4 hn_dv_L2Linf (by positivity)
        _ = C_s4 ^ 2 * (ν ^ (-(17 / 16 : ℝ)) * ν ^ (-(69 / 32 : ℝ))) * X T ^ 2 := by ring
        _ = C_s4 ^ 2 * ν ^ (-(103 / 32 : ℝ)) * X T ^ 2 := by rw [hp2]
    have ht3 : v_LinfLinf * grad_dtv_L2 ≤ C_s4 ^ 2 * ν ^ (-(103 / 32 : ℝ)) * X T ^ 2 := by
      calc v_LinfLinf * grad_dtv_L2
          ≤ (C_s4 * ν ^ (-(53 / 32 : ℝ)) * X T) * (C_s4 * ν ^ (-(25 / 16 : ℝ)) * X T) :=
            mul_le_mul hLinf_s4 hgraddtv_s4 hn_grad_dtv_L2 (by positivity)
        _ = C_s4 ^ 2 * (ν ^ (-(53 / 32 : ℝ)) * ν ^ (-(25 / 16 : ℝ))) * X T ^ 2 := by ring
        _ = C_s4 ^ 2 * ν ^ (-(103 / 32 : ℝ)) * X T ^ 2 := by rw [hp3]
    linarith only [ht1, ht2, ht3]
  have hdtvv_M53' : μ * v_LinfLinf * gradv_L2L2 + dtv_LinfL2 * dv_L2Linf + v_LinfLinf * grad_dtv_L2 ≤
      M53 ^ 2 * ν ^ (-(103 / 32 : ℝ)) * X T ^ 2 := by
    have hC : 3 * C_s4 ^ 2 ≤ C_51 := by dsimp only [C_51]; nlinarith only [(one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 2), (one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 3)]
    have hC' : 3 * C_s4 ^ 2 ≤ M53 ^ 2 := (hC.trans hC51_M53).trans (by nlinarith only [hM53_ge1])
    exact hdtvv_M53.trans (by gcongr)
  have hE0hdt_half : ν ^ (-(1 / 2 : ℝ)) * E0h_dt ≤
      M53 * (ν ^ (1 / 2 : ℝ) * normH3Pipe Lz u_in + ν ^ (-(135 / 32 : ℝ)) * X T ^ 2) := by
    have h1 : ν ^ (-(1 / 2 : ℝ)) * ν = ν ^ (1 / 2 : ℝ) := by
      calc ν ^ (-(1 / 2 : ℝ)) * ν = ν ^ (-(1 / 2 : ℝ)) * ν ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ν ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hν0]; norm_num
    have h2 : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(119 / 32 : ℝ)) = ν ^ (-(135 / 32 : ℝ)) := by
      rw [← Real.rpow_add hν0]; norm_num
    calc ν ^ (-(1 / 2 : ℝ)) * E0h_dt
        ≤ ν ^ (-(1 / 2 : ℝ)) * (M53 * (ν * normH3Pipe Lz u_in + ν ^ (-(119 / 32 : ℝ)) * X T ^ 2)) :=
          mul_le_mul_of_nonneg_left hE0hdt_M53 (Real.rpow_nonneg hν0.le _)
      _ = M53 * ((ν ^ (-(1 / 2 : ℝ)) * ν) * normH3Pipe Lz u_in + (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(119 / 32 : ℝ))) * X T ^ 2) := by ring
      _ = M53 * (ν ^ (1 / 2 : ℝ) * normH3Pipe Lz u_in + ν ^ (-(135 / 32 : ℝ)) * X T ^ 2) := by rw [h1, h2]
  have hgraddtv_M53 : grad_dtv_L2 ≤ M53 * ν ^ (-(25 / 16 : ℝ)) * X T := hgraddtv_s4.trans (by gcongr)
  have hdv4i_M53 : dv_LinfL4 ≤ M53 * ν ^ (-(119 / 64 : ℝ)) * X T := hdv4i_s4.trans (by gcongr)
  have hLinf_M53 : v_LinfLinf ≤ M53 * ν ^ (-(53 / 32 : ℝ)) * X T := hLinf_s4.trans (by gcongr)
  have hdvinf_M53 : dv_L2Linf ≤ M53 * ν ^ (-(69 / 32 : ℝ)) * X T := hdvinf_s4.trans (by gcongr)
  have hv1_M53 : v_LinfH1 ≤ M53 * ν ^ (-(5 / 4 : ℝ)) * X T := hv1_s4.trans (by gcongr)
  have hm4 : 4 * C_s4 ≤ M53 := by
    refine le_trans ?_ hC51_M53
    dsimp only [C_51]
    linarith only [le_self_pow₀ hCs4_ge1 (by decide : (5 : ℕ) ≠ 0), hCs4_ge1]
  obtain ⟨hzterms,hrterms⟩ := mixed_product_rates hν0 hν1 hXT_nn hCs4_ge1 hm4
    hH3_s4 hd2v4_s4 hdvinf_s4 hLinf_s4
  have h53 := prop_5_3_nonlinear_H3_derivation hν0 hν1 hu0_nn hXT_nn hM53_ge1
    -- Part 1
    (hs_hH2.trans (mul_le_mul hCpde_M53
      (add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul (hLinf_s4.trans (by gcongr)) (hH3_s4.trans (by gcongr)) hn_v_L2H3 (by positivity))
        (mul_le_mul (hdv4i_s4.trans (by gcongr)) (hd2v4_s4.trans (by gcongr)) hn_d2v_L2L4 (by positivity)))
        (mul_le_mul hE0z_M53 hzterms (by positivity) (by positivity)))
        (mul_le_mul hwh2_M53 hrterms (by positivity) (by positivity)))
        (mul_le_mul hwh3_M53 (hLinf_s4.trans (by gcongr)) hn_v_LinfLinf (by positivity)))
      (by positivity) (by positivity)))
    -- Part 2
    ((mul_le_mul_of_nonneg_left hs_dth hν0.le).trans (by
      calc ν * (C_hi * _) = C_hi * (ν * _) := mul_left_comm ν C_hi _
        _ ≤ M53 * (ν * (M53 ^ 2 * ν ^ (-(103 / 32 : ℝ)) * X T ^ 2) +
            ν * (M53 * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(137 / 32 : ℝ)) * X T ^ 2)) * (M53 * ν ^ (-(25 / 16 : ℝ)) * X T) +
            ν * (M53 * (ν ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(121 / 32 : ℝ)) * X T ^ 2)) * (M53 * ν ^ (-(119 / 64 : ℝ)) * X T) +
            ν * (M53 * ν ^ (-(53 / 32 : ℝ)) * X T) * (M53 * (ν ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(121 / 32 : ℝ)) * X T ^ 2)) +
            ν * (M53 * (normH3Pipe Lz u_in + ν ^ (-(151 / 32 : ℝ)) * X T ^ 2)) * (M53 * ν ^ (-(25 / 16 : ℝ)) * X T) +
            ν * (M53 * (ν * normH3Pipe Lz u_in + ν ^ (-(119 / 32 : ℝ)) * X T ^ 2)) * (M53 * ν ^ (-(69 / 32 : ℝ)) * X T) +
            ν * (M53 * ν ^ (-(53 / 32 : ℝ)) * X T) * (M53 * (ν ^ (1 / 2 : ℝ) * normH3Pipe Lz u_in + ν ^ (-(135 / 32 : ℝ)) * X T ^ 2))) := by
          refine mul_le_mul hCpde_M53 ?_ ?_ (by positivity)
          · have t1 := mul_le_mul_of_nonneg_left hdtvv_M53' hν0.le
            have t2 := mul_le_mul_of_nonneg_left (mul_le_mul hE0z_M53 hgraddtv_M53 hn_grad_dtv_L2 (by positivity)) hν0.le
            have t3 := mul_le_mul_of_nonneg_left (mul_le_mul hdtuz_M53 hdv4i_M53 hn_dv_LinfL4 (by positivity)) hν0.le
            have t4 := mul_le_mul_of_nonneg_left (mul_le_mul hLinf_M53 hdtuz_M53 hn_dtuz (by positivity)) hν0.le
            have t5 := mul_le_mul_of_nonneg_left (mul_le_mul hwh2_M53 hgraddtv_M53 hn_grad_dtv_L2 (by positivity)) hν0.le
            have t6 := mul_le_mul_of_nonneg_left (mul_le_mul hE0hdt_M53 hdvinf_M53 hn_dv_L2Linf (by positivity)) hν0.le
            have t7 := mul_le_mul_of_nonneg_left (mul_le_mul hLinf_M53 hE0hdt_half (mul_nonneg (Real.rpow_nonneg hν0.le _) hn_E0h_dt) (by positivity)) hν0.le
            linarith only [t1, t2, t3, t4, t5, t6, t7]
          · positivity))
    -- Part 3
    ((mul_le_mul_of_nonneg_left hs_hinf (Real.rpow_nonneg hν0.le _)).trans (by
      have hEzwh : E0z2 + wh_H2 ≤ 2 * M53 * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(151 / 32 : ℝ)) * X T ^ 2) := by
        have hp1 : (1 : ℝ) ≤ ν ^ (-(1 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
        have hp2 : ν ^ (-(137 / 32 : ℝ)) ≤ ν ^ (-(151 / 32 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
        have h1 : normH3Pipe Lz u_in ≤ ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in := le_mul_of_one_le_left hu0_nn hp1
        have h2 : ν ^ (-(137 / 32 : ℝ)) * X T ^ 2 ≤ ν ^ (-(151 / 32 : ℝ)) * X T ^ 2 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)
        linarith only [hE0z_M53, hwh2_M53, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M53), mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ M53)]
      -- Note `2 * C_hi ≤ M53` since `C_s4 ≥ 5 C0 C4 ≥ 5 C_hi`!
      have h2Cpde : 2 * C_hi ≤ M53 := by
        have : 2 * C_hi ≤ C_cat := by dsimp only [C_cat]; nlinarith only [hC0_ge1, hCpde_le_C0, hC4_ge1]
        exact this.trans (hCcat_Cs4.trans hCs4_M53)
      have h1 := mul_le_mul hLinf_M53 hv1_M53 hn_v_LinfH1 (by positivity)
      have h2 := mul_le_mul hEzwh hv1_M53 hn_v_LinfH1 (by positivity)
      calc ν ^ (17 / 16 : ℝ) * (C_hi * (v_LinfLinf * v_LinfH1 + (E0z2 + wh_H2) * v_LinfH1))
          = C_hi * (ν ^ (17 / 16 : ℝ) * (v_LinfLinf * v_LinfH1) + ν ^ (17 / 16 : ℝ) * ((E0z2 + wh_H2) * v_LinfH1)) := by ring
        _ ≤ C_hi * (ν ^ (17 / 16 : ℝ) * ((M53 * ν ^ (-(53 / 32 : ℝ)) * X T) * (M53 * ν ^ (-(5 / 4 : ℝ)) * X T)) +
            ν ^ (17 / 16 : ℝ) * ((2 * M53 * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(151 / 32 : ℝ)) * X T ^ 2)) * (M53 * ν ^ (-(5 / 4 : ℝ)) * X T))) := by
            exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hν0.le _))
              (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hν0.le _))) (by linarith only [hChi_ge1])
        _ ≤ (2 * C_hi) * (ν ^ (17 / 16 : ℝ) * (M53 * ν ^ (-(53 / 32 : ℝ)) * X T) * (M53 * ν ^ (-(5 / 4 : ℝ)) * X T) +
            ν ^ (17 / 16 : ℝ) * (M53 * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(151 / 32 : ℝ)) * X T ^ 2)) * (M53 * ν ^ (-(5 / 4 : ℝ)) * X T)) := by
            have hpos1 : 0 ≤ C_hi * (ν ^ (17 / 16 : ℝ) * (M53 * ν ^ (-(53 / 32 : ℝ)) * X T) * (M53 * ν ^ (-(5 / 4 : ℝ)) * X T)) := by positivity
            linarith only [hpos1]
        _ ≤ M53 * _ := mul_le_mul_of_nonneg_right h2Cpde (by positivity)))
  -- Assemble all conclusions with `Cstar`!
  have hX_cl : X T ≤ normH3Pipe Lz u_in + Cstar * (ν ^ (-(135 / 32 : ℝ)) * X T ^ 2 +
      ν ^ (-(57 / 16 : ℝ)) * normH3Pipe Lz u_in * X T + ν ^ (-(233 / 32 : ℝ)) * X T ^ 3) := by
    dsimp only [X]
    have hstep : h_L2H2 T + ν * dth_L2L2 T + ν ^ (17 / 16 : ℝ) * h_LinfL2 T ≤
        Cstar * (ν ^ (-(135 / 32 : ℝ)) * X T ^ 2 + ν ^ (-(57 / 16 : ℝ)) * normH3Pipe Lz u_in * X T +
          ν ^ (-(233 / 32 : ℝ)) * X T ^ 3) :=
      h53.trans (mul_le_mul_of_nonneg_right hCstar_ge_C53 (by positivity))
    dsimp only [X] at hstep; linarith only [hstep]
  have hE0h_cl : E0h T ≤ Cstar * normH3Pipe Lz u_in + Cstar * ν ^ (-(105 / 32 : ℝ)) * X T ^ 2 := by
    have hC3 : C_s4 ^ 3 ≤ Cstar := (by dsimp only [C_51]; nlinarith only [(one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 2), (one_le_pow₀ hCs4_ge1 : (1 : ℝ) ≤ C_s4 ^ 3)] : C_s4 ^ 3 ≤ C_51).trans hCstar_ge_C51
    have h1 := h51_E0h.trans (mul_le_mul_of_nonneg_right hC3 (by positivity))
    linarith only [h1]
  have hE0z_Cstar : E0z2 ≤ Cstar * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(137 / 32 : ℝ)) * X T ^ 2) :=
    hE0z_M53.trans (mul_le_mul_of_nonneg_right (max_le hCstar_ge_Cs4 (max_le hCstar_ge_C51 hCstar_ge_C52)) (by positivity))
  have hwh2_Cstar : wh_H2 ≤ Cstar * (normH3Pipe Lz u_in + ν ^ (-(151 / 32 : ℝ)) * X T ^ 2) :=
    hwh2_M53.trans (mul_le_mul_of_nonneg_right (max_le hCstar_ge_Cs4 (max_le hCstar_ge_C51 hCstar_ge_C52)) (by positivity))
  refine ⟨hX_cl, hE0h_cl, ?_⟩
  intro t ht
  obtain ⟨hp2, hp3, hp4, hp5, hp6⟩ := hpt t ht
  have hp1 : Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ v_LinfH1 := by
    have hcont := fluctuation_normH1_continuousOn (μ := μ) hLz hsol hTm.2
    have hbdd : BddAbove ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    have hu1 : InH1Pipe Lz (u t) := (hsol.2.1 t ht.1 (ht.2.trans_lt hTm.2)).1.1
    have hnz1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hLz hu1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hLz hu1 i⟩⟩
    have heq_w : Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) = normH1Pipe Lz (w t) := by
      dsimp only [w]; unfold fluctuation; rw [normH1Pipe_smul hLz _ hnz1, abs_of_pos (Real.exp_pos _)]
    rw [heq_w]
    exact le_csSup hbdd ⟨t, ht, rfl⟩
  refine ⟨hp1.trans (hv1_s4.trans (by gcongr)),
    hp2.trans (hH2_s4.trans (by gcongr)), hp3, hp4.trans hE0z_Cstar,
    hp5.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hv1_s4.trans (by gcongr)) le_rfl) hE0z_Cstar) (by positivity)),
    hp6.trans (mul_le_mul (show 100 ≤ C_hi by linarith only [hChi_6400]) (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hwh2_Cstar hE0z_Cstar) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (hLinf_s4.trans (by gcongr)) (Real.exp_pos _).le)) (by positivity) (by linarith only [hChi_ge1]))⟩

end PipePoiseuille
