-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.All
public import PipePoiseuille.Proofs.ZeroModes
public import PipePoiseuille.Proofs.ConvectionSplit
public import PipePoiseuille.Proofs.KineticEnergy
public import PipePoiseuille.Proofs.KineticDataBuild
public import PipePoiseuille.Proofs.StokesDataBuild
public import PipePoiseuille.Proofs.Theorem11Main
public import PipePoiseuille.Proofs.ForcedTransfer
public import PipePoiseuille.Proofs.ForcedContinuation
public import PipePoiseuille.Proofs.LiftPairing
public import PipePoiseuille.Proofs.Section5Nonlinear
public import PipePoiseuille.Proofs.LowProductsBuild
public import PipePoiseuille.Proofs.DiskTestsBuild

/-!
# Proof of Theorem 1.3 (`thm:H1`): Pure-`H¹` Nonlinear Stability (`β = 45/8`)

Combines Theorem 1.1(ii) (`theorem_1_1_at_cStar`), Proposition D.1 (`prop_4_7_H1_spacetime_derivation`),
Route 1 nonlinear closure (`route1_nonlinear_derivation`, `route1_bootstrap_closure_algebra`), and
`continuity_bootstrap_coupled` into the conditional proof of Theorem 1.3 (`theorem_1_3_proof`).
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set

/-! ## Helper: Pure-`H¹` Closed A Priori Estimates on `[0, Tmax)` -/

/-- Combined spatial and disk elliptic constant for Theorem 1.3. -/
noncomputable def K_low (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max (lowSpatialConst Lz) (max (diskTestsConst Lz hL HL) (1 + Real.sqrt Lz))

noncomputable def C_low (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max HL.C_pde (16 * (8 * K_low Lz hL HL ^ 3) ^ 3)

noncomputable def δ_low (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  1 / (8 * K_low Lz hL HL ^ 3)

lemma K_low_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ K_low Lz hL HL :=
  (lowSpatialConst_ge_one Lz).trans (le_max_left _ _)

lemma δ_low_pos (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    0 < δ_low Lz hL HL := by
  have hK : 0 < K_low Lz hL HL := lt_of_lt_of_le one_pos (K_low_ge_one Lz hL HL)
  unfold δ_low; positivity

lemma diskConstants_low (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    DiskConstants (K_low Lz hL HL) (C_low Lz hL HL) (δ_low Lz hL HL) := by
  have hK := K_low_ge_one Lz hL HL
  have hpos : (0 : ℝ) < 8 * K_low Lz hL HL ^ 3 := by positivity
  refine ⟨hK, ?_, le_max_right _ _⟩
  unfold δ_low; rw [mul_one_div_cancel hpos.ne']

/-- Combine the disk dissipation estimates with the bound on the quadratic forcing. -/
private lemma route1_disk_bounds {K C δ ν a P R E F : ℝ}
    (hk : DiskConstants K C δ) (hn : 0 < ν) (hn1 : ν ≤ 1)
    (ha : 0 ≤ a) (hP : 0 ≤ P) (hsrc : F ≤ ν ^ (-(1 / 2 : ℝ)) * (K * P))
    (hr₀ : R ≤ 8 * K ^ 3 * (a + ν ^ (-(1 / 2 : ℝ)) * F))
    (hstreak : E ≤ 8 * K ^ 3 * (a + ν ^ (-(1 / 2 : ℝ)) * (ν ^ (-(1 / 2 : ℝ)) * R + F))) :
    R ≤ C * (a + ν ^ (-(1 : ℝ)) * P) ∧
    E ≤ C * (ν ^ (-(1 : ℝ)) * a + ν ^ (-(2 : ℝ)) * P) := by
  let M := 8 * K ^ 3
  have hM : 1 ≤ M := by unfold M; linarith only [one_le_pow₀ hk.1 (n := 3)]
  have hhalf : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) = ν ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hn]; norm_num
  have hz₀ : E ≤ M * (a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 / 2 : ℝ)) * F) :=
    hstreak.trans_eq (by rw [← hhalf]; unfold M; ring)
  have hsource := mul_le_mul_of_nonneg_left hsrc (Real.rpow_nonneg hn.le (-(1 / 2 : ℝ)))
  rw [← mul_assoc, hhalf] at hsource
  have hroll := hr₀.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsource) (zero_le_one.trans hM))
  have hz := hz₀.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsource) (zero_le_one.trans hM))
  have hpow : ν ^ (-(1 : ℝ)) * ν ^ (-(1 : ℝ)) = ν ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hn]; norm_num
  have hKM : K ≤ M := by
    have h₀ : K ≤ K ^ 3 := le_self_pow₀ hk.1 (by decide)
    unfold M
    linarith only [h₀,hk.1]
  have hC : 4 * M ^ 2 * K ≤ C := by
    have h₀ := mul_le_mul_of_nonneg_left hKM (by positivity : 0 ≤ M ^ 2)
    have hcM2' : 16 * M ^ 3 ≤ C := hk.2.2
    linarith only [h₀,hcM2',show 0 ≤ M ^ 3 by positivity]
  have hK := hk.1
  have hK0 := zero_le_one.trans hK
  let Y := a + ν ^ (-(1 : ℝ)) * (K * P)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hY : Y ≤ K * (a + ν ^ (-(1 : ℝ)) * P) := by
    unfold Y
    linarith only [le_mul_of_one_le_left ha hK]
  refine ⟨hroll.trans ((mul_le_mul_of_nonneg_left hY (zero_le_one.trans hM)).trans ?_), ?_⟩
  · have hMC : M * K ≤ C := (mul_le_mul_of_nonneg_right
      (show M ≤ 4 * M ^ 2 by nlinarith only [hM]) hK0).trans hC
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMC (by positivity)
  have hnv : 1 ≤ ν ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; exact one_le_inv₀ hn |>.mpr hn1
  have h₁ : Y ≤ ν ^ (-(1 : ℝ)) * Y := le_mul_of_one_le_left hy hnv
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ ν ^ (-(1 : ℝ)) * Y) hM
  have h₃ : ν ^ (-(1 : ℝ)) * R ≤ ν ^ (-(1 : ℝ)) * (M * Y) :=
    mul_le_mul_of_nonneg_left hroll (by positivity)
  have h₄ : a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 : ℝ)) * (K * P) ≤ 4 * M * (ν ^ (-(1 : ℝ)) * Y) := by
    rw [show a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 : ℝ)) * (K * P) = Y + ν ^ (-(1 : ℝ)) * R by unfold Y; ring]
    linarith only [h₁,h₂,h₃,hy]
  refine hz.trans ((mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hM)).trans ?_)
  rw [← hpow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 4 * M ^ 2 * ν ^ (-(1 : ℝ)))]

set_option maxHeartbeats 900000 in
lemma route1_step_on_interval (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : LowInputs Lz hLz)
    {ν C_lin : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz) (hClin : 1 ≤ C_lin)
    (hker2 : ∀ (s : ℂ), -2 * muOf hCWZ Lz ν ≤ s.re → ∀ (v : Space3 → Space3C),
      IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    (hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -muOf hCWZ Lz ν ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ C_lin * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ C_lin * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g)
    {Tmax : ℝ} {u_in : Space3 → Space3}
    {u : ℝ → Space3 → Space3} {P : ℝ → Space3 → ℝ}
    (hsol : IsStrongPertNSSolOn Lz ν u_in Tmax u P) :
    let μ := muOf hCWZ Lz ν
    let c_mu := max 1 (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
    let C_L := C_low Lz hLz hPDE.toLinearInputs
    let δ_L := δ_low Lz hLz hPDE.toLinearInputs
    let C0 := max (max (max 28 C_L) (stokesConst Lz hLz hPDE.toLinearInputs) * C_lin) c_mu
    let C_p47_1 := (4 * C0 ^ 4) ^ (1 / 2 : ℝ)
    let C_p47_2 := (4 * C0 ^ 3 * C_p47_1 ^ 2) ^ (1 / 2 : ℝ)
    let M := max C0 (max C_p47_1 C_p47_2)
    let C1 := 4 * M ^ 5
    ∃ (Y E0h : ℝ → ℝ),
      ContinuousOn Y (Ico 0 Tmax) ∧ ContinuousOn E0h (Ico 0 Tmax) ∧
      Y 0 = normH1Pipe Lz u_in ∧ E0h 0 ≤ C1 * normH1Pipe Lz u_in ∧
      (∀ T ∈ Ico 0 Tmax, 0 ≤ Y T ∧ 0 ≤ E0h T) ∧
      ∀ T ∈ Ioo (0 : ℝ) Tmax, E0h T ≤ δ_L * ν →
        (Y T ≤ normH1Pipe Lz u_in + C1 * (ν ^ (-(45 / 8 : ℝ)) * Y T ^ 2 +
            ν ^ (-(187 / 48 : ℝ)) * normH1Pipe Lz u_in * Y T + ν ^ (-(481 / 48 : ℝ)) * Y T ^ 3) ∧
         E0h T ≤ C1 * (normH1Pipe Lz u_in + ν ^ (-(49 / 8 : ℝ)) * Y T ^ 2) ∧
         ∀ t ∈ Icc (0 : ℝ) T,
           Real.exp (μ * t) * normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C1 * ν ^ (-(33 / 16 : ℝ)) * Y T ∧
           Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C1 * ν ^ (-(131 / 48 : ℝ)) * Y T ∧
           Real.exp (c0Const * ν * t) * normH1Disk (zeroModeHoriz Lz (u t)) ≤ E0h T ∧
           Real.exp (c0Const * ν * t) * normH1Disk (zeroModeAxial Lz (u t)) ≤
             C1 * (ν ^ (-(1 : ℝ)) * normH1Pipe Lz u_in + ν ^ (-(57 / 8 : ℝ)) * Y T ^ 2) ∧
           normH1Pipe Lz (u t) ≤ C_L * (C1 * ν ^ (-(131 / 48 : ℝ)) * Y T + E0h T +
             C1 * (ν ^ (-(1 : ℝ)) * normH1Pipe Lz u_in + ν ^ (-(57 / 8 : ℝ)) * Y T ^ 2))) := by
  intro μ c_mu C_L δ_L C0 C_p47_1 C_p47_2 M C1
  have hν1 : ν ≤ 1 := (hν.trans_lt (nu0Of_pos_and_lt_one hCWZ hLz hPDE.toLinearInputs).2).le
  have hnu := nu0_properties hCWZ hLz hPDE.toLinearInputs hν0 hν (l := 2 * Real.pi / Lz) (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hLz)])
  have hc0_pos : 0 < c0Const := (c0Const_pos_and_lt hPDE.toLinearInputs).1
  have hμ_pos : 0 < μ := by
    dsimp only [μ, muOf]; exact mul_pos (cStarOf_pos hCWZ) (Real.rpow_pos_of_pos (div_pos hν0 hLz) _)
  have hμ_le_half : μ ≤ 1 / 2 := hnu.2.2.1
  have hc0_le : c0Const ≤ 1 / 4 :=
    mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1)
  have hc0ν_le : c0Const * ν ≤ μ := hnu.2.2.2.1
  have hMrz_ge1 : 1 ≤ C_lin * ν ^ (-(33 / 16 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hMfull_ge1 : 1 ≤ C_lin * ν ^ (-(37 / 16 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  -- The forcing norm and roll energy enter the coupled bootstrap.
  let K_L := K_low Lz hLz hPDE.toLinearInputs
  have hKdisk : DiskConstants K_L C_L δ_L := diskConstants_low Lz hLz hPDE.toLinearInputs
  have hCL_ge : hPDE.C_pde ≤ C_L := le_max_left _ _
  have hCL_large : 6400 ≤ C_L := hPDE.constant_large.trans hCL_ge
  let h_L2L2 : ℝ → ℝ := lowForcingNorm Lz μ u
  let E0h : ℝ → ℝ := zeroRollEnergy Lz ν c0Const u
  have hc1 : ContinuousOn h_L2L2 (Ico 0 Tmax) := lowForcingNorm_continuousOn hLz hμ_pos.le hsol
  have hroll_props := zeroRollEnergy_properties hLz hν0 hc0_pos.le hsol
  have hc2 : ContinuousOn E0h (Ico 0 Tmax) := hroll_props.1
  have h01 : h_L2L2 0 = 0 := lowForcingNorm_zero Lz μ u
  have h02 : E0h 0 ≤ C_L * normH1Pipe Lz u_in := by
    have hLz_le_K : Lz ^ (-(1 / 2 : ℝ)) ≤ K_L := by
      have h1 : Lz ^ (-(1 / 2 : ℝ)) ≤ 2 + Lz ^ (-(1 / 2 : ℝ)) := by linarith
      have h2 : 2 + Lz ^ (-(1 / 2 : ℝ)) ≤ diskTestsConst Lz hLz hPDE.toLinearInputs :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans le_rfl)))
      exact h1.trans (h2.trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hK_le_CL : K_L ≤ C_L := by
      have hK1 := K_low_ge_one Lz hLz hPDE.toLinearInputs
      have h1 : K_L ≤ 8 * K_L ^ 3 := by linarith [le_self_pow₀ hK1 (by decide : 3 ≠ 0)]
      have h2 : 8 * K_L ^ 3 ≤ (8 * K_L ^ 3) ^ 3 := le_self_pow₀ (by linarith) (by decide : 3 ≠ 0)
      linarith [hKdisk.2.2]
    exact hroll_props.2.1.trans (mul_le_mul_of_nonneg_right (hLz_le_K.trans hK_le_CL) (normH1Pipe_nonneg _ _))
  have hnn : ∀ T ∈ Ico 0 Tmax, 0 ≤ h_L2L2 T ∧ 0 ≤ E0h T := fun T _ =>
    ⟨lowForcingNorm_nonneg Lz μ u T, zeroRollEnergy_nonneg Lz ν c0Const u T⟩
  let Y : ℝ → ℝ := fun T => normH1Pipe Lz u_in + h_L2L2 T
  have hC0_ge1 : 1 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have hCpde_le_C0 : C_L ≤ C0 :=
    ((le_max_right 28 C_L).trans (le_max_left _ _)).trans
      ((le_mul_of_one_le_right (by positivity) hClin).trans (le_max_left _ _))
  have hStokes_le_C0 : stokesConst Lz hLz hPDE.toLinearInputs ≤ C0 :=
    (le_max_right _ _).trans
      ((le_mul_of_one_le_right
        ((by linarith only [stokesConst_ge_one Lz hLz hPDE.toLinearInputs] :
            0 ≤ stokesConst Lz hLz hPDE.toLinearInputs).trans (le_max_right _ _)) hClin).trans
        (le_max_left _ _))
  have hM_ge1 : 1 ≤ M := hC0_ge1.trans (le_max_left _ _)
  have hC0_le_M : C0 ≤ M := le_max_left _ _
  have hCp47_1_M : C_p47_1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hCp47_2_M : C_p47_2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM_le_C1 : M ≤ C1 := by
    have hM4 : (1 : ℝ) ≤ M ^ 4 := one_le_pow₀ hM_ge1
    dsimp only [C1]; nlinarith only [hM_ge1, hM4]
  have hM3_le_C1 : M ^ 3 ≤ C1 := by
    have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM_ge1
    have hM3 : (1 : ℝ) ≤ M ^ 3 := one_le_pow₀ hM_ge1
    dsimp only [C1]; nlinarith only [hM2, hM3]
  have hCpde_M : C_L ≤ M := hCpde_le_C0.trans hC0_le_M
  have hCpde_C1 : C_L ≤ C1 := hCpde_M.trans hM_le_C1
  have hY_cont : ContinuousOn Y (Ico 0 Tmax) := continuousOn_const.add hc1
  have hY0 : Y 0 = normH1Pipe Lz u_in := by dsimp only [Y]; rw [h01, add_zero]
  have hE0h0 : E0h 0 ≤ C1 * normH1Pipe Lz u_in :=
    h02.trans (mul_le_mul_of_nonneg_right hCpde_C1 (normH1Pipe_nonneg _ _))
  have hnn_YE : ∀ T ∈ Ico 0 Tmax, 0 ≤ Y T ∧ 0 ≤ E0h T := fun T hTm =>
    ⟨add_nonneg (normH1Pipe_nonneg _ _) (hnn T hTm).1, (hnn T hTm).2⟩
  refine ⟨Y, E0h, hY_cont, hc2, hY0, hE0h0, hnn_YE, ?_⟩
  intro T hTm hE0h_small
  have hTm_ico : T ∈ Ico 0 Tmax := ⟨hTm.1.le, hTm.2⟩
  have hYT_nn : 0 ≤ Y T := (hnn_YE T hTm_ico).1
  have hu1_nn : 0 ≤ normH1Pipe Lz u_in := normH1Pipe_nonneg _ _
  let E0z1 : ℝ := zeroStreakEnergy Lz ν c0Const u T
  have hE0z1_nn : 0 ≤ E0z1 := zeroStreakEnergy_nonneg _ _ _ _ _
  set w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
  set vrz_L2 := timeL2 T (fun s => normL2Pipe Lz (compR_R (w s))) +
    timeL2 T (fun s => normL2Pipe Lz (fun x => w s x 2))
  set v_L2 := timeL2 T (fun s => normL2Pipe Lz (w s))
  set v_LinfL2 := sSup ((fun s => normL2Pipe Lz (w s)) '' Icc 0 T)
  set gradv_L2 := timeL2 T (fun s => normGradL2Pipe Lz (w s))
  set E0 := Real.sqrt (2 * (v_LinfL2 ^ 2 + ν * gradv_L2 ^ 2))
  set v_LinfH1 := sSup ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T)
  set v_L2H2 := timeL2 T (fun s => normH2Pipe Lz (w s))
  set E1 := Real.sqrt (v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2)
  have hE0_nn : 0 ≤ E0 := Real.sqrt_nonneg _
  have hgrad_nn : 0 ≤ gradv_L2 := ENNReal.toReal_nonneg
  have hE1_nn : 0 ≤ E1 := Real.sqrt_nonneg _
  have hvrz_nn : 0 ≤ vrz_L2 := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hv2_nn : 0 ≤ v_L2 := ENNReal.toReal_nonneg
  have hgrad_E0 : ν ^ (1 / 2 : ℝ) * gradv_L2 ≤ E0 := by
    apply le_of_sq_le_sq _ hE0_nn
    rw [mul_pow, ← Real.rpow_natCast (ν ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hν0.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    dsimp only [E0]
    rw [Real.sq_sqrt (by positivity)]
    have h1 : 0 ≤ v_LinfL2 ^ 2 := sq_nonneg v_LinfL2
    have h2 : 0 ≤ ν * gradv_L2 ^ 2 := mul_nonneg hν0.le (sq_nonneg gradv_L2)
    linarith only [h1, h2]
  have hE0_grad : gradv_L2 ≤ ν ^ (-(1 / 2 : ℝ)) * E0 := by
    have h1 := mul_le_mul_of_nonneg_left hgrad_E0 (Real.rpow_nonneg hν0.le (-(1 / 2 : ℝ)))
    rw [← mul_assoc, ← Real.rpow_add hν0, neg_add_cancel, Real.rpow_zero, one_mul] at h1
    exact h1
  have hE1_H2 : v_L2H2 ≤ ν ^ (-(1 / 2 : ℝ)) * E1 := by
    have h1 : ν ^ (1 / 2 : ℝ) * v_L2H2 ≤ E1 := by
      apply le_of_sq_le_sq _ hE1_nn
      rw [mul_pow, ← Real.rpow_natCast (ν ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hν0.le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      dsimp only [E1]; rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg v_LinfH1]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hν0.le (-(1 / 2 : ℝ)))
    rw [← mul_assoc, ← Real.rpow_add hν0, neg_add_cancel, Real.rpow_zero, one_mul] at h2
    exact h2
  have hE1_H1 : ∀ t ∈ Icc (0 : ℝ) T, normH1Pipe Lz (w t) ≤ E1 := fun t ht => by
    have hcont := fluctuation_normH1_continuousOn (μ := μ) hLz hsol hTm.2
    have hbdd : BddAbove ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (mul_nonneg hν0.le (sq_nonneg _))))
  obtain ⟨H, p, q, r, hforcing, hslices, hlow, hpt_H1⟩ :=
    build_low_products (K := K_L) hLz hν0 hμ_pos.le hc0_pos.le hsol hTm
      (le_max_left _ _) hE0_grad hE1_H1 hE1_H2 (hroll_props.2.2.1 T hTm) (hroll_props.2.2.2 T hTm)
  have hH_slices : ∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) T →
      ∀ᵐ x ∂pipeMeasure Lz, H s x = nonZeroAxialR Lz (weightedConvection μ s (u s)) x := by
    filter_upwards [hslices] with s hs hs_mem
    simp only [hs_mem, ↓reduceIte] at hs
    obtain ⟨_, _, _, _, _, _, hx⟩ := hs
    exact hx.mono fun _ h => h.1
  have hkin_raw := build_kinetic_data_none (μ := μ) (K := 1) (C := C_L) (a := Y T) (B := vrz_L2 ^ 2) (H := Y T)
    hLz hν0 hμ_pos.le hsol hTm le_rfl (by linarith only [hCL_large]) 1 le_rfl
    (by rw [one_mul]; exact (normL2Pipe_le_normH1Pipe u_in).trans (le_add_of_nonneg_right (hnn T hTm_ico).1))
    hYT_nn (F_sig := H) (by rw [← hforcing]; exact le_add_of_nonneg_left hu1_nn) hH_slices
  have hkin : KineticData (kineticSlabLaw Lz μ T u P none) (some 1) C_L ν μ (Y T) v_L2 (vrz_L2 ^ 2) (Y T) (E0 ^ 2) := by
    have hE0_sq : E0 ^ 2 = 2 * (v_LinfL2 ^ 2 + ν * gradv_L2 ^ 2) := Real.sq_sqrt (by positivity)
    rwa [hE0_sq]
  have hresponse := build_forced_response hPDE.toLinearInputs hν0 hμ_pos hμ_le_half hres2 hsol hTm hslices
  have hμ_le_C0 : μ ≤ C0 * ν ^ (1 / 2 : ℝ) := by
    have h1 : μ = (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ))) * ν ^ (1 / 2 : ℝ) := by
      dsimp only [μ, muOf]; rw [Real.div_rpow hν0.le hLz.le, div_eq_mul_inv, ← Real.rpow_neg hLz.le]; ring
    rw [h1]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hν0.le _)
  obtain ⟨hP_rz, hP_v⟩ := transfer_H1 hPDE.toLinearInputs hμ_le_half hu1_nn (hnn T hTm_ico).1
    hMfull_ge1 hMrz_ge1 (le_max_left 28 C_L) hν0
    (hker2 ((-μ : ℝ) : ℂ) (by rw [Complex.ofReal_re]; linarith only [hμ_pos])) hforcing hresponse hres2
  have hC_pl : max 28 C_L * C_lin ≤ C0 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hClin)).trans (le_max_left _ _)
  have hrz_C0 : vrz_L2 ≤ C0 * ν ^ (-(33 / 16 : ℝ)) * Y T :=
    (by linarith only [hP_rz] : vrz_L2 ≤ (max 28 C_L * C_lin) * ν ^ (-(33 / 16 : ℝ)) * Y T).trans (by gcongr)
  have hv_C0 : v_L2 ≤ C0 * ν ^ (-(37 / 16 : ℝ)) * Y T :=
    (by linarith only [hP_v] : v_L2 ≤ (max 28 C_L * C_lin) * ν ^ (-(37 / 16 : ℝ)) * Y T).trans (by gcongr)
  have heq := kinetic_equation (μ := μ) hLz hsol hTm.2
  have hL1 := kinetic_energy hν0 hμ_pos.le (sq_nonneg _) hv2_nn hYT_nn hkin (heq none (by simp [axialOrTemporal]))
    (fun _ hp => Option.some.inj hp ▸ forced_lift hresponse) (by simp)
  have hL2_raw := stokes_energy_H1_direct hLz hPDE.toLinearInputs hν0 hν1 hμ_pos.le hμ_le_half hsol hTm hH_slices
  have hL2 : E1 ^ 2 ≤ stokesConst Lz hLz hPDE.toLinearInputs *
      (Y T ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 + ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y T ^ 2) := by
    dsimp only [E1]; rw [Real.sq_sqrt (by positivity)]
    dsimp only [Y, h_L2L2]; rw [hforcing]
    exact hL2_raw
  -- Proposition D.1 (`E0 ≤ C_p47_1 ν^{-33/16} Y`, `E1 ≤ C_p47_2 ν^{-131/48} Y`)
  obtain ⟨hE0_bd, hE1_bd⟩ := prop_4_7_H1_spacetime_derivation hν0 hν1 hYT_nn hC0_ge1 hμ_le_C0
    hvrz_nn hv2_nn hE0_nn hgrad_nn hE1_nn
    hrz_C0 hv_C0
    (hL1.trans (mul_le_mul_of_nonneg_right hCpde_le_C0 (by
      exact add_nonneg (by positivity) (mul_nonneg hYT_nn hv2_nn)))) hgrad_E0
    (hL2.trans (mul_le_mul_of_nonneg_right hStokes_le_C0 (by positivity)))
  have hE0_M : E0 ≤ M * ν ^ (-(33 / 16 : ℝ)) * Y T := hE0_bd.trans (by gcongr)
  have hE1_M : E1 ≤ M * ν ^ (-(131 / 48 : ℝ)) * Y T := hE1_bd.trans (by gcongr)
  -- Route 1 nonlinear derivation (`route1_nonlinear_derivation`)
  have hsum := hforcing.le.trans (integrate_interactions hLz hTm.2 hsol hslices)
  have hk2 : 2 * K_L ^ 2 ≤ C_L := by
    have hk3 : K_L ≤ 8 * K_L ^ 3 := by
      linarith only [le_self_pow₀ hKdisk.1 (by decide : (3 : ℕ) ≠ 0), hKdisk.1]
    have h4 : K_L ^ 2 ≤ (8 * K_L ^ 3) ^ 3 := by
      have h := hKdisk.1
      exact (show K_L ^ 2 ≤ K_L ^ 3 by gcongr; norm_num).trans (by gcongr)
    linarith only [hKdisk.2.2, h4, sq_nonneg K_L]
  obtain ⟨_, hf', hs_hL2⟩ := low_products_bound hν0 hKdisk.1 hk2 hE0_nn
    hE1_nn (hnn T hTm_ico).2 hE0z1_nn hlow hμ_pos.le hslices hsum
  have hsmall : 8 * K_L ^ 3 * E0h T ≤ ν := by
    have hK := hKdisk.1
    calc
      _ ≤ 8 * K_L ^ 3 * (δ_L * ν) := mul_le_mul_of_nonneg_left hE0h_small (by positivity)
      _ ≤ ν := by rw [← mul_assoc]; exact mul_le_of_le_one_left hν0.le hKdisk.2.1
  obtain ⟨hr₀, hz₀⟩ := disk_H1_dissipation (K := K_L) hLz hPDE.toLinearInputs hν0 hc0_pos.le
    hc0_le hc0ν_le hsol hTm ((le_max_left _ _).trans (le_max_right _ _)) hslices hsmall
  obtain ⟨hs_E0h, hs_E0z⟩ := route1_disk_bounds hKdisk hν0 hν1 hu1_nn (by positivity) hf' hr₀ hz₀
  rw [← mul_assoc (ν ^ (-(1 : ℝ)))] at hs_E0h
  rw [← mul_assoc (ν ^ (-(2 : ℝ)))] at hs_E0z
  obtain ⟨hr1_E0h, hr1_E0z, hr1_hL2⟩ := route1_nonlinear_derivation hν0 hν1 hu1_nn hYT_nn hM_ge1
    hE0_nn hE1_nn hE0_M hE1_M
    (hs_E0h.trans (mul_le_mul_of_nonneg_right hCpde_M (by positivity)))
    (hs_E0z.trans (mul_le_mul_of_nonneg_right hCpde_M (by positivity)))
    (hs_hL2.trans (mul_le_mul_of_nonneg_right hCpde_M (by have := (hnn T hTm_ico).2; positivity)))
  have hY_cl : Y T ≤ normH1Pipe Lz u_in + C1 * (ν ^ (-(45 / 8 : ℝ)) * Y T ^ 2 +
      ν ^ (-(187 / 48 : ℝ)) * normH1Pipe Lz u_in * Y T + ν ^ (-(481 / 48 : ℝ)) * Y T ^ 3) := by
    dsimp only [Y, C1]; linarith only [hr1_hL2]
  have hE0h_cl : E0h T ≤ C1 * (normH1Pipe Lz u_in + ν ^ (-(49 / 8 : ℝ)) * Y T ^ 2) :=
    hr1_E0h.trans (mul_le_mul_of_nonneg_right hM3_le_C1 (by positivity))
  have hE0z_cl : E0z1 ≤ C1 * (ν ^ (-(1 : ℝ)) * normH1Pipe Lz u_in + ν ^ (-(57 / 8 : ℝ)) * Y T ^ 2) :=
    hr1_E0z.trans (mul_le_mul_of_nonneg_right hM3_le_C1 (by positivity))
  have hE0_C1 : E0 ≤ C1 * ν ^ (-(33 / 16 : ℝ)) * Y T := hE0_M.trans (by gcongr)
  have hE1_C1 : E1 ≤ C1 * ν ^ (-(131 / 48 : ℝ)) * Y T := hE1_M.trans (by gcongr)
  refine ⟨hY_cl, hE0h_cl, ?_⟩
  intro t ht
  have hp3 := hroll_props.2.2.1 T hTm t ht
  have hp4 := hroll_props.2.2.2 T hTm t ht
  have h1s_le_CL : 1 + Real.sqrt Lz ≤ C_L := by
    have h1 : 1 + Real.sqrt Lz ≤ K_L := (le_max_right _ _).trans (le_max_right _ _)
    have hK1 := K_low_ge_one Lz hLz hPDE.toLinearInputs
    have h2 : K_L ≤ 8 * K_L ^ 3 := by linarith [le_self_pow₀ hK1 (by decide : 3 ≠ 0)]
    have h3 : 8 * K_L ^ 3 ≤ (8 * K_L ^ 3) ^ 3 := le_self_pow₀ (by linarith) (by decide : 3 ≠ 0)
    linarith [hKdisk.2.2]
  have hp5 : normH1Pipe Lz (u t) ≤ C_L * (E1 + E0h T + E0z1) :=
    (hpt_H1 t ht).trans (mul_le_mul_of_nonneg_right h1s_le_CL (by have := (hnn T hTm_ico).2; positivity))
  have hp1 : Real.exp (μ * t) * normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ E0 := by
    have hcont := fluctuation_normL2_continuousOn (μ := μ) hLz hsol hTm.2
    have hbdd : BddAbove ((fun s => normL2Pipe Lz (w s)) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    have hle_sup : Real.exp (μ * t) * normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ v_LinfL2 := by
      have heq_w : Real.exp (μ * t) * normL2Pipe Lz (nonZeroAxialR Lz (u t)) = normL2Pipe Lz (w t) := by
        dsimp only [w]; unfold fluctuation; rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
      rw [heq_w]
      exact le_csSup hbdd ⟨t, ht, rfl⟩
    refine hle_sup.trans ?_
    apply le_of_sq_le_sq _ hE0_nn
    dsimp only [E0]; rw [Real.sq_sqrt (by positivity)]
    have h1 : 0 ≤ v_LinfL2 ^ 2 := sq_nonneg v_LinfL2
    have h2 : 0 ≤ ν * gradv_L2 ^ 2 := mul_nonneg hν0.le (sq_nonneg gradv_L2)
    linarith only [h1, h2]
  have hp2 : Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ E1 := by
    have hcont := fluctuation_normH1_continuousOn (μ := μ) hLz hsol hTm.2
    have hbdd : BddAbove ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    have hu1 : InH1Pipe Lz (u t) := (hsol.2.1 t ht.1 (ht.2.trans_lt hTm.2)).1.1
    have hnz1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hLz hu1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hLz hu1 i⟩⟩
    have hle_sup : Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ v_LinfH1 := by
      have heq_w : Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) = normH1Pipe Lz (w t) := by
        dsimp only [w]; unfold fluctuation; rw [normH1Pipe_smul hLz _ hnz1, abs_of_pos (Real.exp_pos _)]
      rw [heq_w]
      exact le_csSup hbdd ⟨t, ht, rfl⟩
    refine hle_sup.trans ?_
    apply le_of_sq_le_sq _ hE1_nn
    dsimp only [E1]; rw [Real.sq_sqrt (by positivity)]
    have h2 : 0 ≤ ν * v_L2H2 ^ 2 := mul_nonneg hν0.le (sq_nonneg v_L2H2)
    linarith only [h2]
  exact ⟨hp1.trans hE0_C1, hp2.trans hE1_C1, hp3, hp4.trans hE0z_cl,
    hp5.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hE1_C1 le_rfl) hE0z_cl) (by linarith only [hCL_large]))⟩

/-! ## Complete Proof of Theorem 1.3 (`thm:H1`, `β = 45/8`) -/

set_option maxHeartbeats 500000 in
theorem theorem_1_3_proof (hCWZ : CWZ2023Inputs) :
    ∃ cStar c0 : ℝ, c0 = 1/4 ∧ 0 < cStar ∧ 0 < c0 ∧
      ∀ (Lz : ℝ) (hLz : 0 < Lz) (_hPDE : LowInputs Lz hLz),
        c0 < (1 / 4 : ℝ) * lambda1Disk ∧
        ∃ ν0 ε1 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < ε1 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            ∀ u_in : Space3 → Space3, InH10SigmaPipeR Lz u_in →
              normH1Pipe Lz u_in ≤ ε1 * ν ^ (45 / 8 : ℝ) →
              ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
                IsGlobalStrongPertNSSol Lz ν u_in u P ∧
                (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
                  (∀ T > 0, StrongCompetitor Lz ν u_in T u' P') →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
                (∀ t : ℝ, 0 ≤ t →
                  normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normH1Pipe Lz u_in ∧
                  normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(131 / 48 : ℝ)) * Real.exp (-μ * t) * normH1Pipe Lz u_in ∧
                  normH1Disk (zeroModeHoriz Lz (u t)) ≤ C * ν ^ (-(1 / 2 : ℝ)) * Real.exp (-(c0 * ν * t)) * normH1Pipe Lz u_in ∧
                  normH1Disk (zeroModeAxial Lz (u t)) ≤ C * ν ^ (-(3 / 2 : ℝ)) * Real.exp (-(c0 * ν * t)) * normH1Pipe Lz u_in) := by
  refine ⟨cStarOf hCWZ, 1 / 4, rfl, cStarOf_pos hCWZ, by norm_num, ?_⟩
  intro Lz hLz hPDE
  have hc0_eq : c0Const = (1 / 4 : ℝ) := by
    unfold c0Const; rw [min_eq_right (by linarith [hPDE.lambda1_disk_gt])]; ring
  have hc0_lt : (1 / 4 : ℝ) < (1 / 4 : ℝ) * lambda1Disk := by linarith [hPDE.lambda1_disk_gt]
  refine ⟨hc0_lt, ?_⟩
  obtain ⟨C_lin, hClin, hThm11⟩ := theorem_1_1_at_cStar hCWZ Lz hLz hPDE.toLinearInputs
  have hnu0_info := nu0Of_pos_and_lt_one hCWZ hLz hPDE.toLinearInputs
  set c_mu := max 1 (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
  set C_L := C_low Lz hLz hPDE.toLinearInputs
  set δ_L := δ_low Lz hLz hPDE.toLinearInputs
  have hδL_pos : 0 < δ_L := δ_low_pos Lz hLz hPDE.toLinearInputs
  have hCL_pos : 1 ≤ C_L := le_trans (by norm_num : (1 : ℝ) ≤ 6400) (hPDE.constant_large.trans (le_max_left _ _))
  set C0 := max (max (max 28 C_L) (stokesConst Lz hLz hPDE.toLinearInputs) * C_lin) c_mu
  set C_p47_1 := (4 * C0 ^ 4) ^ (1 / 2 : ℝ)
  set C_p47_2 := (4 * C0 ^ 3 * C_p47_1 ^ 2) ^ (1 / 2 : ℝ)
  set M := max C0 (max C_p47_1 C_p47_2)
  set C1 := 4 * M ^ 5
  have hC0_ge1 : 1 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have hM_ge1 : 1 ≤ M := hC0_ge1.trans (le_max_left _ _)
  have hC1_ge1 : 1 ≤ C1 := by dsimp only [C1]; linarith only [(one_le_pow₀ hM_ge1 : (1 : ℝ) ≤ M ^ 5)]
  set ε1 := min (δ_L / (16 * C1)) (1 / (32 * C1))
  have hε1_pos : 0 < ε1 := lt_min (div_pos hδL_pos (by positivity)) (div_pos one_pos (by positivity))
  have hε1_le1 : ε1 ≤ 1 / (32 * C1) := min_le_right _ _
  have hε1_cns : ε1 ≤ δ_L / (16 * C1) := min_le_left _ _
  have hC1_ε1 : C1 * ε1 ≤ 1 / 32 := by
    have := (le_div_iff₀ (by positivity : 0 < 32 * C1)).mp hε1_le1; linarith only [this]
  have hε1_lt1 : ε1 ≤ 1 / 32 := by nlinarith only [hC1_ge1, hε1_pos, hC1_ε1]
  have heps_Y : C1 * (4 * ε1 + 2 * ε1 + 8 * ε1 ^ 2) ≤ 1 / 2 := by
    have : C1 * ε1 ^ 2 ≤ 1 / 32 := by rw [sq, ← mul_assoc]; exact (mul_le_of_le_one_right (by positivity) (by linarith only [hε1_lt1] : ε1 ≤ 1)).trans hC1_ε1
    linarith only [this, hC1_ε1]
  have heps_E : C1 * (ε1 + 4 * ε1 ^ 2) ≤ δ_L / 2 := by
    have h1 : C1 * ε1 ≤ δ_L / 16 := by
      have := (le_div_iff₀ (by positivity : 0 < 16 * C1)).mp hε1_cns; linarith only [this]
    have h2 : C1 * ε1 ^ 2 ≤ δ_L / 16 := by rw [sq, ← mul_assoc]; exact (mul_le_of_le_one_right (by positivity) (by linarith only [hε1_lt1] : ε1 ≤ 1)).trans h1
    linarith only [h1, h2, hδL_pos]
  set C_out := 2 * C1
  have hCout_pos : 0 < C_out := by positivity
  refine ⟨nu0Of hCWZ Lz, ε1, C_out, hnu0_info.1, hnu0_info.2, hε1_pos, hCout_pos, ?_⟩
  intro ν hν0 hν_le μ u_in hu10 hu_small
  have hν1 : ν ≤ 1 := (hν_le.trans_lt hnu0_info.2).le
  have hker2 : ∀ (s : ℂ), -2 * muOf hCWZ Lz ν ≤ s.re → ∀ (v : Space3 → Space3C),
      IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0 :=
    fun s hs v hv => lemma_3_4_spectral_margin hCWZ hLz hPDE.toLinearInputs hν0 hν_le s hs v hv
  have hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -muOf hCWZ Lz ν ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ C_lin * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ C_lin * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g := fun s g v hs hg hv =>
    ((hThm11 ν hν0 hν_le).2.1 s g hs hg).2 v hv
  have hboot_on : ∀ (Tmax : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
      0 < Tmax → IsStrongPertNSSolOn Lz ν u_in Tmax u P →
      ∀ a : ℝ, 0 < a → normH1Pipe Lz u_in ≤ a → a ≤ ε1 * ν ^ (45 / 8 : ℝ) →
        ∀ t ∈ Ico (0 : ℝ) Tmax,
          normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * a ∧
          normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(131 / 48 : ℝ)) * Real.exp (-μ * t) * a ∧
          normH1Disk (zeroModeHoriz Lz (u t)) ≤ C_out * ν ^ (-(1 / 2 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a ∧
          normH1Disk (zeroModeAxial Lz (u t)) ≤ C_out * ν ^ (-(3 / 2 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a ∧
          normH1Pipe Lz (u t) ≤ C_L * (C_out * ν ^ (-(131 / 48 : ℝ)) * a + C_out * ν ^ (-(1 / 2 : ℝ)) * a + C_out * ν ^ (-(3 / 2 : ℝ)) * a) := by
    intro Tmax u P hTmax hsol a ha_pos hu_le_a ha_small
    obtain ⟨Y, E0h, hYc, hEc, hY0, hE0, hnn, hstep⟩ :=
      route1_step_on_interval hCWZ hLz hPDE hν0 hν_le hClin hker2 hres2 hsol
    set b := (1 / 2 : ℝ) * δ_L * ν
    have hb_pos : 0 < b := by positivity
    have hE0_lt : E0h 0 < (3 / 2 : ℝ) * b := by
      have hpow : ν ^ (45 / 8 : ℝ) ≤ ν := by
        calc ν ^ (45 / 8 : ℝ) ≤ ν ^ (1 : ℝ) := rpow_le_rpow_of_le_one hν0 hν1 (by norm_num)
          _ = ν := Real.rpow_one ν
      have h1 : E0h 0 ≤ C1 * (ε1 * ν ^ (45 / 8 : ℝ)) :=
        hE0.trans (mul_le_mul_of_nonneg_left (hu_le_a.trans ha_small) (by linarith))
      have h2 : C1 * ε1 ≤ δ_L / 16 := by
        have := (le_div_iff₀ (by positivity : 0 < 16 * C1)).mp hε1_cns; linarith
      have h3 : C1 * (ε1 * ν ^ (45 / 8 : ℝ)) ≤ (δ_L / 16) * ν := by
        calc C1 * (ε1 * ν ^ (45 / 8 : ℝ)) = (C1 * ε1) * ν ^ (45 / 8 : ℝ) := by ring
          _ ≤ (δ_L / 16) * ν := mul_le_mul h2 hpow (Real.rpow_nonneg hν0.le _) (div_nonneg hδL_pos.le (by norm_num))
      dsimp only [b]; linarith only [h1, h3, mul_pos hδL_pos hν0]
    have hboot := continuity_bootstrap_coupled hTmax ha_pos hb_pos hYc hEc (by linarith only [hY0, hu_le_a, ha_pos]) hE0_lt
      fun T hTm hle => by
        have hYT_le : Y T ≤ 2 * a := (hle T ⟨hTm.1.le, le_rfl⟩).1
        have hET_le : E0h T ≤ 2 * b := (hle T ⟨hTm.1.le, le_rfl⟩).2
        have hYT_nn : 0 ≤ Y T := (hnn T ⟨hTm.1.le, hTm.2⟩).1
        have hET_cns : E0h T ≤ δ_L * ν := by dsimp only [b] at hET_le; linarith only [hET_le]
        obtain ⟨hY_cl, hE_cl, _⟩ := hstep T hTm hET_cns
        have hcl := route1_bootstrap_closure_algebra hν0 hν1 hC1_ge1 hε1_pos hδL_pos
          ha_pos.le ha_small hYT_nn hYT_le heps_Y heps_E
        have hY_imp : Y T ≤ (3 / 2 : ℝ) * a := by
          have h1 : normH1Pipe Lz u_in * Y T ≤ a * Y T := mul_le_mul_of_nonneg_right hu_le_a hYT_nn
          have h2 : C1 * (ν ^ (-(45 / 8 : ℝ)) * Y T ^ 2 + ν ^ (-(187 / 48 : ℝ)) * normH1Pipe Lz u_in * Y T +
              ν ^ (-(481 / 48 : ℝ)) * Y T ^ 3) ≤
              C1 * (ν ^ (-(45 / 8 : ℝ)) * Y T ^ 2 + ν ^ (-(187 / 48 : ℝ)) * a * Y T +
              ν ^ (-(481 / 48 : ℝ)) * Y T ^ 3) := by
            refine mul_le_mul_of_nonneg_left (by
              have : ν ^ (-(187 / 48 : ℝ)) * normH1Pipe Lz u_in * Y T ≤ ν ^ (-(187 / 48 : ℝ)) * a * Y T := by
                rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hν0.le _)
              linarith only [this]) (by linarith only [hC1_ge1])
          linarith only [hu_le_a, hY_cl, h2, hcl.1]
        have hE_imp : E0h T ≤ (3 / 2 : ℝ) * b := by
          have h1 : E0h T ≤ C1 * (a + ν ^ (-(49 / 8 : ℝ)) * Y T ^ 2) :=
            hE_cl.trans (mul_le_mul_of_nonneg_left (add_le_add hu_le_a le_rfl) (by linarith))
          dsimp only [b]; linarith only [h1.trans hcl.2, mul_pos hδL_pos hν0]
        exact ⟨hY_imp, hE_imp⟩
    intro t ht
    set T := (t + Tmax) / 2
    have hTm : T ∈ Ioo (0 : ℝ) Tmax := by dsimp only [T]; exact ⟨by linarith only [ht.1, ht.2], by linarith only [ht.2]⟩
    have ht_in : t ∈ Icc (0 : ℝ) T := by dsimp only [T]; exact ⟨ht.1, by linarith only [ht.2]⟩
    have hYT_le : Y T ≤ 2 * a := (hboot T ⟨hTm.1.le, hTm.2⟩).1
    have hET_le : E0h T ≤ 2 * b := (hboot T ⟨hTm.1.le, hTm.2⟩).2
    have hYT_nn : 0 ≤ Y T := (hnn T ⟨hTm.1.le, hTm.2⟩).1
    have hET_cns : E0h T ≤ δ_L * ν := by dsimp only [b] at hET_le; linarith only [hET_le]
    obtain ⟨_, hE_cl, hpt⟩ := hstep T hTm hET_cns
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hpt t ht_in
    rw [hc0_eq] at hp3 hp4
    -- `ν^{-49/8} Y^2 ≤ 4 ε1 ν^{-1/2} a ≤ ν^{-1/2} a` and `ν^{-57/8} Y^2 ≤ 4 ε1 ν^{-3/2} a ≤ ν^{-3/2} a`!
    have h49_le : ν ^ (-(49 / 8 : ℝ)) * Y T ^ 2 ≤ ν ^ (-(1 / 2 : ℝ)) * a := by
      have hY2 : Y T ^ 2 ≤ 4 * a ^ 2 := by nlinarith only [hYT_le, hYT_nn, ha_pos]
      have hprod : ν ^ (-(49 / 8 : ℝ)) * a ≤ ε1 * ν ^ (-(1 / 2 : ℝ)) := by
        calc ν ^ (-(49 / 8 : ℝ)) * a ≤ ν ^ (-(49 / 8 : ℝ)) * (ε1 * ν ^ (45 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left ha_small (Real.rpow_nonneg hν0.le _)
          _ = ε1 * (ν ^ (-(49 / 8 : ℝ)) * ν ^ (45 / 8 : ℝ)) := by ring
          _ = ε1 * ν ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hν0]; norm_num
      calc ν ^ (-(49 / 8 : ℝ)) * Y T ^ 2 ≤ 4 * (ν ^ (-(49 / 8 : ℝ)) * a) * a := by
            exact (mul_le_mul_of_nonneg_left hY2 (Real.rpow_nonneg hν0.le _)).trans_eq (by ring)
        _ ≤ 4 * (ε1 * ν ^ (-(1 / 2 : ℝ))) * a := by gcongr
        _ = (4 * ε1) * ν ^ (-(1 / 2 : ℝ)) * a := by ring
        _ ≤ 1 * ν ^ (-(1 / 2 : ℝ)) * a := by
            have : 4 * ε1 ≤ 1 := by linarith only [hε1_lt1]
            gcongr
        _ = ν ^ (-(1 / 2 : ℝ)) * a := by rw [one_mul]
    have h57_le : ν ^ (-(57 / 8 : ℝ)) * Y T ^ 2 ≤ ν ^ (-(3 / 2 : ℝ)) * a := by
      have hpow1 : ν ^ (-(1 : ℝ)) * ν ^ (-(49 / 8 : ℝ)) = ν ^ (-(57 / 8 : ℝ)) := by rw [← Real.rpow_add hν0]; norm_num
      have hpow2 : ν ^ (-(1 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) = ν ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hν0]; norm_num
      calc ν ^ (-(57 / 8 : ℝ)) * Y T ^ 2 = ν ^ (-(1 : ℝ)) * (ν ^ (-(49 / 8 : ℝ)) * Y T ^ 2) := by rw [← mul_assoc, hpow1]
        _ ≤ ν ^ (-(1 : ℝ)) * (ν ^ (-(1 / 2 : ℝ)) * a) := mul_le_mul_of_nonneg_left h49_le (Real.rpow_nonneg hν0.le _)
        _ = (ν ^ (-(1 : ℝ)) * ν ^ (-(1 / 2 : ℝ))) * a := by ring
        _ = ν ^ (-(3 / 2 : ℝ)) * a := by rw [hpow2]
    have hE0h_fin : E0h T ≤ C_out * ν ^ (-(1 / 2 : ℝ)) * a := by
      have h1 : normH1Pipe Lz u_in ≤ ν ^ (-(1 / 2 : ℝ)) * a :=
        hu_le_a.trans (le_mul_of_one_le_left ha_pos.le (rpow_one_le_of_nonpos hν0 hν1 (by norm_num)))
      dsimp only [C_out]
      calc E0h T ≤ C1 * (ν ^ (-(1 / 2 : ℝ)) * a + ν ^ (-(1 / 2 : ℝ)) * a) :=
            hE_cl.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h49_le) (by linarith))
        _ = 2 * C1 * ν ^ (-(1 / 2 : ℝ)) * a := by ring
    have hE0z_fin : C1 * (ν ^ (-(1 : ℝ)) * normH1Pipe Lz u_in + ν ^ (-(57 / 8 : ℝ)) * Y T ^ 2) ≤
        C_out * ν ^ (-(3 / 2 : ℝ)) * a := by
      have h1 : ν ^ (-(1 : ℝ)) * normH1Pipe Lz u_in ≤ ν ^ (-(3 / 2 : ℝ)) * a :=
        mul_le_mul (rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)) hu_le_a (normH1Pipe_nonneg _ _) (Real.rpow_nonneg hν0.le _)
      dsimp only [C_out]
      calc C1 * (ν ^ (-(1 : ℝ)) * normH1Pipe Lz u_in + ν ^ (-(57 / 8 : ℝ)) * Y T ^ 2)
          ≤ C1 * (ν ^ (-(3 / 2 : ℝ)) * a + ν ^ (-(3 / 2 : ℝ)) * a) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h57_le) (by linarith)
        _ = 2 * C1 * ν ^ (-(3 / 2 : ℝ)) * a := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc normL2Pipe Lz (nonZeroAxialR Lz (u t))
          = Real.exp (-μ * t) * (Real.exp (μ * t) * normL2Pipe Lz (nonZeroAxialR Lz (u t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-μ * t) * (C1 * ν ^ (-(33 / 16 : ℝ)) * (2 * a)) :=
            mul_le_mul_of_nonneg_left (hp1.trans (mul_le_mul_of_nonneg_left hYT_le (by positivity))) (Real.exp_pos _).le
        _ = C_out * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * a := by dsimp only [C_out]; ring
    · calc normH1Pipe Lz (nonZeroAxialR Lz (u t))
          = Real.exp (-μ * t) * (Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-μ * t) * (C1 * ν ^ (-(131 / 48 : ℝ)) * (2 * a)) :=
            mul_le_mul_of_nonneg_left (hp2.trans (mul_le_mul_of_nonneg_left hYT_le (by positivity))) (Real.exp_pos _).le
        _ = C_out * ν ^ (-(131 / 48 : ℝ)) * Real.exp (-μ * t) * a := by dsimp only [C_out]; ring
    · calc normH1Disk (zeroModeHoriz Lz (u t))
          = Real.exp (-((1 / 4 : ℝ) * ν * t)) * (Real.exp ((1 / 4 : ℝ) * ν * t) * normH1Disk (zeroModeHoriz Lz (u t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-((1 / 4 : ℝ) * ν * t)) * (C_out * ν ^ (-(1 / 2 : ℝ)) * a) :=
            mul_le_mul_of_nonneg_left (hp3.trans hE0h_fin) (Real.exp_pos _).le
        _ = C_out * ν ^ (-(1 / 2 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a := by ring
    · calc normH1Disk (zeroModeAxial Lz (u t))
          = Real.exp (-((1 / 4 : ℝ) * ν * t)) * (Real.exp ((1 / 4 : ℝ) * ν * t) * normH1Disk (zeroModeAxial Lz (u t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-((1 / 4 : ℝ) * ν * t)) * (C_out * ν ^ (-(3 / 2 : ℝ)) * a) :=
            mul_le_mul_of_nonneg_left (hp4.trans hE0z_fin) (Real.exp_pos _).le
        _ = C_out * ν ^ (-(3 / 2 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a := by ring
    · exact hp5.trans (mul_le_mul_of_nonneg_left (by
        have h1 : C1 * ν ^ (-(131 / 48 : ℝ)) * Y T ≤ C_out * ν ^ (-(131 / 48 : ℝ)) * a := by
          have := mul_le_mul_of_nonneg_left hYT_le (by positivity : 0 ≤ C1 * ν ^ (-(131 / 48 : ℝ)))
          dsimp only [C_out]; linarith only [this]
        exact add_le_add (add_le_add h1 hE0h_fin) hE0z_fin) (zero_le_one.trans hCL_pos))
  -- Obtain maximal strong solution and rule out blow-up!
  obtain ⟨huniq_loc, hexist_max, _⟩ := hPDE.ns_local_wellposedness ν hν0
  obtain ⟨u, P, hglobal_or_blowup⟩ := hexist_max u_in hu10
  have hglobal : IsGlobalStrongPertNSSol Lz ν u_in u P := by
    rcases hglobal_or_blowup with hg | ⟨Tmax, hTmax, hsol, hblow⟩
    · exact hg
    · exfalso
      set a0 := ε1 * ν ^ (45 / 8 : ℝ)
      have ha0_pos : 0 < a0 := mul_pos hε1_pos (Real.rpow_pos_of_pos hν0 _)
      obtain ⟨t, ht0, ht_lt, hM_lt⟩ := hblow (C_L * (C_out * ν ^ (-(131 / 48 : ℝ)) * a0 + C_out * ν ^ (-(1 / 2 : ℝ)) * a0 + C_out * ν ^ (-(3 / 2 : ℝ)) * a0))
      have hbd := (hboot_on Tmax u P hTmax hsol a0 ha0_pos hu_small le_rfl t ⟨ht0, ht_lt⟩).2.2.2.2
      exact (not_lt_of_ge hbd) hM_lt
  refine ⟨u, P, hglobal, ?_, ?_⟩
  · intro u' P' hsol' t ht
    exact huniq_loc u_in (t + 1) u' u P' P (hsol' (t + 1) (by linarith)) (hglobal (t + 1) (by linarith)) t ht (by linarith)
  · intro t ht
    have hfor_a : ∀ a : ℝ, 0 < a → normH1Pipe Lz u_in ≤ a → a ≤ ε1 * ν ^ (45 / 8 : ℝ) →
        normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * a ∧
        normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(131 / 48 : ℝ)) * Real.exp (-μ * t) * a ∧
        normH1Disk (zeroModeHoriz Lz (u t)) ≤ C_out * ν ^ (-(1 / 2 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a ∧
        normH1Disk (zeroModeAxial Lz (u t)) ≤ C_out * ν ^ (-(3 / 2 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a := fun a ha hu_a ha_s => by
      have hb := hboot_on (t + 1) u P (by linarith) (hglobal (t + 1) (by linarith)) a ha hu_a ha_s t ⟨ht, by linarith⟩
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
    by_cases h0 : 0 < normH1Pipe Lz u_in
    · exact hfor_a (normH1Pipe Lz u_in) h0 le_rfl hu_small
    · have hu0 : normH1Pipe Lz u_in = 0 := le_antisymm (not_lt.mp h0) (normH1Pipe_nonneg _ _)
      rw [hu0]
      have hzero : ∀ (lhs K : ℝ), 0 < K → (∀ a, 0 < a → a ≤ ε1 * ν ^ (45 / 8 : ℝ) → lhs ≤ K * a) → lhs ≤ K * 0 := by
        intro lhs K hK hle
        rw [mul_zero]
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        rw [zero_add]
        set a := min (δ / K) (ε1 * ν ^ (45 / 8 : ℝ))
        have ha_pos : 0 < a := lt_min (div_pos hδ hK) (mul_pos hε1_pos (Real.rpow_pos_of_pos hν0 _))
        have h1 := hle a ha_pos (min_le_right _ _)
        have h2 : K * a ≤ δ := by
          calc K * a ≤ K * (δ / K) := mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le
            _ = δ := mul_div_cancel₀ δ hK.ne'
        exact h1.trans h2
      refine ⟨hzero _ _ (by positivity) fun a ha has => (hfor_a a ha (by rw [hu0]; exact ha.le) has).1,
        hzero _ _ (by positivity) fun a ha has => (hfor_a a ha (by rw [hu0]; exact ha.le) has).2.1,
        hzero _ _ (by positivity) fun a ha has => (hfor_a a ha (by rw [hu0]; exact ha.le) has).2.2.1,
        hzero _ _ (by positivity) fun a ha has => (hfor_a a ha (by rw [hu0]; exact ha.le) has).2.2.2⟩

end PipePoiseuille
