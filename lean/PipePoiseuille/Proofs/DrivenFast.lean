-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenLift
public import PipePoiseuille.Proofs.DrivenStokes
public import PipePoiseuille.Proofs.DrivenOrbit
public import PipePoiseuille.Proofs.JointPhysical

/-! Appendix E.5 for actual strong trajectories with a carrier force. In particular the data may vanish independently of the carrier. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


theorem joint_slices {Lz ν σ Tmax T : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hn : 0 < ν) (hσ : 0 ≤ σ)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : T ∈ Ioo (0 : ℝ) Tmax) :
    ∃ (H : TimeL2 (PipeSlice Lz)) (p q r : TimeL2 ℝ),
      lowForcingNorm Lz σ u T = ‖H‖ ∧ ProductSlices Lz σ T u p q r H := by
  obtain ⟨_, hgrad, hH1, hH2⟩ := joint_fluctuation_bounds (σ := σ) hL hn sol ht
  have hmean := zeroRollEnergy_properties (c0 := 0) hL hn le_rfl sol
  obtain ⟨H, p, q, r, hforcing, hslices, _⟩ :=
    build_low_products (K := lowSpatialConst Lz) hL hn hσ (le_refl (0 : ℝ)) sol ht le_rfl
      hgrad hH1 hH2 (hmean.2.2.1 T ht) (hmean.2.2.2 T ht)
  exact ⟨H, p, q, r, hforcing, hslices⟩

namespace Driven

def fastCost (hCWZ : CWZ2023Inputs) (Lz : ℝ) (hLz : 0 < Lz) (HL : LinearInputs Lz hLz)
    (C_lin : ℝ) : ℝ :=
    let c_mu := max 1 (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
    let C_L := C_low Lz hLz HL
    let C0 := max (max (max 28 C_L) (stokesConst Lz hLz HL) * C_lin) c_mu
    let C_p47_1 := (4 * C0 ^ 4) ^ (1 / 2 : ℝ)
    let C_p47_2 := (4 * C0 ^ 3 * C_p47_1 ^ 2) ^ (1 / 2 : ℝ)
    let M := max C0 (max C_p47_1 C_p47_2)
    M

set_option maxHeartbeats 900000 in
theorem fast_energy (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz) (HL : LinearInputs Lz hLz)
    {ν C_lin : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz) (hClin : 1 ≤ C_lin)
    (hker2 : ∀ (s : ℂ), -2 * muOf hCWZ Lz ν ≤ s.re → ∀ (v : Space3 → Space3C),
      IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    (hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -muOf hCWZ Lz ν ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ C_lin * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ C_lin * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g)
    {Tmax : ℝ} {u_in : Space3 → Space3}
    {u : ℝ → Space3 → Space3} {P : ℝ → Space3 → ℝ}
    {carrier : RealFlow} {T : ℝ} (hsol : DrivenOn carrier Lz ν u_in Tmax u P)
    (hcar : CarrierSmooth Tmax carrier) (hTm : T ∈ Ioo (0 : ℝ) Tmax)
    {H : TimeL2 (PipeSlice Lz)} {p q r : TimeL2 ℝ}
    (hforce : lowForcingNorm Lz (muOf hCWZ Lz ν) carrier T = ‖H‖)
    (hslices : ProductSlices Lz (muOf hCWZ Lz ν) T carrier p q r H) :
    let μ := muOf hCWZ Lz ν
    let K := fastCost hCWZ Lz hLz HL C_lin
    let Y := normH1Pipe Lz u_in + lowForcingNorm Lz μ carrier T
    jointE0 Lz ν μ u T ≤ K * ν ^ (-(33/16:ℝ)) * Y ∧
    jointE1 Lz ν μ u T ≤ K * ν ^ (-(131/48:ℝ)) * Y := by
  intro μ
  let c_mu := max 1 (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
  let C_L := C_low Lz hLz HL
  let C0 := max (max (max 28 C_L) (stokesConst Lz hLz HL) * C_lin) c_mu
  let C_p47_1 := (4 * C0 ^ 4) ^ (1 / 2 : ℝ)
  let C_p47_2 := (4 * C0 ^ 3 * C_p47_1 ^ 2) ^ (1 / 2 : ℝ)
  let M := max C0 (max C_p47_1 C_p47_2)
  have hν1 : ν ≤ 1 := (hν.trans_lt (nu0Of_pos_and_lt_one hCWZ hLz HL).2).le
  have hnu := nu0_properties hCWZ hLz HL hν0 hν (l := 2 * Real.pi / Lz) (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hLz)])
  have hμ_pos : 0 < μ := by
    dsimp only [μ, muOf]; exact mul_pos (cStarOf_pos hCWZ) (Real.rpow_pos_of_pos (div_pos hν0 hLz) _)
  have hμ_le_half : μ ≤ 1 / 2 := hnu.2.2.1
  have hMrz_ge1 : 1 ≤ C_lin * ν ^ (-(33 / 16 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hMfull_ge1 : 1 ≤ C_lin * ν ^ (-(37 / 16 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hCL_ge : HL.C_pde ≤ C_L := le_max_left _ _
  have hCL_large : 6400 ≤ C_L := HL.constant_large.trans hCL_ge
  let h_L2L2 := lowForcingNorm Lz μ carrier
  have hforcing : h_L2L2 T = ‖H‖ := hforce
  have hH_nn : 0 ≤ h_L2L2 T := lowForcingNorm_nonneg _ _ _ _
  let Y : ℝ → ℝ := fun T => normH1Pipe Lz u_in + h_L2L2 T
  have hC0_ge1 : 1 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have hCpde_le_C0 : C_L ≤ C0 :=
    ((le_max_right 28 C_L).trans (le_max_left _ _)).trans
      ((le_mul_of_one_le_right (by positivity) hClin).trans (le_max_left _ _))
  have hStokes_le_C0 : stokesConst Lz hLz HL ≤ C0 :=
    (le_max_right _ _).trans
      ((le_mul_of_one_le_right
        ((by linarith only [stokesConst_ge_one Lz hLz HL] :
            0 ≤ stokesConst Lz hLz HL).trans (le_max_right _ _)) hClin).trans
        (le_max_left _ _))
  have hCp47_1_M : C_p47_1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hCp47_2_M : C_p47_2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hu1_nn : 0 ≤ normH1Pipe Lz u_in := normH1Pipe_nonneg _ _
  have hYT_nn : 0 ≤ Y T := add_nonneg hu1_nn hH_nn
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
  have hH_slices : ∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) T →
      ∀ᵐ x ∂pipeMeasure Lz, H s x = nonZeroAxialR Lz (weightedConvection μ s (carrier s)) x := by
    filter_upwards [hslices] with s hs hs_mem
    simp only [hs_mem, ↓reduceIte] at hs
    obtain ⟨_, _, _, _, _, _, hx⟩ := hs
    exact hx.mono fun _ h => h.1
  have hkin_raw := build_kinetic_data_none (μ := μ) (K := 1) (C := C_L) (a := Y T) (B := vrz_L2 ^ 2) (H := Y T)
    hLz hν0 hμ_pos.le hsol hcar hTm le_rfl (by linarith only [hCL_large]) 1 le_rfl
    (by rw [one_mul]; exact (normL2Pipe_le_normH1Pipe u_in).trans (le_add_of_nonneg_right hH_nn))
    hYT_nn (F_sig := H) (by rw [← hforcing]; exact le_add_of_nonneg_left hu1_nn) hH_slices
  have hkin : KineticData (kineticSlabLaw carrier Lz μ T u P none) (some 1) C_L ν μ (Y T) v_L2 (vrz_L2 ^ 2) (Y T) (E0 ^ 2) := by
    have hE0_sq : E0 ^ 2 = 2 * (v_LinfL2 ^ 2 + ν * gradv_L2 ^ 2) := Real.sq_sqrt (by positivity)
    rwa [hE0_sq]
  have hresponse := build_forced_response HL hν0 hμ_pos hμ_le_half hres2 hsol hcar hTm hslices
  have hμ_le_C0 : μ ≤ C0 * ν ^ (1 / 2 : ℝ) := by
    have h1 : μ = (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ))) * ν ^ (1 / 2 : ℝ) := by
      dsimp only [μ, muOf]; rw [Real.div_rpow hν0.le hLz.le, div_eq_mul_inv, ← Real.rpow_neg hLz.le]; ring
    rw [h1]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hν0.le _)
  obtain ⟨hP_rz, hP_v⟩ := transfer_H1 HL hμ_le_half hu1_nn hH_nn
    hMfull_ge1 hMrz_ge1 (le_max_left 28 C_L) hν0
    (hker2 ((-μ : ℝ) : ℂ) (by rw [Complex.ofReal_re]; linarith only [hμ_pos])) hforcing hresponse hres2
  have hC_pl : max 28 C_L * C_lin ≤ C0 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hClin)).trans (le_max_left _ _)
  have hrz_C0 : vrz_L2 ≤ C0 * ν ^ (-(33 / 16 : ℝ)) * Y T :=
    (by linarith only [hP_rz] : vrz_L2 ≤ (max 28 C_L * C_lin) * ν ^ (-(33 / 16 : ℝ)) * Y T).trans (by gcongr)
  have hv_C0 : v_L2 ≤ C0 * ν ^ (-(37 / 16 : ℝ)) * Y T :=
    (by linarith only [hP_v] : v_L2 ≤ (max 28 C_L * C_lin) * ν ^ (-(37 / 16 : ℝ)) * Y T).trans (by gcongr)
  have heq := kinetic_equation (μ := μ) hLz hsol hcar hTm.2
  have hL1 := kinetic_energy hν0 hμ_pos.le (sq_nonneg _) hv2_nn hYT_nn hkin (heq none (by simp [axialOrTemporal]))
    (fun _ hp => Option.some.inj hp ▸ forced_lift hresponse) (by simp)
  have hL2_raw := stokes_energy_H1_direct hLz HL hν0 hν1 hμ_pos.le hμ_le_half hsol hTm hH_slices
  have hL2 : E1 ^ 2 ≤ stokesConst Lz hLz HL *
      (Y T ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 + ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y T ^ 2) := by
    dsimp only [E1]; rw [Real.sq_sqrt (by positivity)]
    dsimp only [Y]; rw [hforcing]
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
  exact ⟨hE0_M,hE1_M⟩

end Driven
end PipePoiseuille
