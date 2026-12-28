-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenLift
public import PipePoiseuille.Proofs.DrivenStokes
public import PipePoiseuille.Proofs.DrivenOrbit
public import PipePoiseuille.Proofs.DrivenZero
public import PipePoiseuille.Proofs.HeatTransfer
public import PipePoiseuille.Proofs.Section4Hierarchy

/-! Appendix E.6. The homogeneous response uses the damped Stokes subtraction with identically zero source jet. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set

namespace Driven

def smoothCost (hCWZ : CWZ2023Inputs) (Lz : ℝ) (hLz : 0 < Lz) (HL : LinearInputs Lz hLz)
    (C_lin : ℝ) : ℝ :=
    let c_mu := max 1 (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
    let C0 := max (max (heatConst Lz hLz HL * C_lin) 1) c_mu
    let C1 := 2 * C0 ^ 2
    let C2 := 6 * C0 ^ 2 * C1
    max (2*(4*C0^2)) C2

set_option maxHeartbeats 1500000 in
theorem smooth_energy (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz) (HL : LinearInputs Lz hLz)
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
    {Tmax : ℝ} {u_in : Space3 → Space3}
    {u : ℝ → Space3 → Space3} {P : ℝ → Space3 → ℝ}
    (hu3 : InH3Pipe Lz u_in) (hsol : DrivenOn 0 Lz ν u_in Tmax u P)
    {T : ℝ} (hTm : T ∈ Ioo (0 : ℝ) Tmax) :
    let μ := muOf hCWZ Lz ν
    let K := smoothCost hCWZ Lz hLz HL C_lin
    jointE0 Lz ν μ u T ≤ K * ν ^ (-(5/8:ℝ)) * normH3Pipe Lz u_in ∧
    jointE1 Lz ν μ u T ≤ K * ν ^ (-(5/4:ℝ)) * normH3Pipe Lz u_in := by
  intro μ
  let c_mu := max 1 (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
  let C0 := max (max (heatConst Lz hLz HL * C_lin) 1) c_mu
  let C1 := 2 * C0 ^ 2
  let C2 := 6 * C0 ^ 2 * C1
  have hν1 : ν ≤ 1 := (hν.trans_lt (nu0Of_pos_and_lt_one hCWZ hLz HL).2).le
  have hnu := nu0_properties hCWZ hLz HL hν0 hν (l := 2 * Real.pi / Lz) (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hLz)])
  have hμ_pos : 0 < μ := by
    dsimp only [μ, muOf]; exact mul_pos (cStarOf_pos hCWZ) (Real.rpow_pos_of_pos (div_pos hν0 hLz) _)
  have hμ_le_half : μ ≤ 1 / 2 := hnu.2.2.1
  have hMr_ge1 : 1 ≤ C_lin * ν ^ (-(5 / 8 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hMu_ge1 : 1 ≤ C_lin * ν ^ (-(27 / 32 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hMp_ge1 : 1 ≤ C_lin * ν ^ (-(5 / 4 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hMd_ge1 : 1 ≤ C_lin * ν ^ (-(17 / 16 : ℝ)) := one_le_mul_of_one_le_of_one_le hClin (rpow_one_le_of_nonpos hν0 hν1 (by norm_num))
  have hC0_ge1 : 1 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have hStokes_le_C0 : stokesConst Lz hLz HL ≤ C0 :=
    ((heatConst_ge_stokes Lz hLz HL).trans
      (le_mul_of_one_le_right (by linarith only [heatConst_ge_one Lz hLz HL]) hClin)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hC1_ge1 : 1 ≤ C1 := by dsimp only [C1]; nlinarith only [(one_le_pow₀ hC0_ge1 : (1 : ℝ) ≤ C0 ^ 2)]
  set w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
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
  have hn_v_L2L2 : 0 ≤ v_L2L2 := ENNReal.toReal_nonneg
  have hn_vr_L2L2 : 0 ≤ vr_L2L2 := ENNReal.toReal_nonneg
  have hn_prod_L1 : 0 ≤ prod_L1 :=
    tsum_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hn_dzvrz_L2 : 0 ≤ dzvrz_L2 := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hn_v_LinfL2 : 0 ≤ v_LinfL2 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
  have hn_v_LinfH1 : 0 ≤ v_LinfH1 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
  have hn_gradv_L2L2 : 0 ≤ gradv_L2L2 := ENNReal.toReal_nonneg
  have hn_v_L2H2 : 0 ≤ v_L2H2 := ENNReal.toReal_nonneg
  let F : TimeL2 (PipeJet Lz) := 0
  let h_L2H2 : ℝ → ℝ := fun _ => 0
  let X : ℝ → ℝ := fun _ => normH3Pipe Lz u_in
  have hcar := zero_smooth Tmax
  have hjets := zero_jets Lz μ T
  have hforce : h_L2H2 T = ‖F‖ := by simp [h_L2H2,F]
  have hh_nn : 0 ≤ h_L2H2 T := le_rfl
  have hu0_nn := normH3Pipe_nonneg Lz u_in
  have hXT_nn : 0 ≤ X T := hu0_nn
  have hX0_le : normH3Pipe Lz u_in + h_L2H2 T ≤ X T := le_of_eq (add_zero _)
  have hu0_le_X : normH3Pipe Lz u_in ≤ X T := le_rfl
  have hh_le_X : h_L2H2 T ≤ X T := hu0_nn
  have hμ_le_C0 : μ ≤ C0 * ν ^ (1 / 2 : ℝ) := by
    have h1 : μ = (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ))) * ν ^ (1 / 2 : ℝ) := by
      dsimp only [μ, muOf]; rw [Real.div_rpow hν0.le hLz.le, div_eq_mul_inv, ← Real.rpow_neg hLz.le]; ring
    rw [h1]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hν0.le _)
  have hMu_le : C_lin * ν ^ (-(27 / 32 : ℝ)) ≤ C_lin * ν ^ (-(5 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)) (zero_le_one.trans hClin)
  have hheat := build_heat_response HL hν0 hμ_pos hμ_le_half hres2 hu3 hsol hcar hTm hjets
  obtain ⟨hP_vr, hP_v, hP_prod, hP_dz, hrate⟩ :=
    transfer_H2 HL hν0 hμ_le_half hu0_nn hh_nn
      (hker2 ((-μ : ℝ) : ℂ) (by rw [Complex.ofReal_re]; linarith only [hμ_pos])) hMr_ge1 hMu_ge1 hMp_ge1 hMd_ge1 hMu_le hforce
      (zero_repr Lz) hheat hres1
  -- Plancherel bounds -> `C0`
  have hX0_nn := add_nonneg hu0_nn hh_nn
  have hC_pl : heatConst Lz hLz HL * C_lin ≤ C0 := (le_max_left _ _).trans (le_max_left _ _)
  have hvr_X : vr_L2L2 ≤ C0 * ν ^ (-(5 / 8 : ℝ)) * X T :=
    (by linarith only [hP_vr] : vr_L2L2 ≤ (heatConst Lz hLz HL * C_lin) * ν ^ (-(5 / 8 : ℝ)) * (normH3Pipe Lz u_in + h_L2H2 T)).trans (by gcongr)
  have hv_X : v_L2L2 ≤ C0 * ν ^ (-(27 / 32 : ℝ)) * X T :=
    (by linarith only [hP_v] : v_L2L2 ≤ (heatConst Lz hLz HL * C_lin) * ν ^ (-(27 / 32 : ℝ)) * (normH3Pipe Lz u_in + h_L2H2 T)).trans (by gcongr)
  have hprod_X : prod_L1 ≤ C0 * ν ^ (-(5 / 4 : ℝ)) * X T ^ 2 := by
    have hsq : (normH3Pipe Lz u_in + h_L2H2 T) ^ 2 ≤ X T ^ 2 := by nlinarith only [hX0_le, hu0_nn, hh_nn, hXT_nn]
    exact (by linarith only [hP_prod] : prod_L1 ≤ (heatConst Lz hLz HL * C_lin) * ν ^ (-(5 / 4 : ℝ)) * (normH3Pipe Lz u_in + h_L2H2 T) ^ 2).trans (by gcongr)
  have hdz_X : dzvrz_L2 ≤ C0 * ν ^ (-(17 / 16 : ℝ)) * X T :=
    (by linarith only [hP_dz] : dzvrz_L2 ≤ (heatConst Lz hLz HL * C_lin) * ν ^ (-(17 / 16 : ℝ)) * (normH3Pipe Lz u_in + h_L2H2 T)).trans (by gcongr)
  -- Proposition 4.3 Level 1 & Level 2 (Level 1 `KineticData` built directly via `build_kinetic_data_none`)
  have heq := kinetic_equation (μ := μ) hLz hsol hcar hTm.2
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
      ∀ᵐ x ∂pipeMeasure Lz, F_none t x = nonZeroAxialR Lz (weightedConvection μ t (0 : Space3 → Space3)) x := by
    filter_upwards [hjets, projNone.coeFn_compLp F] with t hjt hpt ht_mem
    rw [hpt]; simp only [ht_mem, ↓reduceIte] at hjt; exact hjt.1 none
  have hC0_kin : 32 * (max 1 (2 * Real.pi * Lz)) ^ 2 ≤ C0 :=
    ((heatConst_ge_kinetic Lz hLz HL).trans
      (le_mul_of_one_le_right (by linarith only [heatConst_ge_one Lz hLz HL]) hClin)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hkin_raw := build_kinetic_data_none (μ := μ) (K := max 1 (2 * Real.pi * Lz)) (C := C0)
    (a := normH3Pipe Lz u_in) (B := prod_L1) (H := h_L2H2 T)
    hLz hν0 hμ_pos.le hsol hcar hTm (le_max_left _ _) hC0_kin (2 * Real.pi * Lz) (le_max_right _ _)
    (((normL2Pipe_le_normH1Pipe u_in).trans ((normH1Pipe_le_normH2Pipe u_in).trans (normH2Pipe_le_normH3Pipe u_in))).trans
      (le_mul_of_one_le_left hu0_nn (le_max_left _ _))) hu0_nn (F_sig := F_none) hF_none_le hF_none_slices
  have hkin : KineticData (kineticSlabLaw 0 Lz μ T u P none) (some (2 * Real.pi * Lz)) C0 ν μ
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
  have hL2 := stokes_energy_H3_direct hLz HL hν0 hμ_pos.le hsol hTm hjets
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
    hn_v_LinfH1 hn_v_L2H2 hn_vr_L2L2 hn_gradv_L2L2 hn_dzvrz_L2 hh_nn
    hvr_X hgrad_L1 hdz_X hh_le_X hL2'
  constructor
  · refine (joint_sqrt_bound hν0 hn_v_LinfL2 hn_gradv_L2L2).2.trans ?_
    refine (mul_le_mul_of_nonneg_left hv_L1 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.rpow_nonneg hν0.le _)) hu0_nn
  · refine (joint_sqrt_bound hν0 hn_v_LinfH1 hn_v_L2H2).1.trans (hv_L2.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg hν0.le _)) hu0_nn

end Driven
end PipePoiseuille
