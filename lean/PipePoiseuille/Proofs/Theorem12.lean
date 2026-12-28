-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.UpperInterval
public import PipePoiseuille.Proofs.DecayComparison

/-!
# Conditional Proof of Theorem 1.2 (`thm:main`) on `H³` Nonlinear Stability (`β = 135/32`)

Combines the linear bounds (`theorem_1_1_at_cStar`), Section 4 (`prop_4_3_level1_derivation`,
`prop_4_3_level2_derivation`, `lem_4_4_prop_4_5_derivation`, `thm_4_6_elliptic_interp_derivation`),
and Section 5 (`lem_5_1_wh_derivation`, `lem_5_2_wz_derivation`, `prop_5_3_nonlinear_H3_derivation`,
`route2_bootstrap_closure_algebra`, `continuity_bootstrap_coupled`) into the conditional
proof of Theorem 1.2 (`theorem_1_2_proof`), deriving all higher-order interval estimates
directly from `LinearInputs` and `LocalTheory` via `high_interval_build`.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set

/-! ## Conditional proof of Theorem 1.2 (`thm:main`, `β = 135/32`) -/

set_option maxHeartbeats 850000 in
theorem theorem_1_2_proof (hCWZ : CWZ2023Inputs) :
    ∃ cStar c0 : ℝ, cStar = cStarOf hCWZ ∧ c0 = 1/4 ∧ 0 < cStar ∧ 0 < c0 ∧
      ∀ (Lz : ℝ) (hLz : 0 < Lz) (_hPDE : HighInputs Lz hLz),
        c0 < (1 / 4 : ℝ) * lambda1Disk ∧
        ∃ ν0 ε0 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < ε0 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            ∀ u_in : Space3 → Space3, InH3Pipe Lz u_in → InH10SigmaPipeR Lz u_in →
              normH3Pipe Lz u_in ≤ ε0 * ν ^ (135 / 32 : ℝ) →
              ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
                IsGlobalH3StrongPertNSSol Lz ν u_in u P ∧
                (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
                  (∀ T > 0, StrongCompetitor Lz ν u_in T u' P') →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
                (∀ t : ℝ, 0 ≤ t →
                  normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH1Disk (zeroModeHoriz Lz (u t)) ≤ C * Real.exp (-(c0 * ν * t)) * normH3Pipe Lz u_in ∧
                  normH2Disk (zeroModeAxial Lz (u t)) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c0 * ν * t)) * normH3Pipe Lz u_in ∧
                  normLinfPipe Lz (u t) ≤ C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c0 * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * normH3Pipe Lz u_in ∧
                  C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c0 * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) *
                    normH3Pipe Lz u_in ≤ (2 * C) * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c0 * ν * t)) ∧
                  normLinfPipe Lz (u t) ≤ C * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c0 * ν * t))) := by
  refine ⟨cStarOf hCWZ, 1 / 4, rfl, rfl, cStarOf_pos hCWZ, by norm_num, ?_⟩
  intro Lz hLz hPDE
  have hc0_eq : c0Const = (1 / 4 : ℝ) := by
    unfold c0Const; rw [min_eq_right (by linarith only [hPDE.lambda1_disk_gt])]; ring
  have hc0_lt : (1 / 4 : ℝ) < (1 / 4 : ℝ) * lambda1Disk := by linarith only [hPDE.lambda1_disk_gt]
  refine ⟨hc0_lt, ?_⟩
  obtain ⟨C_lin, hClin, hThm11⟩ := theorem_1_1_at_cStar hCWZ Lz hLz hPDE.toLinearInputs
  set C_hi := highIntervalC Lz hLz hPDE.toLinearInputs
  set c_hi := highIntervalCns Lz hLz hPDE.toLinearInputs hPDE.toLocalTheory
  have hChi_ge1 : 1 ≤ C_hi := highIntervalC_ge_one Lz hLz hPDE.toLinearInputs
  have hCpde_pos : 0 < C_hi := zero_lt_one.trans_le hChi_ge1
  have hnu0_info := nu0Of_pos_and_lt_one hCWZ hLz hPDE.toLinearInputs
  set c_mu := max 1 (cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
  set C0 := max (max (heatConst Lz hLz hPDE.toLinearInputs * C_lin) (highIntervalCost Lz hLz hPDE.toLinearInputs)) c_mu
  set C1 := 2 * C0 ^ 2
  set C2 := 6 * C0 ^ 2 * C1
  set C4 := max C2 (max (5 * C2 ^ 3) (max (2 * (120 * C2 ^ 8) ^ (1 / 2 : ℝ)) (2 * (4 * C2 ^ 4) ^ (1 / 2 : ℝ))))
  set C_cat := 5 * C0 * C4
  set C_s4 := max (max C_cat (C_cat ^ 2)) (2 * C0 * C4)
  set C_51 := 12 * C_s4 ^ 5
  set C_52 := 11 * (max C_s4 C_51) ^ 4
  set C_53 := 16 * (max C_s4 (max C_51 C_52)) ^ 3
  set Cstar := max C_53 (max C_52 (max C_51 (max C_s4 C_hi)))
  have hCstar_ge1 : 1 ≤ Cstar := by
    exact hChi_ge1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  let δH := highSmall Lz hLz hPDE.toLinearInputs c_hi
  have hδH : 0 < δH ∧ δH ≤ 1 := highSmall_bounds Lz hLz hPDE.toLinearInputs
    (highIntervalCns_bounds Lz hLz hPDE.toLinearInputs hPDE.toLocalTheory)
  set ε0 := min (δH / (4 * Cstar)) (1 / (32 * Cstar))
  have hε0_pos : 0 < ε0 := lt_min (div_pos hδH.1 (by positivity)) (div_pos one_pos (by positivity))
  have hε0_le1 : ε0 ≤ 1 / (32 * Cstar) := min_le_right _ _
  have hε0_cns : 2 * Cstar * ε0 ≤ δH := by
    have h1 : ε0 ≤ δH / (4 * Cstar) := min_le_left _ _
    have h2 : 4 * Cstar * ε0 ≤ δH := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * Cstar)).mp h1; linarith
    have : 0 ≤ 2 * Cstar * ε0 := by positivity
    linarith
  have heps_X : Cstar * (4 * ε0 + 2 * ε0 + 8 * ε0 ^ 2) ≤ 1 / 2 := by
    have h1 : Cstar * ε0 ≤ 1 / 32 := by
      have := (le_div_iff₀ (by positivity : 0 < 32 * Cstar)).mp hε0_le1; linarith
    have hε0_lt1 : ε0 ≤ 1 / 32 := by nlinarith only [hCstar_ge1, h1, hε0_pos]
    have h2 : Cstar * ε0 ^ 2 ≤ 1 / 32 := by rw [sq, ← mul_assoc]; exact (mul_le_of_le_one_right (by positivity) (by linarith only [hε0_lt1] : ε0 ≤ 1)).trans h1
    linarith only [h1, h2]
  have heps_E : 4 * ε0 ≤ 1 / 2 := by
    have h1 : Cstar * ε0 ≤ 1 / 32 := by
      have := (le_div_iff₀ (by positivity : 0 < 32 * Cstar)).mp hε0_le1; linarith
    nlinarith only [h1, hCstar_ge1, hε0_pos]
  set C_out := max (6 * C_hi * Cstar) (4 * Cstar)
  have hCout_pos : 0 < C_out := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨nu0Of hCWZ Lz, ε0, 2 * C_out, hnu0_info.1, hnu0_info.2, hε0_pos, by linarith, ?_⟩
  intro ν hν0 hν_le μ u_in hu3 hu10 hu_small
  have hν1 : ν ≤ 1 := (hν_le.trans_lt hnu0_info.2).le
  have hμ_eq : μ = muOf hCWZ Lz ν := rfl
  have hnu := nu0_properties hCWZ hLz hPDE.toLinearInputs hν0 hν_le (l := 2 * Real.pi / Lz) (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hLz)])
  have hc0ν_le : (1 / 4 : ℝ) * ν ≤ μ := by rw [← hc0_eq]; exact hnu.2.2.2.1
  have hker2 : ∀ (s : ℂ), -2 * muOf hCWZ Lz ν ≤ s.re → ∀ (v : Space3 → Space3C),
      IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0 :=
    fun s hs v hv => lemma_3_4_spectral_margin hCWZ hLz hPDE.toLinearInputs hν0 hν_le s hs v hv
  have hres1 : H2Resolvent Lz ν (muOf hCWZ Lz ν)
      (C_lin * ν ^ (-(5 / 8 : ℝ))) (C_lin * ν ^ (-(27 / 32 : ℝ)))
      (C_lin * ν ^ (-(5 / 4 : ℝ))) (C_lin * ν ^ (-(17 / 16 : ℝ))) := by
    intro s f v hs hf hax hv
    obtain ⟨b1, b2, _, _, b5, cross⟩ := ((hThm11 ν hν0 hν_le).1 s f hs hf hax).2 v hv
    exact ⟨b1, b2, b5, cross⟩
  have hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -muOf hCWZ Lz ν ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ C_lin * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ C_lin * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g := fun s g v hs hg hv =>
    ((hThm11 ν hν0 hν_le).2.1 s g hs hg).2 v hv
  -- Bootstrap helper on any interval `[0, Tmax)` for any positive level `a ∈ [‖u_in‖_{H³}, ε0 ν^{135/32}]`
  have hboot_on : ∀ (Tmax : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
      0 < Tmax → IsStrongPertNSSolOn Lz ν u_in Tmax u P →
      ∀ a : ℝ, 0 < a → normH3Pipe Lz u_in ≤ a → a ≤ ε0 * ν ^ (135 / 32 : ℝ) →
        ∀ t ∈ Ico (0 : ℝ) Tmax,
          normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * a ∧
          normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * a ∧
          normH1Disk (zeroModeHoriz Lz (u t)) ≤ C_out * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a ∧
          normH2Disk (zeroModeAxial Lz (u t)) ≤ C_out * ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a ∧
          normH1Pipe Lz (u t) ≤ (1 + Real.sqrt Lz) * (2 * Cstar * ν ^ (-(5 / 4 : ℝ)) * a + 2 * Cstar * a + 2 * Cstar * ν ^ (-(1 : ℝ)) * a) ∧
          normLinfPipe Lz (u t) ≤ C_out * (ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) +
            ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * a := by
    intro Tmax u P hTmax hsol a ha_pos hu_le_a ha_small
    have hu_le_nu : normH3Pipe Lz u_in ≤ ν := by
      have hpow : ν ^ (135 / 32 : ℝ) ≤ ν := by
        calc ν ^ (135 / 32 : ℝ) ≤ ν ^ (1 : ℝ) := rpow_le_rpow_of_le_one hν0 hν1 (by norm_num)
          _ = ν := Real.rpow_one ν
      have hε1 : ε0 ≤ 1 := by
        have h1 : 2 * Cstar * ε0 ≤ δH := hε0_cns
        nlinarith only [h1, hε0_pos, hCstar_ge1, hδH.2]
      calc normH3Pipe Lz u_in ≤ a := hu_le_a
        _ ≤ ε0 * ν ^ (135 / 32 : ℝ) := ha_small
        _ ≤ 1 * ν := mul_le_mul hε1 hpow (Real.rpow_nonneg hν0.le _) zero_le_one
        _ = ν := one_mul ν
    obtain ⟨X, E0h, hXc, hEc, hX0, hE0, hnn, hstep⟩ :=
      route2_step_on_interval hCWZ hLz hPDE hν0 hν_le hClin hker2 hres1 hres2 hTmax hu3 hu_le_nu hsol
    have hboot := continuity_bootstrap_coupled hTmax ha_pos (mul_pos (zero_lt_one.trans_le hCstar_ge1) ha_pos) hXc hEc
      (start_H3_bootstrap ha_pos (normH3Pipe_nonneg _ _) hCstar_ge1 hν0 hν1 hε0_pos hε0_le1 hu_le_a ha_small hX0)
      (by linarith only [hE0, mul_le_mul_of_nonneg_left hu_le_a (zero_le_one.trans hCstar_ge1), mul_pos (zero_lt_one.trans_le hCstar_ge1) ha_pos]) fun T hTm hle => by
        have hXT_le : X T ≤ 2 * a := (hle T ⟨hTm.1.le, le_rfl⟩).1
        have hET_le : E0h T ≤ 2 * (Cstar * a) := (hle T ⟨hTm.1.le, le_rfl⟩).2
        have hXT_nn : 0 ≤ X T := (hnn T ⟨hTm.1.le, hTm.2⟩).1
        have hET_cns : E0h T ≤ δH * ν := by
          have hpow : ν ^ (135 / 32 : ℝ) ≤ ν := by
            calc ν ^ (135 / 32 : ℝ) ≤ ν ^ (1 : ℝ) := rpow_le_rpow_of_le_one hν0 hν1 (by norm_num)
              _ = ν := Real.rpow_one ν
          calc E0h T ≤ 2 * Cstar * a := by linarith only [hET_le]
            _ ≤ 2 * Cstar * (ε0 * ν ^ (135 / 32 : ℝ)) := mul_le_mul_of_nonneg_left ha_small (by positivity)
            _ = (2 * Cstar * ε0) * ν ^ (135 / 32 : ℝ) := by ring
            _ ≤ δH * ν := mul_le_mul hε0_cns hpow (Real.rpow_nonneg hν0.le _) hδH.1.le
        obtain ⟨hX_cl, hE_cl, _⟩ := hstep T hTm hET_cns
        have hcl := route2_bootstrap_closure_algebra hν0 hν1 hCstar_ge1 hε0_pos ha_pos.le ha_small
          hXT_nn hXT_le heps_X heps_E
        have hX_imp : X T ≤ (3 / 2 : ℝ) * a := by
          have h1 : normH3Pipe Lz u_in * X T ≤ a * X T := mul_le_mul_of_nonneg_right hu_le_a hXT_nn
          have h2 : Cstar * (ν ^ (-(135 / 32 : ℝ)) * X T ^ 2 + ν ^ (-(57 / 16 : ℝ)) * normH3Pipe Lz u_in * X T +
              ν ^ (-(233 / 32 : ℝ)) * X T ^ 3) ≤
              Cstar * (ν ^ (-(135 / 32 : ℝ)) * X T ^ 2 + ν ^ (-(57 / 16 : ℝ)) * a * X T +
              ν ^ (-(233 / 32 : ℝ)) * X T ^ 3) := by
            refine mul_le_mul_of_nonneg_left (by
              have : ν ^ (-(57 / 16 : ℝ)) * normH3Pipe Lz u_in * X T ≤ ν ^ (-(57 / 16 : ℝ)) * a * X T := by
                rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hν0.le _)
              linarith only [this]) (zero_le_one.trans hCstar_ge1)
          linarith only [hu_le_a, hX_cl, h2, hcl.1]
        have hE_imp : E0h T ≤ (3 / 2 : ℝ) * (Cstar * a) := by
          have h1 : Cstar * normH3Pipe Lz u_in ≤ Cstar * a := mul_le_mul_of_nonneg_left hu_le_a (by linarith)
          linarith only [hE_cl, h1, hcl.2]
        exact ⟨hX_imp, hE_imp⟩
    intro t ht
    -- Pick `T := (t + Tmax) / 2 ∈ Ioo 0 Tmax` with `t ∈ Icc 0 T`
    set T := (t + Tmax) / 2
    have hTm : T ∈ Ioo (0 : ℝ) Tmax := by dsimp only [T]; exact ⟨by linarith only [ht.1, ht.2], by linarith only [ht.2]⟩
    have ht_in : t ∈ Icc (0 : ℝ) T := by dsimp only [T]; exact ⟨ht.1, by linarith only [ht.2]⟩
    have hXT_le : X T ≤ 2 * a := (hboot T ⟨hTm.1.le, hTm.2⟩).1
    have hET_le : E0h T ≤ 2 * (Cstar * a) := (hboot T ⟨hTm.1.le, hTm.2⟩).2
    have hXT_nn : 0 ≤ X T := (hnn T ⟨hTm.1.le, hTm.2⟩).1
    have hET_cns : E0h T ≤ δH * ν := by
      have hpow : ν ^ (135 / 32 : ℝ) ≤ ν := by
        calc ν ^ (135 / 32 : ℝ) ≤ ν ^ (1 : ℝ) := rpow_le_rpow_of_le_one hν0 hν1 (by norm_num)
          _ = ν := Real.rpow_one ν
      calc E0h T ≤ 2 * Cstar * a := by linarith only [hET_le]
        _ ≤ (2 * Cstar * ε0) * ν ^ (135 / 32 : ℝ) := by
            calc 2 * Cstar * a ≤ 2 * Cstar * (ε0 * ν ^ (135 / 32 : ℝ)) := mul_le_mul_of_nonneg_left ha_small (by positivity)
              _ = (2 * Cstar * ε0) * ν ^ (135 / 32 : ℝ) := by ring
        _ ≤ δH * ν := mul_le_mul hε0_cns hpow (Real.rpow_nonneg hν0.le _) hδH.1.le
    obtain ⟨_, _, hpt⟩ := hstep T hTm hET_cns
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := hpt t ht_in
    rw [hc0_eq] at hp3 hp4 hp6
    -- Note `ν^{-151/32} X T^2 ≤ 4 ε0 ν^{-1/2} a ≤ ν^{-1} a` and `ν^{-137/32} X T^2 ≤ 4 ε0 ν^{-1/16} a ≤ ν^{-1} a`!
    have h151_le : ν ^ (-(151 / 32 : ℝ)) * X T ^ 2 ≤ ν ^ (-(1 : ℝ)) * a := by
      have hX2 : X T ^ 2 ≤ 4 * a ^ 2 := by nlinarith only [hXT_le, hXT_nn, ha_pos]
      have hprod : ν ^ (-(151 / 32 : ℝ)) * a ≤ ε0 * ν ^ (-(1 / 2 : ℝ)) := by
        calc ν ^ (-(151 / 32 : ℝ)) * a ≤ ν ^ (-(151 / 32 : ℝ)) * (ε0 * ν ^ (135 / 32 : ℝ)) :=
              mul_le_mul_of_nonneg_left ha_small (Real.rpow_nonneg hν0.le _)
          _ = ε0 * (ν ^ (-(151 / 32 : ℝ)) * ν ^ (135 / 32 : ℝ)) := by ring
          _ = ε0 * ν ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hν0]; norm_num
      have hnu : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(1 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      calc ν ^ (-(151 / 32 : ℝ)) * X T ^ 2 ≤ 4 * (ν ^ (-(151 / 32 : ℝ)) * a) * a := by
            exact (mul_le_mul_of_nonneg_left hX2 (Real.rpow_nonneg hν0.le _)).trans_eq (by ring)
        _ ≤ 4 * (ε0 * ν ^ (-(1 / 2 : ℝ))) * a := by gcongr
        _ = (4 * ε0) * ν ^ (-(1 / 2 : ℝ)) * a := by ring
        _ ≤ 1 * ν ^ (-(1 : ℝ)) * a := by
            have : 4 * ε0 ≤ 1 := by linarith only [heps_E]
            gcongr
        _ = ν ^ (-(1 : ℝ)) * a := by rw [one_mul]
    have h137_le : ν ^ (-(137 / 32 : ℝ)) * X T ^ 2 ≤ ν ^ (-(1 : ℝ)) * a := by
      have hpow : ν ^ (-(137 / 32 : ℝ)) ≤ ν ^ (-(151 / 32 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      exact (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans h151_le
    have hu0_nu1 : normH3Pipe Lz u_in ≤ ν ^ (-(1 : ℝ)) * a :=
      hu_le_a.trans (le_mul_of_one_le_left ha_pos.le (rpow_one_le_of_nonpos hν0 hν1 (by norm_num)))
    have hE0z_le : Cstar * (ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in + ν ^ (-(137 / 32 : ℝ)) * X T ^ 2) ≤
        2 * Cstar * ν ^ (-(1 : ℝ)) * a := by
      have h1 : ν ^ (-(1 : ℝ)) * normH3Pipe Lz u_in ≤ ν ^ (-(1 : ℝ)) * a :=
        mul_le_mul_of_nonneg_left hu_le_a (Real.rpow_nonneg hν0.le _)
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h137_le) (zero_le_one.trans hCstar_ge1)).trans_eq (by ring)
    have hwh2_le : Cstar * (normH3Pipe Lz u_in + ν ^ (-(151 / 32 : ℝ)) * X T ^ 2) ≤
        2 * Cstar * ν ^ (-(1 : ℝ)) * a := (mul_le_mul_of_nonneg_left (add_le_add hu0_nu1 h151_le) (zero_le_one.trans hCstar_ge1)).trans_eq (by ring)
    have h4C_le : 4 * Cstar ≤ C_out := le_max_right _ _
    have h6C_le : 6 * C_hi * Cstar ≤ C_out := le_max_left _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc normH1Pipe Lz (nonZeroAxialR Lz (u t))
          = Real.exp (-μ * t) * (Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-μ * t) * (Cstar * ν ^ (-(5 / 4 : ℝ)) * (2 * a)) :=
            mul_le_mul_of_nonneg_left (hp1.trans (mul_le_mul_of_nonneg_left hXT_le (by positivity))) (Real.exp_pos _).le
        _ = (2 * Cstar) * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * a := by ring
        _ ≤ C_out * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * a := by
            have : 2 * Cstar ≤ C_out := by linarith only [hCstar_ge1, h4C_le]
            gcongr
    · calc normH2Pipe Lz (nonZeroAxialR Lz (u t))
          = Real.exp (-μ * t) * (Real.exp (μ * t) * normH2Pipe Lz (nonZeroAxialR Lz (u t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-μ * t) * (Cstar * ν ^ (-(33 / 16 : ℝ)) * (2 * a)) :=
            mul_le_mul_of_nonneg_left (hp2.trans (mul_le_mul_of_nonneg_left hXT_le (by positivity))) (Real.exp_pos _).le
        _ = (2 * Cstar) * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * a := by ring
        _ ≤ C_out * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * a := by
            have : 2 * Cstar ≤ C_out := by linarith only [hCstar_ge1, h4C_le]
            gcongr
    · calc normH1Disk (zeroModeHoriz Lz (u t))
          = Real.exp (-((1 / 4 : ℝ) * ν * t)) * (Real.exp ((1 / 4 : ℝ) * ν * t) * normH1Disk (zeroModeHoriz Lz (u t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-((1 / 4 : ℝ) * ν * t)) * (2 * (Cstar * a)) :=
            mul_le_mul_of_nonneg_left (hp3.trans hET_le) (Real.exp_pos _).le
        _ = (2 * Cstar) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a := by ring
        _ ≤ C_out * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a := by
            have : 2 * Cstar ≤ C_out := by linarith only [hCstar_ge1, h4C_le]
            gcongr
    · calc normH2Disk (zeroModeAxial Lz (u t))
          = Real.exp (-((1 / 4 : ℝ) * ν * t)) * (Real.exp ((1 / 4 : ℝ) * ν * t) * normH2Disk (zeroModeAxial Lz (u t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-((1 / 4 : ℝ) * ν * t)) * (2 * Cstar * ν ^ (-(1 : ℝ)) * a) :=
            mul_le_mul_of_nonneg_left (hp4.trans hE0z_le) (Real.exp_pos _).le
        _ = (2 * Cstar) * ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a := by ring
        _ ≤ C_out * ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a := by
            have : 2 * Cstar ≤ C_out := by linarith only [hCstar_ge1, h4C_le]
            gcongr
    · exact hp5.trans (mul_le_mul_of_nonneg_left (by
        have h1 : Cstar * ν ^ (-(5 / 4 : ℝ)) * X T ≤ 2 * Cstar * ν ^ (-(5 / 4 : ℝ)) * a := by
          have := mul_le_mul_of_nonneg_left hXT_le (by positivity : 0 ≤ Cstar * ν ^ (-(5 / 4 : ℝ))); linarith only [this]
        linarith only [h1, hET_le, hE0z_le]) (by positivity))
    · calc normLinfPipe Lz (u t)
          ≤ C_hi * (Real.exp (-((1 / 4 : ℝ) * ν * t)) * (2 * Cstar * ν ^ (-(1 : ℝ)) * a + 2 * Cstar * ν ^ (-(1 : ℝ)) * a) +
              Real.exp (-μ * t) * (Cstar * ν ^ (-(53 / 32 : ℝ)) * (2 * a))) :=
            hp6.trans (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hwh2_le hE0z_le) (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXT_le (by positivity)) (Real.exp_pos _).le))
              (by linarith only [hChi_ge1]))
        _ ≤ (6 * C_hi * Cstar) * (ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) +
              ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * a := by
            have h1 : 0 ≤ C_hi * Cstar * ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a := by positivity
            have h2 : 0 ≤ C_hi * Cstar * ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t) * a := by positivity
            linarith only [h1, h2]
        _ ≤ C_out * (ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) +
              ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * a := by gcongr
  -- Obtain maximal strong solution from `hPDE.ns_local_wellposedness` and rule out blow-up!
  obtain ⟨huniq_loc, hexist_max, hreg_H3⟩ := hPDE.ns_local_wellposedness ν hν0
  obtain ⟨u, P, hglobal_or_blowup⟩ := hexist_max u_in hu10
  have hglobal : IsGlobalStrongPertNSSol Lz ν u_in u P := by
    rcases hglobal_or_blowup with hg | ⟨Tmax, hTmax, hsol, hblow⟩
    · exact hg
    · exfalso
      set a0 := ε0 * ν ^ (135 / 32 : ℝ)
      have ha0_pos : 0 < a0 := mul_pos hε0_pos (Real.rpow_pos_of_pos hν0 _)
      obtain ⟨t, ht0, ht_lt, hM_lt⟩ := hblow ((1 + Real.sqrt Lz) * (2 * Cstar * ν ^ (-(5 / 4 : ℝ)) * a0 + 2 * Cstar * a0 + 2 * Cstar * ν ^ (-(1 : ℝ)) * a0))
      have hbd := (hboot_on Tmax u P hTmax hsol a0 ha0_pos hu_small le_rfl t ⟨ht0, ht_lt⟩).2.2.2.2.1
      exact (not_lt_of_ge hbd) hM_lt
  have hglobalH3 : IsGlobalH3StrongPertNSSol Lz ν u_in u P := by
    refine ⟨hglobal, fun t ht => ?_, fun t0 ht0 ε hε => ?_, fun T hT => ?_⟩
    · exact (hreg_H3 u_in (t + 1) u P hu3 (hglobal (t + 1) (by linarith))).1 t ht (by linarith)
    · obtain ⟨δ, hδ, hcont⟩ := (hreg_H3 u_in (t0 + 1) u P hu3 (hglobal (t0 + 1) (by linarith))).2.1 t0 ht0 (by linarith) ε hε
      exact ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun t ht hdt =>
        hcont t ht (by linarith only [abs_lt.mp (lt_of_lt_of_le hdt (min_le_right _ _))]) (lt_of_lt_of_le hdt (min_le_left _ _))⟩
    · exact (hreg_H3 u_in (T + 1) u P hu3 (hglobal (T + 1) (by linarith))).2.2 T hT (by linarith)
  refine ⟨u, P, hglobalH3, ?_, ?_⟩
  · intro u' P' hsol' t ht
    exact huniq_loc u_in (t + 1) u' u P' P (hsol' (t + 1) (by linarith)) (hglobal (t + 1) (by linarith)) t ht (by linarith)
  · intro t ht
    -- Unify `‖u_in‖_{H³} > 0` and `‖u_in‖_{H³} = 0` via `a → ‖u_in‖_{H³}`
    have hfor_a : ∀ a : ℝ, 0 < a → normH3Pipe Lz u_in ≤ a → a ≤ ε0 * ν ^ (135 / 32 : ℝ) →
        normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * a ∧
        normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * a ∧
        normH1Disk (zeroModeHoriz Lz (u t)) ≤ C_out * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a ∧
        normH2Disk (zeroModeAxial Lz (u t)) ≤ C_out * ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * a ∧
        normLinfPipe Lz (u t) ≤ C_out * (ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) +
          ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * a := fun a ha hu_a ha_s => by
      have hb := hboot_on (t + 1) u P (by linarith) (hglobal (t + 1) (by linarith)) a ha hu_a ha_s t ⟨ht, by linarith⟩
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2⟩
    have hfive :
        normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
        normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C_out * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
        normH1Disk (zeroModeHoriz Lz (u t)) ≤ C_out * Real.exp (-((1 / 4 : ℝ) * ν * t)) * normH3Pipe Lz u_in ∧
        normH2Disk (zeroModeAxial Lz (u t)) ≤ C_out * ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) * normH3Pipe Lz u_in ∧
        normLinfPipe Lz (u t) ≤ C_out * (ν ^ (-(1 : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ν * t)) +
          ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * normH3Pipe Lz u_in := by
      by_cases h0 : 0 < normH3Pipe Lz u_in
      · exact hfor_a (normH3Pipe Lz u_in) h0 le_rfl hu_small
      · have hu0 : normH3Pipe Lz u_in = 0 := le_antisymm (not_lt.mp h0) (normH3Pipe_nonneg _ _)
        rw [hu0]
        have hzero : ∀ (lhs K : ℝ), 0 < K → (∀ a, 0 < a → a ≤ ε0 * ν ^ (135 / 32 : ℝ) → lhs ≤ K * a) → lhs ≤ K * 0 := by
          intro lhs K hK hle
          rw [mul_zero]
          refine le_of_forall_pos_le_add fun δ hδ => ?_
          rw [zero_add]
          set a := min (δ / K) (ε0 * ν ^ (135 / 32 : ℝ))
          have ha_pos : 0 < a := lt_min (div_pos hδ hK) (mul_pos hε0_pos (Real.rpow_pos_of_pos hν0 _))
          have h1 := hle a ha_pos (min_le_right _ _)
          have h2 : K * a ≤ δ := by
            calc K * a ≤ K * (δ / K) := mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le
              _ = δ := mul_div_cancel₀ δ hK.ne'
          exact h1.trans h2
        refine ⟨hzero _ _ (by positivity) fun a ha has => (hfor_a a ha (by rw [hu0]; exact ha.le) has).1,
          hzero _ _ (by positivity) fun a ha has => (hfor_a a ha (by rw [hu0]; exact ha.le) has).2.1,
          hzero _ _ (by positivity) fun a ha has => (hfor_a a ha (by rw [hu0]; exact ha.le) has).2.2.1,
          hzero _ _ (by positivity) fun a ha has => (hfor_a a ha (by rw [hu0]; exact ha.le) has).2.2.2.1,
          hzero _ _ (by positivity) fun a ha has => (hfor_a a ha (by rw [hu0]; exact ha.le) has).2.2.2.2⟩
    have hLinf_fin := hfive.2.2.2.2.trans (linfty_comparison hν0 hν1 hc0ν_le
      hCout_pos.le ht (normH3Pipe_nonneg _ _) hu_small)
    have hC2_le : C_out ≤ 2 * C_out := by linarith
    have hu_nonneg := normH3Pipe_nonneg Lz u_in
    exact ⟨hfive.1.trans (by gcongr), hfive.2.1.trans (by gcongr), hfive.2.2.1.trans (by gcongr),
      hfive.2.2.2.1.trans (by gcongr), hfive.2.2.2.2.trans (by gcongr),
      linfty_comparison hν0 hν1 hc0ν_le (by positivity) ht hu_nonneg hu_small, hLinf_fin⟩

end PipePoiseuille
