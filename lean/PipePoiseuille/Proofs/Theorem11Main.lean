-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModalDensity
public import PipePoiseuille.Proofs.StokesSpectral
public import PipePoiseuille.Proofs.OrbitIteration
public import PipePoiseuille.Proofs.OrbitDifference

/-!
# Main Assembly of Theorem 1.1 (`thm:linear`): Three-Regime Resolvent and Semigroup Decay

Assembles `lemma_3_4_spectral_margin`, `nonaxi_box_mode_bounds`, `axi_mode_bounds`,
`thm_3_8_regime1`, `thm_3_8_regime2`, `box_bilinear_decay`, `tsum_le_mul_tsum`, and
`thm_3_9_semigroup_decay_algebra` into the conditional proof of Theorem 1.1 (`theorem_1_1_proof`).
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set

/-! ## Helper: Converting Mode-Wise `tsum` Bound to `normL2Pipe` Bound via Parseval -/

lemma norm_le_of_parseval_sq {Lz uNorm fNorm M : ℝ}
    (hLz : 0 < Lz) (_hu : 0 ≤ uNorm) (hf : 0 ≤ fNorm) (hM : 0 ≤ M)
    {a b : ℤ × ℤ → ℝ} (ha : ∀ p, 0 ≤ a p) (hb_sum : Summable (fun p => b p ^ 2))
    (hparseval_u : uNorm ^ 2 = (2 * Real.pi * Lz) * ∑' p, a p ^ 2)
    (hparseval_f : (2 * Real.pi * Lz) * ∑' p, b p ^ 2 ≤ fNorm ^ 2)
    (hmode : ∀ p, a p ≤ M * b p) :
    uNorm ≤ M * fNorm := by
  have hpiLz : 0 < 2 * Real.pi * Lz := by positivity
  have hsq_mode : ∀ p, a p ^ 2 ≤ M ^ 2 * b p ^ 2 := fun p => by
    have h1 := hmode p
    have hnn : 0 ≤ M * b p := le_trans (ha p) h1
    have h2 : a p ^ 2 ≤ (M * b p) ^ 2 := by nlinarith only [h1, ha p, hnn]
    rwa [mul_pow] at h2
  have htsum := tsum_le_mul_tsum (sq_nonneg M) (fun p => sq_nonneg (a p)) hb_sum hsq_mode
  have hsq : uNorm ^ 2 ≤ (M * fNorm) ^ 2 := by
    rw [hparseval_u, mul_pow]
    calc (2 * Real.pi * Lz) * ∑' p, a p ^ 2
        ≤ (2 * Real.pi * Lz) * (M ^ 2 * ∑' p, b p ^ 2) := mul_le_mul_of_nonneg_left htsum hpiLz.le
      _ = M ^ 2 * ((2 * Real.pi * Lz) * ∑' p, b p ^ 2) := by ring
      _ ≤ M ^ 2 * fNorm ^ 2 := mul_le_mul_of_nonneg_left hparseval_f (sq_nonneg M)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg hM hf))

lemma normL2Pipe_nonneg {F : Type*} [NormedAddCommGroup F] (Lz : ℝ) (u : Space3 → F) :
    0 ≤ normL2Pipe Lz u := ENNReal.toReal_nonneg

lemma normH2Pipe_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Lz : ℝ) (u : Space3 → F) : 0 ≤ normH2Pipe Lz u := Real.sqrt_nonneg _

lemma normH1Pipe_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Lz : ℝ) (u : Space3 → F) : 0 ≤ normH1Pipe Lz u := Real.sqrt_nonneg _

lemma normH3Pipe_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Lz : ℝ) (u : Space3 → F) : 0 ≤ normH3Pipe Lz u := Real.sqrt_nonneg _

lemma modeNormL2_nonneg (Lz : ℝ) (u : Space3 → Space3C) (n k : ℤ) :
    0 ≤ modeNormL2 Lz u n k := Real.sqrt_nonneg _

lemma radL2Norm_le_modeNormL2_R (Lz : ℝ) (u : Space3 → Space3C) (n k : ℤ) :
    radL2Norm (modeHatR Lz u n k) ≤ modeNormL2 Lz u n k := by
  unfold modeNormL2
  have h1 : 0 ≤ radL2Norm (modeHatTheta Lz u n k) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ radL2Norm (modeHatZ Lz u n k) ^ 2 := sq_nonneg _
  exact (Real.sqrt_sq (radL2Norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by linarith))

lemma radL2Norm_le_modeNormL2_Z (Lz : ℝ) (u : Space3 → Space3C) (n k : ℤ) :
    radL2Norm (modeHatZ Lz u n k) ≤ modeNormL2 Lz u n k := by
  unfold modeNormL2
  have h1 : 0 ≤ radL2Norm (modeHatR Lz u n k) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ radL2Norm (modeHatTheta Lz u n k) ^ 2 := sq_nonneg _
  exact (Real.sqrt_sq (radL2Norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by linarith))

lemma modeNormL2_le_sum (Lz : ℝ) (u : Space3 → Space3C) (n k : ℤ) :
    modeNormL2 Lz u n k ≤ radL2Norm (modeHatR Lz u n k) + radL2Norm (modeHatTheta Lz u n k) +
      radL2Norm (modeHatZ Lz u n k) := by
  unfold modeNormL2
  have hr := radL2Norm_nonneg (modeHatR Lz u n k)
  have hth := radL2Norm_nonneg (modeHatTheta Lz u n k)
  have hz := radL2Norm_nonneg (modeHatZ Lz u n k)
  have hsq : radL2Norm (modeHatR Lz u n k) ^ 2 + radL2Norm (modeHatTheta Lz u n k) ^ 2 +
      radL2Norm (modeHatZ Lz u n k) ^ 2 ≤
      (radL2Norm (modeHatR Lz u n k) + radL2Norm (modeHatTheta Lz u n k) + radL2Norm (modeHatZ Lz u n k)) ^ 2 := by
    nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))

/-! ## Box Frequency Elementary Bounds -/

lemma box_n_l_bounds {n : ℤ} {l ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hbox : ν * modeKappa n l ^ 2 < 4) :
    |l| ≤ 2 * ν ^ (-(1 / 2 : ℝ)) ∧ |(n : ℝ)| ≤ 3 * ν ^ (-(1 / 2 : ℝ)) ∧
    |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) ≤ 4 * ν ^ (-(7 / 16 : ℝ)) := by
  have hκ_sq : modeKappa n l ^ 2 = (max ((|n| : ℝ) - 1) 0) ^ 2 + l ^ 2 := by
    unfold modeKappa; exact Real.sq_sqrt (by positivity)
  have hbox' : (max ((|n| : ℝ) - 1) 0) ^ 2 + l ^ 2 ≤ 4 / ν := by
    rw [← hκ_sq, le_div_iff₀ hν0, mul_comm]; exact hbox.le
  have hl_box : |l| ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by
    have hsq : |l| ^ 2 ≤ (2 * ν ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [sq_abs, mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν0.le]
      norm_num; rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      linarith [sq_nonneg (max ((|n| : ℝ) - 1) 0)]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hn_box : |(n : ℝ)| ≤ 3 * ν ^ (-(1 / 2 : ℝ)) := by
    have hmax_le : max ((|n| : ℝ) - 1) 0 ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by
      have hsq : (max ((|n| : ℝ) - 1) 0) ^ 2 ≤ (2 * ν ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν0.le]
        norm_num; rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        linarith [sq_nonneg l]
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
    have h1_le : (1 : ℝ) ≤ ν ^ (-(1 / 2 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
    have hle1 : |(n : ℝ)| - 1 ≤ max ((|n| : ℝ) - 1) 0 := by
      have : (|n| : ℝ) = |(n : ℝ)| := by exact_mod_cast rfl
      rw [← this]; exact le_max_left _ _
    linarith
  have hsum : |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) ≤ 4 * ν ^ (-(7 / 16 : ℝ)) := by
    have h1 : |(n : ℝ)| ^ (1 / 4 : ℝ) ≤ 2 * ν ^ (-(7 / 16 : ℝ)) := by
      have ha := Real.rpow_le_rpow (abs_nonneg _) hn_box (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hν0.le _), ← Real.rpow_mul hν0.le] at ha
      norm_num at ha
      have h314 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have h : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hc; push Not at hc
        have hlt : (2 : ℝ) ^ 4 < ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
        linarith
      have hnu_le : ν ^ (-(1 / 8 : ℝ)) ≤ ν ^ (-(7 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      exact ha.trans (mul_le_mul h314 hnu_le (Real.rpow_nonneg hν0.le _) (by norm_num))
    have h2 : |l| ^ (7 / 8 : ℝ) ≤ 2 * ν ^ (-(7 / 16 : ℝ)) := by
      have hb := Real.rpow_le_rpow (abs_nonneg _) hl_box (by norm_num : (0 : ℝ) ≤ 7 / 8)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hν0.le _), ← Real.rpow_mul hν0.le] at hb
      norm_num at hb
      have h278 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _
      exact hb.trans (mul_le_mul_of_nonneg_right h278 (Real.rpow_nonneg hν0.le _))
    linarith
  exact ⟨hl_box, hn_box, hsum⟩

lemma box_ur_factor_le_three {n : ℤ} (hn : n ≠ 0) (l : ℝ) :
    (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) ≤ 3 := by
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hsq_ge_n : |(n : ℝ)| ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg l])
  have hsq_ge_l : |l| ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (n : ℝ)])
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := hn1.trans hsq_ge_n
  have hn14 : |(n : ℝ)| ^ (1 / 4 : ℝ) ≤ |(n : ℝ)| := by
    calc |(n : ℝ)| ^ (1 / 4 : ℝ) ≤ |(n : ℝ)| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = |(n : ℝ)| := Real.rpow_one _
  have hl78 : |l| ^ (7 / 8 : ℝ) ≤ 1 + |l| := by
    by_cases hl1 : |l| ≤ 1
    · have : |l| ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg l) hl1 (by norm_num)
      linarith [abs_nonneg l]
    · push Not at hl1
      have : |l| ^ (7 / 8 : ℝ) ≤ |l| := by
        calc |l| ^ (7 / 8 : ℝ) ≤ |l| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl1.le (by norm_num)
          _ = |l| := Real.rpow_one _
      linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hn1, hsq_ge_n, hsq_ge_l, hsq_ge1, hn14, hl78]

/-! ## Complete Proof of Theorem 1.1 (`thm:linear`) -/

/-- Modal product with independent resolvent parameters. The spatial
Parseval factor converts the global product constant to a modal one. -/
def CrossModeBound (Lz ν μ M : ℝ) (f u : Space3 → Space3C) : Prop :=
  ∀ (t : ℂ) (g v : Space3 → Space3C), -μ ≤ t.re → InH2Pipe Lz g →
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz g x = 0) → IsResolventSol Lz ν t g v →
    ∀ n k : ℤ, radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz v n k) ≤
      (2 * Real.pi * Lz) * M * modeNormH2 Lz f n k * modeNormH2 Lz g n k

private lemma high_mode (Lz : ℝ) {hLz : 0 < Lz} (hPDE : LinearInputs Lz hLz)
    {ν μ : ℝ} (hν0 : 0 < ν) (hμ_le_half : μ ≤ 1 / 2)
    {s : ℂ} {f u : Space3 → Space3C} (hs : -μ ≤ s.re) (hsol : IsResolventSol Lz ν s f u)
    (hax : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0)
    {n k : ℤ} (hk : k ≠ 0) (hreg1 : 4 ≤ ν * modeKappa n (axialWave Lz k) ^ 2) :
    modeNormL2 Lz u n k ≤ (1 / 2 : ℝ) * modeNormH2 Lz f n k ∧
    |axialWave Lz k| * modeNormL2 Lz u n k ≤ ν ^ (-(1 / 2 : ℝ)) * modeNormH2 Lz f n k := by
  obtain ⟨hf_ord, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmodes⟩ :=
    hPDE.fourier_parseval_and_mode_ode ν s f u hν0 hsol hax
  obtain ⟨⟨grad_m, _, hcoerc_m, hen_m⟩, _, _⟩ := hmodes n k hk
  have hf2_nn : 0 ≤ modeNormH2 Lz f n k := Real.sqrt_nonneg _
  have hfL2_le := (hf_ord (n, k)).2.1.trans (hf_ord (n, k)).2.2.1
  let l := axialWave Lz k
  have hl_pos : 0 < |l| := lt_of_lt_of_le (by positivity) (axial_wave_abs_ge hLz hk)
  have hl_le_κ : |l| ≤ modeKappa n l := by
    unfold modeKappa; rw [← Real.sqrt_sq hl_pos.le, sq_abs]
    exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (max ((|n| : ℝ) - 1) 0)])
  have h2rz : 2 * radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k) ≤ modeNormL2 Lz u n k ^ 2 := by
    have hr := radL2Norm_le_modeNormL2_R Lz u n k
    have hz := radL2Norm_le_modeNormL2_Z Lz u n k
    have hsq : modeNormL2 Lz u n k ^ 2 = radL2Norm (modeHatR Lz u n k) ^ 2 +
        radL2Norm (modeHatTheta Lz u n k) ^ 2 + radL2Norm (modeHatZ Lz u n k) ^ 2 := by
      unfold modeNormL2; exact Real.sq_sqrt (by positivity)
    nlinarith only [sq_nonneg (radL2Norm (modeHatR Lz u n k) - radL2Norm (modeHatZ Lz u n k)),
      sq_nonneg (radL2Norm (modeHatTheta Lz u n k)), hsq]
  have hen1 : ν * grad_m ^ 2 - μ * modeNormL2 Lz u n k ^ 2 ≤
      modeNormL2 Lz u n k ^ 2 + modeNormH2 Lz f n k * modeNormL2 Lz u n k := by
    have h1 : -μ * modeNormL2 Lz u n k ^ 2 ≤ s.re * modeNormL2 Lz u n k ^ 2 :=
      mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    have h2 : modeNormL2 Lz f n k * modeNormL2 Lz u n k ≤ modeNormH2 Lz f n k * modeNormL2 Lz u n k :=
      mul_le_mul_of_nonneg_right hfL2_le (modeNormL2_nonneg Lz u n k)
    linarith only [hen_m, h1, h2, h2rz]
  exact thm_3_8_regime1 hν0 hμ_le_half hreg1 (modeNormL2_nonneg Lz u n k) hf2_nn hl_le_κ hcoerc_m hen1

set_option maxHeartbeats 900000 in
private lemma h2_resolvent_estimate
    (hCWZ : CWZ2023Inputs) (Lz : ℝ) (hLz : 0 < Lz) (hPDE : LinearInputs Lz hLz)
    {C_l C_box C_axi c_mu : ℝ}
    (hCl_def : C_l = max (1 : ℝ) ((2 * Real.pi / Lz) ^ (-(1 : ℝ))))
    (hCbox_def : C_box = (4 * hPDE.C_pde) * (hCWZ.C_cwz * C_l +
      (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * C_l)))
    (hCaxi_def : C_axi = 2 * hPDE.C_pde * (hCWZ.C_cwz * C_l +
      4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l))
    (hcmu_def : c_mu = cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
    (hCbox_ge1 : 1 ≤ C_box) (hCaxi_ge1 : 1 ≤ C_axi) :
    ∃ bound : ℝ, ∀ C_res : ℝ, bound ≤ C_res →
      ∀ ν : ℝ, 0 < ν → ν ≤ nu0Of hCWZ Lz →
        let μ := cStarOf hCWZ * (ν / Lz) ^ (1 / 2 : ℝ)
        ∀ (s : ℂ) (f : Space3 → Space3C), -μ ≤ s.re → InH2Pipe Lz f →
        (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
        ∀ u : Space3 → Space3C, IsResolventSol Lz ν s f u →
        normL2Pipe Lz (compR_C u) ≤ C_res * ν ^ (-(5 / 8 : ℝ)) * normH2Pipe Lz f ∧
        normL2Pipe Lz u ≤ C_res * ν ^ (-(27 / 32 : ℝ)) * normH2Pipe Lz f ∧
        Summable (fun p : ℤ × ℤ => if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ∧
        (∑' p : ℤ × ℤ, if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ≤
          C_res * ν ^ (-(5 / 4 : ℝ)) * normH2Pipe Lz f ^ 2 ∧
        normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) + normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ≤
          C_res * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f ∧
        CrossModeBound Lz ν μ (C_res * ν ^ (-(5 / 4 : ℝ))) f u := by
  have hnu0_info := nu0Of_pos_and_lt_one hCWZ hLz hPDE
  have hCl_ge1 : 1 ≤ C_l := by rw [hCl_def]; exact le_max_left _ _
  have hCl_pos : 0 < C_l := lt_of_lt_of_le one_pos hCl_ge1
  have hlmin : 0 < 2 * Real.pi / Lz := div_pos (mul_pos two_pos Real.pi_pos) hLz
  have hCbox_pos : 0 < C_box := lt_of_lt_of_le one_pos hCbox_ge1
  have hCaxi_pos : 0 < C_axi := lt_of_lt_of_le one_pos hCaxi_ge1
  have hc_mu_pos : 0 < c_mu := by rw [hcmu_def]; exact mul_pos (cStarOf_pos hCWZ) (Real.rpow_pos_of_pos hLz _)
  obtain ⟨K_r3, hKr3_def⟩ : ∃ x : ℝ, x = (2 * c_mu) ^ (1 / 2 : ℝ) + 1 := ⟨_, rfl⟩
  have hKr3_pos : 0 < K_r3 := by rw [hKr3_def]; positivity
  obtain ⟨C_p1_ur, hCp1ur_def⟩ : ∃ x : ℝ, x = max (6 * C_box) (C_l * C_axi) := ⟨_, rfl⟩
  have hCp1ur_pos : 0 < C_p1_ur := by rw [hCp1ur_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨C_p1_prod_mode, hCp1pm_def⟩ : ∃ x : ℝ, x = max (16 * Real.sqrt 2 * C_box ^ 2 * C_l ^ 2) ((C_l * C_axi) ^ 2) := ⟨_, rfl⟩
  have hCp1pm_pos : 0 < C_p1_prod_mode := by rw [hCp1pm_def]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨C_p1_prod, hCp1prod_def⟩ : ∃ x : ℝ, x = C_p1_prod_mode * (2 * Real.pi * Lz)⁻¹ := ⟨_, rfl⟩
  obtain ⟨C_p1_dz, hCp1dz_def⟩ : ∃ x : ℝ, x = 2 * max (16 * C_box) C_axi := ⟨_, rfl⟩
  have hCp1dz_pos : 0 < C_p1_dz := by rw [hCp1dz_def]; exact mul_pos two_pos (lt_of_lt_of_le hCaxi_pos (le_max_right _ _))
  obtain ⟨C_r2_prod, hCr2p_def⟩ : ∃ x : ℝ, x = max 1 (16 * Real.sqrt 2 * C_box ^ 2 * C_l ^ 2 * (2 * c_mu) ^ (-(1 / 8 : ℝ))) := ⟨_, rfl⟩
  have hCr2p_ge1 : 1 ≤ C_r2_prod := by rw [hCr2p_def]; exact le_max_left _ _
  obtain ⟨C_r2_u, hCr2u_def⟩ : ∃ x : ℝ, x = ((8 * C_r2_prod + 2 / c_mu) / c_mu) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_r3_u, hCr3u_def⟩ : ∃ x : ℝ, x = (7 * C_box * C_l) * (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨C_p1_u, hCp1u_def⟩ : ∃ x : ℝ, x = max (max C_r2_u C_r3_u) (2 * C_l * C_axi + hCWZ.C_cwz * C_l + 1) := ⟨_, rfl⟩
  have hCp1u_ge1 : 1 ≤ C_p1_u := by
    rw [hCp1u_def]
    have ha : 0 ≤ 2 * C_l * C_axi := by positivity
    have hb : 0 ≤ hCWZ.C_cwz * C_l := mul_nonneg (by linarith [hCWZ.hC]) hCl_pos.le
    exact (by linarith : (1 : ℝ) ≤ 2 * C_l * C_axi + hCWZ.C_cwz * C_l + 1).trans (le_max_right _ _)
  have hCp1u_pos : 0 < C_p1_u := lt_of_lt_of_le one_pos hCp1u_ge1
  refine ⟨max (max C_p1_ur C_p1_u) (max C_p1_prod C_p1_dz), ?_⟩
  intro C_res hres ν hν0 hν_le
  have hν1 : ν ≤ 1 := (hν_le.trans_lt hnu0_info.2).le
  intro μ
  have hμ_formula : μ = c_mu * ν ^ (1 / 2 : ℝ) := by
    rw [hcmu_def]; dsimp only [μ]
    rw [Real.div_rpow hν0.le hLz.le, div_eq_mul_inv, ← Real.rpow_neg hLz.le]; ring
  have hμ_pos : 0 < μ := by rw [hμ_formula]; exact mul_pos hc_mu_pos (Real.rpow_pos_of_pos hν0 _)
  have hμ_le_half : μ ≤ 1 / 2 := (nu0_properties hCWZ hLz hPDE hν0 hν_le (l := 2 * Real.pi / Lz) (by rw [abs_of_pos hlmin])).2.2.1
  intro s f hs hfH2 hax u hsol
  have hF := hPDE.fourier_parseval_and_mode_ode ν s f u hν0 hsol hax
  obtain ⟨hf_ord, _, _, hfH2_sum, _, hfH2_pars, _, _, _, hpars_r, hpars_z, hpars_u, hpars_dzr, hpars_dzz, hu0_k0, hmodes⟩ := hF
  specialize hfH2_sum hfH2
  have hfH2_p := hfH2_pars hfH2
  -- Prove all four mode-wise bounds for every `(n, k)`
  have hpair : ∀ (t : ℂ) (g v : Space3 → Space3C), -μ ≤ t.re → InH2Pipe Lz g →
      (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz g x = 0) → IsResolventSol Lz ν t g v → ∀ p : ℤ × ℤ,
      radL2Norm (modeHatR Lz u p.1 p.2) ≤ C_p1_ur * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz f p.1 p.2 ∧
      modeNormL2 Lz u p.1 p.2 ≤ C_p1_u * ν ^ (-(27 / 32 : ℝ)) * modeNormH2 Lz f p.1 p.2 ∧
      radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz v p.1 p.2) ≤
        C_p1_prod_mode * ν ^ (-(5 / 4 : ℝ)) * (modeNormH2 Lz f p.1 p.2 * modeNormH2 Lz g p.1 p.2) ∧
      |axialWave Lz p.2| * radL2Norm (modeHatR Lz u p.1 p.2) ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f p.1 p.2 ∧
      |axialWave Lz p.2| * radL2Norm (modeHatZ Lz u p.1 p.2) ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f p.1 p.2 := by
    rintro t g v ht hg hgax hv ⟨n, k⟩
    have hg2_nn : 0 ≤ modeNormH2 Lz g n k := Real.sqrt_nonneg _
    have hf2_nn : 0 ≤ modeNormH2 Lz f n k := le_trans (hf_ord (n, k)).1 ((hf_ord (n, k)).2.1.trans (hf_ord (n, k)).2.2.1)
    by_cases hk : k = 0
    · subst hk
      have h0 := hu0_k0 (n, 0) rfl
      have hm0 : modeNormL2 Lz u n 0 = 0 := by unfold modeNormL2; rw [h0.1, h0.2.1, h0.2.2]; simp
      simp only [h0.1, h0.2.2, hm0, mul_zero, zero_mul]
      have hCp1u_nn : 0 ≤ C_p1_u := hCp1u_pos.le
      exact ⟨by positivity, mul_nonneg (mul_nonneg hCp1u_nn (Real.rpow_nonneg hν0.le _)) hf2_nn, by positivity, by positivity, by positivity⟩
    · set l := axialWave Lz k
      have hl_ge : 2 * Real.pi / Lz ≤ |l| := axial_wave_abs_ge hLz hk
      have hl_pos : 0 < |l| := lt_of_lt_of_le hlmin hl_ge
      have hfL2_le : modeNormL2 Lz f n k ≤ modeNormH2 Lz f n k := (hf_ord (n, k)).2.1.trans (hf_ord (n, k)).2.2.1
      have hfH1_le : modeNormH1 Lz f n k ≤ modeNormH2 Lz f n k := (hf_ord (n, k)).2.2.1
      by_cases hn : n = 0
      · subst hn
        obtain ⟨huth, hmer_fn⟩ := axi_mode_bounds hCWZ hLz hPDE hν0 hν_le hs hfH2.1.1 hsol hax hk
        obtain ⟨hdz, hrz⟩ := hmer_fn hfH2.1
        rw [← hCl_def] at huth hdz hrz
        rw [← hCaxi_def] at hdz hrz
        have hr_le : radL2Norm (modeHatR Lz u 0 k) ≤ C_l * C_axi * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz f 0 k := by
          have h1 : radL2Norm (modeHatR Lz u 0 k) ≤ (C_l * C_axi) * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k := by
            linarith only [hrz, radL2Norm_nonneg (modeHatZ Lz u 0 k)]
          exact h1.trans (mul_le_mul_of_nonneg_left hfH1_le (by positivity))
        have hz_le : radL2Norm (modeHatZ Lz u 0 k) ≤ C_l * C_axi * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz f 0 k := by
          have h1 : radL2Norm (modeHatZ Lz u 0 k) ≤ (C_l * C_axi) * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k := by
            linarith only [hrz, radL2Norm_nonneg (modeHatR Lz u 0 k)]
          exact h1.trans (mul_le_mul_of_nonneg_left hfH1_le (by positivity))
        have hth_le : radL2Norm (modeHatTheta Lz u 0 k) ≤ (hCWZ.C_cwz * C_l) * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz f 0 k := by
          have hp : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
          have hCCl_nn : 0 ≤ hCWZ.C_cwz * C_l := mul_nonneg (by linarith only [hCWZ.hC]) hCl_pos.le
          exact huth.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hCCl_nn) hfL2_le (hf_ord (0, k)).1
            (mul_nonneg hCCl_nn (Real.rpow_nonneg hν0.le _)))
        have hu_le : modeNormL2 Lz u 0 k ≤ C_p1_u * ν ^ (-(27 / 32 : ℝ)) * modeNormH2 Lz f 0 k := by
          have hsum := modeNormL2_le_sum Lz u 0 k
          have hp : ν ^ (-(5 / 8 : ℝ)) ≤ ν ^ (-(27 / 32 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
          have hC : 2 * C_l * C_axi + hCWZ.C_cwz * C_l ≤ C_p1_u := by rw [hCp1u_def]; exact le_trans (by linarith only []) (le_max_right _ _)
          calc modeNormL2 Lz u 0 k ≤ (2 * C_l * C_axi + hCWZ.C_cwz * C_l) * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz f 0 k := by linarith only [hsum, hr_le, hz_le, hth_le]
            _ ≤ C_p1_u * ν ^ (-(27 / 32 : ℝ)) * modeNormH2 Lz f 0 k := by gcongr
        have hz_v : radL2Norm (modeHatZ Lz v 0 k) ≤ C_l * C_axi * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz g 0 k := by
          have hrv := ((axi_mode_bounds hCWZ hLz hPDE hν0 hν_le ht hg.1.1 hv hgax hk).2 hg.1).2
          rw [← hCl_def, ← hCaxi_def] at hrv
          have hgo := (hPDE.fourier_parseval_and_mode_ode ν t g v hν0 hv hgax).1 (0, k)
          exact ((le_add_of_nonneg_left (radL2Norm_nonneg _)).trans hrv).trans
            (mul_le_mul_of_nonneg_left hgo.2.2.1 (by positivity))
        have hprod_le : radL2Norm (modeHatR Lz u 0 k) * radL2Norm (modeHatZ Lz v 0 k) ≤
            C_p1_prod_mode * ν ^ (-(5 / 4 : ℝ)) * (modeNormH2 Lz f 0 k * modeNormH2 Lz g 0 k) := by
          have hmul := mul_le_mul hr_le hz_v (radL2Norm_nonneg _) (by positivity)
          have hp : ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(5 / 8 : ℝ)) = ν ^ (-(5 / 4 : ℝ)) := by
            rw [← Real.rpow_add hν0]; norm_num
          have hC : (C_l * C_axi) ^ 2 ≤ C_p1_prod_mode := by rw [hCp1pm_def]; exact le_max_right _ _
          calc radL2Norm (modeHatR Lz u 0 k) * radL2Norm (modeHatZ Lz v 0 k)
              ≤ (C_l * C_axi) ^ 2 * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(5 / 8 : ℝ))) * (modeNormH2 Lz f 0 k * modeNormH2 Lz g 0 k) := by linarith only [hmul]
            _ = (C_l * C_axi) ^ 2 * ν ^ (-(5 / 4 : ℝ)) * (modeNormH2 Lz f 0 k * modeNormH2 Lz g 0 k) := by rw [hp]
            _ ≤ C_p1_prod_mode * ν ^ (-(5 / 4 : ℝ)) * (modeNormH2 Lz f 0 k * modeNormH2 Lz g 0 k) := by gcongr
        have hdz_le : |l| * (radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k)) ≤
            (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f 0 k := by
          have hp : ν ^ (-(5 / 8 : ℝ)) ≤ ν ^ (-(17 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
          have hC : C_axi ≤ C_p1_dz / 2 := by rw [hCp1dz_def]; linarith only [le_max_right (16 * C_box) C_axi]
          exact hdz.trans (mul_le_mul (mul_le_mul hC hp (Real.rpow_nonneg hν0.le _) (by positivity)) hfH1_le
            ((hf_ord (0, k)).1.trans (hf_ord (0, k)).2.1) (by positivity))
        refine ⟨hr_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hCp1ur_def]; exact le_max_right _ _) (Real.rpow_nonneg hν0.le _)) hf2_nn),
          hu_le, hprod_le,
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (radL2Norm_nonneg _)) hl_pos.le).trans hdz_le,
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (radL2Norm_nonneg _)) hl_pos.le).trans hdz_le⟩
      · -- Non-axisymmetric `n ≠ 0`
        obtain ⟨⟨grad_m, hgrad_nn, hcoerc_m, hen_m⟩, _, _⟩ := hmodes n k hk
        by_cases hreg1 : 4 ≤ ν * modeKappa n l ^ 2
        · -- Regime 1 (`ν κ² ≥ 4`)
          obtain ⟨hu1, hlu1⟩ := high_mode Lz hPDE hν0 hμ_le_half hs hsol hax hk hreg1
          have hr1 := (radL2Norm_le_modeNormL2_R Lz u n k).trans hu1
          have hv1 := (high_mode Lz hPDE hν0 hμ_le_half ht hv hgax hk hreg1).1
          have hz1 := (radL2Norm_le_modeNormL2_Z Lz v n k).trans hv1
          have h1_58 : (1 : ℝ) ≤ ν ^ (-(5 / 8 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
          have h1_27 : (1 : ℝ) ≤ ν ^ (-(27 / 32 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
          have h1_54 : (1 : ℝ) ≤ ν ^ (-(5 / 4 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
          have h12_17 : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(17 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
          have hCp1ur : (1 / 2 : ℝ) ≤ C_p1_ur := by rw [hCp1ur_def]; exact le_trans (by linarith only [hCbox_ge1]) (le_max_left _ _)
          have hCp1u : (1 / 2 : ℝ) ≤ C_p1_u := by linarith only [hCp1u_ge1]
          have hCp1pr : (1 / 4 : ℝ) ≤ C_p1_prod_mode := by
            rw [hCp1pm_def]
            have ha : (1 : ℝ) ≤ C_axi ^ 2 := one_le_pow₀ hCaxi_ge1
            have hb : (1 : ℝ) ≤ C_l ^ 2 := one_le_pow₀ hCl_ge1
            have h1 : (1 / 4 : ℝ) ≤ (C_l * C_axi) ^ 2 := by nlinarith only [ha, hb, mul_pow C_l C_axi 2]
            exact h1.trans (le_max_right _ _)
          have hCp1dz : (1 : ℝ) ≤ C_p1_dz / 2 := by rw [hCp1dz_def]; linarith only [hCaxi_ge1, le_max_right (16 * C_box) C_axi]
          refine ⟨hr1.trans (by calc (1 / 2 : ℝ) * modeNormH2 Lz f n k = (1 / 2) * 1 * modeNormH2 Lz f n k := by ring
              _ ≤ C_p1_ur * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz f n k := by gcongr),
            hu1.trans (by calc (1 / 2 : ℝ) * modeNormH2 Lz f n k = (1 / 2) * 1 * modeNormH2 Lz f n k := by ring
              _ ≤ C_p1_u * ν ^ (-(27 / 32 : ℝ)) * modeNormH2 Lz f n k := by gcongr),
            (mul_le_mul hr1 hz1 (radL2Norm_nonneg _) (by positivity)).trans (by
              calc (1 / 2 : ℝ) * modeNormH2 Lz f n k * ((1 / 2) * modeNormH2 Lz g n k)
                  = (1 / 4) * 1 * (modeNormH2 Lz f n k * modeNormH2 Lz g n k) := by ring
                _ ≤ C_p1_prod_mode * ν ^ (-(5 / 4 : ℝ)) * (modeNormH2 Lz f n k * modeNormH2 Lz g n k) := by gcongr),
            (mul_le_mul_of_nonneg_left (radL2Norm_le_modeNormL2_R Lz u n k) hl_pos.le).trans (hlu1.trans (by
              calc ν ^ (-(1 / 2 : ℝ)) * modeNormH2 Lz f n k = 1 * ν ^ (-(1 / 2 : ℝ)) * modeNormH2 Lz f n k := by ring
                _ ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f n k := by gcongr)),
            (mul_le_mul_of_nonneg_left (radL2Norm_le_modeNormL2_Z Lz u n k) hl_pos.le).trans (hlu1.trans (by
              calc ν ^ (-(1 / 2 : ℝ)) * modeNormH2 Lz f n k = 1 * ν ^ (-(1 / 2 : ℝ)) * modeNormH2 Lz f n k := by ring
                _ ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f n k := by gcongr))⟩
        · -- Regimes 2 & 3: finite box `ν κ² < 4`
          push Not at hreg1
          obtain ⟨hur_b, huz_b, huth_b⟩ := nonaxi_box_mode_bounds hCWZ hLz hPDE hν0 hν_le hs hfH2 hsol hax hn hk hreg1
          rw [← hCl_def] at hur_b huz_b huth_b
          rw [← hCbox_def] at hur_b huz_b huth_b
          obtain ⟨hl_box, hn_box, hnl_box⟩ := box_n_l_bounds hν0 hν1 hreg1
          have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
          -- 1. `radL2Norm û_r`
          have hur_le : radL2Norm (modeHatR Lz u n k) ≤ C_p1_ur * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz f n k := by
            have hfac := box_ur_factor_le_three hn l
            calc radL2Norm (modeHatR Lz u n k) ≤ (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * 3 * modeNormH2 Lz f n k :=
                  hur_b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) hf2_nn)
              _ = (6 * C_box) * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz f n k := by ring
              _ ≤ C_p1_ur * ν ^ (-(5 / 8 : ℝ)) * modeNormH2 Lz f n k := by gcongr; rw [hCp1ur_def]; exact le_max_left _ _
          -- 2. Bilinear product with `(|n|+|l|)^{-1/4}` decay
          have hdecay (z F : ℝ) (hz : 0 ≤ z) (hF0 : 0 ≤ F)
              (hbound : z ≤ (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) *
                ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) * F) : radL2Norm (modeHatR Lz u n k) * z ≤
              (16 * Real.sqrt 2 * C_box ^ 2 * C_l ^ 2) * ν ^ (-(5 / 4 : ℝ)) *
                (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) * (modeNormH2 Lz f n k * F) := by
            have hsq_ge : (|(n : ℝ)| + |l|) / Real.sqrt 2 ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
              have h1 : (|(n : ℝ)| + |l|) ^ 2 ≤ (Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) * Real.sqrt 2) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]
                have hna : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
                have hla : |l| ^ 2 = l ^ 2 := sq_abs _
                nlinarith only [sq_nonneg (|(n : ℝ)| - |l|), hna, hla]
              exact (Real.le_sqrt_of_sq_le h1).trans_eq (Real.sqrt_sq (by positivity))
            have hdec := box_bilinear_decay hn hlmin hl_ge
            rw [← hCl_def] at hdec
            have hmul := mul_le_mul hur_b hbound hz (by positivity)
            have hnu54 : ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(5 / 8 : ℝ)) = ν ^ (-(5 / 4 : ℝ)) := by
              rw [← Real.rpow_add hν0]; norm_num
            have hdiv_le : ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) *
                ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) ≤
                Real.sqrt 2 * (((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) ^ 2) / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|))) := by
              have hpos1 : 0 < |(n : ℝ)| := lt_of_lt_of_le one_pos hn1
              have hpos2 : 0 < |(n : ℝ)| + |l| := add_pos hpos1 hl_pos
              have hpos3 : 0 < Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := Real.sqrt_pos.mpr (by positivity)
              have hinv : (Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ ≤ Real.sqrt 2 / (|(n : ℝ)| + |l|) := by
                rw [inv_le_iff_one_le_mul₀ hpos3, div_mul_eq_mul_div, one_le_div hpos2]
                have hsq_g := (div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mp hsq_ge
                linarith only [hsq_g]
              calc _ = (((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) ^ 2) / (|(n : ℝ)| * |l|)) * (Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ := by
                    rw [div_mul_div_comm]; ring
                _ ≤ (((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) ^ 2) / (|(n : ℝ)| * |l|)) * (Real.sqrt 2 / (|(n : ℝ)| + |l|)) :=
                    mul_le_mul_of_nonneg_left hinv (by positivity)
                _ = Real.sqrt 2 * (((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) ^ 2) / (|(n : ℝ)| * |l| * (|(n : ℝ)| + |l|))) := by
                    rw [div_mul_div_comm]; ring
            calc radL2Norm (modeHatR Lz u n k) * z
                ≤ (4 * C_box ^ 2) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(5 / 8 : ℝ))) *
                    ((( |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) *
                     ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|)) * (modeNormH2 Lz f n k * F) := by
                    exact hmul.trans_eq (by ring)
              _ = (4 * C_box ^ 2) * ν ^ (-(5 / 4 : ℝ)) * _ * (modeNormH2 Lz f n k * F) := by rw [hnu54]
              _ ≤ (4 * C_box ^ 2) * ν ^ (-(5 / 4 : ℝ)) *
                  (Real.sqrt 2 * ((4 * C_l ^ 2) * (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)))) * (modeNormH2 Lz f n k * F) := by
                  have hstep := hdiv_le.trans (mul_le_mul_of_nonneg_left hdec (Real.sqrt_nonneg 2))
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity)) (mul_nonneg hf2_nn hF0)
              _ = (16 * Real.sqrt 2 * C_box ^ 2 * C_l ^ 2) * ν ^ (-(5 / 4 : ℝ)) *
                  (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) * (modeNormH2 Lz f n k * F) := by ring
          have hprod_decay := hdecay _ _ (radL2Norm_nonneg _) hf2_nn huz_b
          rw [← sq] at hprod_decay
          have hvz := (nonaxi_box_mode_bounds hCWZ hLz hPDE hν0 hν_le ht hg hv hgax hn hk hreg1).2.1
          rw [← hCl_def, ← hCbox_def] at hvz
          have hpair_decay := hdecay _ _ (radL2Norm_nonneg _) hg2_nn hvz
          have hprod_le : radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz v n k) ≤
              C_p1_prod_mode * ν ^ (-(5 / 4 : ℝ)) * (modeNormH2 Lz f n k * modeNormH2 Lz g n k) := by
            have hsum_ge1 : (1 : ℝ) ≤ |(n : ℝ)| + |l| := by linarith only [hn1, hl_pos]
            have hdec1 : (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
              calc (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) ≤ (|(n : ℝ)| + |l|) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hsum_ge1 (by norm_num)
                _ = 1 := Real.rpow_zero _
            have h1 := hpair_decay.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdec1 (by positivity)) (mul_nonneg hf2_nn hg2_nn))
            rw [mul_one] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hCp1pm_def]; exact le_max_left _ _) (Real.rpow_nonneg hν0.le _)) (mul_nonneg hf2_nn hg2_nn))
          -- 3. Axial derivative `|l| û_r` and `|l| û_z`
          have hnu17 : ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 16 : ℝ)) = ν ^ (-(17 / 16 : ℝ)) := by
            rw [← Real.rpow_add hν0]; norm_num
          have hdz_C : 8 * C_box ≤ C_p1_dz / 2 := by rw [hCp1dz_def]; linarith only [hCbox_pos, le_max_left (16 * C_box) C_axi]
          have hdzr : |l| * radL2Norm (modeHatR Lz u n k) ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f n k := by
            have hrat : |l| / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hl_sq : |l| ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
                rw [← Real.sqrt_sq hl_pos.le, sq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (n : ℝ)])
              nlinarith only [hn1, hl_sq, hl_pos]
            calc |l| * radL2Norm (modeHatR Lz u n k)
                ≤ (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) *
                    ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * (|l| / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)))) * modeNormH2 Lz f n k :=
                  (mul_le_mul_of_nonneg_left hur_b hl_pos.le).trans_eq (by ring)
              _ ≤ (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((4 * ν ^ (-(7 / 16 : ℝ))) * 1) * modeNormH2 Lz f n k :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (mul_le_mul hnl_box hrat (by positivity) (by positivity)) (by positivity)) hf2_nn
              _ = (8 * C_box) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 16 : ℝ))) * modeNormH2 Lz f n k := by ring
              _ = (8 * C_box) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f n k := by rw [hnu17]
              _ ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f n k := by gcongr
          have hdzz : |l| * radL2Norm (modeHatZ Lz u n k) ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f n k := by
            have hdiv : |l| * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) = |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) :=
              mul_div_cancel₀ _ hl_pos.ne'
            calc |l| * radL2Norm (modeHatZ Lz u n k)
                ≤ |l| * ((2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) * modeNormH2 Lz f n k) :=
                  mul_le_mul_of_nonneg_left huz_b hl_pos.le
              _ = (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * (|l| * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|)) * modeNormH2 Lz f n k := by ring
              _ = (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k := by rw [hdiv]
              _ ≤ (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * (4 * ν ^ (-(7 / 16 : ℝ))) * modeNormH2 Lz f n k := by gcongr
              _ = (8 * C_box) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 16 : ℝ))) * modeNormH2 Lz f n k := by ring
              _ = (8 * C_box) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f n k := by rw [hnu17]
              _ ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * modeNormH2 Lz f n k := by gcongr
          -- 4. Full `modeNormL2 u` via Regime 2 (`2μ ≤ ν κ²`) vs Regime 3 (`ν κ² < 2μ`)
          have hu_le : modeNormL2 Lz u n k ≤ C_p1_u * ν ^ (-(27 / 32 : ℝ)) * modeNormH2 Lz f n k := by
            by_cases hreg2 : 2 * μ ≤ ν * modeKappa n l ^ 2
            · -- Regime 2: call `thm_3_8_regime2`!
              have hκ_lo : (2 * c_mu) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 4 : ℝ)) ≤ modeKappa n l := by
                have hsq : ((2 * c_mu) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 4 : ℝ))) ^ 2 ≤ modeKappa n l ^ 2 := by
                  rw [mul_pow, ← Real.rpow_natCast ((2 * c_mu) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
                    ← Real.rpow_natCast (ν ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hν0.le]
                  norm_num
                  rw [hμ_formula] at hreg2
                  have h1 : 2 * c_mu * ν ^ (-(1 / 2 : ℝ)) ≤ modeKappa n l ^ 2 := by
                    have hdiv : 2 * (c_mu * ν ^ (1 / 2 : ℝ)) / ν ≤ modeKappa n l ^ 2 := by
                      rw [div_le_iff₀ hν0, mul_comm (modeKappa n l ^ 2) ν]; exact hreg2
                    refine (le_of_eq ?_).trans hdiv
                    have hnu_id : ν ^ (-(1 / 2 : ℝ)) = ν ^ (1 / 2 : ℝ) / ν := by
                      calc ν ^ (-(1 / 2 : ℝ)) = ν ^ (1 / 2 : ℝ) * ν ^ (-(1 : ℝ)) := by
                            rw [← Real.rpow_add hν0]; norm_num
                        _ = ν ^ (1 / 2 : ℝ) / ν := by rw [Real.rpow_neg_one, ← div_eq_mul_inv]
                    rw [hnu_id]; ring
                  exact h1
                exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
              have hsum_ge_κ : modeKappa n l ≤ |(n : ℝ)| + |l| := by
                unfold modeKappa
                have h1 : (max ((|n| : ℝ) - 1) 0) ^ 2 + l ^ 2 ≤ (|(n : ℝ)| + |l|) ^ 2 := by
                  have hcast : (|n| : ℝ) = |(n : ℝ)| := by exact_mod_cast rfl
                  have hmax_le : max ((|n| : ℝ) - 1) 0 ≤ |(n : ℝ)| := max_le (by linarith only [hcast]) (abs_nonneg _)
                  have hmax_nn : 0 ≤ max ((|n| : ℝ) - 1) 0 := le_max_right _ _
                  have hl2 : |l| ^ 2 = l ^ 2 := sq_abs l
                  nlinarith only [hmax_le, hmax_nn, hl2, abs_nonneg (n : ℝ), abs_nonneg l]
                exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
              have hdec_r2 : (|(n : ℝ)| + |l|) ^ (-(1 / 4 : ℝ)) ≤ (2 * c_mu) ^ (-(1 / 8 : ℝ)) * ν ^ (1 / 16 : ℝ) := by
                have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (hκ_lo.trans hsum_ge_κ) (by norm_num : -(1 / 4 : ℝ) ≤ 0)
                rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hν0.le _), ← Real.rpow_mul (by positivity),
                  ← Real.rpow_mul hν0.le] at h1
                norm_num at h1; exact h1
              have hprod_r2 : radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k) ≤
                  C_r2_prod * ν ^ (-(19 / 16 : ℝ)) * modeNormH2 Lz f n k ^ 2 := by
                have hnu19 : ν ^ (-(5 / 4 : ℝ)) * ν ^ (1 / 16 : ℝ) = ν ^ (-(19 / 16 : ℝ)) := by
                  rw [← Real.rpow_add hν0]; norm_num
                calc radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k)
                    ≤ (16 * Real.sqrt 2 * C_box ^ 2 * C_l ^ 2) * ν ^ (-(5 / 4 : ℝ)) *
                        ((2 * c_mu) ^ (-(1 / 8 : ℝ)) * ν ^ (1 / 16 : ℝ)) * modeNormH2 Lz f n k ^ 2 :=
                      hprod_decay.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec_r2 (by positivity)) (sq_nonneg _))
                  _ = (16 * Real.sqrt 2 * C_box ^ 2 * C_l ^ 2 * (2 * c_mu) ^ (-(1 / 8 : ℝ))) *
                      (ν ^ (-(5 / 4 : ℝ)) * ν ^ (1 / 16 : ℝ)) * modeNormH2 Lz f n k ^ 2 := by ring
                  _ = (16 * Real.sqrt 2 * C_box ^ 2 * C_l ^ 2 * (2 * c_mu) ^ (-(1 / 8 : ℝ))) *
                      ν ^ (-(19 / 16 : ℝ)) * modeNormH2 Lz f n k ^ 2 := by rw [hnu19]
                  _ ≤ C_r2_prod * ν ^ (-(19 / 16 : ℝ)) * modeNormH2 Lz f n k ^ 2 := by gcongr; rw [hCr2p_def]; exact le_max_right _ _
              have hen2 : ν * grad_m ^ 2 - μ * modeNormL2 Lz u n k ^ 2 ≤
                  2 * (radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k)) +
                    modeNormH2 Lz f n k * modeNormL2 Lz u n k := by
                have h1 : -μ * modeNormL2 Lz u n k ^ 2 ≤ s.re * modeNormL2 Lz u n k ^ 2 :=
                  mul_le_mul_of_nonneg_right hs (sq_nonneg _)
                have h2 : modeNormL2 Lz f n k * modeNormL2 Lz u n k ≤ modeNormH2 Lz f n k * modeNormL2 Lz u n k :=
                  mul_le_mul_of_nonneg_right hfL2_le (modeNormL2_nonneg Lz u n k)
                linarith only [hen_m, h1, h2]
              have hr2 := thm_3_8_regime2 hν0 hν1 hμ_pos hμ_formula.ge hc_mu_pos hCr2p_ge1 hreg2
                (modeNormL2_nonneg Lz u n k) hf2_nn (Real.sqrt_nonneg _) hcoerc_m hen2 hprod_r2
              rw [← hCr2u_def] at hr2
              exact hr2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (by rw [hCp1u_def]; exact (le_max_left _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hν0.le _)) hf2_nn)
            · -- Regime 3 (`ν κ² < 2μ`): `|l|, |n| ≤ K_r3 ν^{-1/4}`
              push Not at hreg2
              have hκ_hi : modeKappa n l ≤ (2 * c_mu) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 4 : ℝ)) := by
                have hsq : modeKappa n l ^ 2 ≤ ((2 * c_mu) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 4 : ℝ))) ^ 2 := by
                  have hp1 : ((2 * c_mu) ^ (1 / 2 : ℝ)) ^ 2 = 2 * c_mu := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
                      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
                  have hp2 : (ν ^ (-(1 / 4 : ℝ))) ^ 2 = ν ^ (-(1 / 2 : ℝ)) := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hν0.le,
                      show (-(1 / 4 : ℝ)) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num]
                  rw [mul_pow, hp1, hp2]
                  rw [hμ_formula] at hreg2
                  have hdiv : modeKappa n l ^ 2 ≤ 2 * (c_mu * ν ^ (1 / 2 : ℝ)) / ν := by
                    rw [le_div_iff₀ hν0, mul_comm (modeKappa n l ^ 2) ν]; exact hreg2.le
                  refine hdiv.trans_eq ?_
                  have hnu_id : ν ^ (1 / 2 : ℝ) / ν = ν ^ (-(1 / 2 : ℝ)) := by
                    calc ν ^ (1 / 2 : ℝ) / ν = ν ^ (1 / 2 : ℝ) * ν ^ (-(1 : ℝ)) := by
                          rw [Real.rpow_neg_one, div_eq_mul_inv]
                      _ = ν ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hν0]; norm_num
                  calc 2 * (c_mu * ν ^ (1 / 2 : ℝ)) / ν = 2 * c_mu * (ν ^ (1 / 2 : ℝ) / ν) := by ring
                    _ = 2 * c_mu * ν ^ (-(1 / 2 : ℝ)) := by rw [hnu_id]
                exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
              have hl_r3 : |l| ≤ K_r3 * ν ^ (-(1 / 4 : ℝ)) := by
                have h1 : |l| ≤ modeKappa n l := by
                  unfold modeKappa; rw [← Real.sqrt_sq hl_pos.le, sq_abs]
                  exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (max ((|n| : ℝ) - 1) 0)])
                have h2 : (2 * c_mu) ^ (1 / 2 : ℝ) ≤ K_r3 := by rw [hKr3_def]; linarith only []
                exact h1.trans (hκ_hi.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hν0.le _)))
              have hn_r3 : |(n : ℝ)| ≤ K_r3 * ν ^ (-(1 / 4 : ℝ)) := by
                have h1 : (|(n : ℝ)| - 1) ≤ modeKappa n l := by
                  have hcast : (|n| : ℝ) = |(n : ℝ)| := by exact_mod_cast rfl
                  have hm : |(n : ℝ)| - 1 ≤ max ((|n| : ℝ) - 1) 0 := by rw [← hcast]; exact le_max_left _ _
                  have hm2 : max ((|n| : ℝ) - 1) 0 ≤ modeKappa n l := by
                    unfold modeKappa
                    exact (Real.sqrt_sq (le_max_right ((|n| : ℝ) - 1) 0)).symm.le.trans
                      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg l)))
                  exact hm.trans hm2
                have h1_le : (1 : ℝ) ≤ ν ^ (-(1 / 4 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
                have hdist : K_r3 * ν ^ (-(1 / 4 : ℝ)) = (2 * c_mu) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 4 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) := by
                  rw [hKr3_def]; ring
                linarith only [h1, hκ_hi, h1_le, hdist]
              have hnl_r3 : |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) ≤
                  (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ)) * ν ^ (-(7 / 32 : ℝ)) := by
                have ha := Real.rpow_le_rpow (abs_nonneg _) hn_r3 (by norm_num : (0 : ℝ) ≤ 1 / 4)
                rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hν0.le _), ← Real.rpow_mul hν0.le] at ha
                norm_num at ha
                have hb := Real.rpow_le_rpow (abs_nonneg _) hl_r3 (by norm_num : (0 : ℝ) ≤ 7 / 8)
                rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hν0.le _), ← Real.rpow_mul hν0.le] at hb
                norm_num at hb
                have hnu_le : ν ^ (-(1 / 16 : ℝ)) ≤ ν ^ (-(7 / 32 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
                have ha' : |(n : ℝ)| ^ (1 / 4 : ℝ) ≤ K_r3 ^ (1 / 4 : ℝ) * ν ^ (-(7 / 32 : ℝ)) :=
                  ha.trans (mul_le_mul_of_nonneg_left hnu_le (by positivity))
                linarith only [ha', hb]
              have hl_inv_le : |l|⁻¹ ≤ C_l := by
                rw [hCl_def, ← Real.rpow_neg_one]; exact neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
              have hnu27 : ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 32 : ℝ)) = ν ^ (-(27 / 32 : ℝ)) := by
                rw [← Real.rpow_add hν0]; norm_num
              have hur_r3 : radL2Norm (modeHatR Lz u n k) ≤
                  (2 * C_box * C_l) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k := by
                have hsq_ge1 : (1 : ℝ) ≤ |(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
                  have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
                    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith only [sq_abs (n : ℝ), sq_nonneg l, hn1])
                  nlinarith only [hn1, h1]
                have hinv : (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq_ge1
                have h1 : (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) ≤
                    |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) := by
                  rw [div_eq_mul_inv]; exact mul_le_of_le_one_right (by positivity) hinv
                calc radL2Norm (modeHatR Lz u n k) ≤ (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k :=
                      hur_b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hf2_nn)
                  _ ≤ (2 * C_box * C_l) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (le_mul_of_one_le_right (by positivity) hCl_ge1) (Real.rpow_nonneg hν0.le _)) (by positivity)) hf2_nn
              have huz_r3 : radL2Norm (modeHatZ Lz u n k) ≤
                  (2 * C_box * C_l) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k := by
                have h1 : (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l| ≤
                    C_l * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
                  rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hl_inv_le (by positivity)
                calc radL2Norm (modeHatZ Lz u n k) ≤ (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * (C_l * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ))) * modeNormH2 Lz f n k :=
                      huz_b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hf2_nn)
                  _ = (2 * C_box * C_l) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k := by ring
              have huth_r3 : radL2Norm (modeHatTheta Lz u n k) ≤
                  (3 * C_box * C_l) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k := by
                have h1 : (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |(n : ℝ)| ≤
                    |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) := div_le_self (by positivity) hn1
                calc radL2Norm (modeHatTheta Lz u n k) ≤ (3 * C_box) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k :=
                      huth_b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hf2_nn)
                  _ ≤ (3 * C_box * C_l) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (le_mul_of_one_le_right (by positivity) hCl_ge1) (Real.rpow_nonneg hν0.le _)) (by positivity)) hf2_nn
              have hsum := modeNormL2_le_sum Lz u n k
              calc modeNormL2 Lz u n k ≤ (7 * C_box * C_l) * ν ^ (-(5 / 8 : ℝ)) *
                      (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormH2 Lz f n k := by linarith only [hsum, hur_r3, huz_r3, huth_r3]
                _ ≤ (7 * C_box * C_l) * ν ^ (-(5 / 8 : ℝ)) *
                      ((K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ)) * ν ^ (-(7 / 32 : ℝ))) * modeNormH2 Lz f n k := by gcongr
                _ = C_r3_u * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 32 : ℝ))) * modeNormH2 Lz f n k := by rw [hCr3u_def]; ring
                _ = C_r3_u * ν ^ (-(27 / 32 : ℝ)) * modeNormH2 Lz f n k := by rw [hnu27]
                _ ≤ C_p1_u * ν ^ (-(27 / 32 : ℝ)) * modeNormH2 Lz f n k := by
                      gcongr; rw [hCp1u_def]; exact (le_max_right _ _).trans (le_max_left _ _)
          exact ⟨hur_le, hu_le, hprod_le, hdzr, hdzz⟩
  have hmode_bounds := hpair s f u hs hfH2 hax hsol
  have hdiag (p : ℤ × ℤ) :
      (if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ≤
        C_p1_prod_mode * ν ^ (-(5 / 4 : ℝ)) * modeNormH2 Lz f p.1 p.2 ^ 2 := by
    split
    · positivity
    · rw [sq]
      exact (hmode_bounds p).2.2.1
  -- Aggregate via Parseval and `tsum_le_mul_tsum`
  have hRes_ur : normL2Pipe Lz (compR_C u) ≤ C_res * ν ^ (-(5 / 8 : ℝ)) * normH2Pipe Lz f := by
    have h1 := norm_le_of_parseval_sq hLz (normL2Pipe_nonneg _ _) (normH2Pipe_nonneg _ _) (by positivity)
      (fun p => radL2Norm_nonneg _) hfH2_sum hpars_r hfH2_p (fun p => (hmode_bounds p).1)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact (le_max_left _ _).trans ((le_max_left _ _).trans hres)) (Real.rpow_nonneg hν0.le _)) (normH2Pipe_nonneg _ _))
  have hRes_u : normL2Pipe Lz u ≤ C_res * ν ^ (-(27 / 32 : ℝ)) * normH2Pipe Lz f := by
    have h1 := norm_le_of_parseval_sq hLz (normL2Pipe_nonneg _ _) (normH2Pipe_nonneg _ _) (by positivity)
      (fun p => modeNormL2_nonneg Lz u p.1 p.2) hfH2_sum hpars_u hfH2_p (fun p => (hmode_bounds p).2.1)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact (le_max_right _ _).trans ((le_max_left _ _).trans hres)) (Real.rpow_nonneg hν0.le _)) (normH2Pipe_nonneg _ _))
  have hRes_prod_sum : Summable (fun p : ℤ × ℤ => if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) := by
    refine Summable.of_nonneg_of_le (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (radL2Norm_nonneg _) (radL2Norm_nonneg _)) hdiag ?_
    exact hfH2_sum.mul_left _
  have hRes_prod : (∑' p : ℤ × ℤ, if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ≤
      C_res * ν ^ (-(5 / 4 : ℝ)) * normH2Pipe Lz f ^ 2 := by
    have h1 := tsum_le_mul_tsum (by positivity) (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (radL2Norm_nonneg _) (radL2Norm_nonneg _)) hfH2_sum hdiag
    have hpiLz : 0 < 2 * Real.pi * Lz := by positivity
    have h2 : ∑' p : ℤ × ℤ, modeNormH2 Lz f p.1 p.2 ^ 2 ≤ (2 * Real.pi * Lz)⁻¹ * normH2Pipe Lz f ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hpiLz, mul_comm]; exact hfH2_p
    calc _ ≤ (C_p1_prod_mode * ν ^ (-(5 / 4 : ℝ))) * ((2 * Real.pi * Lz)⁻¹ * normH2Pipe Lz f ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = C_p1_prod * ν ^ (-(5 / 4 : ℝ)) * normH2Pipe Lz f ^ 2 := by rw [hCp1prod_def]; ring
      _ ≤ C_res * ν ^ (-(5 / 4 : ℝ)) * normH2Pipe Lz f ^ 2 := by
          gcongr; exact (le_max_left _ _).trans ((le_max_right _ _).trans hres)
  have hRes_dz : normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) + normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ≤
      C_res * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f := by
    have hr_dz : normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f := by
      have hpr : normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) ^ 2 =
          (2 * Real.pi * Lz) * ∑' p : ℤ × ℤ, (|axialWave Lz p.2| * radL2Norm (modeHatR Lz u p.1 p.2)) ^ 2 := by
        rw [hpars_dzr]; congr 1; congr 1; ext p; rw [mul_pow, sq_abs]
      exact norm_le_of_parseval_sq hLz (normL2Pipe_nonneg _ _) (normH2Pipe_nonneg _ _) (by positivity)
        (fun p => mul_nonneg (abs_nonneg _) (radL2Norm_nonneg _)) hfH2_sum hpr hfH2_p (fun p => (hmode_bounds p).2.2.2.1)
    have hz_dz : normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ≤ (C_p1_dz / 2) * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f := by
      have hpz : normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ^ 2 =
          (2 * Real.pi * Lz) * ∑' p : ℤ × ℤ, (|axialWave Lz p.2| * radL2Norm (modeHatZ Lz u p.1 p.2)) ^ 2 := by
        rw [hpars_dzz]; congr 1; congr 1; ext p; rw [mul_pow, sq_abs]
      exact norm_le_of_parseval_sq hLz (normL2Pipe_nonneg _ _) (normH2Pipe_nonneg _ _) (by positivity)
        (fun p => mul_nonneg (abs_nonneg _) (radL2Norm_nonneg _)) hfH2_sum hpz hfH2_p (fun p => (hmode_bounds p).2.2.2.2)
    have hC : C_p1_dz ≤ C_res := by exact (le_max_right _ _).trans ((le_max_right _ _).trans hres)
    calc normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) + normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u))
        ≤ C_p1_dz * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f := by linarith only [hr_dz, hz_dz]
      _ ≤ C_res * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hν0.le _)) (normH2Pipe_nonneg _ _)
  refine ⟨hRes_ur, hRes_u, hRes_prod_sum, hRes_prod, hRes_dz, ?_⟩
  intro t g v ht hg hgax hv n k
  have hm : C_p1_prod_mode ≤ 2 * Real.pi * Lz * C_res := by
    have hp : C_p1_prod ≤ C_res := (le_max_left _ _).trans ((le_max_right _ _).trans hres)
    rw [hCp1prod_def, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm] at hp
    exact hp
  refine (hpair t g v ht hg hgax hv (n, k)).2.2.1.trans ?_
  have hf0 : 0 ≤ modeNormH2 Lz f n k := Real.sqrt_nonneg _
  have hg0 : 0 ≤ modeNormH2 Lz g n k := Real.sqrt_nonneg _
  change C_p1_prod_mode * _ * (modeNormH2 Lz f n k * modeNormH2 Lz g n k) ≤ _
  rw [← mul_assoc, ← mul_assoc (2 * Real.pi * Lz)]
  gcongr

set_option maxHeartbeats 650000 in
private lemma l2_resolvent_estimate
    (hCWZ : CWZ2023Inputs) (Lz : ℝ) (hLz : 0 < Lz) (hPDE : LinearInputs Lz hLz)
    {C_l C_box C_axi c_mu : ℝ}
    (hCl_def : C_l = max (1 : ℝ) ((2 * Real.pi / Lz) ^ (-(1 : ℝ))))
    (hCbox_def : C_box = (4 * hPDE.C_pde) * (hCWZ.C_cwz * C_l +
      (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * C_l)))
    (hCaxi_def : C_axi = 2 * hPDE.C_pde * (hCWZ.C_cwz * C_l +
      4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l))
    (hcmu_def : c_mu = cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)))
    (hCbox_ge1 : 1 ≤ C_box) (hCaxi_ge1 : 1 ≤ C_axi) :
    ∃ bound : ℝ, ∀ C_res : ℝ, bound ≤ C_res →
      ∀ ν : ℝ, 0 < ν → ν ≤ nu0Of hCWZ Lz →
        let μ := cStarOf hCWZ * (ν / Lz) ^ (1 / 2 : ℝ)
        ∀ (s : ℂ) (g : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
      ∀ u : Space3 → Space3C, IsResolventSol Lz ν s g u →
        normL2Pipe Lz (compR_C u) + normL2Pipe Lz (compZ_C u) ≤ C_res * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
        normL2Pipe Lz u ≤ C_res * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g := by
  have hnu0_info := nu0Of_pos_and_lt_one hCWZ hLz hPDE
  have hCl_ge1 : 1 ≤ C_l := by rw [hCl_def]; exact le_max_left _ _
  have hCl_pos : 0 < C_l := lt_of_lt_of_le one_pos hCl_ge1
  have hlmin : 0 < 2 * Real.pi / Lz := div_pos (mul_pos two_pos Real.pi_pos) hLz
  have hCbox_pos : 0 < C_box := lt_of_lt_of_le one_pos hCbox_ge1
  have hCaxi_pos : 0 < C_axi := lt_of_lt_of_le one_pos hCaxi_ge1
  have hc_mu_pos : 0 < c_mu := by rw [hcmu_def]; exact mul_pos (cStarOf_pos hCWZ) (Real.rpow_pos_of_pos hLz _)
  obtain ⟨K_r3, hKr3_def⟩ : ∃ x : ℝ, x = (2 * c_mu) ^ (1 / 2 : ℝ) + 1 := ⟨_, rfl⟩
  have hKr3_pos : 0 < K_r3 := by rw [hKr3_def]; positivity
  have hCpde_pos : 0 < hPDE.C_pde := lt_of_lt_of_le one_pos hPDE.hC_pde
  obtain ⟨C_g1, hCg1_def⟩ : ∃ x : ℝ, x = hPDE.C_pde * (1 + C_l) := ⟨_, rfl⟩
  have hCg1_pos : 0 < C_g1 := by rw [hCg1_def]; positivity
  obtain ⟨C_p2_rz, hCp2rz_def⟩ : ∃ x : ℝ, x = 2 * (1 + max (16 * C_box * C_g1) (3 * C_l * C_axi * hPDE.C_pde)) := ⟨_, rfl⟩
  have hCp2rz_ge2 : 2 ≤ C_p2_rz := by
    rw [hCp2rz_def]
    have hnn : 0 ≤ max (16 * C_box * C_g1) (3 * C_l * C_axi * hPDE.C_pde) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  have hCp2rz_pos : 0 < C_p2_rz := by linarith
  obtain ⟨C_p2_r3, hCp2r3_def⟩ : ∃ x : ℝ, x = 1 + 6 * C_box * C_g1 * K_r3 * (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨C_p2_r2, hCp2r2_def⟩ : ∃ x : ℝ, x = ((8 * (C_p2_rz ^ 2) + 2 / c_mu) / c_mu) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hCp2r2_nn : 0 ≤ C_p2_r2 := by rw [hCp2r2_def]; positivity
  obtain ⟨C_p2_u, hCp2u_def⟩ : ∃ x : ℝ, x = max (max C_p2_r2 (C_p2_rz + C_p2_r3)) (C_p2_rz + hCWZ.C_cwz * C_l + 1) := ⟨_, rfl⟩
  have hCp2u_pos : 0 < C_p2_u := by
    rw [hCp2u_def]
    have hb : 0 ≤ hCWZ.C_cwz * C_l := mul_nonneg (by linarith [hCWZ.hC]) hCl_pos.le
    exact lt_of_lt_of_le (by linarith : (0 : ℝ) < C_p2_rz + hCWZ.C_cwz * C_l + 1) (le_max_right _ _)
  refine ⟨max C_p2_rz C_p2_u, ?_⟩
  intro C_res hres ν hν0 hν_le
  have hν1 : ν ≤ 1 := (hν_le.trans_lt hnu0_info.2).le
  intro μ
  have hμ_formula : μ = c_mu * ν ^ (1 / 2 : ℝ) := by
    rw [hcmu_def]; dsimp only [μ]
    rw [Real.div_rpow hν0.le hLz.le, div_eq_mul_inv, ← Real.rpow_neg hLz.le]; ring
  have hμ_pos : 0 < μ := by rw [hμ_formula]; exact mul_pos hc_mu_pos (Real.rpow_pos_of_pos hν0 _)
  have hμ_le_half : μ ≤ 1 / 2 := (nu0_properties hCWZ hLz hPDE hν0 hν_le (l := 2 * Real.pi / Lz) (by rw [abs_of_pos hlmin])).2.2.1
  intro s g hs hgH u hsol
  have hF := hPDE.fourier_parseval_and_mode_ode ν s g u hν0 hsol hgH.2
  obtain ⟨hg_ord, _, hgL2_sum, _, hgL2_pars, _, _, _, _, hpars_r, hpars_z, hpars_u, _, _, hu0_k0, hmodes⟩ := hF
  have hmode_p2 : ∀ p : ℤ × ℤ,
      radL2Norm (modeHatR Lz u p.1 p.2) ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g p.1 p.2 ∧
      radL2Norm (modeHatZ Lz u p.1 p.2) ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g p.1 p.2 ∧
      modeNormL2 Lz u p.1 p.2 ≤ C_p2_u * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g p.1 p.2 := by
    rintro ⟨n, k⟩
    have hg2_nn : 0 ≤ modeNormL2 Lz g n k := (hg_ord (n, k)).1
    by_cases hk : k = 0
    · have h0 := hu0_k0 (n, k) hk
      have hm0 : modeNormL2 Lz u n k = 0 := by unfold modeNormL2; rw [h0.1, h0.2.1, h0.2.2]; simp
      rw [h0.1, h0.2.2, hm0]; exact ⟨by positivity, by positivity, by positivity⟩
    · set l := axialWave Lz k
      have hl_ge : 2 * Real.pi / Lz ≤ |l| := axial_wave_abs_ge hLz hk
      have hl_pos : 0 < |l| := lt_of_lt_of_le hlmin hl_ge
      obtain ⟨⟨grad_m, hgrad_nn, hcoerc_m, hen_m⟩, _, _⟩ := hmodes n k hk
      by_cases hreg1 : 4 ≤ ν * modeKappa n l ^ 2
      · -- Regime 1
        have hl_le_κ : |l| ≤ modeKappa n l := by
          unfold modeKappa; rw [← Real.sqrt_sq hl_pos.le, sq_abs]
          exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (max ((|n| : ℝ) - 1) 0)])
        have h2rz : 2 * radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k) ≤ modeNormL2 Lz u n k ^ 2 := by
          have hsq : modeNormL2 Lz u n k ^ 2 = radL2Norm (modeHatR Lz u n k) ^ 2 +
              radL2Norm (modeHatTheta Lz u n k) ^ 2 + radL2Norm (modeHatZ Lz u n k) ^ 2 := by
            unfold modeNormL2; exact Real.sq_sqrt (by positivity)
          nlinarith only [sq_nonneg (radL2Norm (modeHatR Lz u n k) - radL2Norm (modeHatZ Lz u n k)),
            sq_nonneg (radL2Norm (modeHatTheta Lz u n k)), hsq]
        have hen1 : ν * grad_m ^ 2 - μ * modeNormL2 Lz u n k ^ 2 ≤
            modeNormL2 Lz u n k ^ 2 + modeNormL2 Lz g n k * modeNormL2 Lz u n k := by
          have h1 : -μ * modeNormL2 Lz u n k ^ 2 ≤ s.re * modeNormL2 Lz u n k ^ 2 :=
            mul_le_mul_of_nonneg_right hs (sq_nonneg _)
          linarith only [hen_m, h1, h2rz]
        obtain ⟨hu1, _⟩ := thm_3_8_regime1 hν0 hμ_le_half hreg1 (modeNormL2_nonneg Lz u n k) hg2_nn hl_le_κ hcoerc_m hen1
        have h1_33 : (1 : ℝ) ≤ ν ^ (-(33 / 16 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
        have h1_37 : (1 : ℝ) ≤ ν ^ (-(37 / 16 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
        have hCrz : (1 / 2 : ℝ) ≤ C_p2_rz / 2 := by linarith only [hCp2rz_ge2]
        have hCu : (1 / 2 : ℝ) ≤ C_p2_u := by
          rw [hCp2u_def]
          have h1 : (1 / 2 : ℝ) ≤ C_p2_rz + hCWZ.C_cwz * C_l + 1 := by
            have hb : 0 ≤ hCWZ.C_cwz * C_l := mul_nonneg (by linarith only [hCWZ.hC]) hCl_pos.le
            linarith only [hb, hCp2rz_ge2]
          exact h1.trans (le_max_right _ _)
        refine ⟨(radL2Norm_le_modeNormL2_R Lz u n k).trans (hu1.trans (by
            calc (1 / 2 : ℝ) * modeNormL2 Lz g n k = (1 / 2) * 1 * modeNormL2 Lz g n k := by ring
              _ ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by gcongr)),
          (radL2Norm_le_modeNormL2_Z Lz u n k).trans (hu1.trans (by
            calc (1 / 2 : ℝ) * modeNormL2 Lz g n k = (1 / 2) * 1 * modeNormL2 Lz g n k := by ring
              _ ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by gcongr)),
          hu1.trans (by
            calc (1 / 2 : ℝ) * modeNormL2 Lz g n k = (1 / 2) * 1 * modeNormL2 Lz g n k := by ring
              _ ≤ C_p2_u * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k := by gcongr)⟩
      · -- Finite box `ν κ² < 4`
        push Not at hreg1
        obtain ⟨K, hK, hc, hstokes⟩ := hPDE.modal_stokes
        obtain ⟨u1, g1, hsol1, hax1, hg1H2, hpr_r, hpr_z, hpr_th, hg1_H1, hg1_H2⟩ :=
          stokes_correction hLz hstokes hK hc s g u hν0 hμ_pos hμ_le_half hs hgH hsol n k hk
        obtain ⟨hl_box, hn_box, hnl_box⟩ := box_n_l_bounds hν0 hν1 hreg1
        by_cases hn : n = 0
        · subst hn
          obtain ⟨huth_g, _⟩ := axi_mode_bounds hCWZ hLz hPDE hν0 hν_le hs hgH.1.1 hsol hgH.2 hk
          obtain ⟨_, hrz_g1⟩ := (axi_mode_bounds hCWZ hLz hPDE hν0 hν_le hs hg1H2.1.1 hsol1 hax1 hk).2 hg1H2.1
          rw [← hCl_def] at huth_g hrz_g1
          rw [← hCaxi_def] at hrz_g1
          have h1l_le : 1 + |l| ≤ 3 * ν ^ (-(1 / 2 : ℝ)) := by
            have h1 : (1 : ℝ) ≤ ν ^ (-(1 / 2 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
            linarith only [h1, hl_box]
          have hg1_le : modeNormH1 Lz g1 0 k ≤ (3 * hPDE.C_pde) * ν ^ (-(1 : ℝ)) * modeNormL2 Lz g 0 k := by
            have hpow : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) = ν ^ (-(1 : ℝ)) := by
              rw [← Real.rpow_add hν0]; norm_num
            calc modeNormH1 Lz g1 0 k ≤ hPDE.C_pde * ν ^ (-(1 / 2 : ℝ)) * (3 * ν ^ (-(1 / 2 : ℝ))) * modeNormL2 Lz g 0 k :=
                  hg1_H1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1l_le (by positivity)) hg2_nn)
              _ = (3 * hPDE.C_pde) * (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ))) * modeNormL2 Lz g 0 k := by ring
              _ = (3 * hPDE.C_pde) * ν ^ (-(1 : ℝ)) * modeNormL2 Lz g 0 k := by rw [hpow]
          have hrz1_le : radL2Norm (modeHatR Lz u1 0 k) + radL2Norm (modeHatZ Lz u1 0 k) ≤
              (3 * C_l * C_axi * hPDE.C_pde) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
            have hpow : ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(1 : ℝ)) ≤ ν ^ (-(33 / 16 : ℝ)) := by
              rw [← Real.rpow_add hν0]; norm_num; exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
            calc radL2Norm (modeHatR Lz u1 0 k) + radL2Norm (modeHatZ Lz u1 0 k)
                ≤ (C_l * C_axi) * ν ^ (-(5 / 8 : ℝ)) * ((3 * hPDE.C_pde) * ν ^ (-(1 : ℝ)) * modeNormL2 Lz g 0 k) :=
                  hrz_g1.trans (mul_le_mul_of_nonneg_left hg1_le (by positivity))
              _ = (3 * C_l * C_axi * hPDE.C_pde) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(1 : ℝ))) * modeNormL2 Lz g 0 k := by ring
              _ ≤ (3 * C_l * C_axi * hPDE.C_pde) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by gcongr
          have h1_33 : (1 : ℝ) ≤ ν ^ (-(33 / 16 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
          have hCrz : 1 + 3 * C_l * C_axi * hPDE.C_pde ≤ C_p2_rz / 2 := by
            rw [hCp2rz_def]; linarith only [le_max_right (16 * C_box * C_g1) (3 * C_l * C_axi * hPDE.C_pde)]
          have hr_le : radL2Norm (modeHatR Lz u 0 k) ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
            have h1 : radL2Norm (modeHatR Lz u1 0 k) ≤ (3 * C_l * C_axi * hPDE.C_pde) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
              linarith only [hrz1_le, radL2Norm_nonneg (modeHatZ Lz u1 0 k)]
            calc radL2Norm (modeHatR Lz u 0 k) ≤ 1 * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k +
                  (3 * C_l * C_axi * hPDE.C_pde) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
                  have : modeNormL2 Lz g 0 k ≤ 1 * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
                    rw [one_mul]; exact le_mul_of_one_le_left hg2_nn h1_33
                  linarith only [this, h1, hpr_r]
              _ = (1 + 3 * C_l * C_axi * hPDE.C_pde) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by ring
              _ ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by gcongr
          have hz_le : radL2Norm (modeHatZ Lz u 0 k) ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
            have h1 : radL2Norm (modeHatZ Lz u1 0 k) ≤ (3 * C_l * C_axi * hPDE.C_pde) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
              linarith only [hrz1_le, radL2Norm_nonneg (modeHatR Lz u1 0 k)]
            calc radL2Norm (modeHatZ Lz u 0 k) ≤ 1 * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k +
                  (3 * C_l * C_axi * hPDE.C_pde) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
                  have : modeNormL2 Lz g 0 k ≤ 1 * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
                    rw [one_mul]; exact le_mul_of_one_le_left hg2_nn h1_33
                  linarith only [this, h1, hpr_z]
              _ = (1 + 3 * C_l * C_axi * hPDE.C_pde) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by ring
              _ ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by gcongr
          have hu_le : modeNormL2 Lz u 0 k ≤ C_p2_u * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by
            have hsum := modeNormL2_le_sum Lz u 0 k
            have hp1 : ν ^ (-(33 / 16 : ℝ)) ≤ ν ^ (-(37 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
            have hp2 : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(37 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
            have hC : C_p2_rz + hCWZ.C_cwz * C_l ≤ C_p2_u := by rw [hCp2u_def]; exact le_trans (by linarith only []) (le_max_right _ _)
            have hth' : radL2Norm (modeHatTheta Lz u 0 k) ≤ (hCWZ.C_cwz * C_l) * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g 0 k :=
              huth_g.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (mul_nonneg (by linarith only [hCWZ.hC]) hCl_pos.le)) hg2_nn)
            have hr' : radL2Norm (modeHatR Lz u 0 k) ≤ (C_p2_rz / 2) * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g 0 k :=
              hr_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity)) hg2_nn)
            have hz' : radL2Norm (modeHatZ Lz u 0 k) ≤ (C_p2_rz / 2) * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g 0 k :=
              hz_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity)) hg2_nn)
            calc modeNormL2 Lz u 0 k ≤ (C_p2_rz + hCWZ.C_cwz * C_l) * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by linarith only [hsum, hr', hz', hth']
              _ ≤ C_p2_u * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g 0 k := by gcongr
          exact ⟨hr_le, hz_le, hu_le⟩
        · -- Non-axisymmetric `n ≠ 0` on the box
          obtain ⟨hur1, huz1, huth1⟩ := nonaxi_box_mode_bounds hCWZ hLz hPDE hν0 hν_le hs hg1H2 hsol1 hax1 hn hk hreg1
          rw [← hCl_def] at hur1 huz1 huth1
          rw [← hCbox_def] at hur1 huz1 huth1
          have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
          have hl_inv_le : |l|⁻¹ ≤ C_l := by
            rw [hCl_def, ← Real.rpow_neg_one]; exact neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
          have h1_le_Cl_l : 1 ≤ C_l * |l| := by
            have := mul_le_mul_of_nonneg_right hl_inv_le hl_pos.le
            rwa [inv_mul_cancel₀ hl_pos.ne'] at this
          have hg1_le : modeNormH2 Lz g1 n k ≤ C_g1 * ν ^ (-(1 : ℝ)) * |l| * modeNormL2 Lz g n k := by
            have h1l : 1 + |l| ≤ (1 + C_l) * |l| := by linarith only [h1_le_Cl_l]
            calc modeNormH2 Lz g1 n k ≤ hPDE.C_pde * ν ^ (-(1 : ℝ)) * ((1 + C_l) * |l|) * modeNormL2 Lz g n k :=
                  hg1_H2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1l (by positivity)) hg2_nn)
              _ = C_g1 * ν ^ (-(1 : ℝ)) * |l| * modeNormL2 Lz g n k := by rw [hCg1_def]; ring
          have hnu33 : ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 16 : ℝ)) * ν ^ (-(1 : ℝ)) = ν ^ (-(33 / 16 : ℝ)) := by
            rw [← Real.rpow_add hν0, ← Real.rpow_add hν0]; norm_num
          have h1_33 : (1 : ℝ) ≤ ν ^ (-(33 / 16 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
          have hCrz : 1 + 8 * C_box * C_g1 ≤ C_p2_rz / 2 := by
            rw [hCp2rz_def]; linarith only [le_max_left (16 * C_box * C_g1) (3 * C_l * C_axi * hPDE.C_pde), mul_pos hCbox_pos hCg1_pos]
          have hr_le : radL2Norm (modeHatR Lz u n k) ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by
            have hrat : |l| / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hl_sq : |l| ≤ Real.sqrt ((n : ℝ) ^ 2 + l ^ 2) := by
                rw [← Real.sqrt_sq hl_pos.le, sq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (n : ℝ)])
              nlinarith only [hn1, hl_sq, hl_pos]
            have h1 : radL2Norm (modeHatR Lz u1 n k) ≤ (8 * C_box * C_g1) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by
              calc radL2Norm (modeHatR Lz u1 n k)
                  ≤ (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) *
                      (C_g1 * ν ^ (-(1 : ℝ)) * |l| * modeNormL2 Lz g n k) :=
                    hur1.trans (mul_le_mul_of_nonneg_left hg1_le (by positivity))
                _ = (2 * C_box * C_g1) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(1 : ℝ))) *
                      ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * (|l| / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2)))) * modeNormL2 Lz g n k := by ring
                _ ≤ (2 * C_box * C_g1) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(1 : ℝ))) *
                      ((4 * ν ^ (-(7 / 16 : ℝ))) * 1) * modeNormL2 Lz g n k := by gcongr
                _ = (8 * C_box * C_g1) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 16 : ℝ)) * ν ^ (-(1 : ℝ))) * modeNormL2 Lz g n k := by ring
                _ = (8 * C_box * C_g1) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by rw [hnu33]
            calc radL2Norm (modeHatR Lz u n k) ≤ 1 * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k +
                  (8 * C_box * C_g1) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by
                  have : modeNormL2 Lz g n k ≤ 1 * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by
                    rw [one_mul]; exact le_mul_of_one_le_left hg2_nn h1_33
                  linarith only [this, h1, hpr_r]
              _ = (1 + 8 * C_box * C_g1) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by ring
              _ ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by gcongr
          have hz_le : radL2Norm (modeHatZ Lz u n k) ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by
            have h1 : radL2Norm (modeHatZ Lz u1 n k) ≤ (8 * C_box * C_g1) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by
              have hdiv : ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) * |l| = |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) :=
                div_mul_cancel₀ _ hl_pos.ne'
              calc radL2Norm (modeHatZ Lz u1 n k)
                  ≤ (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) *
                      (C_g1 * ν ^ (-(1 : ℝ)) * |l| * modeNormL2 Lz g n k) :=
                    huz1.trans (mul_le_mul_of_nonneg_left hg1_le (by positivity))
                _ = (2 * C_box * C_g1) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(1 : ℝ))) *
                      (((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) * |l|) * modeNormL2 Lz g n k := by ring
                _ = (2 * C_box * C_g1) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(1 : ℝ))) *
                      (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * modeNormL2 Lz g n k := by rw [hdiv]
                _ ≤ (2 * C_box * C_g1) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(1 : ℝ))) *
                      (4 * ν ^ (-(7 / 16 : ℝ))) * modeNormL2 Lz g n k := by gcongr
                _ = (8 * C_box * C_g1) * (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 16 : ℝ)) * ν ^ (-(1 : ℝ))) * modeNormL2 Lz g n k := by ring
                _ = (8 * C_box * C_g1) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by rw [hnu33]
            calc radL2Norm (modeHatZ Lz u n k) ≤ 1 * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k +
                  (8 * C_box * C_g1) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by
                  have : modeNormL2 Lz g n k ≤ 1 * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by
                    rw [one_mul]; exact le_mul_of_one_le_left hg2_nn h1_33
                  linarith only [this, h1, hpr_z]
              _ = (1 + 8 * C_box * C_g1) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by ring
              _ ≤ (C_p2_rz / 2) * ν ^ (-(33 / 16 : ℝ)) * modeNormL2 Lz g n k := by gcongr
          -- Full `modeNormL2 u` via Regime 2 (`2μ ≤ ν κ²`) vs Regime 3 (`ν κ² < 2μ`)
          have hu_le : modeNormL2 Lz u n k ≤ C_p2_u * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k := by
            by_cases hreg2 : 2 * μ ≤ ν * modeKappa n l ^ 2
            · -- Regime 2: energy absorption `(1/4) ν κ² u_m² ≤ 2 û_r û_z + (ν κ²)⁻¹ gL2²`
              have hνκ_pos : 0 < ν * modeKappa n l ^ 2 := lt_of_lt_of_le (by linarith only [hμ_pos]) hreg2
              have hcs : modeNormL2 Lz g n k * modeNormL2 Lz u n k ≤
                  (1 / 4 : ℝ) * (ν * modeKappa n l ^ 2) * modeNormL2 Lz u n k ^ 2 +
                    (ν * modeKappa n l ^ 2)⁻¹ * modeNormL2 Lz g n k ^ 2 := by
                have hsq : 0 ≤ ((1 / 2 : ℝ) * (ν * modeKappa n l ^ 2) ^ (1 / 2 : ℝ) * modeNormL2 Lz u n k -
                    (ν * modeKappa n l ^ 2) ^ (-(1 / 2 : ℝ)) * modeNormL2 Lz g n k) ^ 2 := sq_nonneg _
                have h1 : ((ν * modeKappa n l ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = ν * modeKappa n l ^ 2 := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hνκ_pos.le]; norm_num
                have h2 : ((ν * modeKappa n l ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (ν * modeKappa n l ^ 2)⁻¹ := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hνκ_pos.le,
                    show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num]
                  exact Real.rpow_neg_one _
                have h3 : (ν * modeKappa n l ^ 2) ^ (1 / 2 : ℝ) * (ν * modeKappa n l ^ 2) ^ (-(1 / 2 : ℝ)) = 1 := by
                  rw [← Real.rpow_add hνκ_pos]; norm_num
                have hexp : ((1 / 2 : ℝ) * (ν * modeKappa n l ^ 2) ^ (1 / 2 : ℝ) * modeNormL2 Lz u n k -
                    (ν * modeKappa n l ^ 2) ^ (-(1 / 2 : ℝ)) * modeNormL2 Lz g n k) ^ 2 =
                    (1 / 4 : ℝ) * ((ν * modeKappa n l ^ 2) ^ (1 / 2 : ℝ)) ^ 2 * modeNormL2 Lz u n k ^ 2 -
                    ((ν * modeKappa n l ^ 2) ^ (1 / 2 : ℝ) * (ν * modeKappa n l ^ 2) ^ (-(1 / 2 : ℝ))) *
                      (modeNormL2 Lz g n k * modeNormL2 Lz u n k) +
                    ((ν * modeKappa n l ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 * modeNormL2 Lz g n k ^ 2 := by ring
                rw [h1, h2, h3] at hexp
                linarith only [hsq, hexp]
              have hen2 : (1 / 4 : ℝ) * (ν * modeKappa n l ^ 2) * modeNormL2 Lz u n k ^ 2 ≤
                  2 * (radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k)) +
                    (ν * modeKappa n l ^ 2)⁻¹ * modeNormL2 Lz g n k ^ 2 := by
                have h1 : -μ * modeNormL2 Lz u n k ^ 2 ≤ s.re * modeNormL2 Lz u n k ^ 2 :=
                  mul_le_mul_of_nonneg_right hs (sq_nonneg _)
                have h2 := mul_le_mul_of_nonneg_left hcoerc_m hν0.le
                have h3 : μ * modeNormL2 Lz u n k ^ 2 ≤ (1 / 2 : ℝ) * (ν * modeKappa n l ^ 2) * modeNormL2 Lz u n k ^ 2 := by
                  nlinarith only [hreg2, sq_nonneg (modeNormL2 Lz u n k)]
                linarith only [hen_m, h1, h2, h3, hcs]
              have hrz_sq : radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k) ≤
                  C_p2_rz ^ 2 * ν ^ (-(33 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2 := by
                have hmul := mul_le_mul hr_le hz_le (radL2Norm_nonneg _) (by positivity)
                have hp : ν ^ (-(33 / 16 : ℝ)) * ν ^ (-(33 / 16 : ℝ)) = ν ^ (-(33 / 8 : ℝ)) := by
                  rw [← Real.rpow_add hν0]; norm_num
                have hC : (C_p2_rz / 2) * (C_p2_rz / 2) ≤ C_p2_rz ^ 2 := by nlinarith only [sq_nonneg C_p2_rz]
                calc radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k)
                    ≤ ((C_p2_rz / 2) * (C_p2_rz / 2)) * (ν ^ (-(33 / 16 : ℝ)) * ν ^ (-(33 / 16 : ℝ))) * modeNormL2 Lz g n k ^ 2 :=
                      hmul.trans_eq (by ring)
                  _ = ((C_p2_rz / 2) * (C_p2_rz / 2)) * ν ^ (-(33 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2 := by rw [hp]
                  _ ≤ C_p2_rz ^ 2 * ν ^ (-(33 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2 := by gcongr
              have hinv_le : (ν * modeKappa n l ^ 2)⁻¹ ≤ (2 * c_mu)⁻¹ * ν ^ (-(33 / 8 : ℝ)) := by
                have h1 : 2 * c_mu * ν ^ (1 / 2 : ℝ) ≤ ν * modeKappa n l ^ 2 := by rw [mul_assoc, ← hμ_formula]; exact hreg2
                have h3 : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(33 / 8 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
                calc (ν * modeKappa n l ^ 2)⁻¹ ≤ (2 * c_mu * ν ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) h1
                  _ = (2 * c_mu)⁻¹ * ν ^ (-(1 / 2 : ℝ)) := by rw [mul_inv, ← Real.rpow_neg hν0.le]
                  _ ≤ (2 * c_mu)⁻¹ * ν ^ (-(33 / 8 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
              have hrhs : (1 / 4 : ℝ) * (2 * c_mu * ν ^ (1 / 2 : ℝ)) * modeNormL2 Lz u n k ^ 2 ≤
                  (2 * C_p2_rz ^ 2 + (2 * c_mu)⁻¹) * ν ^ (-(33 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2 := by
                have h1 : (1 / 4 : ℝ) * (2 * c_mu * ν ^ (1 / 2 : ℝ)) * modeNormL2 Lz u n k ^ 2 ≤
                    (1 / 4 : ℝ) * (ν * modeKappa n l ^ 2) * modeNormL2 Lz u n k ^ 2 := by
                  have hreg2' : 2 * c_mu * ν ^ (1 / 2 : ℝ) ≤ ν * modeKappa n l ^ 2 := by rw [mul_assoc, ← hμ_formula]; exact hreg2
                  nlinarith only [hreg2', sq_nonneg (modeNormL2 Lz u n k)]
                have h2 : (ν * modeKappa n l ^ 2)⁻¹ * modeNormL2 Lz g n k ^ 2 ≤
                    (2 * c_mu)⁻¹ * ν ^ (-(33 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2 :=
                  mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
                linarith only [hen2, h1, h2, hrz_sq]
              have hsq_u : modeNormL2 Lz u n k ^ 2 ≤ (C_p2_r2 * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k) ^ 2 := by
                have hrhs_eq : (C_p2_r2 * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k) ^ 2 =
                    ((8 * C_p2_rz ^ 2 + 2 / c_mu) / c_mu) * ν ^ (-(37 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2 := by
                  rw [hCp2r2_def]
                  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((_ : ℝ) ^ (1 / 2 : ℝ)) 2,
                    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (ν ^ (-(37 / 16 : ℝ))) 2,
                    ← Real.rpow_mul hν0.le]
                  norm_num
                rw [hrhs_eq]
                have hdiv : modeNormL2 Lz u n k ^ 2 ≤
                    ((2 * C_p2_rz ^ 2 + (2 * c_mu)⁻¹) * ν ^ (-(33 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2) /
                      ((1 / 2 : ℝ) * c_mu * ν ^ (1 / 2 : ℝ)) := by
                  rw [le_div_iff₀ (by positivity)]; linarith only [hrhs]
                refine hdiv.trans ?_
                have hpow : ν ^ (-(33 / 8 : ℝ)) / ν ^ (1 / 2 : ℝ) = ν ^ (-(37 / 8 : ℝ)) := by
                  rw [← Real.rpow_sub hν0]; norm_num
                have hcoeff : (2 * C_p2_rz ^ 2 + (2 * c_mu)⁻¹) / ((1 / 2 : ℝ) * c_mu) ≤ (8 * C_p2_rz ^ 2 + 2 / c_mu) / c_mu := by
                  rw [div_le_div_iff₀ (by positivity) hc_mu_pos]
                  have h1 : (2 * c_mu)⁻¹ * c_mu = 1 / 2 := by
                    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hc_mu_pos.ne', mul_one, one_div]
                  have h2 : (2 / c_mu) * ((1 / 2 : ℝ) * c_mu) = 1 := by
                    calc (2 / c_mu) * ((1 / 2 : ℝ) * c_mu) = c_mu⁻¹ * c_mu := by rw [div_eq_mul_inv]; ring
                      _ = 1 := inv_mul_cancel₀ hc_mu_pos.ne'
                  have h3 : (2 * C_p2_rz ^ 2 + (2 * c_mu)⁻¹) * c_mu = 2 * C_p2_rz ^ 2 * c_mu + (2 * c_mu)⁻¹ * c_mu := by ring
                  have h4 : (8 * C_p2_rz ^ 2 + 2 / c_mu) * ((1 / 2 : ℝ) * c_mu) = 4 * C_p2_rz ^ 2 * c_mu + (2 / c_mu) * ((1 / 2 : ℝ) * c_mu) := by ring
                  rw [h3, h4, h1, h2]
                  nlinarith only [sq_nonneg C_p2_rz, hc_mu_pos]
                calc ((2 * C_p2_rz ^ 2 + (2 * c_mu)⁻¹) * ν ^ (-(33 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2) /
                        ((1 / 2 : ℝ) * c_mu * ν ^ (1 / 2 : ℝ))
                    = ((2 * C_p2_rz ^ 2 + (2 * c_mu)⁻¹) / ((1 / 2 : ℝ) * c_mu)) *
                        (ν ^ (-(33 / 8 : ℝ)) / ν ^ (1 / 2 : ℝ)) * modeNormL2 Lz g n k ^ 2 := by ring
                  _ = ((2 * C_p2_rz ^ 2 + (2 * c_mu)⁻¹) / ((1 / 2 : ℝ) * c_mu)) *
                        ν ^ (-(37 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2 := by rw [hpow]
                  _ ≤ ((8 * C_p2_rz ^ 2 + 2 / c_mu) / c_mu) * ν ^ (-(37 / 8 : ℝ)) * modeNormL2 Lz g n k ^ 2 :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hν0.le _)) (sq_nonneg _)
              have hlin := (Real.le_sqrt_of_sq_le hsq_u).trans_eq (Real.sqrt_sq (mul_nonneg (mul_nonneg hCp2r2_nn (Real.rpow_nonneg hν0.le _)) hg2_nn))
              exact hlin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (by rw [hCp2u_def]; exact (le_max_left _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hν0.le _)) hg2_nn)
            · -- Regime 3 (`ν κ² < 2μ`): `|l|, |n| ≤ K_r3 ν^{-1/4}`
              push Not at hreg2
              have hκ_hi : modeKappa n l ≤ (2 * c_mu) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 4 : ℝ)) := by
                have hsq : modeKappa n l ^ 2 ≤ ((2 * c_mu) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 4 : ℝ))) ^ 2 := by
                  have hp1 : ((2 * c_mu) ^ (1 / 2 : ℝ)) ^ 2 = 2 * c_mu := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
                      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
                  have hp2 : (ν ^ (-(1 / 4 : ℝ))) ^ 2 = ν ^ (-(1 / 2 : ℝ)) := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hν0.le,
                      show (-(1 / 4 : ℝ)) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num]
                  rw [mul_pow, hp1, hp2]
                  rw [hμ_formula] at hreg2
                  have hdiv : modeKappa n l ^ 2 ≤ 2 * (c_mu * ν ^ (1 / 2 : ℝ)) / ν := by
                    rw [le_div_iff₀ hν0, mul_comm (modeKappa n l ^ 2) ν]; exact hreg2.le
                  refine hdiv.trans_eq ?_
                  have hnu_id : ν ^ (1 / 2 : ℝ) / ν = ν ^ (-(1 / 2 : ℝ)) := by
                    calc ν ^ (1 / 2 : ℝ) / ν = ν ^ (1 / 2 : ℝ) * ν ^ (-(1 : ℝ)) := by
                          rw [Real.rpow_neg_one, div_eq_mul_inv]
                      _ = ν ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hν0]; norm_num
                  calc 2 * (c_mu * ν ^ (1 / 2 : ℝ)) / ν = 2 * c_mu * (ν ^ (1 / 2 : ℝ) / ν) := by ring
                    _ = 2 * c_mu * ν ^ (-(1 / 2 : ℝ)) := by rw [hnu_id]
                exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
              have hl_r3 : |l| ≤ K_r3 * ν ^ (-(1 / 4 : ℝ)) := by
                have h1 : |l| ≤ modeKappa n l := by
                  unfold modeKappa; rw [← Real.sqrt_sq hl_pos.le, sq_abs]
                  exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (max ((|n| : ℝ) - 1) 0)])
                have h2 : (2 * c_mu) ^ (1 / 2 : ℝ) ≤ K_r3 := by rw [hKr3_def]; linarith only []
                exact h1.trans (hκ_hi.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hν0.le _)))
              have hn_r3 : |(n : ℝ)| ≤ K_r3 * ν ^ (-(1 / 4 : ℝ)) := by
                have h1 : (|(n : ℝ)| - 1) ≤ modeKappa n l := by
                  have hcast : (|n| : ℝ) = |(n : ℝ)| := by exact_mod_cast rfl
                  have hm : |(n : ℝ)| - 1 ≤ max ((|n| : ℝ) - 1) 0 := by rw [← hcast]; exact le_max_left _ _
                  have hm2 : max ((|n| : ℝ) - 1) 0 ≤ modeKappa n l := by
                    unfold modeKappa
                    exact (Real.sqrt_sq (le_max_right ((|n| : ℝ) - 1) 0)).symm.le.trans
                      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg l)))
                  exact hm.trans hm2
                have h1_le : (1 : ℝ) ≤ ν ^ (-(1 / 4 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
                have hdist : K_r3 * ν ^ (-(1 / 4 : ℝ)) = (2 * c_mu) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 4 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) := by
                  rw [hKr3_def]; ring
                linarith only [h1, hκ_hi, h1_le, hdist]
              have hnl_r3 : |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) ≤
                  (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ)) * ν ^ (-(7 / 32 : ℝ)) := by
                have ha := Real.rpow_le_rpow (abs_nonneg _) hn_r3 (by norm_num : (0 : ℝ) ≤ 1 / 4)
                rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hν0.le _), ← Real.rpow_mul hν0.le] at ha
                norm_num at ha
                have hb := Real.rpow_le_rpow (abs_nonneg _) hl_r3 (by norm_num : (0 : ℝ) ≤ 7 / 8)
                rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hν0.le _), ← Real.rpow_mul hν0.le] at hb
                norm_num at hb
                have hnu_le : ν ^ (-(1 / 16 : ℝ)) ≤ ν ^ (-(7 / 32 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
                have ha' : |(n : ℝ)| ^ (1 / 4 : ℝ) ≤ K_r3 ^ (1 / 4 : ℝ) * ν ^ (-(7 / 32 : ℝ)) :=
                  ha.trans (mul_le_mul_of_nonneg_left hnu_le (by positivity))
                linarith only [ha', hb]
              have hnu67 : ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 32 : ℝ)) * ν ^ (-(1 : ℝ)) * ν ^ (-(1 / 4 : ℝ)) ≤
                  ν ^ (-(37 / 16 : ℝ)) := by
                rw [← Real.rpow_add hν0, ← Real.rpow_add hν0, ← Real.rpow_add hν0]; norm_num
                exact rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
              have hth1_le : radL2Norm (modeHatTheta Lz u1 n k) ≤
                  (3 * C_box * C_g1 * K_r3 * (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ))) *
                    ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k := by
                have hdiv_n : (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |(n : ℝ)| ≤
                    |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) :=
                  div_le_self (by positivity) hn1
                calc radL2Norm (modeHatTheta Lz u1 n k)
                    ≤ (3 * C_box) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) *
                        (C_g1 * ν ^ (-(1 : ℝ)) * |l| * modeNormL2 Lz g n k) :=
                      huth1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdiv_n (by positivity)) hg1_le (Real.sqrt_nonneg _) (by positivity))
                  _ ≤ (3 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ)) * ν ^ (-(7 / 32 : ℝ))) *
                        (C_g1 * ν ^ (-(1 : ℝ)) * (K_r3 * ν ^ (-(1 / 4 : ℝ))) * modeNormL2 Lz g n k) := by gcongr
                  _ = (3 * C_box * C_g1 * K_r3 * (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ))) *
                        (ν ^ (-(5 / 8 : ℝ)) * ν ^ (-(7 / 32 : ℝ)) * ν ^ (-(1 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * modeNormL2 Lz g n k := by ring
                  _ ≤ (3 * C_box * C_g1 * K_r3 * (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ))) *
                        ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k := by gcongr
              have h1_37 : (1 : ℝ) ≤ ν ^ (-(37 / 16 : ℝ)) := rpow_one_le_of_nonpos hν0 hν1 (by norm_num)
              have hp33 : ν ^ (-(33 / 16 : ℝ)) ≤ ν ^ (-(37 / 16 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
              have hsum := modeNormL2_le_sum Lz u n k
              have hr' : radL2Norm (modeHatR Lz u n k) ≤ (C_p2_rz / 2) * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k :=
                hr_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp33 (by positivity)) hg2_nn)
              have hz' : radL2Norm (modeHatZ Lz u n k) ≤ (C_p2_rz / 2) * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k :=
                hz_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp33 (by positivity)) hg2_nn)
              have hth_u : radL2Norm (modeHatTheta Lz u n k) ≤ C_p2_r3 * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k := by
                have h1 : modeNormL2 Lz g n k ≤ 1 * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k := by
                  rw [one_mul]; exact le_mul_of_one_le_left hg2_nn h1_37
                have h2 : 3 * C_box * C_g1 * K_r3 * (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ)) ≤
                    6 * C_box * C_g1 * K_r3 * (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ)) := by
                  have : 0 ≤ C_box * C_g1 * K_r3 * (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ)) := by positivity
                  linarith only [this]
                have hth_comb : radL2Norm (modeHatTheta Lz u n k) ≤
                    (1 + 6 * C_box * C_g1 * K_r3 * (K_r3 ^ (1 / 4 : ℝ) + K_r3 ^ (7 / 8 : ℝ))) *
                      ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k := by
                  have hnu_nn : 0 ≤ ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k := mul_nonneg (Real.rpow_nonneg hν0.le _) hg2_nn
                  have h3 := mul_le_mul_of_nonneg_right h2 hnu_nn
                  linarith only [hpr_th, h1, hth1_le, h3]
                rw [hCp2r3_def]; exact hth_comb
              -- Combine `hr' + hz' + hth_u ≤ (C_p2_rz + C_p2_r3) * ...` — note we'll set `C_p2_u` above to dominate `C_p2_rz + C_p2_r3`!
              have hC_comb : C_p2_rz + C_p2_r3 ≤ C_p2_u := by rw [hCp2u_def]; exact (le_max_right _ _).trans (le_max_left _ _)
              calc modeNormL2 Lz u n k ≤ (C_p2_rz + C_p2_r3) * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k := by linarith only [hsum, hr', hz', hth_u]
                _ ≤ C_p2_u * ν ^ (-(37 / 16 : ℝ)) * modeNormL2 Lz g n k :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_comb (Real.rpow_nonneg hν0.le _)) hg2_nn
          exact ⟨hr_le, hz_le, hu_le⟩
  have hrz_tot : normL2Pipe Lz (compR_C u) + normL2Pipe Lz (compZ_C u) ≤ C_res * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g := by
    have hr := norm_le_of_parseval_sq hLz (normL2Pipe_nonneg _ _) (normL2Pipe_nonneg _ _) (by positivity)
      (fun p => radL2Norm_nonneg _) hgL2_sum hpars_r hgL2_pars (fun p => (hmode_p2 p).1)
    have hz := norm_le_of_parseval_sq hLz (normL2Pipe_nonneg _ _) (normL2Pipe_nonneg _ _) (by positivity)
      (fun p => radL2Norm_nonneg _) hgL2_sum hpars_z hgL2_pars (fun p => (hmode_p2 p).2.1)
    have hC : C_p2_rz ≤ C_res := by exact (le_max_left _ _).trans hres
    calc normL2Pipe Lz (compR_C u) + normL2Pipe Lz (compZ_C u)
        ≤ C_p2_rz * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g := by linarith only [hr, hz]
      _ ≤ C_res * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hν0.le _)) (normL2Pipe_nonneg _ _)
  have hu_tot : normL2Pipe Lz u ≤ C_res * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g := by
    have hu' := norm_le_of_parseval_sq hLz (normL2Pipe_nonneg _ _) (normL2Pipe_nonneg _ _) (by positivity)
      (fun p => modeNormL2_nonneg Lz u p.1 p.2) hgL2_sum hpars_u hgL2_pars (fun p => (hmode_p2 p).2.2)
    exact hu'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact (le_max_right _ _).trans hres) (Real.rpow_nonneg hν0.le _)) (normL2Pipe_nonneg _ _))
  exact ⟨hrz_tot, hu_tot⟩

theorem theorem_1_1_at_cStar (hCWZ : CWZ2023Inputs) (Lz : ℝ) (hLz : 0 < Lz)
    (hPDE : LinearInputs Lz hLz) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ nu0Of hCWZ Lz →
        let μ := cStarOf hCWZ * (ν / Lz) ^ (1 / 2 : ℝ)
        (∀ (s : ℂ) (f : Space3 → Space3C), -μ ≤ s.re → InH2Pipe Lz f →
          (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
          (∃ u : Space3 → Space3C, IsResolventSol Lz ν s f u ∧
            ∀ u' : Space3 → Space3C, IsResolventSol Lz ν s f u' → ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
          ∀ u : Space3 → Space3C, IsResolventSol Lz ν s f u →
            normL2Pipe Lz (compR_C u) ≤ C * ν ^ (-(5 / 8 : ℝ)) * normH2Pipe Lz f ∧
            normL2Pipe Lz u ≤ C * ν ^ (-(27 / 32 : ℝ)) * normH2Pipe Lz f ∧
            Summable (fun p : ℤ × ℤ => if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ∧
            (∑' p : ℤ × ℤ, if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ≤
              C * ν ^ (-(5 / 4 : ℝ)) * normH2Pipe Lz f ^ 2 ∧
            normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) + normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ≤
              C * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f ∧
            CrossModeBound Lz ν μ (C * ν ^ (-(5 / 4 : ℝ))) f u) ∧
        (∀ (s : ℂ) (g : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
          (∃ u : Space3 → Space3C, IsResolventSol Lz ν s g u ∧
            ∀ u' : Space3 → Space3C, IsResolventSol Lz ν s g u' → ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
          ∀ u : Space3 → Space3C, IsResolventSol Lz ν s g u →
            normL2Pipe Lz (compR_C u) + normL2Pipe Lz (compZ_C u) ≤ C * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
            normL2Pipe Lz u ≤ C * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g) ∧
        (∀ (u_in : Space3 → Space3C), InHPipeC Lz u_in →
          ∃ u : ℝ → Space3 → Space3C, IsSemigroupSol Lz ν u_in u ∧
            ∀ t : ℝ, 0 ≤ t → normL2Pipe Lz (u t) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normL2Pipe Lz u_in) := by
  have hnu0_info := nu0Of_pos_and_lt_one hCWZ hLz hPDE
  obtain ⟨C_l, hCl_def⟩ : ∃ x : ℝ, x = max (1 : ℝ) ((2 * Real.pi / Lz) ^ (-(1 : ℝ))) := ⟨_, rfl⟩
  have hCl_ge1 : 1 ≤ C_l := by rw [hCl_def]; exact le_max_left _ _
  have hCl_pos : 0 < C_l := lt_of_lt_of_le one_pos hCl_ge1
  have hlmin : 0 < 2 * Real.pi / Lz := div_pos (mul_pos two_pos Real.pi_pos) hLz
  obtain ⟨C_box, hCbox_def⟩ : ∃ x : ℝ, x = (4 * hPDE.C_pde) * (hCWZ.C_cwz * C_l +
    (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * C_l)) := ⟨_, rfl⟩
  have hCbox_ge1 : 1 ≤ C_box := by
    rw [hCbox_def]
    have h1 : 1 ≤ hPDE.C_pde := hPDE.hC_pde
    have h2 : 1 ≤ hCWZ.C_cwz := hCWZ.hC
    have h3 : 0 ≤ (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * C_l) := by
      have : 0 ≤ hCWZ.C_cwz := by linarith
      positivity
    nlinarith [mul_le_mul h2 hCl_ge1 zero_le_one (by linarith)]
  have hCbox_pos : 0 < C_box := lt_of_lt_of_le one_pos hCbox_ge1
  obtain ⟨C_axi, hCaxi_def⟩ : ∃ x : ℝ, x = 2 * hPDE.C_pde * (hCWZ.C_cwz * C_l +
    4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l) := ⟨_, rfl⟩
  have hCaxi_ge1 : 1 ≤ C_axi := by
    rw [hCaxi_def]
    have h1 : 1 ≤ hPDE.C_pde := hPDE.hC_pde
    have h2 : 1 ≤ hCWZ.C_cwz := hCWZ.hC
    have h3 : 0 ≤ 4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l := by
      have : 0 ≤ hCWZ.C_cwz := by linarith
      have : 0 ≤ max (1 : ℝ) hCWZ.c8⁻¹ := le_trans zero_le_one (le_max_left _ _)
      positivity
    nlinarith [mul_le_mul h2 hCl_ge1 zero_le_one (by linarith)]
  have hCaxi_pos : 0 < C_axi := lt_of_lt_of_le one_pos hCaxi_ge1
  obtain ⟨c_mu, hcmu_def⟩ : ∃ x : ℝ, x = cStarOf hCWZ * Lz ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hc_mu_pos : 0 < c_mu := by rw [hcmu_def]; exact mul_pos (cStarOf_pos hCWZ) (Real.rpow_pos_of_pos hLz _)
  obtain ⟨B₁, h₁⟩ := h2_resolvent_estimate hCWZ Lz hLz hPDE hCl_def hCbox_def hCaxi_def hcmu_def hCbox_ge1 hCaxi_ge1
  obtain ⟨B₂, h₂⟩ := l2_resolvent_estimate hCWZ Lz hLz hPDE hCl_def hCbox_def hCaxi_def hcmu_def hCbox_ge1 hCaxi_ge1
  let C_res := max 1 (max B₁ B₂)
  have hCres_ge1 : 1 ≤ C_res := le_max_left _ _
  obtain ⟨C_sg, hCsg_def⟩ : ∃ x : ℝ, x = (3 * cutoffConstant * max 1 c_mu * C_res ^ 2) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_tot, hCtot_def⟩ : ∃ x : ℝ, x = max C_res C_sg := ⟨_, rfl⟩
  have hCtot_ge1 : 1 ≤ C_tot := by rw [hCtot_def]; exact hCres_ge1.trans (le_max_left _ _)
  refine ⟨C_tot, hCtot_ge1, ?_⟩
  intro ν hν0 hν_le
  have hν1 : ν ≤ 1 := (hν_le.trans_lt hnu0_info.2).le
  intro μ
  have hμ_formula : μ = c_mu * ν ^ (1 / 2 : ℝ) := by
    rw [hcmu_def]; dsimp only [μ]
    rw [Real.div_rpow hν0.le hLz.le, div_eq_mul_inv, ← Real.rpow_neg hLz.le]; ring
  have hμ_pos : 0 < μ := by rw [hμ_formula]; exact mul_pos hc_mu_pos (Real.rpow_pos_of_pos hν0 _)
  have hμ_le_half : μ ≤ 1 / 2 := (nu0_properties hCWZ hLz hPDE hν0 hν_le (l := 2 * Real.pi / Lz) (by rw [abs_of_pos hlmin])).2.2.1
  -- Spectral margin `m₁(ν) < -2μ`
  have hker2 : ∀ (s : ℂ), -2 * μ ≤ s.re → ∀ (v : Space3 → Space3C), IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0 :=
    fun s hs v hv => lemma_3_4_spectral_margin hCWZ hLz hPDE hν0 hν_le s hs v hv
  have hPart1 := h₁ C_tot (((le_max_left _ _).trans (le_max_right _ _)).trans
    (show C_res ≤ C_tot by rw [hCtot_def]; exact le_max_left _ _)) ν hν0 hν_le
  have hPart2a := h₂ C_res ((le_max_right _ _).trans (le_max_right _ _)) ν hν0 hν_le
  -- Part (ii)(b): Semigroup decay via `orbit_transfer` + `thm_3_9_semigroup_decay_algebra`
  have hPart2b : ∀ (u_in : Space3 → Space3C), InHPipeC Lz u_in →
      ∃ u : ℝ → Space3 → Space3C, IsSemigroupSol Lz ν u_in u ∧
        ∀ t : ℝ, 0 ≤ t → normL2Pipe Lz (u t) ≤ C_sg * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normL2Pipe Lz u_in := by
    intro u_in hu_in
    obtain ⟨u, hsg⟩ := hPDE.orbit_exists ν hν0 u_in hu_in
    refine ⟨u, hsg, ?_⟩
    intro t ht
    have hMrz : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g → IsResolventSol Lz ν s g v →
        normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ (C_res * ν ^ (-(33 / 16 : ℝ))) * normL2Pipe Lz g ∧
        normL2Pipe Lz v ≤ (C_res * ν ^ (-(37 / 16 : ℝ))) * normL2Pipe Lz g :=
      fun s g v hs hg hv => hPart2a s g hs hg v hv
    have hen := orbit_transfer hPDE hν0 hsg hMrz hμ_pos hμ_le_half hu_in t ht
    have hmu_le : μ ≤ max 1 c_mu * ν ^ (1 / 2 : ℝ) := by
      rw [hμ_formula]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hν0.le _)
    rw [hCsg_def]
    exact thm_3_9_semigroup_decay_algebra hν0 hν1 hmu_le hμ_pos.le (normL2Pipe_nonneg _ _)
      (normL2Pipe_nonneg _ _) cutoffConstant_ge_one hCres_ge1 (le_max_left _ _) (by positivity) (by positivity)
      le_rfl le_rfl hen
  -- Assemble all three parts with `C_tot = max C_res C_sg`
  refine ⟨?_, ?_, ?_⟩
  · intro s f hs hfH2 hax
    have hker_s : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0 := hker2 s (by linarith only [hμ_pos, hs])
    refine ⟨solve_unique hPDE hν0 s hker_s f hfH2.1.1 hax, fun u hsol => ?_⟩
    exact hPart1 s f hs hfH2 hax u hsol
  · intro s g hs hgH
    have hker_s : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0 := hker2 s (by linarith only [hμ_pos, hs])
    refine ⟨solve_unique hPDE hν0 s hker_s g hgH.1.1 hgH.2, fun u hsol => ?_⟩
    obtain ⟨h1, h2⟩ := hPart2a s g hs hgH u hsol
    have hle : C_res ≤ C_tot := by rw [hCtot_def]; exact le_max_left _ _
    have hg2_nn : 0 ≤ normL2Pipe Lz g := normL2Pipe_nonneg _ _
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hν0.le _)) hg2_nn),
      h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hν0.le _)) hg2_nn)⟩
  · intro u_in hu_in
    obtain ⟨u, hsg, hdec⟩ := hPart2b u_in hu_in
    have hle : C_sg ≤ C_tot := by rw [hCtot_def]; exact le_max_right _ _
    have hu_nn : 0 ≤ normL2Pipe Lz u_in := normL2Pipe_nonneg _ _
    exact ⟨u, hsg, fun t ht => (hdec t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hν0.le _)) (Real.exp_pos _).le) hu_nn)⟩

theorem theorem_1_1_proof (hCWZ : CWZ2023Inputs) :
    ∃ cStar : ℝ, 0 < cStar ∧
      ∀ (Lz : ℝ) (hLz : 0 < Lz) (_hPDE : LinearInputs Lz hLz),
        ∃ ν0 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            (∀ (s : ℂ) (f : Space3 → Space3C), -μ ≤ s.re → InH2Pipe Lz f →
              (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
              ∃ u : Space3 → Space3C, IsResolventSol Lz ν s f u ∧
                (∀ u' : Space3 → Space3C, IsResolventSol Lz ν s f u' → ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                normL2Pipe Lz (compR_C u) ≤ C * ν ^ (-(5 / 8 : ℝ)) * normH2Pipe Lz f ∧
                normL2Pipe Lz u ≤ C * ν ^ (-(27 / 32 : ℝ)) * normH2Pipe Lz f ∧
                Summable (fun p : ℤ × ℤ => if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ∧
                (∑' p : ℤ × ℤ, if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ≤
                  C * ν ^ (-(5 / 4 : ℝ)) * normH2Pipe Lz f ^ 2 ∧
                normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) + normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ≤
                  C * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f) ∧
            (∀ (s : ℂ) (g : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
              ∃ u : Space3 → Space3C, IsResolventSol Lz ν s g u ∧
                (∀ u' : Space3 → Space3C, IsResolventSol Lz ν s g u' → ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                normL2Pipe Lz (compR_C u) + normL2Pipe Lz (compZ_C u) ≤ C * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
                normL2Pipe Lz u ≤ C * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g) ∧
            (∀ (u_in : Space3 → Space3C), InHPipeC Lz u_in →
              ∃ u : ℝ → Space3 → Space3C, IsSemigroupSol Lz ν u_in u ∧
                ∀ t : ℝ, 0 ≤ t → normL2Pipe Lz (u t) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normL2Pipe Lz u_in) := by
  refine ⟨cStarOf hCWZ, cStarOf_pos hCWZ, fun Lz hLz hPDE => ?_⟩
  obtain ⟨C, hC1, hbody⟩ := theorem_1_1_at_cStar hCWZ Lz hLz hPDE
  have hnu0 := nu0Of_pos_and_lt_one hCWZ hLz hPDE
  refine ⟨nu0Of hCWZ Lz, C, hnu0.1, hnu0.2, by linarith, fun ν hν0 hν_le => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hbody ν hν0 hν_le
  refine ⟨fun s f hs hf hax => ?_, fun s g hs hg => ?_, h3⟩
  · obtain ⟨⟨u, hsol, huniq⟩, hb⟩ := h1 s f hs hf hax
    obtain ⟨b1, b2, b3, b4, b5, _⟩ := hb u hsol
    exact ⟨u, hsol, huniq, b1, b2, b3, b4, b5⟩
  · obtain ⟨⟨u, hsol, huniq⟩, hb⟩ := h2 s g hs hg
    obtain ⟨b1, b2⟩ := hb u hsol
    exact ⟨u, hsol, huniq, b1, b2⟩

end PipePoiseuille
