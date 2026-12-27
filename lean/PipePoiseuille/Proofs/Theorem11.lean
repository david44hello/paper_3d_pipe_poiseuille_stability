-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Section3Bridge
public import PipePoiseuille.Proofs.CoupledBoundary
public import PipePoiseuille.Proofs.DerivedModes
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proof of Theorem 1.1 (`thm:linear`): Uniform Resolvent and Semigroup Decay

Combines Sections 2 and 3 into the conditional proof of Theorem 1.1 under the radial and PDE hypotheses.
1. `lemma_3_4_spectral_margin`: proves `m₁(ν) < -2μ` (including the degenerate `W = 0` swirl case)
   using `CWZ2023Inputs` + `prop_2_5_vel_recovery` + `prop_2_6_vel_recovery_axi`.
2. `nonaxi_box_mode_bounds`: combines Proposition 2.3 local forcing (`lemma_2_2_coeff_bound`),
   Lemma 3.2 (`lemma_3_5_corrector_L2_algebra`), Proposition 3.3 (`prop_3_6_multiplier_uniform`),
   Proposition 2.4 (`prop_2_5_vel_recovery`), and `box_bilinear_decay` on the finite box `ν κ² < 4`.
3. `axi_mode_bounds`: combines `CWZ2023Inputs.prop_7_1_7_2` (Case 1 and Case 2),
   Proposition 3.4 (`prop_3_7_axi_cancellation`), and Proposition 2.5 (`prop_2_6_vel_recovery_axi`).
4. `theorem_1_1_proof`: proves Part (i) via the three-regime split (`thm_3_8_regime1`,
   `thm_3_8_regime2`, low-mode box) and Parseval (`tsum_le_mul_tsum`), and Part (ii) via the
   one-step Stokes parametrix and `thm_3_9_semigroup_decay_algebra`.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set

/-! ## Elementary Helpers: Integrability from Continuity on `[0, 1]` and Spectral Parameter `λ` -/

/-- Derives both axisymmetric wall-derivative bounds (`‖W₂'(1)‖ ≤ ∫ r² ‖Ω₁‖` and
    `‖W₂'(1)‖ ≤ (1/2) ‖Ω₁‖_{L²_r}`) directly from Green's identity with `0 ≤ J(r) ≤ r`
    and `√(∫_0^1 r³ dr) = 1/2`. -/
lemma axi_wall_deriv_bounds {J : ℝ → ℝ} {Om1 W2 : ℝ → ℂ}
    (hJc : ContinuousOn J (Icc 0 1)) (hJb : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ J r ∧ J r ≤ r)
    (hOm : IsRadialStrongZero Om1)
    (heq : deriv W2 1 = ∫ r in Ioo (0 : ℝ) 1, ((r * J r : ℝ) : ℂ) * Om1 r) :
    ‖deriv W2 1‖ ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om1 r‖ ∧
    ‖deriv W2 1‖ ≤ (1 / 2 : ℝ) * radL2Norm Om1 := by
  have hOm_bc : IsRadialBoundedCont Om1 := hOm.toBoundedCont
  have hJ_c : ContinuousOn (fun r : ℝ => (J r : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hJc
  have h1 : ‖deriv W2 1‖ ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om1 r‖ := by
    rw [heq]
    have hnorm : ‖∫ r in Ioo (0 : ℝ) 1, ((r * J r : ℝ) : ℂ) * Om1 r‖ ≤
        ∫ r in Ioo (0 : ℝ) 1, ‖((r * J r : ℝ) : ℂ) * Om1 r‖ :=
      norm_integral_le_integral_norm _
    refine hnorm.trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun r hr => ?_)
    · exact (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul hJc)).mul hOm.1).norm).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact ((continuousOn_id.pow 2).mul hOm.1.norm).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · have hJr := hJb r (Ioo_subset_Icc_self hr)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr.1.le hJr.1)]
      have hrr : r * J r ≤ r ^ 2 := by nlinarith [hr.1, hJr.2]
      exact mul_le_mul_of_nonneg_right hrr (norm_nonneg _)
  have h2 : ‖deriv W2 1‖ ≤ (1 / 2 : ℝ) * radL2Norm Om1 := by
    have hinner : deriv W2 1 = radInner Om1 (fun r => (J r : ℂ)) := by
      rw [heq]; unfold radInner
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      rw [Complex.conj_ofReal]; push_cast; ring
    have hJ_bc : IsRadialBoundedCont (fun r => (J r : ℂ)) := continuousOn_toBoundedCont hJ_c
    have hcs := norm_radInner_le Om1 (fun r => (J r : ℂ))
      hOm_bc.integrableOn_norm_sq_mul_r hJ_bc.integrableOn_norm_sq_mul_r
      (hOm_bc.integrableOn_norm_mul_norm_mul_r hJ_bc)
    rw [← hinner] at hcs
    have hJnorm : radL2Norm (fun r => (J r : ℂ)) ≤ 1 / 2 := by
      unfold radL2Norm
      have hsq : ∫ r in Ioo (0 : ℝ) 1, ‖(J r : ℂ)‖ ^ 2 * r ≤ (1 / 2 : ℝ) ^ 2 := by
        have hmono : ∫ r in Ioo (0 : ℝ) 1, ‖(J r : ℂ)‖ ^ 2 * r ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 3 := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun r hr => ?_
          · exact hJ_bc.integrableOn_norm_sq_mul_r
          · exact (continuousOn_id.pow 3).integrableOn_Icc.mono_set Ioo_subset_Icc_self
          · have hJr := hJb r (Ioo_subset_Icc_self hr)
            rw [Complex.norm_real, Real.norm_of_nonneg hJr.1]
            have hsqJ : J r ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hr.1, hJr.1]) hJr.2
            calc J r ^ 2 * r ≤ r ^ 2 * r := mul_le_mul_of_nonneg_right hsqJ hr.1.le
              _ = r ^ 3 := by ring
        have hint3 : ∫ r in Ioo (0 : ℝ) 1, r ^ 3 = (1 / 4 : ℝ) := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
          norm_num
        linarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    calc ‖deriv W2 1‖ ≤ radL2Norm Om1 * radL2Norm (fun r => (J r : ℂ)) := hcs
      _ ≤ radL2Norm Om1 * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hJnorm (radL2Norm_nonneg _)
      _ = (1 / 2 : ℝ) * radL2Norm Om1 := mul_comm _ _
  exact ⟨h1, h2⟩

lemma axial_wave_abs_ge {Lz : ℝ} (hLz : 0 < Lz) {k : ℤ} (hk : k ≠ 0) :
    2 * Real.pi / Lz ≤ |axialWave Lz k| := by
  unfold axialWave
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / Lz)]
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    exact_mod_cast this
  nlinarith [div_pos (mul_pos two_pos Real.pi_pos) hLz]

lemma axial_lam_im {l : ℝ} (hl : l ≠ 0) (s : ℂ) :
    l * (s / (Complex.I * (l : ℂ)) + 1).im = -s.re := by
  have h1 : (s / (Complex.I * (l : ℂ)) + 1).im = (s / (Complex.I * (l : ℂ))).im := by simp
  rw [h1]
  have hden : Complex.I * (l : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)
  have heq : s / (Complex.I * (l : ℂ)) = -(Complex.I * s) / (l : ℂ) := by
    field_simp [hden, Complex.ofReal_ne_zero.mpr hl]
    rw [Complex.I_sq]; ring
  rw [heq, Complex.div_ofReal_im]
  simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  field_simp [hl]

lemma radL2Norm_congr {φ ψ : ℝ → ℂ} (h : ∀ r ∈ Ioo (0 : ℝ) 1, φ r = ψ r) :
    radL2Norm φ = radL2Norm ψ := by
  unfold radL2Norm
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => by rw [h r hr])

lemma radL2Norm_smul_eq (c : ℂ) (φ : ℝ → ℂ) :
    radL2Norm (fun r => c * φ r) = ‖c‖ * radL2Norm φ := by
  unfold radL2Norm
  have h1 : (∫ r in Ioo (0 : ℝ) 1, ‖c * φ r‖ ^ 2 * r) =
      ‖c‖ ^ 2 * (∫ r in Ioo (0 : ℝ) 1, ‖φ r‖ ^ 2 * r) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext r; rw [norm_mul, mul_pow]; ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

lemma radL2PairNorm_add_le {φ1 ψ1 φ2 ψ2 : ℝ → ℂ}
    (hφ1 : ContinuousOn φ1 (Icc 0 1)) (hφ2 : ContinuousOn φ2 (Icc 0 1))
    (hψ1 : ContinuousOn ψ1 (Icc 0 1)) (hψ2 : ContinuousOn ψ2 (Icc 0 1)) :
    radL2PairNorm (fun r => φ1 r + φ2 r) (fun r => ψ1 r + ψ2 r) ≤
      radL2PairNorm φ1 ψ1 + radL2PairNorm φ2 ψ2 := by
  have ha := radL2Norm_add_le φ1 φ2 (integrableOn_norm_sq_mul_r hφ1) (integrableOn_norm_sq_mul_r hφ2)
    (integrableOn_norm_mul_norm_mul_r hφ1 hφ2) (integrableOn_norm_sq_mul_r (hφ1.add hφ2))
  have hb := radL2Norm_add_le ψ1 ψ2 (integrableOn_norm_sq_mul_r hψ1) (integrableOn_norm_sq_mul_r hψ2)
    (integrableOn_norm_mul_norm_mul_r hψ1 hψ2) (integrableOn_norm_sq_mul_r (hψ1.add hψ2))
  have ha1 := radL2Norm_nonneg φ1; have ha2 := radL2Norm_nonneg φ2
  have hb1 := radL2Norm_nonneg ψ1; have hb2 := radL2Norm_nonneg ψ2
  have hcs : radL2Norm φ1 * radL2Norm φ2 + radL2Norm ψ1 * radL2Norm ψ2 ≤
      radL2PairNorm φ1 ψ1 * radL2PairNorm φ2 ψ2 := by
    have hsq : (radL2Norm φ1 * radL2Norm φ2 + radL2Norm ψ1 * radL2Norm ψ2) ^ 2 ≤
        (radL2PairNorm φ1 ψ1 * radL2PairNorm φ2 ψ2) ^ 2 := by
      unfold radL2PairNorm
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (radL2Norm φ1 * radL2Norm ψ2 - radL2Norm ψ1 * radL2Norm φ2)]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg (radL2PairNorm_nonneg _ _) (radL2PairNorm_nonneg _ _)))
  have hsq_tot : radL2Norm (fun r => φ1 r + φ2 r) ^ 2 + radL2Norm (fun r => ψ1 r + ψ2 r) ^ 2 ≤
      (radL2PairNorm φ1 ψ1 + radL2PairNorm φ2 ψ2) ^ 2 := by
    have hsq1 : radL2Norm (fun r => φ1 r + φ2 r) ^ 2 ≤ (radL2Norm φ1 + radL2Norm φ2) ^ 2 := by
      nlinarith [ha, radL2Norm_nonneg (fun r => φ1 r + φ2 r)]
    have hsq2 : radL2Norm (fun r => ψ1 r + ψ2 r) ^ 2 ≤ (radL2Norm ψ1 + radL2Norm ψ2) ^ 2 := by
      nlinarith [hb, radL2Norm_nonneg (fun r => ψ1 r + ψ2 r)]
    have hp1 : radL2PairNorm φ1 ψ1 ^ 2 = radL2Norm φ1 ^ 2 + radL2Norm ψ1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hp2 : radL2PairNorm φ2 ψ2 ^ 2 = radL2Norm φ2 ^ 2 + radL2Norm ψ2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [hsq1, hsq2, hcs, hp1, hp2]
  unfold radL2PairNorm
  exact (Real.sqrt_le_sqrt hsq_tot).trans_eq (Real.sqrt_sq (add_nonneg (radL2PairNorm_nonneg _ _) (radL2PairNorm_nonneg _ _)))

lemma radL2Norm_sub_le_bc {φ ψ : ℝ → ℂ}
    (hφ : IsRadialBoundedCont φ) (hψ : IsRadialBoundedCont ψ) :
    radL2Norm (fun r => φ r - ψ r) ≤ radL2Norm φ + radL2Norm ψ := by
  have h1 : radL2Norm (fun r => φ r - ψ r) = radL2Norm (fun r => φ r + (-ψ r)) :=
    radL2Norm_congr (fun r _ => sub_eq_add_neg _ _)
  rw [h1]
  have h2 := radL2Norm_add_le φ (fun r => -ψ r) hφ.integrableOn_norm_sq_mul_r
    hψ.neg.integrableOn_norm_sq_mul_r (hφ.integrableOn_norm_mul_norm_mul_r hψ.neg)
    (hφ.add hψ.neg).integrableOn_norm_sq_mul_r
  have hneg : radL2Norm (fun r => -ψ r) = radL2Norm ψ := by
    unfold radL2Norm; simp only [norm_neg]
  rwa [hneg] at h2

lemma radL2PairNorm_smul (c : ℂ) (φ ψ : ℝ → ℂ) :
    radL2PairNorm (fun r => c * φ r) (fun r => c * ψ r) = ‖c‖ * radL2PairNorm φ ψ := by
  unfold radL2PairNorm
  rw [radL2Norm_smul_eq, radL2Norm_smul_eq, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

lemma radL2PairNorm_le_add (φ ψ : ℝ → ℂ) :
    radL2PairNorm φ ψ ≤ radL2Norm φ + radL2Norm ψ := by
  unfold radL2PairNorm
  have h : radL2Norm φ ^ 2 + radL2Norm ψ ^ 2 ≤ (radL2Norm φ + radL2Norm ψ) ^ 2 := by
    nlinarith [radL2Norm_nonneg φ, radL2Norm_nonneg ψ]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (add_nonneg (radL2Norm_nonneg _) (radL2Norm_nonneg _)))

lemma cwzA_ge_l_nu_third (n : ℤ) (l ν : ℝ) (lam : ℂ) :
    (|l / ν|) ^ (1 / 3 : ℝ) ≤ cwzA n l ν lam 1 := by
  unfold cwzA
  simp only [mul_one, div_one]
  have h1 : 0 ≤ ‖(l : ℂ) * (lam - ((1 ^ 2 : ℝ) : ℂ)) / (ν : ℂ)‖ ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have h3 : 0 ≤ |l| := abs_nonneg l
  have h4 : 0 ≤ |(n : ℝ)| := abs_nonneg _
  linarith

lemma cwzA_pos {n : ℤ} {l ν : ℝ} (hl : l ≠ 0) (hν0 : 0 < ν) (lam : ℂ) :
    0 < cwzA n l ν lam 1 := by
  have h1 : 0 < (|l / ν|) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr (div_ne_zero hl hν0.ne')) _
  exact lt_of_lt_of_le h1 (cwzA_ge_l_nu_third n l ν lam)

lemma cwzATilde_pos (l ν : ℝ) (lam : ℂ) : 0 < cwzATilde l ν lam := by
  unfold cwzATilde
  have h1 : 0 ≤ ‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have h2 : 0 ≤ |l / ν| ^ (1 / 3 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have h3 : 0 ≤ |l| := abs_nonneg l
  linarith

/-! ## Helper: Applying `lemma_2_2_coercivity` + `prop_2_5_vel_recovery` from Regularity -/

lemma apply_prop_2_5_of_regular {n : ℤ} (hn : n ≠ 0) {l : ℝ} (hl : l ≠ 0)
    {W W1 U ur uz uth : ℝ → ℂ}
    (hW_s : IsRadialStrongZero W) (hW1_s : IsRadialStrongZero W1) (hU_s : IsRadialStrongZero U)
    (hWr : IsRadialBoundedCont (fun r => W r / (r : ℂ)))
    (hDW : IsRadialBoundedCont (deltaHat n l W))
    (hur : IsRadialBoundedCont ur) (huz : IsRadialBoundedCont uz) (huth : IsRadialBoundedCont uth)
    (hibp : -(radInner W1 W) = sesqA1 n l W W)
    (hk : ∀ r ∈ Ioo (0 : ℝ) 1, ur r = W r / (r : ℂ) ∧
      deltaHat n l W r = W1 r + (delta1Coeff n l r : ℂ) * deriv W r ∧
      2 * Complex.I * (l : ℂ) * uz r = U r - deltaHat n l W r ∧
      Complex.I * (n : ℂ) * uth r = -deriv W r - Complex.I * (l : ℂ) * (r : ℂ) * uz r) :
    radL2Norm ur ≤ (2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * radL2Norm W1 ∧
    radL2Norm uz ≤ (2 / |l|) * radL2PairNorm W1 U ∧
    radL2Norm uth ≤ (3 / |(n : ℝ)|) * radL2PairNorm W1 U := by
  have hW := hW_s.toBoundedCont
  have hdW := continuousOn_toBoundedCont hW_s.2.1
  have hW1 := hW1_s.toBoundedCont
  have hU := hU_s.toBoundedCont
  have hden_cont : ContinuousOn (fun r : ℝ => (n : ℝ) ^ 2 + r ^ 2 * l ^ 2) (Icc 0 1) :=
    continuousOn_const.add ((continuousOn_id.pow 2).mul continuousOn_const)
  have hden_ne : ∀ r ∈ Icc (0 : ℝ) 1, (n : ℝ) ^ 2 + r ^ 2 * l ^ 2 ≠ 0 := fun r _ => by
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
    positivity
  have hcoeff_cont : ContinuousOn (fun r : ℝ => (delta1Coeff n l r : ℂ)) (Icc 0 1) := by
    have hr : ContinuousOn (fun r : ℝ => delta1Coeff n l r) (Icc 0 1) :=
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const).div hden_cont hden_ne
    exact Complex.continuous_ofReal.comp_continuousOn hr
  have hdrift_bc : IsRadialBoundedCont (fun r => (delta1Coeff n l r : ℂ) * deriv W r) :=
    continuousOn_toBoundedCont (hcoeff_cont.mul hW_s.2.1)
  have ht1_bc : IsRadialBoundedCont (fun r => -(((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * deriv W r) := by
    have hr : ContinuousOn (fun r : ℝ => (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) (Icc 0 1) :=
      continuousOn_const.div hden_cont hden_ne
    exact continuousOn_toBoundedCont ((Complex.continuous_ofReal.comp_continuousOn hr).neg.mul hW_s.2.1)
  have ht2_bc : IsRadialBoundedCont (fun r => -((r / 2 : ℝ) : ℂ) * (U r - W1 r)) := by
    have hr : ContinuousOn (fun r : ℝ => r / 2) (Icc 0 1) := continuousOn_id.div_const 2
    exact continuousOn_toBoundedCont ((Complex.continuous_ofReal.comp_continuousOn hr).neg.mul (hU_s.1.sub hW1_s.1))
  have hV1 : InV1Int W :=
    ⟨hdW.integrableOn_norm_sq_mul_r, hWr.integrableOn_norm_sq_mul_r, hW.integrableOn_norm_sq_mul_r⟩
  -- Prove Lemma A.1(2) coercivity directly from Gauss--Green `hibp`!
  have hcoerc : (1 / 2 : ℝ) * normV1 n l W ^ 2 ≤ -(radInner W1 W).re := by
    have h22 := (lemma_2_2_coercivity hn l hV1 hV1
      (hdW.integrableOn_norm_mul_norm_mul_r hdW)
      (hWr.integrableOn_norm_mul_norm_mul_r hWr)
      (hW.integrableOn_norm_mul_norm_mul_r hW)
      (hdrift_bc.integrableOn_norm_mul_norm_mul_r hW)
      hdrift_bc.integrableOn_norm_sq_mul_r
      (hdrift_bc.integrableOn_norm_mul_norm_mul_r hW)).2
    have hre : -(radInner W1 W).re = (sesqA1 n l W W).re := by
      rw [← Complex.neg_re, hibp]
    rwa [hre]
  have hres := prop_2_5_vel_recovery hn hl W W1 U (deriv W) (deltaHat n l W) ur uz uth
    hcoerc hV1 hW1.integrableOn_norm_sq_mul_r hU.integrableOn_norm_sq_mul_r
    (hW1.integrableOn_norm_mul_norm_mul_r hW)
    (fun _ _ => rfl) (fun r hr => (hk r hr).1) (fun r hr => (hk r hr).2.1)
    (fun r hr => (hk r hr).2.2.1) (fun r hr => (hk r hr).2.2.2)
    hDW.integrableOn_norm_sq_mul_r hur.integrableOn_norm_sq_mul_r
    huz.integrableOn_norm_sq_mul_r huth.integrableOn_norm_sq_mul_r
    (hW1.integrableOn_norm_mul_norm_mul_r hdrift_bc) hdrift_bc.integrableOn_norm_sq_mul_r
    (hU.integrableOn_norm_mul_norm_mul_r hDW) (hU.integrableOn_norm_mul_norm_mul_r hW1)
    (ht1_bc.integrableOn_norm_mul_norm_mul_r ht2_bc)
    ht1_bc.integrableOn_norm_sq_mul_r ht2_bc.integrableOn_norm_sq_mul_r
    (hU.sub hW1).integrableOn_norm_sq_mul_r
  exact ⟨hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1⟩

/-! ## Helper: Proposition 2.3 Local Forcing Norm Bound `‖(F₁, F₂)‖ ≤ 4 C_pde ‖f‖_{H²}` -/

lemma prop_2_4_local_forcing_bound {n : ℤ} (hn : n ≠ 0) {l C_pde fH2 : ℝ}
    (_hC : 1 ≤ C_pde) (_hf : 0 ≤ fH2)
    {F1 F2 F2_lap d_r_rf F2_div : ℝ → ℂ}
    (hFlap : IsRadialBoundedCont F2_lap) (hdr : IsRadialBoundedCont d_r_rf)
    (hFdiv : IsRadialBoundedCont F2_div)
    (hF1 : radL2Norm F1 ≤ C_pde * fH2)
    (hF2lap : radL2Norm F2_lap ≤ C_pde * fH2)
    (hF2div : radL2Norm F2_div ≤ C_pde * fH2)
    (hdrrf : |l| * radL2Norm d_r_rf ≤ C_pde * fH2)
    (hF2_eq : ∀ r ∈ Ioo (0 : ℝ) 1, F2 r = F2_lap r - (delta1Coeff n l r : ℂ) * d_r_rf r - F2_div r) :
    radL2PairNorm F1 F2 ≤ 4 * C_pde * fH2 := by
  have hden_cont : ContinuousOn (fun r : ℝ => (n : ℝ) ^ 2 + r ^ 2 * l ^ 2) (Icc 0 1) :=
    continuousOn_const.add ((continuousOn_id.pow 2).mul continuousOn_const)
  have hden_ne : ∀ r ∈ Icc (0 : ℝ) 1, (n : ℝ) ^ 2 + r ^ 2 * l ^ 2 ≠ 0 := fun r _ => by
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
    positivity
  have hcoeff_bc : IsRadialBoundedCont (fun r : ℝ => (delta1Coeff n l r : ℂ)) :=
    continuousOn_toBoundedCont (Complex.continuous_ofReal.comp_continuousOn
      (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).div hden_cont hden_ne))
  have hdrift_bc : IsRadialBoundedCont (fun r => (delta1Coeff n l r : ℂ) * d_r_rf r) :=
    hcoeff_bc.mul hdr
  have hdrift_le : radL2Norm (fun r => (delta1Coeff n l r : ℂ) * d_r_rf r) ≤ |l| * radL2Norm d_r_rf := by
    refine radL2Norm_le_mul_of_pointwise (abs_nonneg l) d_r_rf _ hdr.integrableOn_norm_sq_mul_r
      hdrift_bc.integrableOn_norm_sq_mul_r fun r hr => ?_
    rw [norm_mul, Complex.norm_real]
    have hcb := lemma_2_2_coeff_bound hn l hr.1
    rw [Real.norm_of_nonneg hcb.1]
    exact mul_le_mul_of_nonneg_right hcb.2.2 (norm_nonneg _)
  have hF2_le : radL2Norm F2 ≤ 3 * C_pde * fH2 := by
    rw [radL2Norm_congr hF2_eq]
    have h1 := radL2Norm_sub_le_bc (hFlap.sub hdrift_bc) hFdiv
    have h2 := radL2Norm_sub_le_bc hFlap hdrift_bc
    linarith only [h1, h2, hdrift_le, hF2lap, hF2div, hdrrf]
  have hpair := radL2PairNorm_le_add F1 F2
  linarith [hpair, hF1, hF2_le]

/-! ## Lemma 3.1: Spectral Margin `m₁(ν) < -2μ` -/

theorem lemma_3_4_spectral_margin (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : LinearInputs Lz hLz) {ν : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz)
    (s : ℂ) (hs : -2 * muOf hCWZ Lz ν ≤ s.re) (u : Space3 → Space3C)
    (hsol : IsResolventSol Lz ν s 0 u) :
    ∀ᵐ x ∂pipeMeasure Lz, u x = 0 := by
  have hzero : IsSmoothPeriodicPipe Lz (0 : Space3 → Space3C) :=
    ⟨contDiff_const, fun _ => rfl⟩
  have hax0 : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz 0 x = 0 := by
    filter_upwards with x; unfold axialMeanC; simp
  have hF := hPDE.fourier_parseval_and_mode_ode ν s 0 u hν0 hsol hax0
  obtain ⟨hf_ord, hf_zero, _, _, _, _, _, _, _, _, _, hparseval_u, _, _, hu0_k0, hmodes⟩ := hF
  have hf_all0 : ∀ p : ℤ × ℤ, modeNormH2 Lz 0 p.1 p.2 = 0 := hf_zero (Filter.Eventually.of_forall fun _ => rfl)
  have hmode_u0 : ∀ p : ℤ × ℤ, modeNormL2 Lz u p.1 p.2 = 0 := by
    rintro ⟨n, k⟩
    by_cases hk : k = 0
    · have h0 := hu0_k0 (n, k) hk
      unfold modeNormL2; rw [h0.1, h0.2.1, h0.2.2]; simp
    · have hl_ge := axial_wave_abs_ge hLz hk
      have hl_pos : 0 < |axialWave Lz k| := lt_of_lt_of_le (by positivity) hl_ge
      have hl_ne : axialWave Lz k ≠ 0 := abs_pos.mp hl_pos
      have hnu := nu0_properties hCWZ hLz hPDE hν0 hν hl_ge
      set l := axialWave Lz k
      set lam := s / (Complex.I * (l : ℂ)) + 1
      have hlam_im : l * lam.im ≤ 2 * muOf hCWZ Lz ν := by
        rw [axial_lam_im hl_ne s]; linarith
      have hf2_0 : modeNormH2 Lz 0 n k = 0 := hf_all0 (n, k)
      have hf0_ord := hf_ord (n, k)
      have hfL2_0 : modeNormL2 Lz 0 n k = 0 := by linarith
      have hfH1_0 : modeNormH1 Lz 0 n k = 0 := by linarith
      obtain ⟨_, hnonaxi, haxi⟩ := hmodes n k hk
      by_cases hn : n = 0
      · subst hn
        have hmu78 : l * lam.im ≤ min hCWZ.c7 hCWZ.c8 * (|ν * l|) ^ (1 / 2 : ℝ) := by
          have h1 : min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) ≤
              min hCWZ.c7 hCWZ.c8 := by simp [min_le_iff]
          have h2 : 0 ≤ (|ν * l|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
          have hmu0 : 0 ≤ muOf hCWZ Lz ν := by
            unfold muOf; exact mul_nonneg (cStarOf_pos hCWZ).le (Real.rpow_nonneg (div_nonneg hν0.le hLz.le) _)
          nlinarith [hnu.2.1, h1, h2, hlam_im, hmu0]
        have hν9 : ν < hCWZ.c9 * min |l| 1 := lt_of_lt_of_le hnu.1 <|
          mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (le_min hl_pos.le zero_le_one)
        obtain ⟨f_th, G_th, Om1, hcont, hswirl, hmerid⟩ := haxi rfl hzero
        obtain ⟨hfθ, hGθ, huth0_s, hur0_s, hOm1_s, hurr0_bc⟩ := hcont
        obtain ⟨hmer_coerc, hmer_z, hmer_F1, hmer_F2, hRwall, hRderiv, hphys⟩ := hmerid
        obtain ⟨Om_b, W2_b, hOmb_s, hW2b_s, hBwall, hOwall, hhom⟩ :=
          meridional_boundary hCWZ hl_ne hν0 hν9 hmu78
        obtain ⟨Om_art, W2_art, hOmart_s, hW2art_s, hW2zero, hOmzero, hart, hsplit⟩ :=
          meridional_artificial hOm1_s hur0_s hOmb_s hW2b_s hphys hhom hRwall hRderiv hBwall hOwall
        have h7 := hCWZ.prop_7_1_7_2 l ν lam hl_ne hν0 hν9 hmu78
        -- Swirl `û_θ = 0`
        have huth0 : radL2Norm (modeHatTheta Lz u 0 k) = 0 := by
          have hsw := h7.1 (modeHatTheta Lz u 0 k) f_th huth0_s hfθ hswirl.2.2 hswirl.1
          have hfth0 : radL2Norm f_th = 0 := le_antisymm (hswirl.2.1.trans_eq hfL2_0) (radL2Norm_nonneg _)
          have hpos_coef : 0 < (|ν * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) := by
            have h1 : 0 < (|ν * l|) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hν0.ne' hl_ne)) _
            have h2 : 0 ≤ (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
            linarith
          have hint_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖modeHatTheta Lz u 0 k r‖ :=
            setIntegral_nonneg measurableSet_Ioo (fun r _ => by positivity)
          have hterm2_nn : 0 ≤ ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖modeHatTheta Lz u 0 k r‖ := by
            positivity
          rw [hfth0, mul_zero] at hsw
          have hle0 : ((|ν * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) *
              radL2Norm (modeHatTheta Lz u 0 k) ≤ 0 := by linarith
          exact le_antisymm (nonpos_of_mul_nonpos_right hle0 hpos_coef) (radL2Norm_nonneg _)
        -- Meridional `Om_art = 0`, `deriv W2_art 1 = 0`, `β0 = 0`, `Om1 = 0`, hence `û_r = û_z = 0`
        have hGth0 : radL2Norm G_th = 0 :=
          le_antisymm ((hmer_F2 (Or.inr (Filter.Eventually.of_forall fun _ => rfl))).trans (by rw [hf2_0, mul_zero])) (radL2Norm_nonneg _)
        have hOm_art0 : radL2Norm Om_art = 0 := by
          have hdir := h7.1 Om_art G_th hOmart_s hGθ (fun r hr => (hart r hr).1) hOmzero
          have hpos_coef : 0 < (|ν * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) := by
            have h1 : 0 < (|ν * l|) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hν0.ne' hl_ne)) _
            have h2 : 0 ≤ (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
            linarith
          have hint_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om_art r‖ :=
            setIntegral_nonneg measurableSet_Ioo (fun r _ => by positivity)
          have hterm2_nn : 0 ≤ ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om_art r‖ := by
            positivity
          rw [hGth0, mul_zero] at hdir
          exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hpos_coef) (radL2Norm_nonneg _)
        have hbd_art0 : deriv W2_art 1 = 0 := by
          obtain ⟨J, hJc, hJb, hJ⟩ := h7.2.2
          have hle := (axi_wall_deriv_bounds hJc hJb hOmart_s
            (hJ Om_art W2_art hOmart_s hW2art_s (fun r hr => (hart r hr).2) hW2zero)).2
          rw [hOm_art0, mul_zero] at hle
          exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
        have hbd_b_ne : deriv W2_b 1 ≠ 0 := by
          have hlb := (h7.2.1 Om_b W2_b hOmb_s hW2b_s
            hhom
            hBwall hOwall).1
          have hpos : 0 < hCWZ.C_cwz⁻¹ * (cwzATilde l ν lam)⁻¹ :=
            mul_pos (inv_pos.mpr (by linarith [hCWZ.hC])) (inv_pos.mpr (cwzATilde_pos l ν lam))
          exact norm_pos_iff.mp (lt_of_lt_of_le hpos hlb)
        obtain ⟨β0, hβ0_eq, hOm1_eq⟩ := hsplit
        have hβ0_0 : β0 = 0 := by
          rw [hbd_art0, neg_zero] at hβ0_eq
          exact (mul_eq_zero.mp hβ0_eq).resolve_right hbd_b_ne
        have hOm1_0 : radL2Norm Om1 = 0 := by
          rw [radL2Norm_congr (fun r hr => by rw [hOm1_eq r hr, hβ0_0, zero_mul, add_zero])]
          exact hOm_art0
        have hrec := prop_2_6_vel_recovery_axi hl_ne (modeHatR Lz u 0 k) Om1 (modeHatZ Lz u 0 k)
          ⟨integrableOn_norm_sq_mul_r hur0_s.2.1, hurr0_bc.integrableOn_norm_sq_mul_r,
           integrableOn_norm_sq_mul_r hur0_s.1⟩
          (integrableOn_norm_sq_mul_r hOm1_s.1)
          (integrableOn_norm_mul_norm_mul_r hOm1_s.1 hur0_s.1)
          hmer_coerc hmer_z
        have hur0 : radL2Norm (modeHatR Lz u 0 k) = 0 :=
          le_antisymm (hrec.2.1.trans (by rw [hOm1_0, mul_zero])) (radL2Norm_nonneg _)
        have huz0 : radL2Norm (modeHatZ Lz u 0 k) = 0 :=
          le_antisymm (hrec.2.2.trans (by rw [hOm1_0, mul_zero])) (radL2Norm_nonneg _)
        unfold modeNormL2; rw [hur0, huth0, huz0]; simp
      · -- Non-axisymmetric `n ≠ 0`
        have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have hmul_n : (|ν * l|) ^ (1 / 2 : ℝ) ≤ (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) := by
          apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
          rw [abs_mul, abs_mul, abs_mul, mul_right_comm]
          exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg ν) (abs_nonneg l)) hn1
        have hmu16 : l * lam.im ≤ min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 hCWZ.c6))) *
            (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) := by
          have h1 : min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) ≤
              min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 hCWZ.c6))) := by simp [min_le_iff]
          have h2 : 0 ≤ (|ν * l|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
          have h3 : 0 ≤ min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 hCWZ.c6))) := by
            simp; exact ⟨hCWZ.hc1.1.le, hCWZ.hc3.1.le, hCWZ.hc4.1.le, hCWZ.hc5.1.le, hCWZ.hc6.1.le⟩
          have hmu0 : 0 ≤ muOf hCWZ Lz ν := by
            unfold muOf; exact mul_nonneg (cStarOf_pos hCWZ).le (Real.rpow_nonneg (div_nonneg hν0.le hLz.le) _)
          have hstep : l * lam.im ≤ min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 hCWZ.c6))) * (|ν * l|) ^ (1 / 2 : ℝ) := by
            nlinarith [hnu.2.1, h1, h2, hlam_im, hmu0]
          exact hstep.trans (mul_le_mul_of_nonneg_left hmul_n h3)
        have hν456 : ν < min hCWZ.c4' (min hCWZ.c5 hCWZ.c6) * min |l| 1 := lt_of_lt_of_le hnu.1 <|
          mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (le_min hl_pos.le zero_le_one)
        obtain ⟨W, W1, U, F1, F2, F2_lap, d_r_rf, F2_div,
          hcont, hF_bd, hkin, hode⟩ := hnonaxi hn hzero
        obtain ⟨hF1reg, hF2reg, hW_s, hW1_s, hU_s,
          hWr_bc, hDW_bc, hur_bc, huz_bc, huth_bc, hFlap_bc, hdr_bc, hFdiv_bc⟩ := hcont
        obtain ⟨hWwall, hWderiv, hUwall, hraw⟩ := hode
        have hphys := pressure_system_to_coupled hn hl_ne hW_s hraw
          (fun r hr => (hkin.2 r hr).2.1) hF_bd.2
        have hmu1 : l * lam.im ≤ hCWZ.c1 * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) :=
          hmu16.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
        have hmu345 : l * lam.im ≤ min hCWZ.c3 (min hCWZ.c4 hCWZ.c5) * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) :=
          hmu16.trans (mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (Real.rpow_nonneg (abs_nonneg _) _))
        have hν45 : ν < min hCWZ.c4' hCWZ.c5 * min |l| 1 := lt_of_lt_of_le hν456 <|
          mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (le_min hl_pos.le zero_le_one)
        obtain ⟨Wb, W1b, Ub, hWb_s, hW1b_s, hUb_s, hWbw, hW1bw, hUbw, hhom⟩ :=
          coupled_boundary hCWZ hn hl_ne hν0 hmu1
        obtain ⟨Ua, Wa, hUa_s, hWa_s, hWaw, hUaw, haux⟩ :=
          scalar_boundary hCWZ hn hl_ne hν0 hν45 hmu345
        obtain ⟨W_art, W1_art, U_art, hWart_s, hW1art_s, hUart_s, hW0, hW10, hU0, hart, hsplit⟩ :=
          coupled_artificial hW_s hW1_s hU_s hWb_s hW1b_s hUb_s hphys hhom hWwall hWderiv hUwall hWbw hW1bw hUbw
        have hF_bd0 := hF_bd.1 (Or.inr (Filter.Eventually.of_forall fun _ => rfl))
        have hF12_0 : radL2PairNorm F1 F2 = 0 := by
          have hle := prop_2_4_local_forcing_bound hn hPDE.hC_pde (le_refl 0)
            hFlap_bc hdr_bc hFdiv_bc
            (hF_bd0.1.trans_eq (by rw [hf2_0, mul_zero]))
            (hF_bd0.2.1.trans_eq (by rw [hf2_0, mul_zero]))
            (hF_bd0.2.2.1.trans_eq (by rw [hf2_0, mul_zero]))
            (hF_bd0.2.2.2.trans_eq (by rw [hf2_0, mul_zero]))
            hF_bd.2
          rw [mul_zero] at hle
          exact le_antisymm hle (radL2PairNorm_nonneg _ _)
        have h42 := hCWZ.prop_4_2 n l ν lam W_art W1_art U_art F1 F2 hn hl_ne hν0 hmu1
          hWart_s hW1art_s hUart_s hF1reg hF2reg
          hart
          hW0 hW10 hU0
        have hW1U_art0 : radL2PairNorm W1_art U_art = 0 := by
          have hpos_coef : 0 < (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) +
              (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) + |l * lam.im| := by
            have h1 : 0 < (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) :=
              Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero (mul_ne_zero hν0.ne' (Int.cast_ne_zero.mpr hn)) hl_ne)) _
            have h2 : 0 ≤ (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
            have h3 : 0 ≤ |l * lam.im| := abs_nonneg _
            linarith
          have hle := h42.1; rw [hF12_0, mul_zero] at hle
          exact le_antisymm (nonpos_of_mul_nonpos_right hle hpos_coef) (radL2PairNorm_nonneg _ _)
        have hbd_art0 : deriv W_art 1 = 0 := by
          have hle := h42.2; rw [hF12_0, mul_zero] at hle
          exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
        have hmu6 : l * lam.im ≤ hCWZ.c6 * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) :=
          hmu16.trans (mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (Real.rpow_nonneg (abs_nonneg _) _))
        have hν6 : ν < hCWZ.c6 * min |l| 1 := lt_of_lt_of_le hν456 <|
          mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (le_min hl_pos.le zero_le_one)
        obtain ⟨_, _, h61⟩ := hCWZ.lemma_6_1_prop_6_1 n l ν lam Wb W1b Ub Ua Wa hn hl_ne hν0 hν6 hmu6
          hWb_s hW1b_s hUb_s hUa_s hWa_s
          hhom
          hWbw hW1bw hUbw
          haux
          hWaw hUaw
        have hbd_b_ne : deriv Wb 1 ≠ 0 := by
          have hpos : 0 < hCWZ.C_cwz⁻¹ * (cwzA n l ν lam 1)⁻¹ :=
            mul_pos (inv_pos.mpr (by linarith [hCWZ.hC])) (inv_pos.mpr (cwzA_pos hl_ne hν0 lam))
          exact norm_pos_iff.mp (lt_of_lt_of_le hpos h61.1)
        obtain ⟨β, hβ_eq, hWU_eq⟩ := hsplit
        have hβ0 : β = 0 := by
          rw [hbd_art0, neg_zero] at hβ_eq
          exact (mul_eq_zero.mp hβ_eq).resolve_right hbd_b_ne
        have hW1_0 : radL2Norm W1 = 0 := by
          rw [radL2Norm_congr (fun r hr => by rw [(hWU_eq r hr).1, hβ0, zero_mul, add_zero])]
          exact le_antisymm ((radL2Norm_le_pair_left W1_art U_art).trans_eq hW1U_art0) (radL2Norm_nonneg _)
        have hU_0 : radL2Norm U = 0 := by
          rw [radL2Norm_congr (fun r hr => by rw [(hWU_eq r hr).2, hβ0, zero_mul, add_zero])]
          exact le_antisymm ((radL2Norm_le_pair_right W1_art U_art).trans_eq hW1U_art0) (radL2Norm_nonneg _)
        have hWU_0 : radL2PairNorm W1 U = 0 := by unfold radL2PairNorm; rw [hW1_0, hU_0]; simp
        have hrec := apply_prop_2_5_of_regular hn hl_ne hW_s hW1_s hU_s hWr_bc hDW_bc
          hur_bc huz_bc huth_bc hkin.1 hkin.2
        have hur0 : radL2Norm (modeHatR Lz u n k) = 0 :=
          le_antisymm (hrec.1.trans (by rw [hW1_0, mul_zero])) (radL2Norm_nonneg _)
        have huz0 : radL2Norm (modeHatZ Lz u n k) = 0 :=
          le_antisymm (hrec.2.1.trans (by rw [hWU_0, mul_zero])) (radL2Norm_nonneg _)
        have huth0 : radL2Norm (modeHatTheta Lz u n k) = 0 :=
          le_antisymm (hrec.2.2.trans (by rw [hWU_0, mul_zero])) (radL2Norm_nonneg _)
        unfold modeNormL2; rw [hur0, huth0, huz0]; simp
  have huL2_0 : normL2Pipe Lz u = 0 := by
    have hsq : normL2Pipe Lz u ^ 2 = 0 := by
      rw [hparseval_u]; simp [hmode_u0]
    exact sq_eq_zero_iff.mp hsq
  have hmem : MemLp u 2 (pipeMeasure Lz) := hsol.2.1.1.1
  have heLp_0 : eLpNorm u 2 (pipeMeasure Lz) = 0 := by
    unfold normL2Pipe normLpPipe at huL2_0
    exact (ENNReal.toReal_eq_zero_iff _).mp huL2_0 |>.resolve_right hmem.eLpNorm_lt_top.ne
  exact (eLpNorm_eq_zero_iff (by norm_num)).mp heLp_0

/-! ## Non-Axisymmetric Finite-Box Bounds (`n ≠ 0`, `ν κ² < 4`) -/

lemma nonaxi_box_mode_bounds_smooth (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : LinearInputs Lz hLz) {ν : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz)
    {s : ℂ} (hs : -muOf hCWZ Lz ν ≤ s.re) {f u : Space3 → Space3C}
    (hsmooth : IsSmoothPeriodicPipe Lz f)
    (hfH2 : InH2Pipe Lz f) (hsol : IsResolventSol Lz ν s f u) (hax : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0)
    {n k : ℤ} (hn : n ≠ 0) (hk : k ≠ 0)
    (hbox : ν * modeKappa n (axialWave Lz k) ^ 2 < 4) :
    let l := axialWave Lz k
    let fH2 := modeNormH2 Lz f n k
    let C_box := (4 * hPDE.C_pde) * (hCWZ.C_cwz * max 1 ((2 * Real.pi / Lz) ^ (-(1 : ℝ))) +
      (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * max 1 ((2 * Real.pi / Lz) ^ (-(1 : ℝ)))))
    radL2Norm (modeHatR Lz u n k) ≤
      (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * fH2 ∧
    radL2Norm (modeHatZ Lz u n k) ≤
      (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) * fH2 ∧
    radL2Norm (modeHatTheta Lz u n k) ≤
      (3 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |(n : ℝ)|) * fH2 := by
  intro l fH2 C_box
  have hν1 : ν ≤ 1 := (hν.trans_lt (nu0Of_pos_and_lt_one hCWZ hLz hPDE).2).le
  have hlmin : 0 < 2 * Real.pi / Lz := div_pos (mul_pos two_pos Real.pi_pos) hLz
  have hl_ge : 2 * Real.pi / Lz ≤ |l| := axial_wave_abs_ge hLz hk
  have hl_pos : 0 < |l| := lt_of_lt_of_le hlmin hl_ge
  have hl_ne : l ≠ 0 := abs_pos.mp hl_pos
  have hnu := nu0_properties hCWZ hLz hPDE hν0 hν hl_ge
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := lt_of_lt_of_le one_pos hn1
  have hF := hPDE.fourier_parseval_and_mode_ode ν s f u hν0 hsol hax
  have hfH2_nn : 0 ≤ fH2 := le_trans (hF.1 (n, k)).1 ((hF.1 (n, k)).2.1.trans (hF.1 (n, k)).2.2.1)
  set lam := s / (Complex.I * (l : ℂ)) + 1
  have hlam_im : l * lam.im ≤ muOf hCWZ Lz ν := by rw [axial_lam_im hl_ne s]; linarith
  have hmul_n : (|ν * l|) ^ (1 / 2 : ℝ) ≤ (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
    rw [abs_mul, abs_mul, abs_mul, mul_right_comm]
    exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg ν) (abs_nonneg l)) hn1
  have hmu16 : l * lam.im ≤ min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 hCWZ.c6))) *
      (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) := by
    have h1 : min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) ≤
        min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 hCWZ.c6))) := by simp [min_le_iff]
    have h2 : 0 ≤ (|ν * l|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have h3 : 0 ≤ min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 hCWZ.c6))) := by
      simp; exact ⟨hCWZ.hc1.1.le, hCWZ.hc3.1.le, hCWZ.hc4.1.le, hCWZ.hc5.1.le, hCWZ.hc6.1.le⟩
    have hmu0 : 0 ≤ muOf hCWZ Lz ν := by
      unfold muOf; exact mul_nonneg (cStarOf_pos hCWZ).le (Real.rpow_nonneg (div_nonneg hν0.le hLz.le) _)
    have hstep : l * lam.im ≤ min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 hCWZ.c6))) * (|ν * l|) ^ (1 / 2 : ℝ) := by
      nlinarith [hnu.2.1, h1, h2, hlam_im, hmu0]
    exact hstep.trans (mul_le_mul_of_nonneg_left hmul_n h3)
  have hν456 : ν < min hCWZ.c4' (min hCWZ.c5 hCWZ.c6) * min |l| 1 := lt_of_lt_of_le hnu.1 <|
    mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (le_min hl_pos.le zero_le_one)
  obtain ⟨W, W1, U, F1, F2, F2_lap, d_r_rf, F2_div,
    hcont, hF_bd, hkin, hode⟩ := (hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 n k hk).2.1 hn hsmooth
  obtain ⟨hF1reg, hF2reg, hW_s, hW1_s, hU_s,
    hWr_bc, hDW_bc, hur_bc, huz_bc, huth_bc, hFlap_bc, hdr_bc, hFdiv_bc⟩ := hcont
  obtain ⟨hWwall, hWderiv, hUwall, hraw⟩ := hode
  have hphys := pressure_system_to_coupled hn hl_ne hW_s hraw
    (fun r hr => (hkin.2 r hr).2.1) hF_bd.2
  have hmu1 : l * lam.im ≤ hCWZ.c1 * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) :=
    hmu16.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hmu345 : l * lam.im ≤ min hCWZ.c3 (min hCWZ.c4 hCWZ.c5) * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) :=
    hmu16.trans (mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (Real.rpow_nonneg (abs_nonneg _) _))
  have hν45 : ν < min hCWZ.c4' hCWZ.c5 * min |l| 1 := lt_of_lt_of_le hν456 <|
    mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (le_min hl_pos.le zero_le_one)
  obtain ⟨Wb, W1b, Ub, hWb_s, hW1b_s, hUb_s, hWbw, hW1bw, hUbw, hhom⟩ :=
    coupled_boundary hCWZ hn hl_ne hν0 hmu1
  obtain ⟨Ua, Wa, hUa_s, hWa_s, hWaw, hUaw, haux⟩ :=
    scalar_boundary hCWZ hn hl_ne hν0 hν45 hmu345
  obtain ⟨W_art, W1_art, U_art, hWart_s, hW1art_s, hUart_s, hW0, hW10, hU0, hart, hsplit⟩ :=
    coupled_artificial hW_s hW1_s hU_s hWb_s hW1b_s hUb_s hphys hhom hWwall hWderiv hUwall hWbw hW1bw hUbw
  have hF_bd2 := hF_bd.1 (Or.inl hfH2)
  -- Step 1: Proposition 2.3 local forcing bound
  have hF12 : radL2PairNorm F1 F2 ≤ 4 * hPDE.C_pde * fH2 :=
    prop_2_4_local_forcing_bound hn hPDE.hC_pde hfH2_nn
      hFlap_bc hdr_bc hFdiv_bc hF_bd2.1 hF_bd2.2.1 hF_bd2.2.2.1 hF_bd2.2.2.2 hF_bd.2
  -- Step 2: `CWZ2023` Prop 4.2 on `(W_art, W1_art, U_art)`
  have h42 := hCWZ.prop_4_2 n l ν lam W_art W1_art U_art F1 F2 hn hl_ne hν0 hmu1
    hWart_s hW1art_s hUart_s hF1reg hF2reg
    hart
    hW0 hW10 hU0
  -- Step 3: Lemma 3.2 boundary-corrector `L²` bound `‖(W1b, Ub)‖ ≤ C_corr A^{-1/2}`
  have h51 := (hCWZ.prop_5_1_5_2_5_6 n l ν lam Ua Wa hn hl_ne hν0 hν45 hmu345
    hUa_s hWa_s
    haux
    hWaw).2 hUaw
  have hmu6 : l * lam.im ≤ hCWZ.c6 * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) :=
    hmu16.trans (mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (Real.rpow_nonneg (abs_nonneg _) _))
  have hν6 : ν < hCWZ.c6 * min |l| 1 := lt_of_lt_of_le hν456 <|
    mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (le_min hl_pos.le zero_le_one)
  obtain ⟨he1, he2, h61⟩ := hCWZ.lemma_6_1_prop_6_1 n l ν lam Wb W1b Ub Ua Wa hn hl_ne hν0 hν6 hmu6
    hWb_s hW1b_s hUb_s hUa_s hWa_s
    hhom
    hWbw hW1bw hUbw
    haux
    hWaw hUaw
  have h42_err := (hCWZ.prop_4_2 n l ν lam (fun s => Wb s - Wa s) (fun s => W1b s - Ua s) (fun s => Ub s - Ua s)
    (fun r => (ν : ℂ) * (2 * deltaHat n l Ua r - delta1Adj n l Ua r - delta1 n l Ua r))
    (fun r => -(((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I * Wa r))
    hn hl_ne hν0 hmu1
    (hWb_s.sub hWa_s) (hW1b_s.sub hUa_s) (hUb_s.sub hUa_s) he1 he2
    (boundary_error_ode hWb_s hW1b_s hUb_s hUa_s hWa_s hhom haux)
    (by simp [hWbw, hWaw])
    (by simp [hW1bw, hUaw])
    (by simp [hUbw, hUaw])).1
  have htri_b : radL2PairNorm W1b Ub ≤ Real.sqrt 2 * radL2Norm Ua +
      radL2PairNorm (fun s => W1b s - Ua s) (fun s => Ub s - Ua s) := by
    have h1 : radL2PairNorm W1b Ub =
        radL2PairNorm (fun s => Ua s + (W1b s - Ua s)) (fun s => Ua s + (Ub s - Ua s)) := by
      unfold radL2PairNorm
      rw [radL2Norm_congr (fun r _ => by ring : ∀ r ∈ Ioo (0 : ℝ) 1, W1b r = Ua r + (W1b r - Ua r)),
        radL2Norm_congr (fun r _ => by ring : ∀ r ∈ Ioo (0 : ℝ) 1, Ub r = Ua r + (Ub r - Ua r))]
    rw [h1]
    have hle := radL2PairNorm_add_le hUa_s.1 (hW1b_s.1.sub hUa_s.1) hUa_s.1 (hUb_s.1.sub hUa_s.1)
    have hpair_Ua : radL2PairNorm Ua Ua = Real.sqrt 2 * radL2Norm Ua := by
      unfold radL2PairNorm
      rw [show radL2Norm Ua ^ 2 + radL2Norm Ua ^ 2 = 2 * radL2Norm Ua ^ 2 by ring,
        Real.sqrt_mul zero_le_two, Real.sqrt_sq (radL2Norm_nonneg _)]
    rwa [hpair_Ua] at hle
  have h42_err_le : (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) *
      radL2PairNorm (fun s => W1b s - Ua s) (fun s => Ub s - Ua s) ≤
      hCWZ.C_cwz * (radL2Norm (fun r => (ν : ℂ) * (2 * deltaHat n l Ua r - delta1Adj n l Ua r - delta1 n l Ua r)) +
        radL2Norm (fun r => -(((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I * Wa r))) := by
    have h1 : (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) ≤
        (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) + |l * lam.im| := by
      have ha : 0 ≤ (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      have hb : 0 ≤ |l * lam.im| := abs_nonneg _
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (radL2PairNorm_nonneg _ _)).trans <|
      h42_err.trans (mul_le_mul_of_nonneg_left (radL2PairNorm_le_add _ _) (by linarith [hCWZ.hC]))
  have hA_pos := cwzA_pos (n := n) hl_ne hν0 lam
  have hcorr_L2 := lemma_3_5_corrector_L2_algebra hn hl_ne hν0 hν1 hCWZ.hC hA_pos
    (cwzA_ge_l_nu_third n l ν lam) h51.2 h61.2.1 h61.2.2 h42_err_le htri_b
  -- Step 4: Proposition 3.3 uniform-in-`λ` bound on `‖(W1, U)‖`
  have hbd_b_ne : deriv Wb 1 ≠ 0 := by
    have hpos : 0 < hCWZ.C_cwz⁻¹ * (cwzA n l ν lam 1)⁻¹ :=
      mul_pos (inv_pos.mpr (by linarith [hCWZ.hC])) (inv_pos.mpr hA_pos)
    exact norm_pos_iff.mp (lt_of_lt_of_le hpos h61.1)
  obtain ⟨β, hβ_eq, hWU_eq⟩ := hsplit
  have hβ_le : ‖β‖ ≤ hCWZ.C_cwz * cwzA n l ν lam 1 * ‖deriv W_art 1‖ := by
    have hmul : ‖β‖ * ‖deriv Wb 1‖ = ‖deriv W_art 1‖ := by
      rw [← norm_mul, hβ_eq, norm_neg]
    have hlb : 0 < hCWZ.C_cwz⁻¹ * (cwzA n l ν lam 1)⁻¹ :=
      mul_pos (inv_pos.mpr (by linarith [hCWZ.hC])) (inv_pos.mpr hA_pos)
    have hstep : ‖β‖ * (hCWZ.C_cwz⁻¹ * (cwzA n l ν lam 1)⁻¹) ≤ ‖deriv W_art 1‖ :=
      (mul_le_mul_of_nonneg_left h61.1 (norm_nonneg β)).trans_eq hmul
    have hmul_c : ‖β‖ = (‖β‖ * (hCWZ.C_cwz⁻¹ * (cwzA n l ν lam 1)⁻¹)) * (hCWZ.C_cwz * cwzA n l ν lam 1) := by
      have hCp : 0 < hCWZ.C_cwz := lt_of_lt_of_le one_pos hCWZ.hC
      field_simp [hCp.ne', hA_pos.ne']
    rw [hmul_c]
    exact (mul_le_mul_of_nonneg_right hstep (mul_nonneg (lt_of_lt_of_le one_pos hCWZ.hC).le hA_pos.le)).trans_eq (by ring)
  have hbox_le : (max ((|n| : ℝ) - 1) 0) ^ 2 + l ^ 2 ≤ 4 / ν := by
    have hsq : modeKappa n l ^ 2 = (max ((|n| : ℝ) - 1) 0) ^ 2 + l ^ 2 := by
      unfold modeKappa; exact Real.sq_sqrt (by positivity)
    rw [← hsq, le_div_iff₀ hν0, mul_comm]; exact hbox.le
  have hM := prop_3_6_multiplier_uniform hn hlmin hl_ge hν0 hν1 (by linarith [hnu.2.2.2.2]) hbox_le lam
  -- Combine `‖(W1_art, U_art)‖ + ‖β‖ ‖(W1b, Ub)‖`
  set C_l := max (1 : ℝ) ((2 * Real.pi / Lz) ^ (-(1 : ℝ)))
  have hCl_ge1 : 1 ≤ C_l := le_max_left _ _
  have hCl_nn : 0 ≤ C_l := le_trans zero_le_one hCl_ge1
  have hC_pos : 0 < hCWZ.C_cwz := lt_of_lt_of_le one_pos hCWZ.hC
  have hC_nn : 0 ≤ hCWZ.C_cwz := hC_pos.le
  have h1_le_n14 : (1 : ℝ) ≤ |(n : ℝ)| ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hArt_le : radL2PairNorm W1_art U_art ≤
      hCWZ.C_cwz * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * radL2PairNorm F1 F2 := by
    have hvnl_pos : 0 < (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero (mul_ne_zero hν0.ne' (Int.cast_ne_zero.mpr hn)) hl_ne)) _
    have h1 : (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * radL2PairNorm W1_art U_art ≤ hCWZ.C_cwz * radL2PairNorm F1 F2 := by
      have hle_sum : (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) ≤
          (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) + |l * lam.im| := by
        have ha : 0 ≤ (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
        have hb : 0 ≤ |l * lam.im| := abs_nonneg _
        linarith
      exact (mul_le_mul_of_nonneg_right hle_sum (radL2PairNorm_nonneg _ _)).trans h42.1
    have hinv_le : ((|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ))⁻¹ ≤ C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by
      have hvnl_eq : (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) = ν ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (1 / 2 : ℝ) * |l| ^ (1 / 2 : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos hν0, Real.mul_rpow (by positivity) (abs_nonneg _),
          Real.mul_rpow hν0.le (abs_nonneg _)]
      rw [hvnl_eq, mul_inv, mul_inv, ← Real.rpow_neg hν0.le, ← Real.rpow_neg (abs_nonneg _),
        ← Real.rpow_neg (abs_nonneg _)]
      have hnu_le : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
      have hn_le : |(n : ℝ)| ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        calc |(n : ℝ)| ^ (-(1 / 2 : ℝ)) ≤ |(n : ℝ)| ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = 1 := Real.rpow_zero _
      have hl_le : |l| ^ (-(1 / 2 : ℝ)) ≤ C_l := neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
      have hsum_ge1 : (1 : ℝ) ≤ |(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ) := by
        linarith [Real.rpow_nonneg hl_pos.le (7 / 8 : ℝ)]
      calc ν ^ (-(1 / 2 : ℝ)) * |(n : ℝ)| ^ (-(1 / 2 : ℝ)) * |l| ^ (-(1 / 2 : ℝ))
          ≤ ν ^ (-(5 / 8 : ℝ)) * 1 * C_l := by gcongr
        _ = C_l * ν ^ (-(5 / 8 : ℝ)) * 1 := by ring
        _ ≤ C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) := by gcongr
    have h2 : radL2PairNorm W1_art U_art ≤ ((|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ))⁻¹ * (hCWZ.C_cwz * radL2PairNorm F1 F2) := by
      rw [inv_mul_eq_div, le_div_iff₀ hvnl_pos, mul_comm]; exact h1
    calc radL2PairNorm W1_art U_art
        ≤ (C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ))) * (hCWZ.C_cwz * radL2PairNorm F1 F2) :=
          h2.trans (mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hC_nn (radL2PairNorm_nonneg _ _)))
      _ = hCWZ.C_cwz * C_l * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * radL2PairNorm F1 F2 := by ring
  have hCorr_term : ‖β‖ * radL2PairNorm W1b Ub ≤
      ((Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * C_l)) *
      ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * radL2PairNorm F1 F2 := by
    have hA_comb : cwzA n l ν lam 1 * (cwzA n l ν lam 1) ^ (-(1 / 2 : ℝ)) = (cwzA n l ν lam 1) ^ (1 / 2 : ℝ) := by
      calc cwzA n l ν lam 1 * (cwzA n l ν lam 1) ^ (-(1 / 2 : ℝ))
          = (cwzA n l ν lam 1) ^ (1 : ℝ) * (cwzA n l ν lam 1) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = (cwzA n l ν lam 1) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hA_pos]; norm_num
    calc ‖β‖ * radL2PairNorm W1b Ub
        ≤ (hCWZ.C_cwz * cwzA n l ν lam 1 * ‖deriv W_art 1‖) *
            ((Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * (cwzA n l ν lam 1) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hβ_le hcorr_L2 (radL2PairNorm_nonneg _ _) (by positivity)
      _ = (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz *
            (cwzA n l ν lam 1 * (cwzA n l ν lam 1) ^ (-(1 / 2 : ℝ))) * ‖deriv W_art 1‖ := by ring
      _ = (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz *
            (cwzA n l ν lam 1) ^ (1 / 2 : ℝ) * ‖deriv W_art 1‖ := by rw [hA_comb]
      _ ≤ (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz *
            (cwzA n l ν lam 1) ^ (1 / 2 : ℝ) *
            (hCWZ.C_cwz * ((|n| : ℝ) + |l|) ^ (5 / 4 : ℝ) * (|n| : ℝ)⁻¹ * |l| ^ (-(1 / 4 : ℝ)) *
              ((|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) ^ (-(3 / 4 : ℝ)) *
              radL2PairNorm F1 F2) :=
          mul_le_mul_of_nonneg_left h42.2 (by positivity)
      _ = (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 *
            ((cwzA n l ν lam 1) ^ (1 / 2 : ℝ) * ((|(n : ℝ)| + |l|) ^ (5 / 4 : ℝ)) * (|(n : ℝ)|)⁻¹ *
              |l| ^ (-(1 / 4 : ℝ)) *
              ((|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) ^ (-(3 / 4 : ℝ))) *
            radL2PairNorm F1 F2 := by simp only [← Int.cast_abs]; ring
      _ ≤ (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 *
            ((16 * C_l) * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ))) *
            radL2PairNorm F1 F2 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (radL2PairNorm_nonneg _ _)
      _ = ((Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * C_l)) *
            ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * radL2PairNorm F1 F2 := by ring
  have hWU_le : radL2PairNorm W1 U ≤ C_box * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * fH2 := by
    have h1 : radL2PairNorm W1 U =
        radL2PairNorm (fun r => W1_art r + β * W1b r) (fun r => U_art r + β * Ub r) := by
      unfold radL2PairNorm; congr 1
      rw [radL2Norm_congr (fun r hr => (hWU_eq r hr).1), radL2Norm_congr (fun r hr => (hWU_eq r hr).2)]
    rw [h1]
    have hadd := radL2PairNorm_add_le hW1art_s.1 (hW1b_s.1.const_mul β)
      hUart_s.1 (hUb_s.1.const_mul β)
    rw [radL2PairNorm_smul] at hadd
    have hsum_F : radL2PairNorm W1_art U_art + ‖β‖ * radL2PairNorm W1b Ub ≤
        (hCWZ.C_cwz * C_l + (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * C_l)) *
        ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * radL2PairNorm F1 F2 := by
      linarith [hArt_le, hCorr_term]
    calc radL2PairNorm (fun r => W1_art r + β * W1b r) (fun r => U_art r + β * Ub r)
        ≤ _ := hadd.trans hsum_F
      _ ≤ (hCWZ.C_cwz * C_l + (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * C_l)) *
          ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * (4 * hPDE.C_pde * fH2) :=
          mul_le_mul_of_nonneg_left hF12 (by positivity)
      _ = C_box * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * fH2 := by
          dsimp only [C_box, C_l]; ring
  -- Step 5: Proposition 2.4 exact velocity recovery
  have hrec := apply_prop_2_5_of_regular hn hl_ne hW_s hW1_s hU_s hWr_bc hDW_bc
    hur_bc huz_bc huth_bc hkin.1 hkin.2
  have hW1_le : radL2Norm W1 ≤ C_box * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * fH2 :=
    (radL2Norm_le_pair_left W1 U).trans hWU_le
  refine ⟨?_, ?_, ?_⟩
  · calc radL2Norm (modeHatR Lz u n k)
        ≤ (2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * radL2Norm W1 := hrec.1
      _ ≤ (2 / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) *
          (C_box * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * fH2) :=
          mul_le_mul_of_nonneg_left hW1_le (by positivity)
      _ = (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) *
          ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * fH2 := by ring
  · calc radL2Norm (modeHatZ Lz u n k)
        ≤ (2 / |l|) * radL2PairNorm W1 U := hrec.2.1
      _ ≤ (2 / |l|) * (C_box * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * fH2) :=
          mul_le_mul_of_nonneg_left hWU_le (by positivity)
      _ = (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) * fH2 := by ring
  · calc radL2Norm (modeHatTheta Lz u n k)
        ≤ (3 / |(n : ℝ)|) * radL2PairNorm W1 U := hrec.2.2
      _ ≤ (3 / |(n : ℝ)|) * (C_box * ν ^ (-(5 / 8 : ℝ)) * (|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) * fH2) :=
          mul_le_mul_of_nonneg_left hWU_le (by positivity)
      _ = (3 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |(n : ℝ)|) * fH2 := by ring

/-! ## Axisymmetric Mode Bounds (`n = 0`) via Proposition 3.4 and Proposition 2.5 -/

set_option maxHeartbeats 600000 in
lemma axi_mode_bounds_smooth (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : LinearInputs Lz hLz) {ν : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz)
    {s : ℂ} (hs : -muOf hCWZ Lz ν ≤ s.re) {f u : Space3 → Space3C}
    (hsmooth : IsSmoothPeriodicPipe Lz f)
    (hsol : IsResolventSol Lz ν s f u) (hax : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0)
    {k : ℤ} (hk : k ≠ 0) :
    let l := axialWave Lz k
    let C_l := max (1 : ℝ) ((2 * Real.pi / Lz) ^ (-(1 : ℝ)))
    let C_axi := 2 * hPDE.C_pde * (hCWZ.C_cwz * C_l +
      4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l)
    radL2Norm (modeHatTheta Lz u 0 k) ≤ (hCWZ.C_cwz * C_l) * ν ^ (-(1 / 2 : ℝ)) * modeNormL2 Lz f 0 k ∧
    (InH1Pipe Lz f →
      |l| * (radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k)) ≤
        C_axi * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k ∧
      radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k) ≤
        (C_l * C_axi) * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k) := by
  intro l C_l C_axi
  have hν1 : ν ≤ 1 := (hν.trans_lt (nu0Of_pos_and_lt_one hCWZ hLz hPDE).2).le
  have hlmin : 0 < 2 * Real.pi / Lz := div_pos (mul_pos two_pos Real.pi_pos) hLz
  have hl_ge : 2 * Real.pi / Lz ≤ |l| := axial_wave_abs_ge hLz hk
  have hl_pos : 0 < |l| := lt_of_lt_of_le hlmin hl_ge
  have hl_ne : l ≠ 0 := abs_pos.mp hl_pos
  have hnu := nu0_properties hCWZ hLz hPDE hν0 hν hl_ge
  have hCl_ge1 : 1 ≤ C_l := le_max_left _ _
  have hCl_nn : 0 ≤ C_l := le_trans zero_le_one hCl_ge1
  have hC_pos : 0 < hCWZ.C_cwz := lt_of_lt_of_le one_pos hCWZ.hC
  have hC_nn : 0 ≤ hCWZ.C_cwz := hC_pos.le
  have hF := hPDE.fourier_parseval_and_mode_ode ν s f u hν0 hsol hax
  have hfL2_nn : 0 ≤ modeNormL2 Lz f 0 k := (hF.1 (0, k)).1
  have hfH1_nn : 0 ≤ modeNormH1 Lz f 0 k := hfL2_nn.trans (hF.1 (0, k)).2.1
  set lam := s / (Complex.I * (l : ℂ)) + 1
  have hlam_im : l * lam.im ≤ muOf hCWZ Lz ν := by rw [axial_lam_im hl_ne s]; linarith
  have hmu78 : l * lam.im ≤ min hCWZ.c7 hCWZ.c8 * (|ν * l|) ^ (1 / 2 : ℝ) := by
    have h1 : min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) ≤
        min hCWZ.c7 hCWZ.c8 := by simp [min_le_iff]
    have h2 : 0 ≤ (|ν * l|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hmu0 : 0 ≤ muOf hCWZ Lz ν := by
      unfold muOf; exact mul_nonneg (cStarOf_pos hCWZ).le (Real.rpow_nonneg (div_nonneg hν0.le hLz.le) _)
    nlinarith [hnu.2.1, h1, h2, hlam_im, hmu0]
  have hν9 : ν < hCWZ.c9 * min |l| 1 := lt_of_lt_of_le hnu.1 <|
    mul_le_mul_of_nonneg_right (by simp [min_le_iff]) (le_min hl_pos.le zero_le_one)
  obtain ⟨f_th, G_th, Om1, hcont, hswirl, hmerid⟩ :=
    (hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 k hk).2.2 rfl hsmooth
  obtain ⟨hfθ, hGθ, huth0_s, hur0_s, hOm1_s, hurr0_bc⟩ := hcont
  obtain ⟨hmer_coerc, hmer_z, hmer_F1, hmer_F2, hRwall, hRderiv, hphys⟩ := hmerid
  obtain ⟨Om_b, W2_b, hOmb_s, hW2b_s, hBwall, hOwall, hhom⟩ :=
    meridional_boundary hCWZ hl_ne hν0 hν9 hmu78
  obtain ⟨Om_art, W2_art, hOmart_s, hW2art_s, hW2zero, hOmzero, hart, hsplit⟩ :=
    meridional_artificial hOm1_s hur0_s hOmb_s hW2b_s hphys hhom hRwall hRderiv hBwall hOwall
  have h7 := hCWZ.prop_7_1_7_2 l ν lam hl_ne hν0 hν9 hmu78
  have hvl_pos : 0 < (|ν * l|) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hν0.ne' hl_ne)) _
  have hvl_inv : ((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ ≤ C_l * ν ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_pos hν0, Real.mul_rpow hν0.le hl_pos.le, mul_inv,
      ← Real.rpow_neg hν0.le, ← Real.rpow_neg hl_pos.le]
    have hl_le : |l| ^ (-(1 / 2 : ℝ)) ≤ C_l := neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
    calc ν ^ (-(1 / 2 : ℝ)) * |l| ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(1 / 2 : ℝ)) * C_l :=
          mul_le_mul_of_nonneg_left hl_le (Real.rpow_nonneg hν0.le _)
      _ = C_l * ν ^ (-(1 / 2 : ℝ)) := mul_comm _ _
  -- 1. Swirl `û_θ`
  have huth : radL2Norm (modeHatTheta Lz u 0 k) ≤ (hCWZ.C_cwz * C_l) * ν ^ (-(1 / 2 : ℝ)) * modeNormL2 Lz f 0 k := by
    have hsw := h7.1 (modeHatTheta Lz u 0 k) f_th huth0_s hfθ hswirl.2.2 hswirl.1
    have hint_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖modeHatTheta Lz u 0 k r‖ :=
      setIntegral_nonneg measurableSet_Ioo (fun r _ => by positivity)
    have hle1 : (|ν * l|) ^ (1 / 2 : ℝ) * radL2Norm (modeHatTheta Lz u 0 k) ≤ hCWZ.C_cwz * modeNormL2 Lz f 0 k := by
      have ha : 0 ≤ (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      have hb : 0 ≤ ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖modeHatTheta Lz u 0 k r‖ := by positivity
      have h3 : hCWZ.C_cwz * radL2Norm f_th ≤ hCWZ.C_cwz * modeNormL2 Lz f 0 k :=
        mul_le_mul_of_nonneg_left hswirl.2.1 hC_nn
      nlinarith [hsw, radL2Norm_nonneg (modeHatTheta Lz u 0 k)]
    calc radL2Norm (modeHatTheta Lz u 0 k)
        ≤ ((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ * (hCWZ.C_cwz * modeNormL2 Lz f 0 k) := by
          rw [inv_mul_eq_div, le_div_iff₀ hvl_pos, mul_comm]; exact hle1
      _ ≤ (C_l * ν ^ (-(1 / 2 : ℝ))) * (hCWZ.C_cwz * modeNormL2 Lz f 0 k) :=
          mul_le_mul_of_nonneg_right hvl_inv (mul_nonneg hC_nn hfL2_nn)
      _ = (hCWZ.C_cwz * C_l) * ν ^ (-(1 / 2 : ℝ)) * modeNormL2 Lz f 0 k := by ring
  -- 2. Meridional `Om1`: bound `cwzATilde * radL2Norm Om_b` in both Case 1 and Case 2
  have hdir := h7.1 Om_art G_th hOmart_s hGθ (fun r hr => (hart r hr).1) hOmzero
  have hOm_b_info := h7.2.1 Om_b W2_b hOmb_s hW2b_s
    hhom
    hBwall hOwall
  have hAt_pos := cwzATilde_pos l ν lam
  have hbd_b_ne : deriv W2_b 1 ≠ 0 := by
    have hpos : 0 < hCWZ.C_cwz⁻¹ * (cwzATilde l ν lam)⁻¹ :=
      mul_pos (inv_pos.mpr (by linarith [hCWZ.hC])) (inv_pos.mpr hAt_pos)
    exact norm_pos_iff.mp (lt_of_lt_of_le hpos hOm_b_info.1)
  obtain ⟨β0, hβ0_eq, hOm1_eq⟩ := hsplit
  -- Bound `At_norm := hCWZ.C_cwz * cwzATilde l ν lam * radL2Norm Om_b`
  have hlnu_ge1 : 1 ≤ |l| / ν := by linarith [hnu.2.2.2.2]
  have hAt_norm_le : hCWZ.C_cwz * cwzATilde l ν lam * radL2Norm Om_b ≤
      (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) *
        ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) := by
    set At1 := (‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ + 1 + l ^ 2) ^ (1 / 2 : ℝ)
    set Lairy := (2 * |l| / ν) ^ (1 / 3 : ℝ)
    have hAt1_pos : 0 < At1 := Real.rpow_pos_of_pos (by linarith [norm_nonneg ((l : ℂ) * (lam - 1) / (ν : ℂ)), sq_nonneg l]) _
    have hAt1_ge1 : 1 ≤ At1 := Real.one_le_rpow (by linarith [norm_nonneg ((l : ℂ) * (lam - 1) / (ν : ℂ)), sq_nonneg l]) (by norm_num)
    have hLairy_pos : 0 < Lairy := Real.rpow_pos_of_pos (by positivity) _
    have hLairy_ge1 : 1 ≤ Lairy := Real.one_le_rpow (by rw [mul_div_assoc]; linarith [hnu.2.2.2.2]) (by norm_num)
    have hS_bound : At1 ^ (1 / 2 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) ≤
        2 * ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) := by
      have hlam1 : ‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ ≤ |l| * ‖lam‖ / ν + |l| / ν := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hν0.le]
        have htri : ‖lam - 1‖ ≤ ‖lam‖ + 1 := by
          calc ‖lam - 1‖ = ‖lam + (-1)‖ := by rw [sub_eq_add_neg]
            _ ≤ ‖lam‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
            _ = ‖lam‖ + 1 := by simp
        calc |l| * ‖lam - 1‖ / ν ≤ |l| * (‖lam‖ + 1) / ν := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri hl_pos.le) hν0.le
          _ = |l| * ‖lam‖ / ν + |l| / ν := by ring
      have hAt1_half : At1 ^ (1 / 2 : ℝ) ≤ (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ) := by
        have h1 : At1 ^ (1 / 2 : ℝ) = (‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ + 1 + l ^ 2) ^ (1 / 4 : ℝ) := by
          dsimp only [At1]; rw [← Real.rpow_mul (by positivity)]; norm_num
        rw [h1]
        have h2 : (‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ + 1 + l ^ 2) ^ (1 / 4 : ℝ) ≤
            (|l| * ‖lam‖ / ν + |l| / ν + (1 + l ^ 2)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        have h3 := rpow_quarter_add_le (by positivity : 0 ≤ |l| * ‖lam‖ / ν + |l| / ν) (by positivity : 0 ≤ 1 + l ^ 2)
        have h4 := rpow_quarter_add_le (by positivity : 0 ≤ |l| * ‖lam‖ / ν) (by positivity : 0 ≤ |l| / ν)
        have h5 := rpow_quarter_add_le zero_le_one (sq_nonneg l)
        have h6 : (|l| / ν) ^ (1 / 4 : ℝ) ≤ (|l| / ν) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlnu_ge1 (by norm_num)
        have h7 : (l ^ 2) ^ (1 / 4 : ℝ) = |l| ^ (1 / 2 : ℝ) := by
          rw [← sq_abs l, ← Real.rpow_natCast |l| 2, ← Real.rpow_mul hl_pos.le]; norm_num
        rw [Real.one_rpow, h7] at h5
        linarith
      have hpos : 0 ≤ (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ) := by positivity
      have hsub : (|l| / ν) ^ (1 / 3 : ℝ) ≤ (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ) := by
        have h1 : 0 ≤ (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
        have h2 : 0 ≤ |l| ^ (1 / 2 : ℝ) := Real.rpow_nonneg hl_pos.le _
        linarith
      linarith [hAt1_half, hsub]
    have hM_ge1 : 1 ≤ max (1 : ℝ) hCWZ.c8⁻¹ := le_max_left _ _
    have hM_ge_c8 : hCWZ.c8⁻¹ ≤ max (1 : ℝ) hCWZ.c8⁻¹ := le_max_right _ _
    by_cases hcase : (|ν / l|) ^ (1 / 3 : ℝ) * At1 ≥ hCWZ.c8⁻¹
    · -- Case 1: `At1 ≥ c8⁻¹ (|l|/ν)^{1/3}`, so `cwzATilde ≤ 4 * At1`
      obtain ⟨Om1a, Om1e, hOa_c, hOe_c, hsplit, hOa, hOe⟩ := hOm_b_info.2.1 hcase
      have hAt_le_At1 : cwzATilde l ν lam ≤ 4 * At1 := by
        unfold cwzATilde
        have ha : (‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖) ^ (1 / 2 : ℝ) ≤ At1 :=
          Real.rpow_le_rpow (norm_nonneg _) (by linarith [sq_nonneg l]) (by norm_num)
        have hb : (|l / ν|) ^ (1 / 3 : ℝ) ≤ At1 := by
          have hinv : (|ν / l|) ^ (1 / 3 : ℝ) = ((|l / ν|) ^ (1 / 3 : ℝ))⁻¹ := by
            rw [← Real.inv_rpow (abs_nonneg _), abs_div, abs_div, inv_div]
          have h1 : (|l / ν|) ^ (1 / 3 : ℝ) * hCWZ.c8⁻¹ ≤ At1 := by
            rw [hinv] at hcase
            have hp : 0 < (|l / ν|) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr (div_ne_zero hl_ne hν0.ne')) _
            have hmul := mul_le_mul_of_nonneg_left hcase hp.le
            rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hmul
            linarith only [hmul]
          have hc8_gt1 : 1 ≤ hCWZ.c8⁻¹ := (one_le_inv₀ hCWZ.hc8.1).mpr hCWZ.hc8.2.le
          have h2 : (|l / ν|) ^ (1 / 3 : ℝ) ≤ (|l / ν|) ^ (1 / 3 : ℝ) * hCWZ.c8⁻¹ :=
            le_mul_of_one_le_right (Real.rpow_nonneg (abs_nonneg _) _) hc8_gt1
          exact h2.trans h1
        have hc : (1 : ℝ) ≤ At1 := hAt1_ge1
        have hd : |l| ≤ At1 := by
          have h1 : |l| = (l ^ 2) ^ (1 / 2 : ℝ) := by rw [← sq_abs l, ← Real.rpow_natCast |l| 2, ← Real.rpow_mul hl_pos.le]; norm_num
          rw [h1]; exact Real.rpow_le_rpow (sq_nonneg l) (by linarith [norm_nonneg ((l : ℂ) * (lam - 1) / (ν : ℂ))]) (by norm_num)
        linarith
      have hOe_le : radL2Norm Om1e ≤ hCWZ.C_cwz * (|l| / ν) ^ (1 / 2 : ℝ) * At1 ^ (-(3 / 2 : ℝ)) := by
        have h1 : radL2Norm Om1e ≤ ((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ * (hCWZ.C_cwz * |l| * At1 ^ (-(3 / 2 : ℝ))) := by
          rw [inv_mul_eq_div, le_div_iff₀ hvl_pos, mul_comm]; exact hOe
        refine h1.trans_eq ?_
        have h2 : ((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ * |l| = (|l| / ν) ^ (1 / 2 : ℝ) := by
          rw [abs_mul, abs_of_pos hν0, Real.mul_rpow hν0.le hl_pos.le, Real.div_rpow hl_pos.le hν0.le,
            mul_inv, mul_assoc]
          have h3 : (|l| ^ (1 / 2 : ℝ))⁻¹ * |l| = |l| ^ (1 / 2 : ℝ) := by
            calc (|l| ^ (1 / 2 : ℝ))⁻¹ * |l| = |l| ^ (-(1 / 2 : ℝ)) * |l| ^ (1 : ℝ) := by
                  rw [Real.rpow_one, Real.rpow_neg hl_pos.le]
              _ = |l| ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hl_pos]; norm_num
          rw [h3, inv_mul_eq_div]
        calc ((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ * (hCWZ.C_cwz * |l| * At1 ^ (-(3 / 2 : ℝ)))
            = hCWZ.C_cwz * (((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ * |l|) * At1 ^ (-(3 / 2 : ℝ)) := by ring
          _ = hCWZ.C_cwz * (|l| / ν) ^ (1 / 2 : ℝ) * At1 ^ (-(3 / 2 : ℝ)) := by rw [h2]
      have hAt_Om1e : At1 * radL2Norm Om1e ≤ hCWZ.C_cwz * (|l| / ν) ^ (1 / 3 : ℝ) := by
        have hAt_comb : At1 * At1 ^ (-(3 / 2 : ℝ)) = At1 ^ (-(1 / 2 : ℝ)) := by
          calc At1 * At1 ^ (-(3 / 2 : ℝ)) = At1 ^ (1 : ℝ) * At1 ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = At1 ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hAt1_pos]; norm_num
        have hAt_lo : (|l| / ν) ^ (1 / 3 : ℝ) ≤ At1 := by
          have hinv : (|ν / l|) ^ (1 / 3 : ℝ) = ((|l| / ν) ^ (1 / 3 : ℝ))⁻¹ := by
            rw [← Real.inv_rpow (by positivity), abs_div, abs_of_pos hν0, inv_div]
          rw [hinv] at hcase
          have hp : 0 < (|l| / ν) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
          have h1 := mul_le_mul_of_nonneg_left hcase hp.le
          rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h1
          have hc8_gt1 : 1 ≤ hCWZ.c8⁻¹ := (one_le_inv₀ hCWZ.hc8.1).mpr hCWZ.hc8.2.le
          exact (le_mul_of_one_le_right hp.le hc8_gt1).trans h1
        have hAt_inv : At1 ^ (-(1 / 2 : ℝ)) ≤ (|l| / ν) ^ ((1 / 3 : ℝ) * -(1 / 2 : ℝ)) := by
          rw [Real.rpow_mul (by positivity)]
          exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hAt_lo (by norm_num)
        have hpow : (|l| / ν) ^ (1 / 2 : ℝ) * (|l| / ν) ^ ((1 / 3 : ℝ) * -(1 / 2 : ℝ)) = (|l| / ν) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        calc At1 * radL2Norm Om1e
            ≤ At1 * (hCWZ.C_cwz * (|l| / ν) ^ (1 / 2 : ℝ) * At1 ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hOe_le hAt1_pos.le
          _ = hCWZ.C_cwz * (|l| / ν) ^ (1 / 2 : ℝ) * (At1 * At1 ^ (-(3 / 2 : ℝ))) := by ring
          _ = hCWZ.C_cwz * (|l| / ν) ^ (1 / 2 : ℝ) * At1 ^ (-(1 / 2 : ℝ)) := by rw [hAt_comb]
          _ ≤ hCWZ.C_cwz * (|l| / ν) ^ (1 / 2 : ℝ) * (|l| / ν) ^ ((1 / 3 : ℝ) * -(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hAt_inv (mul_nonneg hC_nn (Real.rpow_nonneg (by positivity) _))
          _ = hCWZ.C_cwz * ((|l| / ν) ^ (1 / 2 : ℝ) * (|l| / ν) ^ ((1 / 3 : ℝ) * -(1 / 2 : ℝ))) := by ring
          _ = hCWZ.C_cwz * (|l| / ν) ^ (1 / 3 : ℝ) := by rw [hpow]
      have hOm_b_tri : radL2Norm Om_b ≤ radL2Norm Om1a + radL2Norm Om1e := by
        rw [radL2Norm_congr hsplit]
        exact radL2Norm_add_le Om1a Om1e (integrableOn_norm_sq_mul_r hOa_c)
          (integrableOn_norm_sq_mul_r hOe_c) (integrableOn_norm_mul_norm_mul_r hOa_c hOe_c)
          (integrableOn_norm_sq_mul_r (hOa_c.add hOe_c))
      have hAt_Om1a : At1 * radL2Norm Om1a ≤ hCWZ.C_cwz * At1 ^ (1 / 2 : ℝ) := by
        have hcomb : At1 * At1 ^ (-(1 / 2 : ℝ)) = At1 ^ (1 / 2 : ℝ) := by
          calc At1 * At1 ^ (-(1 / 2 : ℝ)) = At1 ^ (1 : ℝ) * At1 ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = At1 ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hAt1_pos]; norm_num
        calc At1 * radL2Norm Om1a ≤ At1 * (hCWZ.C_cwz * At1 ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hOa hAt1_pos.le
          _ = hCWZ.C_cwz * (At1 * At1 ^ (-(1 / 2 : ℝ))) := by ring
          _ = hCWZ.C_cwz * At1 ^ (1 / 2 : ℝ) := by rw [hcomb]
      calc hCWZ.C_cwz * cwzATilde l ν lam * radL2Norm Om_b
          ≤ hCWZ.C_cwz * (4 * At1) * (radL2Norm Om1a + radL2Norm Om1e) := by
            have h1 := mul_le_mul_of_nonneg_left hAt_le_At1 hC_nn
            have hnn1 : 0 ≤ hCWZ.C_cwz * (4 * At1) := mul_nonneg hC_nn (by positivity)
            exact mul_le_mul h1 hOm_b_tri (radL2Norm_nonneg _) hnn1
        _ = 4 * hCWZ.C_cwz * (At1 * radL2Norm Om1a + At1 * radL2Norm Om1e) := by ring
        _ ≤ 4 * hCWZ.C_cwz * (hCWZ.C_cwz * At1 ^ (1 / 2 : ℝ) + hCWZ.C_cwz * (|l| / ν) ^ (1 / 3 : ℝ)) := by
            have h4C : 0 ≤ 4 * hCWZ.C_cwz := mul_nonneg (by norm_num) hC_nn
            exact mul_le_mul_of_nonneg_left (add_le_add hAt_Om1a hAt_Om1e) h4C
        _ = 4 * hCWZ.C_cwz ^ 2 * (At1 ^ (1 / 2 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ 4 * hCWZ.C_cwz ^ 2 * (2 * ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hS_bound (by positivity)
        _ = 8 * hCWZ.C_cwz ^ 2 * 1 * ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) := by ring
        _ ≤ (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) *
            ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ge1 (by positivity)) (by positivity)
    · -- Case 2: `(|ν/l|)^{1/3} At1 < c8⁻¹`, Airy regime where `cwzATilde ≤ 4 c8⁻¹ Lairy`
      push Not at hcase
      obtain ⟨Om1a, Om1e, hOa_c, hOe_c, hsplit, hOa, hOe⟩ := hOm_b_info.2.2 hcase
      have hOm_b_tri : radL2Norm Om_b ≤ radL2Norm Om1a + radL2Norm Om1e := by
        rw [radL2Norm_congr hsplit]
        exact radL2Norm_add_le Om1a Om1e (integrableOn_norm_sq_mul_r hOa_c)
          (integrableOn_norm_sq_mul_r hOe_c) (integrableOn_norm_mul_norm_mul_r hOa_c hOe_c)
          (integrableOn_norm_sq_mul_r (hOa_c.add hOe_c))
      have hc8p : 0 < hCWZ.c8⁻¹ := inv_pos.mpr hCWZ.hc8.1
      have hAt1_le_L : At1 ≤ hCWZ.c8⁻¹ * Lairy := by
        have hinv : (|ν / l|) ^ (1 / 3 : ℝ) = ((|l| / ν) ^ (1 / 3 : ℝ))⁻¹ := by
          rw [← Real.inv_rpow (by positivity), abs_div, abs_of_pos hν0, inv_div]
        rw [hinv] at hcase
        have hp : 0 < (|l| / ν) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
        have h1 : At1 ≤ hCWZ.c8⁻¹ * (|l| / ν) ^ (1 / 3 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hcase.le hp.le
          rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hmul
          linarith only [hmul]
        have h2 : (|l| / ν) ^ (1 / 3 : ℝ) ≤ Lairy :=
          Real.rpow_le_rpow (by positivity) (by rw [mul_div_assoc]; linarith [div_pos hl_pos hν0]) (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hc8p.le)
      have hAt_le_L : cwzATilde l ν lam ≤ 4 * hCWZ.c8⁻¹ * Lairy := by
        unfold cwzATilde
        have hc8_gt1 : 1 ≤ hCWZ.c8⁻¹ := (one_le_inv₀ hCWZ.hc8.1).mpr hCWZ.hc8.2.le
        have ha : (‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖) ^ (1 / 2 : ℝ) ≤ At1 :=
          Real.rpow_le_rpow (norm_nonneg _) (by linarith [sq_nonneg l]) (by norm_num)
        have hb : (|l / ν|) ^ (1 / 3 : ℝ) ≤ Lairy := by
          rw [abs_div, abs_of_pos hν0]
          exact Real.rpow_le_rpow (by positivity) (by rw [mul_div_assoc]; linarith [div_pos hl_pos hν0]) (by norm_num)
        have hd : |l| ≤ At1 := by
          have h1 : |l| = (l ^ 2) ^ (1 / 2 : ℝ) := by rw [← sq_abs l, ← Real.rpow_natCast |l| 2, ← Real.rpow_mul hl_pos.le]; norm_num
          rw [h1]; exact Real.rpow_le_rpow (sq_nonneg l) (by linarith [norm_nonneg ((l : ℂ) * (lam - 1) / (ν : ℂ))]) (by norm_num)
        have hb' : (|l / ν|) ^ (1 / 3 : ℝ) ≤ hCWZ.c8⁻¹ * Lairy :=
          hb.trans (le_mul_of_one_le_left hLairy_pos.le hc8_gt1)
        linarith only [ha, hAt1_le_L, hAt1_ge1, hd, hb']
      have hOe_le : radL2Norm Om1e ≤ hCWZ.C_cwz * Lairy ^ (-(1 / 2 : ℝ)) := by
        have h1 : radL2Norm Om1e ≤ ((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ * (hCWZ.C_cwz * ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ)) := by
          rw [inv_mul_eq_div, le_div_iff₀ hvl_pos, mul_comm]; exact hOe
        have h2 : ((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ * (ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ)) = (|l| / ν) ^ (-(1 / 3 : ℝ)) := by
          rw [abs_mul, abs_of_pos hν0, Real.mul_rpow hν0.le hl_pos.le, mul_inv,
            ← Real.rpow_neg hν0.le, ← Real.rpow_neg hl_pos.le, Real.div_rpow hl_pos.le hν0.le]
          calc ν ^ (-(1 / 2 : ℝ)) * |l| ^ (-(1 / 2 : ℝ)) * (ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ))
              = (ν ^ (-(1 / 2 : ℝ)) * ν ^ (5 / 6 : ℝ)) * (|l| ^ (-(1 / 2 : ℝ)) * |l| ^ (1 / 6 : ℝ)) := by ring
            _ = ν ^ (1 / 3 : ℝ) * |l| ^ (-(1 / 3 : ℝ)) := by
                rw [← Real.rpow_add hν0, ← Real.rpow_add hl_pos]; norm_num
            _ = |l| ^ (-(1 / 3 : ℝ)) / ν ^ (-(1 / 3 : ℝ)) := by
                rw [Real.rpow_neg hν0.le, div_inv_eq_mul, mul_comm]
        have hL_ge : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ Lairy ^ (1 / 2 : ℝ) := by
          have h4 : (4 : ℝ) ≤ 2 * |l| / ν := by rw [mul_div_assoc]; linarith [hnu.2.2.2.2]
          have hL4 : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ Lairy := Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
          have h1' := Real.rpow_le_rpow (by positivity) hL4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul (by norm_num)] at h1'
          have h2eq : (2 : ℝ) ^ (1 / 3 : ℝ) = (4 : ℝ) ^ ((1 / 3 : ℝ) * (1 / 2 : ℝ)) := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num
          rwa [← h2eq] at h1'
        have h5 : (|l| / ν) ^ (-(1 / 3 : ℝ)) ≤ Lairy ^ (-(1 / 2 : ℝ)) := by
          have hL_eq : (|l| / ν) ^ (-(1 / 3 : ℝ)) = 2 ^ (1 / 3 : ℝ) * Lairy ^ (-(1 : ℝ)) := by
            dsimp only [Lairy]
            rw [mul_div_assoc, Real.mul_rpow zero_le_two (by positivity), Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity)]
            norm_num
            rw [← mul_assoc, ← Real.rpow_add two_pos]; norm_num
          rw [hL_eq]
          have hstep : 2 ^ (1 / 3 : ℝ) * Lairy ^ (-(1 : ℝ)) ≤ Lairy ^ (1 / 2 : ℝ) * Lairy ^ (-(1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hL_ge (Real.rpow_nonneg hLairy_pos.le _)
          refine hstep.trans_eq ?_
          rw [← Real.rpow_add hLairy_pos]; norm_num
        calc radL2Norm Om1e
            ≤ hCWZ.C_cwz * (((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ * (ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ))) := h1.trans_eq (by ring)
          _ = hCWZ.C_cwz * (|l| / ν) ^ (-(1 / 3 : ℝ)) := by rw [h2]
          _ ≤ hCWZ.C_cwz * Lairy ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h5 hC_nn
      have hL_half_le : Lairy ^ (1 / 2 : ℝ) ≤ (|l| / ν) ^ (1 / 3 : ℝ) := by
        have h2_le : 2 * |l| / ν ≤ (|l| / ν) ^ 2 := by rw [mul_div_assoc]; nlinarith only [hnu.2.2.2.2]
        have h1 : Lairy ^ (1 / 2 : ℝ) = (2 * |l| / ν) ^ (1 / 6 : ℝ) := by
          dsimp only [Lairy]; rw [← Real.rpow_mul (by positivity)]; norm_num
        rw [h1]
        have h2 := Real.rpow_le_rpow (by positivity) h2_le (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [← Real.rpow_natCast (|l| / ν) 2, ← Real.rpow_mul (by positivity)] at h2
        norm_num at h2; exact h2
      have hL_comb : Lairy * Lairy ^ (-(1 / 2 : ℝ)) = Lairy ^ (1 / 2 : ℝ) := by
        calc Lairy * Lairy ^ (-(1 / 2 : ℝ)) = Lairy ^ (1 : ℝ) * Lairy ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = Lairy ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hLairy_pos]; norm_num
      have hsum_ge : (|l| / ν) ^ (1 / 3 : ℝ) ≤
          (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ) := by
        have ha : 0 ≤ (|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
        have hb : 0 ≤ |l| ^ (1 / 2 : ℝ) := Real.rpow_nonneg hl_pos.le _
        linarith
      calc hCWZ.C_cwz * cwzATilde l ν lam * radL2Norm Om_b
          ≤ hCWZ.C_cwz * (4 * hCWZ.c8⁻¹ * Lairy) * (hCWZ.C_cwz * Lairy ^ (-(1 / 2 : ℝ)) + hCWZ.C_cwz * Lairy ^ (-(1 / 2 : ℝ))) := by
            have h1 := mul_le_mul_of_nonneg_left hAt_le_L hC_nn
            have h2 : radL2Norm Om_b ≤ hCWZ.C_cwz * Lairy ^ (-(1 / 2 : ℝ)) + hCWZ.C_cwz * Lairy ^ (-(1 / 2 : ℝ)) :=
              hOm_b_tri.trans (add_le_add hOa hOe_le)
            have hnn1 : 0 ≤ hCWZ.C_cwz * (4 * hCWZ.c8⁻¹ * Lairy) := mul_nonneg hC_nn (by positivity)
            exact mul_le_mul h1 h2 (radL2Norm_nonneg _) hnn1
        _ = 8 * hCWZ.C_cwz ^ 2 * hCWZ.c8⁻¹ * (Lairy * Lairy ^ (-(1 / 2 : ℝ))) := by ring
        _ = 8 * hCWZ.C_cwz ^ 2 * hCWZ.c8⁻¹ * Lairy ^ (1 / 2 : ℝ) := by rw [hL_comb]
        _ ≤ (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) *
            ((|l| * ‖lam‖ / ν) ^ (1 / 4 : ℝ) + (|l| / ν) ^ (1 / 3 : ℝ) + 1 + |l| ^ (1 / 2 : ℝ)) := by
            have hnn_c : 0 ≤ 8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹ := by
              have : 0 ≤ max (1 : ℝ) hCWZ.c8⁻¹ := le_trans zero_le_one (le_max_left _ _)
              positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hM_ge_c8 (by positivity))
              (hL_half_le.trans hsum_ge) (Real.rpow_nonneg hLairy_pos.le _) hnn_c
  -- Step 3: Apply `axi_wall_deriv_bounds`, `prop_3_7_axi_cancellation`, and `prop_2_6_vel_recovery_axi`
  obtain ⟨J, hJc, hJb, hJ⟩ := h7.2.2
  have hbd_J := axi_wall_deriv_bounds hJc hJb hOmart_s
    (hJ Om_art W2_art hOmart_s hW2art_s (fun r hr => (hart r hr).2) hW2zero)
  have hbd1 : ‖deriv W2_art 1‖ ≤ hCWZ.C_cwz * (ν ^ (-(1 / 6 : ℝ)) * |l| ^ (-(5 / 6 : ℝ))) * radL2Norm G_th := by
    have h1 : ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om_art r‖ ≤ hCWZ.C_cwz * radL2Norm G_th := by
      have ha : 0 ≤ ((|ν * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) * radL2Norm Om_art :=
        mul_nonneg (by positivity) (radL2Norm_nonneg _)
      linarith only [hdir, ha]
    have hp : 0 < ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) := by positivity
    have h2 : ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om_art r‖ ≤ (ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ))⁻¹ * (hCWZ.C_cwz * radL2Norm G_th) := by
      rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]; exact h1
    refine hbd_J.1.trans (h2.trans_eq ?_)
    rw [mul_inv, ← Real.rpow_neg hν0.le, ← Real.rpow_neg hl_pos.le]; ring
  have hbd2 : ((|ν * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) * ‖deriv W2_art 1‖ ≤
      hCWZ.C_cwz * radL2Norm G_th := by
    have h1 : ‖deriv W2_art 1‖ ≤ radL2Norm Om_art := hbd_J.2.trans (by linarith [radL2Norm_nonneg Om_art])
    have hint_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om_art r‖ :=
      setIntegral_nonneg measurableSet_Ioo (fun r _ => by positivity)
    have h2 : ((|ν * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) * radL2Norm Om_art ≤
        hCWZ.C_cwz * radL2Norm G_th := by
      have hterm2_nn : 0 ≤ ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om_art r‖ := by positivity
      linarith only [hdir, hterm2_nn]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  have hβ0_om : ‖β0‖ * radL2Norm Om_b ≤ (hCWZ.C_cwz * cwzATilde l ν lam * radL2Norm Om_b) * ‖deriv W2_art 1‖ := by
    have hmul : ‖β0‖ * ‖deriv W2_b 1‖ = ‖deriv W2_art 1‖ := by rw [← norm_mul, hβ0_eq, norm_neg]
    have hstep : ‖β0‖ * (hCWZ.C_cwz⁻¹ * (cwzATilde l ν lam)⁻¹) ≤ ‖deriv W2_art 1‖ :=
      (mul_le_mul_of_nonneg_left hOm_b_info.1 (norm_nonneg β0)).trans_eq hmul
    have hβ0_le : ‖β0‖ ≤ hCWZ.C_cwz * cwzATilde l ν lam * ‖deriv W2_art 1‖ := by
      have heq : ‖β0‖ = (‖β0‖ * (hCWZ.C_cwz⁻¹ * (cwzATilde l ν lam)⁻¹)) * (hCWZ.C_cwz * cwzATilde l ν lam) := by
        field_simp [hC_pos.ne', hAt_pos.ne']
      rw [heq]; exact (mul_le_mul_of_nonneg_right hstep (mul_nonneg hC_nn hAt_pos.le)).trans_eq (by ring)
    calc ‖β0‖ * radL2Norm Om_b ≤ (hCWZ.C_cwz * cwzATilde l ν lam * ‖deriv W2_art 1‖) * radL2Norm Om_b :=
          mul_le_mul_of_nonneg_right hβ0_le (radL2Norm_nonneg _)
      _ = (hCWZ.C_cwz * cwzATilde l ν lam * radL2Norm Om_b) * ‖deriv W2_art 1‖ := by ring
  have hcancel := prop_3_7_axi_cancellation hlmin hl_ge hν0 hν1 lam
    (mul_pos (mul_pos (by norm_num) (pow_pos hC_pos 2))
      (lt_of_lt_of_le one_pos (le_max_left _ _)))
    hC_pos
    (radL2Norm_nonneg G_th) (norm_nonneg _)
    (mul_nonneg (mul_nonneg hC_nn hAt_pos.le) (radL2Norm_nonneg _))
    hβ0_om hAt_norm_le hbd1 hbd2
  -- Add `radL2Norm Om_art` and apply `prop_2_6_vel_recovery_axi`
  have hOm_art_le : radL2Norm Om_art ≤ (hCWZ.C_cwz * C_l) * ν ^ (-(5 / 8 : ℝ)) * radL2Norm G_th := by
    have hint_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om_art r‖ :=
      setIntegral_nonneg measurableSet_Ioo (fun r _ => by positivity)
    have h1 : (|ν * l|) ^ (1 / 2 : ℝ) * radL2Norm Om_art ≤ hCWZ.C_cwz * radL2Norm G_th := by
      have ha : 0 ≤ (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) * radL2Norm Om_art :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (radL2Norm_nonneg _)
      have hb : 0 ≤ ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖Om_art r‖ := by positivity
      linarith only [hdir, ha, hb]
    have hnu58 : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(5 / 8 : ℝ)) := rpow_neg_le_rpow_neg hν0 hν1 (by norm_num)
    have hCG_nn : 0 ≤ hCWZ.C_cwz * radL2Norm G_th := mul_nonneg hC_nn (radL2Norm_nonneg _)
    calc radL2Norm Om_art ≤ ((|ν * l|) ^ (1 / 2 : ℝ))⁻¹ * (hCWZ.C_cwz * radL2Norm G_th) := by
          rw [inv_mul_eq_div, le_div_iff₀ hvl_pos, mul_comm]; exact h1
      _ ≤ (C_l * ν ^ (-(1 / 2 : ℝ))) * (hCWZ.C_cwz * radL2Norm G_th) :=
          mul_le_mul_of_nonneg_right hvl_inv hCG_nn
      _ ≤ (C_l * ν ^ (-(5 / 8 : ℝ))) * (hCWZ.C_cwz * radL2Norm G_th) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnu58 hCl_nn) hCG_nn
      _ = (hCWZ.C_cwz * C_l) * ν ^ (-(5 / 8 : ℝ)) * radL2Norm G_th := by ring
  have hOm1_le : radL2Norm Om1 ≤ (hCWZ.C_cwz * C_l +
      4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l) * ν ^ (-(5 / 8 : ℝ)) * radL2Norm G_th := by
    rw [radL2Norm_congr hOm1_eq]
    have hadd := radL2Norm_add_le Om_art (fun r => β0 * Om_b r)
      (integrableOn_norm_sq_mul_r hOmart_s.1)
      (integrableOn_norm_sq_mul_r (continuousOn_const.mul hOmb_s.1))
      (integrableOn_norm_mul_norm_mul_r hOmart_s.1 (continuousOn_const.mul hOmb_s.1))
      (integrableOn_norm_sq_mul_r (hOmart_s.1.add (continuousOn_const.mul hOmb_s.1)))
    rw [radL2Norm_smul_eq] at hadd
    dsimp only [C_l] at hOm_art_le ⊢
    linarith only [hadd, hOm_art_le, hcancel]
  have hrec := prop_2_6_vel_recovery_axi hl_ne (modeHatR Lz u 0 k) Om1 (modeHatZ Lz u 0 k)
    ⟨integrableOn_norm_sq_mul_r hur0_s.2.1, hurr0_bc.integrableOn_norm_sq_mul_r,
     integrableOn_norm_sq_mul_r hur0_s.1⟩
    (integrableOn_norm_sq_mul_r hOm1_s.1)
    (integrableOn_norm_mul_norm_mul_r hOm1_s.1 hur0_s.1)
    hmer_coerc hmer_z
  have h1l_ge : |l| ≤ Real.sqrt (1 + l ^ 2) := by
    rw [← Real.sqrt_sq hl_pos.le, sq_abs]; exact Real.sqrt_le_sqrt (by linarith only [])
  have hsum_rec : |l| * (radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k)) ≤
      2 * |l|⁻¹ * radL2Norm Om1 := by
    have h1 : |l| * radL2Norm (modeHatR Lz u 0 k) ≤ |l|⁻¹ * radL2Norm Om1 := by
      have hdiv : |l| / (1 + l ^ 2) ≤ |l|⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hl_pos, ← sq, sq_abs]
        linarith only []
      calc |l| * radL2Norm (modeHatR Lz u 0 k) ≤ |l| * ((1 / (1 + l ^ 2)) * radL2Norm Om1) :=
            mul_le_mul_of_nonneg_left hrec.2.1 hl_pos.le
        _ = (|l| / (1 + l ^ 2)) * radL2Norm Om1 := by ring
        _ ≤ |l|⁻¹ * radL2Norm Om1 := mul_le_mul_of_nonneg_right hdiv (radL2Norm_nonneg _)
    have h2 : |l| * radL2Norm (modeHatZ Lz u 0 k) ≤ |l|⁻¹ * radL2Norm Om1 := by
      have hdiv : 1 / Real.sqrt (1 + l ^ 2) ≤ |l|⁻¹ := by
        rw [one_div]; exact inv_anti₀ hl_pos h1l_ge
      calc |l| * radL2Norm (modeHatZ Lz u 0 k) ≤ |l| * ((1 / (|l| * Real.sqrt (1 + l ^ 2))) * radL2Norm Om1) :=
            mul_le_mul_of_nonneg_left hrec.2.2 hl_pos.le
        _ = (1 / Real.sqrt (1 + l ^ 2)) * radL2Norm Om1 := by field_simp [hl_pos.ne']
        _ ≤ |l|⁻¹ * radL2Norm Om1 := mul_le_mul_of_nonneg_right hdiv (radL2Norm_nonneg _)
    linarith only [h1, h2]
  refine ⟨huth, fun hfH1 => ?_⟩
  have hdz_axi : |l| * (radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k)) ≤
      C_axi * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k := by
    have hG_inv : |l|⁻¹ * radL2Norm G_th ≤ hPDE.C_pde * modeNormH1 Lz f 0 k := by
      rw [inv_mul_eq_div, div_le_iff₀ hl_pos]
      have hG := hmer_F1 (Or.inl hfH1)
      linarith only [hG]
    have hcoeff_nn : 0 ≤ 2 * (hCWZ.C_cwz * C_l + 4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l) *
        ν ^ (-(5 / 8 : ℝ)) :=
      mul_nonneg (mul_nonneg zero_le_two
        (add_nonneg (mul_nonneg hC_nn hCl_nn)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_trans zero_le_one (le_max_left _ _)))) hC_nn) hCl_nn)))
        (Real.rpow_nonneg hν0.le _)
    calc |l| * (radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k))
        ≤ 2 * |l|⁻¹ * radL2Norm Om1 := hsum_rec
      _ ≤ 2 * |l|⁻¹ * ((hCWZ.C_cwz * C_l + 4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l) *
          ν ^ (-(5 / 8 : ℝ)) * radL2Norm G_th) := mul_le_mul_of_nonneg_left hOm1_le (by positivity)
      _ = 2 * (hCWZ.C_cwz * C_l + 4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l) *
          ν ^ (-(5 / 8 : ℝ)) * (|l|⁻¹ * radL2Norm G_th) := by ring
      _ ≤ 2 * (hCWZ.C_cwz * C_l + 4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l) *
          ν ^ (-(5 / 8 : ℝ)) * (hPDE.C_pde * modeNormH1 Lz f 0 k) :=
          mul_le_mul_of_nonneg_left hG_inv hcoeff_nn
      _ = C_axi * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k := by dsimp only [C_axi]; ring
  have hl_inv_le : |l|⁻¹ ≤ C_l := by
    rw [← Real.rpow_neg_one]; exact neg_rpow_le_max_one hlmin hl_ge (by norm_num) (by norm_num)
  have hrz_axi : radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k) ≤
      (C_l * C_axi) * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k := by
    calc radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k)
        = |l|⁻¹ * (|l| * (radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k))) := by
          field_simp [hl_pos.ne']
      _ ≤ C_l * (C_axi * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k) :=
          mul_le_mul hl_inv_le hdz_axi (mul_nonneg hl_pos.le (add_nonneg (radL2Norm_nonneg _) (radL2Norm_nonneg _))) hCl_nn
      _ = (C_l * C_axi) * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k := by ring
  exact ⟨hdz_axi, hrz_axi⟩

end PipePoiseuille
