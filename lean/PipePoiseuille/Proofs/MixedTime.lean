-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LowHolder
public import PipePoiseuille.Defs.Disk
public import PipePoiseuille.Proofs.BilinearTime
public import Mathlib.Tactic.Linarith

/-!
# Time interpolation and the low-regularity nonlinear products

Integrating the pointwise Agmon and Gagliardo–Nirenberg bounds gives
the common factor used by the self interaction and both mixed terms.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

private lemma real_signal_sq (v : TimeL2 ℝ) : ‖v‖ ^ 2 = ∫ t : ℝ, ‖v t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

lemma mixed_time {K X Y m : ℝ} (v g b : TimeL2 ℝ)
    (hK : 0 ≤ K) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hm : 0 ≤ m)
    (hg : ‖g‖ ≤ m * X) (hb : ‖b‖ ≤ m * Y)
    (hv : ∀ᵐ t : ℝ, ‖v t‖ ^ 2 ≤ K ^ 2 * (‖g t‖ * ‖b t‖)) :
    ‖v‖ ≤ K * (m * X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
  have hi : Integrable (fun t => ‖g t‖ * ‖b t‖) :=
    (Lp.memLp g).norm.integrable_mul (Lp.memLp b).norm
  have h := integral_mono_ae (signal_integrable_sq v) (hi.const_mul (K ^ 2)) hv
  rw [← real_signal_sq, integral_const_mul] at h
  have hsq := h.trans (mul_le_mul_of_nonneg_left ((time_cauchy_schwarz g b).trans
    (mul_le_mul hg hb (norm_nonneg _) (by positivity))) (sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hx, Real.sq_sqrt hy]
  exact hsq.trans_eq (by ring)

theorem low_products_bound {Lz μ T : ℝ} {u : ℝ → Space3 → Space3}
    {W : TimeL2 (Lp Space3 2 (pipeMeasure Lz))} {K C ν E₀ E₁ R Z F H : ℝ}
    (hn : 0 < ν) (hk : 1 ≤ K) (hc : 2 * K ^ 2 ≤ C)
    (h₀ : 0 ≤ E₀) (h₁ : 0 ≤ E₁) (hr : 0 ≤ R) (hz : 0 ≤ Z)
    {p q r : TimeL2 ℝ} (data : LowSpatial Lz μ T u K ν E₀ E₁ R Z F p q r)
    (hμ : 0 ≤ μ) (hs : ProductSlices Lz μ T u p q r W)
    (hh : H ≤ ‖p‖ + ‖q‖ + ‖r‖) :
    0 ≤ F ∧ F ≤ ν ^ (-(1 / 2 : ℝ)) * (K * (E₀ ^ (1 / 2 : ℝ) * E₁ ^ (3 / 2 : ℝ))) ∧
    H ≤ C * (ν ^ (-(1 / 2 : ℝ)) * E₀ ^ (1 / 2 : ℝ) * E₁ ^ (3 / 2 : ℝ) +
      (R + Z) * ν ^ (-(1 / 2 : ℝ)) * E₀ ^ (1 / 2 : ℝ) * E₁ ^ (1 / 2 : ℝ)) := by
  obtain ⟨g,b,v,d,hg,hb,hp,hphys,hzero,hsp⟩ := data
  have hbound := spatial_holder hμ (zero_le_one.trans hk) hr hz hphys hs hzero
  have ht := (hsp.and hbound).mono fun _ h => And.intro h.1.1 (And.intro h.1.2.1
    (And.intro h.1.2.2 h.2))
  have hk0 := zero_le_one.trans hk
  have hv := mixed_time v g b hk0 h₀ h₁ (by positivity) hg hb (ht.mono fun _ h => h.2.1)
  have hd := mixed_time d g b hk0 h₀ h₁ (by positivity) hg hb (ht.mono fun _ h => h.2.2.1)
  have hp' : ‖p‖ ≤ E₁ * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht] with t ht'
    exact ht'.2.2.2.1.trans ((mul_le_mul_of_nonneg_left ht'.1 (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hq : ‖q‖ ≤ K * (R + Z) * ‖d‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul (ht.mono fun _ h => h.2.2.2.2.1)
  have hr' : ‖r‖ ≤ K * (R + Z) * ‖v‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul (ht.mono fun _ h => h.2.2.2.2.2)
  have hpow : E₁ ^ (3 / 2 : ℝ) = E₁ * E₁ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' h₁ (by norm_num), Real.rpow_one]
  have hself := hp'.trans (mul_le_mul_of_nonneg_left hv h₁)
  rw [hp,hpow]
  refine ⟨norm_nonneg _, hself.trans_eq (by ring), ?_⟩
  have hk2 : K ≤ C := (le_self_pow₀ hk (by decide : (2 : ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans hc)
  have hqr := add_le_add (hq.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
    (hr'.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
  have hself' := mul_le_mul_of_nonneg_right hk2
    (by positivity : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * E₀ ^ (1 / 2 : ℝ) * (E₁ * E₁ ^ (1 / 2 : ℝ)))
  have hmix := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (R + Z) * ν ^ (-(1 / 2 : ℝ)) * E₀ ^ (1 / 2 : ℝ) * E₁ ^ (1 / 2 : ℝ))
  linarith only [hh, hself, hqr, hself', hmix]

end PipePoiseuille
