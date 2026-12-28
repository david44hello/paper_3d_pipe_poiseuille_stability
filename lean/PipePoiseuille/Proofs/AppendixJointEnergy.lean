-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointPhysical
public import PipePoiseuille.Proofs.JointRegime

/-!
# Appendix E.8, the four energies on a common time interval

Here r = b - k - 1/2. The separate roll and streak estimates retain just the
loss when r is negative. The last estimate is the combined bound in the paper.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set

structure AppendixJointBounds (ν C d a₀ a₁ r X Y R Z : ℝ) : Prop where
  e₀ : X ≤ C * ν ^ (-a₀) * d
  e₁ : Y ≤ C * ν ^ (-a₁) * d
  roll : R ≤ C * ν ^ (min 0 r) * d
  streak : Z ≤ C * ν ^ (min 0 r - 1) * d
  mean : ν * Z + R ≤ C * (1 + ν ^ r) * d

def AppendixJointEnergy (Lz ν σ C d a₀ a₁ r : ℝ) (u : RealFlow) (T : ℝ) : Prop :=
  AppendixJointBounds ν C d a₀ a₁ r (jointE0 Lz ν σ u T) (jointE1 Lz ν σ u T)
    (zeroRollEnergy Lz ν c0Const u T) (zeroStreakEnergy Lz ν c0Const u T)

namespace AppendixJoint

variable {Lz ν σ C d a₀ a₁ r T : ℝ} {u : RealFlow}

private lemma zero_time (g : ℝ → ℝ) : timeL2 0 g = 0 := by
  simp [timeL2, timeLp]

private lemma trace_le {x y : ℝ} (_hn : 0 < ν) (hx : 0 ≤ x)
    (g : ℝ → ℝ) (h : x ≤ y) :
    Real.sqrt (x ^ 2 + ν * timeL2 0 g ^ 2) ≤ y := by
  simpa [zero_time, Real.sqrt_sq hx] using h

/-- At T = 0 all the integral parts vanish. Compare the traces with the
energies on [0,1], allowing a factor two for the normalization of E₀. -/
private lemma at_zero {u₀ : Space3 → Space3} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hn : 0 < ν) (hc : 0 ≤ c0Const)
    (hg : IsGlobalStrongPertNSSol Lz ν u₀ u P) :
    jointE0 Lz ν σ u 0 ≤ 2 * jointE0 Lz ν σ u 1 ∧
    jointE1 Lz ν σ u 0 ≤ jointE1 Lz ν σ u 1 ∧
    zeroRollEnergy Lz ν c0Const u 0 ≤ zeroRollEnergy Lz ν c0Const u 1 ∧
    zeroStreakEnergy Lz ν c0Const u 0 ≤ zeroStreakEnergy Lz ν c0Const u 1 := by
  have sol := hg 2 (by norm_num)
  have ht : (1:ℝ) ∈ Ioo (0:ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨h₀,_,h₁,_⟩ := joint_fluctuation_bounds (σ := σ) hL hn sol ht
  have hm := (zeroRollEnergy_properties hL hn hc sol).2.2
  have he := h₀ 0 h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => unfold jointE0
    simp only [Icc_self, image_singleton, csSup_singleton, zero_time, zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero, add_zero]
    have aux {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : Real.sqrt (2*x^2) ≤ 2*y := by
      apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (hx.trans h))
      rw [Real.sq_sqrt (by positivity)]
      linarith only [pow_le_pow_left₀ hx h 2, sq_nonneg x]
    exact aux (normL2Pipe_nonneg _ _) he
  · unfold jointE1
    simp only [Icc_self, image_singleton, csSup_singleton]
    exact trace_le hn (normH1Pipe_nonneg _ _) _ (h₁ 0 h0)
  · unfold zeroRollEnergy
    simp only [Icc_self, image_singleton, csSup_singleton]
    exact trace_le hn (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) _
      (hm.1 1 ht 0 h0)
  · unfold zeroStreakEnergy
    simp only [Icc_self, image_singleton, csSup_singleton]
    exact trace_le hn (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) _
      (hm.2 1 ht 0 h0)

/-- Convert four positive-time bounds into one uniform estimate on every
closed finite interval, with one constant for all components. -/
theorem pack {u₀ : Space3 → Space3} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hn : 0 < ν) (hc : 0 ≤ c0Const) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hg : IsGlobalStrongPertNSSol Lz ν u₀ u P)
    (h : ∀ T > 0, jointE0 Lz ν σ u T ≤ C * ν ^ (-a₀) * d ∧
      jointE1 Lz ν σ u T ≤ C * ν ^ (-a₁) * d ∧
      zeroRollEnergy Lz ν c0Const u T ≤ C * ν ^ (min 0 r) * d ∧
      ν * zeroStreakEnergy Lz ν c0Const u T ≤ C * ν ^ (min 0 r) * d) :
    ∀ T ≥ 0, AppendixJointEnergy Lz ν σ (2*C) d a₀ a₁ r u T := by
  intro T hT
  have aux : jointE0 Lz ν σ u T ≤ 2 * (C * ν ^ (-a₀) * d) ∧
      jointE1 Lz ν σ u T ≤ C * ν ^ (-a₁) * d ∧
      zeroRollEnergy Lz ν c0Const u T ≤ C * ν ^ (min 0 r) * d ∧
      ν * zeroStreakEnergy Lz ν c0Const u T ≤ C * ν ^ (min 0 r) * d := by
    rcases hT.eq_or_lt with e | hp
    · subst T
      obtain ⟨x,y,a,b⟩ := at_zero (σ := σ) hL hn hc hg
      obtain ⟨hx,hy,ha,hb⟩ := h 1 one_pos
      exact ⟨x.trans (mul_le_mul_of_nonneg_left hx (by norm_num)), y.trans hy, a.trans ha,
        (mul_le_mul_of_nonneg_left b hn.le).trans hb⟩
    · obtain ⟨hx,hy,ha,hb⟩ := h T hp
      exact ⟨hx.trans (le_mul_of_one_le_left (by positivity) (by norm_num)),hy,ha,hb⟩
  obtain ⟨hx,hy,ha,hb⟩ := aux
  have hCC : C ≤ 2*C := by linarith only [hC]
  have hm : ν ^ (min 0 r) ≤ 1 + ν ^ r := by
    rcases le_total (0:ℝ) r with hr | hr
    · rw [min_eq_left hr, Real.rpow_zero]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hr]
      exact le_add_of_nonneg_left zero_le_one
  refine ⟨hx.trans_eq (by ring), hy.trans (by gcongr), ha.trans (by gcongr), ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hn).mp
    calc
      _ ≤ 2*C * ν ^ (min 0 r) * d := hb.trans (by gcongr)
      _ = ν * (2*C * ν ^ (min 0 r - 1) * d) := by
        rw [Real.rpow_sub hn, Real.rpow_one]
        field_simp
  · have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC) hd
    linarith only [ha, hb, hm']

end AppendixJoint
end PipePoiseuille
