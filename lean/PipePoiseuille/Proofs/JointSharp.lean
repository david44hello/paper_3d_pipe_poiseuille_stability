-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointBootstrap

/-! Removing the positive comparison amplitude, including vanishing initial data. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


private lemma close_amplitude {d r y K : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hs : d ≤ r)
    (hk : 0 < K) (h : ∀ A : ℝ, d ≤ A → 0 < A → A ≤ r → y ≤ K*A) : y ≤ K*d := by
  rcases hd.eq_or_lt with e | hpos
  · rw [← e, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let a := min (ε / K) r
    have ha : 0 < a := lt_min (div_pos hε hk) hr
    exact (h a (e.symm.le.trans ha.le) ha (min_le_right _ _)).trans
      ((le_div_iff₀' hk).mp (min_le_left _ _))
  · exact h d le_rfl hpos hs

def JointEnergy (p : JointRegime) (Lz ν σ C d : ℝ) (u : RealFlow) (T : ℝ) : Prop :=
  jointE0 Lz ν σ u T ≤ C * ν ^ (-p.a₀) * d ∧
  jointE1 Lz ν σ u T ≤ C * ν ^ (-p.a₁) * d ∧
  zeroRollEnergy Lz ν c0Const u T ≤ 2*C^3*d ∧
  zeroStreakEnergy Lz ν c0Const u T ≤ 2*C^3*ν^(-(1:ℝ))*d

theorem joint_energy {Lz ν σ Tmax D d : ℝ} {p : JointRegime} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    (hD : 0 ≤ D) (hd : normH1Pipe Lz u₀ ≤ d)
    (hsmall : d ≤ jointSmall (jointCost Lz hL HL D) (δ_low Lz hL HL) * ν ^ p.b)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (lin : JointLinear p Lz ν σ D d u Tmax)
    {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) Tmax) :
    JointEnergy p Lz ν σ (jointCost Lz hL HL D) d u T := by
  let C := jointCost Lz hL HL D
  let r := jointSmall C (δ_low Lz hL HL) * ν ^ p.b
  have hc : 1 ≤ C := jointCost_one hL HL D
  have hc' : 0 < jointCost Lz hL HL D := one_pos.trans_le hc
  have hr : 0 < r := mul_pos (jointSmall_pos hc (δ_low_pos Lz hL HL)) (Real.rpow_pos_of_pos hn _)
  have hd' := (normH1Pipe_nonneg _ _).trans hd
  have hb (A : ℝ) (ha : d ≤ A) (hp : 0 < A) (hsr : A ≤ r) :=
    joint_bootstrap hL HL hn hn1 hs hD hd ha hp hsr sol lin T ht
  refine ⟨close_amplitude hd' hr hsmall (by positivity) ?_,
    close_amplitude hd' hr hsmall (by positivity) ?_,
    close_amplitude hd' hr hsmall (by positivity) ?_,
    close_amplitude hd' hr hsmall (by positivity) ?_⟩
  · exact fun A ha hp hsr => (hb A ha hp hsr).1
  · exact fun A ha hp hsr => (hb A ha hp hsr).2.1
  · exact fun A ha hp hsr => (hb A ha hp hsr).2.2.1
  · exact fun A ha hp hsr => (hb A ha hp hsr).2.2.2.1

def jointOut (Lz C : ℝ) := (1 + Real.sqrt Lz) * (3 * (2*C^3))

lemma jointOut_ge {C Lz : ℝ} (hc : 1 ≤ C) : 2*C^3 ≤ jointOut Lz C := by
  have hC := one_pos.trans_le hc
  unfold jointOut
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 3)).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

lemma joint_sum {Lz ν C d x r z a b : ℝ}
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hc : 1 ≤ C) (hd : 0 ≤ d)
    (hab : a ≤ b) (hb : 1 ≤ b)
    (hx : x ≤ C * ν ^ (-a) * d)
    (hr : r ≤ 2*C^3*d) (hz : z ≤ 2*C^3*ν^(-(1:ℝ))*d) :
    (1 + Real.sqrt Lz) * (x + r + z) ≤ jointOut Lz C * ν ^ (-b) * d := by
  have hC := one_pos.trans_le hc
  have hv : ν ^ (-a) ≤ ν ^ (-b) := Real.rpow_le_rpow_of_exponent_ge hn hn1 (neg_le_neg hab)
  have hw : ν ^ (-(1:ℝ)) ≤ ν ^ (-b) :=
    Real.rpow_le_rpow_of_exponent_ge hn hn1 (neg_le_neg hb)
  have h1 : 1 ≤ ν ^ (-b) := rpow_one_le_of_nonpos hn hn1 (by linarith only [hb])
  let m := 2*C^3*ν ^ (-b)*d
  have hx' : x ≤ m := hx.trans (by unfold m; have := jointCost_le_cube hc; gcongr)
  have hr' : r ≤ m := hr.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) h1) hd)
  have hz' : z ≤ m := hz.trans (by unfold m; gcongr)
  calc
    _ ≤ (1 + Real.sqrt Lz) * (m + m + m) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx' hr') hz') (by positivity)
    _ = _ := by unfold m jointOut; ring

lemma joint_unweight {x τ K d : ℝ} (h : Real.exp τ * x ≤ K * d) :
    x ≤ K * Real.exp (-τ) * d := by
  have he := mul_le_mul_of_nonneg_left h (Real.exp_pos (-τ)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at he
  exact he.trans_eq (by ring)

end PipePoiseuille
