-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StreakRate
public import PipePoiseuille.Defs.Products
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Stationary Stokes estimates for both the pipe and disk

In the roll estimate the H² to L∞ embedding puts the H² norm on the
advecting factor. Small H¹ data suffice to absorb that term directly.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

theorem elliptic_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K ν μ D V A L H Y : ℝ} (hk : 0 ≤ K) (hm : 0 ≤ μ)
    (h : EllipticTest E K ν μ D V A L H Y) :
    ν * Y ≤ K ^ 2 * (D + μ * V + A + 2 * L + H) := by
  obtain ⟨dt,v,adv,lift,f,S,hS,hy,hd,hv,ha,hl,hf⟩ := h
  rw [hS] at hy
  have h₁ := norm_add_le (-dt) (μ • v)
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm] at h₁
  have h₂ := (norm_sub_le (-dt + μ • v) adv).trans (add_le_add h₁ ha)
  have h₃ := (norm_add_le (-dt + μ • v - adv) ((2 : ℝ) • lift)).trans (add_le_add h₂ le_rfl)
  rw [norm_smul] at h₃
  norm_num at h₃
  refine hy.trans ?_
  rw [sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk
  exact (norm_add_le _ f).trans (by linarith only [h₃, hd, mul_le_mul_of_nonneg_left hv hm, hl, hf])

theorem elliptic_pipe {K C ν μ D V A H Y : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hk : 1 ≤ K) (hc : 4 * K ^ 2 ≤ C) (hm : 0 ≤ μ) (hm1 : μ ≤ 1)
    (hd : 0 ≤ D) (hv : 0 ≤ V) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (w : EllipticTest E K ν μ D V A V H Y) : ν * Y ≤ C * (D + A + V + H) := by
  refine (elliptic_bound (zero_le_one.trans hk) hm w).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity)))
  have h : D + μ * V + A + 2 * V + H ≤ 4 * (D + A + V + H) := by
    linarith only [hd, ha, hh, hv, mul_le_of_le_one_left hv hm1]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg K)).trans_eq (by ring)

lemma disk_constant_bounds {K C δ : ℝ} (h : DiskConstants K C δ) :
    4 * K ^ 2 ≤ C ∧ K ≤ C := by
  have hk := h.1
  have hm : K ≤ 8 * K ^ 3 := by linarith only [hk, le_self_pow₀ hk (by decide : (3 : ℕ) ≠ 0)]
  have hp : K ^ 2 ≤ (8 * K ^ 3) ^ 3 :=
    (show K ^ 2 ≤ K ^ 3 by gcongr; norm_num).trans (by gcongr)
  constructor <;> linarith only [h.2.2, hp, hk, le_self_pow₀ hk (by decide : (2 : ℕ) ≠ 0)]

theorem elliptic_roll {K C δ ν c R U P Y : ℝ} (h : DiskConstants K C δ)
    (hn : 0 < ν) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hr : 0 ≤ R) (hu : 0 ≤ U)
    (hp : 0 ≤ P) (hy : 0 ≤ Y) (hs : R ≤ δ * ν)
    (w : EllipticTest DiskSlice K ν (c * ν) U R (R * Y) 0 P Y) :
    Y ≤ C * (ν ^ (-(1 : ℝ)) * U + R + ν ^ (-(1 : ℝ)) * P) := by
  have hk := h.1
  have hk0 := zero_le_one.trans hk
  have hsm : 2 * K ^ 2 * R ≤ ν := by
    have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8 * K ^ 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_right h.2.1 hn.le
    have h3 := mul_le_mul_of_nonneg_right (show 2 * K ^ 2 ≤ 8 * K ^ 3 by
      linarith only [show K ^ 2 ≤ K ^ 3 by gcongr; norm_num, sq_nonneg K]) hr
    linarith only [h1,h2,h3]
  have hm := mul_le_of_le_one_left hn.le hc1
  have hy' := elliptic_bound hk0 (mul_nonneg hc hn.le) w
  have hcost := mul_le_mul_of_nonneg_right (disk_constant_bounds h).1
    (show 0 ≤ U + ν * R + P by positivity)
  apply le_of_mul_le_mul_left _ hn
  rw [Real.rpow_neg_one,
    show ν * (C * (ν⁻¹ * U + R + ν⁻¹ * P)) = C * (U + ν * R + P) by field_simp]
  linarith only [hy', hcost, mul_le_mul_of_nonneg_right hsm hy,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hr) (sq_nonneg K),
    show 0 ≤ K ^ 2 * (U + ν * R + P) by positivity]

theorem elliptic_roll_H3 {K C δ ν c R U P Y W : ℝ} (h : DiskConstants K C δ)
    (hn : 0 < ν) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hr : 0 ≤ R) (hu : 0 ≤ U)
    (hp : 0 ≤ P) (hw : 0 ≤ W) (hs : R ≤ ν)
    (w : EllipticTest DiskFirst K ν (c * ν) (ν ^ (-(1 / 2 : ℝ)) * U)
      (ν ^ (-(1 / 2 : ℝ)) * R) (ν ^ (-(1 / 2 : ℝ)) * R * W) 0 P Y) :
    Y ≤ C * (ν ^ (-(3 / 2 : ℝ)) * U + ν ^ (-(1 / 2 : ℝ)) * R +
      ν ^ (-(1 / 2 : ℝ)) * W + ν ^ (-(1 : ℝ)) * P) := by
  have main := elliptic_bound (zero_le_one.trans h.1) (mul_nonneg hc hn.le) w
  have he : ν * ν ^ (-(3 / 2 : ℝ)) = ν ^ (-(1 / 2 : ℝ)) := by
    rw [mul_comm, ← Real.rpow_add_one hn.ne']; norm_num
  let m := ν ^ (-(1 / 2 : ℝ))
  have hm : 0 ≤ m := by unfold m; positivity
  have hcost : K ^ 2 ≤ C := by linarith only [(disk_constant_bounds h).1, sq_nonneg K]
  apply le_of_mul_le_mul_left _ hn
  have hmul : ν * (C * (ν ^ (-(3 / 2 : ℝ)) * U + m * R + m * W + ν ^ (-(1 : ℝ)) * P)) =
      C * (m * U + ν * (m * R) + ν * m * W + P) := by
    rw [Real.rpow_neg_one, mul_left_comm, mul_add ν, mul_add ν, mul_add ν, ← mul_assoc ν, he,
      mul_inv_cancel_left₀ hn.ne']
    unfold m
    ring
  rw [hmul]
  refine main.trans (mul_le_mul hcost ?_ (by positivity) ((sq_nonneg K).trans hcost))
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn.le hc1) (mul_nonneg hm hr)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hm) hw
  unfold m at *
  linarith only [h₁,h₂]

theorem axial_time_estimate {Lz T Tmax : ℝ} {u : RealFlow} {u₀ : Space3 → Space3} {pr : ℝ → Space3 → ℝ}
    {K C δ ν R Z P Y : ℝ} (h : DiskConstants K C δ) (hn : 0 < ν)
    (hr : 0 ≤ R) (hz : 0 ≤ Z) (hp : 0 ≤ P)
    (hL : 0 < Lz) (hsol : IsStrongPertNSSolOn Lz ν u₀ Tmax u pr) (hT : T < Tmax)
    (w : StreakRate Lz T u K ν R Z P Y) :
    Y ≤ C * (ν ^ (1 / 2 : ℝ) * Z + ν ^ (-(1 / 2 : ℝ)) * R +
      ν ^ (-(1 / 2 : ℝ)) * R * Z + P) := by
  obtain ⟨a,d,l,w,f,hY,hs,hd,hl,hw,hf⟩ := w
  have hy := hY.le.trans_eq (congrArg norm (physical_streak_rate hL hsol hT hs))
  have h1 := (norm_add_le (ν • d) l).trans (add_le_add le_rfl hl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn] at h1
  have h2 := (norm_sub_le (ν • d + l) w).trans (add_le_add h1 hw)
  have h3 := hy.trans ((norm_sub_le _ f).trans (add_le_add h2 hf))
  have hpow : ν * ν ^ (-(1 / 2 : ℝ)) = ν ^ (1 / 2 : ℝ) := by
    calc ν * ν ^ (-(1 / 2 : ℝ)) = ν ^ (1 : ℝ) * ν ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn]; norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (disk_constant_bounds h).2 (by positivity))
  linarith only [h3, mul_le_mul_of_nonneg_left hd hn.le, congrArg (fun x => K * x * Z) hpow]

end PipePoiseuille
