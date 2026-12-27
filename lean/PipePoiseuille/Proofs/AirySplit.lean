-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Exhaustion of the wall regimes in Remark B.3(b)

Normalize by ν and write Q³ = |l| / ν. A failure of the large-wall
condition forces the wall scale below Q. On the complementary interval
we bound the complex Airy argument directly, including negative l.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille


private lemma large_case {c m Q B X D H : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1 / 5) (_hm : 0 ≤ m) (hQ : 0 < Q)
    (hb : m ≤ B) (hB : B ^ 2 = D + H)
    (hs : X ≤ c * Real.sqrt (m * Q ^ 3)) (hlarge : c⁻¹ ≤ Q⁻¹ * B) :
    X ≤ max (D / 2) (H / 3) := by
  have hqb : Q ≤ B := by
    have h1 : 1 ≤ Q⁻¹ * B := (one_le_inv₀ hc |>.mpr (by linarith)).trans hlarge
    rwa [inv_mul_eq_div, one_le_div hQ] at h1
  have hb0 := hQ.trans_le hqb
  by_contra! hbad
  have hh := max_lt_iff.mp hbad
  have h₁ : B ^ 2 < 5 * c * Real.sqrt (m * Q ^ 3) := by linarith only [hB,hh.1,hh.2,hs]
  have h₂ : 5 * c ≤ 1 := by linarith
  have h₃ : B ^ 2 < Real.sqrt (m * Q ^ 3) :=
    h₁.trans_le (mul_le_of_le_one_left (Real.sqrt_nonneg _) h₂)
  have h₄ := (Real.lt_sqrt (sq_nonneg _)).mp h₃
  have h₅ : m * Q ^ 3 ≤ B * B ^ 3 := by gcongr
  linarith only [h₄,h₅]

private lemma small_case {c m Q B X : ℝ}
    (hc : 0 < c) (hQ : 0 < Q) (hm : 0 ≤ m)
    (hb : m ≤ B) (hs : X ≤ c * Real.sqrt (m * Q ^ 3))
    (hsmall : Q⁻¹ * B < c⁻¹) :
    B ^ 2 / Q ^ 2 ≤ (c⁻¹) ^ 2 ∧ X / Q ^ 2 ≤ Real.sqrt c := by
  rw [inv_mul_eq_div] at hsmall
  have hb0 := hm.trans hb
  have hm' : c * m ≤ Q := by
    rw [← one_div, div_lt_div_iff₀ hQ hc] at hsmall
    linarith only [hsmall,mul_le_mul_of_nonneg_left hb hc.le]
  constructor
  · rw [← div_pow]; gcongr
  · apply (div_le_iff₀ (by positivity)).mpr
    apply hs.trans
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ c * Q ^ 3)]

private lemma airy_scale {ν l Q : ℝ} (hn : 0 < ν) (hl : l ≠ 0) (hQ : 0 < Q)
    (he : Q ^ 3 = |l| / ν) : (2 * |l| / ν) ^ (1 / 3 : ℝ) ≤ 2 * Q := by
  have h : 0 < 2 * |l| / ν := by positivity
  have h₁ : ((2 * |l| / ν) ^ (1 / 3 : ℝ)) ^ 3 = 2 * |l| / ν := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [h₁,mul_pow,he]
  field_simp; linarith only [abs_pos.mpr hl]

private lemma signed_parameter {l : ℝ} (z : ℂ) (hl : l ≠ 0) :
    let w := if 0 < l then z else starRingEnd ℂ z
    ‖w - 1‖ = ‖z - 1‖ ∧ w.im = l * z.im / |l| := by
  intro w
  dsimp only [w]
  split
  · rename_i h
    rw [abs_of_pos h, mul_div_cancel_left₀ _ hl]
    exact ⟨rfl,rfl⟩
  · rename_i h
    rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, Complex.conj_im,
      abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hl)]
    refine ⟨by rw [map_one],?_⟩
    field_simp

private lemma airy_argument_bound {ν l Q m B X : ℝ} {z : ℂ} (hn : 0 < ν) (hl : l ≠ 0) (hQ : 0 < Q)
    (he : Q ^ 3 = |l| / ν) (hb : B ^ 2 = ‖(l : ℂ) * (z - 1)‖ / ν + (m ^ 2 + l ^ 2))
    (hx : X = l * z.im / ν) :
    ‖airyArgument m l ν z‖ ≤ B ^ 2 / Q ^ 2 ∧
    (airyArgument m l ν z).im ≤ max 0 (X / Q ^ 2) := by
  let L := (2 * |l| / ν) ^ (1 / 3 : ℝ)
  let w := if 0 < l then z else starRingEnd ℂ z
  let a := (m ^ 2 + l ^ 2) * ν / (2 * |l|)
  have ha : 0 ≤ a := by unfold a; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hd : L ≤ 2 * Q := airy_scale hn hl hQ he
  obtain ⟨hw,hi⟩ := signed_parameter z hl
  have hq : Q ^ 3 * ν = |l| := (eq_div_iff hn.ne').mp he
  have h0 := abs_pos.mpr hl
  change ‖L • ((w - 1) / 2 - Complex.I * (a : ℂ))‖ ≤ _ ∧
    (L • ((w - 1) / 2 - Complex.I * (a : ℂ))).im ≤ _
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hL).trans ?_
    rw [norm_div, hw, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ha]
    refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
    rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    unfold a
    rw [← hq]
    field_simp
  · have hi' : (L • ((w - 1) / 2 - Complex.I * (a : ℂ))).im = L * (w.im / 2 - a) := by
      simp [Complex.real_smul, Complex.mul_im]
    rw [hi', hi]
    by_cases hx0 : l * z.im / |l| / 2 ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hL (by linarith)).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ ha) hL).trans
      ((mul_le_mul_of_nonneg_right hd (le_of_not_ge hx0)).trans_eq ?_)
    rw [hx, ← hq]
    field_simp

theorem wall_regimes {c m ν l : ℝ} {z : ℂ} (hc : 0 < c) (hc' : c ≤ 1 / 5)
    (hm : 0 ≤ m) (hn : 0 < ν) (hl : l ≠ 0)
    (hs : l * z.im ≤ c * (|ν * m * l|) ^ (1 / 2 : ℝ)) :
    (|ν / l| ^ (1 / 3 : ℝ) * wallScale m l ν z ≥ c⁻¹ → largeWallCase m l ν z) ∧
    (|ν / l| ^ (1 / 3 : ℝ) * wallScale m l ν z < c⁻¹ → airyWallCase c m l ν z) := by
  let Q := (|l| / ν) ^ (1 / 3 : ℝ)
  let D := ‖(l : ℂ) * (z - 1)‖ / ν
  let B := wallScale m l ν z
  let X := l * z.im / ν
  have hq : 0 < Q := by unfold Q; positivity
  have hQ : Q ^ 3 = |l| / ν := by
    unfold Q
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hb0 : 0 ≤ B := by unfold B wallScale; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have hb : B ^ 2 = D + (m ^ 2 + l ^ 2) := by
    unfold B wallScale D
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (by positivity),add_assoc]
  have hmB : m ≤ B := (sq_le_sq₀ hm hb0).mp (by linarith only [hb,hd,sq_nonneg l])
  have hs' : X ≤ c * Real.sqrt (m * Q ^ 3) := by
    refine (div_le_div_of_nonneg_right hs hn.le).trans_eq ?_
    rw [← Real.sqrt_eq_rpow, mul_div_assoc, hQ]
    congr 1
    rw [abs_mul, abs_mul, abs_of_pos hn, abs_of_nonneg hm]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hnorm : |ν / l| ^ (1 / 3 : ℝ) = Q⁻¹ := by
    unfold Q
    rw [abs_div, abs_of_pos hn, ← Real.inv_rpow (by positivity), inv_div]
  rw [hnorm]
  constructor
  · intro h
    have hh := large_case hc hc' hm hq hmB hb hs' h
    unfold largeWallCase
    unfold D X at hh
    rcases le_max_iff.mp hh with hh|hh
    · apply le_max_of_le_left
      field_simp at hh
      linarith only [hh]
    · apply le_max_of_le_right
      field_simp at hh
      linarith only [hh]
  · intro h
    obtain ⟨h₁,h₂⟩ := small_case hc hq hm hmB hs' h
    obtain ⟨ha,hi⟩ := airy_argument_bound hn hl hq hQ hb (show X = l * z.im / ν from rfl)
    exact ⟨ha.trans h₁,hi.trans (max_le (Real.sqrt_nonneg c) h₂)⟩

end PipePoiseuille
