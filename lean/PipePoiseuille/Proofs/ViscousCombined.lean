-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Theorem11

/-!
# Appendix E.3. Combined artificial solution

We compare fourth powers to bound both coefficients of the error force uniformly
in the complex spectral parameter. All estimates before the CWZ application
allow real angular frequencies. The bounds on products with the force remain
valid when its norm vanishes.

`combined_cwz` uses the existing CWZ estimates with `C = cwz.C_cwz`. The
constant for the wall multiplier is `C²`, and the error force costs `4 C`.
The two contributions cost at most `8 C³` each. Applying the artificial
estimate once more gives the pair constant `C + 16 C⁴`. The theorem
`physical` constructs the split from a regular solution of the coupled ODE.
-/

@[expose] public section

noncomputable section
namespace PipePoiseuille
namespace ViscousCombined

open Set

/-- The two frequency scales in (mZA), with `m = n + l`. -/
def Z (n q : ℝ) (lam : ℂ) : ℝ :=
  (n * q) ^ (1 / 2 : ℝ) + (q ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ)

def A (n l q : ℝ) (lam : ℂ) : ℝ :=
  (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) + q ^ (1 / 3 : ℝ) + (n + l)

/-- Coefficient from the first summand of (Se) after multiplication by the
coefficient of `S` in (art-beta), omitting the universal constants. -/
def first (n l q a z : ℝ) : ℝ :=
  l ^ 2 * n * a ^ (1 / 2 : ℝ) /
    ((n + l) ^ (11 / 4 : ℝ) * q ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ))

/-- The analogous coefficient from the second summand of (Se). -/
def second (n l q a z : ℝ) : ℝ :=
  n * q ^ (3 / 4 : ℝ) / ((n + l) ^ (5 / 4 : ℝ) * a * z ^ (3 / 4 : ℝ))

variable {n l q a z ν : ℝ} {lam : ℂ}

lemma Z_pos (hn : 0 < n) (hq : 0 < q) (lam : ℂ) : 0 < Z n q lam := by
  unfold Z
  positivity

lemma A_pos (hn : 0 < n) (hl : 0 < l) (hq : 0 < q) (lam : ℂ) :
    0 < A n l q lam := by
  unfold A
  positivity

private lemma half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private lemma third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private lemma quarters {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ ((k : ℝ) / 4)) ^ 4 = x ^ k := by
  rw [← Real.rpow_mul_natCast hx, ← Real.rpow_natCast x k]
  congr 1
  push_cast
  ring

private lemma Z_cube (hn : 1 ≤ n) (hq : 2 ≤ q) (lam : ℂ) :
    q ≤ Z n q lam ^ 3 ∧ q ^ 2 * ‖lam‖ ≤ Z n q lam ^ 3 := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 := zero_le_one.trans hq1
  have hn0 := zero_le_one.trans hn
  have hnq := le_mul_of_one_le_left hq0 hn
  unfold Z
  constructor
  · have h1 : 1 ≤ (n * q) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (hq1.trans hnq) (by norm_num)
    calc
      q ≤ n * q := hnq
      _ = ((n * q) ^ (1 / 2 : ℝ)) ^ 2 := (half_sq (by positivity)).symm
      _ ≤ ((n * q) ^ (1 / 2 : ℝ)) ^ 3 := pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _
  · exact (third_cube (by positivity : 0 ≤ q ^ 2 * ‖lam‖)).symm.le.trans
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) _)

private lemma A_sq_upper (hq : 2 ≤ q) (n l : ℝ) (lam : ℂ) :
    A n l q lam ^ 2 ≤ 3 * (q * ‖lam‖ + 2 * q + (n + l) ^ 2) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 := zero_le_one.trans hq1
  have h1 : (q ^ (1 / 3 : ℝ)) ^ 2 ≤ q :=
    (pow_le_pow_right₀ (Real.one_le_rpow hq1 (by norm_num : (0 : ℝ) ≤ 1 / 3))
      (show 2 ≤ (3 : ℕ) by decide)).trans_eq (third_cube hq0)
  have h2 : ‖lam - 1‖ ≤ ‖lam‖ + 1 := by simpa using norm_sub_le lam 1
  have h3 (x y t : ℝ) : (x + y + t) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + t ^ 2) := by
    nlinarith only [sq_nonneg (x - y), sq_nonneg (y - t), sq_nonneg (t - x)]
  unfold A
  refine (h3 _ _ _).trans ?_
  rw [half_sq (by positivity)]
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hq0]

/-- After taking fourth powers, split the `m²` part of the wall scale off.
The other terms cost one factor of `l`, while this part costs `l³`. -/
private lemma first_fourth (hn : 1 ≤ n) (hl : 0 < l) (hq : 2 ≤ q)
    (hbox : l ^ 3 ≤ 4 * q) (hz : q ≤ z ^ 3) (hz' : q ^ 2 * ‖lam‖ ≤ z ^ 3)
    (ha : a ^ 2 ≤ 3 * (q * ‖lam‖ + 2 * q + (n + l) ^ 2)) :
    l ^ 8 * n ^ 4 * a ^ 2 ≤ 16 * (n + l) ^ 11 * q * z ^ 3 := by
  have hn0 := zero_le_one.trans hn
  have hq0 : 0 ≤ q := by linarith
  have hz0 := hq0.trans hz
  have hlq : l ≤ q := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hq0
    have h4 : 4 ≤ q ^ 2 := by nlinarith only [hq]
    exact hbox.trans ((mul_le_mul_of_nonneg_right h4 hq0).trans_eq (by ring))
  have hlm : l ≤ n + l := le_add_of_nonneg_left hn0
  have hnm : n ≤ n + l := le_add_of_nonneg_right hl.le
  generalize n + l = m at hlm hnm ha ⊢
  have hm : 0 < m := hl.trans_le hlm
  have h₁ : l ^ 8 * n ^ 4 ≤ m ^ 11 * l := by
    calc
      _ = l ^ 7 * n ^ 4 * l := by ring
      _ ≤ m ^ 7 * m ^ 4 * l := by gcongr
      _ = _ := by ring
  have h₂ : l ^ 8 * n ^ 4 * m ^ 2 ≤ m ^ 11 * l ^ 3 := by
    calc
      _ = l ^ 5 * n ^ 4 * m ^ 2 * l ^ 3 := by ring
      _ ≤ m ^ 5 * m ^ 4 * m ^ 2 * l ^ 3 := by gcongr
      _ = _ := by ring
  have h₃ : l * (q * ‖lam‖ + 2 * q) ≤ 3 * (q * z ^ 3) := by
    have hu := mul_le_mul_of_nonneg_left hz hq0
    have hv := le_mul_of_one_le_left hz0 (show 1 ≤ q by linarith)
    exact (mul_le_mul_of_nonneg_right hlq (by positivity :
      0 ≤ q * ‖lam‖ + 2 * q)).trans (by linarith only [hu, hz', hv])
  have h₄ : l ^ 3 ≤ 2 * (q * z ^ 3) := hbox.trans (by
    linarith only [mul_le_mul_of_nonneg_left (hq.trans hz) hq0])
  have h₅ : l ^ 8 * n ^ 4 * (q * ‖lam‖ + 2 * q) ≤ m ^ 11 * (3 * (q * z ^ 3)) := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  have h₆ := h₂.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  have h₇ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ l ^ 8 * n ^ 4)
  linarith only [h₅, h₆, h₇, mul_nonneg (by positivity : 0 ≤ m ^ 11 * q) hz0]

/-- The split at `‖lam‖ = 1/2` supplies the missing powers of `q` either
from `Z³` or from `A⁴`. -/
private lemma second_scale (hn : 1 ≤ n) (hl : 0 < l) (hq : 2 ≤ q) (lam : ℂ) :
    q ^ 3 ≤ 4 * A n l q lam ^ 4 * Z n q lam ^ 3 := by
  have hn0 := zero_le_one.trans hn
  have hq1 : 1 ≤ q := by linarith
  have hq0 := zero_le_one.trans hq1
  obtain ⟨hz, hz'⟩ := Z_cube hn hq lam
  have hz0 := hq0.trans hz
  by_cases h : 1 / 2 ≤ ‖lam‖
  · have ha : q ≤ A n l q lam ^ 4 := by
      have h1 : q ^ (1 / 3 : ℝ) ≤ A n l q lam := by
        unfold A
        exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      calc
        q = (q ^ (1 / 3 : ℝ)) ^ 3 := (third_cube hq0).symm
        _ ≤ (q ^ (1 / 3 : ℝ)) ^ 4 := pow_le_pow_right₀
          (Real.one_le_rpow hq1 (by norm_num)) (by decide)
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 _
    have hb : q ^ 2 ≤ 4 * Z n q lam ^ 3 := by
      linarith only [hz', hz0, mul_le_mul_of_nonneg_left h (sq_nonneg q)]
    exact (show q ^ 3 = q * q ^ 2 by ring).le.trans
      ((mul_le_mul ha hb (sq_nonneg _) (by positivity)).trans_eq (by ring))
  · have h1 : 1 / 2 ≤ ‖lam - 1‖ := by
      have ht := norm_sub_le lam (lam - 1)
      rw [sub_sub_cancel, norm_one] at ht
      linarith only [ht, h]
    have h2 : (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) ≤ A n l q lam := by
      unfold A
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [half_sq (by positivity)] at h3
    have ha : q ≤ 2 * A n l q lam ^ 2 := by
      linarith only [h3, mul_le_mul_of_nonneg_left h1 hq0]
    have hb := pow_le_pow_left₀ hq0 ha 2
    exact (show q ^ 3 = q ^ 2 * q by ring).le.trans
      ((mul_le_mul hb hz hq0 (by positivity)).trans_eq (by ring))

/-- The first contribution in the proof of Lemma `combined` is at most two. -/
theorem first_bound (hn : 1 ≤ n) (hl : 0 < l) (hq : 2 ≤ q) (hbox : l ^ 3 ≤ 4 * q)
    (lam : ℂ) : first n l q (A n l q lam) (Z n q lam) ≤ 2 := by
  have hn0 := one_pos.trans_le hn
  have hq0 : 0 < q := by linarith
  have ha := A_pos hn0 hl hq0 lam
  have hz := Z_pos hn0 hq0 lam
  obtain ⟨hz1, hz2⟩ := Z_cube hn hq lam
  have h := first_fourth hn hl hq hbox hz1 hz2 (A_sq_upper hq n l lam)
  have hm4 := quarters (add_pos hn0 hl).le 11
  have hq4 := quarters hq0.le 1
  have hz4 := quarters hz.le 3
  norm_num at hm4 hq4 hz4
  unfold first
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  have ha4 : (A n l q lam ^ (1 / 2 : ℝ)) ^ 4 = A n l q lam ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, half_sq ha.le]
  simp only [mul_pow, ha4, hm4, hq4, hz4]
  rw [← pow_mul]
  exact h.trans_eq (by ring)

/-- The second contribution is at most two, even without the box condition. -/
theorem second_bound (hn : 1 ≤ n) (hl : 0 < l) (hq : 2 ≤ q) (lam : ℂ) :
    second n l q (A n l q lam) (Z n q lam) ≤ 2 := by
  have hn0 := one_pos.trans_le hn
  have hq0 : 0 < q := by linarith
  have ha := A_pos hn0 hl hq0 lam
  have hz := Z_pos hn0 hq0 lam
  have hm4 := quarters (add_pos hn0 hl).le 5
  have hq4 := quarters hq0.le 3
  have hz4 := quarters hz.le 3
  norm_num at hm4 hq4 hz4
  have hnm : n ^ 4 ≤ (n + l) ^ 5 :=
    (pow_le_pow_right₀ hn (show 4 ≤ (5 : ℕ) by decide)).trans
      (pow_le_pow_left₀ hn0.le (le_add_of_nonneg_right hl.le) _)
  unfold second
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  simp only [mul_pow, hm4, hq4, hz4]
  refine (mul_le_mul hnm (second_scale hn hl hq lam) (by positivity) (by positivity)).trans ?_
  generalize n + l = m at hnm ⊢
  have hm : 0 ≤ m ^ 5 := (by positivity : 0 ≤ n ^ 4).trans hnm
  linarith only [mul_nonneg hm (by positivity : 0 ≤ A n l q lam ^ 4 * Z n q lam ^ 3)]

/-- Multiplier of `S` in (art-beta), without the constant. -/
def betaFactor (n l ν q a z : ℝ) : ℝ :=
  a * (n + l) ^ (5 / 4 : ℝ) / (ν * n * q ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ))

/-- The two summands on the right of (Se), without the constant. -/
def forceOne (n l ν a : ℝ) : ℝ :=
  ν * l ^ 2 * n ^ 2 / ((n + l) ^ 4 * a ^ (1 / 2 : ℝ))

def forceTwo (n l a : ℝ) : ℝ :=
  n ^ 2 * l / ((n + l) ^ (5 / 2 : ℝ) * a ^ 2)

lemma betaFactor_forceOne (hn : 0 < n) (hl : 0 < l) (hν : 0 < ν)
    (hq : 0 < q) (ha : 0 < a) (hz : 0 < z) :
    betaFactor n l ν q a z * forceOne n l ν a = first n l q a z := by
  unfold betaFactor forceOne first
  have hm := add_pos hn hl
  generalize n + l = m at hm ⊢
  have hm4 : m ^ 4 = m ^ (5 / 4 : ℝ) * m ^ (11 / 4 : ℝ) := by
    rw [← Real.rpow_add hm, ← Real.rpow_natCast m 4]
    norm_num
  rw [hm4]
  nth_rw 1 [← half_sq ha.le]
  field_simp

lemma betaFactor_forceTwo (hn : 0 < n) (hl : 0 < l) (hν : 0 < ν)
    (hq : 0 < q) (heq : q = l / ν) (ha : 0 < a) (hz : 0 < z) :
    betaFactor n l ν q a z * forceTwo n l a = second n l q a z := by
  unfold betaFactor forceTwo second
  have hm := add_pos hn hl
  generalize n + l = m at hm ⊢
  have hm2 : m ^ (5 / 2 : ℝ) = (m ^ (5 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hm.le]
    norm_num
  have hl' : l = q ^ (1 / 4 : ℝ) * q ^ (3 / 4 : ℝ) * ν := by
    rw [← Real.rpow_add hq, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    exact ((eq_div_iff hν.ne').mp heq).symm
  rw [hm2, hl']
  field_simp

/-- Both summands with their original powers of `ν`, before cancellation. -/
theorem contributions (hn : 1 ≤ n) (hl : 0 < l) (hν : 0 < ν) (hq : 2 ≤ q)
    (heq : q = l / ν) (hbox : l ^ 3 ≤ 4 * q) (lam : ℂ) :
    let a := A n l q lam
    let z := Z n q lam
    betaFactor n l ν q a z * forceOne n l ν a ≤ 2 ∧
    betaFactor n l ν q a z * forceTwo n l a ≤ 2 := by
  intro a z
  have hn0 := one_pos.trans_le hn
  have hq0 : 0 < q := by linarith
  have ha : 0 < a := A_pos hn0 hl hq0 lam
  have hz : 0 < z := Z_pos hn0 hq0 lam
  rw [betaFactor_forceOne hn0 hl hν hq0 ha hz, betaFactor_forceTwo hn0 hl hν hq0 heq ha hz]
  exact ⟨first_bound hn hl hq hbox lam, second_bound hn hl hq lam⟩

variable {S Se B D C : ℝ} {β : ℂ}

/-- Each summand of the upper bound for `‖β‖ S_e / S`, including both
constants, when the data have positive norm. -/
theorem ratio_bounds (hn : 1 ≤ n) (hl : 0 < l) (hν : 0 < ν) (hq : 2 ≤ q)
    (heq : q = l / ν) (hbox : l ^ 3 ≤ 4 * q) (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 < S)
    (hb : ‖β‖ ≤ B * betaFactor n l ν q (A n l q lam) (Z n q lam) * S) :
    ‖β‖ * (D * forceOne n l ν (A n l q lam)) / S ≤ 2 * B * D ∧
    ‖β‖ * (D * forceTwo n l (A n l q lam)) / S ≤ 2 * B * D := by
  let b := betaFactor n l ν q (A n l q lam) (Z n q lam)
  have part (x : ℝ) (hx : 0 ≤ x) (h : b * x ≤ 2) : ‖β‖ * (D * x) / S ≤ 2 * B * D := by
    rw [div_le_iff₀ hS]
    calc
      _ ≤ (B * b * S) * (D * x) := mul_le_mul_of_nonneg_right hb (mul_nonneg hD hx)
      _ = (b * x) * (B * D * S) := by ring
      _ ≤ 2 * (B * D * S) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hn0 := one_pos.trans_le hn
  have ha := A_pos hn0 hl (by linarith : 0 < q) lam
  obtain ⟨h1, h2⟩ := contributions hn hl hν hq heq hbox lam
  exact ⟨part _ (by unfold forceOne; positivity) h1, part _ (by unfold forceTwo; positivity) h2⟩

/-- Bound `‖β‖ S_e` directly, with constants `B` in (art-beta) and `D` in (Se).
No division by `S` is needed. -/
theorem beta_force_bound (hn : 1 ≤ n) (hl : 0 < l) (hν : 0 < ν) (hq : 2 ≤ q)
    (heq : q = l / ν) (hbox : l ^ 3 ≤ 4 * q) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hS : 0 ≤ S) (he : 0 ≤ Se)
    (hb : ‖β‖ ≤ B * betaFactor n l ν q (A n l q lam) (Z n q lam) * S)
    (hf : Se ≤ D * (forceOne n l ν (A n l q lam) + forceTwo n l (A n l q lam))) :
    ‖β‖ * Se ≤ 4 * B * D * S := by
  obtain ⟨h1, h2⟩ := contributions hn hl hν hq heq hbox lam
  let b := betaFactor n l ν q (A n l q lam) (Z n q lam)
  let u := forceOne n l ν (A n l q lam)
  let v := forceTwo n l (A n l q lam)
  have hsum : b * u + b * v ≤ 4 := (add_le_add h1 h2).trans_eq (by norm_num)
  calc
    _ ≤ (B * b * S) * (D * (u + v)) := mul_le_mul hb hf he ((norm_nonneg _).trans hb)
    _ = (b * u + b * v) * (B * D * S) := by ring
    _ ≤ 4 * (B * D * S) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

/-- Lemma `combined` for the radial pair, from (art-beta), (Se) and the CWZ
artificial-BC norm bound for the error. -/
theorem combined {W₁ U W₁e Ue : ℝ → ℂ}
    (hn : 1 ≤ n) (hl : 0 < l) (hν : 0 < ν) (hq : 2 ≤ q)
    (heq : q = l / ν) (hbox : l ^ 3 ≤ 4 * q)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 ≤ S) (he : 0 ≤ Se)
    (hw : ContinuousOn W₁ (Icc 0 1)) (hu : ContinuousOn U (Icc 0 1))
    (hwe : ContinuousOn W₁e (Icc 0 1)) (hue : ContinuousOn Ue (Icc 0 1))
    (hart : radL2PairNorm W₁ U ≤ C * S / (ν * Z n q lam))
    (hb : ‖β‖ ≤ B * betaFactor n l ν q (A n l q lam) (Z n q lam) * S)
    (hf : Se ≤ D * (forceOne n l ν (A n l q lam) + forceTwo n l (A n l q lam)))
    (herr : radL2PairNorm W₁e Ue ≤ C * Se / (ν * Z n q lam)) :
    radL2PairNorm (fun r => W₁ r + β * W₁e r) (fun r => U r + β * Ue r) ≤
      (C + 4 * C * B * D) * S / (ν * Z n q lam) := by
  have hz := Z_pos (one_pos.trans_le hn) (by linarith : 0 < q) lam
  have hprod := beta_force_bound hn hl hν hq heq hbox hB hD hS he hb hf
  have htri := radL2PairNorm_add_le hw (hwe.const_mul β) hu (hue.const_mul β)
  rw [radL2PairNorm_smul] at htri
  refine htri.trans ((add_le_add hart (mul_le_mul_of_nonneg_left herr (norm_nonneg β))).trans ?_)
  calc
    _ = C * S / (ν * Z n q lam) + C / (ν * Z n q lam) * (‖β‖ * Se) := by ring
    _ ≤ C * S / (ν * Z n q lam) + C / (ν * Z n q lam) * (4 * B * D * S) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod (by positivity))
    _ = _ := by ring

/-! ## Recovering (art-beta) and (Se) from the CWZ bounds -/

lemma cwz_A (N : ℤ) (hl : 0 < l) (hν : 0 < ν) (heq : q = l / ν) (lam : ℂ) :
    cwzA N l ν lam 1 = A |(N : ℝ)| l q lam := by
  unfold cwzA A
  rw [one_pow, Complex.ofReal_one, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos hν, mul_one, div_one,
    abs_of_pos (div_pos hl hν), ← heq, mul_div_right_comm, ← heq]
  ring

lemma cwz_Z (N : ℤ) (hl : 0 < l) (hν : 0 < ν) (heq : q = l / ν) (lam : ℂ) :
    |ν * (N : ℝ) * l| ^ (1 / 2 : ℝ) +
      ‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖ ^ (1 / 3 : ℝ) = ν * Z |(N : ℝ)| q lam := by
  have hq : 0 < q := heq.symm ▸ div_pos hl hν
  have h1 : |ν * (N : ℝ) * l| = ν ^ 2 * (|(N : ℝ)| * q) := by
    rw [abs_mul, abs_mul, abs_of_pos hν, abs_of_pos hl, heq]
    field_simp
  have h2 : ‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖ = ν ^ 3 * (q ^ 2 * ‖lam‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hν, abs_of_nonneg (sq_nonneg l), heq]
    field_simp
  have h3 : (ν ^ 2) ^ (1 / 2 : ℝ) = ν := by
    rw [← Real.rpow_natCast ν 2, ← Real.rpow_mul hν.le]
    norm_num
  have h4 : (ν ^ 3) ^ (1 / 3 : ℝ) = ν := by
    rw [← Real.rpow_natCast ν 3, ← Real.rpow_mul hν.le]
    norm_num
  unfold Z
  rw [h1, h2, Real.mul_rpow (sq_nonneg _) (by positivity),
    Real.mul_rpow (pow_nonneg hν.le 3) (by positivity), h3, h4, mul_add]

/-- CWZ (4.2) boundary estimate times the reciprocal of the (6.1) lower bound.
The wall identity is used in multiplicative form. -/
lemma cwz_beta {d db : ℂ} (hn : 0 < n) (hl : 0 < l) (hν : 0 < ν)
    (hq : 0 < q) (heq : q = l / ν) (ha : 0 < a) (hz : 0 < z) (hC : 0 < C)
    (hwall : β * db = -d) (h61 : C⁻¹ * a⁻¹ ≤ ‖db‖)
    (h42 : ‖d‖ ≤ C * (n + l) ^ (5 / 4 : ℝ) * n⁻¹ * l ^ (-(1 / 4 : ℝ)) *
      (ν * z) ^ (-(3 / 4 : ℝ)) * S) :
    ‖β‖ ≤ C ^ 2 * betaFactor n l ν q a z * S := by
  have h1 := mul_le_mul_of_nonneg_left h61 (norm_nonneg β)
  rw [← norm_mul, hwall, norm_neg] at h1
  have h2 : l ^ (1 / 4 : ℝ) * (ν * z) ^ (3 / 4 : ℝ) =
      ν * q ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ) := by
    rw [show l = q * ν from ((eq_div_iff hν.ne').mp heq).symm,
      Real.mul_rpow hq.le hν.le, Real.mul_rpow hν.le hz.le]
    have hv : ν ^ (1 / 4 : ℝ) * ν ^ (3 / 4 : ℝ) = ν := by
      rw [← Real.rpow_add hν]
      norm_num
    calc
      _ = (ν ^ (1 / 4 : ℝ) * ν ^ (3 / 4 : ℝ)) * q ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ) := by ring
      _ = _ := by rw [hv]
  rw [Real.rpow_neg hl.le, Real.rpow_neg (mul_pos hν hz).le, mul_assoc _ (l ^ (_ : ℝ))⁻¹,
    ← mul_inv, h2] at h42
  refine (show ‖β‖ = ‖β‖ * (C⁻¹ * a⁻¹) * (C * a) by field_simp).le.trans ?_
  refine (mul_le_mul_of_nonneg_right (h1.trans h42) (mul_pos hC ha).le).trans_eq ?_
  unfold betaFactor
  field_simp

private lemma compare_powers (hn : 0 < n) (hl : 0 < l) :
    (n + l) ^ 4 ≤ 4 * (n ^ 2 + l ^ 2) ^ 2 ∧
    (n + l) ^ (5 / 2 : ℝ) ≤ 4 * (n ^ 2 + l ^ 2) ^ (5 / 4 : ℝ) := by
  have hm : (n + l) ^ 2 ≤ 2 * (n ^ 2 + l ^ 2) := by nlinarith only [sq_nonneg (n - l)]
  constructor
  · convert pow_le_pow_left₀ (sq_nonneg _) hm 2 using 1 <;> ring
  · have hp := Real.rpow_le_rpow (sq_nonneg _) hm (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rw [← Real.rpow_natCast (n + l) 2, ← Real.rpow_mul (add_pos hn hl).le,
      Real.mul_rpow (by norm_num) (by positivity),
      show ((2 : ℕ) : ℝ) * (5 / 4) = 5 / 2 by norm_num] at hp
    have hc : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (5 / 4 : ℝ) ≤ 2)).trans_eq (by norm_num)
    exact hp.trans (mul_le_mul_of_nonneg_right hc (by positivity))

/-- CWZ estimates on the two components of the error force imply (Se) with
constant `4 C`. The factor four accounts for using `n + l` in both denominators. -/
lemma cwz_force {F G : ℝ → ℂ} (hn : 0 < n) (hl : 0 < l) (hν : 0 < ν)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hf : radL2Norm F ≤ C * ν * l ^ 2 * n ^ 2 * (n ^ 2 + l ^ 2) ^ (-(2 : ℝ)) *
      a ^ (-(1 / 2 : ℝ)))
    (hg : radL2Norm G ≤ C * n ^ 2 * l * (n ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ)) *
      a ^ (-(2 : ℝ))) :
    radL2PairNorm F G ≤ 4 * C * (forceOne n l ν a + forceTwo n l a) := by
  obtain ⟨h1, h2⟩ := compare_powers hn hl
  have hx : 0 < n ^ 2 + l ^ 2 := by positivity
  rw [Real.rpow_neg hx.le, Real.rpow_two, Real.rpow_neg ha.le] at hf
  rw [Real.rpow_neg hx.le, Real.rpow_neg ha.le, Real.rpow_two] at hg
  have hf' : radL2Norm F ≤ 4 * C * forceOne n l ν a := by
    refine hf.trans ?_
    unfold forceOne
    have hb : ((n ^ 2 + l ^ 2) ^ 2)⁻¹ ≤ 4 / (n + l) ^ 4 := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact h1
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity :
      0 ≤ C * ν * l ^ 2 * n ^ 2)) (by positivity)).trans_eq ?_
    field_simp
  have hg' : radL2Norm G ≤ 4 * C * forceTwo n l a := by
    refine hg.trans ?_
    unfold forceTwo
    have hb : ((n ^ 2 + l ^ 2) ^ (5 / 4 : ℝ))⁻¹ ≤ 4 / (n + l) ^ (5 / 2 : ℝ) := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact h2
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity :
      0 ≤ C * n ^ 2 * l)) (by positivity)).trans_eq ?_
    ring
  rw [mul_add]
  exact (radL2PairNorm_le_add F G).trans (add_le_add hf' hg')

private lemma cwz_norm {x t : ℝ} (hν : 0 < ν) (hz : 0 < z) (hx : 0 ≤ x)
    (h : (ν * z + |t|) * x ≤ C * S) : x ≤ C * S / (ν * z) := by
  rw [le_div_iff₀ (mul_pos hν hz), mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg t)) hx).trans h

/-- The two estimates needed from the artificial and boundary solutions.
`W, W₁, U` here denote the artificial triple. The two error profiles are
`W₁b - Ua, Ub - Ua`. Only the existing CWZ fields are used for estimates.
Both signs of the integral angular frequency are allowed. -/
theorem combined_cwz (cwz : CWZ2023Inputs) {N : ℤ} (hn : N ≠ 0)
    (hl : 0 < l) (hν : 0 < ν) (hq : 2 ≤ q) (heq : q = l / ν) (hbox : l ^ 3 ≤ 4 * q)
    (hs1 : l * lam.im ≤ cwz.c1 * |ν * (N : ℝ) * l| ^ (1 / 2 : ℝ))
    (hs6 : l * lam.im ≤ cwz.c6 * |ν * (N : ℝ) * l| ^ (1 / 2 : ℝ))
    (hv6 : ν < cwz.c6 * min |l| 1)
    {W W₁ U F G Wb W₁b Ub Ua Wa : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (hf : RadialL2 F) (hg : RadialL2 G) (hart : CoupledODE N l ν lam W W₁ U F G)
    (hw0 : W 1 = 0) (hw₁0 : W₁ 1 = 0) (hu0 : U 1 = 0)
    (hb : IsRadialStrongZero Wb) (hb₁ : IsRadialStrongZero W₁b) (hub : IsRadialStrongZero Ub)
    (hhom : CoupledODE N l ν lam Wb W₁b Ub 0 0)
    (hb0 : Wb 1 = 0) (hb₁1 : W₁b 1 = 1) (hub1 : Ub 1 = 1)
    (ha : IsRadialStrongZero Ua) (hwa : IsRadialStrongZero Wa)
    (haux : ∀ r ∈ Ioo (0 : ℝ) 1,
      -(ν : ℂ) * delta1 N l Ua r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * Ua r = 0 ∧
      delta1 N l Wa r = Ua r)
    (hwa0 : Wa 1 = 0) (ha1 : Ua 1 = 1) (hwall : β * deriv Wb 1 = -deriv W 1) :
    let n := |(N : ℝ)|
    let C := cwz.C_cwz
    ‖β‖ ≤ C ^ 2 * betaFactor n l ν q (A n l q lam) (Z n q lam) * radL2PairNorm F G ∧
    radL2PairNorm (fun r => W₁ r + β * (W₁b r - Ua r)) (fun r => U r + β * (Ub r - Ua r)) ≤
      (C + 16 * C ^ 4) * radL2PairNorm F G / (ν * Z n q lam) := by
  intro n C
  have hn1 : 1 ≤ n := by unfold n; exact_mod_cast Int.one_le_abs hn
  have hn0 := one_pos.trans_le hn1
  have hq0 : 0 < q := by linarith
  have hC : 0 < C := one_pos.trans_le cwz.hC
  have ha0 := A_pos hn0 hl hq0 lam
  have hz := Z_pos hn0 hq0 lam
  obtain ⟨h42, hd⟩ := cwz.prop_4_2 N l ν lam W W₁ U F G hn hl.ne' hν hs1
    hw hw₁ hu hf hg hart hw0 hw₁0 hu0
  obtain ⟨he1, he2, h61, hf1, hf2⟩ :=
    cwz.lemma_6_1_prop_6_1 N l ν lam Wb W₁b Ub Ua Wa hn hl.ne' hν hv6 hs6
      hb hb₁ hub ha hwa hhom hb0 hb₁1 hub1 haux hwa0 ha1
  have herr := (cwz.prop_4_2 N l ν lam _ _ _ _ _ hn hl.ne' hν hs1
    (hb.sub hwa) (hb₁.sub ha) (hub.sub ha) he1 he2 (boundary_error_ode hb hb₁ hub ha hwa hhom haux)
    (by simp [hb0, hwa0]) (by simp [hb₁1, ha1]) (by simp [hub1, ha1])).1
  rw [cwz_Z N hl hν heq lam] at h42 hd herr
  rw [cwz_A N hl hν heq lam] at h61 hf1 hf2
  simp only [abs_of_pos hl] at hd
  have hβ := cwz_beta hn0 hl hν hq0 heq ha0 hz hC hwall h61 hd
  refine ⟨hβ, ?_⟩
  have hse := cwz_force (n := n) hn0 hl hν ha0 hC.le
    (F := _) (G := _) (by simpa only [n, sq_abs] using hf1)
    (by simpa only [n, sq_abs, abs_of_pos hl] using hf2)
  have hmain := combined hn1 hl hν hq heq hbox hC.le (sq_nonneg C)
    (by positivity : 0 ≤ 4 * C) (radL2PairNorm_nonneg F G) (radL2PairNorm_nonneg _ _)
    hw₁.1 hu.1 (hb₁.1.sub ha.1) (hub.1.sub ha.1)
    (cwz_norm hν hz (radL2PairNorm_nonneg _ _) h42) hβ hse
    (cwz_norm hν hz (radL2PairNorm_nonneg _ _) herr)
  rwa [show C + 4 * C * C ^ 2 * (4 * C) = C + 16 * C ^ 4 by ring] at hmain

/-- Recover the wall coefficient in the interior decomposition by continuity. -/
private lemma trace_coefficient {u v w : ℝ → ℂ} (hu : IsRadialStrongZero u)
    (hv : IsRadialStrongZero v) (hw : IsRadialStrongZero w) (hv0 : v 1 = 0)
    (hw1 : w 1 = 1) (he : ∀ r ∈ Ioo (0 : ℝ) 1, u r = v r + β * w r) :
    u 1 = β := by
  have h : ∀ r ∈ Ioo (0 : ℝ) 1, ‖u r - (v r + β * w r)‖ ≤ 0 := by
    intro r hr
    simp [he r hr]
  have hc := (hu.1.sub (hv.1.add (hw.1.const_mul β))).norm
  have h1 : (1 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  have hb := le_on_closure (g := fun _ => (0 : ℝ)) h
    (by rw [closure_Ioo zero_ne_one]; exact hc) continuousOn_const h1
  simpa [hv0, hw1, sub_eq_zero] using hb

/-- Apply the combined estimate directly to a regular physical mode. The
project's boundary solvers supply the normalized solutions. The first two
entries after removing the common profile are `W - β Wa` and `W₁ - β Ua`,
still related by `delta1`, and the coefficient is the actual wall trace. -/
theorem physical (cwz : CWZ2023Inputs) {N : ℤ} (hn : N ≠ 0)
    (hl : 0 < l) (hν : 0 < ν) (hq : 2 ≤ q) (heq : q = l / ν) (hbox : l ^ 3 ≤ 4 * q)
    (hs1 : l * lam.im ≤ cwz.c1 * |ν * (N : ℝ) * l| ^ (1 / 2 : ℝ))
    (hs6 : l * lam.im ≤ cwz.c6 * |ν * (N : ℝ) * l| ^ (1 / 2 : ℝ))
    (hv6 : ν < cwz.c6 * min |l| 1)
    (hs345 : l * lam.im ≤ min cwz.c3 (min cwz.c4 cwz.c5) * |ν * (N : ℝ) * l| ^ (1 / 2 : ℝ))
    (hv45 : ν < min cwz.c4' cwz.c5 * min |l| 1)
    {W W₁ U F G : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (hw₁ : IsRadialStrongZero W₁) (hu : IsRadialStrongZero U)
    (hf : RadialL2 F) (hg : RadialL2 G) (hp : CoupledODE N l ν lam W W₁ U F G)
    (hw0 : W 1 = 0) (hd : deriv W 1 = 0) (ht : U 1 = W₁ 1) :
    let n := |(N : ℝ)|
    let C := cwz.C_cwz
    let β := U 1
    ‖β‖ ≤ C ^ 2 * betaFactor n l ν q (A n l q lam) (Z n q lam) * radL2PairNorm F G ∧
    ∃ Ua Wa, IsRadialStrongZero Ua ∧ IsRadialStrongZero Wa ∧ Wa 1 = 0 ∧ Ua 1 = 1 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -(ν : ℂ) * delta1 N l Ua r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * Ua r = 0 ∧
        delta1 N l Wa r = Ua r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, delta1 N l (subtractProfile W Wa β) r = subtractProfile W₁ Ua β r) ∧
      radL2PairNorm (subtractProfile W₁ Ua β) (subtractProfile U Ua β) ≤
        (C + 16 * C ^ 4) * radL2PairNorm F G / (ν * Z n q lam) := by
  obtain ⟨Wb, W₁b, Ub, hb, hb₁, hub, hb0, hb₁1, hub1, hhom⟩ :=
    coupled_boundary cwz hn hl.ne' hν hs1
  obtain ⟨Ua, Wa, ha, hwa, hwa0, ha1, haux⟩ :=
    scalar_boundary cwz hn hl.ne' hν hv45 hs345
  obtain ⟨P, Q, R, hP, hQ, hR, hP0, hQ0, hR0, hart, b, hwall, hsplit⟩ :=
    coupled_artificial hw hw₁ hu hb hb₁ hub hp hhom hw0 hd ht hb0 hb₁1 hub1
  have he := trace_coefficient hu hR hub hR0 hub1 (β := b) (fun r hr => (hsplit r hr).2)
  subst b
  obtain ⟨hβ, hpair⟩ := combined_cwz cwz hn hl hν hq heq hbox hs1 hs6 hv6
    hP hQ hR hf hg hart hP0 hQ0 hR0 hb hb₁ hub hhom hb0 hb₁1 hub1 ha hwa haux hwa0 ha1 hwall
  refine ⟨hβ, Ua, Wa, ha, hwa, hwa0, ha1, haux, ?_, ?_⟩
  · intro r hr
    rw [delta1_subtractProfile hw hwa N l _ hr, (haux r hr).2, ← (hp r hr).2.2]
    rfl
  · have hleft : radL2Norm (subtractProfile W₁ Ua (U 1)) =
        radL2Norm (fun r => Q r + U 1 * (W₁b r - Ua r)) := by
      apply radL2Norm_congr
      intro r hr
      rw [subtractProfile, (hsplit r hr).1]
      ring
    have hright : radL2Norm (subtractProfile U Ua (U 1)) =
        radL2Norm (fun r => R r + U 1 * (Ub r - Ua r)) := by
      apply radL2Norm_congr
      intro r hr
      rw [subtractProfile, (hsplit r hr).2]
      ring
    unfold radL2PairNorm
    rw [hleft, hright]
    exact hpair

end ViscousCombined
end PipePoiseuille
