-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Linear
public import PipePoiseuille.Proofs.ExponentAudit
public import PipePoiseuille.Proofs.Section2Algebra

/-!
# Section 3 Core: Universal Constants, Boundary-Corrector `L²` Norm, Uniform `(W₁, U)` Box Bound,
  Axisymmetric Resolvent Bound, and Three-Regime Mode Splitting

Proves the heart of Section 3 (eq. (3.11), Lemma 3.2, Proposition 3.3, Proposition 3.4, and the
mode-wise three-regime splitting of Theorem 3.5 and Theorem 3.6(i)) from `CWZ2023Inputs` and
Section 2 velocity recovery, subject to the hypotheses of the individual lemmas.
-/

@[expose] public section

noncomputable section

namespace PipePoiseuille

open MeasureTheory Set

/-- A test function vanishes on the unit circle, including at (1,0). -/
lemma IsSmoothDiskTest.wall {φ : Space2 → ℝ} (h : IsSmoothDiskTest φ)
    {x : Space2} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) : φ x = 0 := by
  obtain ⟨_, r, hr, hr1, hs⟩ := h
  apply hs
  rw [hx]
  exact pow_le_one₀ hr hr1.le

lemma constant_disk_test_eq_zero {c : ℝ} (h : IsSmoothDiskTest (fun _ => c)) : c = 0 :=
  h.wall (x := mkSpace2 1 0) (by norm_num [mkSpace2])

lemma reflectNoSlip_on_disk (φ : ℝ → ℂ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    reflectNoSlip φ r = φ r := by
  simp [reflectNoSlip, not_lt.mpr hr.1, not_lt.mpr hr.2]

/-! ## Universal Constants `c_*`, `c_0`, `μ`, and `ν_0(L_z)` (eq. (3.11)) -/

/-- Universal enhanced-dissipation constant `c_* = (1/4) √(2π) min(c₁, c₃, c₄, c₅, c₆, c₇, c₈)`. -/
def cStarOf (hCWZ : CWZ2023Inputs) : ℝ :=
  (1 / 4 : ℝ) * Real.sqrt (2 * Real.pi) *
    min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4 (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8)))))

/-- Universal zero-mode decay constant `c₀ = (1/4) min(λ₁(D), 1)`. -/
def c0Const : ℝ := (1 / 4 : ℝ) * min lambda1Disk 1

/-- Enhanced-dissipation rate `μ = c_* (ν / L_z)^{1/2}`. -/
def muOf (hCWZ : CWZ2023Inputs) (Lz ν : ℝ) : ℝ :=
  cStarOf hCWZ * (ν / Lz) ^ (1 / 2 : ℝ)

/-- Viscosity threshold `ν₀(L_z) ∈ (0, 1)` (eq. (3.11)). -/
def nu0Of (hCWZ : CWZ2023Inputs) (Lz : ℝ) : ℝ :=
  min
    ((1 / 2 : ℝ) * min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) * min (2 * Real.pi / Lz) 1)
    (min (Lz / (4 * cStarOf hCWZ ^ 2)) (cStarOf hCWZ ^ 2 / (c0Const ^ 2 * Lz)))

lemma cStarOf_pos (hCWZ : CWZ2023Inputs) : 0 < cStarOf hCWZ := by
  unfold cStarOf
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hmin : 0 < min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4
      (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) := by
    simp only [lt_min_iff]
    exact ⟨hCWZ.hc1.1, hCWZ.hc3.1, hCWZ.hc4.1, hCWZ.hc5.1, hCWZ.hc6.1, hCWZ.hc7.1, hCWZ.hc8.1⟩
  positivity

lemma c0Const_pos_and_lt {Lz : ℝ} {hLz : 0 < Lz} (hPDE : LinearInputs Lz hLz) :
    0 < c0Const ∧ c0Const < (1 / 4 : ℝ) * lambda1Disk := by
  unfold c0Const
  have hlam : (578 / 100 : ℝ) < lambda1Disk := hPDE.lambda1_disk_gt
  have hmin_eq : min lambda1Disk 1 = 1 := min_eq_right (by linarith)
  rw [hmin_eq]
  constructor <;> linarith

lemma nu0Of_pos_and_lt_one (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : LinearInputs Lz hLz) :
    0 < nu0Of hCWZ Lz ∧ nu0Of hCWZ Lz < 1 := by
  have hcS := cStarOf_pos hCWZ
  have hc0 := (c0Const_pos_and_lt hPDE).1
  have hmin1 : 0 < min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) := by
    simp only [lt_min_iff]
    exact ⟨hCWZ.hc4'.1, hCWZ.hc5.1, hCWZ.hc6.1, hCWZ.hc9.1⟩
  have hmin1_lt : min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) < 1 :=
    (min_le_left _ _).trans_lt hCWZ.hc4'.2
  have hmin2 : 0 < min (2 * Real.pi / Lz) 1 := lt_min (by positivity) one_pos
  have hmin2_le : min (2 * Real.pi / Lz) 1 ≤ 1 := min_le_right _ _
  constructor
  · unfold nu0Of
    simp only [lt_min_iff]
    exact ⟨by positivity, by positivity, by positivity⟩
  · unfold nu0Of
    calc min ((1 / 2 : ℝ) * min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) *
            min (2 * Real.pi / Lz) 1) _
        ≤ (1 / 2 : ℝ) * min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) *
            min (2 * Real.pi / Lz) 1 := min_le_left _ _
      _ ≤ (1 / 2 : ℝ) * 1 * 1 := by nlinarith
      _ < 1 := by norm_num

/-- All four parameter inequalities (a)--(d) below eq. (3.11) hold for every `0 < ν ≤ ν₀(L_z)`
    and every non-zero axial frequency `l` with `|l| ≥ 2π / L_z`. -/
theorem nu0_properties (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : LinearInputs Lz hLz) {ν : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz)
    {l : ℝ} (hl : 2 * Real.pi / Lz ≤ |l|) :
    -- (a) smallness relative to `c4', c5, c6, c9`
    ν < min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) * min |l| 1 ∧
    -- (b) `3 μ ≤ (3/4) min(c1..c8) |ν l|^{1/2}` (hence `2 μ ≤ (1/2) min(c1..c8) |ν l|^{1/2}`)
    3 * muOf hCWZ Lz ν ≤
      (3 / 4 : ℝ) * min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4
        (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) * (|ν * l|) ^ (1 / 2 : ℝ) ∧
    -- (c) `μ ≤ 1/2` and `c₀ ν ≤ μ`
    muOf hCWZ Lz ν ≤ 1 / 2 ∧ c0Const * ν ≤ muOf hCWZ Lz ν ∧
    -- (d) `2 ≤ |l| / ν`
    2 ≤ |l| / ν := by
  have hcS := cStarOf_pos hCWZ
  have hc0 := (c0Const_pos_and_lt hPDE).1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hl_pos : 0 < |l| := lt_of_lt_of_le (by positivity) hl
  have hmin_c : 0 < min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) := by
    simp only [lt_min_iff]
    exact ⟨hCWZ.hc4'.1, hCWZ.hc5.1, hCWZ.hc6.1, hCWZ.hc9.1⟩
  have hmin_c_lt : min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) < 1 :=
    (min_le_left _ _).trans_lt hCWZ.hc4'.2
  have hν_le1 : ν ≤ (1 / 2 : ℝ) * min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) *
      min (2 * Real.pi / Lz) 1 := hν.trans (min_le_left _ _)
  have hν_le2 : ν ≤ Lz / (4 * cStarOf hCWZ ^ 2) :=
    hν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν_le3 : ν ≤ cStarOf hCWZ ^ 2 / (c0Const ^ 2 * Lz) :=
    hν.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmin_l : min (2 * Real.pi / Lz) 1 ≤ min |l| 1 := min_le_min_right 1 hl
  have hmin_l_pos : 0 < min |l| 1 := lt_min hl_pos one_pos
  -- (a)
  have ha : ν < min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) * min |l| 1 := by
    have h1 : (1 / 2 : ℝ) * min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) *
        min (2 * Real.pi / Lz) 1 ≤
        (1 / 2 : ℝ) * min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) * min |l| 1 := by
      gcongr
    have h2 : 0 < min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) * min |l| 1 := by positivity
    linarith
  -- (b)
  have hb : 3 * muOf hCWZ Lz ν ≤
      (3 / 4 : ℝ) * min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4
        (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) * (|ν * l|) ^ (1 / 2 : ℝ) := by
    unfold muOf cStarOf
    have hsqrt_eq : Real.sqrt (2 * Real.pi) * (ν / Lz) ^ (1 / 2 : ℝ) =
        (ν * (2 * Real.pi / Lz)) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; ring
    have hrpow_mono : (ν * (2 * Real.pi / Lz)) ^ (1 / 2 : ℝ) ≤ (|ν * l|) ^ (1 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [abs_mul, abs_of_pos hν0]
      exact mul_le_mul_of_nonneg_left hl hν0.le
    have hcm_nonneg : 0 ≤ min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4
        (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) := by
      simp only [le_min_iff]
      exact ⟨hCWZ.hc1.1.le, hCWZ.hc3.1.le, hCWZ.hc4.1.le, hCWZ.hc5.1.le,
        hCWZ.hc6.1.le, hCWZ.hc7.1.le, hCWZ.hc8.1.le⟩
    calc 3 * ((1 / 4 : ℝ) * Real.sqrt (2 * Real.pi) *
          min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4
            (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) * (ν / Lz) ^ (1 / 2 : ℝ))
        = (3 / 4 : ℝ) * min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4
            (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) *
            (Real.sqrt (2 * Real.pi) * (ν / Lz) ^ (1 / 2 : ℝ)) := by ring
      _ = (3 / 4 : ℝ) * min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4
            (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) *
            (ν * (2 * Real.pi / Lz)) ^ (1 / 2 : ℝ) := by rw [hsqrt_eq]
      _ ≤ (3 / 4 : ℝ) * min hCWZ.c1 (min hCWZ.c3 (min hCWZ.c4
            (min hCWZ.c5 (min hCWZ.c6 (min hCWZ.c7 hCWZ.c8))))) *
            (|ν * l|) ^ (1 / 2 : ℝ) := by gcongr
  -- (c1) `μ ≤ 1/2`
  have hc1 : muOf hCWZ Lz ν ≤ 1 / 2 := by
    unfold muOf
    have hsq : (cStarOf hCWZ * (ν / Lz) ^ (1 / 2 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((ν / Lz) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
      have h1 : ν * (4 * cStarOf hCWZ ^ 2) ≤ Lz := (le_div_iff₀ (by positivity)).mp hν_le2
      have h2 : cStarOf hCWZ ^ 2 * (ν / Lz) ≤ 1 / 4 := by
        rw [mul_div_assoc', div_le_iff₀ hLz]
        linarith
      linarith
    have := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_sq (by norm_num)] at this
    exact this
  -- (c2) `c₀ ν ≤ μ`
  have hc2 : c0Const * ν ≤ muOf hCWZ Lz ν := by
    unfold muOf
    have hsq : (c0Const * ν) ^ 2 ≤ (cStarOf hCWZ * (ν / Lz) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((ν / Lz) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
      have h1 : ν * (c0Const ^ 2 * Lz) ≤ cStarOf hCWZ ^ 2 :=
        (le_div_iff₀ (by positivity)).mp hν_le3
      have h2 : c0Const ^ 2 * ν ^ 2 ≤ cStarOf hCWZ ^ 2 * (ν / Lz) := by
        rw [mul_div_assoc', le_div_iff₀ hLz]
        nlinarith [hν0]
      linarith
    have := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_sq (by positivity)] at this
    exact this
  -- (d) `2 ≤ |l| / ν`
  have hd : 2 ≤ |l| / ν := by
    rw [le_div_iff₀ hν0]
    have h1 : ν ≤ (1 / 2 : ℝ) * 1 * min |l| 1 := by
      calc ν ≤ (1 / 2 : ℝ) * min hCWZ.c4' (min hCWZ.c5 (min hCWZ.c6 hCWZ.c9)) *
              min (2 * Real.pi / Lz) 1 := hν_le1
        _ ≤ (1 / 2 : ℝ) * 1 * min |l| 1 := by
              have := min_le_min_right 1 hl
              nlinarith [hmin_c, hmin_c_lt, hmin_l_pos]
    have h2 : min |l| 1 ≤ |l| := min_le_left _ _
    linarith
  exact ⟨ha, hb, hc1, hc2, hd⟩

/-! ## Lemma 3.2: Boundary-Corrector `L²` Norm `‖(W₁^b, U^b)‖_{L²} ≤ C A^{-1/2}` -/

/-- Pure algebraic core of Lemma 3.2 (`lem:corrector-L2`):
    combining `CWZ2023` Prop. 4.2, Prop. 5.2 (`‖U_a‖ ≤ C A^{-1/2}`), and Lemma 6.1
    (`‖F_{1,e}‖, ‖F_{2,e}‖`) yields `‖(W₁^b, U^b)‖_{L²} ≤ C_corr A^{-1/2}`. -/
theorem lemma_3_5_corrector_L2_algebra
    {n : ℤ} (hn : n ≠ 0) {l ν : ℝ} (hl : l ≠ 0) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    {A Ua_norm F1e_norm F2e_norm W1eUe_norm W1bUb_norm C : ℝ}
    (hC : 1 ≤ C)
    (hA_pos : 0 < A)
    (hA_ge : (|l / ν|) ^ (1 / 3 : ℝ) ≤ A)
    (hUa : Ua_norm ≤ C * A ^ (-(1 / 2 : ℝ)))
    (hF1e : F1e_norm ≤ C * ν * l ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(2 : ℝ)) *
      A ^ (-(1 / 2 : ℝ)))
    (hF2e : F2e_norm ≤ C * (n : ℝ) ^ 2 * |l| * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ)) *
      A ^ (-(2 : ℝ)))
    (h42 : (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * W1eUe_norm ≤ C * (F1e_norm + F2e_norm))
    (htri : W1bUb_norm ≤ Real.sqrt 2 * Ua_norm + W1eUe_norm) :
    W1bUb_norm ≤ (Real.sqrt 2 * C + 2 * C ^ 2) * A ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hn_ge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have hl_pos : 0 < |l| := abs_pos.mpr hl
  have hnl_pos : 0 < (n : ℝ) ^ 2 + l ^ 2 := by positivity
  have hvnl_pos : 0 < (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  -- Term 1: `|ν n l|^{-1/2} * ν l² n² (n² + l²)⁻² ≤ 1`
  have hterm1 : ν * l ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(2 : ℝ)) ≤
      (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) := by
    have h1 : |ν * (n : ℝ) * l| = ν * |(n : ℝ)| * |l| := by
      rw [abs_mul, abs_mul, abs_of_pos hν0]
    rw [h1]
    have hnu_sq : ν = ν ^ (1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hν0]; norm_num
    have hnu_half : ν ^ (1 / 2 : ℝ) ≤ 1 := rpow_le_one_of_nonneg hν0 hν1 (by norm_num)
    -- `|(n)| * |l| ≤ ((n)² + l²) / 2 ≤ (n)² + l²` and `|(n)|^(3/2) |l|^(3/2) ≤ ((n)² + l²)^(3/2) ≤ ((n)² + l²)²`
    have hnl_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + l ^ 2 := by
      have : (1 : ℝ) ^ 2 ≤ |(n : ℝ)| ^ 2 := by nlinarith
      rw [sq_abs] at this; linarith [sq_nonneg l]
    have hprod_le : |(n : ℝ)| * |l| ≤ (n : ℝ) ^ 2 + l ^ 2 := by
      have hsq := sq_nonneg (|(n : ℝ)| - |l|)
      have hnsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
      have hlsq : |l| ^ 2 = l ^ 2 := sq_abs _
      linarith
    have hpow : (|(n : ℝ)| * |l|) ^ (3 / 2 : ℝ) ≤ ((n : ℝ) ^ 2 + l ^ 2) ^ (2 : ℝ) := by
      calc (|(n : ℝ)| * |l|) ^ (3 / 2 : ℝ)
          ≤ ((n : ℝ) ^ 2 + l ^ 2) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hprod_le (by norm_num)
        _ ≤ ((n : ℝ) ^ 2 + l ^ 2) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnl_ge1 (by norm_num)
    have hsplit : ν * l ^ 2 * (n : ℝ) ^ 2 =
        (ν * |(n : ℝ)| * |l|) ^ (1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) *
          (|(n : ℝ)| * |l|) ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hl_pos.le, Real.mul_rpow hν0.le hn_pos.le,
        Real.mul_rpow hn_pos.le hl_pos.le]
      have hnu' : ν ^ (1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) = ν := hnu_sq.symm
      have hn' : |(n : ℝ)| ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (3 / 2 : ℝ) = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hl' : |l| ^ (1 / 2 : ℝ) * |l| ^ (3 / 2 : ℝ) = l ^ 2 := by
        rw [← Real.rpow_add hl_pos]; norm_num
      calc ν * l ^ 2 * (n : ℝ) ^ 2
          = (ν ^ (1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ)) *
            (|l| ^ (1 / 2 : ℝ) * |l| ^ (3 / 2 : ℝ)) *
            (|(n : ℝ)| ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (3 / 2 : ℝ)) := by rw [hnu', hn', hl']
        _ = ν ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (1 / 2 : ℝ) * |l| ^ (1 / 2 : ℝ) *
            ν ^ (1 / 2 : ℝ) * (|(n : ℝ)| ^ (3 / 2 : ℝ) * |l| ^ (3 / 2 : ℝ)) := by ring
    rw [hsplit, Real.rpow_neg hnl_pos.le]
    have hinv_le : (|(n : ℝ)| * |l|) ^ (3 / 2 : ℝ) * (((n : ℝ) ^ 2 + l ^ 2) ^ (2 : ℝ))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hnl_pos _)]
      exact hpow
    have hstep : (ν * |(n : ℝ)| * |l|) ^ (1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) *
        (|(n : ℝ)| * |l|) ^ (3 / 2 : ℝ) * (((n : ℝ) ^ 2 + l ^ 2) ^ (2 : ℝ))⁻¹ =
        (ν * |(n : ℝ)| * |l|) ^ (1 / 2 : ℝ) *
          (ν ^ (1 / 2 : ℝ) * ((|(n : ℝ)| * |l|) ^ (3 / 2 : ℝ) *
            (((n : ℝ) ^ 2 + l ^ 2) ^ (2 : ℝ))⁻¹)) := by ring
    rw [hstep]
    have hprod1 : ν ^ (1 / 2 : ℝ) * ((|(n : ℝ)| * |l|) ^ (3 / 2 : ℝ) *
        (((n : ℝ) ^ 2 + l ^ 2) ^ (2 : ℝ))⁻¹) ≤ 1 := by
      calc ν ^ (1 / 2 : ℝ) * ((|(n : ℝ)| * |l|) ^ (3 / 2 : ℝ) *
            (((n : ℝ) ^ 2 + l ^ 2) ^ (2 : ℝ))⁻¹)
          ≤ 1 * 1 := by
            gcongr
        _ = 1 := one_mul 1
    calc (ν * |(n : ℝ)| * |l|) ^ (1 / 2 : ℝ) * _ ≤ (ν * |(n : ℝ)| * |l|) ^ (1 / 2 : ℝ) * 1 := by
          gcongr
      _ = (ν * |(n : ℝ)| * |l|) ^ (1 / 2 : ℝ) := mul_one _
  -- Term 2: `n² |l| (n² + l²)^{-5/4} A^{-2} ≤ |ν n l|^{1/2} A^{-1/2}`
  have hterm2 : (n : ℝ) ^ 2 * |l| * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ)) * A ^ (-(2 : ℝ)) ≤
      (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ)) := by
    have hA_32 : (|l| / ν) ^ (1 / 2 : ℝ) ≤ A ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hA_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      rwa [abs_div, abs_of_pos hν0] at h1
    have hA_split : A ^ (-(2 : ℝ)) = (A ^ (3 / 2 : ℝ))⁻¹ * A ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg hA_pos.le, ← Real.rpow_add hA_pos]; norm_num
    have hn_bound : (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ)) ≤
        |(n : ℝ)| ^ (-(1 / 2 : ℝ)) := by
      have h1 : ((n : ℝ) ^ 2) ^ (5 / 4 : ℝ) ≤ ((n : ℝ) ^ 2 + l ^ 2) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg l]) (by norm_num)
      have h2 : ((n : ℝ) ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ)) ≤ ((n : ℝ) ^ 2) ^ (-(5 / 4 : ℝ)) := by
        rw [Real.rpow_neg hnl_pos.le, Real.rpow_neg (sq_nonneg _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) h1
      have h3 : (n : ℝ) ^ 2 * ((n : ℝ) ^ 2) ^ (-(5 / 4 : ℝ)) = |(n : ℝ)| ^ (-(1 / 2 : ℝ)) := by
        have hnsq : (n : ℝ) ^ 2 = |(n : ℝ)| ^ (2 : ℝ) := by
          rw [← sq_abs (n : ℝ)]; norm_cast
        rw [hnsq, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
        norm_num
      calc (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ))
          ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2) ^ (-(5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = |(n : ℝ)| ^ (-(1 / 2 : ℝ)) := h3
    have hinv_A : (A ^ (3 / 2 : ℝ))⁻¹ ≤ ((|l| / ν) ^ (1 / 2 : ℝ))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hA_32
    have hsimp : |(n : ℝ)| ^ (-(1 / 2 : ℝ)) * |l| * ((|l| / ν) ^ (1 / 2 : ℝ))⁻¹ ≤
        (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos hν0]
      rw [Real.div_rpow hl_pos.le hν0.le, inv_div,
        Real.mul_rpow (by positivity) hl_pos.le, Real.mul_rpow hν0.le hn_pos.le]
      have hl_eq : |l| * (|l| ^ (1 / 2 : ℝ))⁻¹ = |l| ^ (1 / 2 : ℝ) := by
        calc |l| * (|l| ^ (1 / 2 : ℝ))⁻¹
            = |l| ^ (1 : ℝ) * |l| ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_one, Real.rpow_neg hl_pos.le]
          _ = |l| ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hl_pos]; norm_num
      have hn_le : |(n : ℝ)| ^ (-(1 / 2 : ℝ)) ≤ |(n : ℝ)| ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      calc |(n : ℝ)| ^ (-(1 / 2 : ℝ)) * |l| * (ν ^ (1 / 2 : ℝ) / |l| ^ (1 / 2 : ℝ))
          = ν ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (-(1 / 2 : ℝ)) * (|l| * (|l| ^ (1 / 2 : ℝ))⁻¹) := by
            ring
        _ = ν ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (-(1 / 2 : ℝ)) * |l| ^ (1 / 2 : ℝ) := by rw [hl_eq]
        _ ≤ ν ^ (1 / 2 : ℝ) * |(n : ℝ)| ^ (1 / 2 : ℝ) * |l| ^ (1 / 2 : ℝ) := by gcongr
    rw [hA_split]
    calc (n : ℝ) ^ 2 * |l| * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ)) *
          ((A ^ (3 / 2 : ℝ))⁻¹ * A ^ (-(1 / 2 : ℝ)))
        = ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ))) * |l| *
          (A ^ (3 / 2 : ℝ))⁻¹ * A ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ |(n : ℝ)| ^ (-(1 / 2 : ℝ)) * |l| * ((|l| / ν) ^ (1 / 2 : ℝ))⁻¹ *
          A ^ (-(1 / 2 : ℝ)) := by
            gcongr
      _ ≤ (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ)) := by gcongr
  -- Combine `F1e_norm + F2e_norm` into `W1eUe_norm ≤ 2 C² A^{-1/2}`
  have hW1e : W1eUe_norm ≤ 2 * C ^ 2 * A ^ (-(1 / 2 : ℝ)) := by
    have hF1' : F1e_norm ≤ C * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ)) := by
      calc F1e_norm ≤ C * (ν * l ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(2 : ℝ))) *
              A ^ (-(1 / 2 : ℝ)) := by linarith
        _ ≤ C * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ)) := by gcongr
    have hF2' : F2e_norm ≤ C * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ)) := by
      calc F2e_norm ≤ C * ((n : ℝ) ^ 2 * |l| * ((n : ℝ) ^ 2 + l ^ 2) ^ (-(5 / 4 : ℝ)) *
              A ^ (-(2 : ℝ))) := by linarith
        _ ≤ C * ((|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = C * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ)) := by ring
    have hmul : (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * W1eUe_norm ≤
        (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * (2 * C ^ 2 * A ^ (-(1 / 2 : ℝ))) := by
      have hsum : F1e_norm + F2e_norm ≤
          2 * C * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ)) := by linarith
      calc (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * W1eUe_norm
          ≤ C * (F1e_norm + F2e_norm) := h42
        _ ≤ C * (2 * C * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) * (2 * C ^ 2 * A ^ (-(1 / 2 : ℝ))) := by ring
    exact le_of_mul_le_mul_left hmul hvnl_pos
  calc W1bUb_norm ≤ Real.sqrt 2 * Ua_norm + W1eUe_norm := htri
    _ ≤ Real.sqrt 2 * (C * A ^ (-(1 / 2 : ℝ))) + 2 * C ^ 2 * A ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = (Real.sqrt 2 * C + 2 * C ^ 2) * A ^ (-(1 / 2 : ℝ)) := by ring

end PipePoiseuille
