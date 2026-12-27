-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PipeNeumannBochner
public import PipePoiseuille.Proofs.CylParseval
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Neumann Laplacian Regularity, Density, and Stokes Pressure Interpolation (Lemma 4.2)

Constructs:
1. Entire modified Bessel functions `besselEven m l`, `besselI m l` via elementary power series.
2. 1D variation-of-parameters smooth Neumann solver `solve_mode_neumann` for every `(n, k)` (`k ≠ 0`).
3. Density of `{ Δ φ | IsSmoothNeumannPipe Lz φ }` in the zero-axial-mean scalar `L²` space.
4. Direct slicewise proof of Lemma 4.2 (`stokes_pressure_interpolation`):
   `‖q‖_{L²} ≤ (5 + 4 * Lz) * ‖∇ w‖_{L²}^{1/2} * ‖w‖_{H²}^{1/2}`
   together with a smooth zero-mean approximating sequence `p_m → q`, `∇ p_m → dq`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Entire Power Series and Modified Bessel Functions -/

private def EntireCoeffs (c : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → Summable (fun j : ℕ => |c j| * R ^ j)

private def powerSeries (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' j : ℕ, c j * u ^ j

private def shiftCoeffs (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j + 1 : ℕ) : ℝ) * c (j + 1)

private lemma nat_succ_le_two_pow (j : ℕ) : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    push_cast at ih ⊢
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    linarith

private lemma EntireCoeffs.shift {c : ℕ → ℝ} (hc : EntireCoeffs c) :
    EntireCoeffs (shiftCoeffs c) := by
  intro R hR
  have hsum := (hc (2 * (R + 1)) (by positivity)).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hsum
  dsimp only [Function.comp_apply, shiftCoeffs]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ)),
    mul_comm ((j + 1 : ℕ) : ℝ) |c (j + 1)|, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := nat_succ_le_two_pow j
  have h2 : R ^ j ≤ (R + 1) ^ (j + 1) := by
    have hR1 : (1 : ℝ) ≤ R + 1 := by linarith
    calc R ^ j ≤ (R + 1) ^ j := pow_le_pow_left₀ hR (by linarith) j
      _ ≤ (R + 1) ^ (j + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) j) hR1
  calc ((j + 1 : ℕ) : ℝ) * R ^ j ≤ 2 ^ (j + 1) * (R + 1) ^ (j + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2 * (R + 1)) ^ (j + 1) := (mul_pow 2 (R + 1) (j + 1)).symm

private lemma EntireCoeffs.summable_at {c : ℕ → ℝ} (hc : EntireCoeffs c) (u : ℝ) :
    Summable (fun j : ℕ => c j * u ^ j) := by
  refine Summable.of_norm_bounded (hc |u| (abs_nonneg u)) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

private lemma powerSeries_hasDerivAt {c : ℕ → ℝ} (hc : EntireCoeffs c) (u : ℝ) :
    HasDerivAt (powerSeries c) (powerSeries (shiftCoeffs c) u) u := by
  let R : ℝ := |u| + 1
  have hR : 0 < R := by positivity
  let t : Set ℝ := Ioo (-R) R
  let g : ℕ → ℝ → ℝ := fun j y => c j * y ^ j
  let g' : ℕ → ℝ → ℝ := fun j y => match j with
    | 0 => 0
    | k + 1 => c (k + 1) * (((k + 1 : ℕ) : ℝ) * y ^ k)
  let bd : ℕ → ℝ := fun j => match j with
    | 0 => 0
    | k + 1 => |shiftCoeffs c k| * R ^ k
  have hbd_sum : Summable bd := by
    rw [← summable_nat_add_iff 1]
    simpa [bd] using hc.shift R hR.le
  have hg_deriv : ∀ j y, y ∈ t → HasDerivAt (g j) (g' j y) y := by
    intro j y _
    cases j with
    | zero => simpa [g, g'] using hasDerivAt_const y (c 0)
    | succ k =>
      simpa [g, g'] using (hasDerivAt_pow (k + 1) y).const_mul (c (k + 1))
  have hg'_le : ∀ j y, y ∈ t → ‖g' j y‖ ≤ bd j := by
    intro j y hy
    cases j with
    | zero => simp [g', bd]
    | succ k =>
      simp only [g', bd, shiftCoeffs, Real.norm_eq_abs, abs_mul, abs_pow]
      have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have h1 : |y| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg y) hyR k
      have h2 : |c (k + 1)| * (|((k + 1 : ℕ) : ℝ)| * |y| ^ k) =
          (|((k + 1 : ℕ) : ℝ)| * |c (k + 1)|) * |y| ^ k := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hu_mem : u ∈ t := ⟨by dsimp only [R]; linarith [neg_abs_le u], by dsimp only [R]; linarith [le_abs_self u]⟩
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, hR⟩
  have hd := hasDerivAt_tsum_of_isPreconnected hbd_sum isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_le h0_mem (hc.summable_at 0) hu_mem
  refine hd.congr_deriv ?_
  have hsum_g' : Summable (fun j => g' j u) :=
    Summable.of_norm_bounded hbd_sum (fun j => hg'_le j u hu_mem)
  rw [hsum_g'.tsum_eq_zero_add]
  simp only [g', zero_add, powerSeries, shiftCoeffs]
  congr 1; funext k; ring

private lemma contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have he : deriv f = fun x => fderiv ℝ f x 1 := rfl
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma powerSeries_contDiff_nat (n : ℕ) :
    ∀ {c : ℕ → ℝ}, EntireCoeffs c → ContDiff ℝ n (powerSeries c) := by
  induction n with
  | zero =>
    intro c hc
    exact contDiff_zero.mpr (Differentiable.continuous fun u => (powerSeries_hasDerivAt hc u).differentiableAt)
  | succ k ih =>
    intro c hc
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun u => (powerSeries_hasDerivAt hc u).differentiableAt, fun h => by simp at h, ?_⟩
    have hder : deriv (powerSeries c) = powerSeries (shiftCoeffs c) :=
      funext fun u => (powerSeries_hasDerivAt hc u).deriv
    rw [hder]
    exact ih hc.shift

private lemma powerSeries_contDiff {c : ℕ → ℝ} (hc : EntireCoeffs c) :
    ContDiff ℝ ∞ (powerSeries c) :=
  contDiff_infty.mpr fun n => powerSeries_contDiff_nat n hc

private def besselCoeff (m : ℕ) (l : ℝ) (j : ℕ) : ℝ :=
  (l ^ 2 / 4) ^ j / ((j.factorial : ℝ) * ((j + m).factorial : ℝ))

private lemma besselCoeff_nonneg (m : ℕ) (l : ℝ) (j : ℕ) : 0 ≤ besselCoeff m l j := by
  unfold besselCoeff; positivity

private lemma besselCoeff_entire (m : ℕ) (l : ℝ) : EntireCoeffs (besselCoeff m l) := by
  intro R hR
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    (Real.summable_pow_div_factorial (l ^ 2 / 4 * R))
  rw [abs_of_nonneg (besselCoeff_nonneg m l j)]
  unfold besselCoeff
  have hfac1 : (1 : ℝ) ≤ ((j + m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + m)
  have hfac0 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [mul_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) hfac0 (by nlinarith)

private def besselEven (m : ℕ) (l : ℝ) (u : ℝ) : ℝ :=
  powerSeries (besselCoeff m l) u

private lemma besselEven_contDiff (m : ℕ) (l : ℝ) : ContDiff ℝ ∞ (besselEven m l) :=
  powerSeries_contDiff (besselCoeff_entire m l)

private lemma besselEven_pos (m : ℕ) (l : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 < besselEven m l u := by
  have hsum := (besselCoeff_entire m l).summable_at u
  have hge := hsum.le_tsum 0 (fun j _ => mul_nonneg (besselCoeff_nonneg m l j) (pow_nonneg hu j))
  have h0 : 0 < besselCoeff m l 0 * u ^ 0 := by
    unfold besselCoeff; simp; positivity
  exact lt_of_lt_of_le h0 hge

private lemma besselEven_deriv_pos (m : ℕ) {l : ℝ} (hl : l ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    0 < deriv (besselEven m l) u := by
  unfold besselEven
  rw [(powerSeries_hasDerivAt (besselCoeff_entire m l) u).deriv]
  have hsum := (besselCoeff_entire m l).shift.summable_at u
  have hge := hsum.le_tsum 0 (fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (besselCoeff_nonneg m l (j + 1))) (pow_nonneg hu j))
  have h0 : 0 < shiftCoeffs (besselCoeff m l) 0 * u ^ 0 := by
    unfold shiftCoeffs besselCoeff
    have hl2 : 0 < l ^ 2 := sq_pos_of_ne_zero hl
    simp; positivity
  exact lt_of_lt_of_le h0 hge

private lemma besselEven_ode (m : ℕ) (l u : ℝ) :
    4 * (u * deriv (deriv (besselEven m l)) u + ((m : ℝ) + 1) * deriv (besselEven m l) u) =
      l ^ 2 * besselEven m l u := by
  have hc := besselCoeff_entire m l
  have hd1 : deriv (besselEven m l) = powerSeries (shiftCoeffs (besselCoeff m l)) :=
    funext fun y => (powerSeries_hasDerivAt hc y).deriv
  have hd2 : deriv (deriv (besselEven m l)) u =
      powerSeries (shiftCoeffs (shiftCoeffs (besselCoeff m l))) u := by
    rw [hd1]; exact (powerSeries_hasDerivAt hc.shift u).deriv
  rw [hd2, hd1]
  have hs1 := hc.shift.summable_at u
  have hs2 := hc.shift.shift.summable_at u
  have hs0 := hc.summable_at u
  -- Shift `u * ∑' j, c''_j u^j` by 1 so it aligns with `u^j`
  have hmul_u : u * powerSeries (shiftCoeffs (shiftCoeffs (besselCoeff m l))) u =
      ∑' j : ℕ, (match j with
        | 0 => (0 : ℝ)
        | k + 1 => shiftCoeffs (shiftCoeffs (besselCoeff m l)) k * u ^ (k + 1)) := by
    unfold powerSeries
    rw [← tsum_mul_left]
    have hsum_m : Summable (fun j : ℕ => match j with
        | 0 => (0 : ℝ)
        | k + 1 => shiftCoeffs (shiftCoeffs (besselCoeff m l)) k * u ^ (k + 1)) := by
      rw [← summable_nat_add_iff 1]
      exact (hs2.mul_left u).congr fun k => by dsimp only; rw [pow_succ]; ring
    rw [hsum_m.tsum_eq_zero_add, zero_add]
    congr 1; funext k; dsimp only; rw [pow_succ]; ring
  rw [hmul_u]
  unfold besselEven powerSeries
  have hsum_A : Summable (fun j : ℕ => match j with
      | 0 => (0 : ℝ)
      | k + 1 => shiftCoeffs (shiftCoeffs (besselCoeff m l)) k * u ^ (k + 1)) := by
    rw [← summable_nat_add_iff 1]
    exact (hs2.mul_left u).congr fun k => by dsimp only; rw [pow_succ]; ring
  have hsum_B : Summable (fun j : ℕ => ((m : ℝ) + 1) * (shiftCoeffs (besselCoeff m l) j * u ^ j)) :=
    hs1.mul_left _
  rw [← tsum_mul_left, ← hsum_A.tsum_add hsum_B, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext j
  cases j with
  | zero =>
    dsimp only [shiftCoeffs, besselCoeff]
    have hfac : ((1 + m).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [add_comm, Nat.factorial_succ]; push_cast; ring
    have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
    have hfm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_zero, zero_add,
      Nat.cast_one, one_mul, mul_one, hfac]
    field_simp [hfm, hfm1]
  | succ k =>
    dsimp only [shiftCoeffs, besselCoeff]
    have hfac_k2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfac_km2 : ((k + 2 + m).factorial : ℝ) = ((k : ℝ) + (m : ℝ) + 2) * ((k + 1 + m).factorial : ℝ) := by
      rw [show k + 2 + m = (k + 1 + m) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfac_k1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hfac_km1 : ((k + 1 + m).factorial : ℝ) ≠ 0 := by positivity
    have hne1 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : ((k : ℝ) + (m : ℝ) + 2) ≠ 0 := by positivity
    have hpow : (l ^ 2 / 4) ^ (k + 2) = (l ^ 2 / 4) * (l ^ 2 / 4) ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
    rw [show k + 1 + 1 = k + 2 by omega, hfac_k2, hfac_km2, hpow]
    push_cast
    field_simp [hfac_k1, hfac_km1, hne1, hne2]
    ring

private def besselI (m : ℕ) (l r : ℝ) : ℝ :=
  r ^ m * besselEven m l (r ^ 2)

private lemma besselI_contDiff (m : ℕ) (l : ℝ) : ContDiff ℝ ∞ (besselI m l) :=
  (contDiff_id.pow m).mul ((besselEven_contDiff m l).comp (contDiff_id.pow 2))

private lemma besselI_pos (m : ℕ) (l : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < besselI m l r :=
  mul_pos (pow_pos hr m) (besselEven_pos m l (sq_nonneg r))

private lemma besselI_hasDerivAt (m : ℕ) (l r : ℝ) :
    HasDerivAt (besselI m l)
      ((m : ℝ) * r ^ (m - 1) * besselEven m l (r ^ 2) +
        2 * r ^ (m + 1) * deriv (besselEven m l) (r ^ 2)) r := by
  have hd_h : HasDerivAt (fun s => besselEven m l (s ^ 2))
      (deriv (besselEven m l) (r ^ 2) * (2 * r)) r := by
    have h1 : HasDerivAt (besselEven m l) (deriv (besselEven m l) (r ^ 2)) (r ^ 2) :=
      ((besselEven_contDiff m l).differentiable (by simp) (r ^ 2)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r :=
      (hasDerivAt_pow 2 r).congr_deriv (by norm_num)
    exact HasDerivAt.comp r h1 h2
  have hprod := (hasDerivAt_pow m r).fun_mul hd_h
  refine hprod.congr_deriv ?_
  rw [pow_succ]; ring

private lemma besselI_deriv_pos (m : ℕ) {l : ℝ} (hl : l ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < deriv (besselI m l) r := by
  rw [(besselI_hasDerivAt m l r).deriv]
  have h1 : 0 ≤ (m : ℝ) * r ^ (m - 1) * besselEven m l (r ^ 2) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hr.le _)) (besselEven_pos m l (sq_nonneg r)).le
  have h2 : 0 < 2 * r ^ (m + 1) * deriv (besselEven m l) (r ^ 2) :=
    mul_pos (mul_pos two_pos (pow_pos hr _)) (besselEven_deriv_pos m hl (sq_nonneg r))
  linarith

private lemma besselI_ode (m : ℕ) (l : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun s => s * deriv (besselI m l) s) r =
      ((m : ℝ) ^ 2 / r + l ^ 2 * r) * besselI m l r := by
  have hru : (fun s => s * deriv (besselI m l) s) =
      fun s => (m : ℝ) * s ^ m * besselEven m l (s ^ 2) +
        2 * s ^ (m + 2) * deriv (besselEven m l) (s ^ 2) := by
    funext s
    rw [(besselI_hasDerivAt m l s).deriv]
    cases m with
    | zero => simp [pow_succ]; ring
    | succ k => simp [pow_succ]; ring
  rw [hru]
  have hsq_d : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r :=
    (hasDerivAt_pow 2 r).congr_deriv (by norm_num)
  have hd_h : HasDerivAt (fun s => besselEven m l (s ^ 2))
      (deriv (besselEven m l) (r ^ 2) * (2 * r)) r :=
    HasDerivAt.comp r ((besselEven_contDiff m l).differentiable (by simp) (r ^ 2)).hasDerivAt hsq_d
  have hd_h' : HasDerivAt (fun s => deriv (besselEven m l) (s ^ 2))
      (deriv (deriv (besselEven m l)) (r ^ 2) * (2 * r)) r := by
    have hc' : ContDiff ℝ ∞ (deriv (besselEven m l)) := contDiff_deriv_infty (besselEven_contDiff m l)
    exact HasDerivAt.comp r (hc'.differentiable (by simp) (r ^ 2)).hasDerivAt hsq_d
  have hd1 := ((hasDerivAt_pow m r).const_mul (m : ℝ)).fun_mul hd_h
  have hd2 := ((hasDerivAt_pow (m + 2) r).const_mul (2 : ℝ)).fun_mul hd_h'
  rw [(hd1.fun_add hd2).deriv]
  have hode := besselEven_ode m l (r ^ 2)
  have hrpow : r ^ m = r * r ^ (m - 1) ∨ m = 0 := by
    cases m with
    | zero => right; rfl
    | succ k => left; rw [pow_succ']; simp
  unfold besselI
  rcases hrpow with hrm | rfl
  · have h1 : r ^ (m + 1) = r ^ m * r := pow_succ r m
    have h2 : r ^ (m + 2) = r ^ m * r ^ 2 := by rw [pow_add]
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub, h1, h2]
    push_cast
    field_simp [hr]
    have h4 : (m : ℝ) * ((m : ℝ) * r ^ (m - 1)) * r = (m : ℝ) ^ 2 * r ^ m := by
      calc (m : ℝ) * ((m : ℝ) * r ^ (m - 1)) * r = (m : ℝ) ^ 2 * (r * r ^ (m - 1)) := by ring
        _ = (m : ℝ) ^ 2 * r ^ m := by rw [← hrm]
    linear_combination besselEven m l (r ^ 2) * h4 + r ^ m * r ^ 2 * hode
  · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, zero_pow two_ne_zero, zero_div]
    simp only [Nat.cast_zero, zero_add, one_mul] at hode
    norm_num
    linear_combination r * hode

/-! ## 2. 1D Variation-of-Parameters Smooth Neumann Solver -/

private lemma contDiff_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ s in a..x, f s) := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (Differentiable.continuous fun x =>
      (intervalIntegral.integral_hasDerivAt_right
        (hf.continuous.intervalIntegrable a x)
        (hf.continuous.stronglyMeasurableAtFilter _ _)
        hf.continuous.continuousAt).differentiableAt)
  | succ k =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun x => (intervalIntegral.integral_hasDerivAt_right
        (hf.continuous.intervalIntegrable a x)
        (hf.continuous.stronglyMeasurableAtFilter _ _)
        hf.continuous.continuousAt).differentiableAt, fun h => by simp at h, ?_⟩
    have hder : deriv (fun x => ∫ s in a..x, f s) = f := funext fun x =>
      (intervalIntegral.integral_hasDerivAt_right
        (hf.continuous.intervalIntegrable a x)
        (hf.continuous.stronglyMeasurableAtFilter _ _)
        hf.continuous.continuousAt).deriv
    rw [hder]
    exact hf.of_le (by simp)

/-- Polar 3D Laplacian identity for smooth `F : Space3 → ℂ` at `r > 0`. -/
private lemma polar_laplacian_eq {F : Space3 → ℂ} (hF : ContDiff ℝ ∞ F) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    ∑ i : Fin 3, partial3 i (partial3 i F) (cylPt r θ z) =
      deriv (fun s => deriv (fun t => F (cylPt t θ z)) s) r +
        (r⁻¹ : ℝ) • deriv (fun t => F (cylPt t θ z)) r +
        ((r ^ 2)⁻¹ : ℝ) • deriv (fun τ => deriv (fun σ => F (cylPt r σ z)) τ) θ +
        deriv (fun s => deriv (fun t => F (cylPt r θ t)) s) z := by
  have hpi (i : Fin 3) : ContDiff ℝ ∞ (partial3 i F) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hsymm (i j : Fin 3) (x : Space3) : partial3 i (partial3 j F) x = partial3 j (partial3 i F) x := by
    have hd := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hs := (hF.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    unfold partial3
    rw [fderiv_clm_apply hd (differentiableAt_const (basis3 j)),
      fderiv_clm_apply hd (differentiableAt_const (basis3 i))]
    simpa using hs (basis3 i) (basis3 j)
  have hc_r : ∀ s : ℝ, HasDerivAt (fun t => F (cylPt t θ z))
      (Real.cos θ • partial3 0 F (cylPt s θ z) + Real.sin θ • partial3 1 F (cylPt s θ z)) s := fun s => by
    have heq : (fun t => cylPt t θ z) =
        fun t => t • (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) + z • basis3 2 := by
      funext t; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
    have hd_c : HasDerivAt (fun t => cylPt t θ z) (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) s := by
      rw [heq]; simpa using ((hasDerivAt_id s).smul_const (Real.cos θ • basis3 0 + Real.sin θ • basis3 1)).add_const (z • basis3 2)
    have hcomp := (hF.differentiable (by simp) (cylPt s θ z)).hasFDerivAt.comp_hasDerivAt s hd_c
    refine hcomp.congr_deriv ?_; simp [map_add, map_smul, partial3]
  have hd_r1 : deriv (fun t => F (cylPt t θ z)) r =
      Real.cos θ • partial3 0 F (cylPt r θ z) + Real.sin θ • partial3 1 F (cylPt r θ z) :=
    (hc_r r).deriv
  have hd_r2 : deriv (fun s => deriv (fun t => F (cylPt t θ z)) s) r =
      (Real.cos θ ^ 2) • partial3 0 (partial3 0 F) (cylPt r θ z) +
      (2 * Real.cos θ * Real.sin θ) • partial3 0 (partial3 1 F) (cylPt r θ z) +
      (Real.sin θ ^ 2) • partial3 1 (partial3 1 F) (cylPt r θ z) := by
    have hfun : (fun s => deriv (fun t => F (cylPt t θ z)) s) =
        fun s => Real.cos θ • partial3 0 F (cylPt s θ z) + Real.sin θ • partial3 1 F (cylPt s θ z) :=
      funext fun s => (hc_r s).deriv
    rw [hfun]
    have hd_p (i : Fin 3) : HasDerivAt (fun s => partial3 i F (cylPt s θ z))
        (Real.cos θ • partial3 0 (partial3 i F) (cylPt r θ z) +
          Real.sin θ • partial3 1 (partial3 i F) (cylPt r θ z)) r := by
      have heq : (fun t => cylPt t θ z) =
          fun t => t • (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) + z • basis3 2 := by
        funext t; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
      have hd_c : HasDerivAt (fun t => cylPt t θ z) (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) r := by
        rw [heq]; simpa using ((hasDerivAt_id r).smul_const (Real.cos θ • basis3 0 + Real.sin θ • basis3 1)).add_const (z • basis3 2)
      have hcomp := ((hpi i).differentiable (by simp) (cylPt r θ z)).hasFDerivAt.comp_hasDerivAt r hd_c
      refine hcomp.congr_deriv ?_; simp [map_add, map_smul, partial3]
    have hd_tot : HasDerivAt (fun s => Real.cos θ • partial3 0 F (cylPt s θ z) + Real.sin θ • partial3 1 F (cylPt s θ z))
        (Real.cos θ • (Real.cos θ • partial3 0 (partial3 0 F) (cylPt r θ z) + Real.sin θ • partial3 1 (partial3 0 F) (cylPt r θ z)) +
         Real.sin θ • (Real.cos θ • partial3 0 (partial3 1 F) (cylPt r θ z) + Real.sin θ • partial3 1 (partial3 1 F) (cylPt r θ z))) r :=
      ((hd_p 0).const_smul (Real.cos θ)).add ((hd_p 1).const_smul (Real.sin θ))
    rw [hd_tot.deriv]
    rw [hsymm 1 0 (cylPt r θ z)]
    simp only [smul_add, smul_smul, ← add_smul]
    module
  have hc_th : ∀ τ : ℝ, HasDerivAt (fun σ => F (cylPt r σ z))
      ((-r * Real.sin τ) • partial3 0 F (cylPt r τ z) + (r * Real.cos τ) • partial3 1 F (cylPt r τ z)) τ := fun τ => by
    have heq : (fun σ => cylPt r σ z) =
        fun σ => (r * Real.cos σ) • basis3 0 + (r * Real.sin σ) • basis3 1 + z • basis3 2 := by
      funext σ; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
    have hd_c : HasDerivAt (fun σ => cylPt r σ z)
        ((-r * Real.sin τ) • basis3 0 + (r * Real.cos τ) • basis3 1) τ := by
      rw [heq]
      have h0 := ((Real.hasDerivAt_cos τ).const_mul r).smul_const (basis3 0)
      have h1 := ((Real.hasDerivAt_sin τ).const_mul r).smul_const (basis3 1)
      refine ((h0.add h1).add_const (z • basis3 2)).congr_deriv ?_
      ext i; fin_cases i <;> simp [basis3] <;> ring
    have hcomp := (hF.differentiable (by simp) (cylPt r τ z)).hasFDerivAt.comp_hasDerivAt τ hd_c
    refine hcomp.congr_deriv ?_; simp [map_add, map_smul, partial3]
  have hd_th2 : deriv (fun τ => deriv (fun σ => F (cylPt r σ z)) τ) θ =
      (-r * Real.cos θ) • partial3 0 F (cylPt r θ z) + (-r * Real.sin θ) • partial3 1 F (cylPt r θ z) +
      (r ^ 2 * Real.sin θ ^ 2) • partial3 0 (partial3 0 F) (cylPt r θ z) +
      (-2 * r ^ 2 * Real.cos θ * Real.sin θ) • partial3 0 (partial3 1 F) (cylPt r θ z) +
      (r ^ 2 * Real.cos θ ^ 2) • partial3 1 (partial3 1 F) (cylPt r θ z) := by
    have hfun : (fun τ => deriv (fun σ => F (cylPt r σ z)) τ) =
        fun τ => (-r * Real.sin τ) • partial3 0 F (cylPt r τ z) +
          (r * Real.cos τ) • partial3 1 F (cylPt r τ z) :=
      funext fun τ => (hc_th τ).deriv
    rw [hfun]
    have hd_p (i : Fin 3) : HasDerivAt (fun τ => partial3 i F (cylPt r τ z))
        ((-r * Real.sin θ) • partial3 0 (partial3 i F) (cylPt r θ z) +
          (r * Real.cos θ) • partial3 1 (partial3 i F) (cylPt r θ z)) θ := by
      have heq : (fun σ => cylPt r σ z) =
          fun σ => (r * Real.cos σ) • basis3 0 + (r * Real.sin σ) • basis3 1 + z • basis3 2 := by
        funext σ; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
      have hd_c : HasDerivAt (fun σ => cylPt r σ z)
          ((-r * Real.sin θ) • basis3 0 + (r * Real.cos θ) • basis3 1) θ := by
        rw [heq]
        have h0 := ((Real.hasDerivAt_cos θ).const_mul r).smul_const (basis3 0)
        have h1 := ((Real.hasDerivAt_sin θ).const_mul r).smul_const (basis3 1)
        refine ((h0.add h1).add_const (z • basis3 2)).congr_deriv ?_
        ext i; fin_cases i <;> simp [basis3] <;> ring
      have hcomp := ((hpi i).differentiable (by simp) (cylPt r θ z)).hasFDerivAt.comp_hasDerivAt θ hd_c
      refine hcomp.congr_deriv ?_; simp [map_add, map_smul, partial3]
    have h0 := ((Real.hasDerivAt_sin θ).const_mul (-r)).fun_smul (hd_p 0)
    have h1 := ((Real.hasDerivAt_cos θ).const_mul r).fun_smul (hd_p 1)
    rw [(h0.fun_add h1).deriv, hsymm 1 0 (cylPt r θ z)]
    simp only [smul_add, smul_smul]
    module
  have hc_z : ∀ s : ℝ, HasDerivAt (fun t => F (cylPt r θ t)) (partial3 2 F (cylPt r θ s)) s := fun s => by
    have heq : (fun t => cylPt r θ t) =
        fun t => (r * Real.cos θ) • basis3 0 + (r * Real.sin θ) • basis3 1 + t • basis3 2 := by
      funext t; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
    have hd_c : HasDerivAt (fun t => cylPt r θ t) (basis3 2) s := by
      rw [heq]; simpa using ((hasDerivAt_id s).smul_const (basis3 2)).const_add
        ((r * Real.cos θ) • basis3 0 + (r * Real.sin θ) • basis3 1)
    exact (hF.differentiable (by simp) (cylPt r θ s)).hasFDerivAt.comp_hasDerivAt s hd_c
  have hd_z2 : deriv (fun s => deriv (fun t => F (cylPt r θ t)) s) z =
      partial3 2 (partial3 2 F) (cylPt r θ z) := by
    have hfun : (fun s => deriv (fun t => F (cylPt r θ t)) s) = fun s => partial3 2 F (cylPt r θ s) :=
      funext fun s => (hc_z s).deriv
    rw [hfun]
    have heq : (fun t => cylPt r θ t) =
        fun t => (r * Real.cos θ) • basis3 0 + (r * Real.sin θ) • basis3 1 + t • basis3 2 := by
      funext t; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
    have hd_c : HasDerivAt (fun t => cylPt r θ t) (basis3 2) z := by
      rw [heq]; simpa using ((hasDerivAt_id z).smul_const (basis3 2)).const_add
        ((r * Real.cos θ) • basis3 0 + (r * Real.sin θ) • basis3 1)
    exact (((hpi 2).differentiable (by simp) (cylPt r θ z)).hasFDerivAt.comp_hasDerivAt z hd_c).deriv
  rw [hd_r1, hd_r2, hd_th2, hd_z2, Fin.sum_univ_three]
  simp only [smul_add, smul_smul]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hrne : r ≠ 0 := hr.ne'
  have hcoeff0 : Real.cos θ ^ 2 + (r ^ 2)⁻¹ * (r ^ 2 * Real.sin θ ^ 2) = 1 := by
    field_simp [hrne]; linarith
  have hcoeff1 : Real.sin θ ^ 2 + (r ^ 2)⁻¹ * (r ^ 2 * Real.cos θ ^ 2) = 1 := by
    field_simp [hrne]; linarith
  have hcoeff01 : 2 * Real.cos θ * Real.sin θ + (r ^ 2)⁻¹ * (-2 * r ^ 2 * Real.cos θ * Real.sin θ) = 0 := by
    field_simp [hrne]; ring
  have hcoeff_a : r⁻¹ * Real.cos θ + (r ^ 2)⁻¹ * (-r * Real.cos θ) = 0 := by
    field_simp [hrne]; ring
  have hcoeff_b : r⁻¹ * Real.sin θ + (r ^ 2)⁻¹ * (-r * Real.sin θ) = 0 := by
    field_simp [hrne]; ring
  have hrearr :
      ((Real.cos θ ^ 2) • partial3 0 (partial3 0 F) (cylPt r θ z) +
        (2 * Real.cos θ * Real.sin θ) • partial3 0 (partial3 1 F) (cylPt r θ z) +
        (Real.sin θ ^ 2) • partial3 1 (partial3 1 F) (cylPt r θ z)) +
      ((r⁻¹ * Real.cos θ) • partial3 0 F (cylPt r θ z) + (r⁻¹ * Real.sin θ) • partial3 1 F (cylPt r θ z)) +
      (((r ^ 2)⁻¹ * (-r * Real.cos θ)) • partial3 0 F (cylPt r θ z) +
        ((r ^ 2)⁻¹ * (-r * Real.sin θ)) • partial3 1 F (cylPt r θ z) +
        ((r ^ 2)⁻¹ * (r ^ 2 * Real.sin θ ^ 2)) • partial3 0 (partial3 0 F) (cylPt r θ z) +
        ((r ^ 2)⁻¹ * (-2 * r ^ 2 * Real.cos θ * Real.sin θ)) • partial3 0 (partial3 1 F) (cylPt r θ z) +
        ((r ^ 2)⁻¹ * (r ^ 2 * Real.cos θ ^ 2)) • partial3 1 (partial3 1 F) (cylPt r θ z)) +
      partial3 2 (partial3 2 F) (cylPt r θ z) =
      (Real.cos θ ^ 2 + (r ^ 2)⁻¹ * (r ^ 2 * Real.sin θ ^ 2)) • partial3 0 (partial3 0 F) (cylPt r θ z) +
      (Real.sin θ ^ 2 + (r ^ 2)⁻¹ * (r ^ 2 * Real.cos θ ^ 2)) • partial3 1 (partial3 1 F) (cylPt r θ z) +
      (2 * Real.cos θ * Real.sin θ + (r ^ 2)⁻¹ * (-2 * r ^ 2 * Real.cos θ * Real.sin θ)) • partial3 0 (partial3 1 F) (cylPt r θ z) +
      (r⁻¹ * Real.cos θ + (r ^ 2)⁻¹ * (-r * Real.cos θ)) • partial3 0 F (cylPt r θ z) +
      (r⁻¹ * Real.sin θ + (r ^ 2)⁻¹ * (-r * Real.sin θ)) • partial3 1 F (cylPt r θ z) +
      partial3 2 (partial3 2 F) (cylPt r θ z) := by module
  rw [hrearr, hcoeff0, hcoeff1, hcoeff01, hcoeff_a, hcoeff_b]
  simp only [one_smul, zero_smul, add_zero]

/-- Variation-of-parameters smooth Neumann solver on `Ω_L` for a single mode `(n, k)` (`k ≠ 0`)
and any compactly supported smooth radial profile `g` on `(0, 1)`. -/
theorem solve_mode_neumann {Lz : ℝ} (hL : 0 < Lz) (n k : ℤ) (hk : k ≠ 0) {g : ℝ → ℝ}
    (hg_sm : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_sub : tsupport g ⊆ Ioo (0 : ℝ) 1) :
    ∃ φ_re φ_im : Space3 → ℝ,
      IsSmoothNeumannPipe Lz φ_re ∧ IsSmoothNeumannPipe Lz φ_im ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ z : ℝ,
        (lap3RScalar φ_re (cylPt r θ z) : ℂ) + Complex.I * (lap3RScalar φ_im (cylPt r θ z) : ℂ) =
          (g r : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * θ + axialWave Lz k * z : ℝ) : ℂ)) := by
  let m : ℕ := n.natAbs
  let l : ℝ := axialWave Lz k
  have hl : l ≠ 0 := by
    unfold l axialWave
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    positivity
  -- Find `δ ∈ (0, 1/2)` such that `g r = 0` for all `r ≤ δ`
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_zero⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ r ≤ δ, g r = 0 := by
    by_cases hne : (tsupport g).Nonempty
    · obtain ⟨x0, hx0_mem, hx0_min⟩ := hg_supp.isCompact.exists_isMinOn hne continuousOn_id
      have hx0_pos : 0 < x0 := (hg_sub hx0_mem).1
      refine ⟨min (x0 / 2) (1 / 4), by positivity, by linarith [min_le_right (x0 / 2) (1 / 4)], fun r hr => ?_⟩
      by_contra hgr
      have hmem : r ∈ tsupport g := subset_tsupport g (Function.mem_support.mpr hgr)
      have hle : x0 ≤ r := hx0_min hmem
      have hr_lt : r < x0 := lt_of_le_of_lt hr (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hx0_pos))
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 4, by norm_num, by norm_num, fun r _ => ?_⟩
      by_contra hgr
      have hmem : r ∈ tsupport g := subset_tsupport g (Function.mem_support.mpr hgr)
      rw [hne] at hmem; exact hmem
  let u₁ : ℝ → ℝ := besselI m l
  let h : ℝ → ℝ := besselEven m l
  have hu1_sm : ContDiff ℝ ∞ u₁ := besselI_contDiff m l
  have hh_sm : ContDiff ℝ ∞ h := besselEven_contDiff m l
  let J : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, s * u₁ s * g s
  have hJ_sm : ContDiff ℝ ∞ J :=
    contDiff_intervalIntegral ((contDiff_id.mul hu1_sm).mul hg_sm) 0
  have hJ_deriv (r : ℝ) : HasDerivAt J (r * u₁ r * g r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (((contDiff_id.mul hu1_sm).mul hg_sm).continuous.intervalIntegrable 0 r)
      (((contDiff_id.mul hu1_sm).mul hg_sm).continuous.stronglyMeasurableAtFilter _ _)
      ((contDiff_id.mul hu1_sm).mul hg_sm).continuous.continuousAt
  have hJ_zero : ∀ r ≤ δ, J r = 0 := fun r hr => by
    dsimp only [J]
    calc ∫ s in (0 : ℝ)..r, s * u₁ s * g s
        = ∫ _ in (0 : ℝ)..r, (0 : ℝ) := intervalIntegral.integral_congr fun s hs => by
          have hs_le : s ≤ δ := by
            rcases le_or_gt 0 r with h0r | hr0
            · rw [Set.uIcc_of_le h0r] at hs; exact hs.2.trans hr
            · rw [Set.uIcc_of_ge hr0.le] at hs; exact hs.2.trans hδ_pos.le
          simp [hδ_zero s hs_le]
      _ = 0 := intervalIntegral.integral_zero
  let vp : ℝ → ℝ := fun r => if r ≤ δ / 2 then 0 else J r / (r * u₁ r ^ 2)
  have hvp_zero : ∀ r ≤ δ, vp r = 0 := fun r hr => by
    dsimp only [vp]; split_ifs
    · rfl
    · rw [hJ_zero r hr, zero_div]
  have hvp_sm : ContDiff ℝ ∞ vp := by
    rw [contDiff_iff_contDiffAt]
    intro r
    rcases lt_or_ge r δ with hr_lt | hr_ge
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hr_lt] with s hs
      exact hvp_zero s hs.le
    · have hr_gt : δ / 2 < r := by linarith
      have hden_ne : r * u₁ r ^ 2 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 2 (besselI_pos m l (by linarith)).ne')
      have hcd : ContDiffAt ℝ ∞ (fun s => J s / (s * u₁ s ^ 2)) r :=
        (hJ_sm.contDiffAt).div ((contDiffAt_id.mul ((hu1_sm.contDiffAt).pow 2))) hden_ne
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr_gt] with s hs
      dsimp only [vp]; rw [if_neg (not_le.mpr hs)]
  let C_val : ℝ := -J 1 / (u₁ 1 * deriv u₁ 1)
  let v : ℝ → ℝ := fun r => C_val + ∫ t in (1 : ℝ)..r, vp t
  have hv_sm : ContDiff ℝ ∞ v := contDiff_const.add (contDiff_intervalIntegral hvp_sm 1)
  have hv_deriv (r : ℝ) : HasDerivAt v (vp r) r := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hvp_sm.continuous.intervalIntegrable 1 r)
      (hvp_sm.continuous.stronglyMeasurableAtFilter _ _)
      hvp_sm.continuous.continuousAt
    exact hd.const_add C_val
  have hv_const : ∀ r ≤ δ, v r = v 0 := fun r hr => by
    dsimp only [v]
    have h0 : ∫ t in (0 : ℝ)..r, vp t = 0 := by
      calc ∫ t in (0 : ℝ)..r, vp t
          = ∫ _ in (0 : ℝ)..r, (0 : ℝ) := intervalIntegral.integral_congr fun s hs => by
            have hs_le : s ≤ δ := by
              rcases le_or_gt 0 r with h0r | hr0
              · rw [Set.uIcc_of_le h0r] at hs; exact hs.2.trans hr
              · rw [Set.uIcc_of_ge hr0.le] at hs; exact hs.2.trans hδ_pos.le
            exact hvp_zero s hs_le
        _ = 0 := intervalIntegral.integral_zero
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hvp_sm.continuous.intervalIntegrable (μ := volume) 1 0)
      (hvp_sm.continuous.intervalIntegrable (μ := volume) 0 r)
    rw [h0, add_zero] at hsplit
    rw [← hsplit]
  -- Radial profile `w(r) = u₁(r) * v(r)` satisfies Neumann BC at `r = 1` and radial ODE on `(0, 1)`
  let w : ℝ → ℝ := fun r => u₁ r * v r
  have hw_deriv1 : deriv w 1 = 0 := by
    have hd := ((hu1_sm.differentiable (by simp) 1).hasDerivAt).fun_mul (hv_deriv 1)
    rw [hd.deriv]
    have hv1 : v 1 = C_val := by simp [v]
    have hvp1 : vp 1 = J 1 / (1 * u₁ 1 ^ 2) := by
      dsimp only [vp]; rw [if_neg (by linarith)]
    have hu1_pos : u₁ 1 ≠ 0 := (besselI_pos m l one_pos).ne'
    have hdu1_pos : deriv u₁ 1 ≠ 0 := (besselI_deriv_pos m hl one_pos).ne'
    rw [hv1, hvp1]
    dsimp only [C_val]
    field_simp [hu1_pos, hdu1_pos]
    ring
  have hw_ode : ∀ r > 0, deriv (fun s => s * deriv w s) r =
      ((m : ℝ) ^ 2 / r + l ^ 2 * r) * w r + r * g r := fun r hr => by
    have hw_d (s : ℝ) : deriv w s = deriv u₁ s * v s + u₁ s * vp s :=
      (((hu1_sm.differentiable (by simp) s).hasDerivAt).fun_mul (hv_deriv s)).deriv
    have hdu1_sm : ContDiff ℝ ∞ (deriv u₁) := contDiff_deriv_infty hu1_sm
    rcases lt_or_ge r δ with hr_lt | hr_ge
    · have hfeq : (fun s => s * deriv w s) =ᶠ[𝓝 r] fun s => v 0 * (s * deriv u₁ s) := by
        filter_upwards [Iio_mem_nhds hr_lt] with s hs
        rw [hw_d s, hvp_zero s hs.le, hv_const s hs.le]; ring
      have hd_cm : HasDerivAt (fun s => v 0 * (s * deriv u₁ s)) (v 0 * deriv (fun s => s * deriv u₁ s) r) r :=
        ((contDiff_id.mul hdu1_sm).differentiable (by simp) r).hasDerivAt.const_mul (v 0)
      rw [hfeq.deriv_eq, hd_cm.deriv]
      rw [besselI_ode m l hr.ne', hδ_zero r hr_lt.le]
      dsimp only [w, u₁]; rw [hv_const r hr_lt.le]; ring
    · have hr_gt : δ / 2 < r := by linarith
      have hfeq : (fun s => s * deriv w s) =ᶠ[𝓝 r]
          fun s => (s * deriv u₁ s) * v s + J s / u₁ s := by
        filter_upwards [Ioi_mem_nhds hr_gt] with s hs
        have hs_pos : 0 < s := lt_trans (half_pos hδ_pos) hs
        have hu1_ne : u₁ s ≠ 0 := (besselI_pos m l hs_pos).ne'
        rw [hw_d s]
        dsimp only [vp]; simp only [not_le.mpr hs, ↓reduceIte]
        field_simp [hs_pos.ne', hu1_ne]
      rw [hfeq.deriv_eq]
      have hd_ru : HasDerivAt (fun s => s * deriv u₁ s) (deriv (fun s => s * deriv u₁ s) r) r :=
        ((contDiff_id.mul hdu1_sm).differentiable (by simp) r).hasDerivAt
      have hd_a := hd_ru.fun_mul (hv_deriv r)
      have hd_b := (hJ_deriv r).fun_div ((hu1_sm.differentiable (by simp) r).hasDerivAt) (besselI_pos m l hr).ne'
      have hd_sum : HasDerivAt (fun s => (s * deriv u₁ s) * v s + J s / u₁ s)
          ((deriv (fun s => s * deriv u₁ s) r * v r + (r * deriv u₁ r) * vp r) +
           ((r * u₁ r * g r) * u₁ r - J r * deriv u₁ r) / u₁ r ^ 2) r :=
        hd_a.fun_add hd_b
      rw [hd_sum.deriv]
      have hode_u : deriv (fun s => s * deriv u₁ s) r = ((m : ℝ) ^ 2 / r + l ^ 2 * r) * u₁ r :=
        besselI_ode m l hr.ne'
      rw [hode_u]
      have hu1_ne : u₁ r ≠ 0 := (besselI_pos m l hr).ne'
      have hvp_r : vp r = J r / (r * u₁ r ^ 2) := by dsimp only [vp]; simp only [not_le.mpr hr_gt, ↓reduceIte]
      rw [hvp_r]
      dsimp only [w]
      field_simp [hr.ne', hu1_ne]
      ring
  -- Lift to 3D complex smooth function `Φ : Space3 → ℂ`
  let z_ang : Space3 → ℂ := fun x =>
    if 0 ≤ n then ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m
    else ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ m
  have hz_ang_sm : ContDiff ℝ ∞ z_ang := by
    have hc0 : ContDiff ℝ ∞ (fun x : Space3 => (x 0 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff
    have hc1 : ContDiff ℝ ∞ (fun x : Space3 => (x 1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff
    unfold z_ang
    split_ifs
    · exact (hc0.add (contDiff_const.mul hc1)).pow m
    · exact (hc0.sub (contDiff_const.mul hc1)).pow m
  have hv_rad_sm : ContDiff ℝ ∞ (fun x : Space3 => v (rad3 x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hradSq_sm : ContDiff ℝ ∞ radSq3 := by
      have hc0 : ContDiff ℝ ∞ (fun y : Space3 => y 0) := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff
      have hc1 : ContDiff ℝ ∞ (fun y : Space3 => y 1) := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff
      exact (hc0.pow 2).add (hc1.pow 2)
    rcases lt_or_ge (radSq3 x) (δ ^ 2) with hx_lt | hx_ge
    · refine (contDiffAt_const (c := v 0)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {y : Space3 | radSq3 y < δ ^ 2} := isOpen_lt hradSq_sm.continuous continuous_const
      filter_upwards [hopen.mem_nhds hx_lt] with y hy
      have hr_le : rad3 y ≤ δ := by
        unfold rad3; exact (Real.sqrt_le_sqrt hy.le).trans_eq (Real.sqrt_sq hδ_pos.le)
      exact hv_const (rad3 y) hr_le
    · have hx_pos : 0 < radSq3 x := lt_of_lt_of_le (sq_pos_of_pos hδ_pos) hx_ge
      have hrad_cd : ContDiffAt ℝ ∞ rad3 x :=
        (ContDiffAt.sqrt (n := ∞) hradSq_sm.contDiffAt hx_pos.ne')
      exact (hv_sm.contDiffAt).comp x hrad_cd
  let Φ : Space3 → ℂ := fun x =>
    z_ang x * ((h (radSq3 x) * v (rad3 x) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((l * x 2 : ℝ) : ℂ))
  have hΦ_sm : ContDiff ℝ ∞ Φ := by
    have hradSq_sm : ContDiff ℝ ∞ radSq3 := by
      have hc0 : ContDiff ℝ ∞ (fun y : Space3 => y 0) := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff
      have hc1 : ContDiff ℝ ∞ (fun y : Space3 => y 1) := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff
      exact (hc0.pow 2).add (hc1.pow 2)
    have h2 : ContDiff ℝ ∞ (fun x : Space3 => ((h (radSq3 x) * v (rad3 x) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hh_sm.comp hradSq_sm).mul hv_rad_sm)
    have h3 : ContDiff ℝ ∞ (fun x : Space3 => Complex.exp (Complex.I * ((l * x 2 : ℝ) : ℂ))) := by
      have hc2 : ContDiff ℝ ∞ (fun x : Space3 => ((l * x 2 : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff)
      exact Complex.contDiff_exp.comp (contDiff_const.mul hc2)
    exact (hz_ang_sm.mul h2).mul h3
  have hΦ_cyl (r θ z : ℝ) (hr : 0 ≤ r) :
      Φ (cylPt r θ z) = (w r : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * θ + l * z : ℝ) : ℂ)) := by
    have hradSq : radSq3 (cylPt r θ z) = r ^ 2 := by
      unfold radSq3 cylPt mkSpace3; simp only [WithLp.equiv_symm_apply]
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hrad : rad3 (cylPt r θ z) = r := by unfold rad3; rw [hradSq, Real.sqrt_sq hr]
    have hz_eq : z_ang (cylPt r θ z) = (r ^ m : ℝ) * Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
      unfold z_ang cylPt mkSpace3
      simp only [WithLp.equiv_symm_apply]
      split_ifs with hn
      · have hnm_c : (m : ℂ) = (n : ℂ) := by
          dsimp only [m]
          have h1 : (n.natAbs : ℤ) = n := Int.ofNat_natAbs_of_nonneg hn
          have h2 : ((n.natAbs : ℤ) : ℂ) = (n : ℂ) := congrArg Int.cast h1
          simpa using h2
        have h1 : (r : ℂ) * Complex.cos (θ : ℂ) + Complex.I * ((r : ℂ) * Complex.sin (θ : ℂ)) =
            (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I]; ring
        push_cast
        rw [h1, mul_pow, ← Complex.exp_nat_mul, hnm_c]
        congr 2; ring
      · have hnm_c : -((m : ℂ)) = (n : ℂ) := by
          dsimp only [m]
          have hlt : n < 0 := not_le.mp hn
          have h1 : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hlt.le
          have h2 : ((n.natAbs : ℤ) : ℂ) = ((-n : ℤ) : ℂ) := congrArg Int.cast h1
          simp only [Int.cast_natCast, Int.cast_neg] at h2
          linear_combination -h2
        have h1 : (r : ℂ) * Complex.cos (θ : ℂ) - Complex.I * ((r : ℂ) * Complex.sin (θ : ℂ)) =
            (r : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
        push_cast
        rw [h1, mul_pow, ← Complex.exp_nat_mul]
        congr 2
        calc (m : ℂ) * (-(θ : ℂ) * Complex.I) = Complex.I * ((-((m : ℂ))) * (θ : ℂ)) := by ring
          _ = Complex.I * ((n : ℂ) * (θ : ℂ)) := by rw [hnm_c]
    dsimp only [Φ]
    rw [hz_eq, hradSq, hrad]
    have hx2 : (cylPt r θ z) 2 = z := by simp [cylPt, mkSpace3]
    rw [hx2]
    dsimp only [w, u₁, besselI]
    push_cast
    calc ((r : ℂ) ^ m * Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ)))) *
          ((h (r ^ 2) : ℂ) * (v r : ℂ)) * Complex.exp (Complex.I * ((l : ℂ) * (z : ℂ)))
        = ((r : ℂ) ^ m * (h (r ^ 2) : ℂ) * (v r : ℂ)) *
          (Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ))) * Complex.exp (Complex.I * ((l : ℂ) * (z : ℂ)))) := by ring
      _ = ((r : ℂ) ^ m * (h (r ^ 2) : ℂ) * (v r : ℂ)) *
          Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) + (l : ℂ) * (z : ℂ))) := by
        rw [← Complex.exp_add]; congr 2; ring
  -- Real and imaginary parts of `Φ`
  let φ_re : Space3 → ℝ := fun x => (Φ x).re
  let φ_im : Space3 → ℝ := fun x => (Φ x).im
  have hre_sm : ContDiff ℝ ∞ φ_re := Complex.reCLM.contDiff.comp hΦ_sm
  have him_sm : ContDiff ℝ ∞ φ_im := Complex.imCLM.contDiff.comp hΦ_sm
  have hΦ_per : IsAxialPeriodic Lz Φ := fun x => by
    have hz_sh : z_ang (shiftZ Lz x) = z_ang x := by simp [z_ang, shiftZ, mkSpace3]
    have hr2_sh : radSq3 (shiftZ Lz x) = radSq3 x := by simp [radSq3, shiftZ, mkSpace3]
    have hr_sh : rad3 (shiftZ Lz x) = rad3 x := by simp [rad3, hr2_sh]
    have hx2_sh : (shiftZ Lz x) 2 = x 2 + Lz := by simp [shiftZ, mkSpace3]
    dsimp only [Φ]
    rw [hz_sh, hr2_sh, hr_sh, hx2_sh]
    congr 1
    have hper : Complex.I * ((l * (x 2 + Lz) : ℝ) : ℂ) =
        Complex.I * ((l * x 2 : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [l, axialWave]
      have hLz_ne : (Lz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      push_cast; field_simp [hLz_ne]
    rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hΦ_zero_mean (x : Space3) : ∫ z in Ioo (0 : ℝ) Lz, Φ (mkSpace3 (x 0) (x 1) z) = 0 := by
    have hfac : ∀ z : ℝ, Φ (mkSpace3 (x 0) (x 1) z) =
        (z_ang (mkSpace3 (x 0) (x 1) 0) * ((h (radSq3 (mkSpace3 (x 0) (x 1) 0)) *
          v (rad3 (mkSpace3 (x 0) (x 1) 0)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((l * z : ℝ) : ℂ)) := fun z => by
      simp [Φ, z_ang, radSq3, rad3, mkSpace3]
    simp_rw [hfac, integral_const_mul]
    have hexp0 : ∫ z in Ioo (0 : ℝ) Lz, Complex.exp (Complex.I * ((l * z : ℝ) : ℂ)) = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
      have hc_ne : (Complex.I * (l : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)
      have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := Lz) hc_ne
      have hcongr : (∫ z in (0 : ℝ)..Lz, Complex.exp (Complex.I * ((l * z : ℝ) : ℂ))) =
          ∫ z in (0 : ℝ)..Lz, Complex.exp ((Complex.I * (l : ℂ)) * (z : ℂ)) := by
        congr 1; funext z; congr 1; push_cast; ring
      rw [hcongr, hint]
      have htop : (Complex.I * (l : ℂ)) * (Lz : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [l, axialWave]
        have hLz_ne : (Lz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
        push_cast; field_simp [hLz_ne]
      rw [htop, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
    rw [hexp0, mul_zero]
  have hΦ_neumann (θ z : ℝ) :
      Real.cos θ • partial3 0 Φ (cylPt 1 θ z) + Real.sin θ • partial3 1 Φ (cylPt 1 θ z) = 0 := by
    have hd_r : HasDerivAt (fun r => Φ (cylPt r θ z))
        (Real.cos θ • partial3 0 Φ (cylPt 1 θ z) + Real.sin θ • partial3 1 Φ (cylPt 1 θ z)) 1 := by
      have heq : (fun r => cylPt r θ z) =
          fun r => r • (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) + z • basis3 2 := by
        funext r; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
      have hd_c : HasDerivAt (fun r => cylPt r θ z) (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) 1 := by
        rw [heq]; simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (Real.cos θ • basis3 0 + Real.sin θ • basis3 1)).add_const (z • basis3 2)
      have hcomp := (hΦ_sm.differentiable (by simp) (cylPt 1 θ z)).hasFDerivAt.comp_hasDerivAt 1 hd_c
      refine hcomp.congr_deriv ?_; simp [map_add, map_smul, partial3]
    have hfeq : (fun r => Φ (cylPt r θ z)) =ᶠ[𝓝 (1 : ℝ)]
        fun r => (w r : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * θ + l * z : ℝ) : ℂ)) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr using hΦ_cyl r θ z hr.le
    have hd_w : HasDerivAt (fun r => (w r : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * θ + l * z : ℝ) : ℂ)))
        (((deriv w 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * θ + l * z : ℝ) : ℂ))) 1 := by
      have hw_diff : HasDerivAt w (deriv w 1) 1 := ((hu1_sm.mul hv_sm).differentiable (by simp) 1).hasDerivAt
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 hw_diff).mul_const _
    have heq := hd_r.unique (hd_w.congr_of_eventuallyEq hfeq)
    rw [heq, hw_deriv1, Complex.ofReal_zero, zero_mul]
  have hpart_re (i : Fin 3) (x : Space3) : partial3 i φ_re x = (partial3 i Φ x).re := by
    unfold partial3 φ_re
    have hd := (hΦ_sm.differentiable (by simp) x).hasFDerivAt
    have hcomp := Complex.reCLM.hasFDerivAt.comp x hd
    exact congrArg (fun L => L (basis3 i)) hcomp.fderiv
  have hpart_im (i : Fin 3) (x : Space3) : partial3 i φ_im x = (partial3 i Φ x).im := by
    unfold partial3 φ_im
    have hd := (hΦ_sm.differentiable (by simp) x).hasFDerivAt
    have hcomp := Complex.imCLM.hasFDerivAt.comp x hd
    exact congrArg (fun L => L (basis3 i)) hcomp.fderiv
  have hpart2_re (i : Fin 3) (x : Space3) : partial3 i (partial3 i φ_re) x = (partial3 i (partial3 i Φ) x).re := by
    have hfun : partial3 i φ_re = fun y => (partial3 i Φ y).re := funext (hpart_re i)
    rw [hfun]; unfold partial3
    have hpi : ContDiff ℝ ∞ (partial3 i Φ) := (hΦ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hd := (hpi.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L => L (basis3 i)) (Complex.reCLM.hasFDerivAt.comp x hd).fderiv
  have hpart2_im (i : Fin 3) (x : Space3) : partial3 i (partial3 i φ_im) x = (partial3 i (partial3 i Φ) x).im := by
    have hfun : partial3 i φ_im = fun y => (partial3 i Φ y).im := funext (hpart_im i)
    rw [hfun]; unfold partial3
    have hpi : ContDiff ℝ ∞ (partial3 i Φ) := (hΦ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hd := (hpi.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L => L (basis3 i)) (Complex.imCLM.hasFDerivAt.comp x hd).fderiv
  refine ⟨φ_re, φ_im, ?_, ?_, ?_⟩
  · refine ⟨hre_sm, fun x => congrArg Complex.re (hΦ_per x), fun θ z => ?_, fun x _ => ?_⟩
    · rw [hpart_re 0, hpart_re 1]
      have h0 := congrArg Complex.re (hΦ_neumann θ z)
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re] at h0
      exact h0
    · have hint : Integrable (fun z => Φ (mkSpace3 (x 0) (x 1) z)) (volume.restrict (Ioo (0 : ℝ) Lz)) := by
        have hline : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
          have he : (fun z => mkSpace3 (x 0) (x 1) z) =
              fun z => (x 0) • basis3 0 + (x 1) • basis3 1 + z • basis3 2 := by
            funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
          rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
        exact ((hΦ_sm.continuous.comp hline).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      exact (integral_re hint).trans (by rw [hΦ_zero_mean x]; simp)
  · refine ⟨him_sm, fun x => congrArg Complex.im (hΦ_per x), fun θ z => ?_, fun x _ => ?_⟩
    · rw [hpart_im 0, hpart_im 1]
      have h0 := congrArg Complex.im (hΦ_neumann θ z)
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at h0
      exact h0
    · have hint : Integrable (fun z => Φ (mkSpace3 (x 0) (x 1) z)) (volume.restrict (Ioo (0 : ℝ) Lz)) := by
        have hline : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
          have he : (fun z => mkSpace3 (x 0) (x 1) z) =
              fun z => (x 0) • basis3 0 + (x 1) • basis3 1 + z • basis3 2 := by
            funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
          rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
        exact ((hΦ_sm.continuous.comp hline).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      exact (integral_im hint).trans (by rw [hΦ_zero_mean x]; simp)
  · intro r hr θ z
    have hlap_eq : (lap3RScalar φ_re (cylPt r θ z) : ℂ) + Complex.I * (lap3RScalar φ_im (cylPt r θ z) : ℂ) =
        ∑ i : Fin 3, partial3 i (partial3 i Φ) (cylPt r θ z) := by
      unfold lap3RScalar
      simp_rw [hpart2_re, hpart2_im]
      push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hlap_eq, polar_laplacian_eq hΦ_sm hr.1 θ z]
    set E : ℂ := Complex.exp (Complex.I * (((n : ℝ) * θ + l * z : ℝ) : ℂ))
    have hr_pos : 0 < r := hr.1
    have hw_sm : ContDiff ℝ ∞ w := hu1_sm.mul hv_sm
    -- Compute radial derivatives
    have hfeq_r : (fun t => Φ (cylPt t θ z)) =ᶠ[𝓝 r] fun t => (w t : ℂ) * E := by
      filter_upwards [Ioi_mem_nhds hr_pos] with t ht using hΦ_cyl t θ z ht.le
    have hdr1 : deriv (fun t => Φ (cylPt t θ z)) r = ((deriv w r : ℝ) : ℂ) * E := by
      rw [hfeq_r.deriv_eq]
      have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hw_sm.differentiable (by simp) r).hasDerivAt).mul_const E
      exact hd.deriv
    have hfeq_dr1 : (fun s => deriv (fun t => Φ (cylPt t θ z)) s) =ᶠ[𝓝 r] fun s => ((deriv w s : ℝ) : ℂ) * E := by
      filter_upwards [Ioi_mem_nhds hr_pos] with s hs
      have hfs : (fun t => Φ (cylPt t θ z)) =ᶠ[𝓝 s] fun t => (w t : ℂ) * E := by
        filter_upwards [Ioi_mem_nhds hs] with t ht using hΦ_cyl t θ z ht.le
      rw [hfs.deriv_eq]
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hw_sm.differentiable (by simp) s).hasDerivAt).mul_const E).deriv
    have hdr2 : deriv (fun s => deriv (fun t => Φ (cylPt t θ z)) s) r = ((deriv (deriv w) r : ℝ) : ℂ) * E := by
      rw [hfeq_dr1.deriv_eq]
      have hw'_sm : ContDiff ℝ ∞ (deriv w) := contDiff_deriv_infty hw_sm
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hw'_sm.differentiable (by simp) r).hasDerivAt).mul_const E).deriv
    -- Compute angular derivatives
    have hth_eq : (fun σ => Φ (cylPt r σ z)) =
        fun σ => (w r : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * σ + l * z : ℝ) : ℂ)) :=
      funext fun σ => hΦ_cyl r σ z hr_pos.le
    have hdt1 (τ : ℝ) : deriv (fun σ => Φ (cylPt r σ z)) τ =
        (Complex.I * (n : ℂ)) * ((w r : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * τ + l * z : ℝ) : ℂ))) := by
      rw [hth_eq]
      have hd_arg : HasDerivAt (fun σ : ℝ => Complex.I * (((n : ℝ) * σ + l * z : ℝ) : ℂ)) (Complex.I * (n : ℂ)) τ := by
        have h1 : HasDerivAt (fun σ : ℝ => (n : ℝ) * σ + l * z) (n : ℝ) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (n : ℝ)).add_const (l * z)
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ h1).const_mul Complex.I
        simpa using h2
      have hd := (hd_arg.cexp).const_mul (w r : ℂ)
      rw [hd.deriv]; ring
    have hdt2 : deriv (fun τ => deriv (fun σ => Φ (cylPt r σ z)) τ) θ =
        (-((n : ℝ) ^ 2 : ℝ) : ℂ) * ((w r : ℂ) * E) := by
      have hfun : (fun τ => deriv (fun σ => Φ (cylPt r σ z)) τ) =
          fun τ => (Complex.I * (n : ℂ)) * Φ (cylPt r τ z) := funext fun τ => by
        rw [hdt1 τ, hΦ_cyl r τ z hr_pos.le]
      rw [hfun]
      have hd_arg : HasDerivAt (fun τ : ℝ => Φ (cylPt r τ z)) ((Complex.I * (n : ℂ)) * ((w r : ℂ) * E)) θ := by
        rw [← hdt1 θ]
        have heq : (fun τ => cylPt r τ z) =
            fun τ => (r * Real.cos τ) • basis3 0 + (r * Real.sin τ) • basis3 1 + z • basis3 2 := by
          funext τ; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
        have hd_c : DifferentiableAt ℝ (fun τ => cylPt r τ z) θ := by
          rw [heq]; fun_prop
        exact ((hΦ_sm.differentiable (by simp) (cylPt r θ z)).comp θ hd_c).hasDerivAt
      rw [(hd_arg.const_mul (Complex.I * (n : ℂ))).deriv]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      calc Complex.I * (n : ℂ) * (Complex.I * (n : ℂ) * ((w r : ℂ) * E))
          = (Complex.I * Complex.I) * ((n : ℂ) ^ 2 * ((w r : ℂ) * E)) := by ring
        _ = -((n : ℂ) ^ 2) * ((w r : ℂ) * E) := by rw [hI2]; ring
    -- Compute axial derivatives
    have hz_eq : (fun t => Φ (cylPt r θ t)) =
        fun t => (w r : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * θ + l * t : ℝ) : ℂ)) :=
      funext fun t => hΦ_cyl r θ t hr_pos.le
    have hdz1 (s : ℝ) : deriv (fun t => Φ (cylPt r θ t)) s =
        (Complex.I * (l : ℂ)) * ((w r : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * θ + l * s : ℝ) : ℂ))) := by
      rw [hz_eq]
      have hd_arg : HasDerivAt (fun t : ℝ => Complex.I * (((n : ℝ) * θ + l * t : ℝ) : ℂ)) (Complex.I * (l : ℂ)) s := by
        have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * θ + l * t) l s := by
          simpa using ((hasDerivAt_id s).const_mul l).const_add ((n : ℝ) * θ)
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul Complex.I
        simpa using h2
      have hd := (hd_arg.cexp).const_mul (w r : ℂ)
      rw [hd.deriv]; ring
    have hdz2 : deriv (fun s => deriv (fun t => Φ (cylPt r θ t)) s) z =
        (-(l ^ 2 : ℝ) : ℂ) * ((w r : ℂ) * E) := by
      have hfun : (fun s => deriv (fun t => Φ (cylPt r θ t)) s) =
          fun s => (Complex.I * (l : ℂ)) * Φ (cylPt r θ s) := funext fun s => by
        rw [hdz1 s, hΦ_cyl r θ s hr_pos.le]
      rw [hfun]
      have hd_arg : HasDerivAt (fun s : ℝ => Φ (cylPt r θ s)) ((Complex.I * (l : ℂ)) * ((w r : ℂ) * E)) z := by
        rw [← hdz1 z]
        have heq : (fun s => cylPt r θ s) =
            fun s => (r * Real.cos θ) • basis3 0 + (r * Real.sin θ) • basis3 1 + s • basis3 2 := by
          funext s; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
        have hd_c : DifferentiableAt ℝ (fun s => cylPt r θ s) z := by
          rw [heq]; fun_prop
        exact ((hΦ_sm.differentiable (by simp) (cylPt r θ z)).comp z hd_c).hasDerivAt
      rw [(hd_arg.const_mul (Complex.I * (l : ℂ))).deriv]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      calc Complex.I * (l : ℂ) * (Complex.I * (l : ℂ) * ((w r : ℂ) * E))
          = (Complex.I * Complex.I) * ((l : ℂ) ^ 2 * ((w r : ℂ) * E)) := by ring
        _ = -((l : ℂ) ^ 2) * ((w r : ℂ) * E) := by rw [hI2]; ring
    -- Combine using `hw_ode r hr_pos`
    rw [hdr1, hdr2, hdt2, hdz2]
    have hw_prod_d : deriv (fun s => s * deriv w s) r = deriv w r + r * deriv (deriv w) r := by
      have hw'_sm : ContDiff ℝ ∞ (deriv w) := contDiff_deriv_infty hw_sm
      have hd := (hasDerivAt_id r).fun_mul (hw'_sm.differentiable (by simp) r).hasDerivAt
      simpa using hd.deriv
    have hode_r := hw_ode r hr_pos
    rw [hw_prod_d] at hode_r
    have hmn : ((m : ℝ) ^ 2) = (n : ℝ) ^ 2 := by
      dsimp only [m]
      have h2 := congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq n)
      simpa using h2
    have hreal_id : deriv (deriv w) r + r⁻¹ * deriv w r + (r ^ 2)⁻¹ * (-(n : ℝ) ^ 2 * w r) + (-(l ^ 2) * w r) = g r := by
      rw [hmn] at hode_r
      have hrne : r ≠ 0 := hr_pos.ne'
      field_simp [hrne] at hode_r ⊢
      linarith
    have hC : ((deriv (deriv w) r + r⁻¹ * deriv w r + (r ^ 2)⁻¹ * (-(n : ℝ) ^ 2 * w r) + (-(l ^ 2) * w r) : ℝ) : ℂ) * E =
        (g r : ℂ) * E := by rw [hreal_id]
    rw [← hC]
    simp only [Complex.real_smul]
    push_cast; ring

/-! ## 3. Density of Neumann Laplacians in Zero-Axial-Mean `L²` -/

/-- Smooth `closedPipe` scalars with zero axial mean in `Lp ℝ 2 (pipeMeasure Lz)`. -/
def zeroAxialScalarSubmodule (Lz : ℝ) : Submodule ℝ (Lp ℝ 2 (pipeMeasure Lz)) where
  carrier := { q : Lp ℝ 2 (pipeMeasure Lz) | ∃ p : Space3 → ℝ, ContDiffOn ℝ ∞ p closedPipe ∧
    (∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p (mkSpace3 (x 0) (x 1) z) = 0) ∧
    ∀ᵐ x ∂pipeMeasure Lz, q x = p x }
  zero_mem' := ⟨fun _ => 0, contDiffOn_const, fun _ _ => by simp, Lp.coeFn_zero ℝ 2 (pipeMeasure Lz)⟩
  add_mem' := by
    rintro a b ⟨pa, hpa, hza, ha⟩ ⟨pb, hpb, hzb, hb⟩
    refine ⟨fun x => pa x + pb x, hpa.add hpb, fun x hx => ?_, ?_⟩
    · have hi (p : Space3 → ℝ) (hp : ContDiffOn ℝ ∞ p closedPipe) :
          IntegrableOn (fun z => p (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) := by
        have hc : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
          have he : (fun z => mkSpace3 (x 0) (x 1) z) =
              fun z => (x 0) • basis3 0 + (x 1) • basis3 1 + z • basis3 2 := by
            funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
          rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
        have hsub : ∀ z ∈ Icc (0 : ℝ) Lz, mkSpace3 (x 0) (x 1) z ∈ closedPipe := fun z _ => by
          simpa [closedPipe, radSq3, mkSpace3] using open_sub_closed hx
        exact ((hp.continuousOn.comp hc.continuousOn fun z hz => hsub z hz).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [integral_add (hi pa hpa) (hi pb hpb), hza x hx, hzb x hx, add_zero]
    · filter_upwards [Lp.coeFn_add a b, ha, hb] with x hab ha' hb'
      rw [hab, Pi.add_apply, ha', hb']
  smul_mem' := by
    rintro c a ⟨pa, hpa, hza, ha⟩
    refine ⟨fun x => c * pa x, contDiffOn_const.mul hpa, fun x hx => ?_, ?_⟩
    · rw [integral_const_mul, hza x hx, mul_zero]
    · filter_upwards [Lp.coeFn_smul c a, ha] with x hca ha'
      rw [hca, Pi.smul_apply, ha', smul_eq_mul]

/-- Topological closure of `zeroAxialScalarSubmodule Lz` in `Lp ℝ 2 (pipeMeasure Lz)`. -/
def zeroAxialScalarClosed (Lz : ℝ) : Submodule ℝ (Lp ℝ 2 (pipeMeasure Lz)) :=
  (zeroAxialScalarSubmodule Lz).topologicalClosure

private lemma lap3RScalar_memLp {Lz : ℝ} {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    MemLp (lap3RScalar φ) 2 (pipeMeasure Lz) := by
  have hc : Continuous (lap3RScalar φ) := by
    unfold lap3RScalar
    refine continuous_finset_sum _ fun i _ => ?_
    exact (((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const |>.continuous
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (continuous_pipe_integrable ((hc.norm.pow 2).continuousOn))

/-- Every `q ∈ zeroAxialScalarClosed Lz` has vanishing `k = 0` cylindrical Fourier modes. -/
private lemma zeroAxialScalarClosed_zero_mode {Lz : ℝ} (hL : 0 < Lz) {q : Lp ℝ 2 (pipeMeasure Lz)}
    (hq : q ∈ zeroAxialScalarClosed Lz) (n : ℤ) :
    ∀ᵐ r ∂radialMeasure, fourierCoeffCyl Lz (fun x => (q x : ℂ)) n 0 r = 0 := by
  have hA_pos : 0 < 2 * Real.pi * Lz := by positivity
  have hqC : MemLp (fun x => (q x : ℂ)) 2 (pipeMeasure Lz) :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp q)
  -- Show `∫⁻ r, ‖fourierCoeffCyl Lz qC n 0 r‖ₑ ^ 2 ∂radialMeasure = 0`
  suffices hzero : ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) n 0 r‖ₑ ^ 2 ∂radialMeasure = 0 by
    have hae := (lintegral_eq_zero_iff' ((coeff_measurable hqC n 0).enorm.pow_const 2)).mp hzero
    filter_upwards [hae] with r hr
    have h1 : ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) n 0 r‖ₑ = 0 := by
      by_contra hne; exact (pow_ne_zero 2 hne) hr
    exact enorm_eq_zero.mp h1
  -- For any `ε > 0`, approximate `q` by `p ∈ zeroAxialScalarSubmodule Lz`
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) n 0 r‖ₑ ^ 2 ∂radialMeasure ≤ ENNReal.ofReal ε := by
    intro ε hε
    have hδ : 0 < Real.sqrt (2 * Real.pi * Lz * ε) := Real.sqrt_pos.mpr (by positivity)
    have hq_cl : q ∈ closure (zeroAxialScalarSubmodule Lz : Set (Lp ℝ 2 (pipeMeasure Lz))) := hq
    rw [Metric.mem_closure_iff] at hq_cl
    obtain ⟨p_lp, hp_mem, hp_dist⟩ := hq_cl _ hδ
    obtain ⟨p, hp_sm, hp_zero, hp_ae⟩ := hp_mem
    have hpC : MemLp (fun x => (p_lp x : ℂ)) 2 (pipeMeasure Lz) :=
      Complex.ofRealCLM.comp_memLp' (Lp.memLp p_lp)
    have hdiffC : MemLp (fun x => ((q x : ℂ) - (p_lp x : ℂ))) 2 (pipeMeasure Lz) := hqC.sub hpC
    -- `fourierCoeffCyl Lz pC n 0 r = 0` a.e.
    have hp_fc0 : ∀ᵐ r ∂radialMeasure, fourierCoeffCyl Lz (fun x => (p_lp x : ℂ)) n 0 r = 0 := by
      have hae_cyl : ∀ᵐ u ∂cylMeasure Lz, p_lp (cylMap u) = p (cylMap u) :=
        (cyl_preserving Lz).quasiMeasurePreserving.ae hp_ae
      have hae_r : ∀ᵐ r ∂radialMeasure, ∀ᵐ q_ang ∂angleMeasure.prod (axisMeasure Lz),
          p_lp (cylPt r q_ang.1 q_ang.2) = p (cylPt r q_ang.1 q_ang.2) :=
        Measure.ae_ae_of_ae_prod hae_cyl
      have hrad_mem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
        unfold radialMeasure
        rw [ae_withDensity_iff (show Measurable (fun r : ℝ => ENNReal.ofReal r) by fun_prop),
          ae_restrict_iff' measurableSet_Ioo]
        exact ae_of_all _ fun r hr _ => hr
      filter_upwards [hae_r, hrad_mem, cyl_slice hpC] with r hr_eq hr_mem hr_sl
      rw [coeff_raw, rawCoeff_prod hr_sl]
      have hcongr : (∫ u, (p_lp (cylPt r u.1 u.2) : ℂ) * cylWave Lz n 0 u ∂(angleMeasure.prod (axisMeasure Lz))) =
          ∫ u, (p (cylPt r u.1 u.2) : ℂ) * cylWave Lz n 0 u ∂(angleMeasure.prod (axisMeasure Lz)) :=
        integral_congr_ae (hr_eq.mono fun u hu => by dsimp only; rw [hu])
      rw [hcongr]
      have hint_p : Integrable (fun u : ℝ × ℝ => (p (cylPt r u.1 u.2) : ℂ) * cylWave Lz n 0 u)
          (angleMeasure.prod (axisMeasure Lz)) := by
        have hp_c : Continuous (fun u : ℝ × ℝ => (p (cylPt r u.1 u.2) : ℂ) * cylWave Lz n 0 u) := by
          have hc_cyl : Continuous (fun u : ℝ × ℝ => cylPt r u.1 u.2) := by
            have he : (fun u : ℝ × ℝ => cylPt r u.1 u.2) =
                fun u => (r * Real.cos u.1) • basis3 0 + (r * Real.sin u.1) • basis3 1 + u.2 • basis3 2 := by
              funext u; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
            rw [he]; fun_prop
          have hsub : ∀ u : ℝ × ℝ, cylPt r u.1 u.2 ∈ closedPipe := fun u => by
            change (r * Real.cos u.1) ^ 2 + (r * Real.sin u.1) ^ 2 ≤ 1
            have : (r * Real.cos u.1) ^ 2 + (r * Real.sin u.1) ^ 2 = r ^ 2 := by
              calc _ = r ^ 2 * (Real.cos u.1 ^ 2 + Real.sin u.1 ^ 2) := by ring
                _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            rw [this]; nlinarith [hr_mem.1, hr_mem.2]
          exact (Complex.continuous_ofReal.comp
            (hp_sm.continuousOn.comp_continuous hc_cyl hsub)).mul (cylWave_continuous Lz n 0)
        unfold angleMeasure axisMeasure
        rw [Measure.prod_restrict]
        exact (hp_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      rw [integral_prod _ hint_p]
      have hinner_zero : ∀ θ : ℝ, ∫ z in Ioo (0 : ℝ) Lz, (p (cylPt r θ z) : ℂ) * cylWave Lz n 0 (θ, z) = 0 := by
        intro θ
        have hcw : ∀ z : ℝ, cylWave Lz n 0 (θ, z) = Complex.exp (-Complex.I * ((n : ℝ) * θ : ℂ)) := fun z => by
          unfold cylWave axialWave; simp
        simp_rw [hcw, integral_mul_const]
        have hpt_open : cylPt r θ 0 ∈ PipeOpen := by
          change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
          have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [this]; nlinarith [hr_mem.1, hr_mem.2]
        have hre_int : (∫ z in Ioo (0 : ℝ) Lz, (p (cylPt r θ z) : ℂ)) =
            ((∫ z in Ioo (0 : ℝ) Lz, p (cylPt r θ z) : ℝ) : ℂ) := by
          exact integral_ofReal
        rw [hre_int]
        have hz0 := hp_zero (cylPt r θ 0) hpt_open
        have hmk : ∀ z : ℝ, mkSpace3 ((cylPt r θ 0) 0) ((cylPt r θ 0) 1) z = cylPt r θ z := fun z => by
          ext i; fin_cases i <;> simp [cylPt, mkSpace3]
        simp_rw [hmk] at hz0
        rw [hz0, Complex.ofReal_zero, zero_mul]
      simp_rw [hinner_zero]; simp
    -- Compare `fourierCoeffCyl Lz qC n 0` with `fourierCoeffCyl Lz (qC - pC) n 0`
    have hfc_eq : ∀ᵐ r ∂radialMeasure,
        fourierCoeffCyl Lz (fun x => (q x : ℂ)) n 0 r =
        fourierCoeffCyl Lz (fun x => (q x : ℂ) - (p_lp x : ℂ)) n 0 r := by
      filter_upwards [hp_fc0, cyl_slice hqC, cyl_slice hpC, cyl_slice hdiffC] with r hr0 hsq hsp hsd
      have hsub_raw : rawCoeff Lz (fun x => (q x : ℂ) - (p_lp x : ℂ)) n 0 r =
          rawCoeff Lz (fun x => (q x : ℂ)) n 0 r - rawCoeff Lz (fun x => (p_lp x : ℂ)) n 0 r := by
        rw [rawCoeff_prod hsd, rawCoeff_prod hsq, rawCoeff_prod hsp]
        have hi_q : Integrable (fun u => (q (cylPt r u.1 u.2) : ℂ) * cylWave Lz n 0 u) (angleMeasure.prod (axisMeasure Lz)) :=
          (hsq.integrable (by norm_num)).mul_bdd (c := 1) (cylWave_continuous Lz n 0).aestronglyMeasurable
            (ae_of_all _ fun u => (cylWave_norm Lz n 0 u).le)
        have hi_p : Integrable (fun u => (p_lp (cylPt r u.1 u.2) : ℂ) * cylWave Lz n 0 u) (angleMeasure.prod (axisMeasure Lz)) :=
          (hsp.integrable (by norm_num)).mul_bdd (c := 1) (cylWave_continuous Lz n 0).aestronglyMeasurable
            (ae_of_all _ fun u => (cylWave_norm Lz n 0 u).le)
        rw [← integral_sub hi_q hi_p]
        congr 1; funext u; ring
      rw [coeff_raw, coeff_raw, hsub_raw, smul_sub]
      rw [← coeff_raw, ← coeff_raw, hr0, sub_zero]
    have hpar := pipe_parseval hL hdiffC
    have hle1 : ENNReal.ofReal (2 * Real.pi * Lz) *
        ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ) - (p_lp x : ℂ)) n 0 r‖ₑ ^ 2 ∂radialMeasure ≤
        ∫⁻ x, ‖(q x : ℂ) - (p_lp x : ℂ)‖ₑ ^ 2 ∂pipeMeasure Lz := by
      rw [← hpar]
      exact mul_le_mul_of_nonneg_left (ENNReal.le_tsum (f := fun p : ℤ × ℤ =>
        ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ) - (p_lp x : ℂ)) p.1 p.2 r‖ₑ ^ 2 ∂radialMeasure) (n, 0)) (by positivity)
    have hdist_sq : ∫⁻ x, ‖(q x : ℂ) - (p_lp x : ℂ)‖ₑ ^ 2 ∂pipeMeasure Lz ≤
        ENNReal.ofReal (2 * Real.pi * Lz * ε) := by
      have heq_l : ∫⁻ x, ‖(q x : ℂ) - (p_lp x : ℂ)‖ₑ ^ 2 ∂pipeMeasure Lz =
          ENNReal.ofReal (‖q - p_lp‖ ^ 2) := by
        have h1 : ∀ᵐ x ∂pipeMeasure Lz, ‖(q x : ℂ) - (p_lp x : ℂ)‖ₑ ^ 2 = ‖(q - p_lp) x‖ₑ ^ 2 := by
          filter_upwards [Lp.coeFn_sub q p_lp] with x hx
          rw [hx, Pi.sub_apply, ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, ofReal_norm]
        rw [lintegral_congr_ae h1, ← square_norm (Lp.aestronglyMeasurable (q - p_lp)),
          ← Lp.enorm_def, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq_l]
      apply ENNReal.ofReal_le_ofReal
      have hd_lt : ‖q - p_lp‖ < Real.sqrt (2 * Real.pi * Lz * ε) := by rwa [dist_eq_norm] at hp_dist
      exact (pow_le_pow_left₀ (norm_nonneg _) hd_lt.le 2).trans_eq (Real.sq_sqrt (by positivity))
    have hcongr_l : ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) n 0 r‖ₑ ^ 2 ∂radialMeasure =
        ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ) - (p_lp x : ℂ)) n 0 r‖ₑ ^ 2 ∂radialMeasure :=
      lintegral_congr_ae (hfc_eq.mono fun r hr => by dsimp only; rw [hr])
    rw [hcongr_l]
    have hmul_le : ENNReal.ofReal (2 * Real.pi * Lz) *
        ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ) - (p_lp x : ℂ)) n 0 r‖ₑ ^ 2 ∂radialMeasure ≤
        ENNReal.ofReal (2 * Real.pi * Lz) * ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul hA_pos.le]
      exact hle1.trans hdist_sq
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hA_pos).ne' ENNReal.ofReal_ne_top).mp hmul_le
  by_contra hne
  have hpos : 0 < ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) n 0 r‖ₑ ^ 2 ∂radialMeasure := pos_iff_ne_zero.mpr hne
  have hfin : ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) n 0 r‖ₑ ^ 2 ∂radialMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle_eps 1 one_pos)
  set val := (∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) n 0 r‖ₑ ^ 2 ∂radialMeasure).toReal
  have hval_pos : 0 < val := ENNReal.toReal_pos hpos.ne' hfin
  have hbad := hle_eps (val / 2) (half_pos hval_pos)
  have hbad' : val ≤ val / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rwa [ENNReal.toReal_ofReal (half_pos hval_pos).le] at this
  linarith

set_option maxHeartbeats 800000 in
/-- Density of `{ Δ φ | IsSmoothNeumannPipe Lz φ }` in `zeroAxialScalarClosed Lz`:
any `q ∈ zeroAxialScalarClosed Lz` orthogonal to all `lap3RScalar φ` vanishes. -/
theorem neumann_lap_orth_eq_zero {Lz : ℝ} (hL : 0 < Lz) {q : Lp ℝ 2 (pipeMeasure Lz)}
    (hq : q ∈ zeroAxialScalarClosed Lz)
    (horth : ∀ φ : Space3 → ℝ, IsSmoothNeumannPipe Lz φ →
      ∫ x in PipeFund Lz, q x * lap3RScalar φ x = 0) : q = 0 := by
  have hA_ne : (2 * Real.pi * Lz) ≠ 0 := (mul_pos (mul_pos two_pos Real.pi_pos) hL).ne'
  haveI : IsFiniteMeasure radialMeasure := radial_finite
  have hqC : MemLp (fun x => (q x : ℂ)) 2 (pipeMeasure Lz) :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp q)
  have hmode_zero : ∀ p : ℤ × ℤ, ∀ᵐ r ∂radialMeasure,
      fourierCoeffCyl Lz (fun x => (q x : ℂ)) p.1 p.2 r = 0 := by
    rintro ⟨n, k⟩
    by_cases hk : k = 0
    · subst hk; exact zeroAxialScalarClosed_zero_mode hL hq n
    · -- Use `solve_mode_neumann` at `(-n, -k)` and `isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero`
      have hkn : -k ≠ 0 := neg_ne_zero.mpr hk
      let f_rad : ℝ → ℂ := fun r => (r : ℂ) * rawCoeff Lz (fun x => (q x : ℂ)) n k r
      have hf_loc : LocallyIntegrableOn f_rad (Ioo (0 : ℝ) 1) volume := by
        -- `r * rawCoeff` is in `L¹(Ioo 0 1)` by Cauchy-Schwarz on `radialMeasure`!
        have hraw_l2 : MemLp (rawCoeff Lz (fun x => (q x : ℂ)) n k) 2 radialMeasure := by
          have hpar := pipe_parseval hL hqC
          have hfin_q : ∫⁻ x, ‖(q x : ℂ)‖ₑ ^ 2 ∂pipeMeasure Lz ≠ ⊤ :=
            (square_mem hqC.aestronglyMeasurable).mp hqC
          have hfin_fc : ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) n k r‖ₑ ^ 2 ∂radialMeasure ≠ ⊤ := by
            have hA_pos : 0 < 2 * Real.pi * Lz := mul_pos (mul_pos two_pos Real.pi_pos) hL
            have hle : ENNReal.ofReal (2 * Real.pi * Lz) *
                ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) n k r‖ₑ ^ 2 ∂radialMeasure ≤
                ∫⁻ x, ‖(q x : ℂ)‖ₑ ^ 2 ∂pipeMeasure Lz := by
              rw [← hpar]
              exact mul_le_mul_of_nonneg_left (ENNReal.le_tsum (f := fun p : ℤ × ℤ =>
                ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) p.1 p.2 r‖ₑ ^ 2 ∂radialMeasure) (n, k))
                (by positivity)
            intro htop
            rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA_pos).ne'] at hle
            exact hfin_q (top_unique hle)
          have hfc_m : MemLp (fourierCoeffCyl Lz (fun x => (q x : ℂ)) n k) 2 radialMeasure :=
            (square_mem (coeff_measurable hqC n k)).mpr hfin_fc
          have hraw_eq : rawCoeff Lz (fun x => (q x : ℂ)) n k =
              (2 * Real.pi * Lz : ℝ) • fourierCoeffCyl Lz (fun x => (q x : ℂ)) n k := by
            funext r; change rawCoeff Lz (fun x => (q x : ℂ)) n k r = (2 * Real.pi * Lz : ℝ) • fourierCoeffCyl Lz (fun x => (q x : ℂ)) n k r
            rw [coeff_raw, smul_smul, mul_inv_cancel₀ hA_ne, one_smul]
          rw [hraw_eq]; exact hfc_m.const_smul (2 * Real.pi * Lz : ℝ)
        have hraw_int : Integrable (rawCoeff Lz (fun x => (q x : ℂ)) n k)
            ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r => ENNReal.ofReal r) :=
          hraw_l2.integrable one_le_two
        -- `radialMeasure = (volume.restrict (Ioo 0 1)).withDensity (fun r => ENNReal.ofReal r)`
        have hvol_int : IntegrableOn f_rad (Ioo (0 : ℝ) 1) volume := by
          obtain ⟨gm, hgm_m, hgm_ae⟩ := hraw_int.aestronglyMeasurable
          have hgm_ae' : ∀ᵐ r ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r => ENNReal.ofReal r),
              rawCoeff Lz (fun x => (q x : ℂ)) n k r = gm r := hgm_ae
          have hae_ioo : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1),
              rawCoeff Lz (fun x => (q x : ℂ)) n k r = gm r := by
            rw [ae_withDensity_iff (show Measurable (fun r : ℝ => ENNReal.ofReal r) by fun_prop)] at hgm_ae'
            filter_upwards [hgm_ae', ae_restrict_mem measurableSet_Ioo] with r hr hmem
            exact hr (ENNReal.ofReal_pos.mpr hmem.1).ne'
          have hmeas_raw_ioo : AEStronglyMeasurable (rawCoeff Lz (fun x => (q x : ℂ)) n k) (volume.restrict (Ioo (0 : ℝ) 1)) :=
            ⟨gm, hgm_m, hae_ioo⟩
          have hmeas_f : AEStronglyMeasurable f_rad (volume.restrict (Ioo (0 : ℝ) 1)) :=
            ⟨fun r => (r : ℂ) * gm r, (Complex.continuous_ofReal.measurable.mul hgm_m.measurable).stronglyMeasurable,
              hae_ioo.mono fun r hr => by dsimp only [f_rad]; rw [hr]⟩
          refine ⟨hmeas_f, ?_⟩
          rw [HasFiniteIntegral]
          have hfin_r : ∫⁻ r, ‖rawCoeff Lz (fun x => (q x : ℂ)) n k r‖ₑ ∂radialMeasure < ⊤ :=
            hraw_int.hasFiniteIntegral
          have hconv : ∫⁻ r, ‖rawCoeff Lz (fun x => (q x : ℂ)) n k r‖ₑ ∂radialMeasure =
              ∫⁻ r in Ioo (0 : ℝ) 1, ‖f_rad r‖ₑ := by
            unfold radialMeasure
            rw [lintegral_withDensity_eq_lintegral_mul₀
              (show Measurable (fun r : ℝ => ENNReal.ofReal r) by fun_prop).aemeasurable
              hmeas_raw_ioo.enorm]
            refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
            simp only [Pi.mul_apply, f_rad]
            rw [enorm_mul, ← ofReal_norm (r : ℂ), Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          rwa [← hconv]
        exact hvol_int.locallyIntegrableOn
      have htest_zero : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo (0 : ℝ) 1 →
          ∫ r, g r • f_rad r = 0 := by
        intro g hg_sm hg_supp hg_sub
        obtain ⟨φ_re, φ_im, hφ_re, hφ_im, hlap⟩ := solve_mode_neumann hL (-n) (-k) hkn hg_sm hg_supp hg_sub
        have h_orth_c : ∫ x in PipeFund Lz, (q x : ℂ) * ((lap3RScalar φ_re x : ℂ) +
            Complex.I * (lap3RScalar φ_im x : ℂ)) = 0 := by
          have h1 : Integrable (fun x => (q x : ℂ) * (lap3RScalar φ_re x : ℂ)) (pipeMeasure Lz) :=
            hqC.integrable_mul (Complex.ofRealCLM.comp_memLp' (lap3RScalar_memLp hφ_re.1))
          have h2 : Integrable (fun x => (q x : ℂ) * (Complex.I * (lap3RScalar φ_im x : ℂ))) (pipeMeasure Lz) :=
            hqC.integrable_mul ((Complex.ofRealCLM.comp_memLp' (lap3RScalar_memLp hφ_im.1)).const_mul Complex.I)
          have hsplit : (fun x => (q x : ℂ) * ((lap3RScalar φ_re x : ℂ) + Complex.I * (lap3RScalar φ_im x : ℂ))) =
              fun x => (q x : ℂ) * (lap3RScalar φ_re x : ℂ) + (q x : ℂ) * (Complex.I * (lap3RScalar φ_im x : ℂ)) := by
            funext x; ring
          rw [hsplit]
          change ∫ x, ((q x : ℂ) * (lap3RScalar φ_re x : ℂ) + (q x : ℂ) * (Complex.I * (lap3RScalar φ_im x : ℂ))) ∂pipeMeasure Lz = 0
          rw [integral_add h1 h2]
          have hre0 : ∫ x, (q x : ℂ) * (lap3RScalar φ_re x : ℂ) ∂pipeMeasure Lz = 0 := by
            have hri : Integrable (fun x => q x * lap3RScalar φ_re x) (pipeMeasure Lz) :=
              (Lp.memLp q).integrable_mul (lap3RScalar_memLp hφ_re.1)
            have heq : (fun x => (q x : ℂ) * (lap3RScalar φ_re x : ℂ)) =
                fun x => Complex.ofRealCLM (q x * lap3RScalar φ_re x) := funext fun x => by simp
            rw [heq, Complex.ofRealCLM.integral_comp_comm hri]
            change ((∫ x in PipeFund Lz, q x * lap3RScalar φ_re x : ℝ) : ℂ) = 0
            rw [horth φ_re hφ_re, Complex.ofReal_zero]
          have him0 : ∫ x, (q x : ℂ) * (Complex.I * (lap3RScalar φ_im x : ℂ)) ∂pipeMeasure Lz = 0 := by
            have hii : Integrable (fun x => q x * lap3RScalar φ_im x) (pipeMeasure Lz) :=
              (Lp.memLp q).integrable_mul (lap3RScalar_memLp hφ_im.1)
            have heq : (fun x => (q x : ℂ) * (Complex.I * (lap3RScalar φ_im x : ℂ))) =
                fun x => Complex.I * Complex.ofRealCLM (q x * lap3RScalar φ_im x) := funext fun x => by simp; ring
            rw [heq, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hii]
            change Complex.I * ((∫ x in PipeFund Lz, q x * lap3RScalar φ_im x : ℝ) : ℂ) = 0
            rw [horth φ_im hφ_im, Complex.ofReal_zero, mul_zero]
          rw [hre0, him0, add_zero]
        -- Convert `h_orth_c` to cylindrical coordinates via `cyl_preserving Lz`
        let H : Space3 → ℂ := fun x => (q x : ℂ) * ((lap3RScalar φ_re x : ℂ) + Complex.I * (lap3RScalar φ_im x : ℂ))
        have hH_int : Integrable H (pipeMeasure Lz) :=
          hqC.integrable_mul ((Complex.ofRealCLM.comp_memLp' (lap3RScalar_memLp hφ_re.1)).add
            ((Complex.ofRealCLM.comp_memLp' (lap3RScalar_memLp hφ_im.1)).const_mul Complex.I))
        have hH_cyl : Integrable (H ∘ cylMap) (cylMeasure Lz) :=
          (hqC.comp_measurePreserving (cyl_preserving Lz)).integrable_mul
            (((Complex.ofRealCLM.comp_memLp' (lap3RScalar_memLp hφ_re.1)).add
              ((Complex.ofRealCLM.comp_memLp' (lap3RScalar_memLp hφ_im.1)).const_mul Complex.I)).comp_measurePreserving
              (cyl_preserving Lz))
        have hcyl_eq : ∫ p, (H ∘ cylMap) p ∂cylMeasure Lz = 0 := by
          have hmap := integral_map (cyl_preserving Lz).measurable.aemeasurable
            (by rw [(cyl_preserving Lz).map_eq]; exact hH_int.aestronglyMeasurable)
          rw [(cyl_preserving Lz).map_eq] at hmap
          exact hmap.symm.trans h_orth_c
        rw [cylMeasure, integral_prod _ hH_cyl] at hcyl_eq
        have hrad_mem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
          unfold radialMeasure
          rw [ae_withDensity_iff (show Measurable (fun r : ℝ => ENNReal.ofReal r) by fun_prop),
            ae_restrict_iff' measurableSet_Ioo]
          exact ae_of_all _ fun r hr _ => hr
        have hinner_eq : ∀ᵐ r ∂radialMeasure,
            (∫ u, H (cylPt r u.1 u.2) ∂(angleMeasure.prod (axisMeasure Lz))) =
            (g r : ℂ) * rawCoeff Lz (fun x => (q x : ℂ)) n k r := by
          filter_upwards [hrad_mem, cyl_slice hqC] with r hr hsq
          rw [rawCoeff_prod hsq, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          dsimp only [H]
          rw [hlap r hr u.1 u.2]
          unfold cylWave axialWave
          have hexp_eq : Complex.I * ((((-n : ℤ) : ℝ) * u.1 + (2 * Real.pi / Lz * ((-k : ℤ) : ℝ)) * u.2 : ℝ) : ℂ) =
              -Complex.I * (((n : ℝ) * u.1 + (2 * Real.pi / Lz * (k : ℝ)) * u.2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [hexp_eq]; ring
        have hcyl_eq' : ∫ r, (∫ u, H (cylPt r u.1 u.2) ∂(angleMeasure.prod (axisMeasure Lz))) ∂radialMeasure = 0 := hcyl_eq
        rw [integral_congr_ae hinner_eq] at hcyl_eq'
        -- `∫ r ∂radialMeasure, g r * rawCoeff = ∫ r in Ioo 0 1, g r • f_rad r = ∫ r, g r • f_rad r`
        have hrad_to_vol : (∫ r, (g r : ℂ) * rawCoeff Lz (fun x => (q x : ℂ)) n k r ∂radialMeasure) =
            ∫ r in Ioo (0 : ℝ) 1, g r • f_rad r := by
          unfold radialMeasure
          rw [integral_withDensity_eq_integral_toReal_smul (show Measurable (fun r : ℝ => ENNReal.ofReal r) by fun_prop)
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          dsimp only [f_rad]
          rw [ENNReal.toReal_ofReal hr.1.le, Complex.real_smul, Complex.real_smul]; ring
        rw [hrad_to_vol] at hcyl_eq'
        have hsupp_ioo : ∫ r, g r • f_rad r = ∫ r in Ioo (0 : ℝ) 1, g r • f_rad r := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
          have hgr : g r = 0 := by
            by_contra hne; exact hr (hg_sub (subset_tsupport g (Function.mem_support.mpr hne)))
          rw [hgr, zero_smul]
        rw [hsupp_ioo]; exact hcyl_eq'
      have hae_vol := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_loc htest_zero
      have hrad_ae : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 ∧ f_rad r = 0 := by
        unfold radialMeasure
        rw [ae_withDensity_iff (show Measurable (fun r : ℝ => ENNReal.ofReal r) by fun_prop),
          ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hae_vol] with r hr hmem _
        exact ⟨hmem, hr hmem⟩
      filter_upwards [hrad_ae] with r ⟨hr_mem, hfr⟩
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_mem.1.ne'
      have hraw0 : rawCoeff Lz (fun x => (q x : ℂ)) n k r = 0 := (mul_eq_zero.mp hfr).resolve_left hr_ne
      rw [coeff_raw, hraw0, smul_zero]
  -- By `pipe_parseval`, `q = 0`!
  have hpar := pipe_parseval hL hqC
  have hzero_rhs : ∫⁻ x, ‖(q x : ℂ)‖ₑ ^ 2 ∂pipeMeasure Lz = 0 := by
    rw [← hpar]
    have hts : (∑' p : ℤ × ℤ, ∫⁻ r, ‖fourierCoeffCyl Lz (fun x => (q x : ℂ)) p.1 p.2 r‖ₑ ^ 2 ∂radialMeasure) = 0 := by
      refine ENNReal.tsum_eq_zero.mpr fun p => ?_
      exact (lintegral_congr_ae ((hmode_zero p).mono fun r hr => by rw [hr]; simp)).trans lintegral_zero
    rw [hts, mul_zero]
  have hae0 := (lintegral_eq_zero_iff' (hqC.aestronglyMeasurable.enorm.pow_const 2)).mp hzero_rhs
  apply Lp.ext
  filter_upwards [hae0, Lp.coeFn_zero ℝ 2 (pipeMeasure Lz)] with x hx hz
  rw [hz]
  have h1 : ‖(q x : ℂ)‖ₑ = 0 := by by_contra hne; exact (pow_ne_zero 2 hne) hx
  exact Complex.ofReal_eq_zero.mp (enorm_eq_zero.mp h1)

/-- Duality norm bound from Neumann Laplacian pairings:
if `q ∈ zeroAxialScalarClosed Lz` and `|∫ q Δ φ| ≤ M ‖Δ φ‖` for all `IsSmoothNeumannPipe Lz φ`,
then `‖q‖ ≤ M`. -/
theorem norm_le_of_inner_neumann_lap {Lz M : ℝ} (hL : 0 < Lz) (hM : 0 ≤ M)
    {q : Lp ℝ 2 (pipeMeasure Lz)} (hq : q ∈ zeroAxialScalarClosed Lz)
    (hbd : ∀ φ : Space3 → ℝ, IsSmoothNeumannPipe Lz φ →
      |∫ x in PipeFund Lz, q x * lap3RScalar φ x| ≤ M * normL2Pipe Lz (lap3RScalar φ)) :
    ‖q‖ ≤ M := by
  let lapSub : Submodule ℝ (Lp ℝ 2 (pipeMeasure Lz)) :=
    { carrier := { g | ∃ φ : Space3 → ℝ, IsSmoothNeumannPipe Lz φ ∧
        ∀ᵐ x ∂pipeMeasure Lz, g x = lap3RScalar φ x }
      zero_mem' := by
        refine ⟨fun _ => 0, ⟨contDiff_const, fun _ => rfl, fun _ _ => by simp [partial3], fun _ _ => by simp⟩, ?_⟩
        filter_upwards [Lp.coeFn_zero ℝ 2 (pipeMeasure Lz)] with x hx
        rw [hx]
        have h0 (i : Fin 3) : partial3 i (fun _ : Space3 => (0 : ℝ)) = fun _ => 0 :=
          funext fun _ => by simp [partial3]
        simp [lap3RScalar, h0, partial3]
      add_mem' := by
        rintro a b ⟨φa, hφa, ha⟩ ⟨φb, hφb, hb⟩
        have hpart_add (i : Fin 3) (f g : Space3 → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space3) :
            partial3 i (fun y => f y + g y) x = partial3 i f x + partial3 i g x := by
          unfold partial3
          rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]; rfl
        have hpi (φ : Space3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ (partial3 i φ) :=
          (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have hsum_n : IsSmoothNeumannPipe Lz (fun x => φa x + φb x) := by
          refine ⟨hφa.1.add hφb.1, fun x => by simp [hφa.2.1 x, hφb.2.1 x], fun θ z => ?_, fun x hx => ?_⟩
          · rw [hpart_add 0 φa φb hφa.1 hφb.1, hpart_add 1 φa φb hφa.1 hφb.1]
            linarith [hφa.2.2.1 θ z, hφb.2.2.1 θ z]
          · have hi (f : Space3 → ℝ) (hf : ContDiff ℝ ∞ f) :
                IntegrableOn (fun z => f (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) := by
              have hc : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
                have he : (fun z => mkSpace3 (x 0) (x 1) z) =
                    fun z => (x 0) • basis3 0 + (x 1) • basis3 1 + z • basis3 2 := by
                  funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
                rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
              exact ((hf.continuous.comp hc).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
            rw [integral_add (hi φa hφa.1) (hi φb hφb.1), hφa.2.2.2 x hx, hφb.2.2.2 x hx, add_zero]
        refine ⟨fun x => φa x + φb x, hsum_n, ?_⟩
        filter_upwards [Lp.coeFn_add a b, ha, hb] with x hab ha' hb'
        rw [hab, Pi.add_apply, ha', hb']
        unfold lap3RScalar
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfun : partial3 i (fun y => φa y + φb y) = fun y => partial3 i φa y + partial3 i φb y :=
          funext (hpart_add i φa φb hφa.1 hφb.1)
        rw [hfun, hpart_add i (partial3 i φa) (partial3 i φb) (hpi φa hφa.1 i) (hpi φb hφb.1 i)]
      smul_mem' := by
        rintro c a ⟨φa, hφa, ha⟩
        have hpart_smul (i : Fin 3) (f : Space3 → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space3) :
            partial3 i (fun y => c * f y) x = c * partial3 i f x := by
          unfold partial3
          rw [fderiv_const_mul (hf.differentiable (by simp) x)]; rfl
        have hpi (i : Fin 3) : ContDiff ℝ ∞ (partial3 i φa) :=
          (hφa.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have hsm_n : IsSmoothNeumannPipe Lz (fun x => c * φa x) := by
          refine ⟨contDiff_const.mul hφa.1, fun x => by simp [hφa.2.1 x], fun θ z => ?_, fun x hx => ?_⟩
          · rw [hpart_smul 0 φa hφa.1, hpart_smul 1 φa hφa.1]
            have h0 := hφa.2.2.1 θ z
            calc Real.cos θ * (c * partial3 0 φa (cylPt 1 θ z)) + Real.sin θ * (c * partial3 1 φa (cylPt 1 θ z))
                = c * (Real.cos θ * partial3 0 φa (cylPt 1 θ z) + Real.sin θ * partial3 1 φa (cylPt 1 θ z)) := by ring
              _ = 0 := by rw [h0, mul_zero]
          · rw [integral_const_mul, hφa.2.2.2 x hx, mul_zero]
        refine ⟨fun x => c * φa x, hsm_n, ?_⟩
        filter_upwards [Lp.coeFn_smul c a, ha] with x hca ha'
        rw [hca, Pi.smul_apply, ha', smul_eq_mul]
        unfold lap3RScalar
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfun : partial3 i (fun y => c * φa y) = fun y => c * partial3 i φa y :=
          funext (hpart_smul i φa hφa.1)
        rw [hfun, hpart_smul i (partial3 i φa) (hpi i)] }
  -- Every `lap3RScalar φ` belongs to `zeroAxialScalarSubmodule Lz`
  have hlap_sub : lapSub ≤ zeroAxialScalarClosed Lz := by
    intro g hg
    obtain ⟨φ, hφ, hgae⟩ := hg
    refine Submodule.le_topologicalClosure (zeroAxialScalarSubmodule Lz) ?_
    have hlap_sm : ContDiff ℝ ∞ (lap3RScalar φ) := by
      unfold lap3RScalar
      refine ContDiff.sum fun i _ => ?_
      exact (((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    refine ⟨lap3RScalar φ, hlap_sm.contDiffOn, fun x hx => ?_, hgae⟩
    -- Prove `∫_0^{Lz} (Δ φ)(x₀, x₁, z) dz = 0` via Leibniz differentiation under the integral for `∂_0², ∂_1²` and FTC for `∂_2²`
    have hpi (i : Fin 3) : ContDiff ℝ ∞ (partial3 i φ) :=
      (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hpij (i j : Fin 3) : ContDiff ℝ ∞ (partial3 i (partial3 j φ)) :=
      ((hpi j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hper_p (f : Space3 → ℝ) (hf : IsAxialPeriodic Lz f) (i : Fin 3) (y : Space3) :
        partial3 i f (shiftZ Lz y) = partial3 i f y := by
      unfold partial3
      have hev : (fun w => f (w + mkSpace3 0 0 Lz)) = f := by
        funext w; have hsh : w + mkSpace3 0 0 Lz = shiftZ Lz w := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
        rw [hsh, hf w]
      have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      have hfd := congrArg (fun u => fderiv ℝ u y) hev; rw [fderiv_comp_add_right, hsh] at hfd
      exact congrArg (fun L => L (basis3 i)) hfd
    have hint_f (f : Space3 → ℝ) (hf : ContDiff ℝ ∞ f) (y : Space3) :
        IntegrableOn (fun z => f (mkSpace3 (y 0) (y 1) z)) (Ioo (0 : ℝ) Lz) := by
      have hc : Continuous (fun z : ℝ => mkSpace3 (y 0) (y 1) z) := by
        have he : (fun z => mkSpace3 (y 0) (y 1) z) =
            fun z => (y 0) • basis3 0 + (y 1) • basis3 1 + z • basis3 2 := by
          funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
        rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
      exact ((hf.continuous.comp hc).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    unfold lap3RScalar
    rw [integral_finset_sum _ fun i _ => hint_f _ (hpij i i) x]
    rw [Fin.sum_univ_three]
    -- `i = 2` term vanishes by 1D FTC + periodicity of `partial3 2 φ`
    have hz2 : ∫ z in Ioo (0 : ℝ) Lz, partial3 2 (partial3 2 φ) (mkSpace3 (x 0) (x 1) z) = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
      have hd : ∀ z ∈ uIcc (0 : ℝ) Lz, HasDerivAt (fun s => partial3 2 φ (mkSpace3 (x 0) (x 1) s))
          (partial3 2 (partial3 2 φ) (mkSpace3 (x 0) (x 1) z)) z := fun z _ => by
        have he : (fun s => mkSpace3 (x 0) (x 1) s) =
            fun s => (x 0) • basis3 0 + (x 1) • basis3 1 + s • basis3 2 := by
          funext s; ext c; fin_cases c <;> simp [mkSpace3, basis3]
        have hs : HasDerivAt (fun s => mkSpace3 (x 0) (x 1) s) (basis3 2) z := by
          rw [he]; simpa using ((hasDerivAt_id z).smul_const (basis3 2)).const_add
            ((x 0) • basis3 0 + (x 1) • basis3 1)
        exact ((hpi 2).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z hs
      have hint_2 : IntervalIntegrable (fun z => partial3 2 (partial3 2 φ) (mkSpace3 (x 0) (x 1) z)) volume 0 Lz := by
        have hline : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
          have he : (fun z => mkSpace3 (x 0) (x 1) z) =
              fun z => (x 0) • basis3 0 + (x 1) • basis3 1 + z • basis3 2 := by
            funext z; ext c; fin_cases c <;> simp [mkSpace3, basis3]
          rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
        exact ((hpij 2 2).continuous.comp hline).intervalIntegrable 0 Lz
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_2]
      have hsh : mkSpace3 (x 0) (x 1) Lz = shiftZ Lz (mkSpace3 (x 0) (x 1) 0) := by
        ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh, hper_p φ hφ.2.1 2, sub_self]
    -- `i = 0, 1` terms vanish by differentiating `∫_0^{Lz} φ(y₀, y₁, z) dz = 0` on `PipeOpen`
    have hmean_deriv (f : Space3 → ℝ) (hf : ContDiff ℝ ∞ f)
        (h0 : ∀ y ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, f (mkSpace3 (y 0) (y 1) z) = 0)
        (i : Fin 2) :
        ∀ y ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, partial3 ⟨i.1, by omega⟩ f (mkSpace3 (y 0) (y 1) z) = 0 := by
      intro y hy
      let e : Space3 := basis3 ⟨i.1, by omega⟩
      have hopen_t : IsOpen {t : ℝ | y + t • e ∈ PipeOpen} :=
        pipeOpen_isOpen.preimage (continuous_const.add ((continuous_id : Continuous (id : ℝ → ℝ)).smul continuous_const))
      obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hopen_t 0 (by simpa using hy)
      have hball_sub : Metric.closedBall (0 : ℝ) (r0 / 2) ⊆ {t : ℝ | y + t • e ∈ PipeOpen} :=
        fun t ht => hr0_sub (by
          rw [Metric.mem_closedBall, dist_zero_right] at ht
          rw [Metric.mem_ball, dist_zero_right]; linarith)
      let F : ℝ → ℝ → ℝ := fun t z => f (mkSpace3 ((y + t • e) 0) ((y + t • e) 1) z)
      let F' : ℝ → ℝ → ℝ := fun t z => partial3 ⟨i.1, by omega⟩ f (mkSpace3 ((y + t • e) 0) ((y + t • e) 1) z)
      have hmk_d (t z : ℝ) : HasDerivAt (fun s : ℝ => mkSpace3 ((y + s • e) 0) ((y + s • e) 1) z) e t := by
        have heq : (fun s : ℝ => mkSpace3 ((y + s • e) 0) ((y + s • e) 1) z) =
            fun s : ℝ => mkSpace3 (y 0) (y 1) z + s • e := by
          funext s; ext c; fin_cases i <;> fin_cases c <;> simp [e, mkSpace3, basis3]
        rw [heq]; simpa using ((hasDerivAt_id t).smul_const e).const_add (mkSpace3 (y 0) (y 1) z)
      have hF_deriv (t : ℝ) (z : ℝ) : HasDerivAt (fun s => F s z) (F' t z) t :=
        (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hmk_d t z)
      have hF'_cont : Continuous (Function.uncurry F') := by
        have hpf : ContDiff ℝ ∞ (partial3 ⟨i.1, by omega⟩ f) :=
          (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have hmk_c : Continuous (fun p : ℝ × ℝ => mkSpace3 ((y + p.1 • e) 0) ((y + p.1 • e) 1) p.2) := by
          have heq : (fun p : ℝ × ℝ => mkSpace3 ((y + p.1 • e) 0) ((y + p.1 • e) 1) p.2) =
              fun p => mkSpace3 (y 0) (y 1) 0 + p.1 • e + p.2 • basis3 2 := by
            funext p; ext c; fin_cases i <;> fin_cases c <;> simp [e, mkSpace3, basis3]
          rw [heq]; fun_prop
        exact hpf.continuous.comp hmk_c
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-(r0 / 2)) (r0 / 2) ×ˢ Icc (0 : ℝ) Lz)).exists_bound_of_continuousOn hF'_cont.continuousOn
      have hdif := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo (0 : ℝ) Lz))
        (F := F) (F' := F') (x₀ := 0) (bound := fun _ => max B 0)
        (Metric.ball_mem_nhds 0 (half_pos hr0_pos))
        (Eventually.of_forall fun t => (hint_f f hf (y + t • e)).aestronglyMeasurable)
        (by
          have h0_eq : F 0 = fun z => f (mkSpace3 (y 0) (y 1) z) := funext fun z => by simp [F]
          rw [h0_eq]; exact hint_f f hf y)
        (by
          have h0_eq : F' 0 = fun z => partial3 ⟨i.1, by omega⟩ f (mkSpace3 (y 0) (y 1) z) := funext fun z => by simp [F']
          rw [h0_eq]; exact (hint_f (partial3 ⟨i.1, by omega⟩ f) ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) y).aestronglyMeasurable)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz t ht
          have ht_icc : t ∈ Icc (-(r0 / 2)) (r0 / 2) := by
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
            exact ⟨ht.1.le, ht.2.le⟩
          exact (hB (t, z) ⟨ht_icc, Ioo_subset_Icc_self hz⟩).trans (le_max_left B 0))
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        (ae_of_all _ fun z t _ => hF_deriv t z)
      have hconst0 : (fun t => ∫ z in Ioo (0 : ℝ) Lz, F t z) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds 0 (half_pos hr0_pos)] with t ht
        exact h0 (y + t • e) (hball_sub (Metric.ball_subset_closedBall ht))
      have heq0 := hdif.2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst0)
      simpa [F'] using heq0
    have hz0 : ∫ z in Ioo (0 : ℝ) Lz, partial3 0 (partial3 0 φ) (mkSpace3 (x 0) (x 1) z) = 0 :=
      hmean_deriv (partial3 0 φ) (hpi 0) (hmean_deriv φ hφ.1 hφ.2.2.2 0) 0 x hx
    have hz1 : ∫ z in Ioo (0 : ℝ) Lz, partial3 1 (partial3 1 φ) (mkSpace3 (x 0) (x 1) z) = 0 :=
      hmean_deriv (partial3 1 φ) (hpi 1) (hmean_deriv φ hφ.1 hφ.2.2.2 1) 1 x hx
    rw [hz0, hz1, hz2]; ring
  -- `lapSub.topologicalClosure = zeroAxialScalarClosed Lz`, so `q ∈ lapSub.topologicalClosure`
  let S := lapSub.topologicalClosure
  have hS_le : S ≤ zeroAxialScalarClosed Lz :=
    lapSub.topologicalClosure_minimal hlap_sub (zeroAxialScalarSubmodule Lz).isClosed_topologicalClosure
  have hq_mem_S : q ∈ S := by
    have : CompleteSpace S := lapSub.isClosed_topologicalClosure.completeSpace_coe
    let proj : Lp ℝ 2 (pipeMeasure Lz) := S.starProjection q
    let q_perp := q - proj
    have hq_perp_mem : q_perp ∈ zeroAxialScalarClosed Lz :=
      (zeroAxialScalarClosed Lz).sub_mem hq (hS_le (S.starProjection_apply_mem q))
    have hq_perp_orth : ∀ φ : Space3 → ℝ, IsSmoothNeumannPipe Lz φ →
        ∫ x in PipeFund Lz, q_perp x * lap3RScalar φ x = 0 := by
      intro φ hφ
      let g : Lp ℝ 2 (pipeMeasure Lz) := (lap3RScalar_memLp hφ.1).toLp (lap3RScalar φ)
      have hg_mem : g ∈ S := Submodule.le_topologicalClosure lapSub ⟨φ, hφ, (lap3RScalar_memLp hφ.1).coeFn_toLp⟩
      have hor : inner ℝ q_perp g = 0 := Submodule.starProjection_inner_eq_zero q g hg_mem
      rw [L2.inner_def] at hor
      rw [← hor]
      refine integral_congr_ae ?_
      filter_upwards [(lap3RScalar_memLp hφ.1).coeFn_toLp] with x hx
      rw [hx, Real.inner_apply, mul_comm]
    have h0 : q_perp = 0 := neumann_lap_orth_eq_zero hL hq_perp_mem hq_perp_orth
    have hq_eq : q = proj := sub_eq_zero.mp h0
    rw [hq_eq]; exact S.starProjection_apply_mem q
  -- Approximate `q` by `g ∈ lapSub` to conclude `‖q‖ ≤ M`
  rcases (norm_nonneg q).eq_or_lt with hq0 | hq_pos
  · rw [← hq0]; exact hM
  · by_contra hgt; push Not at hgt
    set ε : ℝ := (‖q‖ - M) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hδ : 0 < ε * ‖q‖ / (‖q‖ + M + 1) := by positivity
    have hq_cl : q ∈ closure (lapSub : Set (Lp ℝ 2 (pipeMeasure Lz))) := hq_mem_S
    rw [Metric.mem_closure_iff] at hq_cl
    obtain ⟨g, hg_mem, hg_dist⟩ := hq_cl _ hδ
    obtain ⟨φ, hφ, hg_ae⟩ := hg_mem
    have hinner_bd : |inner ℝ q g| ≤ M * ‖g‖ := by
      have hi_eq : inner ℝ q g = ∫ x in PipeFund Lz, q x * lap3RScalar φ x := by
        rw [L2.inner_def]
        exact integral_congr_ae (hg_ae.mono fun x hx => by dsimp only; rw [hx, Real.inner_apply, mul_comm])
      have hn_eq : ‖g‖ = normL2Pipe Lz (lap3RScalar φ) := by
        rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1; exact eLpNorm_congr_ae hg_ae
      rw [hi_eq, hn_eq]; exact hbd φ hφ
    have hdiff_le : ‖q - g‖ < ε * ‖q‖ / (‖q‖ + M + 1) := by rwa [dist_eq_norm] at hg_dist
    have hg_norm : ‖g‖ ≤ ‖q‖ + ‖q - g‖ := by
      have := norm_sub_le q (q - g); rwa [sub_sub_cancel] at this
    have hsq_le : ‖q‖ ^ 2 ≤ M * ‖g‖ + ‖q‖ * ‖q - g‖ := by
      have h1 : ‖q‖ ^ 2 = inner ℝ q g + inner ℝ q (q - g) := by
        rw [← inner_add_right, add_sub_cancel, real_inner_self_eq_norm_sq]
      have h2 := (le_abs_self _).trans hinner_bd
      have h3 := real_inner_le_norm q (q - g)
      linarith
    have hcomb : ‖q‖ ^ 2 ≤ M * ‖q‖ + (M + ‖q‖) * ‖q - g‖ := by
      nlinarith [hsq_le, hg_norm, hM]
    have h2 : (M + ‖q‖) * ‖q - g‖ ≤ ε * ‖q‖ := by
      have hpos_d : 0 < ‖q‖ + M + 1 := by positivity
      calc (M + ‖q‖) * ‖q - g‖ ≤ (‖q‖ + M + 1) * (ε * ‖q‖ / (‖q‖ + M + 1)) :=
            mul_le_mul (by linarith) hdiff_le.le (norm_nonneg _) hpos_d.le
        _ = ε * ‖q‖ := mul_div_cancel₀ _ hpos_d.ne'
    have h3 : (‖q‖ - M) * ‖q‖ ≤ ε * ‖q‖ := by nlinarith [hcomb, h2]
    have h4 : ‖q‖ - M ≤ ε := le_of_mul_le_mul_right h3 hq_pos
    dsimp only [ε] at h4; linarith

/-! ## 4. Closed-Pipe Neumann Green Identity and Zero-Axial Gradient Submodule -/

/-- Scalar Neumann Green identity for `p` smooth on `closedPipe` (not requiring global `ContDiff`):
`∫ p Δ φ = -∫ ⟨∇ p, ∇ φ⟩`. -/
theorem pipe_neumann_green_closed {Lz : ℝ} (hL : 0 < Lz) {p φ : Space3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p closedPipe) (hp_per : ∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x)
    (hφ : IsSmoothNeumannPipe Lz φ) :
    ∫ x in PipeFund Lz, p x * lap3RScalar φ x =
      -(∫ x in PipeFund Lz, inner ℝ (grad3R p x) (grad3R φ x)) := by
  let dp (i : Fin 3) (x : Space3) : ℝ := fderivWithin ℝ p closedPipe x (basis3 i)
  have hdp_sm (i : Fin 3) : ContDiffOn ℝ ∞ (dp i) closedPipe :=
    ((hp.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hdp_eq (i : Fin 3) : ∀ x ∈ PipeOpen, partial3 i p x = dp i x := fun x hx => by
    unfold dp partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hpi (i : Fin 3) : ContDiff ℝ ∞ (partial3 i φ) :=
    (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpij (i j : Fin 3) : ContDiff ℝ ∞ (partial3 i (partial3 j φ)) :=
    ((hpi j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hlap_c : Continuous (lap3RScalar φ) := by
    unfold lap3RScalar; exact continuous_finset_sum _ fun i _ => (hpij i i).continuous
  let F : Space3 → Space3 := fun x => p x • grad3R φ x
  let D : Space3 → ℝ := fun x => p x * lap3RScalar φ x + ∑ i : Fin 3, dp i x * partial3 i φ x
  have hF_c : ContinuousOn F closedPipe := by
    have hgp : Continuous (grad3R φ) := by
      have he : grad3R φ = fun x => ∑ i : Fin 3, partial3 i φ x • basis3 i := by
        funext x; ext j; fin_cases j <;> simp [grad3R, basis3, Fin.sum_univ_three]
      rw [he]; exact continuous_finset_sum _ fun i _ => (hpi i).continuous.smul continuous_const
    exact hp.continuousOn.smul hgp.continuousOn
  have hD_c : ContinuousOn D closedPipe :=
    (hp.continuousOn.mul hlap_c.continuousOn).add
      (continuousOn_finsetSum _ fun i _ => (hdp_sm i).continuousOn.mul (hpi i).continuous.continuousOn)
  -- Evaluate `∫_PipeFund D` via polar coordinates (identical to `pipe_div_theorem`, using `closedPipe` derivatives)
  have hper_p : ∀ x ∈ closedPipe, p (shiftZ Lz x) = p x := fun x hx => by
    -- By continuity on `closedPipe` from `PipeOpen`
    have h_op : ∀ r ∈ Ioo (0 : ℝ) 1, p (shiftZ Lz (mkSpace3 (r * x 0) (r * x 1) (x 2))) =
        p (mkSpace3 (r * x 0) (r * x 1) (x 2)) := fun r hr => by
      apply hp_per
      change (r * x 0) ^ 2 + (r * x 1) ^ 2 < 1
      have : (r * x 0) ^ 2 + (r * x 1) ^ 2 = r ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      rw [this]
      have hx1 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
      have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    let γ : ℝ → Space3 := fun r => mkSpace3 (r * x 0) (r * x 1) (x 2)
    have hγ_c : Continuous γ := by
      have he : γ = fun r => r • mkSpace3 (x 0) (x 1) 0 + mkSpace3 0 0 (x 2) := by
        funext r; ext c; fin_cases c <;> simp [γ, mkSpace3]
      rw [he]; fun_prop
    have hγ_cl : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ closedPipe := fun r hr => by
      change (r * x 0) ^ 2 + (r * x 1) ^ 2 ≤ 1
      have : (r * x 0) ^ 2 + (r * x 1) ^ 2 = r ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      rw [this]
      have hx1 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg r]
    have hsh_c : Continuous (shiftZ Lz) := by
      have he : shiftZ Lz = fun y => y + mkSpace3 0 0 Lz := by
        funext y; ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [he]; fun_prop
    let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hrn_mem (n : ℕ) : rn n ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [rn]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hpos]; linarith
      exact ⟨by linarith, by linarith [div_pos one_pos hpos]⟩
    have hrn_tend : Tendsto rn atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          dsimp only [Function.comp_apply]; push_cast; ring
      simpa [rn] using tendsto_const_nhds.sub h0
    have h1 : Tendsto (fun n => p (shiftZ Lz (γ (rn n)))) atTop (𝓝 (p (shiftZ Lz (γ 1)))) := by
      have hc : ContinuousOn (fun r => p (shiftZ Lz (γ r))) (Icc 0 1) :=
        hp.continuousOn.comp (hsh_c.comp hγ_c).continuousOn fun r hr => hγ_cl r hr
      exact (hc 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hrn_mem n)))
    have h2 : Tendsto (fun n => p (γ (rn n))) atTop (𝓝 (p (γ 1))) := by
      have hc : ContinuousOn (fun r => p (γ r)) (Icc 0 1) :=
        hp.continuousOn.comp hγ_c.continuousOn fun r hr => hγ_cl r hr
      exact (hc 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hrn_mem n)))
    have hγ1 : γ 1 = x := by ext c; fin_cases c <;> simp [γ, mkSpace3]
    rw [hγ1] at h1 h2
    exact tendsto_nhds_unique (h1.congr fun n => h_op (rn n) (hrn_mem n)) h2
  have hper_φ_p (i : Fin 3) (x : Space3) : partial3 i φ (shiftZ Lz x) = partial3 i φ x := by
    unfold partial3
    have hev : (fun y => φ (y + mkSpace3 0 0 Lz)) = φ := by
      funext y; have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh, hφ.2.1 y]
    have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    have hfd := congrArg (fun g => fderiv ℝ g x) hev; rw [fderiv_comp_add_right, hsh] at hfd
    exact congrArg (fun L => L (basis3 i)) hfd
  have hF_per : ∀ x ∈ closedPipe, F (shiftZ Lz x) = F x := fun x hx => by
    dsimp only [F]; rw [hper_p x hx]; congr 1; ext i; exact hper_φ_p i x
  -- Use `pipe_integral_eq_cyl` and 1D FTC in `(r, θ, z)`
  have hD_zero : ∫ x in PipeFund Lz, D x = 0 := by
    rw [pipe_integral_eq_cyl hL hD_c]
    let Fr : ℝ → ℝ → ℝ → ℝ := fun r θ z => Real.cos θ * F (cylPt r θ z) 0 + Real.sin θ * F (cylPt r θ z) 1
    let Fth : ℝ → ℝ → ℝ → ℝ := fun r θ z => -Real.sin θ * F (cylPt r θ z) 0 + Real.cos θ * F (cylPt r θ z) 1
    let Fz : ℝ → ℝ → ℝ → ℝ := fun r θ z => F (cylPt r θ z) 2
    let df (i j : Fin 3) (x : Space3) : ℝ :=
      dp i x * partial3 j φ x + p x * partial3 i (partial3 j φ) x
    have hdf_c (i j : Fin 3) : ContinuousOn (df i j) closedPipe :=
      ((hdp_sm i).continuousOn.mul (hpi j).continuous.continuousOn).add
        (hp.continuousOn.mul (hpij i j).continuous.continuousOn)
    have hcyl_c : Continuous cylMap := by
      have he : cylMap = fun q : ℝ × ℝ × ℝ => mkSpace3 (q.1 * Real.cos q.2.1) (q.1 * Real.sin q.2.1) q.2.2 := rfl
      rw [he]
      apply Continuous.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
      rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
    have hcyl_cl (r θ z : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : cylPt r θ z ∈ closedPipe := by
      change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ 1
      have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [this]; nlinarith [hr.1, hr.2]
    let Ar : ℝ → ℝ → ℝ → ℝ := fun r θ z =>
      Fr r θ z + r * (Real.cos θ * (Real.cos θ * df 0 0 (cylPt r θ z) + Real.sin θ * df 1 0 (cylPt r θ z)) +
        Real.sin θ * (Real.cos θ * df 0 1 (cylPt r θ z) + Real.sin θ * df 1 1 (cylPt r θ z)))
    let Ath : ℝ → ℝ → ℝ → ℝ := fun r θ z =>
      (-Real.cos θ * F (cylPt r θ z) 0 - Real.sin θ * F (cylPt r θ z) 1) +
        (-Real.sin θ) * ((-r * Real.sin θ) * df 0 0 (cylPt r θ z) + (r * Real.cos θ) * df 1 0 (cylPt r θ z)) +
        Real.cos θ * ((-r * Real.sin θ) * df 0 1 (cylPt r θ z) + (r * Real.cos θ) * df 1 1 (cylPt r θ z))
    let Az : ℝ → ℝ → ℝ → ℝ := fun r θ z => r * df 2 2 (cylPt r θ z)
    have hsum_eq (r θ z : ℝ) : r * D (cylPt r θ z) = Ar r θ z + Ath r θ z + Az r θ z := by
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h1 : Ar r θ z + Ath r θ z + Az r θ z =
          r * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * (df 0 0 (cylPt r θ z) + df 1 1 (cylPt r θ z)) +
            df 2 2 (cylPt r θ z)) := by
        dsimp only [Ar, Ath, Az, Fr]; ring
      rw [h1, hcs, one_mul]
      dsimp only [D, df, lap3RScalar]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
    have hcont3 (G : ℝ → ℝ → ℝ → ℝ) (hG : ContinuousOn (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz)) :
        IntegrableOn (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) (Ioo 0 1 ×ˢ Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 Lz) :=
      (hG.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    have hcomp_c {g : Space3 → ℝ} (hg : ContinuousOn g closedPipe) :
        ContinuousOn (fun q : ℝ × ℝ × ℝ => g (cylPt q.1 q.2.1 q.2.2))
          (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz) :=
      hg.comp hcyl_c.continuousOn fun q hq => hcyl_cl q.1 q.2.1 q.2.2 hq.1
    have hF_i_c (i : Fin 3) : ContinuousOn (fun q : ℝ × ℝ × ℝ => F (cylPt q.1 q.2.1 q.2.2) i)
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz) :=
      hcomp_c ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c)
    have hAr_c : ContinuousOn (fun q : ℝ × ℝ × ℝ => Ar q.1 q.2.1 q.2.2)
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz) := by
      dsimp only [Ar, Fr]
      refine (((Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).continuousOn.mul (hF_i_c 0)).add
        ((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn.mul (hF_i_c 1))).add ?_
      refine continuousOn_fst.mul ?_
      refine (((Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).continuousOn.mul
        (((Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).continuousOn.mul (hcomp_c (hdf_c 0 0))).add
          ((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn.mul (hcomp_c (hdf_c 1 0))))).add
        ((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn.mul
        (((Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).continuousOn.mul (hcomp_c (hdf_c 0 1))).add
          ((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn.mul (hcomp_c (hdf_c 1 1))))))
    have hAth_c : ContinuousOn (fun q : ℝ × ℝ × ℝ => Ath q.1 q.2.1 q.2.2)
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz) := by
      dsimp only [Ath]
      have hc : ContinuousOn (fun q : ℝ × ℝ × ℝ => Real.cos q.2.1)
          (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz) := by fun_prop
      have hs : ContinuousOn (fun q : ℝ × ℝ × ℝ => Real.sin q.2.1)
          (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz) := by fun_prop
      refine (((hc.neg.mul (hF_i_c 0)).sub (hs.mul (hF_i_c 1))).add
        (hs.neg.mul (((continuousOn_fst.neg.mul hs).mul (hcomp_c (hdf_c 0 0))).add
          ((continuousOn_fst.mul hc).mul (hcomp_c (hdf_c 1 0)))))).add
        (hc.mul (((continuousOn_fst.neg.mul hs).mul (hcomp_c (hdf_c 0 1))).add
          ((continuousOn_fst.mul hc).mul (hcomp_c (hdf_c 1 1)))))
    have hAz_c : ContinuousOn (fun q : ℝ × ℝ × ℝ => Az q.1 q.2.1 q.2.2)
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz) :=
      continuousOn_fst.mul (hcomp_c (hdf_c 2 2))
    -- Integrate `Ar`, `Ath`, `Az` separately via Fubini + 1D FTC
    have hInt_Ar : ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Ar r θ z = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun z => integral_eq_zero_of_ae (ae_of_all _ fun θ => ?_))
      change ∫ r in Ioo (0 : ℝ) 1, Ar r θ z = 0
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hFr_c : ContinuousOn (fun r => r * Fr r θ z) (Icc 0 1) := by
        have hcr : Continuous (fun r => cylPt r θ z) := hcyl_c.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (θ, z)))
        have h0 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp hcr.continuousOn fun r hr => hcyl_cl r θ z hr
        have h1 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp hcr.continuousOn fun r hr => hcyl_cl r θ z hr
        exact continuousOn_id.mul ((continuousOn_const.mul h0).add (continuousOn_const.mul h1))
      have hAr_int : IntervalIntegrable (fun r => Ar r θ z) volume 0 1 := by
        have hc : ContinuousOn (fun r => Ar r θ z) (Icc 0 1) := by
          have hsub : ∀ r ∈ Icc (0 : ℝ) 1, cylPt r θ z ∈ closedPipe := fun r hr => hcyl_cl r θ z hr
          have hcr : Continuous (fun r => cylPt r θ z) := hcyl_c.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (θ, z)))
          have hf0 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp hcr.continuousOn hsub
          have hf1 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp hcr.continuousOn hsub
          have hd00 := (hdf_c 0 0).comp hcr.continuousOn hsub
          have hd10 := (hdf_c 1 0).comp hcr.continuousOn hsub
          have hd01 := (hdf_c 0 1).comp hcr.continuousOn hsub
          have hd11 := (hdf_c 1 1).comp hcr.continuousOn hsub
          exact ((continuousOn_const.mul hf0).add (continuousOn_const.mul hf1)).add
            (continuousOn_id.mul ((continuousOn_const.mul ((continuousOn_const.mul hd00).add (continuousOn_const.mul hd10))).add
              (continuousOn_const.mul ((continuousOn_const.mul hd01).add (continuousOn_const.mul hd11)))))
        exact hc.intervalIntegrable_of_Icc zero_le_one
      have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => s * Fr s θ z) (Ar r θ z) r := by
        intro r hr
        have hop : cylPt r θ z ∈ PipeOpen := by
          change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
          have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [this]; nlinarith [hr.1, hr.2]
        have hF_diff : DifferentiableAt ℝ F (cylPt r θ z) := by
          have h1 : ContDiffAt ℝ ∞ p (cylPt r θ z) := (hp.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hop)
          have hgp : ContDiff ℝ ∞ (grad3R φ) := by
            have he : grad3R φ = fun x => ∑ i : Fin 3, partial3 i φ x • basis3 i := by
              funext x; ext j; fin_cases j <;> simp [grad3R, basis3, Fin.sum_univ_three]
            rw [he]; exact ContDiff.sum fun i _ => (hpi i).smul contDiff_const
          exact (h1.smul hgp.contDiffAt).differentiableAt (by simp)
        have hFi_d (i : Fin 3) : DifferentiableAt ℝ (fun x => F x i) (cylPt r θ z) :=
          (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).differentiableAt.comp _ hF_diff
        have hpart_F (i j : Fin 3) : partial3 i (fun x => F x j) (cylPt r θ z) = df i j (cylPt r θ z) := by
          have he : (fun y => F y j) = fun y => p y * partial3 j φ y := by funext y; simp [F, grad3R]
          rw [he]
          have hdp' : DifferentiableAt ℝ p (cylPt r θ z) :=
            ((hp.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hop)).differentiableAt (by simp)
          have hfd := fderiv_fun_mul hdp' ((hpi j).differentiable (by simp) (cylPt r θ z))
          have hval := congrArg (fun L => L (basis3 i)) hfd
          change fderiv ℝ (fun y => p y * partial3 j φ y) (cylPt r θ z) (basis3 i) = df i j (cylPt r θ z)
          rw [hval]
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
          have he1 : fderiv ℝ p (cylPt r θ z) (basis3 i) = dp i (cylPt r θ z) := hdp_eq i _ hop
          rw [he1]; unfold df partial3; ring
        have hd_r (j : Fin 3) : HasDerivAt (fun s => F (cylPt s θ z) j)
            (Real.cos θ * df 0 j (cylPt r θ z) + Real.sin θ * df 1 j (cylPt r θ z)) r := by
          have heq : (fun s => cylPt s θ z) =
              fun s => s • (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) + z • basis3 2 := by
            funext s; ext c; fin_cases c <;> simp [cylPt, mkSpace3, basis3]
          have hdc : HasDerivAt (fun s => cylPt s θ z) (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) r := by
            rw [heq]; simpa using ((hasDerivAt_id r).smul_const (Real.cos θ • basis3 0 + Real.sin θ • basis3 1)).add_const (z • basis3 2)
          have hcomp := (hFi_d j).hasFDerivAt.comp_hasDerivAt r hdc
          refine hcomp.congr_deriv ?_; simp [map_add, map_smul, partial3, ← hpart_F]
        have h1 := ((hd_r 0).const_mul (Real.cos θ)).fun_add ((hd_r 1).const_mul (Real.sin θ))
        simpa [Ar, Fr] using (hasDerivAt_id r).fun_mul h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFr_c hderiv hAr_int]
      have hFr1 : Fr 1 θ z = 0 := by
        dsimp only [Fr, F, grad3R]
        have hbn := hφ.2.2.1 θ z
        calc Real.cos θ * (p (cylPt 1 θ z) * partial3 0 φ (cylPt 1 θ z)) +
              Real.sin θ * (p (cylPt 1 θ z) * partial3 1 φ (cylPt 1 θ z))
            = p (cylPt 1 θ z) * (Real.cos θ * partial3 0 φ (cylPt 1 θ z) +
                Real.sin θ * partial3 1 φ (cylPt 1 θ z)) := by ring
          _ = 0 := by rw [hbn, mul_zero]
      simp [hFr1]
    have hInt_Ath : ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Ath r θ z = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
      change ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Ath r θ z = 0
      have hi_th : Integrable (Function.uncurry fun θ r : ℝ => Ath r θ z)
          ((volume.restrict (Ioo 0 (2 * Real.pi))).prod (volume.restrict (Ioo 0 1))) := by
        rw [Measure.prod_restrict]
        have hcont_z : ContinuousOn (fun q : ℝ × ℝ => Ath q.2 q.1 z) (Icc 0 (2 * Real.pi) ×ˢ Icc 0 1) := by
          have hc_cyl : Continuous (fun q : ℝ × ℝ => cylPt q.2 q.1 z) :=
            hcyl_c.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
          have hcl : ∀ q ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1, cylPt q.2 q.1 z ∈ closedPipe :=
            fun q hq => hcyl_cl q.2 q.1 z hq.2
          have hf0 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp hc_cyl.continuousOn hcl
          have hf1 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp hc_cyl.continuousOn hcl
          have hd00 := (hdf_c 0 0).comp hc_cyl.continuousOn hcl
          have hd10 := (hdf_c 1 0).comp hc_cyl.continuousOn hcl
          have hd01 := (hdf_c 0 1).comp hc_cyl.continuousOn hcl
          have hd11 := (hdf_c 1 1).comp hc_cyl.continuousOn hcl
          have hc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.1) (Icc 0 (2 * Real.pi) ×ˢ Icc 0 1) := by fun_prop
          have hs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.1) (Icc 0 (2 * Real.pi) ×ˢ Icc 0 1) := by fun_prop
          exact (((hc.neg.mul hf0).sub (hs.mul hf1)).add
            (hs.neg.mul (((continuousOn_snd.neg.mul hs).mul hd00).add ((continuousOn_snd.mul hc).mul hd10)))).add
            (hc.mul (((continuousOn_snd.neg.mul hs).mul hd01).add ((continuousOn_snd.mul hc).mul hd11)))
        exact (hcont_z.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      rw [integral_integral_swap hi_th]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun τ => Fth r τ z) (Ath r θ z) θ := fun θ _ => by
        have hop : cylPt r θ z ∈ PipeOpen := by
          change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
          have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [this]; nlinarith [hr.1, hr.2]
        have hF_diff : DifferentiableAt ℝ F (cylPt r θ z) := by
          have h1 : ContDiffAt ℝ ∞ p (cylPt r θ z) := (hp.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hop)
          have hgp : ContDiff ℝ ∞ (grad3R φ) := by
            have he : grad3R φ = fun x => ∑ i : Fin 3, partial3 i φ x • basis3 i := by
              funext x; ext j; fin_cases j <;> simp [grad3R, basis3, Fin.sum_univ_three]
            rw [he]; exact ContDiff.sum fun i _ => (hpi i).smul contDiff_const
          exact (h1.smul hgp.contDiffAt).differentiableAt (by simp)
        have hFi_d (i : Fin 3) : DifferentiableAt ℝ (fun x => F x i) (cylPt r θ z) :=
          (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).differentiableAt.comp _ hF_diff
        have hpart_F (i j : Fin 3) : partial3 i (fun x => F x j) (cylPt r θ z) = df i j (cylPt r θ z) := by
          have he : (fun y => F y j) = fun y => p y * partial3 j φ y := by funext y; simp [F, grad3R]
          rw [he]
          have hdp' : DifferentiableAt ℝ p (cylPt r θ z) :=
            ((hp.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hop)).differentiableAt (by simp)
          have hfd := fderiv_fun_mul hdp' ((hpi j).differentiable (by simp) (cylPt r θ z))
          have hval := congrArg (fun L => L (basis3 i)) hfd
          change fderiv ℝ (fun y => p y * partial3 j φ y) (cylPt r θ z) (basis3 i) = df i j (cylPt r θ z)
          rw [hval]
          simp only [add_apply, smul_apply, smul_eq_mul]
          have he1 : fderiv ℝ p (cylPt r θ z) (basis3 i) = dp i (cylPt r θ z) := hdp_eq i _ hop
          rw [he1]; unfold df partial3; ring
        have hd_th (j : Fin 3) : HasDerivAt (fun τ => F (cylPt r τ z) j)
            ((-r * Real.sin θ) * df 0 j (cylPt r θ z) + (r * Real.cos θ) * df 1 j (cylPt r θ z)) θ := by
          have heq : (fun τ => cylPt r τ z) =
              fun τ => (r * Real.cos τ) • basis3 0 + (r * Real.sin τ) • basis3 1 + z • basis3 2 := by
            funext τ; ext c; fin_cases c <;> simp [cylPt, mkSpace3, basis3]
          have hdc : HasDerivAt (fun τ => cylPt r τ z)
              ((-r * Real.sin θ) • basis3 0 + (r * Real.cos θ) • basis3 1) θ := by
            rw [heq]
            have h0 := ((Real.hasDerivAt_cos θ).const_mul r).smul_const (basis3 0)
            have h1 := ((Real.hasDerivAt_sin θ).const_mul r).smul_const (basis3 1)
            refine ((h0.add h1).add_const (z • basis3 2)).congr_deriv ?_
            ext c; fin_cases c <;> simp [basis3] <;> ring
          have hcomp := (hFi_d j).hasFDerivAt.comp_hasDerivAt θ hdc
          refine hcomp.congr_deriv ?_; simp [map_add, map_smul, partial3, ← hpart_F]
        have h0 := ((Real.hasDerivAt_sin θ).const_mul (-1 : ℝ)).fun_mul (hd_th 0)
        have h1 := (Real.hasDerivAt_cos θ).fun_mul (hd_th 1)
        refine ((h0.fun_add h1).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).congr_deriv ?_
        · dsimp only [Fth]; ring
        · dsimp only [Ath]; ring
      have hAth_int : IntervalIntegrable (fun θ => Ath r θ z) volume 0 (2 * Real.pi) := by
        have hc : Continuous (fun θ => Ath r θ z) := by
          have hc_cyl : Continuous (fun θ => cylPt r θ z) :=
            hcyl_c.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
          have hcl : ∀ θ, cylPt r θ z ∈ closedPipe := fun θ => hcyl_cl r θ z (Ioo_subset_Icc_self hr)
          have hf0 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp_continuous hc_cyl hcl
          have hf1 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp_continuous hc_cyl hcl
          have hd00 := (hdf_c 0 0).comp_continuous hc_cyl hcl
          have hd10 := (hdf_c 1 0).comp_continuous hc_cyl hcl
          have hd01 := (hdf_c 0 1).comp_continuous hc_cyl hcl
          have hd11 := (hdf_c 1 1).comp_continuous hc_cyl hcl
          exact (((Real.continuous_cos.neg.mul hf0).sub (Real.continuous_sin.mul hf1)).add
            (Real.continuous_sin.neg.mul (((continuous_const.mul Real.continuous_sin).mul hd00).add
              ((continuous_const.mul Real.continuous_cos).mul hd10)))).add
            (Real.continuous_cos.mul (((continuous_const.mul Real.continuous_sin).mul hd01).add
              ((continuous_const.mul Real.continuous_cos).mul hd11)))
        exact hc.intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hAth_int]
      have hc2pi : cylPt r (2 * Real.pi) z = cylPt r 0 z := by
        ext c; fin_cases c <;> simp [cylPt, mkSpace3]
      simp [Fth, hc2pi]
    have hInt_Az : ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Az r θ z = 0 := by
      have hi1 : Integrable (fun q : ℝ × (ℝ × ℝ) => Az q.2.2 q.2.1 q.1)
          ((volume.restrict (Ioo 0 Lz)).prod ((volume.restrict (Ioo 0 (2 * Real.pi))).prod (volume.restrict (Ioo 0 1)))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
        have hperm : Continuous (fun q : ℝ × ℝ × ℝ => (q.2.2, q.2.1, q.1)) :=
          (continuous_snd.comp continuous_snd).prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
        have hcz : ContinuousOn (fun q : ℝ × ℝ × ℝ => Az q.2.2 q.2.1 q.1)
            (Icc 0 Lz ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc 0 1)) :=
          hAz_c.comp hperm.continuousOn fun q hq => ⟨hq.2.2, hq.2.1, hq.1⟩
        exact (hcz.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
          (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      have hswap1 : (∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Az r θ z) =
          ∫ u : ℝ × ℝ, (∫ z in Ioo (0 : ℝ) Lz, Az u.2 u.1 z) ∂((volume.restrict (Ioo 0 (2 * Real.pi))).prod (volume.restrict (Ioo 0 1))) := by
        have h1 : (∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Az r θ z) =
            ∫ z in Ioo (0 : ℝ) Lz, ∫ u : ℝ × ℝ, Az u.2 u.1 z ∂((volume.restrict (Ioo 0 (2 * Real.pi))).prod (volume.restrict (Ioo 0 1))) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          have hi_in : Integrable (fun u : ℝ × ℝ => Az u.2 u.1 z)
              ((volume.restrict (Ioo 0 (2 * Real.pi))).prod (volume.restrict (Ioo 0 1))) := by
            rw [Measure.prod_restrict]
            have hc_cyl : Continuous (fun u : ℝ × ℝ => cylPt u.2 u.1 z) :=
              hcyl_c.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
            have hcl : ∀ u ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1, cylPt u.2 u.1 z ∈ closedPipe :=
              fun u hu => hcyl_cl u.2 u.1 z hu.2
            exact ((continuousOn_snd.mul ((hdf_c 2 2).comp hc_cyl.continuousOn hcl)).integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
          exact (integral_prod _ hi_in).symm
        rw [h1]
        exact integral_integral_swap (f := fun (z : ℝ) (u : ℝ × ℝ) => Az u.2 u.1 z) hi1
      rw [hswap1]
      refine integral_eq_zero_of_ae ?_
      change ∀ᵐ u ∂((volume.restrict (Ioo 0 (2 * Real.pi))).prod (volume.restrict (Ioo 0 1))),
        (∫ z in Ioo (0 : ℝ) Lz, Az u.2 u.1 z) = 0
      rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine ae_of_all _ fun ⟨θ, r⟩ ⟨_, hr⟩ => ?_
      dsimp only [Az]
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
      have hderiv : ∀ z ∈ uIcc (0 : ℝ) Lz, HasDerivAt (fun s => Fz r θ s) (df 2 2 (cylPt r θ z)) z := fun z _ => by
        have hop : cylPt r θ z ∈ PipeOpen := by
          change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
          have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [this]; nlinarith [hr.1, hr.2]
        have hF_diff : DifferentiableAt ℝ (fun x => F x 2) (cylPt r θ z) := by
          have h1 : ContDiffAt ℝ ∞ p (cylPt r θ z) := (hp.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hop)
          have he : (fun y => F y 2) = fun y => p y * partial3 2 φ y := by funext y; simp [F, grad3R]
          rw [he]; exact (h1.mul (hpi 2).contDiffAt).differentiableAt (by simp)
        have heq : (fun s => cylPt r θ s) =
            fun s => (r * Real.cos θ) • basis3 0 + (r * Real.sin θ) • basis3 1 + s • basis3 2 := by
          funext s; ext c; fin_cases c <;> simp [cylPt, mkSpace3, basis3]
        have hdc : HasDerivAt (fun s => cylPt r θ s) (basis3 2) z := by
          rw [heq]; simpa using ((hasDerivAt_id z).smul_const (basis3 2)).const_add
            ((r * Real.cos θ) • basis3 0 + (r * Real.sin θ) • basis3 1)
        have hcomp := hF_diff.hasFDerivAt.comp_hasDerivAt z hdc
        refine hcomp.congr_deriv ?_
        have he : (fun y => F y 2) = fun y => p y * partial3 2 φ y := by funext y; simp [F, grad3R]
        rw [he]
        have hdp' : DifferentiableAt ℝ p (cylPt r θ z) :=
          ((hp.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hop)).differentiableAt (by simp)
        rw [fderiv_fun_mul hdp' ((hpi 2).differentiable (by simp) _)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        have he1 : fderiv ℝ p (cylPt r θ z) (basis3 2) = dp 2 (cylPt r θ z) := hdp_eq 2 _ hop
        rw [he1]; unfold df partial3; ring
      have hint_z : IntervalIntegrable (fun z => df 2 2 (cylPt r θ z)) volume 0 Lz := by
        have hc : Continuous (fun z => df 2 2 (cylPt r θ z)) := by
          have hc_cyl : Continuous (fun z => cylPt r θ z) :=
            hcyl_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          exact (hdf_c 2 2).comp_continuous hc_cyl fun z => hcyl_cl r θ z (Ioo_subset_Icc_self hr)
        exact hc.intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_z]
      have hsh : cylPt r θ Lz = shiftZ Lz (cylPt r θ 0) := by
        ext c; fin_cases c <;> simp [cylPt, shiftZ, mkSpace3]
      dsimp only [Fz]
      rw [hsh, hF_per _ (hcyl_cl r θ 0 (Ioo_subset_Icc_self hr)), sub_self, mul_zero]
    -- Sum `Ar + Ath + Az`
    simp_rw [hsum_eq]
    have hadd_r (z θ : ℝ) :
        (∫ r in Ioo (0 : ℝ) 1, (Ar r θ z + Ath r θ z + Az r θ z)) =
        (∫ r in Ioo (0 : ℝ) 1, Ar r θ z) + (∫ r in Ioo (0 : ℝ) 1, Ath r θ z) +
        (∫ r in Ioo (0 : ℝ) 1, Az r θ z) := by
      have hi_any (G : ℝ → ℝ → ℝ → ℝ) (hGc : ContinuousOn (fun r => G r θ z) (Icc 0 1)) :
          IntegrableOn (fun r => G r θ z) (Ioo 0 1) :=
        (hGc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hcr : Continuous (fun r => cylPt r θ z) :=
        hcyl_c.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (θ, z)))
      have hcl : ∀ r ∈ Icc (0 : ℝ) 1, cylPt r θ z ∈ closedPipe := fun r hr => hcyl_cl r θ z hr
      have hf0 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp hcr.continuousOn hcl
      have hf1 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hF_c).comp hcr.continuousOn hcl
      have hd00 := (hdf_c 0 0).comp hcr.continuousOn hcl
      have hd10 := (hdf_c 1 0).comp hcr.continuousOn hcl
      have hd01 := (hdf_c 0 1).comp hcr.continuousOn hcl
      have hd11 := (hdf_c 1 1).comp hcr.continuousOn hcl
      have hd22 := (hdf_c 2 2).comp hcr.continuousOn hcl
      have h1 : IntegrableOn (fun r => Ar r θ z) (Ioo 0 1) :=
        hi_any Ar (((continuousOn_const.mul hf0).add (continuousOn_const.mul hf1)).add
          (continuousOn_id.mul ((continuousOn_const.mul ((continuousOn_const.mul hd00).add (continuousOn_const.mul hd10))).add
            (continuousOn_const.mul ((continuousOn_const.mul hd01).add (continuousOn_const.mul hd11))))))
      have h2 : IntegrableOn (fun r => Ath r θ z) (Ioo 0 1) :=
        hi_any Ath ((((continuousOn_const.mul hf0).sub (continuousOn_const.mul hf1)).add
          (continuousOn_const.mul (((continuousOn_id.neg.mul continuousOn_const).mul hd00).add ((continuousOn_id.mul continuousOn_const).mul hd10)))).add
          (continuousOn_const.mul (((continuousOn_id.neg.mul continuousOn_const).mul hd01).add ((continuousOn_id.mul continuousOn_const).mul hd11))))
      have h3 : IntegrableOn (fun r => Az r θ z) (Ioo 0 1) := hi_any Az (continuousOn_id.mul hd22)
      have h12 : IntegrableOn (fun r => Ar r θ z + Ath r θ z) (Ioo 0 1) := h1.add h2
      rw [integral_add h12 h3, integral_add h1 h2]
    have hsplit3 :
        (∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          ((∫ r in Ioo (0 : ℝ) 1, Ar r θ z) + (∫ r in Ioo (0 : ℝ) 1, Ath r θ z) + (∫ r in Ioo (0 : ℝ) 1, Az r θ z))) =
        (∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Ar r θ z) +
        (∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Ath r θ z) +
        (∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Az r θ z) := by
      have hi_outer (G : ℝ → ℝ → ℝ → ℝ)
          (hG : ContinuousOn (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz)) :
          IntegrableOn (fun z => ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, G r θ z) (Ioo 0 Lz) ∧
          ∀ z ∈ Ioo (0 : ℝ) Lz, IntegrableOn (fun θ => ∫ r in Ioo (0 : ℝ) 1, G r θ z) (Ioo 0 (2 * Real.pi)) := by
        have hperm : Continuous (fun q : ℝ × ℝ × ℝ => (q.2.2, q.2.1, q.1)) :=
          (continuous_snd.comp continuous_snd).prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
        have hi_p : Integrable (fun q : ℝ × (ℝ × ℝ) => G q.2.2 q.2.1 q.1)
            ((volume.restrict (Ioo 0 Lz)).prod ((volume.restrict (Ioo 0 (2 * Real.pi))).prod (volume.restrict (Ioo 0 1)))) := by
          rw [Measure.prod_restrict, Measure.prod_restrict]
          exact ((hG.comp hperm.continuousOn fun q hq => ⟨hq.2.2, hq.2.1, hq.1⟩).integrableOn_compact
            (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
            (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
        have hi_z (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) Lz) :
            Integrable (fun u : ℝ × ℝ => G u.2 u.1 z) ((volume.restrict (Ioo 0 (2 * Real.pi))).prod (volume.restrict (Ioo 0 1))) := by
          rw [Measure.prod_restrict]
          have hsub : ContinuousOn (fun u : ℝ × ℝ => G u.2 u.1 z) (Icc 0 (2 * Real.pi) ×ˢ Icc 0 1) :=
            hG.comp (continuousOn_snd.prodMk (continuousOn_fst.prodMk continuousOn_const))
              fun u hu => ⟨hu.2, hu.1, Ioo_subset_Icc_self hz⟩
          exact (hsub.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        refine ⟨?_, fun z hz => (hi_z z hz).integral_prod_left⟩
        refine (hi_p.integral_prod_left).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        exact integral_prod _ (hi_z z hz)
      have hA1 := hi_outer Ar hAr_c
      have hA2 := hi_outer Ath hAth_c
      have hA3 := hi_outer Az hAz_c
      have hinner : ∀ z ∈ Ioo (0 : ℝ) Lz,
          (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ((∫ r in Ioo (0 : ℝ) 1, Ar r θ z) + (∫ r in Ioo (0 : ℝ) 1, Ath r θ z) + (∫ r in Ioo (0 : ℝ) 1, Az r θ z))) =
          (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Ar r θ z) +
          (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Ath r θ z) +
          (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Az r θ z) := fun z hz => by
        have h12 : IntegrableOn (fun θ => (∫ r in Ioo (0 : ℝ) 1, Ar r θ z) + (∫ r in Ioo (0 : ℝ) 1, Ath r θ z))
            (Ioo 0 (2 * Real.pi)) := (hA1.2 z hz).add (hA2.2 z hz)
        rw [integral_add h12 (hA3.2 z hz), integral_add (hA1.2 z hz) (hA2.2 z hz)]
      have h12_out : IntegrableOn (fun z => (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Ar r θ z) +
          (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, Ath r θ z)) (Ioo 0 Lz) := hA1.1.add hA2.1
      rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_add h12_out hA3.1, integral_add hA1.1 hA2.1]
    simp_rw [hadd_r]
    rw [hsplit3, hInt_Ar, hInt_Ath, hInt_Az]; ring
  -- Split `∫ D = ∫ p Δ φ + ∫ ⟨∇ p, ∇ φ⟩`
  have hi1 : Integrable (fun x => p x * lap3RScalar φ x) (pipeMeasure Lz) :=
    continuous_pipe_integrable (hp.continuousOn.mul hlap_c.continuousOn)
  have hi2 : Integrable (fun x => ∑ i : Fin 3, dp i x * partial3 i φ x) (pipeMeasure Lz) :=
    continuous_pipe_integrable (continuousOn_finset_sum _ fun i _ => (hdp_sm i).continuousOn.mul (hpi i).continuous.continuousOn)
  change ∫ x, (p x * lap3RScalar φ x + ∑ i : Fin 3, dp i x * partial3 i φ x) ∂pipeMeasure Lz = 0 at hD_zero
  rw [integral_add hi1 hi2] at hD_zero
  have h2_eq : (∫ x, ∑ i : Fin 3, dp i x * partial3 i φ x ∂pipeMeasure Lz) =
      ∫ x in PipeFund Lz, inner ℝ (grad3R p x) (grad3R φ x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [grad3R, WithLp.equiv_symm_apply, star_trivial, ← hdp_eq i x hx.1, mul_comm]
  rw [h2_eq] at hD_zero
  change (∫ x in PipeFund Lz, p x * lap3RScalar φ x) +
      (∫ x in PipeFund Lz, inner ℝ (grad3R p x) (grad3R φ x)) = 0 at hD_zero
  linarith [hD_zero]

/-- Submodule of gradients `∇ p` of smooth `Lz`-periodic scalars on `closedPipe` with zero axial mean `P₀ p = 0`. -/
def zeroAxialGradSubmodule (Lz : ℝ) : Submodule ℝ (PipeSlice Lz) where
  carrier := { g : PipeSlice Lz | ∃ p : Space3 → ℝ, ContDiffOn ℝ ∞ p closedPipe ∧
    (∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) ∧
    (∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p (mkSpace3 (x 0) (x 1) z) = 0) ∧
    ∀ᵐ x ∂pipeMeasure Lz, g x = grad3R p x }
  zero_mem' := by
    refine ⟨fun _ => 0, contDiffOn_const, fun _ _ => rfl, fun _ _ => by simp, ?_⟩
    filter_upwards [Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x hx
    rw [hx]; ext i; simp [grad3R, partial3]
  add_mem' := by
    rintro a b ⟨pa, hpa, hpera, hza, ha⟩ ⟨pb, hpb, hperb, hzb, hb⟩
    refine ⟨fun x => pa x + pb x, hpa.add hpb, fun x hx => by simp [hpera x hx, hperb x hx], fun x hx => ?_, ?_⟩
    · have hi (p : Space3 → ℝ) (hp : ContDiffOn ℝ ∞ p closedPipe) :
          IntegrableOn (fun z => p (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) := by
        have hc : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
          have he : (fun z => mkSpace3 (x 0) (x 1) z) =
              fun z => (x 0) • basis3 0 + (x 1) • basis3 1 + z • basis3 2 := by
            funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
          rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
        exact ((hp.continuousOn.comp hc.continuousOn fun z _ => by
          simpa [closedPipe, radSq3, mkSpace3] using open_sub_closed hx).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [integral_add (hi pa hpa) (hi pb hpb), hza x hx, hzb x hx, add_zero]
    · filter_upwards [Lp.coeFn_add a b, ha, hb, ae_restrict_mem (fund_measurable Lz)] with x hab ha' hb' hx
      rw [hab, Pi.add_apply, ha', hb']; ext i
      have hda := ((hpa.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
      have hdb := ((hpb.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
      change partial3 i pa x + partial3 i pb x = partial3 i (fun y => pa y + pb y) x
      unfold partial3; rw [fderiv_fun_add hda hdb]; rfl
  smul_mem' := by
    rintro c a ⟨pa, hpa, hpera, hza, ha⟩
    refine ⟨fun x => c * pa x, contDiffOn_const.mul hpa, fun x hx => by simp [hpera x hx],
      fun x hx => by rw [integral_const_mul, hza x hx, mul_zero], ?_⟩
    filter_upwards [Lp.coeFn_smul c a, ha, ae_restrict_mem (fund_measurable Lz)] with x hca ha' hx
    rw [hca, Pi.smul_apply, ha']; ext i
    have hda := ((hpa.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    change c * partial3 i pa x = partial3 i (fun y => c * pa y) x
    unfold partial3; rw [fderiv_const_mul hda]; rfl

/-- Topological closure of `zeroAxialGradSubmodule Lz` in `PipeSlice Lz`. -/
def closedZeroAxialGradSubmodule (Lz : ℝ) : Submodule ℝ (PipeSlice Lz) :=
  (zeroAxialGradSubmodule Lz).topologicalClosure

lemma grad3R_memLp_closed {Lz : ℝ} {p : Space3 → ℝ} (hp : ContDiffOn ℝ ∞ p closedPipe) :
    MemLp (grad3R p) 2 (pipeMeasure Lz) := by
  let gp : Space3 → Space3 := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    fderivWithin ℝ p closedPipe x (basis3 i)
  have hgp_c : ContinuousOn gp closedPipe := by
    have hc (i : Fin 3) : ContinuousOn (fun x => fderivWithin ℝ p closedPipe x (basis3 i)) closedPipe :=
      ((hp.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have he : gp = fun x => ∑ i : Fin 3, fderivWithin ℝ p closedPipe x (basis3 i) • basis3 i := by
      funext x; ext j; fin_cases j <;> simp [gp, basis3, Fin.sum_univ_three]
    rw [he]
    exact continuousOn_finset_sum _ fun i _ => (hc i).smul continuousOn_const
  have hmeas : AEStronglyMeasurable gp (pipeMeasure Lz) :=
    (hgp_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
  refine ((memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hgp_c.norm.pow 2))).ae_eq ?_
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  ext i; change fderivWithin ℝ p closedPipe x (basis3 i) = partial3 i p x
  unfold partial3
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]

/-- Any `A ∈ PipeSlice Lz` that is orthogonal to `closedZeroAxialGradSubmodule Lz` AND has zero axial mean
is orthogonal to `grad3R p` for EVERY smooth `Lz`-periodic `p` on `closedPipe` (even without `P₀ p = 0`). -/
theorem orth_grad3R_of_orth_zeroAxial {Lz : ℝ} (hL : 0 < Lz) {A : PipeSlice Lz}
    (hA_orth : ∀ g ∈ closedZeroAxialGradSubmodule Lz, inner ℝ A g = 0)
    (hA_zero : ∀ f : Space3 → Space3, ContinuousOn f closedPipe →
      (∀ x z : ℝ, ∀ y : Space3, y 0 = x → y 1 = z → f y = f (mkSpace3 x z 0)) →
      ∫ x in PipeFund Lz, inner ℝ (A x) (f x) = 0)
    {p : Space3 → ℝ} (hp : ContDiffOn ℝ ∞ p closedPipe) (hp_per : ∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) :
    ∫ x in PipeFund Lz, inner ℝ (A x) (grad3R p x) = 0 := by
  let p0 : Space3 → ℝ := fun x => Lz⁻¹ * ∫ z in Ioo (0 : ℝ) Lz, p (mkSpace3 (x 0) (x 1) z)
  let p1 : Space3 → ℝ := fun x => p x - p0 x
  -- Show `p0` is `ContDiffOn ℝ ∞` on `closedPipe` using `mean_closed_smooth` style (or `fluctuation_closed_smooth` lifted to `Space3`)
  let p_vec : ℝ → Space3 → Space3 := fun _ x => mkSpace3 (p x) 0 0
  have hp_vec_sm : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => p_vec q.1 q.2) (closedTube 1) := by
    have he : (fun q : ℝ × Space3 => p_vec q.1 q.2) = fun q => p q.2 • basis3 0 := by
      funext q; ext i; fin_cases i <;> simp [p_vec, mkSpace3, basis3]
    rw [he]
    exact (hp.comp contDiffOn_snd fun _ hq => hq.2).smul contDiffOn_const
  have hp_fl_sm := fluctuation_closed_smooth (T := 1) hL.le 0 hp_vec_sm
  have hp1_sm : ContDiffOn ℝ ∞ p1 closedPipe := by
    have hcomp : ContDiffOn ℝ ∞ (fun x : Space3 => fluctuation Lz 0 (1 / 2) (p_vec (1 / 2)) x 0) closedPipe :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hp_fl_sm).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨⟨by norm_num, by norm_num⟩, hx⟩
    refine hcomp.congr fun x hx => ?_
    simp only [fluctuation, nonZeroAxialR, axialMeanR, zero_mul, Real.exp_zero, one_smul, p_vec, p1, p0]
    have hproj0 : (∫ z in Ioo (0 : ℝ) Lz, mkSpace3 (p (mkSpace3 (x 0) (x 1) z)) 0 0) 0 =
        ∫ z in Ioo (0 : ℝ) Lz, p (mkSpace3 (x 0) (x 1) z) := by
      have hi : Integrable (fun z => mkSpace3 (p (mkSpace3 (x 0) (x 1) z)) 0 0) (volume.restrict (Ioo (0 : ℝ) Lz)) := by
        have hc : Continuous (fun z => mkSpace3 (p (mkSpace3 (x 0) (x 1) z)) 0 0) := by
          have hline : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
            have he : (fun z => mkSpace3 (x 0) (x 1) z) =
                fun z => (x 0) • basis3 0 + (x 1) • basis3 1 + z • basis3 2 := by
              funext z; ext c; fin_cases c <;> simp [mkSpace3, basis3]
            rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
          have hpc : Continuous (fun z => p (mkSpace3 (x 0) (x 1) z)) :=
            hp.continuousOn.comp_continuous hline fun z => by simpa [closedPipe, radSq3, mkSpace3] using hx
          have he2 : (fun z => mkSpace3 (p (mkSpace3 (x 0) (x 1) z)) 0 0) = fun z => p (mkSpace3 (x 0) (x 1) z) • basis3 0 := by
            funext z; ext c; fin_cases c <;> simp [mkSpace3, basis3]
          rw [he2]; exact hpc.smul continuous_const
        exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).integral_comp_comm hi).symm.trans (by simp [mkSpace3])
    change p x - Lz⁻¹ * ∫ z in Ioo (0 : ℝ) Lz, p (mkSpace3 (x 0) (x 1) z) =
      (mkSpace3 (p x) 0 0 - Lz⁻¹ • ∫ z in Ioo (0 : ℝ) Lz, mkSpace3 (p (mkSpace3 (x 0) (x 1) z)) 0 0) 0
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hproj0]
    simp [mkSpace3]
  have hp0_sm : ContDiffOn ℝ ∞ p0 closedPipe := by
    have he : p0 = fun x => p x - p1 x := funext fun x => by dsimp only [p1]; ring
    rw [he]; exact hp.sub hp1_sm
  have hp1_per : ∀ x ∈ PipeOpen, p1 (shiftZ Lz x) = p1 x := fun x hx => by
    have hp0_sh : p0 (shiftZ Lz x) = p0 x := by simp [p0, shiftZ, mkSpace3]
    dsimp only [p1]; rw [hp_per x hx, hp0_sh]
  have hp1_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p1 (mkSpace3 (x 0) (x 1) z) = 0 := fun x hx => by
    have hi : IntegrableOn (fun z => p (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) := by
      have hc : Continuous (fun z => mkSpace3 (x 0) (x 1) z) := by
        have he : (fun z => mkSpace3 (x 0) (x 1) z) =
            fun z => (x 0) • basis3 0 + (x 1) • basis3 1 + z • basis3 2 := by
          funext z; ext c; fin_cases c <;> simp [mkSpace3, basis3]
        rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
      exact ((hp.continuousOn.comp hc.continuousOn fun z _ => by
        simpa [closedPipe, radSq3, mkSpace3] using open_sub_closed hx).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have heq : ∀ z : ℝ, p1 (mkSpace3 (x 0) (x 1) z) = p (mkSpace3 (x 0) (x 1) z) - p0 x := fun z => by
      simp [p1, p0, mkSpace3]
    simp_rw [heq]
    rw [integral_sub hi (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
    dsimp only [p0]
    field_simp [hL.ne']; ring
  -- `grad3R p1 ∈ zeroAxialGradSubmodule Lz`
  have hg1_zero : ∫ x in PipeFund Lz, inner ℝ (A x) (grad3R p1 x) = 0 := by
    let g1 : PipeSlice Lz := (grad3R_memLp_closed hp1_sm).toLp (grad3R p1)
    have hg1_mem : g1 ∈ closedZeroAxialGradSubmodule Lz :=
      Submodule.le_topologicalClosure (zeroAxialGradSubmodule Lz)
        ⟨p1, hp1_sm, hp1_per, hp1_zero, (grad3R_memLp_closed hp1_sm).coeFn_toLp⟩
    have hor := hA_orth g1 hg1_mem
    rw [L2.inner_def] at hor
    rw [← hor]
    exact integral_congr_ae ((grad3R_memLp_closed hp1_sm).coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  -- `grad3R p0` is `z`-independent, so `A ⊥ grad3R p0` by `hA_zero`
  let gp0 : Space3 → Space3 := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    fderivWithin ℝ p0 closedPipe (mkSpace3 (x 0) (x 1) 0) (basis3 i)
  have hgp0_c : ContinuousOn gp0 closedPipe := by
    have hproj : Continuous (fun x : Space3 => mkSpace3 (x 0) (x 1) 0) := by
      have he : (fun x : Space3 => mkSpace3 (x 0) (x 1) 0) =
          fun x => (x 0) • basis3 0 + (x 1) • basis3 1 := by
        funext x; ext c; fin_cases c <;> simp [mkSpace3, basis3]
      rw [he]
      exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.smul continuous_const).add
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.smul continuous_const)
    have hc (i : Fin 3) : ContinuousOn (fun x => fderivWithin ℝ p0 closedPipe (mkSpace3 (x 0) (x 1) 0) (basis3 i)) closedPipe :=
      (((hp0_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).comp
        hproj.continuousOn fun x hx => by simpa [closedPipe, radSq3, mkSpace3] using hx
    have he : gp0 = fun x => ∑ i : Fin 3, fderivWithin ℝ p0 closedPipe (mkSpace3 (x 0) (x 1) 0) (basis3 i) • basis3 i := by
      funext x; ext j; fin_cases j <;> simp [gp0, basis3, Fin.sum_univ_three]
    rw [he]
    exact continuousOn_finset_sum _ fun i _ => (hc i).smul continuousOn_const
  have hgp0_indep : ∀ a b : ℝ, ∀ y : Space3, y 0 = a → y 1 = b → gp0 y = gp0 (mkSpace3 a b 0) := by
    intro a b y hy0 hy1; simp [gp0, mkSpace3, hy0, hy1]
  have hg0_zero : ∫ x in PipeFund Lz, inner ℝ (A x) (grad3R p0 x) = 0 := by
    have h1 := hA_zero gp0 hgp0_c hgp0_indep
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hgx : grad3R p0 x = gp0 x := by
      ext i
      change partial3 i p0 x = fderivWithin ℝ p0 closedPipe (mkSpace3 (x 0) (x 1) 0) (basis3 i)
      have hx0 : mkSpace3 (x 0) (x 1) 0 ∈ PipeOpen := by simpa [PipeOpen, radSq3, mkSpace3] using hx.1
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx0) open_sub_closed)]
      unfold partial3
      let v : Space3 := mkSpace3 0 0 (x 2)
      have hev : (fun y => p0 (y + v)) = p0 := funext fun y => by simp [p0, v, mkSpace3]
      have hfd := congrArg (fun g => fderiv ℝ g (mkSpace3 (x 0) (x 1) 0)) hev
      rw [fderiv_comp_add_right] at hfd
      have hsh : mkSpace3 (x 0) (x 1) 0 + v = x := by ext c; fin_cases c <;> simp [v, mkSpace3]
      rw [hsh] at hfd
      exact congrArg (fun L => L (basis3 i)) hfd
    rw [hgx]
  have hadd : ∀ᵐ x ∂pipeMeasure Lz, grad3R p x = grad3R p0 x + grad3R p1 x := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    ext i
    have hd0 := ((hp0_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    have hd1 := ((hp1_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    have hpe : p = fun y => p0 y + p1 y := funext fun y => by dsimp only [p1]; ring
    change partial3 i p x = partial3 i p0 x + partial3 i p1 x
    rw [hpe]; unfold partial3; rw [fderiv_fun_add hd0 hd1]; rfl
  have hi0 : Integrable (fun x => inner ℝ (A x) (grad3R p0 x)) (pipeMeasure Lz) :=
    (L2.integrable_inner (𝕜 := ℝ) A ((grad3R_memLp_closed hp0_sm).toLp (grad3R p0))).congr
      ((grad3R_memLp_closed hp0_sm).coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  have hi1 : Integrable (fun x => inner ℝ (A x) (grad3R p1 x)) (pipeMeasure Lz) :=
    (L2.integrable_inner (𝕜 := ℝ) A ((grad3R_memLp_closed hp1_sm).toLp (grad3R p1))).congr
      ((grad3R_memLp_closed hp1_sm).coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  have heq : (∫ x in PipeFund Lz, inner ℝ (A x) (grad3R p x)) =
      (∫ x in PipeFund Lz, inner ℝ (A x) (grad3R p0 x)) + (∫ x in PipeFund Lz, inner ℝ (A x) (grad3R p1 x)) := by
    change ∫ x, inner ℝ (A x) (grad3R p x) ∂pipeMeasure Lz =
      (∫ x, inner ℝ (A x) (grad3R p0 x) ∂pipeMeasure Lz) + (∫ x, inner ℝ (A x) (grad3R p1 x) ∂pipeMeasure Lz)
    rw [← integral_add hi0 hi1]
    exact integral_congr_ae (hadd.mono fun x hx => by dsimp only; rw [hx, inner_add_right])
  rw [heq, hg0_zero, hg1_zero, add_zero]

/-! ## 5. Lemma 4.2: Stokes Pressure Interpolation -/

set_option maxHeartbeats 1600000 in
/-- Direct proof of Lemma 4.2 (Stokes pressure interpolation) on a single time slice:
for smooth `Lz`-periodic `w` on `closedPipe` with `w = 0` on `∂D`, `div w = 0`, and `P₀ w = 0`,
the Stokes pressure `q` associated with `dq = proj_{closedZeroAxialGradSubmodule Lz} (Δ w)` satisfies
`‖q‖_{L²} ≤ (5 + 4 * Lz) * ‖∇ w‖_{L²}^{1/2} * ‖w‖_{H²}^{1/2}`,
and comes with a smooth zero-mean approximating sequence `p_m → q`, `∇ p_m → dq`. -/
theorem stokes_pressure_interpolation {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hw_per : IsAxialPeriodic Lz w)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    (hlap_m : MemLp (lap3R w) 2 (pipeMeasure Lz)) :
    let lap_E : PipeSlice Lz := hlap_m.toLp (lap3R w)
    let dq_E : PipeSlice Lz :=
      haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
        (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
      (closedZeroAxialGradSubmodule Lz).starProjection lap_E
    ∃ (q : Lp ℝ 2 (pipeMeasure Lz)) (p_seq : ℕ → Space3 → ℝ)
      (hp_m : ∀ m, MemLp (p_seq m) 2 (pipeMeasure Lz))
      (hgp_m : ∀ m, MemLp (grad3R (p_seq m)) 2 (pipeMeasure Lz)),
      (∀ m, ContDiffOn ℝ ∞ (p_seq m) closedPipe ∧
        (∀ x ∈ PipeOpen, p_seq m (shiftZ Lz x) = p_seq m x) ∧
        (∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p_seq m (mkSpace3 (x 0) (x 1) z) = 0)) ∧
      Tendsto (fun m => (hp_m m).toLp (p_seq m)) atTop (𝓝 q) ∧
      Tendsto (fun m => (hgp_m m).toLp (grad3R (p_seq m))) atTop (𝓝 dq_E) ∧
      ‖q‖ ≤ (5 + 4 * Lz) * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ) := by
  intro lap_E dq_E
  have : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  have hdq_mem : dq_E ∈ closedZeroAxialGradSubmodule Lz :=
    (closedZeroAxialGradSubmodule Lz).starProjection_apply_mem lap_E
  -- Extract approximating sequence `p_seq m` in `zeroAxialGradSubmodule Lz` with `grad3R (p_seq m) → dq_E`
  have hex_seq : ∀ m : ℕ, ∃ (p : Space3 → ℝ) (hp_sm : ContDiffOn ℝ ∞ p closedPipe),
      (∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) ∧
      (∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p (mkSpace3 (x 0) (x 1) z) = 0) ∧
      ‖(grad3R_memLp_closed (Lz := Lz) hp_sm).toLp (grad3R p) - dq_E‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    have hdq_cl : dq_E ∈ closure (zeroAxialGradSubmodule Lz : Set (PipeSlice Lz)) := hdq_mem
    rw [Metric.mem_closure_iff] at hdq_cl
    obtain ⟨g, hg_mem, hg_dist⟩ := hdq_cl (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨p, hp_sm, hp_per, hp_zero, hg_ae⟩ := hg_mem
    refine ⟨p, hp_sm, hp_per, hp_zero, ?_⟩
    have hge : (grad3R_memLp_closed hp_sm).toLp (grad3R p) = g := by
      apply Lp.ext
      filter_upwards [(grad3R_memLp_closed hp_sm).coeFn_toLp, hg_ae] with x h1 h2
      rw [h1, h2]
    rw [hge, ← dist_eq_norm, dist_comm]; exact hg_dist
  choose p_seq hp_sm hp_per hp_zero hp_dist using hex_seq
  have hp_m (m : ℕ) : MemLp (p_seq m) 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      (((hp_sm m).continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable ((hp_sm m).continuousOn.norm.pow 2))
  have hgp_m (m : ℕ) : MemLp (grad3R (p_seq m)) 2 (pipeMeasure Lz) := grad3R_memLp_closed (hp_sm m)
  have hgrad_tend : Tendsto (fun m => (hgp_m m).toLp (grad3R (p_seq m))) atTop (𝓝 dq_E) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm]
    refine (hp_dist m).trans_le (le_trans ?_ hN.le)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  -- By `pipe_axial_poincare_scalar`, `p_seq m` is Cauchy in `Lp ℝ 2 (pipeMeasure Lz)`
  have hp_cauchy : CauchySeq (fun m => (hp_m m).toLp (p_seq m)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hgc := hgrad_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hgc
    obtain ⟨N, hN⟩ := hgc (ε / Lz) (div_pos hε hL)
    refine ⟨N, fun m hm k hk => ?_⟩
    have hgd := hN m hm k hk
    rw [dist_eq_norm] at hgd ⊢
    have hsub_sm : ContDiffOn ℝ ∞ (fun x => p_seq m x - p_seq k x) closedPipe := (hp_sm m).sub (hp_sm k)
    have hsub_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, (p_seq m (mkSpace3 (x 0) (x 1) z) - p_seq k (mkSpace3 (x 0) (x 1) z)) = 0 := by
      intro x hx
      have hi (j : ℕ) : IntegrableOn (fun z => p_seq j (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) := by
        have hc : Continuous (fun z => mkSpace3 (x 0) (x 1) z) := by
          have he : (fun z => mkSpace3 (x 0) (x 1) z) =
              fun z => (x 0) • basis3 0 + (x 1) • basis3 1 + z • basis3 2 := by
            funext z; ext c; fin_cases c <;> simp [mkSpace3, basis3]
          rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
        exact (((hp_sm j).continuousOn.comp hc.continuousOn fun z _ => by
          simpa [closedPipe, radSq3, mkSpace3] using open_sub_closed hx).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [integral_sub (hi m) (hi k), hp_zero m x hx, hp_zero k x hx, sub_self]
    have hpoin := pipe_axial_poincare_scalar hL hsub_sm hsub_zero
    have hnorm_p : ‖(hp_m m).toLp (p_seq m) - (hp_m k).toLp (p_seq k)‖ ^ 2 =
        ∫ x in PipeFund Lz, (p_seq m x - p_seq k x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hp_m m).toLp _) ((hp_m k).toLp _), (hp_m m).coeFn_toLp, (hp_m k).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Real.inner_apply, sq]
    have hnorm_g : ‖(hgp_m m).toLp (grad3R (p_seq m)) - (hgp_m k).toLp (grad3R (p_seq k))‖ ^ 2 =
        ∫ x in PipeFund Lz, ‖grad3R (fun y => p_seq m y - p_seq k y) x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hgp_m m).toLp _) ((hgp_m k).toLp _), (hgp_m m).coeFn_toLp, (hgp_m k).coeFn_toLp,
        ae_restrict_mem (fund_measurable Lz)] with x h1 h2 h3 hx
      rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq]
      congr 2; ext i
      have hdm := (((hp_sm m).mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
      have hdk := (((hp_sm k).mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
      change partial3 i (p_seq m) x - partial3 i (p_seq k) x = partial3 i (fun y => p_seq m y - p_seq k y) x
      unfold partial3; rw [fderiv_fun_sub hdm hdk]; rfl
    have hle : ‖(hp_m m).toLp (p_seq m) - (hp_m k).toLp (p_seq k)‖ ≤
        Lz * ‖(hgp_m m).toLp (grad3R (p_seq m)) - (hgp_m k).toLp (grad3R (p_seq k))‖ := by
      apply le_of_sq_le_sq _ (mul_nonneg hL.le (norm_nonneg _))
      rw [hnorm_p, mul_pow, hnorm_g]; exact hpoin
    calc ‖(hp_m m).toLp (p_seq m) - (hp_m k).toLp (p_seq k)‖
        ≤ Lz * ‖(hgp_m m).toLp (grad3R (p_seq m)) - (hgp_m k).toLp (grad3R (p_seq k))‖ := hle
      _ < Lz * (ε / Lz) := mul_lt_mul_of_pos_left hgd hL
      _ = ε := mul_div_cancel₀ _ hL.ne'
  obtain ⟨q, hq_tend⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  have hq_mem : q ∈ zeroAxialScalarClosed Lz := by
    change q ∈ closure (zeroAxialScalarSubmodule Lz : Set (Lp ℝ 2 (pipeMeasure Lz)))
    exact mem_closure_of_tendsto hq_tend (Eventually.of_forall fun m =>
      ⟨p_seq m, hp_sm m, hp_zero m, (hp_m m).coeFn_toLp⟩)
  -- Bound `|∫ q Δ φ|` for every `IsSmoothNeumannPipe Lz φ`
  have hbd : ∀ φ : Space3 → ℝ, IsSmoothNeumannPipe Lz φ →
      |∫ x in PipeFund Lz, q x * lap3RScalar φ x| ≤
        ((5 + 4 * Lz) * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ)) *
          normL2Pipe Lz (lap3RScalar φ) := by
    intro φ hφ
    have hlapφ_m := lap3RScalar_memLp (Lz := Lz) hφ.1
    let lapφ_lp := hlapφ_m.toLp (lap3RScalar φ)
    have hgradφ_m : MemLp (grad3R φ) 2 (pipeMeasure Lz) := grad3R_memLp_closed hφ.1.contDiffOn
    let gradφ_lp : PipeSlice Lz := hgradφ_m.toLp (grad3R φ)
    -- `inner q lapφ_lp = -inner dq_E gradφ_lp = -inner lap_E gradφ_lp`
    have hpair_eq : ∫ x in PipeFund Lz, q x * lap3RScalar φ x =
        -(∫ x in PipeFund Lz, inner ℝ (lap3R w x) (grad3R φ x)) := by
      have h1 : inner ℝ q lapφ_lp = -(inner ℝ dq_E gradφ_lp) := by
        have ht1 : Tendsto (fun m => inner ℝ ((hp_m m).toLp (p_seq m)) lapφ_lp) atTop (𝓝 (inner ℝ q lapφ_lp)) :=
          (hq_tend.inner tendsto_const_nhds)
        have ht2 : Tendsto (fun m => -(inner ℝ ((hgp_m m).toLp (grad3R (p_seq m))) gradφ_lp)) atTop (𝓝 (-(inner ℝ dq_E gradφ_lp))) :=
          (hgrad_tend.inner tendsto_const_nhds).neg
        have heq_m : ∀ m, inner ℝ ((hp_m m).toLp (p_seq m)) lapφ_lp =
            -(inner ℝ ((hgp_m m).toLp (grad3R (p_seq m))) gradφ_lp) := fun m => by
          rw [L2.inner_def, L2.inner_def]
          have hl : (∫ x, inner ℝ (((hp_m m).toLp (p_seq m)) x) (lapφ_lp x) ∂pipeMeasure Lz) =
              ∫ x in PipeFund Lz, p_seq m x * lap3RScalar φ x :=
            integral_congr_ae (by
              filter_upwards [(hp_m m).coeFn_toLp, hlapφ_m.coeFn_toLp] with x a b
              rw [a, b, Real.inner_apply, mul_comm])
          have hr : (∫ x, inner ℝ (((hgp_m m).toLp (grad3R (p_seq m))) x) (gradφ_lp x) ∂pipeMeasure Lz) =
              ∫ x in PipeFund Lz, inner ℝ (grad3R (p_seq m) x) (grad3R φ x) :=
            integral_congr_ae (by
              filter_upwards [(hgp_m m).coeFn_toLp, hgradφ_m.coeFn_toLp] with x a b
              rw [a, b])
          rw [hl, hr]
          exact pipe_neumann_green_closed hL (hp_sm m) (hp_per m) hφ
        exact tendsto_nhds_unique ht1 (ht2.congr fun m => (heq_m m).symm)
      have h2 : inner ℝ dq_E gradφ_lp = inner ℝ lap_E gradφ_lp := by
        have hgφ_mem : gradφ_lp ∈ closedZeroAxialGradSubmodule Lz :=
          Submodule.le_topologicalClosure (zeroAxialGradSubmodule Lz)
            ⟨φ, hφ.1.contDiffOn, fun x _ => hφ.2.1 x, hφ.2.2.2, hgradφ_m.coeFn_toLp⟩
        have hor := Submodule.starProjection_inner_eq_zero lap_E gradφ_lp hgφ_mem
        rw [inner_sub_left] at hor
        change inner ℝ lap_E gradφ_lp - inner ℝ dq_E gradφ_lp = 0 at hor
        linarith
      have h3 : inner ℝ q lapφ_lp = ∫ x in PipeFund Lz, q x * lap3RScalar φ x := by
        rw [L2.inner_def]
        exact integral_congr_ae (hlapφ_m.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx, Real.inner_apply, mul_comm])
      have h4 : inner ℝ lap_E gradφ_lp = ∫ x in PipeFund Lz, inner ℝ (lap3R w x) (grad3R φ x) := by
        rw [L2.inner_def]
        exact integral_congr_ae (by filter_upwards [hlap_m.coeFn_toLp, hgradφ_m.coeFn_toLp] with x a b; rw [a, b])
      rw [← h3, h1, h2, h4]
    rw [hpair_eq, pipe_lap_grad_ibp hL hw hw_per hφ.1 hφ.2.1]
    -- Apply triangle inequality + Cauchy-Schwarz + `pipe_radial_trace_le` + `pipe_neumann_bochner`
    set I_int := ∫ x in PipeFund Lz, ∑ i : Fin 3, ∑ j : Fin 3,
      partial3 i (fun y => w y j) x * partial3 i (partial3 j φ) x
    set I_bd := ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
      ∑ j : Fin 3, (Real.cos θ * fderivWithin ℝ (fun y => w y j) closedPipe (cylPt 1 θ z) (basis3 0) +
        Real.sin θ * fderivWithin ℝ (fun y => w y j) closedPipe (cylPt 1 θ z) (basis3 1)) *
        partial3 j φ (cylPt 1 θ z)
    have hboch := pipe_neumann_bochner hL hφ
    have hlap_norm : normL2Pipe Lz (lap3RScalar φ) = Real.sqrt (∫ x in PipeFund Lz, lap3RScalar φ x ^ 2) := by
      have hnn : 0 ≤ normL2Pipe Lz (lap3RScalar φ) := ENNReal.toReal_nonneg
      rw [← Real.sqrt_sq hnn, normL2Pipe_sq_eq_integral hlapφ_m]
      congr 1; apply integral_congr_ae; filter_upwards with x; simp [Real.norm_eq_abs, sq_abs]
    have hlap_nn : 0 ≤ normL2Pipe Lz (lap3RScalar φ) := ENNReal.toReal_nonneg
    have hG_nn : 0 ≤ normGradL2Pipe Lz w := Real.sqrt_nonneg _
    have hH2_nn : 0 ≤ normH2Pipe Lz w := Real.sqrt_nonneg _
    have hG_le_H2 : normGradL2Pipe Lz w ≤ normH2Pipe Lz w := by
      have h1 : normGradL2Pipe Lz w ≤ normH1Pipe Lz w := by
        unfold normH1Pipe; apply Real.le_sqrt_of_sq_le; linarith [sq_nonneg (normL2Pipe Lz w)]
      exact h1.trans (normH1Pipe_le_normH2Pipe w)
    -- Bound 1: `|I_int| ≤ normGradL2Pipe Lz w * normL2Pipe Lz (lap3RScalar φ)`
    have hdw_eq_weak (i : Fin 3) : weakDerivPipe Lz i w =ᵐ[pipeMeasure Lz] partial3 i w := by
      let g : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 i)
      have hg_c : ContinuousOn g closedPipe :=
        ((hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have hge : ∀ x ∈ PipeOpen, partial3 i w x = g x := fun x hx => by
        unfold g partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have h0 := real_vector_classical hL hw.continuousOn ((hw.mono open_sub_closed).differentiableOn (by simp))
        hg_c hge (fun x _ => hw_per x)
      filter_upwards [real_weakDerivPipe_eq_ae hL h0, ae_restrict_mem (fund_measurable Lz)] with x hx1 hx2
      rw [hx1, hge x hx2.1]
    have hgrad_sq_eq : normGradL2Pipe Lz w ^ 2 =
        ∫ x in PipeFund Lz, ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (fun y => w y j) x ^ 2 := by
      unfold normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hterm (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i w) ^ 2 =
          ∫ x in PipeFund Lz, ∑ j : Fin 3, partial3 i (fun y => w y j) x ^ 2 := by
        rw [normL2Pipe_congr_ae (hdw_eq_weak i)]
        let g : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 i)
        have hg_c : ContinuousOn g closedPipe :=
          ((hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have hgm : MemLp (partial3 i w) 2 (pipeMeasure Lz) := by
          refine ((memLp_two_iff_integrable_sq_norm
            ((hg_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
            (continuous_pipe_integrable (hg_c.norm.pow 2))).ae_eq ?_
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          unfold g partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
        rw [normL2Pipe_sq_eq_integral hgm]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Real.norm_eq_abs, sq_abs]
        have hcomp : partial3 i (fun y => w y j) x = partial3 i w x j := by
          unfold partial3
          have hd := ((hw.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
          have hc := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt
          exact congrArg (fun L => L (basis3 i)) hc.fderiv
        rw [hcomp]
      simp_rw [hterm]
      rw [← integral_finset_sum]
      intro i _
      let g : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 i)
      have hg_c : ContinuousOn g closedPipe :=
        ((hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      refine (continuous_pipe_integrable (hg_c.norm.pow 2)).congr ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hge : g x = partial3 i w x := by
        unfold g partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
      dsimp only [Pi.pow_apply]; rw [hge, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Real.norm_eq_abs, sq_abs]
      have hcomp : partial3 i (fun y => w y j) x = partial3 i w x j := by
        unfold partial3
        have hd := ((hw.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
        have hc := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt
        exact congrArg (fun L => L (basis3 i)) hc.fderiv
      rw [hcomp]
    have hI_int_bd : |I_int| ≤ normGradL2Pipe Lz w * normL2Pipe Lz (lap3RScalar φ) := by
      -- Represent as inner product in `Lp (PiLp 2 (fun _ : Fin 3 => Space3)) 2 (pipeMeasure Lz)`
      let dwA : Space3 → PiLp 2 (fun _ : Fin 3 => Space3) := fun x =>
        WithLp.toLp 2 fun i => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j =>
          fderivWithin ℝ (fun y => w y j) closedPipe x (basis3 i)
      let d2φA : Space3 → PiLp 2 (fun _ : Fin 3 => Space3) := fun x =>
        WithLp.toLp 2 fun i => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j =>
          partial3 i (partial3 j φ) x
      have hdwA_c : ContinuousOn dwA closedPipe := by
        refine (WithLp.linearEquiv 2 ℝ (Fin 3 → Space3)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn ?_
        rw [continuousOn_pi]; intro i
        have hc (j : Fin 3) : ContinuousOn (fun x => fderivWithin ℝ (fun y => w y j) closedPipe x (basis3 i)) closedPipe :=
          ((((PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw).fderivWithin
            closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have he : (fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j => fderivWithin ℝ (fun y => w y j) closedPipe x (basis3 i)) =
            fun x => ∑ j : Fin 3, fderivWithin ℝ (fun y => w y j) closedPipe x (basis3 i) • basis3 j := by
          funext x; ext k; fin_cases k <;> simp [basis3, Fin.sum_univ_three]
        rw [he]; exact continuousOn_finset_sum _ fun j _ => (hc j).smul continuousOn_const
      have hd2φA_c : Continuous d2φA := by
        refine (WithLp.linearEquiv 2 ℝ (Fin 3 → Space3)).symm.toContinuousLinearEquiv.continuous.comp ?_
        rw [continuous_pi_iff]; intro i
        have hc (j : Fin 3) : Continuous (fun x => partial3 i (partial3 j φ) x) :=
          ((((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
        have he : (fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j => partial3 i (partial3 j φ) x) =
            fun x => ∑ j : Fin 3, partial3 i (partial3 j φ) x • basis3 j := by
          funext x; ext k; fin_cases k <;> simp [basis3, Fin.sum_univ_three]
        rw [he]; exact continuous_finset_sum _ fun j _ => (hc j).smul continuous_const
      have hdwA_m : MemLp dwA 2 (pipeMeasure Lz) :=
        (memLp_two_iff_integrable_sq_norm ((hdwA_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
          (continuous_pipe_integrable (hdwA_c.norm.pow 2))
      have hd2φA_m : MemLp d2φA 2 (pipeMeasure Lz) :=
        (memLp_two_iff_integrable_sq_norm hd2φA_c.aestronglyMeasurable).mpr
          (continuous_pipe_integrable (hd2φA_c.norm.pow 2).continuousOn)
      have hcs := abs_real_inner_le_norm (hdwA_m.toLp dwA) (hd2φA_m.toLp d2φA)
      have hl_eq : inner ℝ (hdwA_m.toLp dwA) (hd2φA_m.toLp d2φA) = I_int := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hdwA_m.coeFn_toLp, hd2φA_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
        rw [a, b, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [dwA, d2φA, WithLp.equiv_symm_apply, star_trivial, mul_comm]
        congr 1
        unfold partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
      have hn1_eq : ‖hdwA_m.toLp dwA‖ = normGradL2Pipe Lz w := by
        apply le_antisymm <;> refine le_of_sq_le_sq ?_ (by positivity)
        · rw [← real_inner_self_eq_norm_sq, L2.inner_def, hgrad_sq_eq]
          refine le_of_eq (integral_congr_ae ?_)
          filter_upwards [hdwA_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a hx
          rw [a, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [dwA, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]
          unfold partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
        · rw [← real_inner_self_eq_norm_sq, L2.inner_def, hgrad_sq_eq]
          refine le_of_eq (integral_congr_ae ?_).symm
          filter_upwards [hdwA_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a hx
          rw [a, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [dwA, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]
          unfold partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
      have hn2_le : ‖hd2φA_m.toLp d2φA‖ ≤ normL2Pipe Lz (lap3RScalar φ) := by
        rw [hlap_norm]
        refine Real.le_sqrt_of_sq_le ?_ |>.trans_eq (by rfl)
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (∫ x, inner ℝ ((hd2φA_m.toLp d2φA) x) ((hd2φA_m.toLp d2φA) x) ∂pipeMeasure Lz) =
            ∫ x in PipeFund Lz, ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hd2φA_m.coeFn_toLp] with x a
          rw [a, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [d2φA, Real.norm_eq_abs, sq_abs]
        rw [heq]; exact hboch.1
      rw [hl_eq, hn1_eq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hn2_le hG_nn)
    -- Bound 2: `|I_bd| ≤ 4 * (1 + Lz) * normGradL2Pipe Lz w ^ (1/2) * normH2Pipe Lz w ^ (1/2) * normL2Pipe Lz (lap3RScalar φ)`
    have hI_bd_le : |I_bd| ≤ 4 * (1 + Lz) * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ) *
        normL2Pipe Lz (lap3RScalar φ) := by
      let d0w : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 0)
      let d1w : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 1)
      have hd0w_sm : ContDiffOn ℝ ∞ d0w closedPipe :=
        (hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hd1w_sm : ContDiffOn ℝ ∞ d1w closedPipe :=
        (hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hd0w_coord (j : Fin 3) (x : Space3) (hx : x ∈ closedPipe) :
          fderivWithin ℝ (fun y => w y j) closedPipe x (basis3 0) = d0w x j := by
        have hc := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt x
          (hw.differentiableOn (by simp) x hx).hasFDerivWithinAt).fderivWithin (closedPipe_unique x hx)
        exact congrArg (fun L => L (basis3 0)) hc
      have hd1w_coord (j : Fin 3) (x : Space3) (hx : x ∈ closedPipe) :
          fderivWithin ℝ (fun y => w y j) closedPipe x (basis3 1) = d1w x j := by
        have hc := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt x
          (hw.differentiableOn (by simp) x hx).hasFDerivWithinAt).fderivWithin (closedPipe_unique x hx)
        exact congrArg (fun L => L (basis3 1)) hc
      let μ_wall : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0 : ℝ) Lz)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))
      let bw : ℝ × ℝ → Space3 := fun q => Real.cos q.2 • d0w (cylPt 1 q.2 q.1) + Real.sin q.2 • d1w (cylPt 1 q.2 q.1)
      let bφ : ℝ × ℝ → Space3 := fun q => grad3R φ (cylPt 1 q.2 q.1)
      have hcyl1_c : Continuous (fun q : ℝ × ℝ => cylPt 1 q.2 q.1) := by
        have he : (fun q : ℝ × ℝ => cylPt 1 q.2 q.1) =
            fun q => (Real.cos q.2) • basis3 0 + (Real.sin q.2) • basis3 1 + q.1 • basis3 2 := by
          funext q; ext c; fin_cases c <;> simp [cylPt, mkSpace3, basis3]
        rw [he]; fun_prop
      have hcyl1_cl (q : ℝ × ℝ) : cylPt 1 q.2 q.1 ∈ closedPipe := by
        change (1 * Real.cos q.2) ^ 2 + (1 * Real.sin q.2) ^ 2 ≤ 1
        simp [Real.cos_sq_add_sin_sq]
      have hbw_c : Continuous bw :=
        ((Real.continuous_cos.comp continuous_snd).smul (hd0w_sm.continuousOn.comp_continuous hcyl1_c hcyl1_cl)).add
          ((Real.continuous_sin.comp continuous_snd).smul (hd1w_sm.continuousOn.comp_continuous hcyl1_c hcyl1_cl))
      have hbφ_c : Continuous bφ := by
        have hgp : Continuous (grad3R φ) := by
          have he : grad3R φ = fun x => ∑ i : Fin 3, partial3 i φ x • basis3 i := by
            funext x; ext j; fin_cases j <;> simp [grad3R, basis3, Fin.sum_univ_three]
          rw [he]; exact continuous_finset_sum _ fun i _ => ((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.smul continuous_const
        exact hgp.comp hcyl1_c
      have hwall_mem {f : ℝ × ℝ → Space3} (hf : Continuous f) : MemLp f 2 μ_wall := by
        refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr ?_
        unfold μ_wall; rw [Measure.prod_restrict]
        exact ((hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      have hbw_m := hwall_mem hbw_c
      have hbφ_m := hwall_mem hbφ_c
      have hcs_wall := abs_real_inner_le_norm (hbw_m.toLp bw) (hbφ_m.toLp bφ)
      have hI_bd_eq : inner ℝ (hbw_m.toLp bw) (hbφ_m.toLp bφ) = I_bd := by
        rw [L2.inner_def]
        have hi : Integrable (fun q => inner ℝ (bw q) (bφ q)) μ_wall :=
          (L2.integrable_inner (𝕜 := ℝ) (hbw_m.toLp bw) (hbφ_m.toLp bφ)).congr
            (by filter_upwards [hbw_m.coeFn_toLp, hbφ_m.coeFn_toLp] with q a b; rw [a, b])
        have heq1 : (∫ q, inner ℝ ((hbw_m.toLp bw) q) ((hbφ_m.toLp bφ) q) ∂μ_wall) =
            ∫ q, inner ℝ (bw q) (bφ q) ∂μ_wall :=
          integral_congr_ae (by filter_upwards [hbw_m.coeFn_toLp, hbφ_m.coeFn_toLp] with q a b; rw [a, b])
        rw [heq1, integral_prod _ hi]
        refine setIntegral_congr_fun measurableSet_Ioo fun z _ => setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcl := hcyl1_cl (z, θ)
        rw [hd0w_coord j _ hcl, hd1w_coord j _ hcl]
        simp only [bw, bφ, grad3R, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply, star_trivial]
        ring
      rw [hI_bd_eq] at hcs_wall
      -- Bound `‖hbw_m.toLp bw‖ ≤ 2 * normGradL2Pipe Lz w ^ (1/2) * normH2Pipe Lz w ^ (1/2)`
      have htr0 := pipe_radial_trace_le hL hd0w_sm
      have htr1 := pipe_radial_trace_le hL hd1w_sm
      have hbw_norm_sq : ‖hbw_m.toLp bw‖ ^ 2 ≤
          (∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ‖d0w (cylPt 1 θ z)‖ ^ 2) +
          (∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ‖d1w (cylPt 1 θ z)‖ ^ 2) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hi_bw : Integrable (fun q => ‖bw q‖ ^ 2) μ_wall := (memLp_two_iff_integrable_sq_norm hbw_c.aestronglyMeasurable).mp hbw_m
        have hi_d0 : Integrable (fun q : ℝ × ℝ => ‖d0w (cylPt 1 q.2 q.1)‖ ^ 2) μ_wall :=
          (memLp_two_iff_integrable_sq_norm (hd0w_sm.continuousOn.comp_continuous hcyl1_c hcyl1_cl).aestronglyMeasurable).mp
            (hwall_mem (hd0w_sm.continuousOn.comp_continuous hcyl1_c hcyl1_cl))
        have hi_d1 : Integrable (fun q : ℝ × ℝ => ‖d1w (cylPt 1 q.2 q.1)‖ ^ 2) μ_wall :=
          (memLp_two_iff_integrable_sq_norm (hd1w_sm.continuousOn.comp_continuous hcyl1_c hcyl1_cl).aestronglyMeasurable).mp
            (hwall_mem (hd1w_sm.continuousOn.comp_continuous hcyl1_c hcyl1_cl))
        have h1 : (∫ q, inner ℝ ((hbw_m.toLp bw) q) ((hbw_m.toLp bw) q) ∂μ_wall) = ∫ q, ‖bw q‖ ^ 2 ∂μ_wall :=
          integral_congr_ae (hbw_m.coeFn_toLp.mono fun q hq => by dsimp only; rw [hq, real_inner_self_eq_norm_sq])
        rw [h1]
        have hpt : ∀ q : ℝ × ℝ, ‖bw q‖ ^ 2 ≤ ‖d0w (cylPt 1 q.2 q.1)‖ ^ 2 + ‖d1w (cylPt 1 q.2 q.1)‖ ^ 2 := fun q => by
          dsimp only [bw]
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
          have hcs := Real.cos_sq_add_sin_sq q.2
          have h0 : 0 ≤ (Real.sin q.2 * d0w (cylPt 1 q.2 q.1) j - Real.cos q.2 * d1w (cylPt 1 q.2 q.1) j) ^ 2 := sq_nonneg _
          nlinarith [hcs, h0]
        calc (∫ q, ‖bw q‖ ^ 2 ∂μ_wall)
            ≤ ∫ q, (‖d0w (cylPt 1 q.2 q.1)‖ ^ 2 + ‖d1w (cylPt 1 q.2 q.1)‖ ^ 2) ∂μ_wall :=
              integral_mono hi_bw (hi_d0.add hi_d1) hpt
          _ = (∫ q, ‖d0w (cylPt 1 q.2 q.1)‖ ^ 2 ∂μ_wall) + (∫ q, ‖d1w (cylPt 1 q.2 q.1)‖ ^ 2 ∂μ_wall) :=
              integral_add hi_d0 hi_d1
          _ = _ := by rw [integral_prod _ hi_d0, integral_prod _ hi_d1]
      -- Compare `‖d0w‖², ‖d1w‖²` with `normGradL2Pipe Lz w ^ 2` and `‖∂_i d_j w‖²` with `normHessL2Pipe Lz w ^ 2`
      have hd_l2_le (k : Fin 3) : (∫ x in PipeFund Lz, ‖fderivWithin ℝ w closedPipe x (basis3 k)‖ ^ 2) ≤
          normGradL2Pipe Lz w ^ 2 := by
        have hwk := hdw_eq_weak k
        let g : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 k)
        have hg_c : ContinuousOn g closedPipe :=
          ((hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have hgm : MemLp g 2 (pipeMeasure Lz) :=
          (memLp_two_iff_integrable_sq_norm ((hg_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
            (continuous_pipe_integrable (hg_c.norm.pow 2))
        have hge : weakDerivPipe Lz k w =ᵐ[pipeMeasure Lz] g := by
          filter_upwards [hwk, ae_restrict_mem (fund_measurable Lz)] with x hx1 hx2
          rw [hx1]; unfold g partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx2.1) open_sub_closed)]
        change (∫ x, ‖g x‖ ^ 2 ∂pipeMeasure Lz) ≤ normGradL2Pipe Lz w ^ 2
        rw [← normL2Pipe_sq_eq_integral hgm, ← normL2Pipe_congr_ae hge]
        unfold normGradL2Pipe
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i w) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have hd2_l2_le (k : Fin 3) :
          (∫ x in PipeFund Lz, ‖partial3 0 (fun y => fderivWithin ℝ w closedPipe y (basis3 k)) x‖ ^ 2 +
            ‖partial3 1 (fun y => fderivWithin ℝ w closedPipe y (basis3 k)) x‖ ^ 2) ≤ normHessL2Pipe Lz w ^ 2 := by
        let gk : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 k)
        have hgk_sm : ContDiffOn ℝ ∞ gk closedPipe :=
          (hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
        have hgk_ae : weakDerivPipe Lz k w =ᵐ[pipeMeasure Lz] gk := by
          filter_upwards [hdw_eq_weak k, ae_restrict_mem (fund_measurable Lz)] with x hx1 hx2
          rw [hx1]; unfold gk partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx2.1) open_sub_closed)]
        have hgk_per : ∀ x ∈ PipeOpen, gk (shiftZ Lz x) = gk x := fun x hx => by
          have h1 : gk x = partial3 k w x := by
            unfold gk partial3
            rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
          have h2 : gk (shiftZ Lz x) = partial3 k w (shiftZ Lz x) := by
            unfold gk partial3
            rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (show shiftZ Lz x ∈ PipeOpen from hx)) open_sub_closed)]
          rw [h1, h2, partial3_periodic hw_per k]
        have hterm (j : Fin 3) : (∫ x in PipeFund Lz, ‖partial3 j gk x‖ ^ 2) =
            normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz k w)) ^ 2 := by
          let djk : Space3 → Space3 := fun x => fderivWithin ℝ gk closedPipe x (basis3 j)
          have hdjk_sm : ContDiffOn ℝ ∞ djk closedPipe :=
            (hgk_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
          have hdjk_eq : ∀ x ∈ PipeOpen, partial3 j gk x = djk x := fun x hx => by
            unfold djk partial3
            rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
          have hcl0 := real_vector_classical hL hgk_sm.continuousOn
            ((hgk_sm.mono open_sub_closed).differentiableOn (by simp)) hdjk_sm.continuousOn hdjk_eq hgk_per
          have hcl : HasWeakDerivPipe Lz j (weakDerivPipe Lz k w) djk :=
            ⟨hcl0.1.ae_eq hgk_ae.symm, hcl0.2.1, fun ψ hψ => by
              calc (∫ x in PipeFund Lz, partial3 j ψ x • weakDerivPipe Lz k w x)
                  = ∫ x in PipeFund Lz, partial3 j ψ x • gk x :=
                    integral_congr_ae (hgk_ae.mono fun x hx => by dsimp only; rw [hx])
                _ = -∫ x in PipeFund Lz, ψ x • djk x := hcl0.2.2 ψ hψ⟩
          rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl), normL2Pipe_sq_eq_integral hcl0.2.1]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          rw [hdjk_eq x hx.1]
        have hi0 : Integrable (fun x => ‖partial3 0 gk x‖ ^ 2) (pipeMeasure Lz) := by
          have hsm : ContinuousOn (fun x => fderivWithin ℝ gk closedPipe x (basis3 0)) closedPipe :=
            ((hgk_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
          refine (continuous_pipe_integrable (hsm.norm.pow 2)).congr ?_
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          dsimp only [Pi.pow_apply]; congr 2; unfold partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
        have hi1 : Integrable (fun x => ‖partial3 1 gk x‖ ^ 2) (pipeMeasure Lz) := by
          have hsm : ContinuousOn (fun x => fderivWithin ℝ gk closedPipe x (basis3 1)) closedPipe :=
            ((hgk_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
          refine (continuous_pipe_integrable (hsm.norm.pow 2)).congr ?_
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          dsimp only [Pi.pow_apply]; congr 2; unfold partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
        change (∫ x, ‖partial3 0 gk x‖ ^ 2 + ‖partial3 1 gk x‖ ^ 2 ∂pipeMeasure Lz) ≤ normHessL2Pipe Lz w ^ 2
        rw [integral_add hi0 hi1]
        change (∫ x in PipeFund Lz, ‖partial3 0 gk x‖ ^ 2) + (∫ x in PipeFund Lz, ‖partial3 1 gk x‖ ^ 2) ≤ normHessL2Pipe Lz w ^ 2
        rw [hterm 0, hterm 1]
        unfold normHessL2Pipe
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hsum_k : normL2Pipe Lz (weakDerivPipe Lz 0 (weakDerivPipe Lz k w)) ^ 2 +
            normL2Pipe Lz (weakDerivPipe Lz 1 (weakDerivPipe Lz k w)) ^ 2 ≤
            ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz k w)) ^ 2 := by
          rw [Fin.sum_univ_three]; linarith [sq_nonneg (normL2Pipe Lz (weakDerivPipe Lz 2 (weakDerivPipe Lz k w)))]
        have hswap : (∑ i : Fin 3, ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j w)) ^ 2) =
            ∑ j : Fin 3, ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j w)) ^ 2 := Finset.sum_comm
        rw [hswap]
        exact hsum_k.trans (Finset.single_le_sum (f := fun j => ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j w)) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k))
      have hHess_le_H2 : normHessL2Pipe Lz w ≤ normH2Pipe Lz w := by
        unfold normH2Pipe; apply Real.le_sqrt_of_sq_le; linarith [sq_nonneg (normH1Pipe Lz w)]
      have hbw_le : ‖hbw_m.toLp bw‖ ≤ 2 * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ) := by
        have h0_sum : (∫ x in PipeFund Lz, ‖d0w x‖ ^ 2) + (∫ x in PipeFund Lz, ‖d1w x‖ ^ 2) ≤ normGradL2Pipe Lz w ^ 2 := by
          -- Directly from `hgrad_sq_eq`: `‖d0w‖² + ‖d1w‖² ≤ ∑_i ‖∂_i w‖²`!
          have h0 := hd_l2_le 0; have h1 := hd_l2_le 1
          -- Actually use `‖d0w‖² + ‖d1w‖² ≤ ‖∇ w‖²` directly!
          have heq (k : Fin 3) : (∫ x in PipeFund Lz, ‖fderivWithin ℝ w closedPipe x (basis3 k)‖ ^ 2) =
              normL2Pipe Lz (weakDerivPipe Lz k w) ^ 2 := by
            let g : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 k)
            have hg_c : ContinuousOn g closedPipe :=
              ((hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
            have hgm : MemLp g 2 (pipeMeasure Lz) :=
              (memLp_two_iff_integrable_sq_norm ((hg_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
                (continuous_pipe_integrable (hg_c.norm.pow 2))
            have hge : weakDerivPipe Lz k w =ᵐ[pipeMeasure Lz] g := by
              filter_upwards [hdw_eq_weak k, ae_restrict_mem (fund_measurable Lz)] with x hx1 hx2
              rw [hx1]; unfold g partial3
              rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx2.1) open_sub_closed)]
            change (∫ x, ‖g x‖ ^ 2 ∂pipeMeasure Lz) = normL2Pipe Lz (weakDerivPipe Lz k w) ^ 2
            rw [← normL2Pipe_sq_eq_integral hgm, normL2Pipe_congr_ae hge]
          rw [heq 0, heq 1]
          unfold normGradL2Pipe
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_three]
          linarith [sq_nonneg (normL2Pipe Lz (weakDerivPipe Lz 2 w))]
        have htr_tot : ‖hbw_m.toLp bw‖ ^ 2 ≤ 4 * normGradL2Pipe Lz w * normH2Pipe Lz w := by
          have hr0 : Real.sqrt (∫ x in PipeFund Lz, ‖d0w x‖ ^ 2) ≤ normGradL2Pipe Lz w :=
            (Real.sqrt_le_sqrt (hd_l2_le 0)).trans_eq (Real.sqrt_sq hG_nn)
          have hr1 : Real.sqrt (∫ x in PipeFund Lz, ‖d1w x‖ ^ 2) ≤ normGradL2Pipe Lz w :=
            (Real.sqrt_le_sqrt (hd_l2_le 1)).trans_eq (Real.sqrt_sq hG_nn)
          have hh0 : Real.sqrt (∫ x in PipeFund Lz, ‖partial3 0 d0w x‖ ^ 2 + ‖partial3 1 d0w x‖ ^ 2) ≤ normH2Pipe Lz w :=
            ((Real.sqrt_le_sqrt (hd2_l2_le 0)).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))).trans hHess_le_H2
          have hh1 : Real.sqrt (∫ x in PipeFund Lz, ‖partial3 0 d1w x‖ ^ 2 + ‖partial3 1 d1w x‖ ^ 2) ≤ normH2Pipe Lz w :=
            ((Real.sqrt_le_sqrt (hd2_l2_le 1)).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))).trans hHess_le_H2
          -- Note `2*(a² + b²) + 2*a*h0 + 2*b*h1` with `a²+b² ≤ G²`, `h0, h1 ≤ H2`:
          -- Wait: `2*(a+b)*H2` could be `2*√2*G*H2`! And `2*G² + 2*√2*G*H2 ≤ 2*G*H2 + 2*√2*G*H2 ≤ 6*G*H2` -> wait, `√6 < 2.5`!
          -- Even simpler: `a ≤ G`, `b ≤ G`, `h0, h1 ≤ H2` gives `2 G² + 4 G H2 ≤ 6 G H2`? No, `2 G² + 4 G H2 ≤ 6 G H2`, `√6 ≤ 3`!
          -- Better: check `(a + b)² ≤ 2(a² + b²) ≤ 2 G²`, so `a + b ≤ √2 G`? Even simpler: `2 G² + 2 G H2 + 2 G H2 ≤ 6 G H2 ≤ 9 G H2` -> factor 3?
          -- WAIT: `h0² + h1² ≤ normHessL2Pipe Lz w ^ 2`, so by Cauchy-Schwarz `a h0 + b h1 ≤ √(a² + b²) √(h0² + h1²) ≤ G * H2`!
          -- YES!! `2 (a² + b²) + 2 (a h0 + b h1) ≤ 2 G² + 2 G H2 ≤ 4 G H2`! Let's prove `h0² + h1² ≤ H2²`!
          have hsum_h : (∫ x in PipeFund Lz, ‖partial3 0 d0w x‖ ^ 2 + ‖partial3 1 d0w x‖ ^ 2) +
              (∫ x in PipeFund Lz, ‖partial3 0 d1w x‖ ^ 2 + ‖partial3 1 d1w x‖ ^ 2) ≤ normHessL2Pipe Lz w ^ 2 := by
            have hterm (k : Fin 3) : (∫ x in PipeFund Lz, ‖partial3 0 (fun y => fderivWithin ℝ w closedPipe y (basis3 k)) x‖ ^ 2 +
                ‖partial3 1 (fun y => fderivWithin ℝ w closedPipe y (basis3 k)) x‖ ^ 2) ≤
                ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz k w)) ^ 2 := by
              let gk : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 k)
              have hgk_sm : ContDiffOn ℝ ∞ gk closedPipe :=
                (hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
              have hgk_ae : weakDerivPipe Lz k w =ᵐ[pipeMeasure Lz] gk := by
                filter_upwards [hdw_eq_weak k, ae_restrict_mem (fund_measurable Lz)] with x hx1 hx2
                rw [hx1]; unfold gk partial3
                rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx2.1) open_sub_closed)]
              have hgk_per : ∀ x ∈ PipeOpen, gk (shiftZ Lz x) = gk x := fun x hx => by
                have h1 : gk x = partial3 k w x := by
                  unfold gk partial3
                  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
                have h2 : gk (shiftZ Lz x) = partial3 k w (shiftZ Lz x) := by
                  unfold gk partial3
                  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (show shiftZ Lz x ∈ PipeOpen from hx)) open_sub_closed)]
                rw [h1, h2, partial3_periodic hw_per k]
              have hte (j : Fin 3) : (∫ x in PipeFund Lz, ‖partial3 j gk x‖ ^ 2) =
                  normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz k w)) ^ 2 := by
                let djk : Space3 → Space3 := fun x => fderivWithin ℝ gk closedPipe x (basis3 j)
                have hdjk_sm : ContDiffOn ℝ ∞ djk closedPipe :=
                  (hgk_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
                have hdjk_eq : ∀ x ∈ PipeOpen, partial3 j gk x = djk x := fun x hx => by
                  unfold djk partial3
                  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
                have hcl0 := real_vector_classical hL hgk_sm.continuousOn
                  ((hgk_sm.mono open_sub_closed).differentiableOn (by simp)) hdjk_sm.continuousOn hdjk_eq hgk_per
                have hcl : HasWeakDerivPipe Lz j (weakDerivPipe Lz k w) djk :=
                  ⟨hcl0.1.ae_eq hgk_ae.symm, hcl0.2.1, fun ψ hψ => by
                    calc (∫ x in PipeFund Lz, partial3 j ψ x • weakDerivPipe Lz k w x)
                        = ∫ x in PipeFund Lz, partial3 j ψ x • gk x :=
                          integral_congr_ae (hgk_ae.mono fun x hx => by dsimp only; rw [hx])
                      _ = -∫ x in PipeFund Lz, ψ x • djk x := hcl0.2.2 ψ hψ⟩
                rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl), normL2Pipe_sq_eq_integral hcl0.2.1]
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx; rw [hdjk_eq x hx.1]
              have hi (j : Fin 3) : Integrable (fun x => ‖partial3 j gk x‖ ^ 2) (pipeMeasure Lz) := by
                have hsm : ContinuousOn (fun x => fderivWithin ℝ gk closedPipe x (basis3 j)) closedPipe :=
                  ((hgk_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
                refine (continuous_pipe_integrable (hsm.norm.pow 2)).congr ?_
                filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
                dsimp only [Pi.pow_apply]; congr 2; unfold partial3
                rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
              change (∫ x, ‖partial3 0 gk x‖ ^ 2 + ‖partial3 1 gk x‖ ^ 2 ∂pipeMeasure Lz) ≤ _
              rw [integral_add (hi 0) (hi 1)]
              change (∫ x in PipeFund Lz, ‖partial3 0 gk x‖ ^ 2) + (∫ x in PipeFund Lz, ‖partial3 1 gk x‖ ^ 2) ≤ _
              rw [hte 0, hte 1, Fin.sum_univ_three]
              linarith [sq_nonneg (normL2Pipe Lz (weakDerivPipe Lz 2 (weakDerivPipe Lz k w)))]
            unfold normHessL2Pipe
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            have hswap : (∑ i : Fin 3, ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j w)) ^ 2) =
                ∑ j : Fin 3, ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j w)) ^ 2 := Finset.sum_comm
            rw [hswap, Fin.sum_univ_three]
            have h2_nn : 0 ≤ ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz 2 w)) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith [hterm 0, hterm 1, h2_nn]
          set a0 := Real.sqrt (∫ x in PipeFund Lz, ‖d0w x‖ ^ 2)
          set a1 := Real.sqrt (∫ x in PipeFund Lz, ‖d1w x‖ ^ 2)
          set b0 := Real.sqrt (∫ x in PipeFund Lz, ‖partial3 0 d0w x‖ ^ 2 + ‖partial3 1 d0w x‖ ^ 2)
          set b1 := Real.sqrt (∫ x in PipeFund Lz, ‖partial3 0 d1w x‖ ^ 2 + ‖partial3 1 d1w x‖ ^ 2)
          have ha0 : a0 ^ 2 = ∫ x in PipeFund Lz, ‖d0w x‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
          have ha1 : a1 ^ 2 = ∫ x in PipeFund Lz, ‖d1w x‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
          have hb0 : b0 ^ 2 = ∫ x in PipeFund Lz, ‖partial3 0 d0w x‖ ^ 2 + ‖partial3 1 d0w x‖ ^ 2 :=
            Real.sq_sqrt (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
          have hb1 : b1 ^ 2 = ∫ x in PipeFund Lz, ‖partial3 0 d1w x‖ ^ 2 + ‖partial3 1 d1w x‖ ^ 2 :=
            Real.sq_sqrt (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
          have hcs2 : a0 * b0 + a1 * b1 ≤ normGradL2Pipe Lz w * normH2Pipe Lz w := by
            have h1 : (a0 * b0 + a1 * b1) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) := by
              nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]
            have h2 : (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) ≤ normGradL2Pipe Lz w ^ 2 * normH2Pipe Lz w ^ 2 := by
              rw [ha0, ha1, hb0, hb1]
              exact mul_le_mul h0_sum (hsum_h.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hHess_le_H2 2))
                (add_nonneg (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
                  (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
            apply le_of_sq_le_sq _ (mul_nonneg hG_nn hH2_nn)
            rw [mul_pow]; exact h1.trans h2
          have hG2_le : normGradL2Pipe Lz w ^ 2 ≤ normGradL2Pipe Lz w * normH2Pipe Lz w := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hG_le_H2 hG_nn
          linarith only [hbw_norm_sq, htr0, htr1, h0_sum, hcs2, hG2_le, ha0, ha1, hb0, hb1]
        apply le_of_sq_le_sq _ (by positivity)
        have hrhs : (2 * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ)) ^ 2 =
            4 * normGradL2Pipe Lz w * normH2Pipe Lz w := by
          have h1 : (normGradL2Pipe Lz w ^ (1 / 2 : ℝ)) ^ 2 = normGradL2Pipe Lz w := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hG_nn]; norm_num
          have h2 : (normH2Pipe Lz w ^ (1 / 2 : ℝ)) ^ 2 = normH2Pipe Lz w := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH2_nn]; norm_num
          calc (2 * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ)) ^ 2
              = 4 * (normGradL2Pipe Lz w ^ (1 / 2 : ℝ)) ^ 2 * (normH2Pipe Lz w ^ (1 / 2 : ℝ)) ^ 2 := by ring
            _ = 4 * normGradL2Pipe Lz w * normH2Pipe Lz w := by rw [h1, h2]
        rw [hrhs]; exact htr_tot
      -- Bound `‖hbφ_m.toLp bφ‖ ≤ 2 * (1 + Lz) * normL2Pipe Lz (lap3RScalar φ)` via `pipe_radial_trace_le` + `pipe_neumann_bochner`
      have hgradφ_sm : ContDiff ℝ ∞ (grad3R φ) := by
        have he : grad3R φ = fun x => ∑ i : Fin 3, partial3 i φ x • basis3 i := by
          funext x; ext j; fin_cases j <;> simp [grad3R, basis3, Fin.sum_univ_three]
        rw [he]; exact ContDiff.sum fun i _ => ((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).smul contDiff_const
      have htrφ := pipe_radial_trace_le hL hgradφ_sm.contDiffOn
      have hbφ_norm_sq : ‖hbφ_m.toLp bφ‖ ^ 2 =
          ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ‖grad3R φ (cylPt 1 θ z)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hi : Integrable (fun q => ‖bφ q‖ ^ 2) μ_wall :=
          (memLp_two_iff_integrable_sq_norm hbφ_c.aestronglyMeasurable).mp hbφ_m
        have h1 : (∫ q, inner ℝ ((hbφ_m.toLp bφ) q) ((hbφ_m.toLp bφ) q) ∂μ_wall) = ∫ q, ‖bφ q‖ ^ 2 ∂μ_wall :=
          integral_congr_ae (hbφ_m.coeFn_toLp.mono fun q hq => by dsimp only; rw [hq, real_inner_self_eq_norm_sq])
        rw [h1, integral_prod _ hi]
      have hgradφ_d2_le : (∫ x in PipeFund Lz, ‖partial3 0 (grad3R φ) x‖ ^ 2 + ‖partial3 1 (grad3R φ) x‖ ^ 2) ≤
          ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2 := by
        have hpart_g (i : Fin 3) (x : Space3) : ‖partial3 i (grad3R φ) x‖ ^ 2 =
            ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Real.norm_eq_abs, sq_abs]
          have hc := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x
            (hgradφ_sm.differentiable (by simp) x).hasFDerivAt
          have hje : (fun y => grad3R φ y j) = partial3 j φ := by funext y; simp [grad3R]
          have h1 : partial3 i (grad3R φ) x j = partial3 i (partial3 j φ) x := by
            rw [← hje]; unfold partial3; exact (congrArg (fun L => L (basis3 i)) hc.fderiv).symm
          rw [h1]
        have hi_lhs : Integrable (fun x => ‖partial3 0 (grad3R φ) x‖ ^ 2 + ‖partial3 1 (grad3R φ) x‖ ^ 2) (pipeMeasure Lz) := by
          have hc (i : Fin 3) : Continuous (fun x => ‖partial3 i (grad3R φ) x‖ ^ 2) :=
            (((hgradφ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.norm.pow 2)
          exact continuous_pipe_integrable ((hc 0).add (hc 1)).continuousOn
        have hi_rhs : Integrable (fun x => ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2) (pipeMeasure Lz) := by
          have hc (i j : Fin 3) : Continuous (fun x => partial3 i (partial3 j φ) x ^ 2) :=
            ((((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.pow 2
          exact continuous_pipe_integrable (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hc i j).continuousOn
        refine (integral_mono hi_lhs hi_rhs fun x => ?_).trans hboch.1
        dsimp only
        rw [hpart_g 0 x, hpart_g 1 x, Fin.sum_univ_three (f := fun i => ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2)]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg (partial3 2 (partial3 j φ) x))
      have hbφ_le : ‖hbφ_m.toLp bφ‖ ≤ 2 * (1 + Lz) * normL2Pipe Lz (lap3RScalar φ) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [hbφ_norm_sq, hlap_norm, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        set L2 := ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2
        have hL2_nn : 0 ≤ L2 := integral_nonneg fun _ => sq_nonneg _
        have h1 : Real.sqrt (∫ x in PipeFund Lz, ‖grad3R φ x‖ ^ 2) ≤ Lz * Real.sqrt L2 :=
          (Real.sqrt_le_sqrt hboch.2.1).trans_eq (by rw [Real.sqrt_mul (sq_nonneg Lz), Real.sqrt_sq hL.le])
        have h2 : Real.sqrt (∫ x in PipeFund Lz, ‖partial3 0 (grad3R φ) x‖ ^ 2 + ‖partial3 1 (grad3R φ) x‖ ^ 2) ≤ Real.sqrt L2 :=
          Real.sqrt_le_sqrt hgradφ_d2_le
        have hprod : Real.sqrt (∫ x in PipeFund Lz, ‖grad3R φ x‖ ^ 2) *
            Real.sqrt (∫ x in PipeFund Lz, ‖partial3 0 (grad3R φ) x‖ ^ 2 + ‖partial3 1 (grad3R φ) x‖ ^ 2) ≤ Lz * L2 := by
          calc _ ≤ (Lz * Real.sqrt L2) * Real.sqrt L2 :=
                mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg hL.le (Real.sqrt_nonneg _))
            _ = Lz * (Real.sqrt L2 * Real.sqrt L2) := by ring
            _ = Lz * L2 := by rw [Real.mul_self_sqrt hL2_nn]
        nlinarith [htrφ, hboch.2.1, hprod, hL2_nn, hL]
      calc |I_bd| ≤ ‖hbw_m.toLp bw‖ * ‖hbφ_m.toLp bφ‖ := hcs_wall
        _ ≤ (2 * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ)) *
            (2 * (1 + Lz) * normL2Pipe Lz (lap3RScalar φ)) :=
          mul_le_mul hbw_le hbφ_le (norm_nonneg _) (by positivity)
        _ = 4 * (1 + Lz) * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ) *
            normL2Pipe Lz (lap3RScalar φ) := by ring
    -- Combine interior and wall bounds
    have hG_rpow : normGradL2Pipe Lz w ≤ normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ) := by
      calc normGradL2Pipe Lz w = normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add' hG_nn (by norm_num)]; norm_num
        _ ≤ normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hG_nn hG_le_H2 (by norm_num)) (Real.rpow_nonneg hG_nn _)
    have h1 := (abs_sub I_int I_bd).trans (add_le_add hI_int_bd hI_bd_le)
    have h2 : normGradL2Pipe Lz w * normL2Pipe Lz (lap3RScalar φ) ≤
        normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ) * normL2Pipe Lz (lap3RScalar φ) :=
      mul_le_mul_of_nonneg_right hG_rpow hlap_nn
    linarith [h1, h2]
  have hM_nn : 0 ≤ (5 + 4 * Lz) * normGradL2Pipe Lz w ^ (1 / 2 : ℝ) * normH2Pipe Lz w ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 5 + 4 * Lz)
      (Real.rpow_nonneg (show 0 ≤ normGradL2Pipe Lz w from Real.sqrt_nonneg _) _))
      (Real.rpow_nonneg (show 0 ≤ normH2Pipe Lz w from Real.sqrt_nonneg _) _)
  have hq_norm := norm_le_of_inner_neumann_lap hL hM_nn hq_mem hbd
  exact ⟨q, p_seq, hp_m, hgp_m, fun m => ⟨hp_sm m, hp_per m, hp_zero m⟩, hq_tend, hgrad_tend, hq_norm⟩

end PipePoiseuille
