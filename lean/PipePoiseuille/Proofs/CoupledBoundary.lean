-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AuxiliaryBoundary

/-!
# The normalized coupled boundary solution

The three entries are W, W₁, U in that order. We first solve for the three
radial Laplacians. The coefficients of the derivatives all vanish at the axis.
The Dirichlet estimate in CWZ Proposition 4.2 implies injectivity.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set

def modeCoupling (n : ℤ) (l ν : ℝ) (r : Radius) : ℂ :=
  ((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r.val ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I / (ν : ℂ)

def adjointPotential (n : ℤ) (l : ℝ) (r : Radius) : ℂ :=
  ((4 * (n : ℝ) ^ 2 * l ^ 2 / ((n : ℝ) ^ 2 + r.val ^ 2 * l ^ 2) ^ 2 : ℝ) : ℂ)

def coupledP {n : ℤ} (hn : n ≠ 0) (l ν : ℝ) (lam : ℂ) : MatrixCurve (Fin 3) :=
  ⟨fun r => matrixEntry 0 1 +
    (2 * modeCoupling n l ν r) • matrixEntry 1 0 +
    (2 * modePotential l ν lam r - adjointPotential n l r) • matrixEntry 1 1 -
    modePotential l ν lam r • matrixEntry 1 2 +
    modeCoupling n l ν r • matrixEntry 2 0 +
    modePotential l ν lam r • matrixEntry 2 1, by
      have hne (r : Radius) : (n : ℝ) ^ 2 + r.val ^ 2 * l ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)) (by positivity)).ne'
      have hq : Continuous (modeCoupling n l ν) := by
        unfold modeCoupling
        exact ((Complex.continuous_ofReal.comp
          (continuous_const.div (by fun_prop) hne)).mul continuous_const).div_const _
      have ha : Continuous (adjointPotential n l) := by
        unfold adjointPotential
        exact Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop)
          (fun x => pow_ne_zero _ (hne x)))
      have hp : Continuous (modePotential l ν lam) := by unfold modePotential; fun_prop
      fun_prop⟩

def coupledQ {n : ℤ} (hn : n ≠ 0) (l : ℝ) : MatrixCurve (Fin 3) :=
  ⟨fun r => radialDrift n l r •
    (matrixEntry 0 0 - matrixEntry 1 1 + (2 : ℂ) • matrixEntry 1 2 + matrixEntry 2 2),
    (drift_continuous hn l).smul continuous_const⟩

lemma coupled_equations {n : ℤ} {hn : n ≠ 0} {l ν : ℝ} {lam : ℂ}
    (hν : 0 < ν) {u : Fin 3 → ℝ → ℂ}
    (hu : RadialSystem n l (coupledP hn l ν lam) (coupledQ hn l) u) :
    CoupledODE n l ν lam (u 0) (u 1) (u 2) 0 0 := by
  intro r hr
  let t : Radius := ⟨r, Ioo_subset_Icc_self hr⟩
  have h0 := hu.2 t hr 0
  have h1 := hu.2 t hr 1
  have h2 := hu.2 t hr 2
  simp only [coupledP, coupledQ, ContinuousMap.coe_mk, add_apply, sub_apply, smul_apply,
    matrixEntry_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  norm_num at h0 h1 h2
  have hνc := Complex.ofReal_ne_zero.mpr hν.ne'
  have hp : (ν : ℂ) * modePotential l ν lam t =
      Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) := mul_div_cancel₀ _ hνc
  have hq : (ν : ℂ) * modeCoupling n l ν t =
      ((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I :=
    mul_div_cancel₀ _ hνc
  have hd := drift_coeff n l t
  dsimp only [t] at hd h0 h1 h2 hp hq
  simp only [Pi.zero_apply, delta1Adj, delta1]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hp, ← hd, h1, h2]
    unfold adjointPotential
    ring
  · rw [← hp, ← hq, ← hd, h2]
    ring
  · rw [← hd, h0]; ring

theorem coupled_boundary (cwz : CWZ2023Inputs) {n : ℤ} (hn : n ≠ 0)
    {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hν : 0 < ν)
    (hs : l * lam.im ≤ cwz.c1 * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ)) :
    ∃ W W1 U, IsRadialStrongZero W ∧ IsRadialStrongZero W1 ∧ IsRadialStrongZero U ∧
      W 1 = 0 ∧ W1 1 = 1 ∧ U 1 = 1 ∧ CoupledODE n l ν lam W W1 U 0 0 := by
  have hi (u : Fin 3 → ℝ → ℂ) (hu : RadialSystem n l (coupledP hn l ν lam) (coupledQ hn l) u)
      (hw : ∀ i, u i 1 = 0) : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, u i r = 0 := by
    have he := coupled_equations hν hu
    have hzero : RadialL2 0 := by simp [RadialL2]
    have hb := (cwz.prop_4_2 n l ν lam (u 0) (u 1) (u 2) 0 0 hn hl hν hs
      (hu.1 0) (hu.1 1) (hu.1 2) hzero hzero he (hw 0) (hw 1) (hw 2)).1
    have hpos : 0 < (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) +
        (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) + |l * lam.im| :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero
          (mul_ne_zero hν.ne' (Int.cast_ne_zero.mpr hn)) hl)) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (abs_nonneg _)
    have hz : radL2PairNorm 0 0 = 0 := by simp [radL2PairNorm, radL2Norm]
    rw [hz, mul_zero] at hb
    have heq : radL2PairNorm (u 1) (u 2) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hb hpos) (Real.sqrt_nonneg _)
    have hsumsq : radL2Norm (u 1) ^ 2 + radL2Norm (u 2) ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp heq
    have h1 := regular_zero_of_radL2 (hu.1 1) (by nlinarith only [hsumsq, sq_nonneg (radL2Norm (u 2))])
    have h2 := regular_zero_of_radL2 (hu.1 2) (by nlinarith only [hsumsq, sq_nonneg (radL2Norm (u 1))])
    have h0 := drift_kernel hn (l := l) (b := l) (hu.1 0) (hw 0)
      (fun r hr => sub_eq_zero.mp ((he r hr).2.2.symm.trans (h1 r hr)))
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨u, hu, hb⟩ := radial_boundary_value hn l (coupledP hn l ν lam) (coupledQ hn l) hi ![0,1,1]
  exact ⟨u 0, u 1, u 2, hu.1 0, hu.1 1, hu.1 2, hb 0, hb 1, hb 2, coupled_equations hν hu⟩

end PipePoiseuille
