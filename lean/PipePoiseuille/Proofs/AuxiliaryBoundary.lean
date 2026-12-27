-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialBoundary
public import PipePoiseuille.Proofs.AiryRecovery
public import PipePoiseuille.Proofs.RadialKernel

/-!
# Auxiliary and axisymmetric boundary profiles

The radial system has two unknowns. The first is the elliptic primitive and
the second has unit trace. Injectivity uses the scalar CWZ estimates.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille

open Set

def matrixEntry {k : ℕ} (i j : Fin k) : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) j).smulRight
    (Pi.single i (1 : ℂ))).restrictScalars ℝ

@[simp] lemma matrixEntry_apply {k : ℕ} (i j : Fin k) (x : Fin k → ℂ) (a : Fin k) :
    matrixEntry i j x a = if a = i then x j else 0 := by
  by_cases h : a = i <;> simp [matrixEntry, h]

def modePotential (l ν : ℝ) (lam : ℂ) (r : Radius) : ℂ :=
  Complex.I * (l : ℂ) * (lam - ((r.val ^ 2 : ℝ) : ℂ)) / (ν : ℂ)

def radialDrift (n : ℤ) (b : ℝ) (r : Radius) : ℂ :=
  ((2 * b ^ 2 / ((n : ℝ) ^ 2 + r.val ^ 2 * b ^ 2) : ℝ) : ℂ)

lemma drift_continuous {n : ℤ} (hn : n ≠ 0) (b : ℝ) : Continuous (radialDrift n b) := by
  apply Complex.continuous_ofReal.comp
  exact continuous_const.div (by fun_prop) (fun t =>
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)) (by positivity)).ne')

lemma drift_coeff (n : ℤ) (b : ℝ) (r : Radius) :
    radialDrift n b r * (r.val : ℂ) = (delta1Coeff n b r.val : ℂ) := by
  unfold delta1Coeff radialDrift
  push_cast
  ring

def auxP (l ν : ℝ) (lam : ℂ) : MatrixCurve (Fin 2) :=
  ⟨fun r => matrixEntry 0 1 + modePotential l ν lam r • matrixEntry 1 1,
    by unfold modePotential; fun_prop⟩

def auxQ {n : ℤ} (hn : n ≠ 0) (b : ℝ) : MatrixCurve (Fin 2) :=
  ⟨fun r => radialDrift n b r • ContinuousLinearMap.id ℝ (Fin 2 → ℂ),
    (drift_continuous hn b).smul continuous_const⟩

def driftLap (n : ℤ) (l b : ℝ) (φ : ℝ → ℂ) (r : ℝ) : ℂ :=
  deltaHat n l φ r - (delta1Coeff n b r : ℂ) * deriv φ r

lemma auxiliary_equations {n : ℤ} {hn : n ≠ 0} {l ν b : ℝ} {lam : ℂ}
    (hν : 0 < ν) {u : Fin 2 → ℝ → ℂ} (hu : RadialSystem n l (auxP l ν lam) (auxQ hn b) u)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    -(ν : ℂ) * driftLap n l b (u 1) r +
      Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * u 1 r = 0 ∧
      driftLap n l b (u 0) r = u 1 r := by
  let t : Radius := ⟨r, Ioo_subset_Icc_self hr⟩
  have h0 := hu.2 t hr 0
  have h1 := hu.2 t hr 1
  simp only [auxP, auxQ, ContinuousMap.coe_mk, add_apply, smul_apply, matrixEntry_apply,
    ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_true,
    Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ite_false, mul_zero, add_zero, zero_add] at h0 h1
  rw [← mul_assoc (radialDrift n b t), drift_coeff] at h0 h1
  change _ * driftLap n l b (u 1) t.val + _ = _ ∧ driftLap n l b (u 0) t.val = _
  unfold driftLap
  rw [h0, h1, add_sub_cancel_right, add_sub_cancel_right]
  refine ⟨?_, rfl⟩
  unfold modePotential
  have hνc := Complex.ofReal_ne_zero.mpr hν.ne'
  dsimp only [t]
  field_simp
  ring

lemma auxiliary_boundary {n : ℤ} (hn : n ≠ 0) {l ν b : ℝ} {lam : ℂ} (hν : 0 < ν)
    (hkernel : ∀ U W, IsRadialStrongZero U → IsRadialStrongZero W →
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -(ν : ℂ) * driftLap n l b U r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = 0 ∧
        driftLap n l b W r = U r) → W 1 = 0 → U 1 = 0 → radL2Norm U = 0) :
    ∃ U W, IsRadialStrongZero U ∧ IsRadialStrongZero W ∧ W 1 = 0 ∧ U 1 = 1 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1,
        -(ν : ℂ) * driftLap n l b U r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = 0 ∧
        driftLap n l b W r = U r := by
  have hi (u : Fin 2 → ℝ → ℂ) (hu : RadialSystem n l (auxP l ν lam) (auxQ hn b) u)
      (hw : ∀ i, u i 1 = 0) : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, u i r = 0 := by
    have he := auxiliary_equations hν hu
    have hU := regular_zero_of_radL2 (hu.1 1) (hkernel _ _ (hu.1 1) (hu.1 0) he (hw 0) (hw 1))
    have hW := drift_kernel hn (l := l) (b := b) (hu.1 0) (hw 0)
      (fun r hr => sub_eq_zero.mp ((he r hr).2.trans (hU r hr)))
    intro i
    fin_cases i
    · exact hW
    · exact hU
  obtain ⟨u, hu, hb⟩ := radial_boundary_value hn l (auxP l ν lam) (auxQ hn b) hi ![0,1]
  exact ⟨u 1, u 0, hu.1 1, hu.1 0, hb 0, hb 1, auxiliary_equations hν hu⟩

theorem scalar_boundary (cwz : CWZ2023Inputs) {n : ℤ} (hn : n ≠ 0)
    {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hν : 0 < ν)
    (hv : ν < min cwz.c4' cwz.c5 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c3 (min cwz.c4 cwz.c5) * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ)) :
    ∃ U W, IsRadialStrongZero U ∧ IsRadialStrongZero W ∧ W 1 = 0 ∧ U 1 = 1 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1,
        -(ν : ℂ) * delta1 n l U r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = 0 ∧
        delta1 n l W r = U r :=
  auxiliary_boundary hn (l := l) (b := l) (lam := lam) hν fun U W hu hw he h0 =>
    (cwz.prop_5_1_5_2_5_6 n l ν lam U W hn hl hν hv hs hu hw he h0).1

theorem meridional_boundary (cwz : CWZ2023Inputs)
    {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hν : 0 < ν)
    (hv : ν < cwz.c9 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c7 cwz.c8 * (|ν * l|) ^ (1 / 2 : ℝ)) :
    ∃ U W, IsRadialStrongZero U ∧ IsRadialStrongZero W ∧ W 1 = 0 ∧ U 1 = 1 ∧ MeridionalODE l ν lam U W 0 := by
  have he : ∀ U r, driftLap 1 l 0 U r = deltaAxi l U r := by
    intro U r
    simp [driftLap, delta1Coeff, deltaAxi]
  have hker : ∀ U W, IsRadialStrongZero U → IsRadialStrongZero W →
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -(ν : ℂ) * driftLap 1 l 0 U r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * U r = 0 ∧
        driftLap 1 l 0 W r = U r) → W 1 = 0 → U 1 = 0 → radL2Norm U = 0 := by
    intro U W hu _ hsys _ hwall
    simp only [he] at hsys
    have hdir := (cwz.prop_7_1_7_2 l ν lam hl hν hv hs).1 U 0 hu (by simp [RadialL2])
      (fun r hr => (hsys r hr).1) hwall
    have hcoef : 0 < (|ν * l|) ^ (1 / 2 : ℝ) +
        (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ) :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hν.ne' hl)) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hnn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖U r‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo (fun r _ => by positivity)
    have h0 : radL2Norm 0 = 0 := by simp [radL2Norm]
    rw [h0, mul_zero] at hdir
    exact le_antisymm (nonpos_of_mul_nonpos_right
      ((le_add_of_nonneg_right (mul_nonneg (by positivity) hnn)).trans hdir) hcoef)
      (Real.sqrt_nonneg _)
  simpa only [he, MeridionalODE, Pi.zero_apply] using
    auxiliary_boundary (n := 1) one_ne_zero hν hker

end PipePoiseuille
