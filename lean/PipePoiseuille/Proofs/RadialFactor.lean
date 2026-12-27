-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PressureElimination

/-!
# The differential factorization of Lemma A.1

Write J = r W′ and Q = n² + l² r². For Y = Δ₁W and Z = ΔW the difference
Z − Y is 2l² J/Q. Its first flux is r²(2l²/Q)Y + 2l²W. Differentiating
that identity cancels the potential term and gives ΔZ = Δ₁*Y.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology

lemma real_radius_deriv (r : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
  simpa using! (Complex.ofRealCLM.hasDerivAt (x := r))

lemma denominator_deriv (n : ℤ) (l r : ℝ) :
    HasDerivAt (angularDenom n l) (2 * (r : ℂ) * (l : ℂ) ^ 2) r := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
    ((((real_radius_deriv r).pow 2).mul_const ((l : ℂ) ^ 2)).const_add ((n : ℂ) ^ 2))

def driftRatio (n : ℤ) (l r : ℝ) : ℂ := 2 * (l : ℂ) ^ 2 / angularDenom n l r

lemma driftRatio_deriv {n : ℤ} (hn : n ≠ 0) (l r : ℝ) :
    HasDerivAt (driftRatio n l) (-(r : ℂ) * driftRatio n l r ^ 2) r := by
  have hq := angularDenom_ne hn l r
  have h := (hasDerivAt_const r (2 * (l : ℂ) ^ 2)).div (denominator_deriv n l r) hq
  unfold driftRatio
  convert h using 1
  ring

lemma flux_differentiable {f : ℝ → ℂ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiffOn ℝ 2 f (Ioo 0 1)) : DifferentiableAt ℝ (pressureFlux f) r := by
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioo 0 1) := hf.deriv_of_isOpen isOpen_Ioo le_rfl
  exact (real_radius_deriv r).differentiableAt.mul
    ((hd.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hr))

private lemma flux_step {n : ℤ} (hn : n ≠ 0) (l : ℝ) {W Y Z : ℝ → ℂ}
    (hW : ContDiffOn ℝ 2 W (Ioo 0 1)) (hY : ContDiffOn ℝ 2 Y (Ioo 0 1))
    (hy : ∀ r ∈ Ioo (0 : ℝ) 1, Y r = delta1 n l W r)
    (hz : ∀ r ∈ Ioo (0 : ℝ) 1, Z r = deltaHat n l W r)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    pressureFlux Z r = pressureFlux Y r + (r : ℂ) ^ 2 * driftRatio n l r * Y r +
        2 * (l : ℂ) ^ 2 * W r := by
  have hY' := (hY.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hr)
  have he : Z =ᶠ[𝓝 r] (fun x => Y x + driftRatio n l x * pressureFlux W x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [hz x hx, hy x hx, delta1]
    unfold delta1Coeff driftRatio pressureFlux angularDenom
    push_cast
    ring
  have hd := hY'.hasDerivAt.add ((driftRatio_deriv hn l r).mul
    (flux_differentiable hr hW).hasDerivAt)
  rw [pressureFlux, he.deriv_eq]
  erw [hd.deriv]
  rw [hy r hr]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hq := angularDenom_ne hn l r
  unfold delta1 deltaHat pressureFlux driftRatio
  rw [show (delta1Coeff n l r : ℂ) = 2 * (r : ℂ) * (l : ℂ) ^ 2 / angularDenom n l r
      by simp [delta1Coeff,angularDenom]]
  push_cast
  field_simp
  unfold angularDenom
  ring

theorem radial_factorization {n : ℤ} (hn : n ≠ 0) (l : ℝ) {W Y Z : ℝ → ℂ}
    (hW : ContDiffOn ℝ 2 W (Ioo 0 1)) (hY : ContDiffOn ℝ 2 Y (Ioo 0 1))
    (hy : ∀ r ∈ Ioo (0 : ℝ) 1, Y r = delta1 n l W r)
    (hz : ∀ r ∈ Ioo (0 : ℝ) 1, Z r = deltaHat n l W r)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : deltaHat n l Z r = delta1Adj n l Y r := by
  have hW' := (hW.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hr)
  have hY' := (hY.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hr)
  have he : pressureFlux Z =ᶠ[𝓝 r] (fun x => pressureFlux Y x +
      (x : ℂ) ^ 2 * driftRatio n l x * Y x + 2 * (l : ℂ) ^ 2 * W x) :=
    by filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using flux_step hn l hW hY hy hz hx
  have hd := ((flux_differentiable hr hY).hasDerivAt.add
    ((((real_radius_deriv r).pow 2).mul (driftRatio_deriv hn l r)).mul hY'.hasDerivAt)).add
      (hW'.hasDerivAt.const_mul (2 * (l : ℂ) ^ 2))
  have hz' : Z r = Y r + driftRatio n l r * pressureFlux W r := by
    rw [hz r hr, hy r hr, delta1]
    unfold delta1Coeff driftRatio pressureFlux angularDenom
    push_cast
    ring
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hq := angularDenom_ne hn l r
  unfold delta1Adj deltaHat
  erw [he.deriv_eq, hd.deriv, hz']
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  unfold driftRatio pressureFlux
  rw [show (delta1Coeff n l r : ℂ) = 2 * (r : ℂ) * (l : ℂ) ^ 2 / angularDenom n l r
      by simp [delta1Coeff, angularDenom]]
  push_cast
  rw [show ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) = angularDenom n l r from rfl]
  field_simp
  unfold angularDenom
  ring

end PipePoiseuille
