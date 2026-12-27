-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialGreen

/-!
# The harmonic test in Proposition 3.4

The flux r(W′J − J′W) vanishes at the axis. At the wall J is
normalized and W vanishes. The singular potentials cancel pointwise.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

theorem harmonic_test {l : ℝ} {J : ℝ → ℝ}
    (hj : IsRadialStrongZero (fun r => (J r : ℂ))) (h1 : J 1 = 1)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, deltaAxi l (fun s => (J s : ℂ)) r = 0)
    (Ω W : ℝ → ℂ) (ho : IsRadialStrongZero Ω) (hw : IsRadialStrongZero W)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, deltaAxi l W r = Ω r) (hw₁ : W 1 = 0) :
    deriv W 1 = ∫ r in Ioo (0 : ℝ) 1, ((r * J r : ℝ) : ℂ) * Ω r := by
  let g := fun r => (J r : ℂ)
  let f := fun r => pressureFlux W r * g r - pressureFlux g r * W r
  let d := fun r => ((r * J r : ℝ) : ℂ) * Ω r
  have hc : ContinuousOn f (Icc 0 1) :=
    ((Complex.continuous_ofReal.continuousOn.mul hw.2.1).mul hj.1).sub
      ((Complex.continuous_ofReal.continuousOn.mul hj.2.1).mul hw.1)
  have hi : ContinuousOn d (Icc 0 1) := by
    simp only [d,Complex.ofReal_mul]
    exact (Complex.continuous_ofReal.continuousOn.mul hj.1).mul ho.1
  have hder (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (d r) r := by
    have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    let V := (((1 : ℤ) : ℝ) ^ 2 / r ^ 2 + l ^ 2 : ℝ)
    have hW : deriv (pressureFlux W) r = (Ω r + (V : ℂ) * W r) * (r : ℂ) :=
      (div_eq_iff hn).mp (sub_eq_iff_eq_add.mp (hd r hr))
    have hJ : deriv (pressureFlux g) r = (0 + (V : ℂ) * g r) * (r : ℂ) :=
      (div_eq_iff hn).mp (sub_eq_iff_eq_add.mp (he r hr))
    have h₁ := (flux_differentiable hr hw.2.2.2.2).hasDerivAt.mul
      (hj.2.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt
    have h₂ := (flux_differentiable hr hj.2.2.2.2).hasDerivAt.mul
      (hw.2.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt
    refine (h₁.sub h₂).congr_deriv ?_
    erw [hW,hJ]
    simp only [g,d,pressureFlux,Complex.ofReal_mul]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hder
    (hi.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  simpa [f,d,g,pressureFlux,h1,hw₁] using h.symm

end PipePoiseuille
