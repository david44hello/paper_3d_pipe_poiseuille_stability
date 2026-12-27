-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Regular solutions at the axis

Write u(r) = r^(m+1) y(r), v(r) = r y'(r). The indicial roots are
±(m+1). The regular branch has arbitrary initial value for y and v(0) = 0.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology
open scoped ContDiff

def radialPower (m : ℕ) (y : ℝ → ℂ) (r : ℝ) := (r : ℂ) ^ (m + 1) * y r

private lemma pow_deriv (m : ℕ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (m+1)) (((m : ℂ) + 1) * (r : ℂ) ^ m) r := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := by simpa using! Complex.ofRealCLM.hasDerivAt
  simpa using! h.pow (m+1)

lemma radialPower_at_zero (m : ℕ) {y : ℝ → ℂ} (hy : ContinuousAt y 0) :
    HasDerivAt (radialPower m y) ((0 : ℂ) ^ m * y 0) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have ht : ContinuousAt (fun t : ℝ => (t : ℂ) ^ m * y t) 0 :=
    (Complex.continuous_ofReal.continuousAt.pow m).mul hy
  refine (ht.continuousWithinAt (s := {0}ᶜ)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t ≠ 0 := ht
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  simp [radialPower, Complex.real_smul, pow_succ]
  field_simp

lemma radialPower_at_pos (m : ℕ) (y v : ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    (hy : HasDerivAt y (v r / (r : ℂ)) r) :
    HasDerivAt (radialPower m y) ((r : ℂ) ^ m * (((m : ℂ) + 1) * y r + v r)) r := by
  have htc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hd := (pow_deriv m r).mul hy
  convert hd using 1
  · rfl
  rw [pow_succ]
  field_simp

private lemma radialPower_c1 {f g : ℝ → ℂ} (hg : ContinuousOn g (Ioo 0 1))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g r) r) : ContDiffOn ℝ 1 f (Ioo 0 1) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hg.congr fun r hr => (hd r hr).deriv

lemma radialPower_regular (m : ℕ) (y v f : ℝ → ℂ)
    (hy0 : ContinuousAt y 0) (hy : ContinuousOn y (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hv0 : v 0 = 0) (hf : ContinuousOn f (Ioo 0 1))
    (hdy : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt y (v r / (r : ℂ)) r)
    (hdv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt v (f r) r) :
    IsRadialStrongZero (radialPower m y) := by
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (radialPower m y) ((r : ℂ) ^ m * (((m : ℂ) + 1) * y r + v r)) r := by
    rcases hr.1.eq_or_lt with h|h
    · subst r
      cases m with
      | zero => simpa [hv0] using radialPower_at_zero 0 hy0
      | succ m => simpa using radialPower_at_zero (m+1) hy0
    · exact radialPower_at_pos m y v h (hdy r ⟨h,hr.2⟩)
  refine ⟨fun r hr => (hd r hr).continuousAt.continuousWithinAt, ?_,
    fun r hr => (hd r hr).differentiableAt, by simp [radialPower], ?_⟩
  · apply ContinuousOn.congr _ (fun r hr => (hd r hr).deriv)
    exact (Complex.continuous_ofReal.continuousOn.pow _).mul ((continuousOn_const.mul hy).add hv)
  · have hy1 : ContDiffOn ℝ 1 y (Ioo 0 1) :=
      radialPower_c1 ((hv.mono Ioo_subset_Icc_self).div Complex.continuous_ofReal.continuousOn
        (fun _ hr => Complex.ofReal_ne_zero.mpr hr.1.ne')) (fun r hr => hdy r (Ioo_subset_Ioc_self hr))
    have hv1 := radialPower_c1 hf hdv
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr => (hd r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hx : ContDiffOn ℝ 1 (fun r : ℝ => (r : ℂ)) (Ioo 0 1) := Complex.ofRealCLM.contDiff.contDiffOn
    exact ((hx.pow m).mul ((contDiffOn_const.mul hy1).add hv1)).congr
      fun r hr => (hd r (Ioo_subset_Icc_self hr)).deriv

/-- Restoring the factor r^(m+1) cancels the angular pole. -/
lemma radialPower_lap (m : ℕ) {n : ℤ} (hn : (n : ℝ) ^ 2 = ((m : ℝ) + 1) ^ 2)
    (l : ℝ) (y v : ℝ → ℂ)
    (hdy : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt y (v r / (r : ℂ)) r)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {F : ℂ}
    (hv : HasDerivAt v (F - (2 * ((m : ℂ) + 1) / (r : ℂ)) * v r) r) :
    deltaHat n l (radialPower m y) r =
      (r : ℂ) ^ m * F - (l : ℂ) ^ 2 * radialPower m y r := by
  have htc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have he : (fun t : ℝ => (t : ℂ) * deriv (radialPower m y) t) =ᶠ[𝓝 r]
      (fun t => (t : ℂ) ^ (m+1) * (((m : ℂ) + 1) * y t + v t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    rw [(radialPower_at_pos m y v ht.1 (hdy t (Ioo_subset_Ioc_self ht))).deriv, pow_succ]
    ring
  have hy := hdy r (Ioo_subset_Ioc_self hr)
  have hd := (pow_deriv m r).mul ((hy.const_mul ((m : ℂ)+1)).add hv)
  unfold deltaHat
  erw [he.deriv_eq, hd.deriv, hn]
  simp only [Pi.add_apply, radialPower, pow_succ]
  push_cast
  field_simp
  ring

/-- The leading coefficient of a regular profile is determined by the values
on the open interval. -/
lemma radialPower_leading_zero {m : ℕ} {y : ℝ → ℂ} (hy : ContinuousAt y 0)
    (hz : ∀ r ∈ Ioo (0 : ℝ) 1, radialPower m y r = 0) : y 0 = 0 := by
  have hh : Set.EqOn y (fun _ => 0) (Ioo (0 : ℝ) 1) := by
    intro r hr
    exact (mul_eq_zero.mp (hz r hr)).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.1.ne'))
  have he : y =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr using hh hr
  exact tendsto_nhds_unique (hy.continuousWithinAt.tendsto.congr' he) tendsto_const_nhds

end PipePoiseuille
