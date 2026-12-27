-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Pressure elimination in Proposition 2.3

The two radial identities use only derivatives at interior radii. The factor
D = n² + r²l² is nonzero since the angular frequency is nonzero.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology

lemma angularDenom_ne {n : ℤ} (hn : n ≠ 0) (l r : ℝ) : angularDenom n l r ≠ 0 := by
  have h : (0 : ℝ) < (n : ℝ) ^ 2 + r ^ 2 * l ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)) (by positivity)
  simpa [angularDenom] using (Complex.ofReal_ne_zero.mpr h.ne')

private lemma radial_deriv (r : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
  simpa using! (Complex.ofRealCLM.hasDerivAt (x := r))

lemma pressure_elimination {n : ℤ} (hn : n ≠ 0) (l : ℝ) {P Φ : ℝ → ℂ}
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, deltaHat n l P x = Φ x)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hp : DifferentiableAt ℝ P r)
    (hf : DifferentiableAt ℝ Φ r) :
    delta1 n l (pressureFlux P) r =
      (r : ℂ) * deriv Φ r + 2 * (n : ℂ) ^ 2 / angularDenom n l r * Φ r := by
  have hflux (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (x : ℂ) * deriv (pressureFlux P) x =
        (x : ℂ) ^ 2 * Φ x + angularDenom n l x * P x := by
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    rw [← he x hx]
    unfold pressureFlux deltaHat angularDenom
    push_cast
    field_simp
    ring
  have hid : (fun x : ℝ => (x : ℂ) * deriv (pressureFlux P) x) =ᶠ[𝓝 r]
      (fun x => (x : ℂ) ^ 2 * Φ x + angularDenom n l x * P x) :=
    by filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using hflux x hx
  have hD : HasDerivAt (angularDenom n l) (2 * (r : ℂ) * (l : ℂ) ^ 2) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using! ((((radial_deriv r).pow 2).mul_const ((l : ℂ) ^ 2)).const_add ((n : ℂ) ^ 2))
  have hd := (((radial_deriv r).pow 2).mul hf.hasDerivAt).add (hD.mul hp.hasDerivAt)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hD0 := angularDenom_ne hn l r
  have hdp := (eq_div_iff hr0).mpr (by rw [mul_comm]; exact hflux r hr :
    deriv (pressureFlux P) r * (r : ℂ) = (r : ℂ) ^ 2 * Φ r + angularDenom n l r * P r)
  unfold delta1 deltaHat
  erw [hid.deriv_eq, hd.deriv, hdp]
  rw [show pressureFlux P r = (r : ℂ) * deriv P r from rfl]
  have hcoeff : (delta1Coeff n l r : ℂ) = 2 * (r : ℂ) * (l : ℂ) ^ 2 / angularDenom n l r := by
    simp [delta1Coeff, angularDenom]
  rw [hcoeff]
  simp only [Pi.pow_apply, Nat.cast_ofNat, mul_one]
  push_cast
  field_simp
  unfold angularDenom
  ring

private lemma profile_deriv (r : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - (s : ℂ) ^ 2) (-(2 * (r : ℂ))) r := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
    (((radial_deriv r).pow 2).const_sub (1 : ℂ))

lemma profile_commutator {n : ℤ} (hn : n ≠ 0) (l : ℝ) {W : ℝ → ℂ}
    (hw : IsRadialStrongZero W) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    delta1 n l (profileTimes W) r = (1 - (r : ℂ) ^ 2) * delta1 n l W r -
      4 * (r : ℂ) * deriv W r - 4 * (n : ℂ) ^ 2 / angularDenom n l r * W r := by
  have hder (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      deriv (profileTimes W) x = -(2 * (x : ℂ)) * W x + (1 - (x : ℂ) ^ 2) * deriv W x :=
    ((profile_deriv x).mul (hw.2.2.1 x (Ioo_subset_Icc_self hx)).hasDerivAt).deriv
  have heq : (fun x : ℝ => (x : ℂ) * deriv (profileTimes W) x) =ᶠ[𝓝 r]
      (fun x : ℝ => (-2 : ℂ) * (x : ℂ) ^ 2 * W x + (1 - (x : ℂ) ^ 2) * ((x : ℂ) * deriv W x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [hder x hx]; ring
  have h1 : ContDiffOn ℝ 1 (deriv W) (Ioo 0 1) := hw.2.2.2.2.deriv_of_isOpen isOpen_Ioo le_rfl
  have hw' := (h1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hr)
  have hflux : DifferentiableAt ℝ (fun x : ℝ => (x : ℂ) * deriv W x) r :=
    (radial_deriv r).differentiableAt.mul hw'
  have hV := ((profile_deriv r).mul hflux.hasDerivAt)
  have hprod := ((((radial_deriv r).pow 2).const_mul (-2 : ℂ)).mul
    (hw.2.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt).add hV
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hD0 := angularDenom_ne hn l r
  have hcoeff : (delta1Coeff n l r : ℂ) = 2 * (r : ℂ) * (l : ℂ) ^ 2 / angularDenom n l r := by
    simp [delta1Coeff, angularDenom]
  unfold delta1 deltaHat
  erw [heq.deriv_eq, hprod.deriv, hder r hr, hcoeff]
  simp only [Pi.pow_apply, Nat.cast_ofNat, mul_one, profileTimes]
  push_cast
  field_simp
  unfold angularDenom
  ring

/-- In the second radial equation the two terms containing r W' cancel.
Only the divergence of the unprojected forcing remains in the pressure term. -/
lemma eliminate_pressure_mode {n : ℤ} (hn : n ≠ 0) {l : ℝ} (hl : l ≠ 0)
    (ν : ℝ) (s : ℂ) (W W1 U P D : ℝ → ℂ) (hw : IsRadialStrongZero W)
    (hp : ∀ r ∈ Ioo (0 : ℝ) 1, deltaHat n l P r =
      4 * Complex.I * (l : ℂ) * W r + D r)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hpr : DifferentiableAt ℝ P r) (hdr : DifferentiableAt ℝ D r)
    (h1 : W1 r = delta1 n l W r) {F : ℂ}
    (hraw : s * W1 r - (ν : ℂ) * delta1 n l U r +
      Complex.I * (l : ℂ) * delta1 n l (profileTimes W) r + delta1 n l (pressureFlux P) r = F) :
    -(ν : ℂ) * delta1 n l U r +
      Complex.I * (l : ℂ) * (s / (Complex.I * (l : ℂ)) + 1 - ((r ^ 2 : ℝ) : ℂ)) * W1 r +
      ((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I * W r =
      F - ((r : ℂ) * deriv D r + 2 * (n : ℂ) ^ 2 / angularDenom n l r * D r) := by
  have hwr := hw.2.2.1 r (Ioo_subset_Icc_self hr)
  let c := 4 * Complex.I * (l : ℂ)
  have hh := pressure_elimination hn l (Φ := fun x => c * W x + D x)
    hp hr hpr ((hwr.const_mul c).add hdr)
  erw [deriv_add (hwr.const_mul c) hdr, deriv_const_mul c hwr] at hh
  rw [profile_commutator hn l hw hr, ← h1, hh] at hraw
  have hlam : Complex.I * (l : ℂ) * (s / (Complex.I * (l : ℂ)) + 1 - ((r ^ 2 : ℝ) : ℂ)) =
      s + Complex.I * (l : ℂ) * (1 - (r : ℂ) ^ 2) := by
    rw [mul_sub, mul_add, mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)),
      Complex.ofReal_pow]
    ring
  rw [hlam, ← hraw]
  dsimp only [c]
  push_cast
  unfold angularDenom
  ring

/-- A nonzero angular frequency gives a nonzero denominator even on the axis. -/
example : angularDenom 1 2 0 = 1 := by norm_num [angularDenom]

lemma pressure_system_to_coupled {n : ℤ} (hn : n ≠ 0) {l ν : ℝ} (hl : l ≠ 0)
    {s : ℂ} {W W1 U F1 F2 A B H : ℝ → ℂ} (hw : IsRadialStrongZero W)
    (hraw : PressureSystem n l ν s W W1 U F1 A B H)
    (hW1 : ∀ r ∈ Ioo (0 : ℝ) 1, deltaHat n l W r = W1 r + (delta1Coeff n l r : ℂ) * deriv W r)
    (hF2 : ∀ r ∈ Ioo (0 : ℝ) 1, F2 r = A r - (delta1Coeff n l r : ℂ) * B r - H r) :
    CoupledODE n l ν (s / (Complex.I * (l : ℂ)) + 1) W W1 U F1 F2 := by
  obtain ⟨P, D, he⟩ := hraw
  intro r hr
  obtain ⟨hp, hd, _, hH, hf, hwr⟩ := he r hr
  have h1 : W1 r = delta1 n l W r := by
    unfold delta1
    rw [hW1 r hr, add_sub_cancel_right]
  refine ⟨?_, ?_, h1⟩
  · rw [mul_sub (Complex.I * (l : ℂ)), mul_add, mul_div_cancel₀ _
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)), Complex.ofReal_pow]
    linear_combination hf
  · rw [hF2 r hr, hH]
    exact eliminate_pressure_mode hn hl ν s W W1 U P D hw (fun x hx => (he x hx).2.2.1)
      hr hp hd h1 hwr

end PipePoiseuille
