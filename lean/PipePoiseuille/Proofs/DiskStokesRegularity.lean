-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskGrisvardL4
public import PipePoiseuille.Proofs.CylParseval

/-!
# Harmonic gradient projection on the disk

The normalized harmonic gradients form an orthonormal family.
Circle Parseval gives pressure orthogonality of the projected field for
smooth divergence-free data. For finite harmonic sums we construct a
zero-trace right inverse of divergence and compute its gradient norm.
`DiskStokesLift.lean` uses this identity in the pipe lift.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Harmonic Polynomials `harmC n = Re(z^{n+1})`, `harmS n = Im(z^{n+1})` -/

def toZ (x : Space2) : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)

def harmC (n : ℕ) (x : Space2) : ℝ := (toZ x ^ (n + 1)).re
def harmS (n : ℕ) (x : Space2) : ℝ := (toZ x ^ (n + 1)).im

lemma toZ_contDiff : ContDiff ℝ ∞ toZ := by
  unfold toZ
  exact (Complex.ofRealCLM.contDiff.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff))

lemma harmC_contDiff (n : ℕ) : ContDiff ℝ ∞ (harmC n) :=
  Complex.reCLM.contDiff.comp (toZ_contDiff.pow (n + 1))

lemma harmS_contDiff (n : ℕ) : ContDiff ℝ ∞ (harmS n) :=
  Complex.imCLM.contDiff.comp (toZ_contDiff.pow (n + 1))

private lemma hasFDerivAt_toZ (x : Space2) :
    HasFDerivAt toZ
      (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) +
       Complex.I • (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ))) x := by
  have h0 : HasFDerivAt (fun y : Space2 => (y 0 : ℂ))
      (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Space2 => Complex.I * (y 1 : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).hasFDerivAt).const_smul Complex.I
  exact h0.add h1

lemma partial2_toZ_pow (k : ℕ) (x : Space2) :
    partial2 0 (fun y => toZ y ^ (k + 1)) x = ((k + 1 : ℕ) : ℂ) * toZ x ^ k ∧
    partial2 1 (fun y => toZ y ^ (k + 1)) x = Complex.I * (((k + 1 : ℕ) : ℂ) * toZ x ^ k) := by
  have hfd := (hasFDerivAt_toZ x).pow (k + 1)
  have hev (i : Fin 2) : partial2 i (fun y => toZ y ^ (k + 1)) x =
      ((k + 1 : ℕ) : ℂ) • (toZ x ^ k * ((Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) +
       Complex.I • (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ))) (basis2 i))) := by
    unfold partial2
    rw [hfd.fderiv]; simp [smul_eq_mul]; ring_nf
  constructor
  · rw [hev 0]; simp [basis2, smul_eq_mul]
  · rw [hev 1]; simp [basis2, smul_eq_mul]; ring

lemma harmC_partials (n : ℕ) (x : Space2) :
    partial2 0 (harmC n) x = ((n + 1 : ℝ)) * (toZ x ^ n).re ∧
    partial2 1 (harmC n) x = -((n + 1 : ℝ)) * (toZ x ^ n).im := by
  have h1 := partial2_toZ_pow n x
  have hcomp (i : Fin 2) : partial2 i (harmC n) x = (partial2 i (fun y => toZ y ^ (n + 1)) x).re := by
    unfold partial2 harmC
    have hd := ((toZ_contDiff.pow (n + 1)).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) (Complex.reCLM.hasFDerivAt.comp x hd).fderiv
  rw [hcomp 0, hcomp 1, h1.1, h1.2]
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]; ring

lemma harmS_partials (n : ℕ) (x : Space2) :
    partial2 0 (harmS n) x = ((n + 1 : ℝ)) * (toZ x ^ n).im ∧
    partial2 1 (harmS n) x = ((n + 1 : ℝ)) * (toZ x ^ n).re := by
  have h1 := partial2_toZ_pow n x
  have hcomp (i : Fin 2) : partial2 i (harmS n) x = (partial2 i (fun y => toZ y ^ (n + 1)) x).im := by
    unfold partial2 harmS
    have hd := ((toZ_contDiff.pow (n + 1)).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) (Complex.imCLM.hasFDerivAt.comp x hd).fderiv
  rw [hcomp 0, hcomp 1, h1.1, h1.2]
  simp [Complex.mul_im, Complex.I_re, Complex.I_im]

lemma harmC_lap (n : ℕ) (x : Space2) : lap2R (harmC n) x = 0 := by
  unfold lap2R; rw [Fin.sum_univ_two]
  cases n with
  | zero =>
    have h0 : partial2 0 (harmC 0) = fun _ => (1 : ℝ) := funext fun y => by rw [(harmC_partials 0 y).1]; simp
    have h1 : partial2 1 (harmC 0) = fun _ => (0 : ℝ) := funext fun y => by rw [(harmC_partials 0 y).2]; simp
    rw [h0, h1]; simp [partial2]
  | succ k =>
    have h0 : partial2 0 (harmC (k + 1)) = fun y => ((k + 2 : ℝ)) * harmC k y :=
      funext fun y => by rw [(harmC_partials (k + 1) y).1]; simp only [harmC, Nat.cast_add, Nat.cast_one]; ring
    have h1 : partial2 1 (harmC (k + 1)) = fun y => -((k + 2 : ℝ)) * harmS k y :=
      funext fun y => by rw [(harmC_partials (k + 1) y).2]; simp only [harmS, Nat.cast_add, Nat.cast_one]; ring
    rw [h0, h1]
    have hd0 : partial2 0 (fun y => ((k + 2 : ℝ)) * harmC k y) x = ((k + 2 : ℝ)) * partial2 0 (harmC k) x := by
      unfold partial2
      have h := (((harmC_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul ((k + 2 : ℝ))).fderiv
      rw [h]; simp
    have hd1 : partial2 1 (fun y => -((k + 2 : ℝ)) * harmS k y) x = -((k + 2 : ℝ)) * partial2 1 (harmS k) x := by
      unfold partial2
      have h := (((harmS_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul (-((k + 2 : ℝ)))).fderiv
      rw [h]; simp
    rw [hd0, hd1, (harmC_partials k x).1, (harmS_partials k x).2]; ring

lemma harmS_lap (n : ℕ) (x : Space2) : lap2R (harmS n) x = 0 := by
  unfold lap2R; rw [Fin.sum_univ_two]
  cases n with
  | zero =>
    have h0 : partial2 0 (harmS 0) = fun _ => (0 : ℝ) := funext fun y => by rw [(harmS_partials 0 y).1]; simp
    have h1 : partial2 1 (harmS 0) = fun _ => (1 : ℝ) := funext fun y => by rw [(harmS_partials 0 y).2]; simp
    rw [h0, h1]; simp [partial2]
  | succ k =>
    have h0 : partial2 0 (harmS (k + 1)) = fun y => ((k + 2 : ℝ)) * harmS k y :=
      funext fun y => by rw [(harmS_partials (k + 1) y).1]; simp only [harmS, Nat.cast_add, Nat.cast_one]; ring
    have h1 : partial2 1 (harmS (k + 1)) = fun y => ((k + 2 : ℝ)) * harmC k y :=
      funext fun y => by rw [(harmS_partials (k + 1) y).2]; simp only [harmC, Nat.cast_add, Nat.cast_one]; ring
    rw [h0, h1]
    have hd0 : partial2 0 (fun y => ((k + 2 : ℝ)) * harmS k y) x = ((k + 2 : ℝ)) * partial2 0 (harmS k) x := by
      unfold partial2
      have h := (((harmS_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul ((k + 2 : ℝ))).fderiv
      rw [h]; simp
    have hd1 : partial2 1 (fun y => ((k + 2 : ℝ)) * harmC k y) x = ((k + 2 : ℝ)) * partial2 1 (harmC k) x := by
      unfold partial2
      have h := (((harmC_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul ((k + 2 : ℝ))).fderiv
      rw [h]; simp
    rw [hd0, hd1, (harmS_partials k x).1, (harmC_partials k x).2]; ring

lemma harmC_euler (n : ℕ) (x : Space2) :
    x 0 * partial2 0 (harmC n) x + x 1 * partial2 1 (harmC n) x = ((n + 1 : ℝ)) * harmC n x := by
  rw [(harmC_partials n x).1, (harmC_partials n x).2]
  unfold harmC
  rw [pow_succ', Complex.mul_re]
  simp only [toZ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
  ring

lemma harmS_euler (n : ℕ) (x : Space2) :
    x 0 * partial2 0 (harmS n) x + x 1 * partial2 1 (harmS n) x = ((n + 1 : ℝ)) * harmS n x := by
  rw [(harmS_partials n x).1, (harmS_partials n x).2]
  unfold harmS
  rw [pow_succ', Complex.mul_im]
  simp only [toZ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
  ring

lemma toZ_diskPt (r θ : ℝ) : toZ (diskPt r θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  unfold toZ diskPt mkSpace2
  rw [Complex.exp_mul_I]
  simp [Complex.ofReal_mul]; ring

lemma harmC_bdry (n : ℕ) (θ : ℝ) : harmC n (diskPt 1 θ) = Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
  unfold harmC
  rw [toZ_diskPt, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
  have he : ((n + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = ((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
  ring

lemma harmS_bdry (n : ℕ) (θ : ℝ) : harmS n (diskPt 1 θ) = Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
  unfold harmS
  rw [toZ_diskPt, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
  have he : ((n + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = ((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
  ring

/-! ## 2. Orthonormal Harmonic Gradient Basis & 1D Parseval Orthogonality -/

lemma grad2R_contDiff {f : Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    ContDiffOn ℝ ∞ (fun x => mkSpace2 (fderivWithin ℝ f ClosedDisk x (basis2 0))
      (fderivWithin ℝ f ClosedDisk x (basis2 1))) ClosedDisk := by
  have hd (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ f ClosedDisk x (basis2 i)) ClosedDisk :=
    (hf.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have he : (fun x => mkSpace2 (fderivWithin ℝ f ClosedDisk x (basis2 0))
      (fderivWithin ℝ f ClosedDisk x (basis2 1))) =
      fun x => fderivWithin ℝ f ClosedDisk x (basis2 0) • basis2 0 +
        fderivWithin ℝ f ClosedDisk x (basis2 1) • basis2 1 := by
    funext x; ext i; fin_cases i <;> simp [mkSpace2, basis2]
  rw [he]; exact ((hd 0).smul contDiffOn_const).add ((hd 1).smul contDiffOn_const)

lemma grad2R_contDiff_global {f : Space2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (grad2R f) := by
  have hd (i : Fin 2) : ContDiff ℝ ∞ (partial2 i f) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have he : grad2R f = fun x => partial2 0 f x • basis2 0 + partial2 1 f x • basis2 1 := by
    funext x; ext i; fin_cases i <;> simp [grad2R, mkSpace2, basis2]
  rw [he]; exact ((hd 0).smul contDiff_const).add ((hd 1).smul contDiff_const)

/-- For `u` smooth on `ClosedDisk` with `div2R u = 0` and `p` smooth on `ClosedDisk`:
`∫_D ⟨u, ∇p⟩ = ∫_0^{2π} p(1, θ) * (cos θ u₀ + sin θ u₁)(1, θ) dθ`. -/
lemma disk_inner_divFree_grad {u : Space2 → Space2} {p : Space2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ClosedDisk) (hdiv : ∀ x ∈ Disk, div2R u x = 0)
    (hp : ContDiffOn ℝ ∞ p ClosedDisk) :
    ∫ x in Disk, inner ℝ (u x) (grad2R p x) =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        p (diskPt 1 θ) * (Real.cos θ * u (diskPt 1 θ) 0 + Real.sin θ * u (diskPt 1 θ) 1) := by
  let V : Space2 → Space2 := fun x => p x • u x
  have hV : ContDiffOn ℝ ∞ V ClosedDisk := hp.smul hu
  have hdivV : ∀ x ∈ Disk, div2R V x = inner ℝ (u x) (grad2R p x) := fun x hx => by
    have hopen := disk_isOpen.mem_nhds hx
    have hdp := ((hp.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
    have hdu (i : Fin 2) : DifferentiableAt ℝ (fun y => u y i) x :=
      (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hu.mono disk_sub_closed)).contDiffAt hopen).differentiableAt (by simp)
    unfold div2R
    have hterm (i : Fin 2) : partial2 i (fun y => V y i) x = partial2 i p x * u x i + p x * partial2 i (fun y => u y i) x := by
      have he : (fun y => V y i) = fun y => p y * u y i := by funext y; simp [V]
      rw [he]; unfold partial2
      rw [fderiv_fun_mul hdp (hdu i)]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hz : ∑ i : Fin 2, partial2 i (fun y => u y i) x = 0 := hdiv x hx
    rw [hz, mul_zero, add_zero, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [grad2R, mkSpace2, mul_comm]
  rw [← setIntegral_congr_fun disk_isOpen.measurableSet hdivV, disk_div_theorem hV]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  simp only [V, PiLp.smul_apply, smul_eq_mul]; ring

/-- Normalized harmonic gradient basis elements in `DiskSlice = Lp Space2 2 diskMeasure`. -/
def eHarmCFn (n : ℕ) (x : Space2) : Space2 :=
  (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ • grad2R (harmC n) x

def eHarmSFn (n : ℕ) (x : Space2) : Space2 :=
  (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ • grad2R (harmS n) x

lemma eHarmCFn_contDiff (n : ℕ) : ContDiff ℝ ∞ (eHarmCFn n) := by
  unfold eHarmCFn
  exact (contDiff_const (c := (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹)).smul (grad2R_contDiff_global (harmC_contDiff n))

lemma eHarmSFn_contDiff (n : ℕ) : ContDiff ℝ ∞ (eHarmSFn n) := by
  unfold eHarmSFn
  exact (contDiff_const (c := (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹)).smul (grad2R_contDiff_global (harmS_contDiff n))

def eHarmC (n : ℕ) : DiskSlice := (disk_memLp_two (eHarmCFn_contDiff n).continuous.continuousOn).toLp (eHarmCFn n)
def eHarmS (n : ℕ) : DiskSlice := (disk_memLp_two (eHarmSFn_contDiff n).continuous.continuousOn).toLp (eHarmSFn n)

/-- Elementary trigonometric orthogonality on `(0, 2π)`. -/
private lemma trig_ortho_cos_cos (m n : ℕ) :
    ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) =
      if m = n then Real.pi else 0 := by
  have hint_cos (k : ℕ) (hk : 0 < k) : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.cos ((k : ℝ) * θ) = 0 := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => (k : ℝ)⁻¹ * Real.sin ((k : ℝ) * θ))
      (f' := fun θ => Real.cos ((k : ℝ) * θ))
      (fun θ _ => by
        have h1 := ((hasDerivAt_id' θ).const_mul (k : ℝ)).sin.const_mul (k : ℝ)⁻¹
        refine h1.congr_deriv ?_; simp only [mul_one]; field_simp [hk0])
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * Real.pi))
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc, mul_zero, Real.sin_zero, mul_zero, sub_zero,
      show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero]
  have hprod : ∀ θ, Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ) +
        Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)) := fun θ => by
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hprod]
  rw [integral_const_mul, integral_add
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  have hsum_zero : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ) = 0 := by
    have he : (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) = ((m + n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [he]; exact hint_cos (m + n + 2) (by omega)
  rw [hsum_zero, add_zero]
  split_ifs with hmn
  · subst hmn; simp [Measure.real, Real.volume_Ioo, Real.pi_pos.le]
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have he : (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = -((n - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hlt.le]; push_cast; ring
      rw [he]; simp_rw [neg_mul, Real.cos_neg]
      rw [hint_cos (n - m) (Nat.sub_pos_of_lt hlt), mul_zero]
    · have he : (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = ((m - n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hgt.le]; push_cast; ring
      rw [he, hint_cos (m - n) (Nat.sub_pos_of_lt hgt), mul_zero]

private lemma trig_ortho_sin_sin (m n : ℕ) :
    ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
      if m = n then Real.pi else 0 := by
  have hint_cos (k : ℕ) (hk : 0 < k) : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.cos ((k : ℝ) * θ) = 0 := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => (k : ℝ)⁻¹ * Real.sin ((k : ℝ) * θ))
      (f' := fun θ => Real.cos ((k : ℝ) * θ))
      (fun θ _ => by
        have h1 := ((hasDerivAt_id' θ).const_mul (k : ℝ)).sin.const_mul (k : ℝ)⁻¹
        refine h1.congr_deriv ?_; simp only [mul_one]; field_simp [hk0])
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * Real.pi))
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc, mul_zero, Real.sin_zero, mul_zero, sub_zero,
      show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero]
  have hprod : ∀ θ, Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ) -
        Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)) := fun θ => by
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hprod]
  rw [integral_const_mul, integral_sub
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  have hsum_zero : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ) = 0 := by
    have he : (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) = ((m + n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [he]; exact hint_cos (m + n + 2) (by omega)
  rw [hsum_zero, sub_zero]
  split_ifs with hmn
  · subst hmn; simp [Measure.real, Real.volume_Ioo, Real.pi_pos.le]
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have he : (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = -((n - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hlt.le]; push_cast; ring
      rw [he]; simp_rw [neg_mul, Real.cos_neg]
      rw [hint_cos (n - m) (Nat.sub_pos_of_lt hlt), mul_zero]
    · have he : (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = ((m - n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hgt.le]; push_cast; ring
      rw [he, hint_cos (m - n) (Nat.sub_pos_of_lt hgt), mul_zero]

private lemma trig_ortho_cos_sin (m n : ℕ) :
    ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) = 0 := by
  have hint_sin (k : ℕ) (hk : 0 < k) : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.sin ((k : ℝ) * θ) = 0 := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => -((k : ℝ)⁻¹ * Real.cos ((k : ℝ) * θ)))
      (f' := fun θ => Real.sin ((k : ℝ) * θ))
      (fun θ _ => by
        have h1 := (((hasDerivAt_id' θ).const_mul (k : ℝ)).cos.const_mul (k : ℝ)⁻¹).neg
        refine h1.congr_deriv ?_; simp only [mul_one]; field_simp [hk0])
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * Real.pi))
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc, mul_zero, Real.cos_zero, Real.cos_nat_mul_two_pi, sub_self]
  have hprod : ∀ θ, Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.sin ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ) -
        Real.sin ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ)) := fun θ => by
    rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
  simp_rw [hprod]
  rw [integral_const_mul, integral_sub
    ((by fun_prop : Continuous fun θ : ℝ => Real.sin ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((by fun_prop : Continuous fun θ : ℝ => Real.sin ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  have h1 : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.sin ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ) = 0 := by
    have he : (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) = ((m + n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [he]; exact hint_sin (m + n + 2) (by omega)
  have h2 : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Real.sin ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ) = 0 := by
    by_cases hmn : m = n
    · subst hmn; simp
    · rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have he : (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = -((n - m : ℕ) : ℝ) := by
          rw [Nat.cast_sub hlt.le]; push_cast; ring
        rw [he]; simp_rw [neg_mul, Real.sin_neg, integral_neg]
        rw [hint_sin (n - m) (Nat.sub_pos_of_lt hlt), neg_zero]
      · have he : (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = ((m - n : ℕ) : ℝ) := by
          rw [Nat.cast_sub hgt.le]; push_cast; ring
        rw [he, hint_sin (m - n) (Nat.sub_pos_of_lt hgt)]
  rw [h1, h2, sub_zero, mul_zero]

/-- Orthonormality of `{eHarmC n, eHarmS n}` in `DiskSlice`! -/
theorem eHarm_orthonormal :
    (∀ m n, inner ℝ (eHarmC m) (eHarmC n) = if m = n then 1 else 0) ∧
    (∀ m n, inner ℝ (eHarmS m) (eHarmS n) = if m = n then 1 else 0) ∧
    (∀ m n, inner ℝ (eHarmC m) (eHarmS n) = 0) := by
  have hdivC (k : ℕ) : ∀ x ∈ Disk, div2R (grad2R (harmC k)) x = 0 := fun x _ => by
    have he : div2R (grad2R (harmC k)) x = lap2R (harmC k) x := by
      unfold div2R lap2R grad2R; rw [Fin.sum_univ_two, Fin.sum_univ_two]; rfl
    rw [he, harmC_lap]
  have hdivS (k : ℕ) : ∀ x ∈ Disk, div2R (grad2R (harmS k)) x = 0 := fun x _ => by
    have he : div2R (grad2R (harmS k)) x = lap2R (harmS k) x := by
      unfold div2R lap2R grad2R; rw [Fin.sum_univ_two, Fin.sum_univ_two]; rfl
    rw [he, harmS_lap]
  have hin (f g : Space2 → Space2) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      inner ℝ ((disk_memLp_two hf.continuous.continuousOn).toLp f)
        ((disk_memLp_two hg.continuous.continuousOn).toLp g) =
      ∫ x in Disk, inner ℝ (f x) (g x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(disk_memLp_two hf.continuous.continuousOn).coeFn_toLp,
      (disk_memLp_two hg.continuous.continuousOn).coeFn_toLp] with x h1 h2
    rw [h1, h2]
  refine ⟨fun m n => ?_, fun m n => ?_, fun m n => ?_⟩
  · rw [eHarmC, eHarmC, hin _ _ (eHarmCFn_contDiff m) (eHarmCFn_contDiff n)]
    simp only [eHarmCFn, real_inner_smul_left, real_inner_smul_right, integral_const_mul]
    rw [disk_inner_divFree_grad (grad2R_contDiff_global (harmC_contDiff m)).contDiffOn (hdivC m) (harmC_contDiff n).contDiffOn]
    have hbdry (θ : ℝ) : harmC n (diskPt 1 θ) * (Real.cos θ * grad2R (harmC m) (diskPt 1 θ) 0 +
        Real.sin θ * grad2R (harmC m) (diskPt 1 θ) 1) =
        ((m + 1 : ℕ) : ℝ) * (Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) := by
      have he := harmC_euler m (diskPt 1 θ)
      have h0 : diskPt 1 θ 0 = Real.cos θ := by simp [diskPt, mkSpace2]
      have h1 : diskPt 1 θ 1 = Real.sin θ := by simp [diskPt, mkSpace2]
      rw [h0, h1] at he
      change harmC n (diskPt 1 θ) * (Real.cos θ * partial2 0 (harmC m) (diskPt 1 θ) +
        Real.sin θ * partial2 1 (harmC m) (diskPt 1 θ)) = _
      rw [he, harmC_bdry, harmC_bdry]; push_cast; ring
    simp_rw [hbdry]; rw [integral_const_mul, trig_ortho_cos_cos]
    split_ifs with hmn
    · subst hmn
      have hpos : 0 < Real.pi * ((m + 1 : ℕ) : ℝ) := by positivity
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le]
      field_simp [hpos.ne']
    · ring
  · rw [eHarmS, eHarmS, hin _ _ (eHarmSFn_contDiff m) (eHarmSFn_contDiff n)]
    simp only [eHarmSFn, real_inner_smul_left, real_inner_smul_right, integral_const_mul]
    rw [disk_inner_divFree_grad (grad2R_contDiff_global (harmS_contDiff m)).contDiffOn (hdivS m) (harmS_contDiff n).contDiffOn]
    have hbdry (θ : ℝ) : harmS n (diskPt 1 θ) * (Real.cos θ * grad2R (harmS m) (diskPt 1 θ) 0 +
        Real.sin θ * grad2R (harmS m) (diskPt 1 θ) 1) =
        ((m + 1 : ℕ) : ℝ) * (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) := by
      have he := harmS_euler m (diskPt 1 θ)
      have h0 : diskPt 1 θ 0 = Real.cos θ := by simp [diskPt, mkSpace2]
      have h1 : diskPt 1 θ 1 = Real.sin θ := by simp [diskPt, mkSpace2]
      rw [h0, h1] at he
      change harmS n (diskPt 1 θ) * (Real.cos θ * partial2 0 (harmS m) (diskPt 1 θ) +
        Real.sin θ * partial2 1 (harmS m) (diskPt 1 θ)) = _
      rw [he, harmS_bdry, harmS_bdry]; push_cast; ring
    simp_rw [hbdry]; rw [integral_const_mul, trig_ortho_sin_sin]
    split_ifs with hmn
    · subst hmn
      have hpos : 0 < Real.pi * ((m + 1 : ℕ) : ℝ) := by positivity
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le]
      field_simp [hpos.ne']
    · ring
  · rw [eHarmC, eHarmS, hin _ _ (eHarmCFn_contDiff m) (eHarmSFn_contDiff n)]
    simp only [eHarmCFn, eHarmSFn, real_inner_smul_left, real_inner_smul_right, integral_const_mul]
    rw [disk_inner_divFree_grad (grad2R_contDiff_global (harmC_contDiff m)).contDiffOn (hdivC m) (harmS_contDiff n).contDiffOn]
    have hbdry (θ : ℝ) : harmS n (diskPt 1 θ) * (Real.cos θ * grad2R (harmC m) (diskPt 1 θ) 0 +
        Real.sin θ * grad2R (harmC m) (diskPt 1 θ) 1) =
        ((m + 1 : ℕ) : ℝ) * (Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) := by
      have he := harmC_euler m (diskPt 1 θ)
      have h0 : diskPt 1 θ 0 = Real.cos θ := by simp [diskPt, mkSpace2]
      have h1 : diskPt 1 θ 1 = Real.sin θ := by simp [diskPt, mkSpace2]
      rw [h0, h1] at he
      change harmS n (diskPt 1 θ) * (Real.cos θ * partial2 0 (harmC m) (diskPt 1 θ) +
        Real.sin θ * partial2 1 (harmC m) (diskPt 1 θ)) = _
      rw [he, harmC_bdry, harmS_bdry]; push_cast; ring
    simp_rw [hbdry]; rw [integral_const_mul, trig_ortho_cos_sin]; ring

/-- Real 1D Parseval identity on `(0, 2π)` for continuous functions `f, g` with `∫ f = 0`. -/
lemma real_parseval_circle {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hg : ContinuousOn g (Icc 0 (2 * Real.pi)))
    (hf0 : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ = 0) :
    HasSum (fun n : ℕ => Real.pi⁻¹ *
      ((∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) *
       (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), g θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) +
       (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) *
       (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), g θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ))))
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ * g θ) := by
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Apply `hasSum_sq_fourierCoeffOn` to `h = f + g` and `h = f - g` and polarize!
  have hsq (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 (2 * Real.pi))) :
      HasSum (fun n : ℕ => Real.pi⁻¹ *
        ((∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) ^ 2 +
         (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) ^ 2))
        ((∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ ^ 2) - (2 * Real.pi)⁻¹ * (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ) ^ 2) := by
    have hr : (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) = volume.restrict (Ioo 0 (2 * Real.pi)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have hL : MemLp (fun θ => (h θ : ℂ)) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
      rw [hr]
      have hmeas : AEStronglyMeasurable (fun θ => (h θ : ℂ)) (volume.restrict (Ioo 0 (2 * Real.pi))) :=
        (Complex.continuous_ofReal.comp_continuousOn (hh.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      exact ((hh.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self |>.congr
        (ae_of_all _ fun θ => by simp [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hs := hasSum_sq_fourierCoeffOn (a := 0) (b := 2 * Real.pi) hT hL
    have hc (k : ℤ) : fourierCoeffOn hT (fun θ => (h θ : ℂ)) k =
        ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          (h θ : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ)) := by
      rw [fourierCoeffOn_eq_integral, sub_zero, one_div, intervalIntegral.integral_of_le hT.le, hr]
      congr 1; apply integral_congr_ae; filter_upwards with θ
      rw [wave_fourier hT k θ, smul_eq_mul, mul_comm, div_self hT.ne', one_mul]
    have hnorm_k (k : ℤ) : ‖fourierCoeffOn hT (fun θ => (h θ : ℂ)) k‖ ^ 2 =
        (2 * Real.pi)⁻¹ ^ 2 *
          ((∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ * Real.cos ((k : ℝ) * θ)) ^ 2 +
           (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ * Real.sin ((k : ℝ) * θ)) ^ 2) := by
      rw [hc k, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
      congr 1
      have hre : (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (h θ : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ))).re =
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ * Real.cos ((k : ℝ) * θ) := by
        have hint : IntegrableOn (fun θ => (h θ : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ))) (Ioo 0 (2 * Real.pi)) :=
          (((Complex.continuous_ofReal.comp_continuousOn hh).mul (by fun_prop : Continuous fun θ : ℝ =>
            Complex.exp (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ))).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        change Complex.reCLM (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (h θ : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ))) = _
        rw [← Complex.reCLM.integral_comp_comm hint]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        have he : -Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) = (-((k : ℝ) * θ) : ℝ) * Complex.I := by push_cast; ring
        rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
        ring
      have him : (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (h θ : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ))).im =
          -(∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ * Real.sin ((k : ℝ) * θ)) := by
        have hint : IntegrableOn (fun θ => (h θ : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ))) (Ioo 0 (2 * Real.pi)) :=
          (((Complex.continuous_ofReal.comp_continuousOn hh).mul (by fun_prop : Continuous fun θ : ℝ =>
            Complex.exp (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ))).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        change Complex.imCLM (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (h θ : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ))) = _
        rw [← Complex.imCLM.integral_comp_comm hint, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        have he : -Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) = (-((k : ℝ) * θ) : ℝ) * Complex.I := by push_cast; ring
        rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.imCLM_apply, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
        ring
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    have hs_mul := hs.mul_left (2 * Real.pi)
    have hrhs_eq : (2 * Real.pi) * ((2 * Real.pi - 0)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(h θ : ℂ)‖ ^ 2) =
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ ^ 2 := by
      rw [sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul,
        intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => by simp [Complex.norm_real, Real.norm_eq_abs]
    rw [hrhs_eq] at hs_mul
    -- Split `ℤ` into `0`, `+(n+1)`, `-(n+1)`!
    let a : ℤ → ℝ := fun k => (2 * Real.pi) * ‖fourierCoeffOn hT (fun θ => (h θ : ℂ)) k‖ ^ 2
    have ha_symm (n : ℕ) : a (-((n + 1 : ℕ) : ℤ)) = a ((n + 1 : ℕ) : ℤ) := by
      dsimp only [a]; rw [hnorm_k, hnorm_k]; push_cast
      simp_rw [neg_mul, Real.cos_neg, Real.sin_neg, mul_neg, integral_neg, neg_sq]
    have ha0 : a 0 = (2 * Real.pi)⁻¹ * (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ) ^ 2 := by
      dsimp only [a]; rw [hnorm_k]; simp [sq]; field_simp [hT.ne']
    have hsplit : HasSum (fun n : ℕ => a ((n + 1 : ℕ) : ℤ) + a (-((n + 1 : ℕ) : ℤ)))
        ((∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ ^ 2) - a 0) := by
      have hpos_sum : Summable (fun n : ℕ => a ((n + 1 : ℕ) : ℤ)) :=
        hs_mul.summable.comp_injective fun _ _ h => by omega
      have hneg_sum : Summable (fun n : ℕ => a (-((n + 1 : ℕ) : ℤ))) :=
        hs_mul.summable.comp_injective fun _ _ h => by omega
      have htot := (hpos_sum.hasSum.add hneg_sum.hasSum)
      have heq_tot : (∑' n : ℕ, a ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, a (-((n + 1 : ℕ) : ℤ))) =
          (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ ^ 2) - a 0 := by
        have hts := hs_mul.tsum_eq
        have h0 := (hs_mul.summable.comp_injective Nat.cast_injective).tsum_eq_zero_add
        dsimp only [Function.comp_apply] at h0
        rw [tsum_of_nat_of_neg_add_one (f := a) (hs_mul.summable.comp_injective Nat.cast_injective)
          (hs_mul.summable.comp_injective fun _ _ h => by omega), h0] at hts
        simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hts
        have hrew : (∑' n : ℕ, a (-((n : ℤ) + 1))) = ∑' n : ℕ, a (-((n + 1 : ℕ) : ℤ)) :=
          tsum_congr fun n => by simp only [Nat.cast_add, Nat.cast_one]
        have hrew2 : (∑' n : ℕ, a ((n : ℤ) + 1)) = ∑' n : ℕ, a ((n + 1 : ℕ) : ℤ) :=
          tsum_congr fun n => by simp only [Nat.cast_add, Nat.cast_one]
        rw [hrew, hrew2] at hts; linarith
      rwa [heq_tot] at htot
    rw [ha0] at hsplit
    refine hsplit.congr_fun fun n => ?_
    rw [ha_symm n]; dsimp only [a]; rw [hnorm_k]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  -- Polarize `hsq (f + g)` and `hsq (f - g)`!
  have hplus := hsq (fun θ => f θ + g θ) (hf.add hg)
  have hminus := hsq (fun θ => f θ - g θ) (hf.sub hg)
  have hsub := (hplus.sub hminus).mul_left (1 / 4 : ℝ)
  have hf_int : IntegrableOn f (Ioo 0 (2 * Real.pi)) := (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hg_int : IntegrableOn g (Ioo 0 (2 * Real.pi)) := (hg.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hfg_int : IntegrableOn (fun θ => f θ * g θ) (Ioo 0 (2 * Real.pi)) :=
    ((hf.mul hg).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hf2_int : IntegrableOn (fun θ => f θ ^ 2) (Ioo 0 (2 * Real.pi)) :=
    ((hf.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hg2_int : IntegrableOn (fun θ => g θ ^ 2) (Ioo 0 (2 * Real.pi)) :=
    ((hg.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hrhs : (1 / 4 : ℝ) * (((∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ + g θ) ^ 2) -
        (2 * Real.pi)⁻¹ * (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ + g θ)) ^ 2) -
      ((∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ - g θ) ^ 2) -
        (2 * Real.pi)⁻¹ * (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ - g θ)) ^ 2)) =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ * g θ := by
    rw [integral_add hf_int hg_int, integral_sub hf_int hg_int, hf0, zero_add, zero_sub, neg_sq]
    have hdiff : (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ + g θ) ^ 2) -
        (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ - g θ) ^ 2) =
        4 * ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ * g θ := by
      have hp_i : IntegrableOn (fun θ => (f θ + g θ) ^ 2) (Ioo 0 (2 * Real.pi)) :=
        (((hf.add hg).pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hm_i : IntegrableOn (fun θ => (f θ - g θ) ^ 2) (Ioo 0 (2 * Real.pi)) :=
        (((hf.sub hg).pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [← integral_sub hp_i hm_i, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => by ring
    linarith
  rw [hrhs] at hsub
  refine hsub.congr_fun fun n => ?_
  have hc_i (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 (2 * Real.pi))) :
      IntegrableOn (fun θ => h θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) (Ioo 0 (2 * Real.pi)) :=
    ((hh.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hs_i (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 (2 * Real.pi))) :
      IntegrableOn (fun θ => h θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) (Ioo 0 (2 * Real.pi)) :=
    ((hh.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hac : (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ + g θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) =
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) +
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), g θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) := by
    rw [← integral_add (hc_i f hf) (hc_i g hg)]; exact setIntegral_congr_fun measurableSet_Ioo fun θ _ => by ring
  have hsc : (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ - g θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) =
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) -
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), g θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) := by
    rw [← integral_sub (hc_i f hf) (hc_i g hg)]; exact setIntegral_congr_fun measurableSet_Ioo fun θ _ => by ring
  have has : (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ + g θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) =
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) +
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), g θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) := by
    rw [← integral_add (hs_i f hf) (hs_i g hg)]; exact setIntegral_congr_fun measurableSet_Ioo fun θ _ => by ring
  have hss : (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), (f θ - g θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) =
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) -
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), g θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) := by
    rw [← integral_sub (hs_i f hf) (hs_i g hg)]; exact setIntegral_congr_fun measurableSet_Ioo fun θ _ => by ring
  rw [hac, hsc, has, hss]; ring

/-! ## 3. Harmonic Projection `harmProj` & 2D Leray Projection `diskLeray` on `DiskSlice` -/

def harmPartial (u : DiskSlice) (N : ℕ) : DiskSlice :=
  ∑ n ∈ Finset.range N, (inner ℝ u (eHarmC n) • eHarmC n + inner ℝ u (eHarmS n) • eHarmS n)

def harmPot (u : DiskSlice) (N : ℕ) (x : Space2) : ℝ :=
  ∑ n ∈ Finset.range N, (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ *
    (inner ℝ u (eHarmC n) * harmC n x + inner ℝ u (eHarmS n) * harmS n x)

def harmAntideriv (u : DiskSlice) (N : ℕ) (x : Space2) : ℝ :=
  ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹) *
    (inner ℝ u (eHarmC n) * harmC n x + inner ℝ u (eHarmS n) * harmS n x)

lemma harmPartial_inner_orth (u : DiskSlice) (N : ℕ) :
    inner ℝ (u - harmPartial u N) (harmPartial u N) = 0 ∧
    ‖harmPartial u N‖ ^ 2 = ∑ n ∈ Finset.range N, (inner ℝ u (eHarmC n) ^ 2 + inner ℝ u (eHarmS n) ^ 2) := by
  obtain ⟨hCC, hSS, hCS⟩ := eHarm_orthonormal
  have hSC (m n : ℕ) : inner ℝ (eHarmS m) (eHarmC n) = 0 := by rw [real_inner_comm, hCS]
  have hC_in (k : ℕ) (hk : k < N) : inner ℝ (harmPartial u N) (eHarmC k) = inner ℝ u (eHarmC k) := by
    unfold harmPartial
    simp only [sum_inner, inner_add_left, real_inner_smul_left, hCC, hSC, mul_zero, add_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  have hS_in (k : ℕ) (hk : k < N) : inner ℝ (harmPartial u N) (eHarmS k) = inner ℝ u (eHarmS k) := by
    unfold harmPartial
    simp only [sum_inner, inner_add_left, real_inner_smul_left, hSS, hCS, mul_zero, zero_add]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  have hnorm : ‖harmPartial u N‖ ^ 2 = ∑ n ∈ Finset.range N, (inner ℝ u (eHarmC n) ^ 2 + inner ℝ u (eHarmS n) ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => enter [2, n]; rw [sq, sq]
    conv_lhs => rhs; unfold harmPartial
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hC_in k (Finset.mem_range.mp hk), hS_in k (Finset.mem_range.mp hk)]
  have horth : inner ℝ (u - harmPartial u N) (harmPartial u N) = 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hnorm]
    conv_lhs => left; rhs; unfold harmPartial
    rw [inner_sum]
    have h1 : (∑ k ∈ Finset.range N, inner ℝ u (inner ℝ u (eHarmC k) • eHarmC k + inner ℝ u (eHarmS k) • eHarmS k)) =
        ∑ k ∈ Finset.range N, (inner ℝ u (eHarmC k) ^ 2 + inner ℝ u (eHarmS k) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
    rw [h1, sub_self]
  exact ⟨horth, hnorm⟩

lemma harmPartial_bessel (u : DiskSlice) :
    Summable (fun n : ℕ => inner ℝ u (eHarmC n) ^ 2 + inner ℝ u (eHarmS n) ^ 2) := by
  refine summable_of_sum_range_le (fun _ => by positivity) (c := ‖u‖ ^ 2) fun N => ?_
  obtain ⟨horth, hnorm⟩ := harmPartial_inner_orth u N
  have hpyth : ‖u‖ ^ 2 = ‖u - harmPartial u N‖ ^ 2 + ‖harmPartial u N‖ ^ 2 := by
    have : u = (u - harmPartial u N) + harmPartial u N := by abel
    conv_lhs => rw [this]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖u - harmPartial u N‖]

lemma harmPartial_cauchy (u : DiskSlice) : CauchySeq (harmPartial u) := by
  have hs := harmPartial_bessel u
  have hsum_c : CauchySeq (fun N => ∑ n ∈ Finset.range N, (inner ℝ u (eHarmC n) ^ 2 + inner ℝ u (eHarmS n) ^ 2)) :=
    hs.hasSum.tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at hsum_c ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hsum_c (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨K, fun m hm n hn => ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  have hdiff_sq : ‖harmPartial u n - harmPartial u m‖ ^ 2 =
      (∑ k ∈ Finset.range n, (inner ℝ u (eHarmC k) ^ 2 + inner ℝ u (eHarmS k) ^ 2)) -
      (∑ k ∈ Finset.range m, (inner ℝ u (eHarmC k) ^ 2 + inner ℝ u (eHarmS k) ^ 2)) := by
    obtain ⟨hCC, hSS, hCS⟩ := eHarm_orthonormal
    have hSC (a b : ℕ) : inner ℝ (eHarmS a) (eHarmC b) = 0 := by rw [real_inner_comm, hCS]
    have hsub : harmPartial u n - harmPartial u m =
        ∑ k ∈ Finset.Ico m n, (inner ℝ u (eHarmC k) • eHarmC k + inner ℝ u (eHarmS k) • eHarmS k) := by
      unfold harmPartial
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    have hsub_r : (∑ k ∈ Finset.range n, (inner ℝ u (eHarmC k) ^ 2 + inner ℝ u (eHarmS k) ^ 2)) -
        (∑ k ∈ Finset.range m, (inner ℝ u (eHarmC k) ^ 2 + inner ℝ u (eHarmS k) ^ 2)) =
        ∑ k ∈ Finset.Ico m n, (inner ℝ u (eHarmC k) ^ 2 + inner ℝ u (eHarmS k) ^ 2) := by
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    rw [hsub, hsub_r, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum]
    rw [Finset.sum_eq_single k]
    · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hCC, hSS, hCS, hSC, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]; ring
    · intro b _ hbk
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hCC, hSS, hCS, hSC, ite_eq_right (Ne.symm hbk), mul_zero, add_zero]
    · intro hk'; exact absurd hk hk'
  have hd := hK n hn m hm
  rw [Real.dist_eq, abs_of_nonneg (by
    rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    exact Finset.sum_nonneg fun _ _ => by positivity)] at hd
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [hdiff_sq]; exact hd)

/-- Harmonic gradient projection `harmProj u` and 2D Leray projection `diskLeray u = u - harmProj u` on `DiskSlice`. -/
def harmProj (u : DiskSlice) : DiskSlice := limUnder atTop (harmPartial u)
def diskLeray (u : DiskSlice) : DiskSlice := u - harmProj u

lemma harmPartial_tendsto (u : DiskSlice) : Tendsto (harmPartial u) atTop (𝓝 (harmProj u)) :=
  (cauchySeq_tendsto_of_complete (harmPartial_cauchy u)).choose_spec |> fun h => by
    unfold harmProj; exact tendsto_nhds_limUnder ⟨_, h⟩

lemma diskLeray_inner_harmProj (u : DiskSlice) : inner ℝ (diskLeray u) (harmProj u) = 0 := by
  have hlim : Tendsto (fun N => inner ℝ (u - harmPartial u N) (harmPartial u N)) atTop
      (𝓝 (inner ℝ (u - harmProj u) (harmProj u))) :=
    (tendsto_const_nhds.sub (harmPartial_tendsto u)).inner (harmPartial_tendsto u)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N => (harmPartial_inner_orth u N).1.symm)

lemma diskLeray_inner_self (u : DiskSlice) : inner ℝ u (diskLeray u) = ‖diskLeray u‖ ^ 2 := by
  have hu : u = diskLeray u + harmProj u := by unfold diskLeray; abel
  have heq : inner ℝ u (diskLeray u) = inner ℝ (diskLeray u + harmProj u) (diskLeray u) :=
    congrArg (fun z => inner ℝ z (diskLeray u)) hu
  rw [heq, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm (diskLeray u) (harmProj u), diskLeray_inner_harmProj, add_zero]

lemma diskLeray_norm_le (u : DiskSlice) : ‖diskLeray u‖ ≤ ‖u‖ := by
  have hu : u = diskLeray u + harmProj u := by unfold diskLeray; abel
  have hpyth : ‖u‖ ^ 2 = ‖diskLeray u‖ ^ 2 + ‖harmProj u‖ ^ 2 := by
    conv_lhs => rw [hu]; rw [norm_add_sq_real, diskLeray_inner_harmProj, mul_zero, add_zero]
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖harmProj u‖]) (norm_nonneg u)

/-- Every smooth divergence-free `v` vanishing on `∂D` is orthogonal to `harmProj u`,
so `inner ℝ v (diskLeray u) = inner ℝ v u`. -/
lemma inner_zeroBC_divFree_harmProj {v : Space2 → Space2}
    (hv : ContDiffOn ℝ ∞ v ClosedDisk) (hdiv : ∀ x ∈ Disk, div2R v x = 0)
    (hw : ∀ x : Space2, radSq2 x = 1 → v x = 0) (u : DiskSlice) :
    inner ℝ ((disk_memLp_two hv.continuousOn).toLp v) (harmProj u) = 0 := by
  let vL2 := (disk_memLp_two hv.continuousOn).toLp v
  have hzero_n (n : ℕ) : inner ℝ vL2 (eHarmC n) = 0 ∧ inner ℝ vL2 (eHarmS n) = 0 := by
    have hin (f : Space2 → Space2) (hf : ContDiff ℝ ∞ f) :
        inner ℝ vL2 ((disk_memLp_two hf.continuous.continuousOn).toLp f) = ∫ x in Disk, inner ℝ (v x) (f x) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(disk_memLp_two hv.continuousOn).coeFn_toLp,
        (disk_memLp_two hf.continuous.continuousOn).coeFn_toLp] with x h1 h2; rw [h1, h2]
    constructor
    · rw [eHarmC, hin _ (eHarmCFn_contDiff n)]
      simp only [eHarmCFn, real_inner_smul_right, integral_const_mul]
      rw [disk_inner_divFree_grad hv hdiv (harmC_contDiff n).contDiffOn]
      have hbd (θ : ℝ) : v (diskPt 1 θ) = 0 :=
        hw _ (by change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1; nlinarith [Real.sin_sq_add_cos_sq θ])
      simp [hbd]
    · rw [eHarmS, hin _ (eHarmSFn_contDiff n)]
      simp only [eHarmSFn, real_inner_smul_right, integral_const_mul]
      rw [disk_inner_divFree_grad hv hdiv (harmS_contDiff n).contDiffOn]
      have hbd (θ : ℝ) : v (diskPt 1 θ) = 0 :=
        hw _ (by change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1; nlinarith [Real.sin_sq_add_cos_sq θ])
      simp [hbd]
  have hzero_N (N : ℕ) : inner ℝ vL2 (harmPartial u N) = 0 := by
    unfold harmPartial; rw [inner_sum]
    exact Finset.sum_eq_zero fun k _ => by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, (hzero_n k).1, (hzero_n k).2]; ring
  have hlim : Tendsto (fun N => inner ℝ vL2 (harmPartial u N)) atTop (𝓝 (inner ℝ vL2 (harmProj u))) :=
    tendsto_const_nhds.inner (harmPartial_tendsto u)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N => (hzero_N N).symm)

/-- Key orthogonality: for smooth divergence-free `u` on `ClosedDisk`, `diskLeray uL2` is
orthogonal to `grad2R p` for EVERY smooth `p` on `ClosedDisk` (via 1D Parseval on `(0, 2π)`!). -/
theorem diskLeray_orth_grad {u : Space2 → Space2} {p : Space2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ClosedDisk) (hdiv : ∀ x ∈ Disk, div2R u x = 0)
    (hp : ContDiffOn ℝ ∞ p ClosedDisk) :
    inner ℝ (diskLeray ((disk_memLp_two hu.continuousOn).toLp u))
      ((disk_memLp_two (grad2R_contDiff hp).continuousOn).toLp
        (fun x => mkSpace2 (fderivWithin ℝ p ClosedDisk x (basis2 0)) (fderivWithin ℝ p ClosedDisk x (basis2 1)))) = 0 := by
  let uL2 := (disk_memLp_two hu.continuousOn).toLp u
  let gp_cl : Space2 → Space2 := fun x =>
    mkSpace2 (fderivWithin ℝ p ClosedDisk x (basis2 0)) (fderivWithin ℝ p ClosedDisk x (basis2 1))
  let gpL2 := (disk_memLp_two (grad2R_contDiff hp).continuousOn).toLp gp_cl
  have hgp_ae : ∀ᵐ x ∂diskMeasure, gpL2 x = grad2R p x := by
    filter_upwards [(disk_memLp_two (grad2R_contDiff hp).continuousOn).coeFn_toLp,
      ae_restrict_mem disk_isOpen.measurableSet] with x h1 hx
    rw [h1]; ext i
    fin_cases i <;> simp only [gp_cl, grad2R, mkSpace2, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, partial2]
    · exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 0))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))
    · exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 1))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))
  let ur : ℝ → ℝ := fun θ => Real.cos θ * u (diskPt 1 θ) 0 + Real.sin θ * u (diskPt 1 θ) 1
  let pb : ℝ → ℝ := fun θ => p (diskPt 1 θ)
  have hpt_c : Continuous (fun θ : ℝ => diskPt 1 θ) := by
    have he : (fun θ : ℝ => diskPt 1 θ) = fun θ => Real.cos θ • basis2 0 + Real.sin θ • basis2 1 := by
      funext θ; ext c; fin_cases c <;> simp [diskPt, mkSpace2, basis2]
    rw [he]; fun_prop
  have hpt_cl : MapsTo (fun θ : ℝ => diskPt 1 θ) (Icc (0 : ℝ) (2 * Real.pi)) ClosedDisk := fun θ _ => by
    change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 ≤ 1; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hur_c : ContinuousOn ur (Icc (0 : ℝ) (2 * Real.pi)) :=
    (Real.continuous_cos.continuousOn.mul
      (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hu.continuousOn).comp
        hpt_c.continuousOn hpt_cl)).add
    (Real.continuous_sin.continuousOn.mul
      (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hu.continuousOn).comp
        hpt_c.continuousOn hpt_cl))
  have hpb_c : ContinuousOn pb (Icc (0 : ℝ) (2 * Real.pi)) := hp.continuousOn.comp hpt_c.continuousOn hpt_cl
  have hur_zero : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ur θ = 0 := by
    rw [← disk_div_theorem hu]
    exact setIntegral_eq_zero_of_forall_eq_zero hdiv
  -- Compute `inner uL2 gpL2 = ∫ ur * pb`
  have hin_ug : inner ℝ uL2 gpL2 = ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ur θ * pb θ := by
    rw [L2.inner_def]
    have hcongr : (∫ x, inner ℝ (uL2 x) (gpL2 x) ∂diskMeasure) = ∫ x in Disk, inner ℝ (u x) (grad2R p x) := by
      refine integral_congr_ae ?_
      filter_upwards [(disk_memLp_two hu.continuousOn).coeFn_toLp, hgp_ae] with x h1 h2; rw [h1, h2]
    rw [hcongr, disk_inner_divFree_grad hu hdiv hp]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => by dsimp only [ur, pb]; ring
  -- Compute each mode `inner uL2 (eHarmC n) * inner (eHarmC n) gpL2 + ...`!
  have hterm_n (n : ℕ) :
      inner ℝ uL2 (eHarmC n) * inner ℝ (eHarmC n) gpL2 + inner ℝ uL2 (eHarmS n) * inner ℝ (eHarmS n) gpL2 =
      Real.pi⁻¹ *
        ((∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ur θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) *
         (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), pb θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) +
         (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ur θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) *
         (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), pb θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ))) := by
    have hdivC : ∀ x ∈ Disk, div2R (grad2R (harmC n)) x = 0 := fun x _ => by
      have : div2R (grad2R (harmC n)) x = lap2R (harmC n) x := by unfold div2R lap2R grad2R; rw [Fin.sum_univ_two, Fin.sum_univ_two]; rfl
      rw [this, harmC_lap]
    have hdivS : ∀ x ∈ Disk, div2R (grad2R (harmS n)) x = 0 := fun x _ => by
      have : div2R (grad2R (harmS n)) x = lap2R (harmS n) x := by unfold div2R lap2R grad2R; rw [Fin.sum_univ_two, Fin.sum_univ_two]; rfl
      rw [this, harmS_lap]
    have hc1 : inner ℝ uL2 (eHarmC n) =
        (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ * ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ur θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
      rw [eHarmC, L2.inner_def]
      have hcongr : (∫ x, inner ℝ (uL2 x) ((disk_memLp_two (eHarmCFn_contDiff n).continuous.continuousOn).toLp (eHarmCFn n) x) ∂diskMeasure) =
          (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ * ∫ x in Disk, inner ℝ (u x) (grad2R (harmC n) x) := by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [(disk_memLp_two hu.continuousOn).coeFn_toLp,
          (disk_memLp_two (eHarmCFn_contDiff n).continuous.continuousOn).coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp [eHarmCFn, real_inner_smul_right]
      rw [hcongr, disk_inner_divFree_grad hu hdiv (harmC_contDiff n).contDiffOn]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => by rw [harmC_bdry]; dsimp only [ur]; ring
    have hs1 : inner ℝ uL2 (eHarmS n) =
        (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ * ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ur θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
      rw [eHarmS, L2.inner_def]
      have hcongr : (∫ x, inner ℝ (uL2 x) ((disk_memLp_two (eHarmSFn_contDiff n).continuous.continuousOn).toLp (eHarmSFn n) x) ∂diskMeasure) =
          (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ * ∫ x in Disk, inner ℝ (u x) (grad2R (harmS n) x) := by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [(disk_memLp_two hu.continuousOn).coeFn_toLp,
          (disk_memLp_two (eHarmSFn_contDiff n).continuous.continuousOn).coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp [eHarmSFn, real_inner_smul_right]
      rw [hcongr, disk_inner_divFree_grad hu hdiv (harmS_contDiff n).contDiffOn]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => by rw [harmS_bdry]; dsimp only [ur]; ring
    have hc2 : inner ℝ (eHarmC n) gpL2 =
        (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ * ((n + 1 : ℕ) : ℝ) *
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), pb θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
      rw [eHarmC, L2.inner_def]
      have hcongr : (∫ x, inner ℝ ((disk_memLp_two (eHarmCFn_contDiff n).continuous.continuousOn).toLp (eHarmCFn n) x) (gpL2 x) ∂diskMeasure) =
          (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ * ∫ x in Disk, inner ℝ (grad2R (harmC n) x) (grad2R p x) := by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [(disk_memLp_two (eHarmCFn_contDiff n).continuous.continuousOn).coeFn_toLp, hgp_ae] with x h1 h2
        rw [h1, h2]; simp [eHarmCFn, real_inner_smul_left]
      rw [hcongr, disk_inner_divFree_grad (grad2R_contDiff_global (harmC_contDiff n)).contDiffOn hdivC hp, mul_assoc]
      congr 1; rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      have he := harmC_euler n (diskPt 1 θ)
      have h0 : diskPt 1 θ 0 = Real.cos θ := by simp [diskPt, mkSpace2]
      have h1 : diskPt 1 θ 1 = Real.sin θ := by simp [diskPt, mkSpace2]
      rw [h0, h1] at he
      change pb θ * (Real.cos θ * partial2 0 (harmC n) (diskPt 1 θ) + Real.sin θ * partial2 1 (harmC n) (diskPt 1 θ)) = _
      rw [he, harmC_bdry]; push_cast; ring
    have hs2 : inner ℝ (eHarmS n) gpL2 =
        (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ * ((n + 1 : ℕ) : ℝ) *
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), pb θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
      rw [eHarmS, L2.inner_def]
      have hcongr : (∫ x, inner ℝ ((disk_memLp_two (eHarmSFn_contDiff n).continuous.continuousOn).toLp (eHarmSFn n) x) (gpL2 x) ∂diskMeasure) =
          (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ * ∫ x in Disk, inner ℝ (grad2R (harmS n) x) (grad2R p x) := by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [(disk_memLp_two (eHarmSFn_contDiff n).continuous.continuousOn).coeFn_toLp, hgp_ae] with x h1 h2
        rw [h1, h2]; simp [eHarmSFn, real_inner_smul_left]
      rw [hcongr, disk_inner_divFree_grad (grad2R_contDiff_global (harmS_contDiff n)).contDiffOn hdivS hp, mul_assoc]
      congr 1; rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      have he := harmS_euler n (diskPt 1 θ)
      have h0 : diskPt 1 θ 0 = Real.cos θ := by simp [diskPt, mkSpace2]
      have h1 : diskPt 1 θ 1 = Real.sin θ := by simp [diskPt, mkSpace2]
      rw [h0, h1] at he
      change pb θ * (Real.cos θ * partial2 0 (harmS n) (diskPt 1 θ) + Real.sin θ * partial2 1 (harmS n) (diskPt 1 θ)) = _
      rw [he, harmS_bdry]; push_cast; ring
    rw [hc1, hs1, hc2, hs2]
    have hpos : 0 < Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq_r : (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ * (Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ *
        ((n + 1 : ℕ) : ℝ) = Real.pi⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le]; field_simp [Real.pi_ne_zero]
    linear_combination ((∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ur θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) *
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), pb θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) +
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ur θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) *
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), pb θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ))) * hsq_r
  -- Pass to `N → ∞` using `real_parseval_circle`!
  have hlim1 : Tendsto (fun N => inner ℝ (harmPartial uL2 N) gpL2) atTop (𝓝 (inner ℝ (harmProj uL2) gpL2)) :=
    (harmPartial_tendsto uL2).inner tendsto_const_nhds
  have hlim2 : Tendsto (fun N => inner ℝ (harmPartial uL2 N) gpL2) atTop
      (𝓝 (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ur θ * pb θ)) := by
    have hpars := (real_parseval_circle hur_c hpb_c hur_zero).tendsto_sum_nat
    refine hpars.congr fun N => ?_
    unfold harmPartial; rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact (hterm_n k).symm
  have heq : inner ℝ (harmProj uL2) gpL2 = inner ℝ uL2 gpL2 :=
    (tendsto_nhds_unique hlim1 hlim2).trans hin_ug.symm
  unfold diskLeray; rw [inner_sub_left, heq, sub_self]

/-! ## 4. The Bogovskii identity for finite harmonic sums -/

/-- Exact Bogovskii identity for any finite harmonic linear combination `q = harmPot u N`:
`v = -(1/2)(1 - r²) ∇h` satisfies `v|_{∂D} = 0`, `div2R v = q`,
and `normGradL2Disk v ^ 2 = 2 * normL2Disk q ^ 2`. -/
lemma disk_bogovskii_exact (u : DiskSlice) (N : ℕ) :
    let q := harmPot u N
    let h := harmAntideriv u N
    let v : Space2 → Space2 := fun x => (-(1 / 2 : ℝ) * (1 - radSq2 x)) • grad2R h x
    ContDiff ℝ ∞ v ∧ (∀ x : Space2, radSq2 x = 1 → v x = 0) ∧
    (∀ x : Space2, div2R v x = q x) ∧
    normGradL2Disk v ^ 2 = 2 * normL2Disk q ^ 2 := by
  intro q h v
  have hq_sm : ContDiff ℝ ∞ q :=
    ContDiff.sum fun k _ => contDiff_const.mul
      ((contDiff_const.mul (harmC_contDiff k)).add (contDiff_const.mul (harmS_contDiff k)))
  have hh_sm : ContDiff ℝ ∞ h :=
    ContDiff.sum fun k _ => contDiff_const.mul
      ((contDiff_const.mul (harmC_contDiff k)).add (contDiff_const.mul (harmS_contDiff k)))
  have hrad_sm : ContDiff ℝ ∞ radSq2 :=
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.pow 2).add
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.pow 2)
  have hv_sm : ContDiff ℝ ∞ v :=
    (contDiff_const.mul (contDiff_const.sub hrad_sm)).smul (grad2R_contDiff_global hh_sm)
  have hv_wall : ∀ x : Space2, radSq2 x = 1 → v x = 0 := fun x hx => by dsimp only [v]; rw [hx, sub_self, mul_zero, zero_smul]
  have hh_lap : ∀ x : Space2, lap2R h x = 0 := fun x => by
    have hsum_p (i : Fin 2) : partial2 i h = fun y => ∑ k ∈ Finset.range N,
        (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹) *
        (inner ℝ u (eHarmC k) * partial2 i (harmC k) y + inner ℝ u (eHarmS k) * partial2 i (harmS k) y) := by
      funext y; unfold h harmAntideriv partial2
      have hfd := HasFDerivAt.fun_sum (u := Finset.range N) fun k _ =>
        ((((harmC_contDiff k).differentiable (by simp) y).hasFDerivAt.const_mul (inner ℝ u (eHarmC k))).add
         (((harmS_contDiff k).differentiable (by simp) y).hasFDerivAt.const_mul (inner ℝ u (eHarmS k)))).const_mul
          (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹)
      exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hfd.fderiv).trans
        (by simp [smul_eq_mul]; exact Finset.sum_congr rfl fun k _ => by ring)
    have hsum_p2 (i : Fin 2) : partial2 i (partial2 i h) x = ∑ k ∈ Finset.range N,
        (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹) *
        (inner ℝ u (eHarmC k) * partial2 i (partial2 i (harmC k)) x + inner ℝ u (eHarmS k) * partial2 i (partial2 i (harmS k)) x) := by
      rw [hsum_p i]; unfold partial2
      have hfd := HasFDerivAt.fun_sum (u := Finset.range N) fun k _ =>
        ((((((harmC_contDiff k).fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := basis2 i))).differentiable (by simp) x).hasFDerivAt.const_mul (inner ℝ u (eHarmC k))).add
         (((((harmS_contDiff k).fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := basis2 i))).differentiable (by simp) x).hasFDerivAt.const_mul (inner ℝ u (eHarmS k)))).const_mul
          (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹)
      exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hfd.fderiv).trans
        (by simp [smul_eq_mul]; exact Finset.sum_congr rfl fun k _ => by ring)
    unfold lap2R; rw [Fin.sum_univ_two, hsum_p2 0, hsum_p2 1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hlc := harmC_lap k x; have hls := harmS_lap k x
    unfold lap2R at hlc hls; rw [Fin.sum_univ_two] at hlc hls
    linear_combination (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹) *
      (inner ℝ u (eHarmC k) * hlc + inner ℝ u (eHarmS k) * hls)
  have hh_euler : ∀ x : Space2, x 0 * partial2 0 h x + x 1 * partial2 1 h x = q x := fun x => by
    have hsum_p (i : Fin 2) : partial2 i h x = ∑ k ∈ Finset.range N,
        (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹) *
        (inner ℝ u (eHarmC k) * partial2 i (harmC k) x + inner ℝ u (eHarmS k) * partial2 i (harmS k) x) := by
      unfold h harmAntideriv partial2
      have hfd := HasFDerivAt.fun_sum (u := Finset.range N) fun k _ =>
        ((((harmC_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul (inner ℝ u (eHarmC k))).add
         (((harmS_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul (inner ℝ u (eHarmS k)))).const_mul
          (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹)
      exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hfd.fderiv).trans
        (by simp [smul_eq_mul]; exact Finset.sum_congr rfl fun k _ => by ring)
    rw [hsum_p 0, hsum_p 1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold q harmPot
    refine Finset.sum_congr rfl fun k _ => ?_
    have hec := harmC_euler k x; have hes := harmS_euler k x
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : x 0 * (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹ *
          (inner ℝ u (eHarmC k) * partial2 0 (harmC k) x + inner ℝ u (eHarmS k) * partial2 0 (harmS k) x)) +
        x 1 * (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹ *
          (inner ℝ u (eHarmC k) * partial2 1 (harmC k) x + inner ℝ u (eHarmS k) * partial2 1 (harmS k) x)) =
        (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹) *
          (inner ℝ u (eHarmC k) * (((k + 1 : ℕ) : ℝ) * harmC k x) +
           inner ℝ u (eHarmS k) * (((k + 1 : ℕ) : ℝ) * harmS k x)) := by
      push_cast at hec hes ⊢
      linear_combination (((k : ℝ) + 1)⁻¹ * (Real.sqrt (Real.pi * ((k : ℝ) + 1)))⁻¹) *
        (inner ℝ u (eHarmC k) * hec + inner ℝ u (eHarmS k) * hes)
    rw [h1]; field_simp [hk]
  have hv_div : ∀ x : Space2, div2R v x = q x := fun x => by
    let φ : Space2 → ℝ := fun y => -(1 / 2 : ℝ) * (1 - radSq2 y)
    have hφ_p (i : Fin 2) : partial2 i φ x = x i := by
      have h0 : HasFDerivAt (fun y : Space2 => y 0 ^ 2) ((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ)) x := by
        simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).hasFDerivAt.pow 2
      have h1 : HasFDerivAt (fun y : Space2 => y 1 ^ 2) ((2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ)) x := by
        simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).hasFDerivAt.pow 2
      have hfd : HasFDerivAt φ
          (-(1 / 2 : ℝ) • (0 - ((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) +
            (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ)))) x :=
        ((hasFDerivAt_const (1 : ℝ) x).sub (h0.add h1)).const_mul (-(1 / 2 : ℝ))
      exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hfd.fderiv).trans
        (by fin_cases i <;> simp [basis2] <;> ring)
    have hvi (i : Fin 2) : partial2 i (fun y => v y i) x =
        x i * partial2 i h x + φ x * partial2 i (partial2 i h) x := by
      have he : (fun y => v y i) = fun y => φ y * partial2 i h y := by
        funext y; fin_cases i <;> simp [v, φ, grad2R, mkSpace2]
      rw [he]
      have hd1 : DifferentiableAt ℝ φ x := (contDiff_const.mul (contDiff_const.sub hrad_sm)).differentiable (by simp) x
      have hd2 : DifferentiableAt ℝ (partial2 i h) x :=
        ((hh_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
      change fderiv ℝ (fun y => φ y * partial2 i h y) x (basis2 i) = _
      rw [fderiv_fun_mul hd1 hd2]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [show fderiv ℝ φ x (basis2 i) = partial2 i φ x from rfl, hφ_p i]
      unfold partial2; ring
    unfold div2R; rw [Fin.sum_univ_two, hvi 0, hvi 1]
    have hl := hh_lap x; unfold lap2R at hl; rw [Fin.sum_univ_two] at hl
    have heu := hh_euler x
    linear_combination φ x * hl + heu
  -- Exact Laplacian identity `lap2R (v · j) x = 2 * partial2 j q x`!
  have hv_lap (j : Fin 2) (x : Space2) : lap2R (fun y => v y j) x = 2 * partial2 j q x := by
    let φ : Space2 → ℝ := fun y => -(1 / 2 : ℝ) * (1 - radSq2 y)
    have hφ_sm : ContDiff ℝ ∞ φ := contDiff_const.mul (contDiff_const.sub hrad_sm)
    have hφ_p (i : Fin 2) : partial2 i φ = fun y => y i := funext fun y => by
      have h0 : HasFDerivAt (fun z : Space2 => z 0 ^ 2) ((2 * y 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ)) y := by
        simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).hasFDerivAt.pow 2
      have h1 : HasFDerivAt (fun z : Space2 => z 1 ^ 2) ((2 * y 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ)) y := by
        simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).hasFDerivAt.pow 2
      have hfd : HasFDerivAt φ
          (-(1 / 2 : ℝ) • (0 - ((2 * y 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) +
            (2 * y 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ)))) y :=
        ((hasFDerivAt_const (1 : ℝ) y).sub (h0.add h1)).const_mul (-(1 / 2 : ℝ))
      exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hfd.fderiv).trans
        (by fin_cases i <;> simp [basis2] <;> ring)
    have hhj_sm : ContDiff ℝ ∞ (partial2 j h) := (hh_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have h1 (i : Fin 2) : partial2 i (fun y => v y j) = fun y => y i * partial2 j h y + φ y * partial2 i (partial2 j h) y := by
      funext y
      have he : (fun z => v z j) = fun z => φ z * partial2 j h z := by funext z; fin_cases j <;> simp [v, φ, grad2R, mkSpace2]
      rw [he]
      change fderiv ℝ (fun z => φ z * partial2 j h z) y (basis2 i) = _
      rw [fderiv_fun_mul (hφ_sm.differentiable (by simp) y) (hhj_sm.differentiable (by simp) y)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [show fderiv ℝ φ y (basis2 i) = partial2 i φ y from rfl, hφ_p i]
      unfold partial2; ring
    have h2 (i : Fin 2) : partial2 i (partial2 i (fun y => v y j)) x =
        partial2 j h x + 2 * x i * partial2 i (partial2 j h) x + φ x * partial2 i (partial2 i (partial2 j h)) x := by
      rw [h1 i]
      have hd_yi : HasFDerivAt (fun y : Space2 => y i) (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ) x :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).hasFDerivAt
      have hd_hj : DifferentiableAt ℝ (partial2 j h) x := hhj_sm.differentiable (by simp) x
      have hd_ihj : DifferentiableAt ℝ (partial2 i (partial2 j h)) x :=
        ((hhj_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
      change fderiv ℝ (fun y => y i * partial2 j h y + φ y * partial2 i (partial2 j h) y) x (basis2 i) = _
      rw [fderiv_fun_add (hd_yi.differentiableAt.fun_mul hd_hj) ((hφ_sm.differentiable (by simp) x).fun_mul hd_ihj),
        fderiv_fun_mul hd_yi.differentiableAt hd_hj, fderiv_fun_mul (hφ_sm.differentiable (by simp) x) hd_ihj]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hy_d : fderiv ℝ (fun y : Space2 => y i) x (basis2 i) = 1 := by rw [hd_yi.fderiv]; simp [basis2]
      have hφ_d : fderiv ℝ φ x (basis2 i) = x i := congrFun (hφ_p i) x
      rw [hy_d, hφ_d]; unfold partial2; ring
    -- Also `partial2 j q x = partial2 j h x + x 0 * partial2 j (partial2 0 h) x + x 1 * partial2 j (partial2 1 h) x`
    have hqj : partial2 j q x = partial2 j h x + x 0 * partial2 0 (partial2 j h) x + x 1 * partial2 1 (partial2 j h) x := by
      have he : q = fun y => y 0 * partial2 0 h y + y 1 * partial2 1 h y := funext fun y => (hh_euler y).symm
      rw [he]
      have hd0 : DifferentiableAt ℝ (partial2 0 h) x := ((hh_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
      have hd1 : DifferentiableAt ℝ (partial2 1 h) x := ((hh_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
      have hy0 : HasFDerivAt (fun y : Space2 => y 0) (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) x :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).hasFDerivAt
      have hy1 : HasFDerivAt (fun y : Space2 => y 1) (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ) x :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).hasFDerivAt
      change fderiv ℝ (fun y => y 0 * partial2 0 h y + y 1 * partial2 1 h y) x (basis2 j) = _
      rw [fderiv_fun_add (hy0.differentiableAt.fun_mul hd0) (hy1.differentiableAt.fun_mul hd1),
        fderiv_fun_mul hy0.differentiableAt hd0, fderiv_fun_mul hy1.differentiableAt hd1]
      simp only [add_apply, smul_apply, smul_eq_mul, hy0.fderiv, hy1.fderiv]
      have hsym0 : partial2 j (partial2 0 h) x = partial2 0 (partial2 j h) x := by
        have hcd : ContDiffAt ℝ (2 : ℕ) h x := (hh_sm.contDiffAt (x := x)).of_le (by simp)
        have hsym := (hcd.isSymmSndFDerivAt (by simp)).eq (basis2 j) (basis2 0)
        have hf (a b : Fin 2) : partial2 a (partial2 b h) x = fderiv ℝ (fderiv ℝ h) x (basis2 a) (basis2 b) := by
          have hd := ((hh_sm.contDiffAt (x := x)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
          exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 a))
            ((ContinuousLinearMap.apply ℝ ℝ (basis2 b)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
        rw [hf j 0, hf 0 j]; exact hsym
      have hsym1 : partial2 j (partial2 1 h) x = partial2 1 (partial2 j h) x := by
        have hcd : ContDiffAt ℝ (2 : ℕ) h x := (hh_sm.contDiffAt (x := x)).of_le (by simp)
        have hsym := (hcd.isSymmSndFDerivAt (by simp)).eq (basis2 j) (basis2 1)
        have hf (a b : Fin 2) : partial2 a (partial2 b h) x = fderiv ℝ (fderiv ℝ h) x (basis2 a) (basis2 b) := by
          have hd := ((hh_sm.contDiffAt (x := x)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
          exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 a))
            ((ContinuousLinearMap.apply ℝ ℝ (basis2 b)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
        rw [hf j 1, hf 1 j]; exact hsym
      have hb00 : (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) (basis2 0) = 1 := by simp [basis2]
      have hb01 : (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) (basis2 1) = 0 := by simp [basis2]
      have hb10 : (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ) (basis2 0) = 0 := by simp [basis2]
      have hb11 : (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ) (basis2 1) = 1 := by simp [basis2]
      fin_cases j
      · dsimp only
        rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl] at hsym1 ⊢
        rw [hb00, hb10]
        change x 0 * partial2 0 (partial2 0 h) x + partial2 0 h x * 1 + (x 1 * partial2 0 (partial2 1 h) x + partial2 1 h x * 0) = _
        rw [hsym1]; ring
      · dsimp only
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl] at hsym0 ⊢
        rw [hb01, hb11]
        change x 0 * partial2 1 (partial2 0 h) x + partial2 0 h x * 0 + (x 1 * partial2 1 (partial2 1 h) x + partial2 1 h x * 1) = _
        rw [hsym0]; ring
    -- And `lap2R (partial2 j h) x = partial2 j (lap2R h) x = 0`!
    have hlap_hj : partial2 0 (partial2 0 (partial2 j h)) x + partial2 1 (partial2 1 (partial2 j h)) x = 0 := by
      have hcomm (i : Fin 2) : partial2 i (partial2 i (partial2 j h)) x = partial2 j (partial2 i (partial2 i h)) x := by
        -- Use symmetry twice: `∂_i ∂_i ∂_j h = ∂_i ∂_j ∂_i h = ∂_j ∂_i ∂_i h`!
        have h1 : partial2 i (partial2 j h) = partial2 j (partial2 i h) := funext fun y => by
          have hcd : ContDiffAt ℝ (2 : ℕ) h y := (hh_sm.contDiffAt (x := y)).of_le (by simp)
          have hf (a b : Fin 2) : partial2 a (partial2 b h) y = fderiv ℝ (fderiv ℝ h) y (basis2 a) (basis2 b) := by
            have hd := ((hh_sm.contDiffAt (x := y)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
            exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 a))
              ((ContinuousLinearMap.apply ℝ ℝ (basis2 b)).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
          rw [hf i j, hf j i]; exact (hcd.isSymmSndFDerivAt (by simp)).eq (basis2 i) (basis2 j)
        rw [h1]
        have hhi : ContDiff ℝ ∞ (partial2 i h) := (hh_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have hcd : ContDiffAt ℝ (2 : ℕ) (partial2 i h) x := (hhi.contDiffAt (x := x)).of_le (by simp)
        have hf (a b : Fin 2) : partial2 a (partial2 b (partial2 i h)) x =
            fderiv ℝ (fderiv ℝ (partial2 i h)) x (basis2 a) (basis2 b) := by
          have hd := ((hhi.contDiffAt (x := x)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
          exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 a))
            ((ContinuousLinearMap.apply ℝ ℝ (basis2 b)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
        rw [hf i j, hf j i]; exact (hcd.isSymmSndFDerivAt (by simp)).eq (basis2 i) (basis2 j)
      rw [hcomm 0, hcomm 1]
      have hz : (fun y => partial2 0 (partial2 0 h) y + partial2 1 (partial2 1 h) y) = fun _ => (0 : ℝ) :=
        funext fun y => by have := hh_lap y; unfold lap2R at this; rwa [Fin.sum_univ_two] at this
      have h0s : ContDiff ℝ ∞ (partial2 0 (partial2 0 h)) :=
        (((hh_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have h1s : ContDiff ℝ ∞ (partial2 1 (partial2 1 h)) :=
        (((hh_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hfd := fderiv_fun_add (h0s.differentiable (by simp) x) (h1s.differentiable (by simp) x)
      have h0 : fderiv ℝ (fun y => partial2 0 (partial2 0 h) y + partial2 1 (partial2 1 h) y) x (basis2 j) = 0 := by
        rw [hz]; simp
      rw [hfd] at h0; exact h0
    unfold lap2R; rw [Fin.sum_univ_two, h2 0, h2 1, hqj]
    linear_combination φ x * hlap_hj
  -- Finally integrate by parts: `‖∇v‖² = -∫ v · Δv = -2 ∫ v · ∇q = 2 ∫ (div v) q = 2 ‖q‖²`!
  refine ⟨hv_sm, hv_wall, hv_div, ?_⟩
  have hv_comp (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => v x j) ClosedDisk :=
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp hv_sm).contDiffOn
  have hv_wj (j : Fin 2) : ∀ x : Space2, radSq2 x = 1 → v x j = 0 := fun x hx => by rw [hv_wall x hx]; rfl
  have hG_sum : normGradL2Disk v ^ 2 = normGradL2Disk (fun x => v x 0) ^ 2 + normGradL2Disk (fun x => v x 1) ^ 2 := by
    rw [normGradL2Disk_sq_eq_classical hv_sm.contDiffOn, normGradL2Disk_sq_eq_classical (hv_comp 0),
      normGradL2Disk_sq_eq_classical (hv_comp 1)]
    have hi (j : Fin 2) : IntegrableOn (fun x => ∑ i : Fin 2, ‖partial2 i (fun y => v y j) x‖ ^ 2) Disk :=
      integrable_finsetSum _ fun i _ =>
        (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv (hv_comp j) i).2.1.aestronglyMeasurable).mp
          (disk_classical_weakDeriv (hv_comp j) i).2.1
    rw [← integral_add (hi 0) (hi 1)]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
    have hd := hv_sm.differentiable (by simp) x
    have hcomp (i j : Fin 2) : partial2 i v x j = partial2 i (fun y => v y j) x := by
      unfold partial2
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv.symm
    simp only [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, hcomp]; ring
  rw [hG_sum]
  have hw0 := disk_lap_work_zero_scalar (hv_comp 0) (hv_wj 0)
  have hw1 := disk_lap_work_zero_scalar (hv_comp 1) (hv_wj 1)
  have hstep1 : normGradL2Disk (fun x => v x 0) ^ 2 + normGradL2Disk (fun x => v x 1) ^ 2 =
      -2 * ∫ x in Disk, (partial2 0 q x * v x 0 + partial2 1 q x * v x 1) := by
    have hi0 : IntegrableOn (fun x => partial2 0 q x * v x 0) Disk :=
      continuous_disk_integrable (((hq_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.continuousOn.mul
        (hv_comp 0).continuousOn)
    have hi1 : IntegrableOn (fun x => partial2 1 q x * v x 1) Disk :=
      continuous_disk_integrable (((hq_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.continuousOn.mul
        (hv_comp 1).continuousOn)
    rw [integral_add hi0 hi1]
    have h0 : ∫ x in Disk, lap2R (fun y => v y 0) x * v x 0 = 2 * ∫ x in Disk, partial2 0 q x * v x 0 := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by rw [hv_lap 0 x]; ring
    have h1 : ∫ x in Disk, lap2R (fun y => v y 1) x * v x 1 = 2 * ∫ x in Disk, partial2 1 q x * v x 1 := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by rw [hv_lap 1 x]; ring
    linarith
  have hstep2 : ∫ x in Disk, (partial2 0 q x * v x 0 + partial2 1 q x * v x 1) = -(∫ x in Disk, q x ^ 2) := by
    have hqv : ContDiffOn ℝ ∞ (fun x => q x • v x) ClosedDisk := hq_sm.contDiffOn.smul hv_sm.contDiffOn
    have hdiv0 : ∫ x in Disk, div2R (fun x => q x • v x) x = 0 := by
      rw [disk_div_theorem hqv]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro θ _
      have h1 : v (diskPt 1 θ) = 0 :=
        hv_wall _ (by change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1; nlinarith [Real.sin_sq_add_cos_sq θ])
      simp [h1]
    have hdiv_eq : ∀ x ∈ Disk, div2R (fun y => q y • v y) x =
        (partial2 0 q x * v x 0 + partial2 1 q x * v x 1) + q x ^ 2 := fun x _ => by
      have hterm (i : Fin 2) : partial2 i (fun y => q y * v y i) x =
          partial2 i q x * v x i + q x * partial2 i (fun y => v y i) x := by
        have hd_vi : DifferentiableAt ℝ (fun y => v y i) x :=
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp hv_sm).differentiable (by simp) x
        change fderiv ℝ (fun y => q y * v y i) x (basis2 i) = _
        rw [fderiv_fun_mul (hq_sm.differentiable (by simp) x) hd_vi]
        simp only [add_apply, smul_apply, smul_eq_mul]; unfold partial2; ring
      unfold div2R; rw [Fin.sum_univ_two]
      change partial2 0 (fun y => q y * v y 0) x + partial2 1 (fun y => q y * v y 1) x = _
      rw [hterm 0, hterm 1]
      have hdv := hv_div x; unfold div2R at hdv; rw [Fin.sum_univ_two] at hdv
      linear_combination q x * hdv
    have hiA : IntegrableOn (fun x => partial2 0 q x * v x 0 + partial2 1 q x * v x 1) Disk :=
      (continuous_disk_integrable (((hq_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.continuousOn.mul
        (hv_comp 0).continuousOn)).add
      (continuous_disk_integrable (((hq_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.continuousOn.mul
        (hv_comp 1).continuousOn))
    have hiB : IntegrableOn (fun x => q x ^ 2) Disk := continuous_disk_integrable (hq_sm.continuous.continuousOn.pow 2)
    have hsum : (∫ x in Disk, (partial2 0 q x * v x 0 + partial2 1 q x * v x 1) + q x ^ 2) = 0 :=
      (setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => (hdiv_eq x hx).symm).trans hdiv0
    rw [integral_add hiA hiB] at hsum; linarith
  have hq2 : normL2Disk q ^ 2 = ∫ x in Disk, q x ^ 2 := by
    rw [normL2Disk_sq_eq_integral (disk_memLp_two hq_sm.continuous.continuousOn)]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by simp [Real.norm_eq_abs]
  rw [hstep1, hstep2, hq2]; ring

end PipePoiseuille
