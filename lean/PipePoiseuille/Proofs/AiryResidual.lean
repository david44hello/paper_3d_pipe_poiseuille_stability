-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HarmonicTest
public import PipePoiseuille.Proofs.RadialCorrector

/-!
# Residual of the axisymmetric Airy approximation

Multiplication by r² enforces the axis condition. The Airy equation
cancels the second derivative and leaves a quadratic wall error.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set

private lemma airy_laplacian {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) (l : ℝ)
    {r : ℝ} (hr : 0 < r) :
    deltaAxi l (fun s : ℝ => (s : ℂ) ^ 2 * w s) r =
      3 * w r + 5 * (r : ℂ) * deriv w r +
        (r : ℂ) ^ 2 * (deriv (deriv w) r - (l : ℂ) ^ 2 * w r) := by
  have hd (s : ℝ) := (hw.differentiable (by norm_num) s).hasDerivAt
  have flux : (fun s : ℝ => (s : ℂ) * deriv (fun t : ℝ => (t : ℂ) ^ 2 * w t) s) =
      fun s : ℝ => (s : ℂ) ^ 2 * (2 * w s + (s : ℂ) * deriv w s) := by
    funext s
    erw [(((real_radius_deriv s).pow 2).mul (hd s)).deriv]
    norm_num
    ring
  have hflux := ((real_radius_deriv r).pow 2).mul (((hd r).const_mul 2).add
    ((real_radius_deriv r).mul (hw.differentiable_deriv_two r).hasDerivAt))
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold deltaAxi deltaHat
  rw [flux]
  erw [hflux.deriv]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, mul_one]
  push_cast
  field_simp
  ring

private lemma airy_weight {p f : ℝ → ℂ} {c : ℝ} (hp : Continuous p) (hf : Continuous f)
    (hc : 0 ≤ c) (h : ∀ r ∈ Ioo (0 : ℝ) 1, ‖p r‖ ≤ c) :
    radL2Norm (fun r => p r * f r) ≤ c * radL2Norm f := by
  refine radL2Norm_le_mul_of_pointwise hc _ _ (integrableOn_norm_sq_mul_r hf.continuousOn)
    (integrableOn_norm_sq_mul_r (hp.mul hf).continuousOn) fun r hr => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h r hr) (norm_nonneg _)

private lemma airy_triangle {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    radL2Norm (fun r => f r + g r) ≤ radL2Norm f + radL2Norm g :=
  radL2Norm_add_le f g (integrableOn_norm_sq_mul_r hf.continuousOn)
    (integrableOn_norm_sq_mul_r hg.continuousOn)
    (integrableOn_norm_mul_norm_mul_r hf.continuousOn hg.continuousOn)
    (integrableOn_norm_sq_mul_r (hf.add hg).continuousOn)

-- With Q³ = 2L/ν, the wall term L Q^(-5/2) is half of ν Q^(1/2).
private lemma airy_residual_scale {ν L B : ℝ} (hn : 0 < ν) (hl : 0 < L)
    (hnl : ν ≤ L) (hb : 0 ≤ B) :
    let Q := (2 * L / ν) ^ (1 / 3 : ℝ)
    ν * (4 * (B * Q ^ (-(1 / 2 : ℝ))) + 5 * (B * Q ^ (1 / 2 : ℝ))) +
        L * (B * Q ^ (-(5 / 2 : ℝ))) ≤ 32 * B * (ν ^ (5 / 6 : ℝ) * L ^ (1 / 6 : ℝ)) := by
  intro Q
  have ht : 1 ≤ 2 * L / ν := (one_le_div hn).mpr (by linarith)
  have hQ : 1 ≤ Q := Real.one_le_rpow ht (by norm_num)
  have hpos : 0 < Q := zero_lt_one.trans_le hQ
  have hcube : Q ^ (3 : ℝ) = 2 * L / ν := by
    unfold Q
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hsmall : Q ^ (-(1 / 2 : ℝ)) ≤ Q ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
  have hwall : ν * Q ^ (1 / 2 : ℝ) = 2 * L * Q ^ (-(5 / 2 : ℝ)) := by
    rw [show (1 / 2 : ℝ) = 3 + -(5 / 2) by norm_num, Real.rpow_add hpos,
      ← mul_assoc, hcube, mul_div_cancel₀ _ hn.ne']
  have hmain : ν * Q ^ (1 / 2 : ℝ) ≤ 2 * (ν ^ (5 / 6 : ℝ) * L ^ (1 / 6 : ℝ)) := by
    calc
      _ = (2 : ℝ) ^ (1 / 6 : ℝ) * (ν ^ (5 / 6 : ℝ) * L ^ (1 / 6 : ℝ)) := by
        unfold Q
        rw [← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num,
          Real.div_rpow (by positivity) hn.le, Real.mul_rpow (by norm_num) hl.le,
          show (5 / 6 : ℝ) = 1 - 1 / 6 by norm_num, Real.rpow_sub hn, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hsmall (mul_nonneg hn.le hb),
    congrArg (B * ·) hwall, mul_le_mul_of_nonneg_left hmain hb,
    show 0 ≤ B * (ν ^ (5 / 6 : ℝ) * L ^ (1 / 6 : ℝ)) by positivity]

/-- The profile r²w has unit wall trace and residual
ν ((3 + r²)w + 5r w′) + i l (1 - r)² r²w in the radial L² space. -/
theorem airy_residual {l ν B : ℝ} {lam : ℂ} {w : ℝ → ℂ}
    (hl : l ≠ 0) (hn : 0 < ν) (hnl : ν ≤ |l|) (hb : 1 ≤ B)
    (hw : ContDiff ℝ 2 w) (h1 : w 1 = 1)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, -(ν : ℂ) * deriv (deriv w) r +
      (ν : ℂ) * (1 + (l : ℂ) ^ 2) * w r + Complex.I * (l : ℂ) * (lam - 2 * (r : ℂ) + 1) * w r = 0)
    (h0 : radL2Norm w ≤ B * ((2 * |l| / ν) ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)))
    (hd : radL2Norm (deriv w) ≤ B * ((2 * |l| / ν) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ))
    (h2 : radL2Norm (fun r => ((1 - (r : ℂ)) ^ 2) * w r) ≤ B * ((2 * |l| / ν) ^ (1 / 3 : ℝ)) ^ (-(5 / 2 : ℝ))) :
    let a := fun r : ℝ => (r : ℂ)^2 * w r
    IsRadialStrongZero a ∧ a 1 = 1 ∧ radL2Norm a ≤ B * ((2 * |l| / ν) ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) ∧
    ∃ F, RadialL2 F ∧ (∀ r ∈ Ioo (0 : ℝ) 1, (ν : ℂ) * deltaAxi l a r -
      Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * a r = F r) ∧
      radL2Norm F ≤ 32 * B * (ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ)) := by
  intro a
  have ha : ContDiff ℝ 2 a := (Complex.ofRealCLM.contDiff.pow 2).mul hw
  have hr2 (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ‖(r : ℂ) ^ 2‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact pow_le_one₀ hr.1.le hr.2.le
  refine ⟨⟨ha.continuous.continuousOn, (ha.continuous_deriv (by norm_num)).continuousOn,
    fun r _ => ha.differentiable (by norm_num) r, by simp [a], ha.contDiffOn⟩,
    by simp [a, h1], ?_, ?_⟩
  · exact (airy_weight (Complex.continuous_ofReal.pow 2) hw.continuous zero_le_one hr2).trans
      (by rwa [one_mul])
  let p := fun r : ℝ => 3 + (r : ℂ) ^ 2
  let q := fun r : ℝ => 5 * (r : ℂ)
  let v := fun r : ℝ => (1 - (r : ℂ)) ^ 2 * w r
  let k := fun r : ℝ => Complex.I * (l : ℂ) * (r : ℂ) ^ 2
  let F := fun r => (ν : ℂ) * (p r * w r + q r * deriv w r) + k r * v r
  have hp : Continuous p := continuous_const.add (Complex.continuous_ofReal.pow 2)
  have hq : Continuous q := continuous_const.mul Complex.continuous_ofReal
  have hv : Continuous v :=
    ((continuous_const.sub Complex.continuous_ofReal).pow 2).mul hw.continuous
  have hk : Continuous k := continuous_const.mul (Complex.continuous_ofReal.pow 2)
  have hdw := hw.continuous_deriv (by norm_num)
  have hsum := (hp.mul hw.continuous).add (hq.mul hdw)
  have hF : Continuous F := (continuous_const.mul hsum).add (hk.mul hv)
  refine ⟨F, integrableOn_norm_sq_mul_r hF.continuousOn, ?_, ?_⟩
  · intro r hr
    unfold a F p q k v
    rw [airy_laplacian hw l hr.1, Complex.ofReal_pow]
    linear_combination -(r : ℂ) ^ 2 * he r hr
  have hp4 : ∀ r ∈ Ioo (0 : ℝ) 1, ‖p r‖ ≤ 4 := by
    intro r hr
    apply (norm_add_le (3 : ℂ) ((r : ℂ) ^ 2)).trans
    rw [Complex.norm_ofNat]
    linarith only [hr2 r hr]
  have hq5 : ∀ r ∈ Ioo (0 : ℝ) 1, ‖q r‖ ≤ 5 := by
    intro r hr
    unfold q
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right (by norm_num) hr.2.le
  have hkl : ∀ r ∈ Ioo (0 : ℝ) 1, ‖k r‖ ≤ |l| := by
    intro r hr
    unfold k
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hr2 r hr)
  have hν := airy_weight (continuous_const (y := (ν : ℂ))) hsum hn.le
    (fun _ _ => by rw [Complex.norm_real, Real.norm_of_nonneg hn.le])
  refine (airy_triangle (continuous_const.mul hsum) (hk.mul hv)).trans ?_
  apply le_trans _ (airy_residual_scale hn (abs_pos.mpr hl) hnl (zero_le_one.trans hb))
  refine add_le_add (hν.trans (mul_le_mul_of_nonneg_left ?_ hn.le))
    ((airy_weight hk hv (abs_nonneg l) hkl).trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg l)))
  exact (airy_triangle (hp.mul hw.continuous) (hq.mul hdw)).trans (add_le_add
    ((airy_weight hp hw.continuous (by norm_num) hp4).trans (mul_le_mul_of_nonneg_left h0 (by norm_num)))
    ((airy_weight hq hdw (by norm_num) hq5).trans (mul_le_mul_of_nonneg_left hd (by norm_num))))

end PipePoiseuille
