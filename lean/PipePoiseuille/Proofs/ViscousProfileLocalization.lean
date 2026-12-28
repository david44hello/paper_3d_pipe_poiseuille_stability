-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ViscousProfileScale
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Exponential concentration of the auxiliary solution

On a subinterval of [ρ,1] of length at least (1-ρ)/128 the scaled CWZ
frequency is at least one quarter of its wall value. This elementary
interval selection avoids any lower bound at the critical radius itself.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace ViscousProfile

open MeasureTheory Set

private lemma good_interval (lam : ℂ) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    ∃ a b : ℝ, ρ ≤ a ∧ 7 / 8 ≤ a ∧ b ≤ 1 ∧ (1-ρ) / 128 ≤ b-a ∧
      ∀ t ∈ Icc a b, ‖lam - 1‖ ≤ 2 * ‖lam - ((t ^ 2 : ℝ) : ℂ)‖ := by
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖((t ^ 2 : ℝ) : ℂ) - 1‖ = 1 - t^2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by nlinarith [ht.1,ht.2])]
    ring
  by_cases h : (1-ρ)/32 ≤ ‖lam - 1‖
  · refine ⟨1-(1-ρ)/128,1,by linarith [hρ.2],by linarith [hρ.1],le_rfl,by linarith,?_⟩
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1,hρ.1],ht.2⟩
    have htri := dist_triangle (lam) ((t^2 : ℝ) : ℂ) 1
    simp only [dist_eq_norm] at htri
    rw [hnorm t ht'] at htri
    linarith only [h,htri,ht.1,sq_nonneg (1-t)]
  · refine ⟨1-(1-ρ)/8,1-(1-ρ)/16,by linarith [hρ.2],by linarith [hρ.1],
      by linarith [hρ.2],by linarith [hρ.2],?_⟩
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1,hρ.1],by linarith [ht.2,hρ.2]⟩
    have htri := dist_triangle ((t^2 : ℝ) : ℂ) lam 1
    simp only [dist_eq_norm] at htri
    rw [hnorm t ht',norm_sub_rev _ lam] at htri
    have h2 : t^2 ≤ t := by nlinarith [ht'.1,ht'.2]
    linarith only [h,htri,h2,ht.2,norm_nonneg (lam - 1)]

private lemma scale_compare (n : ℤ) (l ν : ℝ) (lam : ℂ) {t : ℝ}
    (ht : t ∈ Icc (7/8 : ℝ) 1)
    (hg : ‖lam - 1‖ ≤ 2 * ‖lam - ((t ^ 2 : ℝ) : ℂ)‖) :
    cwzA n l ν lam 1 ≤ 4 * cwzA n (l*t) (ν / t^3) (lam / (t : ℂ)^2) 1 := by
  have hp : 0 < t := by linarith [ht.1]
  have hp' := Complex.ofReal_ne_zero.mpr hp.ne'
  have h2 : 1/2 ≤ t^2 := by nlinarith [ht.1]
  have h4 : 1/4 ≤ t^4 := by nlinarith [sq_nonneg (t^2-1/2)]
  have hnorm :
      ‖((l*t : ℝ) : ℂ) * (lam / (t : ℂ)^2 - 1) / ((ν / t^3 : ℝ) : ℂ)‖ =
        t^2 * ‖(l : ℂ) * (lam - ((t^2 : ℝ) : ℂ)) / (ν : ℂ)‖ := by
    have he : ((l*t : ℝ) : ℂ) * (lam / (t : ℂ)^2 - 1) / ((ν / t^3 : ℝ) : ℂ) =
        ((t^2 : ℝ) : ℂ) * ((l : ℂ) * (lam - ((t^2 : ℝ) : ℂ)) / (ν : ℂ)) := by
      push_cast
      rw [div_div_eq_mul_div]
      field_simp
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  have hfirst : ‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ ^ (1/2 : ℝ) ≤
      4 * (t^2 * ‖(l : ℂ) * (lam - ((t^2 : ℝ) : ℂ)) / (ν : ℂ)‖) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (norm_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]
    have hh : ‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ ≤
        2 * ‖(l : ℂ) * (lam - ((t^2 : ℝ) : ℂ)) / (ν : ℂ)‖ := by
      rw [norm_div,norm_mul,norm_div,norm_mul,← mul_div_assoc,mul_left_comm (2 : ℝ)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (norm_nonneg _)) (norm_nonneg _)
    refine hh.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h2]) (norm_nonneg _)
  have hsecond : |l / ν| ^ (1/3 : ℝ) ≤ 4 * |l*t / (ν/t^3)| ^ (1/3 : ℝ) := by
    have he : l*t / (ν/t^3) = t^4 * (l/ν) := by rw [div_div_eq_mul_div]; ring
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < t^4)]
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity),
      show (1/3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num,Real.rpow_one,Real.rpow_one]
    have hm := mul_le_mul_of_nonneg_right h4 (abs_nonneg (l/ν))
    linarith only [hm, abs_nonneg (l/ν)]
  unfold cwzA
  simp only [one_pow,Complex.ofReal_one,mul_one,div_one,hnorm]
  have hthird : |l| ≤ 4 * |l*t| := by
    rw [abs_mul, abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left ht.1 (abs_nonneg l),abs_nonneg l]
  linarith only [hfirst,hsecond,hthird,abs_nonneg (n : ℝ)]

lemma mass_mono {U : ℝ → ℂ} (hu : ContinuousOn U (Icc 0 1)) :
    MonotoneOn (mass U) (Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => ‖U t‖^2*t)
    (convex_Icc 0 1) (mass_cont hu) ?_ ?_
  · rw [interior_Icc]
    exact fun _ ht => (mass_deriv hu ht).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun _ ht => mul_nonneg (sq_nonneg _) ht.1.le

private lemma mass_decay {U : ℝ → ℂ} (hu : ContinuousOn U (Icc 0 1))
    {a b k : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, k * mass U t ≤ ‖U t‖^2*t) :
    mass U a ≤ mass U b * Real.exp (-k * (b-a)) := by
  let F := fun t => mass U t * Real.exp (-k * (t-a))
  have hf : ContinuousOn F (Icc a b) :=
    ((mass_cont hu).mono (Icc_subset_Icc ha hb)).mul (by fun_prop)
  have hm : MonotoneOn F (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => (‖U t‖^2*t - k * mass U t) * Real.exp (-k * (t-a))) (convex_Icc a b)
      hf ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have h := (mass_deriv hu (Ioo_subset_Ioo ha hb ht)).mul
        ((((hasDerivAt_id' t).sub_const a).const_mul (-k)).exp)
      apply HasDerivAt.hasDerivWithinAt
      apply h.congr_deriv
      ring
    · rw [interior_Icc]
      exact fun t ht => mul_nonneg (sub_nonneg.mpr (hd t ht)) (Real.exp_pos _).le
  simpa [F] using hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Explicit rate furnished by the given CWZ constant. -/
def rate (cwz : CWZ2023Inputs) : ℝ := 1 / (512 * cwz.C_cwz ^ 2)

lemma rate_pos (cwz : CWZ2023Inputs) : 0 < rate cwz := by
  have hp := one_pos.trans_le cwz.hC
  unfold rate
  positivity

/-- (Ua-local) follows from the existing global CWZ auxiliary estimate,
with the half-margin in the definition of the paper's viscosity threshold. -/
theorem localized (cwz : CWZ2023Inputs) {n : ℤ} (hn : n ≠ 0)
    {l ν : ℝ} {lam : ℂ} (hl : l ≠ 0) (hν : 0 < ν)
    (hv : 2 * ν ≤ min cwz.c4' cwz.c5 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c3 (min cwz.c4 cwz.c5) * |ν * (n : ℝ) * l| ^ (1 / 2 : ℝ))
    {U W : ℝ → ℂ} (hu : IsRadialStrongZero U) (hw : IsRadialStrongZero W)
    (he : auxiliary n l ν lam U W) (hU : U 1 = 1) :
    ∀ ρ ∈ Ioc (0 : ℝ) 1, mass U ρ ≤ cwz.C_cwz^2 / cwzA n l ν lam 1 *
      Real.exp (-rate cwz * (1-ρ) * cwzA n l ν lam 1) := by
  let A := cwzA n l ν lam 1
  let k := A / (4 * cwz.C_cwz^2)
  have hA : 0 < A := scale_pos hn l ν lam
  have hC := one_pos.trans_le cwz.hC
  have hk : 0 < k := by unfold k; positivity
  have hm := mass_mono hu.1
  have hM {ρ : ℝ} (hρ : ρ ∈ Icc (7/8 : ℝ) 1) := subdisk_mass cwz hn hl hν hv hs hu hw he hρ
  have htop : mass U 1 ≤ cwz.C_cwz^2 / A := by
    have h := hM (ρ := 1) (by norm_num)
    simp only [mul_one,one_pow,div_one,Complex.ofReal_one,hU,norm_one] at h
    rw [le_div_iff₀ hA,mul_comm]
    exact h
  intro ρ hρ
  obtain ⟨a,b,hra,ha,hb,hlen,hgood⟩ := good_interval lam hρ
  have hab : a ≤ b := by linarith [hρ.2]
  have ha0 : 0 ≤ a := by linarith
  have hdiff (t : ℝ) (ht : t ∈ Ioo a b) : k * mass U t ≤ ‖U t‖^2*t := by
    have ht' : t ∈ Icc (7/8 : ℝ) 1 := ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
    have ht0 : 0 ≤ t := ha0.trans ht.1.le
    have hm0 : 0 ≤ mass U t := by
      have h := hm (left_mem_Icc.mpr zero_le_one) ⟨ht0,ht'.2⟩ ht0
      simpa [mass] using h
    have hcmp := mul_le_mul_of_nonneg_right
      (scale_compare n l ν lam ht' (hgood t (Ioo_subset_Icc_self ht))) hm0
    unfold k A
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hcmp,hM ht']
  have hdec := mass_decay hu.1 ha0 hb hab hdiff
  have hexp : -k * (b-a) ≤ -rate cwz * (1-ρ) * A := by
    calc
      _ ≤ -k * ((1-ρ) / 128) := mul_le_mul_of_nonpos_left hlen (neg_nonpos.mpr hk.le)
      _ = _ := by unfold k rate; ring
  have hma := hm (Ioc_subset_Icc_self hρ) ⟨ha0,hab.trans hb⟩ hra
  have hmb := hm ⟨ha0.trans hab,hb⟩ (right_mem_Icc.mpr zero_le_one) hb
  exact (hma.trans hdec).trans (mul_le_mul (hmb.trans htop) (Real.exp_le_exp.mpr hexp)
    (Real.exp_pos _).le (by positivity))

end ViscousProfile
end PipePoiseuille
