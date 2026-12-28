-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Appendix E. Uniqueness after Theorem 1.4

Here E is the squared L² norm of the difference, G its gradient norm and F
the L∞ norm of one solution. The integrating factor starts at zero time.
Square integrability of F up to that endpoint suffices even when F diverges there.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set Filter

/-- Young's inequality with precisely the split of the dissipation in Appendix E. -/
theorem appendix_gronwall_young {ν e g f : ℝ} (hn : 0 < ν) (he : 0 ≤ e) :
    e + Real.sqrt e * g * f ≤ ν / 2 * g ^ 2 + (1 + 1 / (2 * ν) * f ^ 2) * e := by
  have hs := sq_nonneg (ν * g - Real.sqrt e * f)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt he] at hs
  field_simp
  linarith only [hs]

/-- Absorb the mixed term while retaining half the original dissipation. -/
theorem appendix_gronwall_absorb {ν e g f d : ℝ} (hn : 0 < ν) (he : 0 ≤ e)
    (hb : (1 / 2) * d + ν * g ^ 2 ≤ e + Real.sqrt e * g * f) :
    d + ν * g ^ 2 ≤ (2 + f ^ 2 / ν) * e := by
  calc
    _ ≤ 2 * ((1 + 1 / (2 * ν) * f ^ 2) * e) := by
      linarith only [hb.trans (appendix_gronwall_young hn he)]
    _ = _ := by field_simp

private lemma gronwall_deriv_bound {ν e g f d : ℝ} (hn : 0 < ν) (he : 0 ≤ e)
    (hb : (1 / 2) * d + ν * g ^ 2 ≤ e + Real.sqrt e * g * f) :
    d ≤ (2 + f ^ 2 / ν) * e :=
  (le_add_of_nonneg_right (mul_nonneg hn.le (sq_nonneg g))).trans
    (appendix_gronwall_absorb hn he hb)

private lemma gronwall_integrable {F : ℝ → ℝ} {R : ℝ} (ν : ℝ) (hr : 0 ≤ R)
    (hi : IntegrableOn (fun t => F t ^ 2) (Ioo (0 : ℝ) R)) :
    IntervalIntegrable (fun t => 2 + F t ^ 2 / ν) volume 0 R :=
  intervalIntegrable_const.add
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hr).mpr hi).div_const ν)

private lemma gronwall_factor_deriv {E A : ℝ → ℝ} {x : ℝ}
    (hd : DifferentiableAt ℝ E x) (ha : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, A s) (A x) x) :
    HasDerivAt (fun t => Real.exp (-(∫ s in (0 : ℝ)..t, A s)) * E t)
      (Real.exp (-(∫ s in (0 : ℝ)..x, A s)) * (deriv E x - A x * E x)) x := by
  apply (ha.neg.exp.mul hd.hasDerivAt).congr_deriv
  simp only [Pi.neg_apply]
  ring

/-- An integrable coefficient gives an absolutely continuous integrating factor on [0,R]. -/
private lemma gronwall_factor_ac {A : ℝ → ℝ} {R : ℝ} (hi : IntervalIntegrable A volume 0 R) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (-(∫ s in (0 : ℝ)..t, A s))) 0 R := by
  have hp := (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg
  have hl : LocallyLipschitz Real.exp := (Real.contDiff_exp (n := 1)).locallyLipschitz
  obtain ⟨K, hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hp.continuousOn) hl.locallyLipschitzOn
  exact hk.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hp

/-- Pointwise integrating factor estimate. Only continuity of A at interior times is needed. -/
theorem appendix_gronwall_factor {R : ℝ} {E A : ℝ → ℝ} (hr : 0 ≤ R)
    (he : ContinuousOn E (Icc 0 R))
    (hd : ∀ x ∈ Ioo (0 : ℝ) R, DifferentiableAt ℝ E x)
    (ha : ContinuousOn A (Ioo 0 R)) (hi : IntervalIntegrable A volume 0 R)
    (hb : ∀ x ∈ Ioo (0 : ℝ) R, deriv E x ≤ A x * E x) :
    Real.exp (-(∫ s in (0 : ℝ)..R, A s)) * E R ≤ E 0 := by
  let w := fun t => Real.exp (-(∫ s in (0 : ℝ)..t, A s))
  have hc : ContinuousOn w (Icc 0 R) := by
    rw [← uIcc_of_le hr]
    exact (gronwall_factor_ac hi).continuousOn
  have hanti : AntitoneOn (fun t => w t * E t) (Icc 0 R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hc.mul he)
      (f' := fun x => w x * (deriv E x - A x * E x))
    · rw [interior_Icc]
      intro x hx
      have hix : IntervalIntegrable A volume 0 x :=
        hi.mono_set (by rw [uIcc_of_le hx.1.le, uIcc_of_le hr]; exact Icc_subset_Icc_right hx.2.le)
      exact (gronwall_factor_deriv (hd x hx) (intervalIntegral.integral_hasDerivAt_right hix
        (ha.stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (ha.continuousAt (isOpen_Ioo.mem_nhds hx)))).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hb x hx))
  simpa [w] using hanti (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr

/-- Scalar uniqueness for the pointwise energy inequality in Appendix E. -/
theorem appendix_gronwall {T ν : ℝ} {E G F : ℝ → ℝ}
    (hn : 0 < ν) (ht : 0 < T) (he : ContinuousOn E (Ico 0 T)) (he0 : E 0 = 0)
    (hp : ∀ t ∈ Ico (0 : ℝ) T, 0 ≤ E t)
    (hd : ∀ t ∈ Ioo (0 : ℝ) T, DifferentiableAt ℝ E t)
    (hf : ContinuousOn F (Ioo 0 T))
    (hi : ∀ R ∈ Ioo (0 : ℝ) T, IntegrableOn (fun t => F t ^ 2) (Ioo (0 : ℝ) R))
    (hb : ∀ t ∈ Ioo (0 : ℝ) T, (1 / 2) * deriv E t + ν * G t ^ 2 ≤
      E t + Real.sqrt (E t) * G t * F t) :
    ∀ t ∈ Ico (0 : ℝ) T, E t = 0 := by
  intro R hR
  rcases hR.1.eq_or_lt with h | hr
  · exact h ▸ he0
  have hs : Ioo (0 : ℝ) R ⊆ Ioo 0 T := Ioo_subset_Ioo_right hR.2.le
  have hw := appendix_gronwall_factor hr.le
    (he.mono (ordConnected_Ico.out ⟨le_rfl, ht⟩ hR))
    (fun x hx => hd x (hs hx))
    (continuousOn_const.add (((hf.mono hs).pow 2).div_const ν))
    (gronwall_integrable ν hr.le (hi R ⟨hr, hR.2⟩))
    (fun x hx => gronwall_deriv_bound hn (hp x (Ioo_subset_Ico_self (hs hx))) (hb x (hs hx)))
  rw [he0] at hw
  exact le_antisymm (nonpos_of_mul_nonpos_right hw (Real.exp_pos _)) (hp R hR)

/-- Integrating factor estimate for an absolutely continuous energy and an integrable A.
The Lebesgue differentiation theorem gives the derivative of the primitive almost everywhere. -/
theorem appendix_gronwall_factor_ae {R : ℝ} {E A : ℝ → ℝ} (hr : 0 ≤ R)
    (he : AbsolutelyContinuousOnInterval E 0 R) (hi : IntervalIntegrable A volume 0 R)
    (hb : ∀ᵐ x ∂volume.restrict (Ioo 0 R), deriv E x ≤ A x * E x) :
    Real.exp (-(∫ s in (0 : ℝ)..R, A s)) * E R ≤ E 0 := by
  have hw := (gronwall_factor_ac hi).fun_mul he
  have hn : (∫ t in (0 : ℝ)..R,
      deriv (fun x => Real.exp (-(∫ s in (0 : ℝ)..x, A s)) * E x) t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hb, ae_restrict_of_ae he.ae_differentiableAt,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral] with x hx hbx hdx hax
    have hxu : x ∈ uIcc (0 : ℝ) R := by
      rw [uIcc_of_le hr]
      exact Ioo_subset_Icc_self hx
    rw [(gronwall_factor_deriv (hdx hxu) (hax hxu 0 left_mem_uIcc)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hbx)
  rw [hw.integral_deriv_eq_sub] at hn
  simpa using sub_nonpos.mp hn

/-- Almost-everywhere uniqueness. Absolute continuity on each [0,R] supplies the
derivative of E almost everywhere. F need only be square integrable up to each R. -/
theorem appendix_gronwall_ae {T ν : ℝ} {E G F : ℝ → ℝ}
    (hn : 0 < ν) (he : ∀ R ∈ Ioo (0 : ℝ) T, AbsolutelyContinuousOnInterval E 0 R)
    (he0 : E 0 = 0) (hp : ∀ t ∈ Ico (0 : ℝ) T, 0 ≤ E t)
    (hi : ∀ R ∈ Ioo (0 : ℝ) T, IntegrableOn (fun t => F t ^ 2) (Ioo (0 : ℝ) R))
    (hb : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (1 / 2) * deriv E t + ν * G t ^ 2 ≤
      E t + Real.sqrt (E t) * G t * F t) :
    ∀ t ∈ Ico (0 : ℝ) T, E t = 0 := by
  intro R hR
  rcases hR.1.eq_or_lt with h | hr
  · exact h ▸ he0
  have hs : Ioo (0 : ℝ) R ⊆ Ioo 0 T := Ioo_subset_Ioo_right hR.2.le
  have hw := appendix_gronwall_factor_ae hr.le (he R ⟨hr, hR.2⟩)
    (gronwall_integrable ν hr.le (hi R ⟨hr, hR.2⟩)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset hs hb]
        with x hx hbx
      exact gronwall_deriv_bound hn (hp x (Ioo_subset_Ico_self (hs hx))) hbx)
  rw [he0] at hw
  exact le_antisymm (nonpos_of_mul_nonpos_right hw (Real.exp_pos _)) (hp R hR)

end PipePoiseuille
