-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Volterra integral equations on the unit interval

Conjugating by an exponential weight turns an integral Lipschitz bound into a
contraction, independently of the size of the coefficients.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille

open Set MeasureTheory
open scoped NNReal

abbrev Radius := Icc (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extendRadius (f : C(Radius, E)) : ℝ → E := IccExtend zero_le_one f

omit [NormedSpace ℝ E] in
lemma extendRadius_continuous (f : C(Radius, E)) : Continuous (extendRadius f) :=
  continuous_IccExtend_iff.mpr f.continuous

omit [NormedSpace ℝ E] in
lemma extendRadius_val (f : C(Radius, E)) (r : Radius) : extendRadius f r = f r := by
  simp [extendRadius, IccExtend]

def expWeight (k : ℝ) (f : C(Radius, E)) : C(Radius, E) :=
  ⟨fun t => Real.exp (k * t.val) • f t, by fun_prop⟩

lemma expWeight_inverse (k : ℝ) (f : C(Radius, E)) : expWeight k (expWeight (-k) f) = f := by
  ext t
  change Real.exp (k * t.val) • Real.exp (-k * t.val) • f t = f t
  rw [smul_smul, ← Real.exp_add]
  simp

lemma exponential_integral (k t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (k * s) * k) = Real.exp (k * t) - 1 := by
  have h (s : ℝ) : HasDerivAt (fun r => Real.exp (k * r)) (Real.exp (k * s) * k) s := by
    simpa using ((hasDerivAt_id' s).const_mul k).exp
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
    (fun s _ => h s) ((by fun_prop : Continuous (fun s => Real.exp (k * s) * k)).intervalIntegrable _ _)

/-- The estimate for Volterra operators stated with the integral of a norm. -/
def VolterraBound (T : C(Radius, E) → C(Radius, E)) (K : ℝ) : Prop :=
  ∀ f g : C(Radius, E), ∀ r : Radius, ‖T f r - T g r‖ ≤
    K * ∫ s in (0 : ℝ)..r.val, ‖extendRadius f s - extendRadius g s‖

lemma volterra_weight (T : C(Radius, E) → C(Radius, E)) {K : ℝ}
    (hK : 0 < K) (hT : VolterraBound T K) :
    ContractingWith (1 / 2 : ℝ≥0) (fun f => expWeight (-(2 * K)) (T (expWeight (2 * K) f))) := by
  let k := 2 * K
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro r
  let F := expWeight k f
  let G := expWeight k g
  let d := ‖f - g‖
  have hd : 0 ≤ d := norm_nonneg _
  have hk : 0 < k := by unfold k; positivity
  have hi : (∫ s in (0 : ℝ)..r.val, ‖extendRadius F s - extendRadius G s‖) ≤
      ∫ s in (0 : ℝ)..r.val, (Real.exp (k * s) * k) * (d / k) := by
    refine intervalIntegral.integral_mono_on r.property.1
      (((extendRadius_continuous F).sub (extendRadius_continuous G)).norm.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun s => (Real.exp (k * s) * k) * (d / k))).intervalIntegrable _ _) ?_
    intro s hs
    let x : Radius := ⟨s, hs.1, hs.2.trans r.property.2⟩
    rw [show extendRadius F s = F x from extendRadius_val F x,
        show extendRadius G s = G x from extendRadius_val G x]
    change ‖Real.exp (k * s) • f x - Real.exp (k * s) • g x‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc (Real.exp (k * s)) k,
      mul_div_cancel₀ d hk.ne']
    exact mul_le_mul_of_nonneg_left ((f - g).norm_coe_le_norm x) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const, exponential_integral] at hi
  have hb : ‖T F r - T G r‖ ≤ Real.exp (k * r.val) * (1 / 2 * d) := by
    refine ((hT F G r).trans (mul_le_mul_of_nonneg_left hi hK.le)).trans ?_
    have he : K * ((Real.exp (k * r.val) - 1) * (d / k)) =
        (Real.exp (k * r.val) - 1) * (1 / 2 * d) := by
      unfold k; field_simp
    rw [he]; linarith only [hd]
  change ‖Real.exp (-k * r.val) • T F r - Real.exp (-k * r.val) • T G r‖ ≤ 1 / 2 * d
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add]
  simp

theorem volterra_solution [CompleteSpace E] (T : C(Radius, E) → C(Radius, E)) {K : ℝ}
    (hK : 0 < K) (hT : VolterraBound T K) : ∃ f, T f = f := by
  have hc := volterra_weight T hK hT
  let y := ContractingWith.fixedPoint _ hc
  refine ⟨expWeight (2 * K) y, ?_⟩
  have he : expWeight (-(2 * K)) (T (expWeight (2 * K) y)) = y := hc.fixedPoint_isFixedPt
  exact (expWeight_inverse (2 * K) _).symm.trans (congrArg (expWeight (2 * K)) he)

section Mean
variable [CompleteSpace E]

/-- A regular primitive for the Euler equation u' + p u / r = f. -/
def eulerPrimitive (p : ℕ) (f : ℝ → E) (r : ℝ) : E :=
  (r ^ p)⁻¹ • ∫ s in (0 : ℝ)..r, s ^ p • f s

omit [CompleteSpace E] in
lemma eulerPrimitive_zero (p : ℕ) (f : ℝ → E) : eulerPrimitive p f 0 = 0 := by
  simp [eulerPrimitive]

omit [CompleteSpace E] in
lemma eulerPrimitive_bound (p : ℕ) {f : ℝ → E} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    ‖eulerPrimitive p f r‖ ≤ ∫ s in (0 : ℝ)..r, ‖f s‖ := by
  rcases hr.eq_or_lt with h|hr
  · subst r; simp [eulerPrimitive_zero]
  unfold eulerPrimitive
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (intervalIntegral.norm_integral_le_integral_norm hr.le).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hr.le
    (((continuous_id.pow p).smul hf).norm.intervalIntegrable _ _)
    ((continuous_const.mul hf.norm).intervalIntegrable _ _) ?_
  intro t ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 p)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 p) (norm_nonneg _)

omit [CompleteSpace E] in
lemma eulerPrimitive_sub (p : ℕ) {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    eulerPrimitive p f r - eulerPrimitive p g r = eulerPrimitive p (fun t => f t - g t) r := by
  simp only [eulerPrimitive, smul_sub]
  rw [← smul_sub]
  erw [intervalIntegral.integral_sub (((continuous_id.pow p).smul hf).intervalIntegrable _ _)
    (((continuous_id.pow p).smul hg).intervalIntegrable _ _)]
  rfl

lemma eulerPrimitive_continuousAt (p : ℕ) {f : ℝ → E} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (eulerPrimitive p f) r := by
  have hfun : Continuous (fun t : ℝ => t ^ p • f t) := (continuous_id.pow p).smul hf
  exact ((continuousAt_id.pow p).inv₀ (pow_ne_zero p hr.ne')).smul
    (intervalIntegral.integral_hasDerivAt_right (hfun.intervalIntegrable 0 r)
      (hfun.stronglyMeasurable.stronglyMeasurableAtFilter) hfun.continuousAt).continuousAt

lemma eulerPrimitive_continuous (p : ℕ) {f : ℝ → E} (hf : Continuous f) :
    ContinuousOn (eulerPrimitive p f) Radius := by
  intro r hr
  rcases hr.1.eq_or_lt with h|h
  · subst r
    rw [ContinuousWithinAt, eulerPrimitive_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hprim : Continuous (fun x => ∫ s in (0 : ℝ)..x, ‖f s‖) :=
      intervalIntegral.continuous_primitive (fun a b => hf.norm.intervalIntegrable a b) 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Filter.Tendsto (fun x => ∫ s in (0 : ℝ)..x, ‖f s‖) (nhdsWithin (0 : ℝ) Radius) (nhds 0)
        from by simpa only [ContinuousWithinAt, intervalIntegral.integral_same] using
          hprim.continuousWithinAt (x := 0) (s := (Radius : Set ℝ))) ?_ ?_
    · exact Filter.Eventually.of_forall fun t => norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with t ht using eulerPrimitive_bound p hf ht.1
  · exact (eulerPrimitive_continuousAt p hf h).continuousWithinAt

/-- Integral equation for a bounded continuous vector of radial coefficients. -/
theorem euler_equation (p : ℕ) (A B : C(Radius, E →L[ℝ] E)) (g : C(Radius, E)) :
    ∃ f : ℝ → E, Continuous f ∧ ∀ r : Radius, f r.val =
      g r + A r (eulerPrimitive 0 f r.val) + B r (eulerPrimitive p f r.val) := by
  let S (q : ℕ) (f : C(Radius, E)) : C(Radius, E) :=
    ⟨fun r => eulerPrimitive q (extendRadius f) r.val,
     continuousOn_iff_continuous_domRestrict.mp (eulerPrimitive_continuous q (extendRadius_continuous f))⟩
  let T (f : C(Radius, E)) : C(Radius, E) :=
    ⟨fun r => g r + A r (S 0 f r) + B r (S p f r),
      (g.continuous.add (A.continuous.clm_apply (S 0 f).continuous)).add
        (B.continuous.clm_apply (S p f).continuous)⟩
  have hv : VolterraBound T (‖A‖ + ‖B‖ + 1) := by
    intro f h r
    let d := ∫ s in (0 : ℝ)..r.val, ‖extendRadius f s - extendRadius h s‖
    have hb (q : ℕ) : ‖S q f r - S q h r‖ ≤ d := by
      change ‖eulerPrimitive q (extendRadius f) r.val - eulerPrimitive q (extendRadius h) r.val‖ ≤ d
      rw [eulerPrimitive_sub q (extendRadius_continuous f) (extendRadius_continuous h)]
      exact eulerPrimitive_bound q ((extendRadius_continuous f).sub (extendRadius_continuous h)) r.property.1
    have hd : 0 ≤ d := (norm_nonneg _).trans (hb 0)
    have hc (C : C(Radius, E →L[ℝ] E)) (q : ℕ) :
        ‖C r (S q f r - S q h r)‖ ≤ ‖C‖ * d :=
      ((C r).le_opNorm _).trans (mul_le_mul (C.norm_coe_le_norm _) (hb q) (norm_nonneg _) (norm_nonneg C))
    have he : T f r - T h r = A r (S 0 f r - S 0 h r) + B r (S p f r - S p h r) := by
      simp only [T, ContinuousMap.coe_mk, map_sub]
      abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add (hc A 0) (hc B p)).trans
      (by change _ ≤ (‖A‖ + ‖B‖ + 1) * d; linarith only [hd]))
  obtain ⟨f, hf⟩ := volterra_solution T (by positivity) hv
  refine ⟨extendRadius f, extendRadius_continuous f, ?_⟩
  intro r
  rw [extendRadius_val]
  exact (congrArg (fun h : C(Radius, E) => h r) hf).symm

lemma eulerPrimitive_deriv (p : ℕ) {f : ℝ → E} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (eulerPrimitive p f) (f r - ((p : ℝ) / r) • eulerPrimitive p f r) r := by
  have hfun : Continuous (fun t : ℝ => t ^ p • f t) := (continuous_id.pow p).smul hf
  have hp : HasDerivAt (fun s : ℝ => s ^ p) ((p : ℝ) * r ^ p / r) r := by
    have hpow : HasDerivAt (fun s : ℝ => s ^ p) ((p : ℝ) * r ^ (p - 1) * 1) r :=
      (hasDerivAt_id' r).pow p
    convert hpow using 1
    cases p with
    | zero => simp
    | succ p =>
      rw [pow_succ, Nat.add_sub_cancel]
      field_simp
  have hi := intervalIntegral.integral_hasDerivAt_right (hfun.intervalIntegrable 0 r)
    hfun.stronglyMeasurable.stronglyMeasurableAtFilter hfun.continuousAt
  have hrp := pow_ne_zero p hr.ne'
  have hd := (hp.inv hrp).smul hi
  unfold eulerPrimitive
  convert hd using 1
  simp only [Pi.inv_apply, smul_smul, inv_mul_cancel₀ hrp, one_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- A nonzero forcing with both integral kernels present at unit strength. -/
lemma euler_nonzero_witness :
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 1 ∧ ∀ r : Radius,
      f r.val = 1 + eulerPrimitive 0 f r.val + eulerPrimitive 2 f r.val := by
  let A := ContinuousMap.const Radius (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨f, hf, he⟩ := euler_equation 2 A A (ContinuousMap.const Radius (1 : ℝ))
  refine ⟨f, hf, ?_, he⟩
  simpa [A, eulerPrimitive_zero] using he ⟨0, left_mem_Icc.mpr zero_le_one⟩

end Mean

end PipePoiseuille
