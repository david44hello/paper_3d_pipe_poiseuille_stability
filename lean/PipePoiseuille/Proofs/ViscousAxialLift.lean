-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LiftPairing
public import PipePoiseuille.Proofs.DriftBound
public import PipePoiseuille.Proofs.ModeBounds

/-!
# The axial lift in the viscous forcing

The lift on the forcing side has the opposite sign to the lift in the drift.
Its coefficient is independent of the axial coordinate.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set

/-- The axial velocity induced by twice the horizontal moment. -/
def viscousLift (f : Space3 → Space3C) (x : Space3) := mkSpace3C 0 0 (2 * WfieldC f x)

private def liftIntoZ : ℂ →L[ℂ] Space3C :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (mkSpace3C 0 0 2)

private lemma liftIntoZ_apply (z : ℂ) : liftIntoZ z = mkSpace3C 0 0 (2 * z) := by
  ext i
  fin_cases i <;> simp [liftIntoZ, mkSpace3C, mul_comm]

/-- The axial lift acts by a bounded complex-linear map on pipe velocities. -/
theorem viscous_lift_map (Lz : ℝ) :
    ∃ A : PipeVelocity Lz →L[ℂ] PipeVelocity Lz,
      ∀ (X : PipeVelocity Lz) (f : Space3 → Space3C),
        (∀ᵐ x ∂pipeMeasure Lz, X x = f x) →
        ∀ᵐ x ∂pipeMeasure Lz, A X x = viscousLift f x := by
  obtain ⟨P, hP⟩ := lift_map Lz
  refine ⟨(liftIntoZ.compLpL 2 (pipeMeasure Lz)).comp P, fun X f hX => ?_⟩
  filter_upwards [liftIntoZ.coeFn_compLp (P X), hP X f hX] with x hx hw
  exact hx.trans (by rw [hw, liftIntoZ_apply]; rfl)

private lemma viscousLift_neg (f : Space3 → Space3C) : viscousLift f = -liftField f := by
  funext x
  ext i
  fin_cases i <;> simp [viscousLift, liftField, mkSpace3C]

private lemma viscousLift_multiplier (f : Space3 → Space3C) :
    pipeMultiplier 0 0 (-1) f = viscousLift f := by
  rw [viscousLift_neg]
  funext x
  simp [pipeMultiplier, liftField]

private lemma viscousLift_norm {Lz : ℝ} {f : Space3 → Space3C}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (viscousLift f) ≤ 2 * normL2Pipe Lz f := by
  rw [viscousLift_neg, normL2Pipe, normLpPipe, eLpNorm_neg]
  exact lift_norm hf

/-- Differentiating the coefficient gives twice a horizontal component in the
axial direction, and gives zero for an axial derivative. -/
private def liftCorrection (i : Fin 3) : Space3C →L[ℂ] Space3C :=
  if i = 2 then 0 else liftIntoZ.comp (projC i)

private lemma liftCorrection_norm {Lz : ℝ} {f : Space3 → Space3C}
    (hf : MemLp f 2 (pipeMeasure Lz)) (i : Fin 3) :
    normL2Pipe Lz (liftCorrection i ∘ f) ≤ 2 * normL2Pipe Lz f := by
  have hm := (liftCorrection i).comp_memLp' hf
  rw [← pipe_norm_ae hm.coeFn_toLp, ← pipe_norm_ae hf.coeFn_toLp]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp] with x hx hy
  rw [hx, hy]
  change ‖liftCorrection i (f x)‖ ≤ _
  by_cases hi : i = 2
  · rw [liftCorrection, ite_eq_left hi, zero_apply, norm_zero]
    positivity
  have he : ‖liftCorrection i (f x)‖ = 2 * ‖f x i‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [liftCorrection, ite_eq_right hi, ContinuousLinearMap.comp_apply, liftIntoZ_apply,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [mkSpace3C, projC]
  rw [he]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (f x) i) (by norm_num)

private lemma viscousLift_weak {Lz : ℝ} {f : Space3 → Space3C}
    (hf : InH1Pipe Lz f) (i : Fin 3) :
    HasWeakDerivPipe Lz i (viscousLift f)
      (fun x => liftCorrection i (f x) + viscousLift (weakDerivPipe Lz i f) x) := by
  have h := mult_weak (a := 0) (b := 0) (c := -1) hf i
  rw [viscousLift_multiplier] at h
  have hc (x : Space3) (l : Fin 3) :
      (∑ j, entryD 0 (-1) i l j x * vecComp f j x) = liftCorrection i (f x) l := by
    fin_cases i <;> fin_cases l <;>
      simp [entryD, Fin.sum_univ_three, vecComp, liftCorrection, liftIntoZ_apply, projC, mkSpace3C]
  have he : (joinComp fun l => multD f Lz 0 0 (-1) (i,l)) =
      fun x => liftCorrection i (f x) + viscousLift (weakDerivPipe Lz i f) x := by
    funext x
    ext l
    change (∑ j, entryD 0 (-1) i l j x * vecComp f j x) +
      (∑ j, pipeEntry 0 0 (-1) l j x * vecComp (weakDerivPipe Lz i f) j x) = _
    rw [hc, ← pipeEntry_sum, viscousLift_multiplier]
    rfl
  rwa [he] at h

/-- The product rule costs at most one additional horizontal component per derivative. -/
theorem viscous_lift_H1 {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3C}
    (hf : InH1Pipe Lz f) :
    InH1Pipe Lz (viscousLift f) ∧ normH1Pipe Lz (viscousLift f) ≤ 16 * normH1Pipe Lz f := by
  have hv : InH1Pipe Lz (viscousLift f) :=
    ⟨(viscousLift_weak hf 0).1, fun i => ⟨_, viscousLift_weak hf i⟩⟩
  refine ⟨hv, ?_⟩
  have h₀ : normL2Pipe Lz (viscousLift f) ≤ 2 * normH1Pipe Lz f :=
    (viscousLift_norm hf.1).trans (mul_le_mul_of_nonneg_left (value_le_H1 _ _) (by norm_num))
  have hd (i : Fin 3) :
      normL2Pipe Lz (weakDerivPipe Lz i (viscousLift f)) ^ 2 ≤ (4 * normH1Pipe Lz f) ^ 2 := by
    have hw := (hf.weak i).2.1
    have hm : MemLp (viscousLift (weakDerivPipe Lz i f)) 2 (pipeMeasure Lz) := by
      rw [viscousLift_neg]
      exact (lift_l2 hw).neg
    have he := weak_unique hL (hv.weak i) (viscousLift_weak hf i)
    have hb := linear_norm_bound ((liftCorrection i).comp_memLp' hf.1) hm 1 1
      (f := weakDerivPipe Lz i (viscousLift f))
      (by simpa only [one_smul, Function.comp_apply] using he)
    simp only [norm_one, one_mul] at hb
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg
    refine hb.trans ?_
    linarith only [liftCorrection_norm hf.1 i, viscousLift_norm hw,
      value_le_H1 Lz f, derivative_le_H1 Lz f i]
  change Real.sqrt (_ + normGradL2Pipe Lz (viscousLift f) ^ 2) ≤ _
  rw [Real.sqrt_le_iff, normGradL2Pipe, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
  linarith only [pow_le_pow_left₀ (by exact ENNReal.toReal_nonneg) h₀ 2,
    hd 0, hd 1, hd 2, sq_nonneg (normH1Pipe Lz f)]

/-- The axial lift preserves the vanishing axial mean on almost every slice. -/
theorem viscous_lift_mean {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3C}
    (hf : MemLp f 2 (pipeMeasure Lz)) (hm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) :
    ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (viscousLift f) x = 0 := by
  filter_upwards [pipe_slice_ae hf, hm] with x hi hx
  let A := liftIntoZ.comp ((x 0 : ℂ) • projC 0 + (x 1 : ℂ) • projC 1)
  have he (z : ℝ) : viscousLift f (mkSpace3 (x 0) (x 1) z) =
      A (f (mkSpace3 (x 0) (x 1) z)) := by
    unfold A
    rw [ContinuousLinearMap.comp_apply, liftIntoZ_apply]
    rfl
  unfold axialMeanC at hx ⊢
  have hz := (smul_eq_zero.mp hx).resolve_left (inv_ne_zero hL.ne')
  simp_rw [he]
  rw [A.integral_comp_comm hi, hz, map_zero, smul_zero]

end PipePoiseuille
