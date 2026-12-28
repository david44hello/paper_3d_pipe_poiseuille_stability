-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import PipePoiseuille.Proofs.HeatFlow
public import PipePoiseuille.Proofs.PipeDrift
public import PipePoiseuille.Proofs.WeakGreen

/-! # Appendix E. Linear work on a Sobolev time slice -/

@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS
open MeasureTheory

variable {L ν : ℝ} {u d : V} {p : Space3 → ℝ} {g : V}

private lemma embedded_inner (v w : Space3) :
    inner ℝ (realToComplex v) (realToComplex w) = inner ℝ w v := by
  rw [real_inner_comm v w]
  exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) realToComplexCLM).mp
    realToComplexCLM_norm v w

/-- The scalar pressure and its weak gradient commute with complexification. -/
private lemma embedded_pressure (hL : 0 < L) (hp : InH1Pipe L p) :
    InH1Pipe L (fun x => (p x : ℂ)) ∧
    ∀ᵐ x ∂pipeMeasure L, weakGradPipeC L (fun y => (p y : ℂ)) x =
      realToComplex (grad L p x) := by
  have hw (i : Fin 3) : HasWeakDerivPipe L i (fun x => (p x : ℂ))
      (fun x => Complex.ofReal (weakDerivPipe L i p x)) := by
    have hi : HasWeakDerivPipe L i p (weakDerivPipe L i p) := by
      rw [weakDerivPipe, dite_eq_left (hp.2 i)]
      exact (hp.2 i).choose_spec
    refine ⟨Complex.ofRealCLM.comp_memLp' hp.1, Complex.ofRealCLM.comp_memLp' hi.2.1, ?_⟩
    intro φ hφ
    have he := congrArg Complex.ofReal (hi.2.2 φ hφ)
    rw [Complex.ofReal_neg, ← integral_complex_ofReal, ← integral_complex_ofReal] at he
    simpa only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul] using he
  have hP : InH1Pipe L (fun x => (p x : ℂ)) :=
    ⟨(hw 0).1, fun i => ⟨_, hw i⟩⟩
  refine ⟨hP, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => weak_unique hL (hP.weak i) (hw i))] with x hx
  ext i
  fin_cases i
  · exact hx 0
  · exact hx 1
  · exact hx 2

private lemma embedded_lift (u : V) (x : Space3) :
    liftField (fun y => realToComplex (u y)) x =
      realToComplex (mkSpace3 0 0 (-2 * WfieldR u x)) := by
  simp [liftField, WfieldC, WfieldR, realToComplex, mkSpace3C, mkSpace3]

/-- The horizontal and axial squares control the adverse sign of the lift. -/
private lemma lift_lower_bound {x : Space3} (hx : x ∈ PipeOpen) (u : V) :
    -(‖u x‖ ^ 2) ≤ inner ℝ (mkSpace3 0 0 (-2 * WfieldR u x)) (u x) := by
  have hr : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := le_of_lt hx
  have hs := mul_le_mul_of_nonneg_right hr (sq_nonneg (u x 2))
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [mkSpace3, WfieldR, Real.norm_eq_abs]
  nlinarith only [hs, sq_nonneg (u x 0 - x 0 * u x 2), sq_nonneg (u x 1 - x 1 * u x 2)]

/-- Test the linear equation with the velocity. The equation itself gives
integrability of the source pairing, with no extra hypothesis on the source. -/
theorem linear_work (hL : 0 < L) (h : At L ν u d p g) :
    (∫ x, inner ℝ (d x) (u x) ∂pipeMeasure L) + ν * normGradL2Pipe L u ^ 2 ≤
      normL2Pipe L u ^ 2 + ∫ x, inner ℝ (g x) (u x) ∂pipeMeasure L := by
  obtain ⟨hu₀, hu, hp, hd, he⟩ := h
  let U := fun x => realToComplex (u x)
  let P := fun x => (p x : ℂ)
  obtain ⟨hU, hsecond⟩ := real_to_complex_H2 hL hu
  have hfirst := (real_to_complex_H1 hL hu.1).2
  have hdom : InDomainLnu L U :=
    ⟨hU, real_to_complex_H10Sigma hL hu₀ (ae_of_all _ fun _ => rfl)⟩
  have hnorm : normGradL2Pipe L U = normGradL2Pipe L u := by
    unfold normGradL2Pipe U
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_congr (hfirst i), real_to_complex_normL2 (hu.2 i).1]
  have hlap : ∀ᵐ x ∂pipeMeasure L, weakLapPipe L U x = realToComplex (weakLapPipe L u x) := by
    filter_upwards [ae_all_iff.mpr (fun i => hsecond i i)] with x hx
    rw [weakLapPipe, weakLapPipe, ← realToComplexCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => hx i
  obtain ⟨hP, hgrad⟩ := embedded_pressure hL hp
  obtain ⟨⟨hLap, eLap⟩, ⟨hAdv, eAdv⟩, hPress⟩ := weak_green hL U hdom
  obtain ⟨hPr, ePr⟩ := hPress P hP
  have hLift := l2_real_dot hdom.1.1.1 (lift_l2 hdom.1.1.1)
  have hlow : -(normL2Pipe L u ^ 2) ≤ ∫ x, inner ℝ (U x) (liftField U x) ∂pipeMeasure L := by
    have hsq := (memLp_two_iff_integrable_sq_norm hu.1.1.aestronglyMeasurable).mp hu.1.1
    rw [normL2Pipe_sq_eq_integral hu.1.1, ← integral_neg]
    apply integral_mono_ae hsq.neg hLift
    filter_upwards [ae_restrict_mem (pipeFund_open L).measurableSet] with x hx
    change -(‖u x‖ ^ 2) ≤ inner ℝ (U x) (liftField U x)
    unfold U
    rw [embedded_lift, embedded_inner]
    exact lift_lower_bound hx.1 u
  have hstep : ∀ᵐ x ∂pipeMeasure L, inner ℝ (g x) (u x) =
      inner ℝ (d x) (u x) - ν * inner ℝ (U x) (weakLapPipe L U x) +
      inner ℝ (U x) ((poiseuilleV x : ℂ) • weakDerivPipe L 2 U x) +
      inner ℝ (U x) (liftField U x) + inner ℝ (U x) (weakGradPipeC L P x) := by
    filter_upwards [he, hlap, hfirst 2, hgrad] with x hx hΔ hz hgradx
    rw [← hx, hΔ, Complex.coe_smul]
    unfold U P
    rw [hz, hgradx, embedded_lift]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      embedded_inner]
  have hD := real_inner_integrable hd hu.1.1
  have hJ := hD.sub (hLap.const_mul ν)
  have hK := hJ.add hAdv
  rw [integral_congr_ae hstep]
  erw [integral_add (hK.add hLift) hPr, integral_add hK hLift, integral_add hJ hAdv,
    integral_sub hD (hLap.const_mul ν), integral_const_mul, eLap, eAdv, ePr, hnorm]
  linarith only [hlow]

end PipePoiseuille.WeakNS
