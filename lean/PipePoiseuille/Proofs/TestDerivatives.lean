-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.WeakLinearity
public import PipePoiseuille.Proofs.PipeSections

/-!
# Smooth periodic functions have the expected weak partial derivatives
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {u v : Space3 → F}

lemma smooth_weak (hL : 0 < Lz) (hu : IsSmoothPeriodicPipe Lz u) (i : Fin 3) :
    HasWeakDerivPipe Lz i u (partial3 i u) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have h₁ := pipe_continuous_l2 hu.1.continuous Lz
  have h₂ := pipe_continuous_l2 (test_partial_continuous hu.1 i) Lz
  refine ⟨h₁,h₂,?_⟩
  intro φ hφ
  let w := φ • u
  have hc : ContDiff ℝ ∞ w := hφ.1.1.smul hu.1
  have hi := test_integrable h₁ (test_partial_continuous hφ.1.1 i)
  have hj := test_integrable h₂ hφ.1.1.continuous
  have he (x : Space3) : partial3 i w x =
      φ x • partial3 i u x + partial3 i φ x • u x := by
    unfold partial3 w
    rw [fderiv_smul (hφ.1.1.differentiable (by simp) x) (hu.1.differentiable (by simp) x)]
    rfl
  have hw : (∫ x, partial3 i w x ∂pipeMeasure Lz) = 0 := by
    let := InnerProductSpace.rclikeToReal ℂ F
    apply ext_inner_left ℝ
    intro y
    let f := fun x => inner ℝ y (w x)
    have hf : ContDiff ℝ ∞ f := contDiff_const.inner ℝ hc
    have hwall (x : Space3) (hx : radSq3 x = 1) : f x = 0 := by
      obtain ⟨r,hr,hz⟩ := hφ.2
      have hrad : rad3 x = 1 := by simp [rad3,hx]
      simp [f,w,hz x (hr.le.trans hrad.ge)]
    have hper (x) (_ : x ∈ PipeOpen) : f (shiftZ Lz x) = f x := by
      change inner ℝ y (φ (shiftZ Lz x) • u (shiftZ Lz x)) = inner ℝ y (φ x • u x)
      rw [hφ.1.2 x,hu.2 x]
    have hzero := pipe_derivative_zero hL hwall hper hf.continuous.continuousOn
      (hf.differentiable (by simp)).differentiableOn i (smooth_partial_integrable hf.contDiffOn i)
    rw [inner_zero_right,← integral_inner ((pipe_continuous_l2 (test_partial_continuous hc i) Lz).integrable
      (by norm_num)) y,← hzero]
    apply integral_congr_ae
    filter_upwards with x
    unfold partial3 f
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) (hc.differentiable (by simp) x),
      fderiv_const_apply,zero_apply,inner_zero_left,add_zero]
  simp_rw [he] at hw
  rw [integral_add hj hi,add_comm] at hw
  exact eq_neg_of_add_eq_zero_left hw

lemma IsSmoothPeriodicPipe.h1 (hL : 0 < Lz) (hu : IsSmoothPeriodicPipe Lz u) :
    InH1Pipe Lz u :=
  ⟨pipe_continuous_l2 hu.1.continuous Lz,fun i => ⟨_,smooth_weak hL hu i⟩⟩

omit [CompleteSpace F] in
lemma IsSmoothPeriodicPipeTest.mix (hu : IsSmoothPeriodicPipeTest Lz u)
    (hv : IsSmoothPeriodicPipeTest Lz v) (a b : ℂ) :
    IsSmoothPeriodicPipeTest Lz (a • u + b • v) := by
  refine ⟨⟨(contDiff_const.smul hu.1.1).add (contDiff_const.smul hv.1.1),?_⟩,?_⟩
  · intro x
    simp only [Pi.add_apply,Pi.smul_apply,hu.1.2 x,hv.1.2 x]
  obtain ⟨r,hr,hu'⟩ := hu.2
  obtain ⟨s,hs,hv'⟩ := hv.2
  refine ⟨max r s,max_lt hr hs,fun x hx => ?_⟩
  simp [hu' x ((le_max_left _ _).trans hx),hv' x ((le_max_right _ _).trans hx)]

end PipePoiseuille
