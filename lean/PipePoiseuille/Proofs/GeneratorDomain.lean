-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import all PipePoiseuille.Proofs.CoerciveResolvent
public import PipePoiseuille.Proofs.StrongOrbits

/-!
# Identifying the resolvent range with the full weak domain
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {s : ℂ} {u v f : Space3 → Space3C}

instance state_complete (Lz : ℝ) : CompleteSpace (stateSpace Lz) :=
  (stateSpace_closed Lz).completeSpace_coe

lemma InDomainLnu.congr (hu : InDomainLnu Lz u) (hh : InHPipeC Lz v)
    (he : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) : InDomainLnu Lz v := by
  have h₁ := hu.1.1.congr he
  refine ⟨⟨h₁,fun i => ?_⟩,⟨h₁,?_⟩,hh.1⟩
  · rw [← weak_derivative_ae i he]
    exact hu.1.2 i
  intro ε hε
  obtain ⟨φ,hφ,hb⟩ := hu.2.1.2 ε hε
  refine ⟨φ,hφ,?_⟩
  have hd : ∀ᵐ x ∂pipeMeasure Lz, u x - φ x = v x - φ x :=
    he.mono fun _ hx => congrArg (· - _) hx
  have hw (i) := weak_derivative_ae (u := fun x => u x - φ x) (v := fun x => v x - φ x) i hd
  have hn : normL2Pipe Lz (fun x => u x - φ x) = normL2Pipe Lz (fun x => v x - φ x) := by
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2)
      (f := fun x => u x - φ x) (g := fun x => v x - φ x) hd)
  simp only [normH1Pipe,normGradL2Pipe,hw,hn] at hb
  exact hb

lemma SobolevResolvent.congr (hu : SobolevResolvent Lz ν s f u) (hh : InHPipeC Lz v)
    (he : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) : SobolevResolvent Lz ν s f v := by
  obtain ⟨hd,_,p,h₁,h₂,h₃⟩ := hu
  refine ⟨hd.congr hh he,hh,p,h₁,h₂,?_⟩
  have hl (x) : weakLapPipe Lz u x = weakLapPipe Lz v x := by
    unfold weakLapPipe
    exact Finset.sum_congr rfl fun i _ => by rw [weak_derivative_ae i he]
  filter_upwards [he,h₃] with x hx hy
  unfold WfieldC at hy ⊢
  rwa [hl,weak_derivative_ae 2 he,hx] at hy

lemma raw_force (hL : 0 < Lz) (ν : ℝ) (hu : InDomainLnu Lz u) (hh : InHPipeC Lz u) :
    ∃ g, MemLp g 2 (pipeMeasure Lz) ∧ SobolevResolvent Lz ν 2 g u := by
  let g := (2 : ℂ) • u - (ν : ℂ) • weakLapPipe Lz u + driftField Lz u
  have hl : MemLp (weakLapPipe Lz u) 2 (pipeMeasure Lz) :=
    memLp_finsetSum _ (f := fun i => weakDerivPipe Lz i (weakDerivPipe Lz i u))
      (fun i _ => ((hu.1.2 i).weak i).2.1)
  have hp : IsSmoothPeriodicPipe Lz (0 : Space3 → ℂ) := ⟨contDiff_const,fun _ => rfl⟩
  have hg : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz 0 x = 0 := by
    filter_upwards [ae_all_iff.mpr fun i =>
      weak_unique hL ((hp.h1 hL).weak i) (smooth_weak hL hp i)] with x hx
    apply PiLp.ext
    intro i
    change weakDerivPipe Lz i (0 : Space3 → ℂ) x = 0
    rw [hx i,partial3]
    simp
  refine ⟨g,((hh.1.1.const_smul _).sub (hl.const_smul _)).add (drift_mem hu),
    hu,hh,0,hp.h1 hL,hp.2,?_⟩
  filter_upwards [hg] with x hx
  simp only [g,hx,add_zero,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,driftField,liftField,add_assoc]

/-- A forcing perpendicular to the state space does no work. -/
private lemma perpendicular_zero (hL : 0 < Lz) (hν : 0 < ν)
    (hf : MemLp f 2 (pipeMeasure Lz)) (hu : SobolevResolvent Lz ν 2 f u)
    (hzero : (∫ x, inner ℝ (u x) (f x) ∂pipeMeasure Lz) = 0) :
    ∀ᵐ x ∂pipeMeasure Lz, u x = 0 := by
  obtain ⟨hd,hh,p,hp,_,he⟩ := hu
  obtain ⟨⟨hl,hl'⟩,⟨ha,ha'⟩,hP⟩ := weak_green hL u hd
  obtain ⟨hb,hb'⟩ := hP p hp
  have hi := (memLp_two_iff_integrable_sq_norm hh.1.1.aestronglyMeasurable).mp hh.1.1
  have hj := ((hl.const_mul ν).sub ha).sub hb
  have hw := l2_real_dot hh.1.1 hf
  have hle : (∫ x, ‖u x‖ ^ 2 ∂pipeMeasure Lz) ≤ 0 := by
    apply (integral_mono_ae hi (hw.add hj) ?_).trans
    · erw [integral_add hw hj,hzero,integral_sub ((hl.const_mul ν).sub ha) hb,integral_sub (hl.const_mul ν) ha,
        integral_const_mul,hl',ha',hb']
      linarith only [mul_nonneg hν.le (sq_nonneg (normGradL2Pipe Lz u))]
    filter_upwards [he,ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hmem
    have h := congrArg (fun w => inner ℝ (u x) w) hx
    have htwo : (2 : ℂ) • u x = (2 : ℝ) • u x := by rw [← Complex.coe_smul]; simp
    simp only [htwo,Complex.coe_smul,inner_add_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,lift_work] at h
    simp only [Pi.add_apply,Pi.sub_apply,Complex.coe_smul,real_inner_smul_right]
    linarith only [h,lift_bound x hmem u]
  have hz := le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
  have h := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi).mp hz
  filter_upwards [h] with x hx using norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

private lemma projection_work (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz))
    (hu : InHPipeC Lz u) :
    let X := (stateSpace Lz).orthogonalProjectionOnto (hf.toLp f)
    (∫ x, inner ℝ (u x) ((f - (X.val : Space3 → Space3C)) x) ∂pipeMeasure Lz) = 0 := by
  intro X
  let V := hu.1.1.toLp u
  have hv : V ∈ stateSpace Lz := (state_iff hL hu.1.1.coeFn_toLp).mpr hu
  have horth : inner ℂ V (hf.toLp f - X.val) = 0 :=
    inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero _ _ hv)
  have he : (∫ x, inner ℝ (u x) ((f - (X.val : Space3 → Space3C)) x) ∂pipeMeasure Lz) =
      (inner ℂ V (hf.toLp f - X.val)).re := by
    rw [L2.inner_def]
    refine Eq.trans ?_ (integral_re (L2.integrable_inner (𝕜 := ℂ) V (hf.toLp f - X.val)))
    apply integral_congr_ae
    filter_upwards [hu.1.1.coeFn_toLp,hf.coeFn_toLp,Lp.coeFn_sub (hf.toLp f) X.val] with x hx hy hz
    change V x = u x at hx
    change inner ℝ (u x) _ = (inner ℂ (V x) ((hf.toLp f - X.val) x)).re
    rw [hx,hz,Pi.sub_apply,Pi.sub_apply,hy,PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  rw [he,horth,Complex.zero_re]

theorem domain_forcing {hL : 0 < Lz} (H : LinearInputs Lz hL) (hν : 0 < ν)
    (s : ℂ) (Y : PipeState Lz) (hd : InDomainLnu Lz Y.val) :
    ∃ X : PipeState Lz, SobolevResolvent Lz ν s X.val Y.val := by
  have hy := state_mem hL Y
  obtain ⟨g,hg,hsol⟩ := raw_force hL ν hd hy
  let X := (stateSpace Lz).orthogonalProjectionOnto (hg.toLp g)
  obtain ⟨w,hw⟩ := stokes_to_positive hL hν (H.stokes_at_two ν hν) X.val
    (Lp.memLp _) (state_mem hL X).2
  have hs : SobolevResolvent Lz ν 2 (g - (X.val : Space3 → Space3C)) (Y.val - w) := by
    simpa only [one_smul,neg_smul,← sub_eq_add_neg] using hsol.mix hL hw.sobolev 1 (-1)
  have he : ∀ᵐ x ∂pipeMeasure Lz, w x = Y.val x := by
    have h := perpendicular_zero hL hν (hg.sub (Lp.memLp X.val)) hs (projection_work hL hg hs.2.1)
    filter_upwards [h] with x hx using (sub_eq_zero.mp hx).symm
  have hr := (hw.sobolev.congr hy he).shift s
  refine ⟨X + (s-2) • Y,hr.1,hr.2.1,?_⟩
  obtain ⟨p,hp,hper,h⟩ := hr.2.2
  refine ⟨p,hp,hper,?_⟩
  filter_upwards [h,Lp.coeFn_add X.val ((s-2) • Y.val),Lp.coeFn_smul (s-2) Y.val] with x hx ha hb
  change _ = (X.val + (s-2) • Y.val) x
  rw [hx,ha,Pi.add_apply,Pi.add_apply,hb]

end PipePoiseuille
