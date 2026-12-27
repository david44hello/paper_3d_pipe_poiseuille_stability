-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import all PipePoiseuille.Proofs.CylindricalMaps
import all PipePoiseuille.Proofs.OrbitTransfer
public import PipePoiseuille.Proofs.OrbitOperators

/-!
# Continuous lift-up work in the weak energy equation
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {u₀ : Space3 → Space3C} {u : ℝ → Space3 → Space3C}

private lemma moment_map (Lz : ℝ) : ∃ P, RepresentsComponent Lz WfieldC P := by
  let c := fun (f : Space3 → Space3C) (x : Space3) => (min 1 (rad3 x) : ℝ) • compR_C f x
  have he (f : Space3 → Space3C) : ∀ᵐ x ∂pipeMeasure Lz, WfieldC f x = c f x := by
    filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
    have h : rad3 x ≤ 1 := Real.sqrt_le_one.mpr hx.1.le
    unfold c
    rw [radial_moment_identity,min_eq_right h,Complex.real_smul]
  have hm (X : PipeVelocity Lz) : MemLp (c X) 2 (pipeMeasure Lz) :=
    (cylindrical_mem (Lp.memLp X)).2.2.ae_eq (he X)
  have hb (f : Space3 → Space3C) (x : Space3) : ‖c f x‖ ≤ ‖f x‖ := by
    unfold c
    rw [norm_smul,Real.norm_of_nonneg (le_min zero_le_one (show 0 ≤ rad3 x from Real.sqrt_nonneg _))]
    apply (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (cylindrical_sq f x))
  have hc (f g : Space3 → Space3C) (x : Space3) (h : f x = g x) : c f x = c g x := by
    simp only [c,compR_C,WfieldC,h]
  have ha (f g) : c (f+g) = c f + c g := by
    funext x
    by_cases h : rad3 x = 0 <;> simp [c,compR_C,WfieldC,h,Complex.real_smul]
    ring
  have hs (a : ℂ) (f) : c (a • f) = a • c f := by
    funext x
    by_cases h : rad3 x = 0 <;> simp [c,compR_C,WfieldC,h,Complex.real_smul]
    ring
  obtain ⟨P,hP⟩ := component_exists c hm hc ha hs hb
  refine ⟨P,fun X f hx => ?_⟩
  filter_upwards [hP _ _ hx,he f] with x ha' he' using ha'.trans he'.symm

theorem continuous_work (hL : 0 < Lz) (hν : 0 < ν) (h₀ : InHPipeC Lz u₀)
    (hu : IsSemigroupSol Lz ν u₀ u) :
    ∃ W : ℝ → ℝ, ContinuousOn W (Ici 0) ∧ ∀ t : ℝ, 0 < t →
      HasDerivAt (fun a => normL2Pipe Lz (u a) ^ 2)
        (W t - 2 * ν * normGradL2Pipe Lz (u t) ^ 2) t ∧
      W t ≤ 2 * normL2Pipe Lz (u t) ^ 2 ∧
      W t ≤ 2 * (normL2Pipe Lz (compR_C (u t)) ^ 2 + normL2Pipe Lz (compZ_C (u t)) ^ 2) := by
  obtain ⟨U,hU,hc⟩ := lift_orbit hu
  obtain ⟨P,hP⟩ := moment_map Lz
  obtain ⟨Z,hZ⟩ := axial_map Lz
  let W := fun t => 4 * (inner ℂ (P (U t)) (Z (U t))).re
  have hw : ContinuousOn W (Ici 0) := continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn
      ((P.continuous.comp_continuousOn hc).inner (𝕜 := ℂ) (Z.continuous.comp_continuousOn hc)))
  refine ⟨W,hw,fun t ht => ?_⟩
  obtain ⟨r,z,hcomp,p,hp,hd⟩ := orbit_energy hL ν u₀ u hν h₀ hu t ht
  have hv : P (U t) = p := by
    apply Lp.ext
    filter_upwards [hP _ _ (hU t ht.le),hcomp,hp] with x ha hb hc'
    rw [ha,hc',hb.1,radial_moment_identity]
  have hz : Z (U t) = z := by
    apply Lp.ext
    filter_upwards [hZ _ _ (hU t ht.le),hcomp] with x ha hb using ha.trans hb.2.symm
  have hR : ‖r‖ = normL2Pipe Lz (compR_C (u t)) := pipe_norm_ae (hcomp.mono fun _ h => h.1)
  have hZ' : ‖z‖ = normL2Pipe Lz (compZ_C (u t)) := pipe_norm_ae (hcomp.mono fun _ h => h.2)
  have hcross := (Complex.re_le_norm (inner ℂ p z)).trans
    ((norm_inner_le_norm p z).trans (mul_le_mul_of_nonneg_right (radial_contraction hp) (norm_nonneg z)))
  have hsq : ‖r‖ ^ 2 + ‖z‖ ^ 2 ≤ ‖U t‖ ^ 2 := by
    rw [pipe_signal_sq,pipe_signal_sq,pipe_signal_sq]
    have hi (w : PipeScalar Lz) := (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
    rw [← integral_add (hi r) (hi z)]
    apply integral_mono_ae ((hi r).add (hi z)) ((memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (U t))).mp (Lp.memLp _))
    filter_upwards [hU t ht.le,hcomp] with x hx hy
    simp only [Pi.add_apply,hx,hy.1,hy.2]
    exact cylindrical_sq _ _
  rw [pipe_norm_ae (hU t ht.le)] at hsq
  unfold W
  rw [hv,hz,← hR,← hZ']
  exact ⟨hd,by linarith only [hcross,hsq,sq_nonneg (‖r‖ - ‖z‖)],
    by linarith only [hcross,sq_nonneg (‖r‖ - ‖z‖)]⟩

end PipePoiseuille
