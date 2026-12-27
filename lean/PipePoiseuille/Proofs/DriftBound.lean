-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PipeDrift

/-!
# Uniform bounds along the Stokes to Poiseuille continuation
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν r : ℝ} {u v f g : Space3 → Space3C}

def ScaledSol (Lz ν r : ℝ) (f u : Space3 → Space3C) : Prop :=
  IsResolventSol Lz ν 2 (f + ((1-r : ℝ) : ℂ) • driftField Lz u) u

lemma ScaledSol.sub (hL : 0 < Lz) (hu : ScaledSol Lz ν r f u) (hv : ScaledSol Lz ν r g v) :
    ScaledSol Lz ν r (f-g) (u-v) := by
  apply (IsResolventSol.sub hL hu hv).forcing_ae
  filter_upwards [drift_diff hL hu.1.1.1 hv.1.1.1] with x hx
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,hx,smul_sub]
  abel

lemma lift_norm (hu : MemLp u 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (liftField u) ≤ 2 * normL2Pipe Lz u := by
  rw [← pipe_norm_ae (lift_l2 hu).coeFn_toLp,← pipe_norm_ae hu.coeFn_toLp]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(lift_l2 hu).coeFn_toLp,hu.coeFn_toLp,ae_restrict_mem
    (pipeFund_open Lz).measurableSet] with x hx hy h
  rw [hx,hy]
  have hr : rad3 x ≤ 1 := Real.sqrt_le_one.mpr h.1.le
  have hh : ‖WfieldC u x‖ ≤ ‖u x‖ := by
    rw [radial_moment_identity,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ rad3 x from Real.sqrt_nonneg _)]
    apply (mul_le_of_le_one_left (norm_nonneg _) hr).trans
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (cylindrical_sq u x))
  have he : ‖liftField u x‖ = 2 * ‖WfieldC u x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [liftField,mkSpace3C]
  rw [he]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

lemma drift_norm (hu : InDomainLnu Lz u) :
    normL2Pipe Lz (driftField Lz u) ≤ normGradL2Pipe Lz u + 2 * normL2Pipe Lz u := by
  have hw := (hu.1.2 2).1
  have hm := base_product_l2 hw
  have h₁ : normL2Pipe Lz (poiseuilleV • weakDerivPipe Lz 2 u) ≤ normL2Pipe Lz (weakDerivPipe Lz 2 u) := by
    rw [← pipe_norm_ae hm.coeFn_toLp,← pipe_norm_ae hw.coeFn_toLp]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hm.coeFn_toLp,hw.coeFn_toLp,ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hy hz
    rw [hx,hy]
    change ‖poiseuilleV x • weakDerivPipe Lz 2 u x‖ ≤ _
    have hp : 0 ≤ poiseuilleV x := sub_nonneg.mpr hz.1.le
    rw [norm_smul,Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by unfold radSq3; positivity))
  have h₂ : normL2Pipe Lz (weakDerivPipe Lz 2 u) ≤ normGradL2Pipe Lz u :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i u) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))
  have h := linear_norm_bound hm (lift_l2 hu.1.1.1) 1 1 (f := driftField Lz u)
    (ae_of_all _ fun x => by rw [driftField,Complex.coe_smul,one_smul,one_smul]; rfl)
  simp only [norm_one,one_mul] at h
  exact h.trans (add_le_add (h₁.trans h₂) (lift_norm hu.1.1.1))

def driftCost (ν : ℝ) := (Real.sqrt ν)⁻¹ + 2

theorem ScaledSol.bound (hL : 0 < Lz) (hν : 0 < ν) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : MemLp f 2 (pipeMeasure Lz)) (hu : ScaledSol Lz ν r f u) :
    normL2Pipe Lz (driftField Lz u) ≤ driftCost ν * normL2Pipe Lz f := by
  obtain ⟨hv,hg⟩ := scaled_estimate hr hr' hL hν hf (IsResolventSol.sobolev hu)
  apply (drift_norm hu.1).trans
  rw [driftCost,add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hv (by norm_num))
  rw [inv_mul_eq_div,le_div_iff₀ (Real.sqrt_pos.mpr hν)]
  apply le_of_sq_le_sq _ ENNReal.toReal_nonneg
  rwa [mul_pow,Real.sq_sqrt hν.le,mul_comm]

end PipePoiseuille
