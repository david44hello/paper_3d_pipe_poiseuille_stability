-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ResolventMix
public import PipePoiseuille.Proofs.OrbitEquation

/-!
# A coercive estimate for the resolvent at two
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {u v f : Space3 → Space3C} {s : ℂ}

def liftField (u : Space3 → Space3C) (x : Space3) := mkSpace3C 0 0 (-2 * WfieldC u x)

def driftField (Lz : ℝ) (u : Space3 → Space3C) (x : Space3) :=
  (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x + liftField u x

private lemma lift_bound (x : Space3) (hx : x ∈ PipeFund Lz) (u : Space3 → Space3C) :
    2 * inner ℝ (WfieldC u x) (compZ_C u x) ≤ ‖u x‖ ^ 2 := by
  have h₁ : ‖WfieldC u x‖ ≤ ‖compR_C u x‖ := by
    have hrad : 0 ≤ rad3 x := Real.sqrt_nonneg _
    have hle : rad3 x ≤ 1 := Real.sqrt_le_one.mpr hx.1.le
    rw [radial_moment_identity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hrad]
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  have h₂ := (real_inner_le_norm (WfieldC u x) (compZ_C u x)).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  linarith only [h₂,sq_nonneg (‖compR_C u x‖ - ‖compZ_C u x‖),cylindrical_sq u x]

theorem scaled_estimate {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hL : 0 < Lz) (hν : 0 < ν)
    (hf : MemLp f 2 (pipeMeasure Lz)) (hu : SobolevResolvent Lz ν 2 (f + ((1-r : ℝ) : ℂ) • driftField Lz u) u) :
    normL2Pipe Lz u ≤ normL2Pipe Lz f ∧
    ν * normGradL2Pipe Lz u ^ 2 ≤ normL2Pipe Lz f ^ 2 := by
  obtain ⟨hd,hh,p,hp,_,he⟩ := hu
  obtain ⟨⟨hl,hl'⟩,⟨ha,ha'⟩,hP⟩ := weak_green hL u hd
  obtain ⟨hb,hb'⟩ := hP p hp
  have hi := (memLp_two_iff_integrable_sq_norm hh.1.1.aestronglyMeasurable).mp hh.1.1
  have hj := ((hl.const_mul ν).sub (ha.const_mul r)).sub hb
  have hw := l2_real_dot hh.1.1 hf
  have hforce : (∫ x, inner ℝ (u x) (f x) ∂pipeMeasure Lz) ≤ normL2Pipe Lz u * normL2Pipe Lz f := by
    rw [← pipe_norm_ae hh.1.1.coeFn_toLp,← pipe_norm_ae hf.coeFn_toLp]
    apply le_trans _ (real_inner_le_norm _ _)
    rw [L2.inner_def]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hh.1.1.coeFn_toLp,hf.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hle : normL2Pipe Lz u ^ 2 ≤ normL2Pipe Lz u * normL2Pipe Lz f - ν * normGradL2Pipe Lz u ^ 2 := by
    rw [← pipe_square hh.1.1]
    simp_rw [real_inner_self_eq_norm_sq]
    apply (integral_mono_ae hi (hw.add hj) ?_).trans
    · erw [integral_add hw hj,integral_sub ((hl.const_mul ν).sub (ha.const_mul r)) hb,integral_sub (hl.const_mul ν) (ha.const_mul r),
        integral_const_mul,integral_const_mul,hl',ha',hb']
      linarith only [hforce]
    filter_upwards [he,ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hmem
    have h := congrArg (fun w => inner ℝ (u x) w) hx
    have htwo : (2 : ℂ) • u x = (2 : ℝ) • u x := by rw [← Complex.coe_smul]; simp
    simp only [Pi.add_apply,Pi.smul_apply,driftField,liftField,htwo,Complex.coe_smul,inner_add_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,lift_work] at h
    simp only [Pi.add_apply,Pi.sub_apply,Complex.coe_smul,real_inner_smul_right]
    linarith only [h,mul_le_mul_of_nonneg_left (lift_bound x hmem u) hr,
      mul_le_mul_of_nonneg_right hr' (sq_nonneg ‖u x‖)]
  have h₁ : 0 ≤ normL2Pipe Lz u := ENNReal.toReal_nonneg
  have h₂ : 0 ≤ normL2Pipe Lz f := ENNReal.toReal_nonneg
  have h₃ := mul_nonneg hν.le (sq_nonneg (normGradL2Pipe Lz u))
  have h₄ : normL2Pipe Lz u ≤ normL2Pipe Lz f := by
    by_contra! h
    linarith only [hle,h₃,mul_lt_mul_of_pos_left h (h₂.trans_lt h)]
  exact ⟨h₄,by linarith only [hle,mul_le_mul_of_nonneg_right h₄ h₂,sq_nonneg (normL2Pipe Lz u)]⟩

theorem positive_estimate (hL : 0 < Lz) (hν : 0 < ν)
    (hf : MemLp f 2 (pipeMeasure Lz)) (hu : SobolevResolvent Lz ν 2 f u) :
    normL2Pipe Lz u ≤ normL2Pipe Lz f ∧
    ν * normGradL2Pipe Lz u ^ 2 ≤ normL2Pipe Lz f ^ 2 := by
  exact scaled_estimate zero_le_one le_rfl hL hν hf (by simpa using hu)

theorem coercive_kernel (hL : 0 < Lz) (hν : 0 < ν)
    (hu : SobolevResolvent Lz ν 2 0 u) : ∀ᵐ x ∂pipeMeasure Lz, u x = 0 := by
  have h := (positive_estimate hL hν MemLp.zero hu).1
  have hm := hu.2.1.1.1
  rw [← pipe_norm_ae hm.coeFn_toLp,show normL2Pipe Lz (0 : Space3 → Space3C) = 0 by
    simp [normL2Pipe,normLpPipe]] at h
  have he : hm.toLp u = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  filter_upwards [hm.coeFn_toLp,Lp.coeFn_zero Space3C 2 (pipeMeasure Lz)] with x hx hz
  rw [← hx,he,hz,Pi.zero_apply]

end PipePoiseuille
