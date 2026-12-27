-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AxialProjection
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Compact test functions inside the pipe give periodic tests
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {φ : Space3 → ℝ}

/-- Add an integer number of periods. -/
def axialTranslate (Lz : ℝ) (k : ℤ) (x : Space3) : Space3 :=
  x + ((k : ℝ) * Lz) • basis3 2

lemma translate_z (Lz : ℝ) (k : ℤ) (x : Space3) :
    axialTranslate Lz k x 2 = x 2 + (k : ℝ) * Lz := by
  simp [axialTranslate,basis3]

lemma translate_rad (Lz : ℝ) (k : ℤ) (x : Space3) :
    rad3 (axialTranslate Lz k x) = rad3 x := by
  simp [rad3,radSq3,axialTranslate,basis3]

def periodicTest (Lz : ℝ) (φ : Space3 → ℝ) (x : Space3) : ℝ :=
  ∑' k : ℤ, φ (axialTranslate Lz k x)

private lemma translate_support (hs : tsupport φ ⊆ PipeFund Lz) (k : ℤ) (x : Space3)
    (h : φ (axialTranslate Lz k x) ≠ 0) :
    0 < x 2 + (k : ℝ) * Lz ∧ x 2 + (k : ℝ) * Lz < Lz := by
  rw [← translate_z]
  exact (hs (subset_closure (s := Function.support φ) h)).2

lemma periodicTest_eq (hL : 0 < Lz) (hs : tsupport φ ⊆ PipeFund Lz)
    (x : Space3) (hx : x ∈ PipeFund Lz) : periodicTest Lz φ x = φ x := by
  unfold periodicTest
  rw [tsum_eq_single (0 : ℤ)]
  · simp [axialTranslate]
  intro n hn
  by_contra h
  obtain ⟨h₁,h₂⟩ := translate_support hs n x h
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith only [h₁, hx.2.2, mul_le_mul_of_nonneg_right hle hL.le]
  · have hle : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [h₂, hx.2.1, mul_le_mul_of_nonneg_right hle hL.le]

lemma periodicTest_smooth (hL : 0 < Lz) (hs : tsupport φ ⊆ PipeFund Lz)
    (hc : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (periodicTest Lz φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let k : ℤ := -⌊x 2 / Lz⌋
  have hl : -Lz < x 2 + (k : ℝ) * Lz := by
    have h := (le_div_iff₀ hL).mp (Int.floor_le (x 2 / Lz))
    simp only [k,Int.cast_neg]
    linarith
  have hu : x 2 + (k : ℝ) * Lz < Lz := by
    have h := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x 2 / Lz))
    simp only [k,Int.cast_neg]
    linarith
  have hd : ContDiff ℝ ∞ (fun y => ∑ i ∈ ({k,k+1} : Finset ℤ), φ (axialTranslate Lz i y)) :=
    ContDiff.sum (fun i _ => hc.comp (by unfold axialTranslate; fun_prop))
  apply hd.contDiffAt.congr_of_eventuallyEq
  have ha : Continuous (fun y : Space3 => y 2 + (k : ℝ) * Lz) := by fun_prop
  filter_upwards [ha.continuousAt (Ioo_mem_nhds hl hu)] with y hy
  change -Lz < y 2 + (k : ℝ) * Lz ∧ y 2 + (k : ℝ) * Lz < Lz at hy
  apply tsum_eq_sum
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  by_contra h
  obtain ⟨h₁,h₂⟩ := translate_support hs i y h
  rcases (show i ≤ k-1 ∨ k+2 ≤ i by omega) with hle | hle
  · have h' : (i : ℝ) ≤ k - 1 := by exact_mod_cast hle
    linarith only [hy.2,h₁,mul_le_mul_of_nonneg_right h' hL.le]
  · have h' : (k : ℝ) + 2 ≤ i := by exact_mod_cast hle
    linarith only [hy.1,h₂,mul_le_mul_of_nonneg_right h' hL.le]

theorem periodicTest_admissible (hL : 0 < Lz) (hs : tsupport φ ⊆ PipeFund Lz)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    IsSmoothPeriodicPipeTest Lz (periodicTest Lz φ) := by
  refine ⟨⟨periodicTest_smooth hL hs hc,?_⟩,?_⟩
  · intro x
    have he (i : ℤ) : axialTranslate Lz i (shiftZ Lz x) = axialTranslate Lz (i + 1) x := by
      ext j
      fin_cases j <;> simp [axialTranslate,shiftZ,basis3,mkSpace3]
      ring
    simp only [periodicTest,he]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun i => φ (axialTranslate Lz i x))
  have hb : ∃ r < (1 : ℝ), ∀ x ∈ tsupport φ, rad3 x < r := by
    rcases (tsupport φ).eq_empty_or_nonempty with h | h
    · exact ⟨0,zero_lt_one,by simp [h]⟩
    obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn h
      (show Continuous rad3 by unfold rad3 radSq3; fun_prop).continuousOn
    have hr : rad3 x < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow,radSq3] using (hs hx).1)
    obtain ⟨r,ha,hb⟩ := exists_between hr
    exact ⟨r,hb,fun _ hy => lt_of_le_of_lt (hmax hy) ha⟩
  obtain ⟨r,hr,hh⟩ := hb
  refine ⟨r,hr,fun x hx => ?_⟩
  have hz (n : ℤ) : φ (axialTranslate Lz n x) = 0 := by
    by_contra h
    have ht := hh (axialTranslate Lz n x) (subset_closure (s := Function.support φ) h)
    rw [translate_rad] at ht
    exact hx.not_gt ht
  simp [periodicTest,hz]

lemma pipeFund_open (Lz : ℝ) : IsOpen (PipeFund Lz) := by
  have hz : Continuous (fun x : Space3 => x 2) := by fun_prop
  have hr : Continuous (fun x : Space3 => x 0 ^ 2 + x 1 ^ 2) := by fun_prop
  exact (isOpen_lt hr (continuous_const (y := (1 : ℝ)))).inter
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) hz).inter (isOpen_lt hz (continuous_const (y := Lz))))

/-- Periodic test functions uniquely determine the weak derivative as an L² class. -/
theorem weak_unique {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u v w : Space3 → F} {i : Fin 3} (hL : 0 < Lz)
    (hv : HasWeakDerivPipe Lz i u v) (hw : HasWeakDerivPipe Lz i u w) :
    ∀ᵐ x ∂pipeMeasure Lz, v x = w x := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have h₁ := hv.2.1.locallyIntegrable (by norm_num)
  have h₂ := hw.2.1.locallyIntegrable (by norm_num)
  have hm := (pipeFund_open Lz).measurableSet
  have hzero : ∀ᵐ x ∂pipeMeasure Lz, x ∈ PipeFund Lz → v x - w x = 0 := by
    apply (pipeFund_open Lz).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => v x - w x) ((h₁.sub h₂).locallyIntegrableOn _)
    intro g hg hk hs
    have ht := periodicTest_admissible hL hs hg hk
    have he := neg_injective ((hv.2.2 _ ht).symm.trans (hw.2.2 _ ht))
    have htest (f : Space3 → F) :
        (∫ x, g x • f x ∂pipeMeasure Lz) = ∫ x in PipeFund Lz, periodicTest Lz g x • f x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hm] with x hx
      rw [periodicTest_eq hL hs x hx]
    simp only [smul_sub]
    rw [integral_sub (h₁.integrable_smul_left_of_hasCompactSupport hg.continuous hk)
      (h₂.integrable_smul_left_of_hasCompactSupport hg.continuous hk),htest,htest,he,sub_self]
  filter_upwards [hzero,ae_restrict_mem hm] with x h hx using sub_eq_zero.mp (h hx)

end PipePoiseuille
