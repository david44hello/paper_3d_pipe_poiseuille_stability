-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.TestDerivatives
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A squared oscillation bound along a line segment
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

namespace CompactPipe

def density (u : Space3 → Space3C) (x : Space3) := ∑ i : Fin 3, ‖partial3 i u x‖ ^ 2

lemma density_continuous {u : Space3 → Space3C} (hu : ContDiff ℝ ∞ u) :
    Continuous (density u) :=
  continuous_finsetSum _ fun i _ => (test_partial_continuous hu i).norm.pow 2

def chord (x y : Space3) (t : ℝ) := (1-t) • x + t • y

lemma directional_bound (u : Space3 → Space3C) (p d : Space3) :
    ‖fderiv ℝ u p d‖ ^ 2 ≤ 3 * ‖d‖ ^ 2 * density u p := by
  have he : d = ∑ i : Fin 3, d i • basis3 i := by
    ext j
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp [basis3]
  have hd (i : Fin 3) : ‖d i • (fderiv ℝ u p) (basis3 i)‖ ≤ ‖d‖ * ‖partial3 i u p‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le d i) (norm_nonneg _)
  have h : ‖fderiv ℝ u p d‖ ≤ ∑ i, ‖d‖ * ‖partial3 i u p‖ := by
    conv_lhs => rw [he,map_sum]
    simp_rw [map_smul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hd i)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [← Finset.mul_sum,mul_pow,density,Fin.sum_univ_three,Fin.sum_univ_three,mul_comm 3,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [sq_nonneg (‖partial3 0 u p‖ - ‖partial3 1 u p‖),
    sq_nonneg (‖partial3 0 u p‖ - ‖partial3 2 u p‖),sq_nonneg (‖partial3 1 u p‖ - ‖partial3 2 u p‖)]

private lemma square_average {g : ℝ → Space3C} (hg : Continuous g) :
    ‖∫ t in Ioc (0 : ℝ) 1, g t‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, ‖g t‖ ^ 2 := by
  let m := ∫ t in Ioc (0 : ℝ) 1, g t
  have hi : IntegrableOn g (Ioc 0 1) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : IntegrableOn (fun _ : ℝ => ‖m‖^2) (Ioc 0 1) := integrableOn_const (by simp)
  have hh : IntegrableOn (fun t => inner ℝ m (g t)) (Ioc 0 1) :=
    (continuous_const.inner (𝕜 := ℝ) hg).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => ‖g t‖ ^ 2) (Ioc 0 1) :=
    (hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := integral_mono (hh.const_mul 2) (hm.add hj) (fun t => by
    simp only [Pi.add_apply]
    linarith only [norm_sub_sq_real m (g t),sq_nonneg ‖m - g t‖])
  erw [integral_const_mul,integral_inner hi m,integral_add hm hj,setIntegral_const] at h
  change ‖m‖ ^ 2 ≤ _
  change 2 * inner ℝ m m ≤ _ at h
  simp [Measure.real] at h
  linarith only [h]

lemma chord_bound {u : Space3 → Space3C} (hu : ContDiff ℝ ∞ u) (x y : Space3)
    {d : ℝ} (hd : ‖y - x‖ ≤ d) :
    ‖u y - u x‖ ^ 2 ≤ 3 * d ^ 2 * ∫ t in Ioc (0 : ℝ) 1, density u (chord x y t) := by
  let g := fun t => fderiv ℝ u (chord x y t) (y-x)
  have hc : Continuous (chord x y) := by unfold chord; fun_prop
  have hg : Continuous g := ((hu.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const
  have hd' (t : ℝ) : HasDerivAt (u ∘ chord x y) (g t) t := by
    have h : HasDerivAt (chord x y) (y-x) t := by
      have he : chord x y = fun r : ℝ => x + r • (y-x) := by funext r; unfold chord; module
      rw [he]
      simpa using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hd' t) (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  simp only [Function.comp_apply,chord,sub_self,zero_smul,one_smul,zero_add,sub_zero,add_zero] at he
  rw [← he]
  apply (square_average hg).trans
  rw [← integral_const_mul]
  apply integral_mono ((hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((((density_continuous hu).comp hc).const_mul (3*d^2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  intro t
  apply (directional_bound u _ _).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    (by norm_num)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end CompactPipe

end PipePoiseuille
