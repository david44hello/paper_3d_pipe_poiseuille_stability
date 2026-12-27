-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StaticInverse
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# The Fredholm alternative and the fixed-parameter inverse bound
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {s : ℂ} {T : MeanField Lz →L[ℂ] MeanField Lz}

lemma AtTwo.shift (ht : AtTwo Lz ν T) (s : ℂ) (X : MeanField Lz)
    {f : Space3 → Space3C} (he : ∀ᵐ x ∂pipeMeasure Lz, (X - (2-s) • T X).val x = f x) :
    ∃ v, IsResolventSol Lz ν s f v ∧ ∀ᵐ x ∂pipeMeasure Lz, (T X).val x = v x := by
  obtain ⟨v,hv,hx⟩ := ht X
  refine ⟨v,?_,hx⟩
  have hw := (hv.sobolev.shift s).represented hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
    (ae_of_all _ fun _ => rfl)
  apply hw.forcing_ae
  change ∀ᵐ x ∂pipeMeasure Lz, (X.val - (2-s) • (T X).val) x = f x at he
  filter_upwards [he,hx,Lp.coeFn_sub X.val ((2-s) • (T X).val),
    Lp.coeFn_smul (2-s) (T X).val] with x h₁ h₂ h₃ h₄
  rw [← h₁,h₃,Pi.sub_apply,h₄,Pi.smul_apply,h₂,Pi.add_apply,Pi.smul_apply,
    show s-2 = -(2-s) by abel,neg_smul,← sub_eq_add_neg]

/-- The right inverse of the bounded pencil acts on the auxiliary forcing.
The excluded eigenvalue would give a nonzero homogeneous pipe solution. -/
theorem AtTwo.pencil (ht : AtTwo Lz ν T) (hc : IsCompactOperator T)
    (hk : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0) :
    ∃ D : MeanField Lz →L[ℂ] MeanField Lz, ∀ X, D X - (2-s) • T (D X) = X := by
  let A := (2-s) • T
  have hA : IsCompactOperator A := hc.smul (2-s)
  rcases hA.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℂ)) one_ne_zero with h | h
  · obtain ⟨X,hX⟩ := h.exists_hasEigenvector
    have hfix : (2-s) • T X = X := (hX.apply_eq_smul).trans (one_smul _ _)
    have he : ∀ᵐ x ∂pipeMeasure Lz, (X - (2-s) • T X).val x = (0 : Space3 → Space3C) x := by
      rw [hfix,sub_self]
      exact Lp.coeFn_zero _ _ _
    obtain ⟨v,hv,he'⟩ := ht.shift s X he
    have hz : T X = 0 := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [he',hk v hv,Lp.coeFn_zero Space3C 2 (pipeMeasure Lz)] with x hx hy h₀
      exact (hx.trans hy).trans h₀.symm
    exact False.elim (hX.2 (hfix.symm.trans (by rw [hz,smul_zero])))
  · rw [spectrum.mem_resolventSet_iff,map_one] at h
    obtain ⟨D,hD⟩ := h
    refine ⟨↑D⁻¹,fun X => ?_⟩
    have hh : (1 - A) * (↑D⁻¹ : MeanField Lz →L[ℂ] MeanField Lz) = 1 := by
      rw [← hD,Units.mul_inv]
    exact DFunLike.congr_fun hh X

theorem static_fredholm (hL : 0 < Lz) (ht : AtTwo Lz ν T) (hc : IsCompactOperator T)
    (hk : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ f, MemLp f 2 (pipeMeasure Lz) →
      (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      (∃ v, IsResolventSol Lz ν s f v) ∧ ∀ v, IsResolventSol Lz ν s f v →
        normL2Pipe Lz v ≤ B * normL2Pipe Lz f := by
  obtain ⟨D,hD⟩ := ht.pencil hc hk
  let R := T.comp D
  refine ⟨‖R‖ + 1,by positivity,fun f hm hf => ?_⟩
  let X := asField hL hm hf
  have he : ∀ᵐ x ∂pipeMeasure Lz, (D X - (2-s) • T (D X)).val x = f x := by
    rw [hD]
    exact asField_ae hL hm hf
  obtain ⟨v,hv,hv'⟩ := ht.shift s (D X) he
  refine ⟨⟨v,hv⟩,fun w hw => ?_⟩
  have h := hw.sub hL hv
  rw [sub_self] at h
  have he' : ∀ᵐ x ∂pipeMeasure Lz, (R X).val x = w x := by
    filter_upwards [hk _ h,hv'] with x hx hy using hy.trans (sub_eq_zero.mp hx).symm
  rw [← pipe_norm_ae he',← asField_norm hL hm hf]
  exact (R.le_opNorm X).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end PipePoiseuille
