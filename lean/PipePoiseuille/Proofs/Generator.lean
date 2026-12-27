-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LaplaceLinear

/-!
# Identifying the infinitesimal generator from the Laplace formula
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {S : ℝ → E →L[ℂ] E} {s : ℂ} {R : E →L[ℂ] E}

private lemma laplace_restart
    (hm : ∀ r t, 0 ≤ r → 0 ≤ t → S (r+t) = S r * S t)
    (hl : ∀ X, LaplaceAt (fun t => S t X) s (R X))
    (X : E) (t : ℝ) (ht : 0 ≤ t) :
    S t (R X) = R (S t X) ∧
    S t (R X) = Complex.exp (s * (t : ℂ)) •
      (R X - ∫ a in (0 : ℝ)..t, Complex.exp (-s * (a : ℂ)) • S a X) := by
  let g := fun r : ℝ => Complex.exp (-s * (r : ℂ)) • S r X
  have hi : IntegrableOn g (Ioi 0) := (hl X).1
  have he : (∫ a in Ioi (0 : ℝ), g a) = R X := (hl X).2
  have h : S t (R X) = ∫ a in Ioi (0 : ℝ), S t (g a) := by
    rw [← he, (S t).integral_comp_comm hi]
  constructor
  · rw [h,← (hl (S t X)).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    dsimp only [g]
    rw [map_smul,← mul_apply_eq_comp,← mul_apply_eq_comp,
      ← hm _ _ ht ha.le, ← hm _ _ ha.le ht,add_comm]
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi hi ht
  have hs : R X - (∫ a in (0 : ℝ)..t, g a) = ∫ a in Ioi t, g a := by
    rw [← he,← hsub,sub_sub_cancel]
  have hadd : (∫ a in Ioi t, g a) = ∫ a in Ioi (0 : ℝ), g (a+t) := by
    rw [← (measurePreserving_add_right volume t).setIntegral_preimage_emb
      (Homeomorph.addRight t).toMeasurableEquiv.measurableEmbedding]
    have hpre : (fun a => a+t) ⁻¹' Ioi t = Ioi 0 := by ext; simp
    rw [hpre]
  change S t (R X) = Complex.exp (s * (t : ℂ)) • (R X - ∫ a in (0 : ℝ)..t, g a)
  rw [hs,hadd,← integral_smul,h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  dsimp only [g]
  rw [map_smul,smul_smul,← Complex.exp_add,Complex.ofReal_add,
    show s * (t : ℂ) + -s * (a+t) = -s * a by ring, add_comm a t,hm t a ht ha.le]
  rfl

theorem generator_iff
    (h₀ : S 0 = 1) (hm : ∀ r t, 0 ≤ r → 0 ≤ t → S (r+t) = S r * S t)
    (hc : ∀ X, ContinuousOn (fun t => S t X) (Ici 0))
    (hl : ∀ X, LaplaceAt (fun t => S t X) s (R X)) (X Y : E) :
    R X = Y ↔ HasDerivWithinAt (fun t => S t Y) (s • Y - X) (Ici 0) 0 := by
  have hd (v : E) : HasDerivWithinAt (fun t => S t (R v)) (s • R v - v) (Ici 0) 0 := by
    let g := fun a : ℝ => Complex.exp (-s * (a : ℂ)) • S a v
    have hgc : ContinuousOn g (Ici 0) :=
      (by fun_prop : Continuous (fun a : ℝ => Complex.exp (-s * (a : ℂ)))).continuousOn.smul (hc v)
    have hgi : HasDerivWithinAt (fun t => ∫ a in (0 : ℝ)..t, g a) (g 0) (Ici 0) 0 :=
      intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0) (by simp)
        ((hgc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
        ((hgc 0 le_rfl).mono Ioi_subset_Ici_self)
    have hw : HasDerivAt (fun t : ℝ => Complex.exp (s * (t : ℂ))) s 0 := by
      simpa using! (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul s).cexp)
    have h := hw.hasDerivWithinAt.smul (hgi.const_sub (R v))
    refine (h.congr_deriv ?_).congr_of_mem (fun t ht => (laplace_restart hm hl v t ht).2) self_mem_Ici
    simp [g,h₀,sub_eq_add_neg,add_comm]
  constructor
  · rintro rfl
    exact hd X
  intro h
  have he : HasDerivWithinAt (fun t => S t (R Y)) (R (s • Y - X)) (Ici 0) 0 := by
    have h' := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) h
    exact h'.congr_of_mem (fun t ht => (laplace_restart hm hl Y t ht).1) le_rfl
  have hu := (he.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    ((hd Y).derivWithin (uniqueDiffWithinAt_Ici _))
  rw [map_sub,map_smul] at hu
  exact sub_right_injective hu

lemma laplace_subspace {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Y : Submodule ℂ F} [CompleteSpace Y] {U : ℝ → Y} {X : Y}
    (h : LaplaceAt (fun t => (U t).val) s X.val) : LaplaceAt U s X := by
  let P := Y.orthogonalProjectionOnto
  have he (t : ℝ) : P (Complex.exp (-s * (t : ℂ)) • (U t).val) =
      Complex.exp (-s * (t : ℂ)) • U t := by simp [P]
  constructor
  · apply (P.integrable_comp h.1).congr
    exact ae_of_all _ he
  simp_rw [← he]
  rw [P.integral_comp_comm h.1,h.2]
  exact Y.orthogonalProjectionOnto_mem_subspace_eq_self X

end PipePoiseuille
