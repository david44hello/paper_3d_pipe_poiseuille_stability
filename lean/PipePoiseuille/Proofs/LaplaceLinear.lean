-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.OrbitLaplace
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Linearity of continuous orbits by uniqueness of Laplace transforms
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def LaplaceAt (U : ℝ → E) (s : ℂ) (a : E) : Prop :=
  IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • U t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • U t) = a

private lemma zero_transform {U : ℝ → E} (hc : ContinuousOn U (Ici 0))
    (hz : ∀ s : ℂ, s.re = 0 → LaplaceAt U s 0) (t : ℝ) (ht : 0 < t) : U t = 0 := by
  let f := (Ioi (0 : ℝ)).indicator U
  have hi : Integrable f := (integrable_indicator_iff measurableSet_Ioi).mpr (by
    simpa using (hz 0 rfl).1)
  have he : 𝓕 f = (0 : ℝ → E) := by
    funext ξ
    let s := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    rw [Real.fourier_real_eq_integral_exp_smul,Pi.zero_apply,← (hz s (by simp [s])).2,
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr,show f r = U r from indicator_of_mem hr U]
      congr 2
      unfold s
      push_cast
      ring
    simp [f,hr]
  have hf : ContinuousAt f t := by
    apply (hc.continuousAt (Ici_mem_nhds ht)).congr
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact (indicator_of_mem hr U).symm
  have h := hi.fourierInv_fourier_eq (by rw [he]; exact integrable_zero _ _ _) hf
  rw [he,Real.fourierInv_eq,show f t = U t from indicator_of_mem (mem_Ioi.mpr ht) U] at h
  simpa using h.symm

lemma laplace_linear {U V W : ℝ → E} (hu : ContinuousOn U (Ici 0))
    (hv : ContinuousOn V (Ici 0)) (hw : ContinuousOn W (Ici 0))
    (a b : ℂ) (h₀ : W 0 = a • U 0 + b • V 0)
    (h : ∀ s : ℂ, s.re = 0 → ∃ R : E →L[ℂ] E,
      LaplaceAt U s (R (U 0)) ∧ LaplaceAt V s (R (V 0)) ∧ LaplaceAt W s (R (W 0)))
    (t : ℝ) (ht : 0 ≤ t) : W t = a • U t + b • V t := by
  rcases ht.eq_or_lt with he | ht
  · exact he ▸ h₀
  let D := fun t => W t - (a • U t + b • V t)
  have hc : ContinuousOn D (Ici 0) := hw.sub ((hu.const_smul a).add (hv.const_smul b))
  apply sub_eq_zero.mp
  refine zero_transform hc (fun s hs => ?_) t ht
  obtain ⟨R,⟨iu,eu⟩,⟨iv,ev⟩,⟨iw,ew⟩⟩ := h s hs
  let c := fun r : ℝ => Complex.exp (-s * (r : ℂ))
  have ed : (fun r : ℝ => Complex.exp (-s * (r : ℂ)) • D r) =
      fun r => c r • W r - (a • c r • U r + b • c r • V r) := by
    funext r
    change c r • (W r - (a • U r + b • V r)) = _
    rw [smul_sub,smul_add,smul_comm (c r) a,smul_comm (c r) b]
  unfold LaplaceAt
  rw [ed]
  refine ⟨iw.sub ((iu.smul a).add (iv.smul b)),?_⟩
  erw [integral_sub iw ((iu.smul a).add (iv.smul b)),integral_add (iu.smul a) (iv.smul b)]
  simp only [Pi.smul_apply,integral_smul,eu,ev,ew,h₀,map_add,map_smul,sub_self]

end PipePoiseuille
