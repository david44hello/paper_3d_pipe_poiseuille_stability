-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AxialProjection
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# The closed subspace of fields with vanishing axial mean
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ}

def verticalSet (S : Set Horizontal) : Set Space3 := assemble.symm ⁻¹' (S ×ˢ univ)

lemma vertical_measurable {S : Set Horizontal} (hs : MeasurableSet S) :
    MeasurableSet (verticalSet S) := assemble.symm.measurable (hs.prod MeasurableSet.univ)

def verticalProbe (Lz : ℝ) (S : Set Horizontal) (hs : MeasurableSet S) (c : Space3C) :
    PipeVelocity Lz := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  exact indicatorConstLp 2 (vertical_measurable hs) (measure_ne_top _ _) c

def meanFree (Lz : ℝ) : Submodule ℂ (PipeVelocity Lz) where
  carrier := {X | ∀ S hs c, inner ℂ (verticalProbe Lz S hs c) X = 0}
  zero_mem' := fun _ _ _ => inner_zero_right _
  add_mem' := by
    intro X Y hx hy S hs c
    rw [inner_add_right,hx S hs c,hy S hs c,add_zero]
  smul_mem' := by
    intro a X hx S hs c
    rw [inner_smul_right,hx S hs c,mul_zero]

lemma meanFree_closed (Lz : ℝ) : IsClosed (meanFree Lz : Set (PipeVelocity Lz)) := by
  change IsClosed {X : PipeVelocity Lz | ∀ S hs c, inner ℂ (verticalProbe Lz S hs c) X = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun S => isClosed_iInter fun hs => isClosed_iInter fun c =>
    isClosed_eq (by fun_prop) continuous_const

instance meanFree_complete (Lz : ℝ) : CompleteSpace (meanFree Lz) := (meanFree_closed Lz).completeSpace_coe

def axialIntegral (Lz : ℝ) (f : Space3 → Space3C) (x : Horizontal) :=
  ∫ z in Ioo 0 Lz, f (assemble (x,z))

lemma axialIntegral_ae {f : Space3 → Space3C} (hL : 0 < Lz) :
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) ↔
    ∀ᵐ y ∂volume.restrict splitDisk, axialIntegral Lz f y = 0 := by
  have h (x : Horizontal) (z : ℝ) :
      axialMeanC Lz f (assemble (x,z)) = Lz⁻¹ • axialIntegral Lz f x := by
    rw [assemble_point]
    simp only [axialMeanC,axialIntegral,assemble_point]
    rfl
  constructor
  · intro hf
    have hp := Measure.ae_ae_of_ae_prod ((pipe_preserving Lz).quasiMeasurePreserving.ae hf)
    have : NeZero (volume.restrict (Ioo 0 Lz)) := by
      refine ⟨fun hz => ?_⟩
      have hv : (volume.restrict (Ioo 0 Lz)) univ ≠ 0 := by simp [hL]
      exact hv (by rw [hz]; rfl)
    filter_upwards [hp] with y hy
    obtain ⟨z,hz⟩ := hy.exists
    rw [h] at hz
    exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero hL.ne')
  intro hf
  have hh : ∀ᵐ p ∂(volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)),
      axialMeanC Lz f (assemble p) = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf] with p hp
    rcases p with ⟨x,z⟩
    change axialIntegral Lz f x = 0 at hp
    rw [h,hp,smul_zero]
  simpa only [MeasurableEquiv.apply_symm_apply] using
    ((pipe_preserving Lz).symm assemble).quasiMeasurePreserving.ae hh

lemma meanFree_iff {f : Space3 → Space3C} {X : PipeVelocity Lz} (hL : 0 < Lz)
    (hx : ∀ᵐ x ∂pipeMeasure Lz, X x = f x) :
    X ∈ meanFree Lz ↔ ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0 := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hp := pipe_preserving Lz
  have hi := ((Lp.memLp X).integrable (by norm_num)).congr hx
  have hf := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hpair (S : Set Horizontal) (hs : MeasurableSet S) (c : Space3C) :
      inner ℂ (verticalProbe Lz S hs c) X =
        inner ℂ c (∫ y in S, axialIntegral Lz f y ∂volume.restrict splitDisk) := by
    rw [verticalProbe,L2.inner_indicatorConstLp_eq_inner_setIntegral,
      setIntegral_congr_ae (vertical_measurable hs) (hx.mono fun _ h _ => h),
      ← (hp.restrict_preimage_emb assemble.measurableEmbedding (verticalSet S)).integral_comp
        assemble.measurableEmbedding f]
    have he : assemble ⁻¹' verticalSet S = S ×ˢ univ := by
      ext p
      simp [verticalSet]
    rw [he]
    erw [setIntegral_prod (f ∘ assemble) (s := S) (t := univ) hf.integrableOn]
    simp only [setIntegral_univ,axialIntegral,Function.comp_apply]
  rw [axialIntegral_ae hL]
  constructor
  · intro h
    apply (show Integrable (axialIntegral Lz f) (volume.restrict splitDisk) from
      hf.integral_prod_left).ae_eq_zero_of_forall_setIntegral_eq_zero
    intro S hs _
    apply ext_inner_left ℂ
    intro c
    rw [inner_zero_right,← hpair S hs c]
    exact h _ _ _
  intro h S hs c
  rw [hpair S hs c,integral_eq_zero_of_ae (ae_restrict_of_ae h),inner_zero_right]

end PipePoiseuille
