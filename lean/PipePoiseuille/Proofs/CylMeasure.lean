-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AxialProjection
public import PipePoiseuille.Defs.Dynamics
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Cylindrical coordinates as a measure-preserving map onto the pipe
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ENNReal

/-- The radial measure r dr on the open unit interval. -/
abbrev radialMeasure : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r => ENNReal.ofReal r
abbrev angleMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))
abbrev axisMeasure (Lz : ℝ) : Measure ℝ := volume.restrict (Ioo (0 : ℝ) Lz)

/-- Coordinates in the order radius, angle, axial position. -/
abbrev cylMeasure (Lz : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  radialMeasure.prod (angleMeasure.prod (axisMeasure Lz))

def cylMap (p : ℝ × ℝ × ℝ) : Space3 := cylPt p.1 p.2.1 p.2.2

def turnPlane (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * Real.cos p.2,p.1 * Real.sin p.2)

lemma turnPlane_continuous : Continuous turnPlane := by unfold turnPlane; fun_prop

instance radial_sfinite : SFinite radialMeasure := by unfold radialMeasure; infer_instance

instance radial_finite : IsFiniteMeasure radialMeasure := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, 1 := by
      apply setLIntegral_mono measurable_const
      intro r hr
      exact ENNReal.ofReal_le_one.mpr hr.2.le
    _ < ⊤ := by simp

/-- Polar coordinates with angle in the interval from zero to one turn. -/
lemma lintegral_plane (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), f (turnPlane (r,θ)) := by
  have hneg : ∫⁻ p : ℝ × ℝ, f p = ∫⁻ p : ℝ × ℝ, f (-p) :=
    ((Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).lintegral_comp hf).symm
  rw [hneg,← lintegral_comp_polarCoord_symm (fun p => f (-p))]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • f (-(polarCoord.symm p)) := by
    have hc : Measurable fun p : ℝ × ℝ => -(polarCoord.symm p) := by
      have : (fun p : ℝ × ℝ => -(polarCoord.symm p)) = fun p => (-(p.1 * Real.cos p.2),-(p.1 * Real.sin p.2)) := by
        funext p; simp [polarCoord_symm_apply]
      rw [this]; fun_prop
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).smul (hf.comp hc)
  rw [polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro r
  simp only [smul_eq_mul]
  rw [lintegral_const_mul]
  · congr 1
    have hs := (measurePreserving_add_right (volume : Measure ℝ) Real.pi).setLIntegral_comp_preimage
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 2 * Real.pi))
      (f := fun θ => f (turnPlane (r,θ))) (hf.comp (turnPlane_continuous.measurable.comp (by fun_prop)))
    rw [← hs]
    have he : (fun x : ℝ => x + Real.pi) ⁻¹' Ioo (0 : ℝ) (2 * Real.pi) = Ioo (-Real.pi) Real.pi := by
      ext x
      simp only [mem_preimage,mem_Ioo]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [he]
    apply lintegral_congr
    intro θ
    simp [turnPlane,polarCoord_symm_apply]
  · apply hf.comp
    have : (fun θ : ℝ => -(polarCoord.symm (r,θ))) = fun θ => (-(r * Real.cos θ),-(r * Real.sin θ)) := by
      funext p; simp [polarCoord_symm_apply]
    rw [this]; fun_prop

def planeEquiv : ℝ × ℝ ≃ᵐ Horizontal := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm

lemma plane_preserving : MeasurePreserving planeEquiv :=
  (volume_preserving_finTwoArrow ℝ).symm _

lemma planeEquiv_apply (p : ℝ × ℝ) : planeEquiv p = ![p.1,p.2] := rfl

theorem cyl_preserving (Lz : ℝ) : MeasurePreserving cylMap (cylMeasure Lz) (pipeMeasure Lz) := by
  have hmap : Measurable cylMap := by
    have : cylMap = fun p => assemble (planeEquiv (turnPlane (p.1,p.2.1)),p.2.2) := by
      funext p
      rw [assemble_point,planeEquiv_apply]
      rfl
    rw [this]
    exact assemble.measurable.comp ((planeEquiv.measurable.comp
      (turnPlane_continuous.measurable.comp (by fun_prop))).prodMk (by fun_prop))
  refine ⟨hmap,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  have hD : MeasurableSet splitDisk := by
    apply measurableSet_lt <;> fun_prop
  rw [lintegral_map hf hmap,lintegral_prod (fun p => f (cylMap p)) (hf.comp hmap).aemeasurable,
    ← (pipe_preserving Lz).lintegral_comp hf]
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => (splitDisk.indicator fun y =>
    ∫⁻ z, f (assemble (y,z)) ∂axisMeasure Lz) (planeEquiv p)
  have hin : Measurable fun y : Horizontal => ∫⁻ z, f (assemble (y,z)) ∂axisMeasure Lz :=
    (hf.comp assemble.measurable).lintegral_prod_right'
  have hg : Measurable g := (hin.indicator hD).comp planeEquiv.measurable
  have h₁ : ∫⁻ q, f (assemble q) ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))) =
      ∫⁻ p, g p := by
    rw [lintegral_prod (fun q => f (assemble q)) (hf.comp assemble.measurable).aemeasurable,← lintegral_indicator hD,
      ← plane_preserving.lintegral_comp (hin.indicator hD)]
  have hin' : Measurable fun r : ℝ => ∫⁻ q, f (cylMap (r,q)) ∂(angleMeasure.prod (axisMeasure Lz)) :=
    (hf.comp hmap).lintegral_prod_right'
  rw [h₁,lintegral_plane g hg,lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hin'.aemeasurable]
  have hsplit (r : ℝ) (hr : 0 < r) (θ : ℝ) : planeEquiv (turnPlane (r,θ)) ∈ splitDisk ↔ r < 1 := by
    change (r * Real.cos θ)^2 + (r * Real.sin θ)^2 < 1 ↔ _
    rw [show (r * Real.cos θ)^2 + (r * Real.sin θ)^2 = r^2 by nlinarith [Real.sin_sq_add_cos_sq θ],
      sq_lt_one_iff₀ hr.le]
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases h₀ : 0 < r
  · by_cases hr : r < 1
    · rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨h₀,hr⟩),indicator_of_mem (show r ∈ Ioi (0 : ℝ) from h₀)]
      simp only [Pi.mul_apply]
      congr 1
      rw [lintegral_prod (fun q => f (cylMap (r,q))) ((hf.comp hmap).comp measurable_prodMk_left).aemeasurable]
      apply lintegral_congr
      intro θ
      have hm : planeEquiv (turnPlane (r,θ)) ∈ splitDisk := (hsplit r h₀ θ).mpr hr
      simp only [g]
      rw [indicator_of_mem hm]
      apply lintegral_congr
      intro z
      rw [assemble_point,planeEquiv_apply]
      rfl
    · rw [indicator_of_notMem (fun h => hr h.2),indicator_of_mem (show r ∈ Ioi (0 : ℝ) from h₀)]
      have hz : ∀ θ, g (turnPlane (r,θ)) = 0 := fun θ =>
        indicator_of_notMem (fun h => hr ((hsplit r h₀ θ).mp h)) _
      simp [hz]
  · rw [indicator_of_notMem (fun h => h₀ h.1),indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from h₀)]

end PipePoiseuille
