-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Disk
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the axial mean in the open pipe

At a fixed interior point a closed ball still lies inside the pipe.
Compactness after adjoining the bounded axial interval supplies a
uniform derivative bound for differentiation under the integral.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

lemma axialLine_deriv (x : Space2) (z : ℝ) : HasDerivAt (axialLine x) (basis3 2) z := by
  have he : axialLine x = (fun s : ℝ => axialLine x 0 + s • basis3 2) := by
    ext s i
    fin_cases i <;> simp [basis3, axialLine, mkSpace3]
  rw [he]
  simpa using (((hasDerivAt_id' z).smul_const (basis3 2)).const_add (axialLine x 0))

lemma axialLine_inside {x : Space2} (hx : x ∈ Disk) (z : ℝ) : axialLine x z ∈ PipeOpen := hx

lemma pipeOpen_isOpen : IsOpen PipeOpen := by
  apply isOpen_lt _ continuous_const
  fun_prop

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integrate_slice_derivative {s : Set E} (hs : IsOpen s) (L : ℝ) {x : E} (hx : x ∈ s)
    {f : E → ℝ → F} {df : E → ℝ → E →L[ℝ] F}
    (hc : ∀ y ∈ s, Continuous (f y))
    (hdc : ContinuousOn (fun p : E × ℝ => df p.1 p.2) (s ×ˢ univ))
    (hd : ∀ y ∈ s, ∀ z, HasFDerivAt (fun t => f t z) (df y z) y) :
    HasFDerivAt (fun y => ∫ z in Ioo 0 L, f y z) (∫ z in Ioo 0 L, df x z) x := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  have hcomp := (isCompact_closedBall x r).prod (isCompact_Icc (a := (0 : ℝ)) (b := L))
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn
    (hdc.mono (Set.prod_mono hball (Set.subset_univ _)))
  have hdx : Continuous (df x) := by
    have ht : Continuous (fun z : ℝ => (x,z)) := continuous_const.prodMk continuous_id
    exact hdc.comp_continuous ht (fun z => ⟨hx,mem_univ _⟩)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := f) (F' := df) (bound := fun _ => C) (Metric.closedBall_mem_nhds x hr)
  · filter_upwards [hs.mem_nhds hx] with y hy using (hc y hy).aestronglyMeasurable
  · exact (hc x hx).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact hdx.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fun y hy => hC (y,z) ⟨hy,Ioo_subset_Icc_self hz⟩
  · exact integrableOn_const (by simp)
  · exact ae_of_all _ fun z y hy => hd y (hball hy) z

def setAxial (p : Space3 × ℝ) : Space3 := mkSpace3 (p.1 0) (p.1 1) p.2
def horizontalPart : Space3 →L[ℝ] Space3 :=
  ({ toFun := fun x => mkSpace3 (x 0) (x 1) 0
     map_add' := by intro x y; ext i; fin_cases i <;> simp [mkSpace3]
     map_smul' := by intro a x; ext i; fin_cases i <;> simp [mkSpace3] } :
     Space3 →ₗ[ℝ] Space3).toContinuousLinearMap

theorem mean_derivative {u : Space3 → Space3} (Lz : ℝ)
    (hu : ContDiffOn ℝ ∞ u PipeOpen) {x : Space3} (hx : x ∈ PipeOpen) :
    HasFDerivAt (axialMeanR Lz u)
      (Lz⁻¹ • ∫ z in Ioo 0 Lz, (fderiv ℝ u (setAxial (x,z))).comp horizontalPart) x := by
  have hcont : Continuous setAxial := by
    have h : setAxial = fun p => horizontalPart p.1 + p.2 • basis3 2 := by
      ext p i
      fin_cases i <;> simp [horizontalPart,setAxial,mkSpace3,basis3]
    rw [h]
    fun_prop
  have hm : MapsTo setAxial (PipeOpen ×ˢ (univ : Set ℝ)) PipeOpen := fun p hp => hp.1
  have hf := hu.continuousOn.comp hcont.continuousOn hm
  have hg := (hu.continuousOn_fderiv_of_isOpen pipeOpen_isOpen (by simp)).comp hcont.continuousOn hm
  refine (integrate_slice_derivative pipeOpen_isOpen Lz hx
    (f := fun y z => u (setAxial (y,z)))
    (df := fun y z => (fderiv ℝ u (setAxial (y,z))).comp horizontalPart) ?_ ?_ ?_).const_smul Lz⁻¹
  · intro y hy
    exact hf.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy,mem_univ _⟩)
  · exact hg.clm_comp continuousOn_const
  · intro y hy z
    have he : (fun t : Space3 => setAxial (t,z)) = (fun t => horizontalPart t + mkSpace3 0 0 z) := by
      ext t i
      fin_cases i <;> simp [horizontalPart,setAxial,mkSpace3]
    have hset : HasFDerivAt (fun t => setAxial (t,z)) horizontalPart y := by
      rw [he]
      exact horizontalPart.hasFDerivAt.add_const _
    exact ((hu.contDiffAt (pipeOpen_isOpen.mem_nhds (show setAxial (y,z) ∈ PipeOpen from hy))).differentiableAt
      (by simp)).hasFDerivAt.comp y hset

/-- Differentiation in time for a fixed horizontal point in the disk.
There is no wall assumption or estimate on the initial time. -/
theorem mean_time_vector {T Lz t : ℝ} {u : ℝ → Space3 → Space3}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 T ×ˢ PipeOpen))
    (ht : t ∈ Ioo (0 : ℝ) T) {x : Space2} (hx : x ∈ Disk) :
    Continuous (fun z => deriv (fun r => u r (axialLine x z)) t) ∧
    HasDerivAt (fun r => axialMeanR Lz (u r) (axialLine x 0))
      (axialMeanR Lz (fun y => deriv (fun r => u r y) t) (axialLine x 0)) t := by
  let U := fun p : ℝ × Space3 => u p.1 p.2
  let X := fun p : ℝ × ℝ => (p.1, axialLine x p.2)
  let i : ℝ →L[ℝ] ℝ × Space3 := ContinuousLinearMap.inl ℝ ℝ Space3
  let d := fun s z => (fderiv ℝ U (s, axialLine x z)).comp i
  have hopen := isOpen_Ioo (a := (0 : ℝ)) (b := T) |>.prod pipeOpen_isOpen
  have hX : Continuous X := continuous_fst.prodMk
    ((continuous_iff_continuousAt.mpr (fun z => (axialLine_deriv x z).continuousAt)).comp continuous_snd)
  have hm : MapsTo X (Ioo 0 T ×ˢ univ) (Ioo 0 T ×ˢ PipeOpen) :=
    fun p hp => ⟨hp.1,axialLine_inside hx _⟩
  have hcont (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) : Continuous (fun z => u s (axialLine x z)) :=
    (h.continuousOn.comp hX.continuousOn hm).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hs,mem_univ _⟩)
  have hder (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (z : ℝ) :
      HasFDerivAt (fun r => u r (axialLine x z)) (d s z) s := by
    have hf : HasFDerivAt (fun r : ℝ => (r,axialLine x z)) i s := by
      exact (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const _ _)
    have hh := (h.contDiffAt (hopen.mem_nhds (show (s,axialLine x z) ∈ Ioo 0 T ×ˢ PipeOpen
      from ⟨hs,axialLine_inside hx z⟩))).differentiableAt (by simp)
    exact hh.hasFDerivAt.comp s hf
  have hdc : ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    ((h.continuousOn_fderiv_of_isOpen hopen (by simp)).comp hX.continuousOn hm).clm_comp continuousOn_const
  have hdct : Continuous (d t) :=
    hdc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  have hi : IntegrableOn (d t) (Ioo 0 Lz) :=
    hdct.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht' := integrate_slice_derivative isOpen_Ioo Lz ht
    (f := fun s z => u s (axialLine x z)) (df := d) hcont hdc hder
  have hv (z : ℝ) : deriv (fun r => u r (axialLine x z)) t = d t z 1 :=
    (hder t ht z).hasDerivAt.deriv
  have h₁ : Continuous (fun z => deriv (fun r => u r (axialLine x z)) t) := by
    simp_rw [hv]
    exact hdct.clm_apply continuous_const
  refine ⟨h₁, ?_⟩
  change HasDerivAt _ (Lz⁻¹ • ∫ z in Ioo 0 Lz, deriv (fun r => u r (axialLine x z)) t) t
  simp_rw [hv]
  rw [← ContinuousLinearMap.integral_apply hi]
  exact ht'.hasDerivAt.const_smul Lz⁻¹

theorem axial_time_derivative {T Lz t : ℝ} {u : ℝ → Space3 → Space3}
    (hL : 0 < Lz) (h : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 T ×ˢ PipeOpen))
    (ht : t ∈ Ioo (0 : ℝ) T) {x : Space2} (hx : x ∈ Disk) :
    IntervalIntegrable (fun z => axialRate u t (axialLine x z)) volume 0 Lz ∧
    lineMean Lz x (axialRate u t) = deriv (fun s => zeroModeAxial Lz (u s) x) t := by
  obtain ⟨hc,hd⟩ := mean_time_vector (Lz := Lz) h ht hx
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 2
  have hi := hc.intervalIntegrable (μ := volume) 0 Lz
  refine ⟨(e.continuous.comp hc).intervalIntegrable _ _, ?_⟩
  have he : HasDerivAt (fun s => zeroModeAxial Lz (u s) x)
      (e (Lz⁻¹ • ∫ z in Ioo 0 Lz, deriv (fun r => u r (axialLine x z)) t)) t :=
    e.hasFDerivAt.comp_hasDerivAt t hd
  rw [he.deriv]
  change Lz⁻¹ * (∫ z in (0 : ℝ)..Lz, e (deriv (fun r => u r (axialLine x z)) t)) = _
  rw [e.intervalIntegral_comp_comm hi, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo, map_smul, smul_eq_mul]

end PipePoiseuille
