-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PipeGreenFormula

/-!
# Spatial derivatives of the tested fields
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

def axisDir (i : Fin 3) : ℝ × Space3 := (0,basis3 i)
def timeSlice (w : Field) (t : ℝ) : Space3 → Space3 := fun x => w (t,x)

variable {T : ℝ} {w : Field} {p : ℝ × Space3} {dir : Option (ℝ × Space3)}

lemma section_smooth (h : ContDiffOn ℝ ∞ w (Tube T)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    ContDiffOn ℝ ∞ (timeSlice w t) PipeOpen :=
  h.comp (f := fun x : Space3 => (t,x)) (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht,hx⟩)

lemma axis_slice (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) (i : Fin 3) :
    partial3 i (timeSlice w p.1) p.2 = along (axisDir i) w p := by
  let j := ContinuousLinearMap.inr ℝ ℝ Space3
  have hj : HasFDerivAt (fun x => (p.1,x)) j p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have hf := ((h.contDiffAt (tube_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (hf.comp p.2 hj).fderiv

lemma lap_along (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) :
    lap3R (timeSlice w p.1) p.2 = ∑ i, along (axisDir i) (along (axisDir i) w) p := by
  have hw := section_smooth h hp.1
  rw [lap_vector (hw.differentiableOn (by simp))
    (fun i => (partial3_smooth hw i).differentiableOn (by simp)) hp.2]
  apply Finset.sum_congr rfl
  intro i _
  have he : partial3 i (timeSlice w p.1) =ᶠ[𝓝 p.2] timeSlice (along (axisDir i) w) p.1 := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hp.2] with x hx
    exact axis_slice h (p := (p.1,x)) ⟨hp.1,hx⟩ i
  exact (congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (he.fderiv_eq (𝕜 := ℝ))).trans
    (axis_slice (along_smooth h _) hp i)

lemma observed_gradient (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) {i : Fin 3} {a : Space3}
    (ha : Observed dir p (fun y => partial3 i (timeSlice w y.1) y.2) a) :
    a = partial3 i (timeSlice (tested dir w) p.1) p.2 := by
  rw [axis_slice (tested_smooth h dir) hp, ← along_tested h hp]
  apply ha.eq (observed_value (along_smooth h _) hp)
  filter_upwards [tube_open.mem_nhds hp] with y hy using axis_slice h hy i

lemma observed_lap (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) {a : Space3}
    (ha : Observed dir p (fun y => lap3R (timeSlice w y.1) y.2) a) :
    a = lap3R (timeSlice (tested dir w) p.1) p.2 := by
  have h₁ (e : ℝ × Space3) :
      tested dir (along e (along e w)) p = along e (along e (tested dir w)) p := by
    rw [along_tested (along_smooth h e) hp]
    have he : tested dir (along e w) =ᶠ[𝓝 p] along e (tested dir w) := by
      filter_upwards [tube_open.mem_nhds hp] with y hy using along_tested h hy dir e
    exact congrArg (fun d : (ℝ × Space3) →L[ℝ] Space3 => d e) (he.fderiv_eq (𝕜 := ℝ))
  have hd (i) : Observed dir p (along (axisDir i) (along (axisDir i) w))
      (along (axisDir i) (along (axisDir i) (tested dir w)) p) := by
    rw [← h₁]
    exact observed_value (along_smooth (along_smooth h _) _) hp
  rw [lap_along (tested_smooth h dir) hp,Fin.sum_univ_three]
  apply ha.eq (((hd 0).add (hd 1)).add (hd 2))
  filter_upwards [tube_open.mem_nhds hp] with y hy
  rw [lap_along h hy,Fin.sum_univ_three]

lemma tested_wall (hdir : axialOrTemporal dir)
    (hw : ∀ y ∈ Ioo (0 : ℝ) T, ∀ x, radSq3 x = 1 → w (y,x) = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) {x : Space3} (hx : radSq3 x = 1) :
    tested dir w (t,x) = 0 := by
  cases dir with
  | none => exact hw t ht x hx
  | some e =>
    by_cases hd : DifferentiableAt ℝ w (t,x)
    · have ha : HasDerivAt (fun r : ℝ => (t,x) + r • e) e 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add (t,x))
      have hg : HasDerivAt (fun r : ℝ => w ((t,x) + r • e)) (along e w (t,x)) 0 :=
        hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha (by simp)
      have he : (fun r : ℝ => w ((t,x) + r • e)) =ᶠ[𝓝 0] (fun _ => (0 : Space3)) := by
        have hm : ∀ᶠ r in 𝓝 (0 : ℝ), t + r * e.1 ∈ Ioo 0 T :=
          (by fun_prop : Continuous (fun r : ℝ => t + r * e.1)).continuousAt.eventually
            (isOpen_Ioo.eventually_mem (by simpa using ht : t + 0 * e.1 ∈ Ioo 0 T))
        filter_upwards [hm] with r hr
        have hh := hdir e rfl
        exact hw _ hr (x + r • e.2) (by simpa [radSq3,hh.1,hh.2] using hx)
      exact (hg.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
    · simp [tested,along,fderiv_zero_of_not_differentiableAt hd]

lemma div_as_sum {u : Space3 → Space3} {x : Space3} (hu : DifferentiableAt ℝ u x) :
    div3R u x = ∑ i : Fin 3, partial3 i u x i :=
  Finset.sum_congr rfl fun i _ => component_partial hu i i

lemma fluctuation_div {u : Space3 → Space3} {Lz : ℝ} (hL : 0 < Lz)
    (hu : ContDiffOn ℝ ∞ u PipeOpen) (hp : IsAxialPeriodic Lz u)
    (hd : ∀ y ∈ PipeOpen, div3R u y = 0) (μ t : ℝ) {x} (hx : x ∈ PipeOpen) :
    div3R (fluctuation Lz μ t u) x = 0 := by
  let e := fun i => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ)
  let f := fun (i : Fin 3) (z : ℝ) => e i (partial3 i u (setAxial (x,z)))
  have h₁ (y) (hy : y ∈ PipeOpen) : ∑ i, e i (partial3 i u y) = 0 :=
    (div_as_sum ((hu.contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp))).symm.trans (hd y hy)
  have hi (i) := axial_integrable Lz hx (partial3_smooth hu i).continuousOn
  have he (i) : partial3 i (fluctuation Lz μ t u) x i =
      Real.exp (μ * t) * (e i (partial3 i u x) - Lz⁻¹ * ∫ z in Ioo 0 Lz, f i z) := by
    rw [fluctuation_partial hL hu hp hx]
    change _ = Real.exp (μ * t) * (e i (partial3 i u x) - Lz⁻¹ *
      ∫ z in Ioo 0 Lz, e i (partial3 i u (setAxial (x,z))))
    rw [(e i).integral_comp_comm (hi i)]
    rfl
  have hsum : (fun z => ∑ i, f i z) = (fun _ => (0 : ℝ)) := funext fun _ => h₁ _ hx
  rw [div_as_sum ((fluctuation_diff μ t Lz hu).differentiableAt (pipeOpen_isOpen.mem_nhds hx))]
  simp_rw [he]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,h₁ x hx,← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => (e i).integrable_comp (hi i))]
  change Real.exp (μ * t) * (0 - Lz⁻¹ * ∫ z in Ioo 0 Lz, ∑ i, f i z) = 0
  simp [hsum]

lemma div_along (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) :
    div3R (timeSlice w p.1) p.2 = ∑ i : Fin 3, (along (axisDir i) w p) i := by
  rw [div_as_sum (((section_smooth h hp.1).contDiffAt (pipeOpen_isOpen.mem_nhds hp.2)).differentiableAt (by simp))]
  exact Finset.sum_congr rfl fun i _ => by rw [axis_slice h hp]

lemma tested_div (h : ContDiffOn ℝ ∞ w (Tube T)) (ho : ∀ y ∈ Tube T, div3R (timeSlice w y.1) y.2 = 0)
    (dir : Option (ℝ × Space3)) (hp : p ∈ Tube T) :
    div3R (timeSlice (tested dir w) p.1) p.2 = 0 := by
  cases dir with
  | none => exact ho _ hp
  | some e =>
    let d := fun (i : Fin 3) (s : ℝ) => along (axisDir i) w (p + s • e) i
    have hd (i) : HasDerivAt (d i) (along (axisDir i) (tested (some e) w) p i) 0 := by
      rw [← along_tested h hp]
      let E : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ i
      have hg : Observed (some e) p (along (axisDir i) w)
          (tested (some e) (along (axisDir i) w) p) := observed_value (along_smooth h _) hp
      exact E.hasFDerivAt.comp_hasDerivAt 0 hg
    have he : (d 0 + d 1 + d 2) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
      have ht : Tendsto (fun r : ℝ => p + r • e) (𝓝 0) (𝓝 p) := by
        simpa using (by fun_prop : Continuous (fun r : ℝ => p + r • e)).continuousAt (x := 0) |>.tendsto
      filter_upwards [ht.eventually (tube_open.eventually_mem hp)] with r hr
      have hy := ho _ hr
      rw [div_along h hr,Fin.sum_univ_three] at hy
      exact hy
    rw [div_along (tested_smooth h (some e)) hp,Fin.sum_univ_three]
    exact ((((hd 0).add (hd 1)).add (hd 2)).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)

end PipePoiseuille
