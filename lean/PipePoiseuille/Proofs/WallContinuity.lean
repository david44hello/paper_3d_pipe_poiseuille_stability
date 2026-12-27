-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.MeanLaplacian
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the averaged momentum terms on the closed disk

Time differentiation is tangent to the closed cylinder. In the
advection term the velocity vanishes at the wall, so the derivative
can be taken within the pipe there without changing the product.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

def closedPipe : Set Space3 := {y | radSq3 y ≤ 1}

lemma open_sub_closed : PipeOpen ⊆ closedPipe := fun _ h => (show _ < (1 : ℝ) from h).le

lemma closedPipe_unique : UniqueDiffOn ℝ closedPipe := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    have hs (s t : ℝ) : (a * s + b * t) ^ 2 ≤ a * s ^ 2 + b * t ^ 2 := by
      have h : a * s ^ 2 + b * t ^ 2 - (a * s + b * t) ^ 2 = a * b * (s - t) ^ 2 := by
        linear_combination -(a * s ^ 2 + b * t ^ 2) * hab
      exact sub_nonneg.mp (by rw [h]; positivity)
    change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤ 1
    apply le_trans (add_le_add (hs (x 0) (y 0)) (hs (x 1) (y 1)))
    change x 0 ^ 2 + x 1 ^ 2 ≤ 1 at hx
    change y 0 ^ 2 + y 1 ^ 2 ≤ 1 at hy
    linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb, hab]
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (show (0 : Space3) ∈ PipeOpen by
      simp [PipeOpen])) open_sub_closed

lemma lineMean_continuous (Lz : ℝ) {f : Space3 → ℝ} (hf : ContinuousOn f closedPipe) :
    ContinuousOn (fun x => lineMean Lz x f) ClosedDisk := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g := fun (x : ClosedDisk) (z : ℝ) => f (axialLine x z)
  have hg : Continuous (Function.uncurry g) :=
    hf.comp_continuous (axialLine_joint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)) (fun p => p.1.property)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 Lz)

lemma axialRate_continuous {T t : ℝ} {u : ℝ → Space3 → Space3} (ht : t ∈ Ioo (0 : ℝ) T)
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 T ×ˢ closedPipe)) :
    ContinuousOn (axialRate u t) closedPipe := by
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 2
  let U := fun p : ℝ × Space3 => u p.1 p.2
  let S := Ioo (0 : ℝ) T ×ˢ closedPipe
  have hdc := h.continuousOn_fderivWithin ((uniqueDiffOn_Ioo _ _).prod closedPipe_unique) (by simp)
  have hcont : ContinuousOn (fun x => fderivWithin ℝ U S (t,x)) closedPipe :=
    hdc.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht,hx⟩)
  refine (e.continuous.comp_continuousOn (hcont.clm_apply (continuousOn_const
    (c := ((1 : ℝ),(0 : Space3)))))).congr ?_
  intro x hx
  have hd := (h.differentiableOn (by simp) (t,x) ⟨ht,hx⟩).hasFDerivWithinAt
  have ha : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have hm : ∀ᶠ s in 𝓝 t, (s,x) ∈ S := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ⟨hs,hx⟩
  have ht' : HasDerivAt (fun s => u s x) (fderivWithin ℝ U S (t,x) (1,0)) t :=
    HasFDerivWithinAt.comp_hasDerivAt (l := U) (l' := fderivWithin ℝ U S (t,x)) t hd ha hm
  unfold axialRate
  rw [ht'.deriv]
  rfl

lemma advect_continuous {v : Space3 → Space3} (hv : ContDiffOn ℝ ∞ v closedPipe)
    (hw : ∀ x, radSq3 x = 1 → v x = 0) : ContinuousOn (advect3R v v) closedPipe := by
  have hdc := hv.continuousOn_fderivWithin closedPipe_unique (by simp)
  apply continuousOn_finsetSum
  intro i _
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ i
  refine ((e.continuous.comp_continuousOn hv.continuousOn).smul
    (hdc.clm_apply (continuousOn_const (c := basis3 i)))).congr ?_
  intro x hx
  rcases (show radSq3 x ≤ 1 from hx).eq_or_lt with he | ho
  · simp [hw x he]
  · have hi := Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (show x ∈ PipeOpen from ho))
      open_sub_closed
    change v x i • partial3 i v x = v x i • fderivWithin ℝ v closedPipe x (basis3 i)
    rw [fderivWithin_of_mem_nhds hi]
    rfl

lemma Wfield_continuous {v : Space3 → Space3} (hv : ContinuousOn v closedPipe) :
    ContinuousOn (WfieldR v) closedPipe := by
  have he (i : Fin 3) : ContinuousOn (fun x => v x i) closedPipe :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hv
  unfold WfieldR
  exact ((by fun_prop : ContinuousOn (fun x : Space3 => x 0) closedPipe).mul (he 0)).add
    ((by fun_prop : ContinuousOn (fun x : Space3 => x 1) closedPipe).mul (he 1))

lemma solution_wall_continuity {T t Lz : ℝ} {u : ℝ → Space3 → Space3} (ht : t ∈ Ioo (0 : ℝ) T)
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 T ×ˢ closedPipe))
    (hw : ∀ x, radSq3 x = 1 → u t x = 0) :
    ContinuousOn (fun x => lineMean Lz x (axialRate u t)) ClosedDisk ∧
    ContinuousOn (fun x => lineMean Lz x (WfieldR (u t))) ClosedDisk ∧
    ContinuousOn (fun x => lineMean Lz x (axialComponent (advect3R (u t) (u t)))) ClosedDisk := by
  have hv : ContDiffOn ℝ ∞ (u t) closedPipe :=
    h.comp (f := fun x : Space3 => (t,x)) (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨ht,hx⟩)
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 2
  exact ⟨lineMean_continuous Lz (axialRate_continuous ht h),
    lineMean_continuous Lz (Wfield_continuous hv.continuousOn),
    lineMean_continuous Lz (e.continuous.comp_continuousOn (advect_continuous hv hw))⟩

end PipePoiseuille
