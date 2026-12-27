-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.MeanDerivative
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smoothness of the entire axial mean

Apply differentiation under the integral repeatedly, with a different
space of continuous linear maps at each order. The spatial derivatives
of a jointly smooth field are then jointly smooth as well.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

theorem smooth_axial_integral {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : IsOpen s) (L : ℝ)
    {f : E × ℝ → F} (hf : ContDiffOn ℝ ∞ f (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ z in Ioo 0 L, f (x,z)) s := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | _ =>
    let i := ContinuousLinearMap.inl ℝ E ℝ
    let d := fun p => (fderiv ℝ f p).comp i
    have hopen := hs.prod (isOpen_univ (X := ℝ))
    have hd : ContDiffOn ℝ ∞ d (s ×ˢ univ) :=
      (hf.fderiv_of_isOpen hopen (m := ∞) (by simp)).clm_comp contDiffOn_const
    have hg (x : E) (hx : x ∈ s) : HasFDerivAt (fun y => ∫ z in Ioo 0 L, f (y,z))
        (∫ z in Ioo 0 L, d (x,z)) x := by
      refine integrate_slice_derivative hs L hx (f := fun y z => f (y,z))
        (df := fun y z => d (y,z)) ?_ hd.continuousOn ?_
      · intro y hy
        exact hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          (fun z => ⟨hy,mem_univ _⟩)
      · intro y hy z
        have ha : HasFDerivAt (fun r => (r,z)) i y :=
          (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const _ _)
        exact ((hf.contDiffAt (hopen.mem_nhds (show (y,z) ∈ s ×ˢ univ from ⟨hy,mem_univ _⟩))).differentiableAt
          (by simp)).hasFDerivAt.comp y ha
    have hdiff : DifferentiableOn ℝ (fun x => ∫ z in Ioo 0 L, f (x,z)) s :=
      fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
    first
    | exact contDiffOn_zero.mpr hdiff.continuousOn
    | rename_i m ih _ _
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
      exact ⟨hdiff,by simp,(ih hd).congr (fun y hy => (hg y hy).fderiv)⟩

def JointSmooth (T : ℝ) (u : ℝ → Space3 → Space3) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 T ×ˢ PipeOpen)

namespace JointSmooth
variable {T : ℝ} {u v : ℝ → Space3 → Space3}
lemma mean (h : JointSmooth T u) (Lz : ℝ) : JointSmooth T (fun t => axialMeanR Lz (u t)) := by
  let g := fun p : (ℝ × Space3) × ℝ => (p.1.1, horizontalPart p.1.2 + p.2 • basis3 2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have he (p) : g p = (p.1.1, setAxial (p.1.2,p.2)) := by
    ext i
    · rfl
    · fin_cases i <;> simp [g,horizontalPart,setAxial,mkSpace3,basis3]
  have hmap : MapsTo g ((Ioo 0 T ×ˢ PipeOpen) ×ˢ univ) (Ioo 0 T ×ˢ PipeOpen) := by
    intro p hp
    rw [he]
    exact hp.1
  have hc := smooth_axial_integral (isOpen_Ioo.prod pipeOpen_isOpen) Lz
    (ContDiffOn.comp h hg.contDiffOn hmap)
  simp only [Function.comp_apply,he] at hc
  exact (contDiffOn_const (c := Lz⁻¹)).smul hc

lemma spatial (h : JointSmooth T u) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    ContDiffOn ℝ ∞ (u t) PipeOpen :=
  ContDiffOn.comp h (f := fun x : Space3 => (t,x)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨ht,hx⟩)

lemma spatial_partial (h : JointSmooth T u) (i : Fin 3) :
    JointSmooth T (fun t => partial3 i (u t)) := by
  have hopen := isOpen_Ioo (a := (0 : ℝ)) (b := T) |>.prod pipeOpen_isOpen
  have hd := (ContDiffOn.fderiv_of_isOpen h hopen (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ),basis3 i)))
  refine hd.congr ?_
  intro p hp
  let j := ContinuousLinearMap.inr ℝ ℝ Space3
  have hj : HasFDerivAt (fun x => (p.1,x)) j p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have hf := ((ContDiffOn.contDiffAt h (hopen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (hf.comp p.2 hj).fderiv

end JointSmooth
namespace JointSmooth
variable {T : ℝ} {u v : ℝ → Space3 → Space3}

lemma add (h : JointSmooth T u) (g : JointSmooth T v) : JointSmooth T (fun t x => u t x + v t x) :=
  ContDiffOn.add h g

lemma sub (h : JointSmooth T u) (g : JointSmooth T v) : JointSmooth T (fun t x => u t x - v t x) :=
  ContDiffOn.sub h g

lemma exp_weight (h : JointSmooth T u) (μ : ℝ) :
    JointSmooth T (fun t x => Real.exp (μ * t) • u t x) := by
  have he : ContDiff ℝ ∞ (fun p : ℝ × Space3 => Real.exp (μ * p.1)) := by fun_prop
  exact he.contDiffOn.smul h

lemma transport (h : JointSmooth T u) (g : JointSmooth T v) :
    JointSmooth T (fun t => advect3R (u t) (v t)) := by
  unfold JointSmooth advect3R
  apply ContDiffOn.sum
  intro i _
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ i
  exact (e.contDiff.comp_contDiffOn h).smul (g.spatial_partial i)

lemma transform (h : JointSmooth T u) (e : Space3 →L[ℝ] Space3) :
    JointSmooth T (fun t x => e (u t x)) := e.contDiff.comp_contDiffOn h

end JointSmooth

end PipePoiseuille
