-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.SlabEquation
public import PipePoiseuille.Proofs.MeanSmooth
public import PipePoiseuille.Proofs.WallContinuity
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The time and axial derivatives of a tested velocity

Ordinary tests use the velocity itself. Differentiated tests use
the space-time derivative in a fixed direction. Symmetry of the
second derivative identifies the differentiated rate of change.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

abbrev Tube (T : ℝ) : Set (ℝ × Space3) := Ioo 0 T ×ˢ PipeOpen

def Zdirection : ℝ × Space3 := (0, basis3 2)
def Tdirection : ℝ × Space3 := (1, 0)

variable {T : ℝ} {w : Field} {p : ℝ × Space3} {dir : Option (ℝ × Space3)}

lemma tube_open : IsOpen (Tube T) := isOpen_Ioo.prod pipeOpen_isOpen

lemma along_smooth (h : ContDiffOn ℝ ∞ w (Tube T)) (e) :
    ContDiffOn ℝ ∞ (along e w) (Tube T) :=
  (h.fderiv_of_isOpen tube_open (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma tested_smooth (h : ContDiffOn ℝ ∞ w (Tube T)) (dir) :
    ContDiffOn ℝ ∞ (tested dir w) (Tube T) := by
  cases dir with
  | none => exact h
  | some e => exact along_smooth h e

lemma along_commute (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) (e g) :
    along e (along g w) p = along g (along e w) p := by
  have hw := h.contDiffAt (tube_open.mem_nhds hp)
  have hd := (hw.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs := hw.isSymmSndFDerivAt (by simp)
  unfold along
  rw [fderiv_clm_apply hd (differentiableAt_const g), fderiv_clm_apply hd (differentiableAt_const e)]
  simpa using hs e g

lemma along_tested (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) (dir) (g) :
    tested dir (along g w) p = along g (tested dir w) p := by
  cases dir with
  | none => rfl
  | some e => exact along_commute h hp e g

lemma observed_value (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) :
    Observed dir p w (tested dir w p) := by
  cases dir with
  | none => rfl
  | some e =>
    have hd : HasDerivAt (fun r : ℝ => p + r • e) e 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p)
    have hw := ((h.contDiffAt (tube_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact hw.comp_hasDerivAt_of_eq 0 hd (by simp)

lemma tube_rate (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) :
    HasDerivAt (fun r => w (r,p.2)) (along Tdirection w p) p.1 := by
  have ha : HasDerivAt (fun r => (r,p.2)) Tdirection p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
  exact ((h.contDiffAt (tube_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ ha

lemma observed_rate (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) {a : Space3}
    (hd : Observed dir p (fun y => deriv (fun r => w (r,y.2)) y.1) a) :
    a = along Tdirection (tested dir w) p := by
  rw [← along_tested h hp]
  apply hd.eq (observed_value (along_smooth h _) hp)
  filter_upwards [tube_open.mem_nhds hp] with y hy using (tube_rate h hy).deriv

lemma tube_axial (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T) :
    partial3 2 (fun x => w (p.1,x)) p.2 = along Zdirection w p := by
  let j := ContinuousLinearMap.inr ℝ ℝ Space3
  have hj : HasFDerivAt (fun x => (p.1,x)) j p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have hf := ((h.contDiffAt (tube_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 2)) (hf.comp p.2 hj).fderiv

def axialOrTemporal (dir : Option (ℝ × Space3)) : Prop :=
  ∀ e, dir = some e → e.2 0 = 0 ∧ e.2 1 = 0

lemma observed_transport (h : ContDiffOn ℝ ∞ w (Tube T)) (hp : p ∈ Tube T)
    (hdir : axialOrTemporal dir) {a : Space3}
    (ha : Observed dir p (fun y => poiseuilleV y.2 • partial3 2 (fun x => w (y.1,x)) y.2) a) :
    a = poiseuilleV p.2 • along Zdirection (tested dir w) p := by
  rw [← along_tested h hp]
  have hd : Observed dir p (along Zdirection w) (tested dir (along Zdirection w) p) :=
    observed_value (along_smooth h _) hp
  cases dir with
  | none =>
    exact (show poiseuilleV p.2 • partial3 2 (fun x => w (p.1,x)) p.2 = a from ha).symm.trans
      (congrArg (poiseuilleV p.2 • ·) (tube_axial h hp))
  | some e =>
    have ht : Tendsto (fun r : ℝ => p + r • e) (𝓝 0) (𝓝 p) := by
      have hc : Continuous (fun r : ℝ => p + r • e) := by fun_prop
      simpa using hc.continuousAt (x := 0) |>.tendsto
    have he : (fun r : ℝ => poiseuilleV (p + r • e).2 •
        partial3 2 (fun x => w ((p + r • e).1,x)) (p + r • e).2) =ᶠ[𝓝 0]
        (fun r => poiseuilleV p.2 • along Zdirection w (p + r • e)) := by
      filter_upwards [ht.eventually (tube_open.eventually_mem hp)] with r hr
      rw [tube_axial h hr]
      have hh := hdir e rfl
      simp [poiseuilleV,radSq3,hh.1,hh.2]
    exact (HasDerivAt.congr_of_eventuallyEq ha he.symm).unique
      (HasDerivAt.const_smul (poiseuilleV p.2) hd)

lemma tested_periodic {Lz : ℝ} (dir : Option (ℝ × Space3))
    (hper : ∀ t ∈ Ioo (0 : ℝ) T, IsAxialPeriodic Lz (fun x => w (t,x)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    IsAxialPeriodic Lz (fun x => tested dir w (t,x)) := by
  cases dir with
  | none => exact hper t ht
  | some e =>
    intro x
    let k := ((0 : ℝ),mkSpace3 0 0 Lz)
    have he (p : ℝ × Space3) : p + k = (p.1,shiftZ Lz p.2) := by
      ext i
      · simp [k]
      · fin_cases i <;> simp [k,shiftZ,mkSpace3]
    have hl : (fun y => w (y + k)) =ᶠ[𝓝 (t,x)] w := by
      filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem ht)] with y hy
      rw [he]
      exact hper _ hy y.2
    have heq := hl.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right,he] at heq
    exact congrArg (fun d : (ℝ × Space3) →L[ℝ] Space3 => d e) heq

end PipePoiseuille
