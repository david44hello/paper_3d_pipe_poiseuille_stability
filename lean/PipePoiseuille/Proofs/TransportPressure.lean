-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StokesFields

/-!
# The pressure pairing in Lemma 4.4 from the divergence of transport and lift
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

def lift3 (u : Space3 → Space3) (x : Space3) := mkSpace3 0 0 (WfieldR u x)
def drift (u : Space3 → Space3) (x : Space3) := -shear u x + (2 : ℝ) • lift3 u x

variable {u : Space3 → Space3} {x : Space3} {p : Space3 → ℝ}

lemma lift_div (hu : ContDiffOn ℝ ∞ u PipeOpen) (hx : x ∈ PipeOpen) :
    div3R (lift3 u) x = WfieldR (partial3 2 u) x := by
  let e := fun j => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ)
  have hd := ((hu.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp))
  have hc (i) : DifferentiableAt ℝ (fun y => u y i) x := (e i).differentiableAt.comp x hd
  have h (i) : partial3 2 (fun y : Space3 => y i * u y i) x = x i * partial3 2 u x i + basis3 2 i * u x i := by
    rw [← component_partial hd]
    unfold partial3
    erw [fderiv_fun_mul (e i).differentiableAt (hc i)]
    simp [smul_apply,e,mul_comm]
    left
    exact congrArg (fun d : Space3 →L[ℝ] ℝ => d (basis3 2)) (e i).hasFDerivAt.fderiv
  have he : div3R (lift3 u) x = partial3 2 (WfieldR u) x := by
    rw [div3R,Fin.sum_univ_three]
    change partial3 0 (fun _ => (0 : ℝ)) x + partial3 1 (fun _ => (0 : ℝ)) x + _ = _
    simp [partial3,lift3,mkSpace3,WfieldR]
    rfl
  rw [he]
  unfold WfieldR
  have hsum := congrArg (fun f : Space3 →L[ℝ] ℝ => f (basis3 2))
    (fderiv_fun_add ((e 0).differentiableAt.mul (hc 0)) ((e 1).differentiableAt.mul (hc 1)))
  exact hsum.trans (by simpa [basis3] using! congrArg₂ (· + ·) (h 0) (h 1))

lemma drift_div (hu : ContDiffOn ℝ ∞ u PipeOpen) (hx : x ∈ PipeOpen)
    (hz : div3R (partial3 2 u) x = 0) :
    div3R (drift u) x = 4 * WfieldR (partial3 2 u) x := by
  have hs := ((shear_smooth hu).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  let e := fun j => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ)
  have hh := (hu.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hc (i) : DifferentiableAt ℝ (fun y => u y i) x := (e i).differentiableAt.comp x hh
  have hw : DifferentiableAt ℝ (WfieldR u) x :=
    ((e 0).differentiableAt.mul (hc 0)).add ((e 1).differentiableAt.mul (hc 1))
  have hl : DifferentiableAt ℝ (lift3 u) x := by
    have he : lift3 u = fun y => WfieldR u y • basis3 2 := by
      ext y i
      fin_cases i <;> simp [lift3,basis3,mkSpace3]
    rw [he]
    exact hw.smul_const _
  have hd : DifferentiableAt ℝ (drift u) x := hs.neg.add (hl.const_smul (2 : ℝ))
  have he (i) : partial3 i (drift u) x i = -partial3 i (shear u) x i + 2 * partial3 i (lift3 u) x i := by
    unfold partial3 drift
    erw [fderiv_add hs.neg (hl.const_smul (2 : ℝ)),fderiv_neg,fderiv_const_smul hl (2 : ℝ)]
    rfl
  rw [div_as_sum hd]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,← div_as_sum hs,← div_as_sum hl,
    div_shear hu hx hz,lift_div hu hx]
  ring

lemma lift_smooth (hu : ContDiffOn ℝ ∞ u closedPipe) : ContDiffOn ℝ ∞ (lift3 u) closedPipe := by
  let e := fun j => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ)
  have he : lift3 u = fun y => WfieldR u y • basis3 2 := by
    ext y i
    fin_cases i <;> simp [lift3,basis3,mkSpace3]
  have hw : ContDiffOn ℝ ∞ (WfieldR u) closedPipe :=
    (((e 0).contDiff.contDiffOn).mul ((e 0).contDiff.comp_contDiffOn hu)).add
      (((e 1).contDiff.contDiffOn).mul ((e 1).contDiff.comp_contDiffOn hu))
  rw [he]
  exact hw.smul contDiffOn_const

theorem drift_pairing {Lz : ℝ} (hL : 0 < Lz)
    (hu : ContDiffOn ℝ ∞ u closedPipe) (hp : ContDiffOn ℝ ∞ p closedPipe)
    (hper : IsAxialPeriodic Lz u) (hper' : ∀ y ∈ PipeOpen, p (shiftZ Lz y) = p y)
    (hw : ∀ x, radSq3 x = 1 → u x = 0)
    (hd : ∀ x ∈ PipeOpen, div3R (partial3 2 u) x = 0) :
    (∫ x, inner ℝ (drift u x) (grad3R p x) +
      4 * (WfieldR (partial3 2 u) x * p x) ∂pipeMeasure Lz) = 0 := by
  let b := fun x => fderivWithin ℝ u closedPipe x (basis3 2)
  let a := fun x => -(poiseuilleV x • b x) + (2 : ℝ) • lift3 u x
  let f := fun (i : Fin 3) x => a x i * p x
  have hb : ContDiffOn ℝ ∞ b closedPipe :=
    (hu.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have ha : ContDiffOn ℝ ∞ a closedPipe := (base_smooth.contDiffOn.smul hb).neg.add
    ((contDiffOn_const (c := (2 : ℝ))).smul (lift_smooth hu))
  have hc (i) : ContDiffOn ℝ ∞ (fun y => a y i) closedPipe :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn ha
  have he (y) (hy : y ∈ PipeOpen) : a y = drift u y := by
    unfold a b
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
    rfl
  refine (integrate_divergence (f := f) hL ?_ ?_ (fun i => (hc i).mul hp) ?_).2
  · intro i x hx
    fin_cases i <;> simp [f,a,poiseuilleV,hx,lift3,WfieldR,hw x hx,mkSpace3]
  · intro i y hy
    unfold f
    rw [he _ (show shiftZ Lz y ∈ PipeOpen from hy),he y hy,hper' y hy]
    unfold drift shear lift3 WfieldR
    rw [partial3_periodic hper 2, hper]
    rfl
  · intro x hx
    have hn := Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed
    have hq := (hp.contDiffAt hn).differentiableAt (by simp)
    have hdiv := drift_div (hu.mono open_sub_closed) hx (hd x hx)
    have hvg (i) : (fun y => a y i) =ᶠ[𝓝 x] (fun y => drift u y i) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      rw [he y hy]
    rw [← mul_assoc,← hdiv,div3R,PiLp.inner_apply,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (drift u x i) (partial3 i p x) +
      partial3 i (fun y => drift u y i) x * p x = _
    unfold partial3 f
    rw [fderiv_fun_mul (((hc i).contDiffAt hn).differentiableAt (by simp)) hq]
    simp [smul_apply,(hvg i).fderiv_eq,he x hx,mul_comm (p x)]
    exact mul_comm _ _

end PipePoiseuille
