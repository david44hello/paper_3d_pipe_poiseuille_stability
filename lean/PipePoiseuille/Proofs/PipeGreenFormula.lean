-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PipeSections

/-!
# Green's formulas for a no-slip velocity on a periodic pipe
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {u : Space3 → Space3}

lemma integrate_divergence {f : Fin 3 → Space3 → ℝ} {g : Space3 → ℝ} (hL : 0 < Lz)
    (hw : ∀ i x, radSq3 x = 1 → f i x = 0)
    (hp : ∀ i x, x ∈ PipeOpen → f i (shiftZ Lz x) = f i x)
    (hc : ∀ i, ContDiffOn ℝ ∞ (f i) closedPipe)
    (he : ∀ x ∈ PipeOpen, g x = ∑ i, partial3 i (f i) x) :
    Integrable g (pipeMeasure Lz) ∧ (∫ x, g x ∂pipeMeasure Lz) = 0 := by
  have h : ∀ᵐ x ∂pipeMeasure Lz, g x = ∑ i, partial3 i (f i) x := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using he x hx.1
  have hi (i) := smooth_partial_integrable (Lz := Lz) (hc i) i
  constructor
  · exact (integrable_finsetSum Finset.univ fun i _ => hi i).congr (h.mono fun _ hx => hx.symm)
  rw [integral_congr_ae h,integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_eq_zero fun i _ => pipe_derivative_zero hL (hw i) (hp i) (hc i).continuousOn
    (((hc i).mono open_sub_closed).differentiableOn (by simp)) i (hi i)

def gradArray (u : Space3 → Space3) (x : Space3) : PiLp 2 (fun _ : Fin 3 => Space3) :=
  WithLp.toLp 2 (fun i => partial3 i u x)

theorem lap_work_zero (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u closedPipe) (hp : IsAxialPeriodic Lz u)
    (hw : ∀ x, radSq3 x = 1 → u x = 0) :
    Integrable (fun x => ‖gradArray u x‖ ^ 2 + inner ℝ (lap3R u x) (u x)) (pipeMeasure Lz) ∧
    (∫ x, ‖gradArray u x‖ ^ 2 + inner ℝ (lap3R u x) (u x) ∂pipeMeasure Lz) = 0 := by
  let b := fun i x => fderivWithin ℝ u closedPipe x (basis3 i)
  let f := fun i x => inner ℝ (b i x) (u x)
  have hb (i) : ContDiffOn ℝ ∞ (b i) closedPipe :=
    (hu.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have he (i x) (hx : x ∈ PipeOpen) : b i x = partial3 i u x := by
    unfold b
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    rfl
  refine integrate_divergence (f := f) hL ?_ ?_ (fun i => (hb i).inner ℝ hu) ?_
  · intro i x hx
    simp [f,hw x hx]
  · intro i x hx
    unfold f
    rw [hp,he _ _ hx,he i (shiftZ Lz x) (show shiftZ Lz x ∈ PipeOpen from hx),partial3_periodic hp i]
  · intro x hx
    have h := hu.mono open_sub_closed
    have h₁ := (h.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [PiLp.norm_sq_eq_of_L2,lap_vector (h.differentiableOn (by simp))
      (fun i => (partial3_smooth h i).differentiableOn (by simp)) hx, sum_inner, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hg : f i =ᶠ[𝓝 x] (fun y => inner ℝ (partial3 i u y) (u y)) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      simp only [f,he i y hy]
    have h₂ := ((partial3_smooth h i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    unfold partial3
    erw [hg.fderiv_eq, fderiv_inner_apply ℝ h₂ h₁, real_inner_self_eq_norm_sq]
    rfl

theorem pressure_work_zero {p : Space3 → ℝ} (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u closedPipe)
    (hp : IsAxialPeriodic Lz u) (hw : ∀ x, radSq3 x = 1 → u x = 0)
    (hd : ∀ x ∈ PipeOpen, div3R u x = 0) (hq : ContDiffOn ℝ ∞ p closedPipe)
    (hper : ∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) :
    Integrable (fun x => inner ℝ (grad3R p x) (u x)) (pipeMeasure Lz) ∧
    (∫ x, inner ℝ (grad3R p x) (u x) ∂pipeMeasure Lz) = 0 := by
  let f := fun (i : Fin 3) x => p x * u x i
  have hcomp (i) : ContDiffOn ℝ ∞ (fun x => u x i) closedPipe :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  refine integrate_divergence (f := f) hL ?_ ?_ (fun i => hq.mul (hcomp i)) ?_
  · intro i x hx
    simp [f,hw x hx]
  · intro i x hx
    simp [f,hp x,hper x hx]
  · intro x hx
    have hn := Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed
    have h₁ := (hq.contDiffAt hn).differentiableAt (by simp)
    have h₂ (i) := ((hcomp i).contDiffAt hn).differentiableAt (by simp)
    have hz := hd x hx
    unfold div3R at hz
    rw [← add_zero (inner ℝ _ _), ← mul_zero (p x), ← hz, Finset.mul_sum,
      PiLp.inner_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (partial3 i p x) (u x i) + p x * partial3 i (fun y => u y i) x = partial3 i (f i) x
    unfold partial3 f
    rw [fderiv_fun_mul h₁ (h₂ i)]
    simp [smul_apply,add_comm]

end PipePoiseuille
