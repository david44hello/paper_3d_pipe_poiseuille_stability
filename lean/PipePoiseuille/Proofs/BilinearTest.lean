-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DomainMix
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Testing a weak derivative against a smooth vector field
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {i : Fin 3} {u : Space3 → Space3C} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {v g : Space3 → F}

/-- A real linear coordinate of an admissible vector test is an admissible
scalar test. Its classical partial is the same coordinate of the partial. -/
lemma coordinate_test (A : Space3C →L[ℝ] ℝ) (hu : IsSmoothPeriodicPipeTest Lz u) (i : Fin 3) :
    IsSmoothPeriodicPipeTest Lz (A ∘ u) ∧ partial3 i (A ∘ u) = A ∘ partial3 i u := by
  obtain ⟨⟨hc,hp⟩,r,hr,hw⟩ := hu
  constructor
  · refine ⟨⟨A.contDiff.comp hc,fun x => congrArg A (hp x)⟩,r,hr,fun x hx => ?_⟩
    rw [Function.comp_apply,hw x hx,map_zero]
  funext x
  rw [partial3,(A.hasFDerivAt.comp x (hc.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

omit [CompleteSpace F] in
lemma bilin_integrable (B : Space3C →L[ℝ] F →L[ℝ] ℝ) (hu : MemLp u 2 (pipeMeasure Lz))
    (hv : MemLp v 2 (pipeMeasure Lz)) :
    Integrable (fun x => B (u x) (v x)) (pipeMeasure Lz) :=
  memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hu hv)

private lemma coordinate_integral {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ Space3C)
    (B : Space3C →L[ℝ] F →L[ℝ] ℝ) (hc : Continuous u) (hv : MemLp v 2 (pipeMeasure Lz)) :
    (∫ x, B (u x) (v x) ∂pipeMeasure Lz) =
      ∑ j, B (b j) (∫ x, b.coord j (u x) • v x ∂pipeMeasure Lz) := by
  have hi (j) : Integrable (fun x => b.coord j (u x) • v x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2
      ((b.coord j).continuous_of_finiteDimensional.comp hc) Lz).smul hv)
  have he (j) := (B (b j)).integral_comp_comm (hi j)
  simp_rw [← he]
  rw [← integral_finsetSum _ (fun j _ => (B (b j)).integrable_comp (hi j))]
  apply integral_congr_ae
  filter_upwards with x
  have hx := congrArg (fun y => B y (v x)) (b.sum_repr (u x))
  simp only [map_sum,sum_apply,map_smul,smul_apply] at hx
  simp only [map_smul]
  exact hx.symm

theorem smooth_test_pair (B : Space3C →L[ℝ] F →L[ℝ] ℝ)
    (hu : IsSmoothPeriodicPipeTest Lz u) (hv : HasWeakDerivPipe Lz i v g) :
    (∫ x, B (u x) (g x) ∂pipeMeasure Lz) + (∫ x, B (partial3 i u x) (v x) ∂pipeMeasure Lz) = 0 := by
  let b := Module.finBasis ℝ Space3C
  rw [coordinate_integral b B hu.1.1.continuous hv.2.1,
    coordinate_integral b B (test_partial_continuous hu.1.1 i) hv.1,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  let A := (b.coord j).toContinuousLinearMap
  obtain ⟨ht,he⟩ := coordinate_test A hu i
  have h := hv.2.2 _ ht
  rw [he] at h
  change B (b j) (∫ x in PipeFund Lz, (A ∘ u) x • g x) +
    B (b j) (∫ x in PipeFund Lz, (A ∘ partial3 i u) x • v x) = 0
  rw [h,map_neg,add_neg_cancel]

omit [CompleteSpace F] in
lemma pairing_integral (B : Space3C →L[ℝ] F →L[ℝ] ℝ)
    (hu : MemLp u 2 (pipeMeasure Lz)) (hv : MemLp v 2 (pipeMeasure Lz)) :
    B.lpPairing (pipeMeasure Lz) 2 2 (hu.toLp u) (hv.toLp v) =
      ∫ x, B (u x) (v x) ∂pipeMeasure Lz := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  rw [hx,hy]

lemma dist_lift {w : Space3 → Space3C}
    (hu : MemLp u 2 (pipeMeasure Lz)) (hw : MemLp w 2 (pipeMeasure Lz)) :
    dist (hw.toLp w) (hu.toLp u) = normL2Pipe Lz (u-w) := by
  rw [dist_comm,dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp]
  rfl

lemma test_distance (hL : 0 < Lz) (hu : InH1Pipe Lz u)
    {w : Space3 → Space3C} (hw : IsSmoothPeriodicPipeTest Lz w) (i : Fin 3) :
    dist (((smooth_weak hL hw.1 i).1.toLp w), ((smooth_weak hL hw.1 i).2.1.toLp (partial3 i w)))
      (hu.1.toLp u, (hu.weak i).2.1.toLp _) ≤ normH1Pipe Lz (u-w) := by
  have he : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (u-w) x =
      (weakDerivPipe Lz i u - partial3 i w) x := by
    apply weak_unique hL ((hu.sub (hw.1.h1 hL)).weak i)
    simpa only [neg_smul,one_smul,← sub_eq_add_neg] using
      (hu.weak i).add ((smooth_weak hL hw.1 i).smul (-1))
  rw [Prod.dist_eq,dist_lift,dist_lift,max_le_iff]
  refine ⟨value_le_H1 _ _,?_⟩
  have hn : normL2Pipe Lz (weakDerivPipe Lz i (u-w)) =
      normL2Pipe Lz (weakDerivPipe Lz i u - partial3 i w) := by
    rw [normL2Pipe,normLpPipe,eLpNorm_congr_ae he]
    rfl
  rw [← hn]
  exact derivative_le_H1 _ _ _

/-- Pass the test identity to a no-slip velocity in the H¹ norm. -/
theorem weak_pair (hL : 0 < Lz) (B : Space3C →L[ℝ] F →L[ℝ] ℝ)
    (hu : InH10Pipe Lz u) (hv : HasWeakDerivPipe Lz i v g) :
    (∫ x, B (u x) (g x) ∂pipeMeasure Lz) +
    (∫ x, B (weakDerivPipe Lz i u x) (v x) ∂pipeMeasure Lz) = 0 := by
  let T := B.lpPairing (pipeMeasure Lz) 2 2
  let X := (hu.1.1.toLp _,(hu.1.weak i).2.1.toLp _)
  let J := fun p : PipeVelocity Lz × PipeVelocity Lz =>
    T p.1 (hv.2.1.toLp g) + T p.2 (hv.1.toLp v)
  have hc : Continuous J := by unfold J; fun_prop
  rw [← pairing_integral B hu.1.1 hv.2.1,← pairing_integral B (hu.1.weak i).2.1 hv.1]
  change J X = 0
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := X)) ε hε
  obtain ⟨w,hw,he⟩ := hu.2 δ hδ
  have h := hh ((test_distance hL hu.1 hw i).trans_lt he)
  have hw' := smooth_weak hL hw.1 i
  have hz : J (hw'.1.toLp _,hw'.2.1.toLp _) = 0 := by
    dsimp only [J,T]
    rw [pairing_integral,pairing_integral]
    exact smooth_test_pair B hw hv
  rw [dist_comm,← hz]
  exact h.le

end PipePoiseuille
