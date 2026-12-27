-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.UpperFields
public import PipePoiseuille.Proofs.ConvectionSplit
public import PipePoiseuille.Proofs.MeanSmooth
public import PipePoiseuille.Proofs.ProjectedDerivatives

/-!
# Physical decomposition of the high regularity forcing

Separate advection by and of the axial streak from advection by and
of the horizontal roll. The self-interaction of the mean vanishes
after projection.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

def totalProduct (Lz μ : ℝ) (u : RealFlow) : RealFlow :=
  weightedSelf Lz μ u + meanCross Lz μ u (streakField Lz u) + meanCross Lz μ u (rollField Lz u)

variable {u : RealFlow} {Lz μ T t : ℝ}

lemma smooth_products (Lz μ : ℝ) (hu : JointSmooth T u) :
    JointSmooth T (weightedSelf Lz μ u) ∧
    JointSmooth T (meanCross Lz μ u (streakField Lz u)) ∧
    JointSmooth T (meanCross Lz μ u (rollField Lz u)) := by
  have hm := hu.mean Lz
  have hv : JointSmooth T (fun t => fluctuation Lz μ t (u t)) := (hu.sub hm).exp_weight μ
  have hr : JointSmooth T (rollField Lz u) := hm.transform horizontalPart
  have hz : JointSmooth T (streakField Lz u) := hm.sub hr
  have h₁ := (hv.transport hv).exp_weight (-μ)
  simp only [neg_mul] at h₁
  exact ⟨h₁, (hz.transport hv).add (hv.transport hz), (hr.transport hv).add (hv.transport hr)⟩

lemma transport_periodic {v w : Space3 → Space3} (hv : IsAxialPeriodic Lz v)
    (hw : IsAxialPeriodic Lz w) : IsAxialPeriodic Lz (advect3R v w) := by
  intro y
  unfold advect3R
  exact Finset.sum_congr rfl fun i _ => by rw [hv,partial3_periodic hw i]

lemma total_periodic (μ : ℝ) (hp : IsAxialPeriodic Lz (u t)) :
    IsAxialPeriodic Lz (totalProduct Lz μ u t) := by
  let v := fluctuation Lz μ t (u t)
  have hm : IsAxialPeriodic Lz (axialMeanR Lz (u t)) := fun _ => rfl
  have hv : IsAxialPeriodic Lz v := by
    intro x
    unfold v fluctuation nonZeroAxialR
    rw [hp,hm]
  have hr : IsAxialPeriodic Lz (rollField Lz u t) := fun _ => rfl
  have hz : IsAxialPeriodic Lz (streakField Lz u t) := fun _ => rfl
  intro x
  simp only [totalProduct,Pi.add_apply,meanCross,weightedSelf]
  rw [transport_periodic hv hv,transport_periodic hz hv,transport_periodic hv hz,
    transport_periodic hr hv,transport_periodic hv hr]

lemma total_interactions (Lz μ : ℝ) (hu : JointSmooth T u) (ht : t ∈ Ioo (0 : ℝ) T) :
    EqOn (totalProduct Lz μ u t) (interactions Lz μ t (u t)) PipeOpen := by
  intro x hx
  let v := fluctuation Lz μ t (u t)
  let m := axialMeanR Lz (u t)
  let r := rollField Lz u t
  have hr : JointSmooth T (rollField Lz u) := (hu.mean Lz).transform horizontalPart
  have hdm := (((hu.mean Lz).spatial ht).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hdr := ((hr.spatial ht).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h₁ : advect3R (streakField Lz u t) v x = advect3R m v x - advect3R r v x := by
    unfold advect3R
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact sub_smul (m x i) (r x i) _
  have h₂ : advect3R v (streakField Lz u t) x = advect3R v m x - advect3R v r x := by
    unfold advect3R
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : partial3 i (streakField Lz u t) x = partial3 i m x - partial3 i r x := by
      unfold partial3 streakField
      erw [fderiv_sub hdm hdr]
      rfl
    rw [he,smul_sub]
  change Real.exp (-(μ * t)) • advect3R v v x + (advect3R (streakField Lz u t) v x +
    advect3R v (streakField Lz u t) x) + (advect3R r v x + advect3R v r x) =
    Real.exp (-(μ * t)) • advect3R v v x + advect3R m v x + advect3R v m x
  rw [h₁,h₂]
  abel

lemma projected_total (hL : 0 < Lz) (μ : ℝ) (hu : JointSmooth T u)
    (ht : t ∈ Ioo (0 : ℝ) T) {x : Space3} (hx : x ∈ PipeOpen) :
    forcingField Lz μ u t x = nonZeroAxialR Lz (totalProduct Lz μ u t) x := by
  have h := hu.spatial ht
  have hm := ((hu.mean Lz).spatial ht).differentiableOn (by simp)
  have he := total_interactions Lz μ hu ht
  unfold forcingField
  rw [mean_self_cancels hL μ t (h.differentiableOn (by simp)) hm hx (convection_integrability μ t h hx)]
  have hf : (fun z => totalProduct Lz μ u t (mkSpace3 (x 0) (x 1) z)) =
      (fun z => interactions Lz μ t (u t) (mkSpace3 (x 0) (x 1) z)) := funext fun _ => he hx
  unfold nonZeroAxialR axialMeanR
  rw [he hx,hf]

end PipePoiseuille
