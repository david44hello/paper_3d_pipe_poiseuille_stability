-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointDefs

/-! Two linear subproblems. The carrier only supplies the source.
For the data response take the zero carrier, and for the forced response
take the nonlinear flow as carrier with zero initial data. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ContDiff

def CarrierSmooth (T : ℝ) (carrier : RealFlow) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => carrier p.1 p.2) (Set.Ioo (0 : ℝ) T ×ˢ closedPipe)

theorem driven_self {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) : DrivenOn u Lz ν u₀ Tmax u P := hs

namespace Driven

theorem fluctuation_equation {carrier : RealFlow} {Lz ν μ T t : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ T u P)
    (ht : t ∈ Ioo (0 : ℝ) T) {x : Space3} (hx : x ∈ PipeOpen) :
    let v := fun s => fluctuation Lz μ s (u s)
    deriv (fun s => v s x) t - ν • lap3R (v t) x + poiseuilleV x • partial3 2 (v t) x +
      fluctuation Lz μ t (grad3R (P t)) x =
    μ • v t x + (2 : ℝ) • pipeLift x (v t x) - fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x := by
  obtain ⟨_,_,_,_,_,hreg,hjoint,he⟩ := hs
  obtain ⟨hu,hup,hp,_,_⟩ := hreg t ht.1 ht.2
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 T ×ˢ PipeOpen) :=
    hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) (fun _ h => (show _ < (1 : ℝ) from h).le))
  let d := fun y => deriv (fun s => u s y) t
  have hd : IntegrableOn (fun z => d (setAxial (x,z))) (Ioo 0 Lz) :=
    (mean_time_vector (Lz := Lz) hc ht (x := mkSpace2 (x 0) (x 1)) hx).1.continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have heq (y) (hy : y ∈ PipeOpen) := (he t ht.1 ht.2 y hy).1
  simp_rw [pipeLift_neg] at heq
  have h := difference_momentum (μ := μ) (t := t) (ν := ν) (f := advect3R (carrier t) (carrier t))
    hx hu.continuousOn hd (lap_continuous hu) (partial3_smooth hu 2).continuousOn (grad_continuous hp) heq
  dsimp only
  rw [fluctuation_time hc ht hx,fluctuation_lap hL hu hup hx,fluctuation_partial hL hu hup hx,
    add_sub_assoc, add_assoc (μ • _), add_assoc (μ • _), h, add_sub_assoc]


end Driven
end PipePoiseuille
