-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import all PipePoiseuille.Proofs.GeneratorDomain
public import PipePoiseuille.Proofs.GeneratorDomain

/-!
# The physical resolvent and the orthogonal projection onto H
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {s : ℂ}

/-- Project the forcing onto the solenoidal zero-mean space. The omitted
part is perpendicular to the difference of the two velocities, so the
coercive estimate at two identifies them. -/
theorem projected_solution {hL : 0 < Lz} (H : LinearInputs Lz hL) (hν : 0 < ν)
    {f u : Space3 → Space3C} (hf : MemLp f 2 (pipeMeasure Lz))
    (hu : IsResolventSol Lz ν s f u) :
    ∃ X : PipeState Lz, (∀ W : PipeState Lz, inner ℂ (hf.toLp f - X.val) W.val = 0) ∧
      SobolevResolvent Lz ν s X.val u := by
  let X := (stateSpace Lz).orthogonalProjectionOnto (hf.toLp f)
  have hm := (state_mem hL X).2
  have hh := hu.2.1
  let g := (X.val : Space3 → Space3C) + (2-s) • u
  have hg : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz g x = 0 := by
    filter_upwards [hm,hh.2,axial_mix (Lp.memLp X.val) hh.1.1 1 (2-s)] with x hx hy hz
    simpa only [g,one_smul,hx,hy,smul_zero,add_zero] using hz
  obtain ⟨w,hw⟩ := stokes_to_positive hL hν (H.stokes_at_two ν hν) g
    ((Lp.memLp X.val).add (hh.1.1.const_smul (2-s))) hg
  have hd : SobolevResolvent Lz ν 2 (f - (X.val : Space3 → Space3C)) (u-w) := by
    simpa only [g,neg_smul,one_smul,← sub_eq_add_neg,add_sub_add_right_eq_sub] using
      (hu.sobolev.shift 2).mix hL hw.sobolev 1 (-1)
  have he : ∀ᵐ x ∂pipeMeasure Lz, w x = u x := by
    have h := perpendicular_zero hL hν (hf.sub (Lp.memLp X.val)) hd (projection_work hL hf hd.2.1)
    filter_upwards [h] with x hx using (sub_eq_zero.mp hx).symm
  refine ⟨X,fun W => Submodule.starProjection_inner_eq_zero _ _ W.property,?_⟩
  have hr := (hw.sobolev.congr hh he).shift s
  rw [show g + (s-2) • u = (X.val : Space3 → Space3C) by unfold g; module] at hr
  exact hr

end PipePoiseuille
