-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Linear
public import PipePoiseuille.Proofs.PipeRellich
public import PipePoiseuille.Proofs.DriftContinuation

/-!
# Obtaining continuous representatives by shifting to the positive parameter two
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {u v f : Space3 → Space3C} {s : ℂ}

theorem LinearInputs.fixed_bound {hL : 0 < Lz} (H : LinearInputs Lz hL)
    (hν : 0 < ν) (s : ℂ) (hk : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ f, MemLp f 2 (pipeMeasure Lz) →
      (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      (∃ v, IsResolventSol Lz ν s f v) ∧ ∀ v, IsResolventSol Lz ν s f v →
        normL2Pipe Lz v ≤ B * normL2Pipe Lz f :=
  positive_to_fredholm hL hν (stokes_to_positive hL hν (H.stokes_at_two ν hν)) s hk

theorem LinearInputs.solve {hL : 0 < Lz} (H : LinearInputs Lz hL)
    (hν : 0 < ν) (s : ℂ) (hk : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    (f : Space3 → Space3C) (hm : MemLp f 2 (pipeMeasure Lz))
    (hf : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) :
    ∃ v, IsResolventSol Lz ν s f v := by
  obtain ⟨_,_,h⟩ := H.fixed_bound hν s hk
  exact (h f hm hf).1

/-- The shift changes only the forcing. Its mean is still zero, so continuation
from the shifted Stokes problem supplies a continuous representative. Green's identity identifies it
with the original field without a separate embedding hypothesis. -/
theorem shifted_representative {hL : 0 < Lz} (H : LinearInputs Lz hL)
    (hν : 0 < ν) (hm : MemLp f 2 (pipeMeasure Lz))
    (hf : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0)
    (hu : SobolevResolvent Lz ν s f u) :
    ∃ v, IsResolventSol Lz ν s f v ∧ ∀ᵐ x ∂pipeMeasure Lz, u x = v x := by
  have hd := hu.2.1
  have ha : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (f + (2 - s) • u) x = 0 := by
    filter_upwards [hf,hd.2,axial_mix hm hd.1.1 1 (2-s)] with x hx hy hz
    simpa only [one_smul,hx,hy,smul_zero,add_zero] using hz
  obtain ⟨w,hw⟩ := stokes_to_positive hL hν (H.stokes_at_two ν hν) _
    (hm.add (hd.1.1.const_smul (2-s))) ha
  have he := positive_unique hL hν (hu.shift 2) hw.sobolev
  exact ⟨w,hu.represented hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 he,he⟩

theorem sobolev_unique {hL : 0 < Lz} (H : LinearInputs Lz hL)
    (hν : 0 < ν) (hm : MemLp f 2 (pipeMeasure Lz))
    (hf : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0)
    (hu : ∀ w, IsResolventSol Lz ν s f w → ∀ᵐ x ∂pipeMeasure Lz, w x = u x)
    (hv : SobolevResolvent Lz ν s f v) : ∀ᵐ x ∂pipeMeasure Lz, v x = u x := by
  obtain ⟨w,hw,he⟩ := shifted_representative H hν hm hf hv
  filter_upwards [he,hu w hw] with x hx hy using hx.trans hy

theorem solve_unique {hL : 0 < Lz} (H : LinearInputs Lz hL) (hν : 0 < ν) (s : ℂ)
    (hk : ∀ u, IsResolventSol Lz ν s 0 u → ∀ᵐ x ∂pipeMeasure Lz, u x = 0)
    (f : Space3 → Space3C) (hm : MemLp f 2 (pipeMeasure Lz))
    (hf : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) :
    ∃ u, IsResolventSol Lz ν s f u ∧ ∀ v, IsResolventSol Lz ν s f v →
      ∀ᵐ x ∂pipeMeasure Lz, v x = u x := by
  obtain ⟨w,hw⟩ := H.solve hν s hk f hm hf
  refine ⟨w,hw,fun v hv => ?_⟩
  have h := hv.sub hL hw
  rw [sub_self] at h
  filter_upwards [hk _ h] with x hx using sub_eq_zero.mp hx

end PipePoiseuille
