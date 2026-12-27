-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.OrbitEquation

/-!
# The radial and axial velocities are bounded complex-linear maps on L²
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ}

def RepresentsComponent (Lz : ℝ) (c : (Space3 → Space3C) → Space3 → ℂ)
    (P : PipeVelocity Lz →L[ℂ] PipeScalar Lz) : Prop :=
  ∀ (u : PipeVelocity Lz) (f : Space3 → Space3C), (∀ᵐ x ∂pipeMeasure Lz, u x = f x) →
    ∀ᵐ x ∂pipeMeasure Lz, P u x = c f x

private lemma component_exists (c : (Space3 → Space3C) → Space3 → ℂ)
    (hm : ∀ u : PipeVelocity Lz, MemLp (c u) 2 (pipeMeasure Lz))
    (hc : ∀ u v x, u x = v x → c u x = c v x)
    (ha : ∀ u v, c (u + v) = c u + c v)
    (hs : ∀ (a : ℂ) u, c (a • u) = a • c u)
    (hb : ∀ u x, ‖c u x‖ ≤ ‖u x‖) :
    ∃ P, RepresentsComponent Lz c P := by
  let T := fun u => (hm u).toLp (c u)
  have he (u : PipeVelocity Lz) (f : Space3 → Space3C) (h : ∀ᵐ x ∂pipeMeasure Lz, u x = f x) :
      ∀ᵐ x ∂pipeMeasure Lz, T u x = c f x := by
    filter_upwards [(hm u).coeFn_toLp,h] with x h₁ h₂ using h₁.trans (hc u f x h₂)
  let A : PipeVelocity Lz →ₗ[ℂ] PipeScalar Lz :=
    { toFun := T
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [he _ _ (Lp.coeFn_add u v), (hm u).coeFn_toLp,(hm v).coeFn_toLp,
          Lp.coeFn_add (T u) (T v)] with x h₁ h₂ h₃ h₄
        rw [h₁,ha,Pi.add_apply,h₄,Pi.add_apply]
        exact congrArg₂ (· + ·) h₂.symm h₃.symm
      map_smul' := by
        intro a u
        change T (a • u) = a • T u
        apply Lp.ext
        filter_upwards [he _ _ (Lp.coeFn_smul a u), (hm u).coeFn_toLp,
          Lp.coeFn_smul a (T u)] with x h₁ h₂ h₃
        rw [h₁,hs,Pi.smul_apply,h₃,Pi.smul_apply]
        exact congrArg (a • ·) h₂.symm }
  have hA (u : PipeVelocity Lz) : ‖A u‖ ≤ 1 * ‖u‖ := by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hm u).coeFn_toLp] with x hx
    exact (congrArg norm hx).trans_le (hb u x)
  exact ⟨A.mkContinuous 1 hA,he⟩

theorem radial_map (Lz : ℝ) : ∃ P, RepresentsComponent Lz compR_C P := by
  apply component_exists _ (fun u => (cylindrical_mem (Lp.memLp u)).1)
  · intro u v x h
    simp only [compR_C,WfieldC,h]
  · intro u v
    funext x
    by_cases h : rad3 x = 0 <;> simp [compR_C,WfieldC,h]
    ring
  · intro a u
    funext x
    by_cases h : rad3 x = 0 <;> simp [compR_C,WfieldC,h]
    ring
  · intro u x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (cylindrical_sq u x))

theorem axial_map (Lz : ℝ) : ∃ P, RepresentsComponent Lz compZ_C P := by
  apply component_exists _ (fun u => (cylindrical_mem (Lp.memLp u)).2.1)
  · intro u v x h
    simp only [compZ_C,h]
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun u x => PiLp.norm_apply_le (u x) 2

end PipePoiseuille
