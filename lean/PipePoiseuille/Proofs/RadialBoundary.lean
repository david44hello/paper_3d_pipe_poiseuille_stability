-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialIVP
public import PipePoiseuille.Proofs.RadialCorrector
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Prescribed boundary data for regular radial systems

A linear right inverse to evaluation at the axis selects regular solutions.
Composing with evaluation at the wall gives a square linear map.
Triviality of the Dirichlet kernel makes this map injective and hence onto.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set
variable {ι : Type} [Fintype ι] {n : ℤ} {l : ℝ} {P Q : MatrixCurve ι}

lemma RadialSystem.sub_real {u w : ι → ℝ → ℂ}
    (hu : RadialSystem n l P Q u) (hw : RadialSystem n l P Q w) (c : ℝ) :
    RadialSystem n l P Q (fun i => subtractProfile (u i) (w i) c) := by
  refine ⟨fun i => regular_subtractProfile (hu.1 i) (hw.1 i) c, ?_⟩
  intro r hr i
  have h0 : (fun j => subtractProfile (u j) (w j) c r.val) =
      (fun j => u j r.val) - c • (fun j => w j r.val) := by
    funext j
    simp [subtractProfile, Complex.real_smul]
  have h1 : (fun j => (r.val : ℂ) * deriv (subtractProfile (u j) (w j) c) r.val) =
      (fun j => (r.val : ℂ) * deriv (u j) r.val) - c • (fun j => (r.val : ℂ) * deriv (w j) r.val) := by
    funext j
    rw [deriv_subtractProfile (hu.1 j) (hw.1 j) c r.property]
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
    ring
  rw [lap_subtractProfile (hu.1 i) (hw.1 i) _ _ _ hr, hu.2 r hr i, hw.2 r hr i, h0, h1]
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
  ring

private def RegularBranch (m : ℕ) (n : ℤ) (l : ℝ) (P Q : MatrixCurve ι) (y : ℝ → ι → ℂ) : Prop :=
  Continuous y ∧ RadialSystem n l P Q (fun i => radialPower m (fun r => y r i))

private lemma branch_sub {m : ℕ} {y z : ℝ → ι → ℂ} (hy : RegularBranch m n l P Q y)
    (hz : RegularBranch m n l P Q z) (c : ℝ) : RegularBranch m n l P Q (y - c • z) := by
  refine ⟨hy.1.sub (hz.1.const_smul c), ?_⟩
  have he : (fun i => radialPower m (fun r => (y - c • z) r i)) =
      (fun i => subtractProfile (radialPower m (fun r => y r i)) (radialPower m (fun r => z r i)) c) := by
    funext i r
    simp only [radialPower, subtractProfile, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
    ring
  rw [he]
  exact hy.2.sub_real hz.2 c

/-- For each nonzero angular frequency the homogeneous system admits every
wall value if the zero-wall problem has only the zero profile in the interior. -/
theorem radial_boundary_value (hn : n ≠ 0) (l : ℝ) (P Q : MatrixCurve ι)
    (hker : ∀ u, RadialSystem n l P Q u → (∀ i, u i 1 = 0) →
      ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, u i r = 0)
    (b : ι → ℂ) : ∃ u, RadialSystem n l P Q u ∧ ∀ i, u i 1 = b i := by
  let m := n.natAbs - 1
  have hm : m + 1 = n.natAbs := Nat.sub_add_cancel (Int.natAbs_pos.mpr hn)
  have hn2 : (n : ℝ) ^ 2 = ((m : ℝ) + 1) ^ 2 := by
    rw [← Nat.cast_add_one, hm, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  obtain ⟨y₀, hcont, _, hsys⟩ := radial_initial_value m hn2 l P Q 0
  have hz : RegularBranch m n l P Q 0 := by
    have hy : RegularBranch m n l P Q y₀ := ⟨hcont, hsys⟩
    simpa using branch_sub hy hy 1
  let S : Submodule ℝ (ℝ → ι → ℂ) := {
    carrier := {y | RegularBranch m n l P Q y}
    zero_mem' := hz
    add_mem' := fun {y z} hy hz' => by
      change RegularBranch m n l P Q (y + z)
      simpa using branch_sub (show RegularBranch m n l P Q y from hy)
        (show RegularBranch m n l P Q z from hz') (-1)
    smul_mem' := fun c y hy => by
      change RegularBranch m n l P Q (c • y)
      simpa using branch_sub hz (show RegularBranch m n l P Q y from hy) (-c) }
  let evalAt (x : ℝ) : S →ₗ[ℝ] (ι → ℂ) := {
    toFun := fun y => y.val x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hsur : Function.Surjective (evalAt 0) := by
    intro a
    obtain ⟨y, hy, h0, hsys'⟩ := radial_initial_value m hn2 l P Q a
    exact ⟨⟨y, show RegularBranch m n l P Q y from ⟨hy, hsys'⟩⟩, h0⟩
  obtain ⟨J, hJ⟩ := (evalAt 0).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  let L := (evalAt 1).comp J
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro a ha
    have hbranch : RegularBranch m n l P Q (J a).val := (J a).property
    have hw : (J a).val 1 = 0 := ha
    have hi := hker _ hbranch.2 (fun i => by simp [radialPower, hw])
    have hinit : (J a).val 0 = a := DFunLike.congr_fun hJ a
    rw [← hinit]
    funext i
    exact radialPower_leading_zero (m := m) (y := fun r => (J a).val r i)
      ((continuous_apply i).comp hbranch.1).continuousAt (hi i)
  obtain ⟨a, ha⟩ := (LinearMap.surjective_of_injective hL) b
  have hbranch : RegularBranch m n l P Q (J a).val := (J a).property
  have hw : (J a).val 1 = b := ha
  exact ⟨_, hbranch.2, fun i => by simp [radialPower, hw]⟩

end PipePoiseuille
