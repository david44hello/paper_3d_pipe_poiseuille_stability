-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic
public import PipePoiseuille.Proofs.FourierEnergy

/-!
# Comparing the radial and axial contributions to kinetic growth
-/

@[expose] public section

noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

lemma pipe_norm_ae {E : Type} [NormedAddCommGroup E] {Lz : ℝ}
    {v : Lp E 2 (pipeMeasure Lz)} {f : Space3 → E}
    (he : ∀ᵐ x ∂pipeMeasure Lz, v x = f x) :
    ‖v‖ = normL2Pipe Lz f := by
  rw [Lp.norm_def, normL2Pipe, normLpPipe, eLpNorm_congr_ae he]

private lemma radial_contraction {Lz : ℝ} {p r : PipeScalar Lz}
    (hp : ∀ᵐ x ∂pipeMeasure Lz, p x = (rad3 x : ℂ) * r x) : ‖p‖ ≤ ‖r‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hp, ae_restrict_mem (show MeasurableSet (PipeFund Lz) by
    have hz : Measurable (fun x : Space3 => x 2) := by fun_prop
    have hr : Measurable (fun x : Space3 => x 0 ^ 2 + x 1 ^ 2) := by fun_prop
    exact (measurableSet_lt hr (measurable_const (a := (1 : ℝ)))).inter
      ((measurableSet_lt (measurable_const (a := (0 : ℝ))) hz).inter
        (measurableSet_lt hz (measurable_const (a := Lz)))))] with x hx hxmem
  have hr : rad3 x ≤ 1 := by
    unfold rad3 radSq3
    exact Real.sqrt_le_one.mpr hxmem.1.le
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ rad3 x from Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) hr

lemma orbit_energy_deriv {Lz ν : ℝ} (hen : OrbitEnergy Lz)
    {u₀ : Space3 → Space3C} {u : ℝ → Space3 → Space3C} (hν : 0 < ν)
    (h₀ : InHPipeC Lz u₀) (hu : IsSemigroupSol Lz ν u₀ u) (t : ℝ) (ht : 0 < t) :
    ∃ d : ℝ, HasDerivAt (fun s => normL2Pipe Lz (u s) ^ 2) d t ∧
      d ≤ 4 * normL2Pipe Lz (compR_C (u t)) * normL2Pipe Lz (compZ_C (u t)) := by
  obtain ⟨r, z, hcomp, p, hp, hd⟩ := hen ν u₀ u hν h₀ hu t ht
  refine ⟨_, hd, ?_⟩
  have hR : ‖r‖ = normL2Pipe Lz (compR_C (u t)) := pipe_norm_ae (hcomp.mono fun _ h => h.1)
  have hZ : ‖z‖ = normL2Pipe Lz (compZ_C (u t)) := pipe_norm_ae (hcomp.mono fun _ h => h.2)
  have hcross := (Complex.re_le_norm (inner ℂ p z)).trans
    ((norm_inner_le_norm p z).trans (mul_le_mul_of_nonneg_right (radial_contraction hp) (norm_nonneg z)))
  rw [← hR, ← hZ]
  linarith only [hcross, mul_nonneg hν.le (sq_nonneg (normGradL2Pipe Lz (u t)))]

end PipePoiseuille
