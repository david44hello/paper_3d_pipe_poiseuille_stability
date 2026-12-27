-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.OrbitTransfer
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Energy growth and uniqueness for the linear evolution

The cylindrical component inequality is pointwise. Integrating it
and using the energy identity gives the growth estimate for every
orbit. Applying that result to a difference proves uniqueness.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology

lemma cylindrical_sq (u : Space3 → Space3C) (x : Space3) :
    ‖compR_C u x‖ ^ 2 + ‖compZ_C u x‖ ^ 2 ≤ ‖u x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, compZ_C]
  apply add_le_add_left
  unfold compR_C
  split
  · simp; positivity
  · rename_i h
    have ha : 0 < rad3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_le_iff₀ (by positivity)]
    unfold WfieldC
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((x 0 : ℂ) * u x 0) ((x 1 : ℂ) * u x 1)) 2
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h₁
    apply h₁.trans
    rw [rad3, Real.sq_sqrt (by unfold radSq3; positivity), radSq3, ← sq_abs (x 0), ← sq_abs (x 1)]
    nlinarith only [sq_nonneg (|x 0| * ‖u x 1‖ - |x 1| * ‖u x 0‖)]

lemma pipe_signal_sq {Lz : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Lp E 2 (pipeMeasure Lz)) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂pipeMeasure Lz := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) v v
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  rw [integral_ofReal] at h
  exact RCLike.ofReal_injective h

lemma orbit_derivative_growth {Lz ν : ℝ} (hen : OrbitEnergy Lz)
    {u₀ : Space3 → Space3C} {u : ℝ → Space3 → Space3C}
    (hn : 0 < ν) (hi : InHPipeC Lz u₀) (hs : IsSemigroupSol Lz ν u₀ u) (t : ℝ) (ht : 0 < t) :
    ∃ d, HasDerivAt (fun s => normL2Pipe Lz (u s) ^ 2) d t ∧ d ≤ 2 * normL2Pipe Lz (u t) ^ 2 := by
  obtain ⟨d,hd,hle⟩ := orbit_energy_deriv hen hn hi hs t ht
  obtain ⟨r,z,hcomp,_⟩ := hen _ _ _ hn hi hs _ ht
  have hmem := (hs.1 t ht.le).1.1
  let w := hmem.toLp (u t)
  have hw : ∀ᵐ x ∂pipeMeasure Lz, w x = u t x := hmem.coeFn_toLp
  have hsum : ‖r‖ ^ 2 + ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hsq {E : Type} [NormedAddCommGroup E] (v : Lp E 2 (pipeMeasure Lz)) :
        Integrable (fun x => ‖v x‖ ^ 2) (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    rw [pipe_signal_sq, pipe_signal_sq, pipe_signal_sq, ← integral_add (hsq r) (hsq z)]
    apply integral_mono_ae ((hsq r).add (hsq z)) (hsq w)
    filter_upwards [hcomp, hw] with x h₁ h₂
    simp only [Pi.add_apply,h₁.1,h₁.2,h₂]
    exact cylindrical_sq _ _
  have hr : ‖r‖ = normL2Pipe Lz (compR_C (u t)) := pipe_norm_ae (hcomp.mono fun _ h => h.1)
  have hz : ‖z‖ = normL2Pipe Lz (compZ_C (u t)) := pipe_norm_ae (hcomp.mono fun _ h => h.2)
  rw [← hr, ← hz] at hle
  refine ⟨d,hd,?_⟩
  rw [← pipe_norm_ae hw]
  linarith only [hle, hsum, sq_nonneg (‖r‖ - ‖z‖)]

private lemma pipe_norm_diff {Lz : ℝ} {u v : Space3 → Space3C}
    (hu : MemLp u 2 (pipeMeasure Lz)) (hv : MemLp v 2 (pipeMeasure Lz)) :
    |normL2Pipe Lz u - normL2Pipe Lz v| ≤ normL2Pipe Lz (fun x => u x - v x) := by
  let U := hu.toLp u
  let V := hv.toLp v
  have hU : ∀ᵐ x ∂pipeMeasure Lz, U x = u x := hu.coeFn_toLp
  have hV : ∀ᵐ x ∂pipeMeasure Lz, V x = v x := hv.coeFn_toLp
  have hd : ∀ᵐ x ∂pipeMeasure Lz, (U - V) x = u x - v x := by
    filter_upwards [hU,hV,Lp.coeFn_sub U V] with x h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₁,h₂]
  rw [← pipe_norm_ae hU, ← pipe_norm_ae hV, ← pipe_norm_ae (f := fun x => u x - v x) hd]
  exact abs_norm_sub_norm_le U V

lemma orbit_growth {Lz ν : ℝ} (hen : OrbitEnergy Lz)
    {u₀ : Space3 → Space3C} {u : ℝ → Space3 → Space3C}
    (hn : 0 < ν) (hi : InHPipeC Lz u₀) (hs : IsSemigroupSol Lz ν u₀ u) (t : ℝ) (ht : 0 ≤ t) :
    normL2Pipe Lz (u t) ≤ Real.exp t * normL2Pipe Lz u₀ := by
  let U := fun t => normL2Pipe Lz (u t)
  have hc : ContinuousOn U (Ici 0) := by
    intro t ht
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := hs.2.2.1 t ht ε hε
    refine ⟨δ,hδ,fun s hs' hst => ?_⟩
    rw [Real.dist_eq] at hst ⊢
    exact (pipe_norm_diff (hs.1 s hs').1.1 (hs.1 t ht).1.1).trans_lt (h s hs' hst)
  let F := fun t => Real.exp (-(2 * t)) * U t ^ 2
  have hF : ContinuousOn F (Ici 0) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (-(2 * x))) (Ici 0)).mul (hc.pow 2)
  have hder (r : ℝ) (hr : r ∈ interior (Ici (0 : ℝ))) :
      DifferentiableAt ℝ F r ∧ deriv F r ≤ 0 := by
    rw [interior_Ici] at hr
    obtain ⟨d,hd,hle⟩ := orbit_derivative_growth hen hn hi hs r hr
    have h₁ := (((hasDerivAt_id' r).const_mul (2 : ℝ)).neg.exp).mul hd
    exact ⟨h₁.differentiableAt, h₁.deriv.trans_le
      (by simp only [Pi.neg_apply]; linarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(2 * r))).le])⟩
  have hanti : AntitoneOn F (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) hF
      (fun r hr => (hder r hr).1.differentiableWithinAt) (fun r hr => (hder r hr).2)
  have bound := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  have h0 : U 0 = normL2Pipe Lz u₀ := by
    unfold U normL2Pipe normLpPipe
    rw [eLpNorm_congr_ae hs.2.1]
  have hp : 0 ≤ normL2Pipe Lz u₀ := ENNReal.toReal_nonneg
  unfold F at bound
  rw [h0, mul_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at bound
  apply (sq_le_sq₀ (by exact ENNReal.toReal_nonneg) (by positivity)).mp
  rwa [mul_pow, sq (Real.exp _), ← Real.exp_add, ← two_mul]

theorem orbit_unique {Lz ν : ℝ} (hen : OrbitEnergy Lz) (hsub : OrbitSubtraction Lz)
    {u₀ : Space3 → Space3C} {u v : ℝ → Space3 → Space3C}
    (hn : 0 < ν) (hi : InHPipeC Lz u₀) (hu : IsSemigroupSol Lz ν u₀ u)
    (hv : IsSemigroupSol Lz ν u₀ v) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ x ∂pipeMeasure Lz, u t x = v t x := by
  have hd := hsub ν u₀ u v hn hi hu hv
  have h0 : InHPipeC Lz 0 := by
    refine ⟨⟨MemLp.zero, fun φ _ => by simp⟩, ?_⟩
    simp [axialMeanC]
  have hb := orbit_growth hen hn h0 hd t ht
  have hn0 : normL2Pipe Lz (0 : Space3 → Space3C) = 0 := by simp [normL2Pipe, normLpPipe]
  rw [hn0, mul_zero] at hb
  have hm := (hd.1 t ht).1.1
  let w := hm.toLp ((u - v) t)
  have he : ∀ᵐ x ∂pipeMeasure Lz, w x = (u - v) t x := hm.coeFn_toLp
  have hw : w = 0 := norm_eq_zero.mp (le_antisymm ((pipe_norm_ae he).le.trans hb) (norm_nonneg w))
  rw [hw] at he
  filter_upwards [he, Lp.coeFn_zero Space3C 2 (pipeMeasure Lz)] with x hx hz
  exact sub_eq_zero.mp (hx.symm.trans hz)

end PipePoiseuille
