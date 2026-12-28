-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Appendix E. Skew symmetry of transport for Sobolev velocities

Keep the solenoidal field fixed. Pair each partial derivative in L² with the
L² product of one velocity component and the other field. This permits both
smooth test fields to converge at once.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {L : ℝ} {u v w : V}

private lemma continuous_mem (hL : 0 < L) (hv : Continuous v) (p : ℝ≥0∞) :
    MemLp v p (pipeMeasure L) := by
  let K := Metric.closedBall (0 : Space3) (1 + L)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hs : PipeFund L ⊆ K := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact (add_le_add hx.1.le (pow_le_pow_left₀ hx.2.1.le hx.2.2.le 2)).trans
      (by nlinarith)
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  apply MemLp.mono_measure (Measure.restrict_mono_set volume hs)
  exact MemLp.of_bound hv.aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono hC)

-- The exponents for the product, as in HighPipeInterp.
private lemma four_four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h4 : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨h4, h4⟩),
    ← ENNReal.ofReal_toReal h2, ENNReal.toReal_add h4 h4]
  norm_num

attribute [local instance] four_four_two

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private def coordMul (i : Fin 3) : Space3 →L[ℝ] Space3 →L[ℝ] Space3 :=
  (ContinuousLinearMap.lsmul ℝ ℝ).comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i)

private def weight (hu : MemLp u 4 (pipeMeasure L)) (i : Fin 3) :
    Lp Space3 4 (pipeMeasure L) →L[ℝ] Lp Space3 2 (pipeMeasure L) :=
  (coordMul i).holderL (pipeMeasure L) 4 4 2 (hu.toLp u)

private def tested (u : V) (D : Fin 3 → V) (w : V) (x : Space3) : ℝ :=
  inner ℝ (∑ i, u x i • D i x) (w x)

private lemma tested_pairing {D : Fin 3 → V} (hu : MemLp u 4 (pipeMeasure L))
    (hD : ∀ i, MemLp (D i) 2 (pipeMeasure L)) (hw : MemLp w 4 (pipeMeasure L)) :
    Integrable (tested u D w) (pipeMeasure L) ∧
    (∫ x, tested u D w x ∂pipeMeasure L) =
      ∑ i, inner ℝ ((hD i).toLp (D i)) (weight hu i (hw.toLp w)) := by
  let f (i : Fin 3) (x : Space3) :=
    inner ℝ ((hD i).toLp (D i) x) (weight hu i (hw.toLp w) x)
  have hf (i : Fin 3) : Integrable (f i) (pipeMeasure L) :=
    L2.integrable_inner (𝕜 := ℝ) ((hD i).toLp (D i)) (weight hu i (hw.toLp w))
  have he (i : Fin 3) : weight hu i (hw.toLp w) =ᵐ[pipeMeasure L]
      fun x => u x i • w x := by
    refine ((coordMul i).coeFn_holder (r := 2) (hu.toLp u) (hw.toLp w)).trans ?_
    filter_upwards [hu.coeFn_toLp, hw.coeFn_toLp] with x hx hy
    rw [hx, hy]
    rfl
  have hsum : (fun x => ∑ i, f i x) =ᵐ[pipeMeasure L] tested u D w := by
    filter_upwards [ae_all_iff.2 he, ae_all_iff.2 (fun i => (hD i).coeFn_toLp)] with x hx hy
    rw [tested, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [hx i, hy i, real_inner_smul_left, real_inner_smul_right]
  refine ⟨(integrable_finsetSum _ (fun i _ => hf i)).congr hsum, ?_⟩
  rw [← integral_congr_ae hsum, integral_finsetSum _ (fun i _ => hf i)]
  exact Finset.sum_congr rfl fun i _ => (L2.inner_def (𝕜 := ℝ) _ _).symm

private lemma tested_limit (hL : 0 < L) (hu : MemLp u 4 (pipeMeasure L))
    (hv : InH10Pipe L v) (hw : MemLp w 4 (pipeMeasure L))
    {φ ψ : ℕ → V} (hφ : ∀ n, IsSmoothPeriodicPipeTest L (φ n))
    (hψ : ∀ n, IsSmoothPeriodicPipeTest L (ψ n))
    (hd : ∀ i, Tendsto (fun n => eLpNorm (partial3 i (φ n) - weakDerivPipe L i v)
      2 (pipeMeasure L)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (ψ n - w) 4 (pipeMeasure L)) atTop (𝓝 0)) :
    Integrable (fun x => inner ℝ (adv L u v x) (w x)) (pipeMeasure L) ∧
    (∀ n, Integrable (tested u (fun i => partial3 i (φ n)) (ψ n)) (pipeMeasure L)) ∧
    Tendsto (fun n => ∫ x, tested u (fun i => partial3 i (φ n)) (ψ n) x ∂pipeMeasure L)
      atTop (𝓝 (∫ x, inner ℝ (adv L u v x) (w x) ∂pipeMeasure L)) := by
  have hD (i : Fin 3) : MemLp (weakDerivPipe L i v) 2 (pipeMeasure L) := by
    rw [weakDerivPipe, dite_eq_left (hv.1.2 i)]
    exact (hv.1.2 i).choose_spec.2.1
  have hφD (n : ℕ) (i : Fin 3) : MemLp (partial3 i (φ n)) 2 (pipeMeasure L) :=
    continuous_mem hL (((hφ n).1.1.continuous_fderiv (by simp)).clm_apply continuous_const) 2
  have hψ4 (n : ℕ) := continuous_mem hL (hψ n).1.1.continuous 4
  have hφlim (i : Fin 3) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => partial3 i (φ n)) (fun n => hφD n i) _ (hD i)).2 (hd i)
  have hψlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' ψ hψ4 w hw).2 hlim
  have hpair := tested_pairing hu hD hw
  have hp (n : ℕ) := tested_pairing hu (hφD n) (hψ4 n)
  refine ⟨hpair.1, fun n => (hp n).1, ?_⟩
  change Tendsto _ atTop (𝓝 (∫ x, tested u (fun i => weakDerivPipe L i v) w x ∂pipeMeasure L))
  simp only [hpair.2, fun n => (hp n).2]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (hφlim i).inner (((weight hu i).continuous.tendsto _).comp hψlim)

private lemma smooth_zero (hu : IsSolenoidalPipeR L u)
    (hv : IsSmoothPeriodicPipe L v) (hw : IsSmoothPeriodicPipe L w) :
    (∫ x, tested u (fun i => partial3 i v) w x +
      tested u (fun i => partial3 i w) v x ∂pipeMeasure L) = 0 := by
  have htest : IsSmoothPeriodicPipe L (fun x => inner ℝ (v x) (w x)) :=
    ⟨hv.1.inner ℝ hw.1, fun x => by simp only [hv.2 x, hw.2 x]⟩
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (hu.2 _ htest)
  symm
  dsimp only [tested]
  rw [PiLp.inner_apply, sum_inner, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change inner ℝ (u x i) (partial3 i (fun y => inner ℝ (v y) (w y)) x) = _
  rw [Real.inner_apply, real_inner_smul_left, real_inner_smul_left]
  unfold partial3
  rw [fderiv_inner_apply ℝ (hv.1.differentiable (by simp) x)
    (hw.1.differentiable (by simp) x), real_inner_comm (v x)]
  ring

/-- A solenoidal Sobolev velocity transports two zero-trace fields skew-symmetrically. -/
theorem skew (hL : 0 < L) (ha : Dense L) (hu : InH10SigmaPipeR L u)
    (hv : InH10Pipe L v) (hw : InH10Pipe L w) :
    Integrable (fun x => inner ℝ (adv L u v x) (w x)) (pipeMeasure L) ∧
    (∫ x, inner ℝ (adv L u v x) (w x) ∂pipeMeasure L) =
      -(∫ x, inner ℝ (adv L u w x) (v x) ∂pipeMeasure L) := by
  have hu4 := (ha hu.1).1
  obtain ⟨hv4, φ, hφ, hφlim, hφD⟩ := ha hv
  obtain ⟨hw4, ψ, hψ, hψlim, hψD⟩ := ha hw
  obtain ⟨hi, hi₁, hl₁⟩ := tested_limit hL hu4 hv hw4 hφ hψ hφD hψlim
  obtain ⟨_, hi₂, hl₂⟩ := tested_limit hL hu4 hw hv4 hψ hφ hψD hφlim
  refine ⟨hi, eq_neg_of_add_eq_zero_left (tendsto_nhds_unique (hl₁.add hl₂) ?_)⟩
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  exact (smooth_zero hu.2 (hφ n).1 (hψ n).1).symm.trans (integral_add (hi₁ n) (hi₂ n))

end PipePoiseuille.WeakNS
