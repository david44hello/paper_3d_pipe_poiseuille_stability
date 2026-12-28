-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import PipePoiseuille.Proofs.LowSobolev
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Appendix E. Approximation of real velocity fields by periodic tests

The smooth Sobolev estimate applies to differences of tests. Convergence in
measure then passes the resulting L⁶ bounds to the error against the H¹₀ field.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {L : ℝ} {u f g : V}

private lemma test_weak (hL : 0 < L) (hf : IsSmoothPeriodicPipeTest L f) (i : Fin 3) :
    HasWeakDerivPipe L i f (partial3 i f) :=
  (pipe_classical_partial_le_grad hL hf.1.1.contDiffOn (fun x _ => hf.1.2 x) i).1

private lemma test_h1 (hL : 0 < L) (hf : IsSmoothPeriodicPipeTest L f) :
    InH1Pipe L f :=
  ⟨(test_weak hL hf 0).1, fun i => ⟨_, test_weak hL hf i⟩⟩

private lemma test_sub (hf : IsSmoothPeriodicPipeTest L f) (hg : IsSmoothPeriodicPipeTest L g) :
    IsSmoothPeriodicPipeTest L (f - g) := by
  obtain ⟨⟨hfc, hfp⟩, r, hr, hfr⟩ := hf
  obtain ⟨⟨hgc, hgp⟩, s, hs, hgs⟩ := hg
  refine ⟨⟨hfc.sub hgc, fun x => congrArg₂ (· - ·) (hfp x) (hgp x)⟩,
    max r s, max_lt hr hs, fun x hx => ?_⟩
  rw [Pi.sub_apply, hfr x (max_le_iff.mp hx).1, hgs x (max_le_iff.mp hx).2, sub_self]

private lemma test_sobolev (hL : 0 < L) (hf : IsSmoothPeriodicPipeTest L f) :
    MemLp f 6 (pipeMeasure L) ∧ normLpPipe L 6 f ≤ (4 + L⁻¹) * normH1Pipe L f := by
  apply pipe_L6_of_H1_zero hL hf.1.1.contDiffOn (fun x _ => hf.1.2 x)
  obtain ⟨r, hr, hvan⟩ := hf.2
  intro x hx
  exact hvan x (by simpa [rad3, hx] using hr.le)

private lemma h1_sub (hf : InH1Pipe L f) (hg : InH1Pipe L g) : InH1Pipe L (f - g) :=
  ⟨hf.1.sub hg.1, fun i => ⟨_, real_weak_sub (real_weak hf i) (real_weak hg i)⟩⟩

-- Apply the reverse triangle inequality to the pair of L² and gradient norms.
private lemma h1_dist_le (hL : 0 < L) (hu : InH1Pipe L u)
    (hf : InH1Pipe L f) (hg : InH1Pipe L g) :
    normH1Pipe L (f - g) ≤ normH1Pipe L (u - f) + normH1Pipe L (u - g) := by
  let pair (v : V) := mkSpace2 (normL2Pipe L v) (normGradL2Pipe L v)
  have hp (v : V) : ‖pair v‖ = normH1Pipe L v := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have ha := h1_sub hu hg
  have hb := h1_sub hf hg
  have h : ‖pair (u - g) - pair (f - g)‖ ≤ normH1Pipe L ((u - g) - (f - g)) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sqrt_le_sqrt (add_le_add
      (pow_le_pow_left₀ (abs_nonneg _) (normL2Pipe_sub_le ha.1 hb.1) 2)
      (pow_le_pow_left₀ (abs_nonneg _) (normGradL2Pipe_sub_le hL ha hb) 2))
  have h' := (abs_norm_sub_norm_le _ _).trans h
  rw [hp, hp, sub_sub_sub_cancel_right, abs_sub_comm] at h'
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans h')

private lemma partial_error (hL : 0 < L) (hu : InH1Pipe L u)
    (hf : IsSmoothPeriodicPipeTest L f) (i : Fin 3) :
    normL2Pipe L (weakDerivPipe L i u - partial3 i f) ≤ normH1Pipe L (u - f) := by
  have hd : weakDerivPipe L i (u - f) =ᵐ[pipeMeasure L] weakDerivPipe L i u - partial3 i f :=
    real_weakDerivPipe_eq_ae hL (real_weak_sub (real_weak hu i) (test_weak hL hf i))
  rw [← normL2Pipe_congr_ae hd]
  refine le_trans ?_ (normGradL2Pipe_le_normH1Pipe _)
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => normL2Pipe L (weakDerivPipe L j (u - f)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private lemma l2_limit {φ : ℕ → V} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hm : ∀ n, MemLp (u - φ n) 2 (pipeMeasure L))
    (hb : ∀ n, normL2Pipe L (u - φ n) ≤ δ n) :
    Tendsto (fun n => eLpNorm (φ n - u) 2 (pipeMeasure L)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => eLpNorm (u - φ n) 2 (pipeMeasure L)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n => (hm n).eLpNorm_ne_top)).mp
      (squeeze_zero (fun _ => ENNReal.toReal_nonneg) hb hδ)
  exact ht.congr' (Eventually.of_forall fun n => eLpNorm_sub_comm _ _ _ _)

-- For fixed n, the differences φ m - φ n converge in measure to u - φ n.
-- The Sobolev estimate on these smooth differences is uniform for large m.
private lemma l6_limit (hL : 0 < L) (hu : InH1Pipe L u) {φ : ℕ → V}
    (ht : ∀ n, IsSmoothPeriodicPipeTest L (φ n))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ n, 0 < δ n)
    (hb : ∀ n, normH1Pipe L (u - φ n) ≤ δ n) :
    Tendsto (fun n => eLpNorm (φ n - u) 6 (pipeMeasure L)) atTop (𝓝 0) := by
  have ht1 (n : ℕ) := test_h1 hL (ht n)
  have h2 : Tendsto (fun n => eLpNorm (φ n - u) 2 (pipeMeasure L)) atTop (𝓝 0) :=
    l2_limit hδ (fun n => hu.1.sub (ht1 n).1)
      (fun n => (normL2Pipe_le_normH1Pipe _).trans (hb n))
  have hlim : Tendsto (fun n => ENNReal.ofReal ((4 + L⁻¹) * (δ n + δ n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((hδ.add hδ).const_mul (4 + L⁻¹))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => ?_)
  rw [eLpNorm_sub_comm]
  refine eLpNorm_le_of_tendstoInMeasure (f := fun m => φ m - φ n) (u := atTop) ?_ ?_
    (fun m => ((ht1 m).1.sub (ht1 n).1).aestronglyMeasurable)
  · filter_upwards [hδ.eventually (gt_mem_nhds (hpos n))] with m hm
    obtain ⟨hmem, hs⟩ := test_sobolev hL (test_sub (ht m) (ht n))
    have hd := (h1_dist_le hL hu (ht1 m) (ht1 n)).trans
      (add_le_add ((hb m).trans (show δ m < δ n from hm).le) (hb n))
    exact (ENNReal.ofReal_toReal hmem.eLpNorm_ne_top).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hs.trans (mul_le_mul_of_nonneg_left hd (by positivity))))
  · apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    simpa only [sub_sub_sub_cancel_right] using h2

/-- The H¹₀ approximants converge in L⁴, and their classical partials converge
in L² to the corresponding weak derivatives of the velocity. -/
theorem dense (hL : 0 < L) : Dense L := by
  intro u hu
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (n : ℕ) : 0 < δ n := by unfold δ; positivity
  choose φ ht herr using fun n => hu.2 (δ n) (hpos n)
  have hb (n : ℕ) : normH1Pipe L (u - φ n) ≤ δ n := (herr n).le
  have h6 := l6_limit hL hu.1 ht hδ hpos hb
  have hu6 : MemLp u 6 (pipeMeasure L) :=
    Lp.memLp_of_cauchy_tendsto (by norm_num) (fun n => (test_sobolev hL (ht n)).1) u h6
  have : IsFiniteMeasure (pipeMeasure L) := pipe_finite L
  refine ⟨hu6.mono_exponent (by norm_num), φ, ht, ?_, fun i => ?_⟩
  · have hfin : (pipeMeasure L) univ ^ (1 / (4 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    have hlim := ENNReal.Tendsto.mul_const h6 (Or.inr hfin)
    rw [zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => ?_)
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      (((test_h1 hL (ht n)).1.sub hu.1.1).aestronglyMeasurable)
  · exact l2_limit hδ (fun n => (real_weak hu.1 i).2.1.sub (test_weak hL (ht n) i).2.1)
      (fun n => (partial_error hL hu.1 (ht n) i).trans (hb n))

end PipePoiseuille.WeakNS
