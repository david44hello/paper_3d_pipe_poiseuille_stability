-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixViscous
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Appendix E.1, closure of the mean-free viscous L² estimate

We pass from smooth truncated sources to a given limit trajectory. The
velocity converges in spatial L² at each nonnegative time, including zero.
The gradient norms converge almost everywhere in positive time. Convergence
of the radial moment follows from the bounded lift map. Only the forces
have to converge in a global time norm.

A common subsequence for the two scalar time norms preserves the constant
in the sum. Fatou gives both finiteness and the required inequalities.
No assertion about existence of approximating orbits is made here.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology

variable {Lz ν : ℝ}

/-- Closure of the smooth truncated mean-free orbits at the viscous weight.
The time L² sources are extended by zero to negative time. The cutoff may
vary with the orbit. The local integrability requirement concerns only the
approximants, and the gradient convergence is stated on physical velocities. -/
def AppendixViscousLimit (Lz ν : ℝ) (V : ℝ → PipeVelocity Lz)
    (H : TimeL2 (PipeVelocity Lz)) : Prop :=
  ContinuousOn V (Ici 0) ∧
  ∃ (T : ℕ → ℝ) (Vn : ℕ → ℝ → PipeVelocity Lz) (U Hn : ℕ → TimeL2 (PipeVelocity Lz)),
    (∀ n, 0 < T n ∧ ForcedOrbit Lz ν (c0Const * ν) (T n) (Vn n) (U n) (Hn n) ∧
      TruncatedSource Lz (T n) (Hn n) ∧
      ∀ R > (0 : ℝ), IntegrableOn (fun t => normGradL2Pipe Lz (U n t) ^ 2) (Ioc 0 R)) ∧
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun n => Vn n t) atTop (𝓝 (V t))) ∧
    Tendsto Hn atTop (𝓝 H) ∧
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun n => normGradL2Pipe Lz (Vn n t)) atTop (𝓝 (normGradL2Pipe Lz (V t)))

private lemma appendix_limit_fatou {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {b : ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (ha : ∀ᵐ t ∂μ, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (hb : Tendsto (fun n => (eLpNorm (f n) 2 μ).toReal) atTop (𝓝 b)) :
    MemLp g 2 μ ∧ (eLpNorm g 2 μ).toReal ≤ b := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) ha
  have he : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 (ENNReal.ofReal b)) := by
    refine (ENNReal.tendsto_ofReal hb).congr' (Eventually.of_forall fun n => ?_)
    exact ENNReal.ofReal_toReal (hf n).eLpNorm_lt_top.ne
  have hle := (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun n => (hf n).aestronglyMeasurable) g hm ha).trans_eq
    he.liminf_eq
  have h0 : 0 ≤ b := ge_of_tendsto' hb fun _ => ENNReal.toReal_nonneg
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal h0)⟩

/-- Extract one pair of limiting norms, independently of the observation time. -/
private lemma appendix_limit_pair {G W B : ℕ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hG : ∀ n, 0 ≤ G n) (hW : ∀ n, 0 ≤ W n)
    (hbound : ∀ n, a * G n + W n ≤ B n) (hB : Tendsto B atTop (𝓝 b)) :
    ∃ g w : ℝ, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (G ∘ k) atTop (𝓝 g) ∧ Tendsto (W ∘ k) atTop (𝓝 w) := by
  have hm : ∀ᶠ n in atTop, (G n, W n) ∈ Icc 0 ((b + 1) / a) ×ˢ Icc 0 (b + 1) := by
    filter_upwards [hB.eventually (gt_mem_nhds (show b < b + 1 by linarith))] with n hn
    have h := (hbound n).trans (show B n < b + 1 from hn).le
    refine ⟨⟨hG n, (le_div_iff₀ ha).mpr ?_⟩, hW n, ?_⟩
    · rw [mul_comm]
      exact (le_add_of_nonneg_right (hW n)).trans h
    · exact (le_add_of_nonneg_left (mul_nonneg ha.le (hG n))).trans h
  obtain ⟨p, _, k, hk, hp⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq'
    (x := fun n => (G n, W n)) hm.frequently
  exact ⟨p.1, p.2, k, hk, hp.fst_nhds, hp.snd_nhds⟩

private lemma appendix_limit_moment {X : ℕ → PipeVelocity Lz} {v : PipeVelocity Lz}
    (h : Tendsto X atTop (𝓝 v)) :
    Tendsto (fun n => normL2Pipe Lz (WfieldC (X n))) atTop (𝓝 (normL2Pipe Lz (WfieldC v))) := by
  obtain ⟨A, hA⟩ := lift_map Lz
  have he (u : PipeVelocity Lz) : normL2Pipe Lz (WfieldC u) = ‖A u‖ :=
    (pipe_norm_ae (hA u u (ae_of_all _ fun _ => rfl))).symm
  simp only [he]
  exact ((A.continuous.tendsto v).comp h).norm

/-- Equation `viscous-L2` on the closure of the smooth truncated forced
orbits. Both time norms are finite on the full positive half-line. -/
theorem appendix_viscous_L2_limit (cwz : CWZ2023Inputs) (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (reg : TransportRegularity Lz) :
    ∃ ν₀ C : ℝ, 0 < ν₀ ∧ ν₀ ≤ nu0Of cwz Lz ∧ 1 ≤ C ∧
      ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
      ∀ {V : ℝ → PipeVelocity Lz} {H : TimeL2 (PipeVelocity Lz)},
      AppendixViscousLimit Lz ν V H →
      MemLp (fun t => normGradL2Pipe Lz (V t)) 2 (volume.restrict (Ioi 0)) ∧
      MemLp (fun t => normL2Pipe Lz (WfieldC (V t))) 2 (volume.restrict (Ioi 0)) ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖V t‖ + Real.sqrt ν * (eLpNorm (fun s => normGradL2Pipe Lz (V s)) 2
          (volume.restrict (Ioi 0))).toReal +
          (eLpNorm (fun s => normL2Pipe Lz (WfieldC (V s))) 2
            (volume.restrict (Ioi 0))).toReal ≤
          C * ν⁻¹ * viscousSize ν ‖V 0‖ ‖H‖ := by
  obtain ⟨ν₀, C, h₀, hc, hC, hest⟩ := appendix_viscous_L2 cwz hL HL reg
  refine ⟨ν₀, C, h₀, hc, hC, ?_⟩
  rintro ν hn hν V H ⟨_, T, Vn, U, Hn, ho, hv, hf, hd⟩
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let D (n : ℕ) (t : ℝ) := normGradL2Pipe Lz (U n t)
  let M (n : ℕ) (t : ℝ) := normL2Pipe Lz (WfieldC (U n t))
  let G (n : ℕ) := (eLpNorm (D n) 2 μ).toReal
  let W (n : ℕ) := (eLpNorm (M n) 2 μ).toReal
  let B (n : ℕ) := C * ν⁻¹ * viscousSize ν ‖Vn n 0‖ ‖Hn n‖
  have hB : Tendsto B atTop (𝓝 (C * ν⁻¹ * viscousSize ν ‖V 0‖ ‖H‖)) :=
    ((hv 0 le_rfl).norm.add (hf.norm.const_mul _)).const_mul _
  have he (n : ℕ) : MemLp (D n) 2 μ ∧ MemLp (M n) 2 μ ∧
      ∀ t : ℝ, 0 ≤ t → ‖Vn n t‖ + Real.sqrt ν * G n + W n ≤ B n :=
    hest hn hν (ho n).1 (ho n).2.1 (ho n).2.2.1 (ho n).2.2.2
  have hb (n : ℕ) : Real.sqrt ν * G n + W n ≤ B n :=
    (add_le_add_left (le_add_of_nonneg_left (norm_nonneg _)) _).trans ((he n).2.2 0 le_rfl)
  obtain ⟨g, w, k, hk, hg, hw⟩ := appendix_limit_pair (Real.sqrt_pos.mpr hn)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hb hB
  have hu : ∀ᵐ t ∂μ, ∀ n, Vn n t = U n t := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (ho n).2.1.2.2.2] with t ht hu
    exact (hu.2 ht).1
  have hD : ∀ᵐ t ∂μ, Tendsto (fun j => D (k j) t) atTop (𝓝 (normGradL2Pipe Lz (V t))) := by
    filter_upwards [hu, hd] with t ht hd'
    simpa only [Function.comp_def, D, ht] using hd'.comp hk.tendsto_atTop
  have hM : ∀ᵐ t ∂μ, Tendsto (fun j => M (k j) t) atTop (𝓝 (normL2Pipe Lz (WfieldC (V t)))) := by
    filter_upwards [hu, ae_restrict_mem measurableSet_Ioi] with t ht hp
    have h := appendix_limit_moment (hv t (show 0 < t from hp).le)
    simpa only [Function.comp_def, M, ht] using h.comp hk.tendsto_atTop
  obtain ⟨hgm, hgl⟩ := appendix_limit_fatou (fun j => (he (k j)).1) hD hg
  obtain ⟨hwm, hwl⟩ := appendix_limit_fatou (fun j => (he (k j)).2.1) hM hw
  refine ⟨hgm, hwm, fun t ht => ?_⟩
  have hlim := (((hv t ht).norm.comp hk.tendsto_atTop).add (hg.const_mul (Real.sqrt ν))).add hw
  have hle := le_of_tendsto_of_tendsto' hlim (hB.comp hk.tendsto_atTop)
    (fun j => (he (k j)).2.2 t ht)
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgl
    (Real.sqrt_nonneg _))) hwl).trans hle

/-! ## Identification of spatial weak derivatives

The definition of `weakDerivPipe` uses a default value outside its domain.
For these limits, the spatial gradient in the estimate really is a weak
gradient almost everywhere. We verify this independently of the estimate.
-/

/-- A bounded sequence in a Hilbert space has a weak cluster point. Only
pairings already known to converge are needed to identify derivatives. -/
private lemma appendix_limit_pairings {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {X : ℕ → E} {b : ℝ}
    (hb : ∀ᶠ n in atTop, ‖X n‖ ≤ b) :
    ∃ d : E, ∀ y : E, ∀ c : ℂ,
      Tendsto (fun n => inner ℂ y (X n)) atTop (𝓝 c) → inner ℂ y d = c := by
  let D (n : ℕ) : WeakDual ℂ E := StrongDual.toWeakDual (InnerProductSpace.toDual ℂ E (X n))
  have hm : ∀ᶠ n in atTop, D n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ E) b := by
    filter_upwards [hb] with n hn
    change InnerProductSpace.toDual ℂ E (X n) ∈ Metric.closedBall (0 : StrongDual ℂ E) b
    rwa [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  obtain ⟨d, _, hd⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) b).exists_mapClusterPt_of_frequently
    (f := D) hm.frequently
  refine ⟨(InnerProductSpace.toDual ℂ E).symm d.toStrongDual, fun y c hy => ?_⟩
  have hi (x z : E) : star (inner ℂ x z) = inner ℂ z x := inner_conj_symm z x
  have he : Tendsto (fun f : WeakDual ℂ E => star (f y)) (map D atTop) (𝓝 c) := by
    rw [tendsto_map'_iff]
    change Tendsto (fun n => star (inner ℂ (X n) y)) atTop (𝓝 c)
    simpa only [hi] using hy
  have : NeBot (𝓝 d ⊓ map D atTop) := hd
  rw [← hi, InnerProductSpace.toDual_symm_apply]
  exact tendsto_nhds_unique (((WeakDual.eval_continuous y).tendsto d).star.mono_left inf_le_left)
    (he.mono_left inf_le_right)

private lemma appendix_limit_h1 {u : ℕ → PipeVelocity Lz} {v : PipeVelocity Lz} {a : ℝ}
    (hu : ∀ n, InH1Pipe Lz (u n)) (hv : Tendsto u atTop (𝓝 v))
    (hg : Tendsto (fun n => normGradL2Pipe Lz (u n)) atTop (𝓝 a)) :
    InH1Pipe Lz v := by
  refine ⟨Lp.memLp _, fun i => ?_⟩
  let X (n : ℕ) : PipeVelocity Lz := ((hu n).weak i).2.1.toLp _
  have hx (n : ℕ) : ∀ᵐ x ∂pipeMeasure Lz, X n x = weakDerivPipe Lz i (u n) x :=
    MemLp.coeFn_toLp _
  have hb : ∀ᶠ n in atTop, ‖X n‖ ≤ a + 1 := by
    filter_upwards [hg.eventually (gt_mem_nhds (show a < a + 1 by linarith))] with n hn
    rw [pipe_norm_ae (hx n)]
    refine le_trans ?_ (show normGradL2Pipe Lz (u n) < a + 1 from hn).le
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j => normL2Pipe Lz (weakDerivPipe Lz j (u n)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  obtain ⟨d, hd⟩ := appendix_limit_pairings hb
  refine ⟨d, Lp.memLp _, Lp.memLp _, fun φ hφ => ?_⟩
  let q : {f : Space3 → ℝ // Continuous f} := ⟨φ, hφ.1.1.continuous⟩
  let p : {f : Space3 → ℝ // Continuous f} := ⟨partial3 i φ, test_partial_continuous hφ.1.1 i⟩
  ext c
  have he (n : ℕ) : inner ℂ (testVec Lz p c) (u n) = -inner ℂ (testVec Lz q c) (X n) := by
    have hw : HasWeakDerivPipe Lz i (u n) (X n) :=
      weak_congr ((hu n).weak i) (ae_of_all _ fun _ => rfl) ((hx n).mono fun _ h => h.symm)
    rw [test_pair, test_pair]
    exact congrArg (fun z : Space3C => z c) (hw.2.2 φ hφ)
  have hlim : Tendsto (fun n => inner ℂ (testVec Lz q c) (X n)) atTop
      (𝓝 (-inner ℂ (testVec Lz p c) v)) := by
    refine (Filter.Tendsto.neg (tendsto_const_nhds.inner hv)).congr' (Eventually.of_forall fun n => ?_)
    simp only [he, neg_neg]
  have hid := hd _ _ hlim
  rw [test_pair, test_pair] at hid
  exact (neg_eq_iff_eq_neg.mp hid.symm)

/-- At almost every positive time the limit has all three spatial weak derivatives in L². -/
theorem AppendixViscousLimit.inH1_ae {V : ℝ → PipeVelocity Lz} {H : TimeL2 (PipeVelocity Lz)}
    (h : AppendixViscousLimit Lz ν V H) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), InH1Pipe Lz (V t) := by
  obtain ⟨_, T, Vn, U, Hn, ho, hv, _, hd⟩ := h
  have hreg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ n, InH1Pipe Lz (Vn n t) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (ho n).2.1.2.2.2] with t ht hu
    rw [(hu.2 ht).1]
    exact (hu.2 ht).2.1.1.1
  filter_upwards [hreg, hd, ae_restrict_mem measurableSet_Ioi] with t hu hg ht
  exact appendix_limit_h1 hu (hv t (show 0 < t from ht).le) hg

/-! ## The mean-free state space and support of the source -/

/-- The limit stays in the solenoidal, mean-free state space, including at zero. -/
theorem AppendixViscousLimit.state {V : ℝ → PipeVelocity Lz} {H : TimeL2 (PipeVelocity Lz)}
    (h : AppendixViscousLimit Lz ν V H) (hL : 0 < Lz) (t : ℝ) (ht : 0 ≤ t) :
    InHPipeC Lz (V t) := by
  obtain ⟨hc, T, Vn, U, Hn, ho, hv, _⟩ := h
  have hpos (s : ℝ) (hs : 0 < s) : V s ∈ stateSpace Lz := by
    refine (stateSpace_closed Lz).mem_of_tendsto (hv s hs.le) (Eventually.of_forall fun n => ?_)
    have he := (ho n).2.1
    exact orbit_state hL he.1 (U := U n)
      (he.2.2.2.mono fun _ h' hp => ⟨(h'.2 hp).1, (h'.2 hp).2.2.1⟩) s hs
  apply (state_iff hL (ae_of_all _ fun _ => rfl)).mp
  rcases ht.eq_or_lt with rfl | ht
  · have h0 : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 (V 0)) := (hc 0 le_rfl).mono Ioi_subset_Ici_self
    exact (stateSpace_closed Lz).mem_of_tendsto h0
      (by filter_upwards [self_mem_nhdsWithin] with s hs using hpos s hs)
  · exact hpos t ht

/-- The limit source is the zero extension of a mean-free L² source. -/
theorem AppendixViscousLimit.force {V : ℝ → PipeVelocity Lz} {H : TimeL2 (PipeVelocity Lz)}
    (h : AppendixViscousLimit Lz ν V H) (hL : 0 < Lz) :
    ∀ᵐ t : ℝ, (t ≤ 0 → H t = 0) ∧ ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H t) x = 0 := by
  obtain ⟨_, T, Vn, U, Hn, ho, _, hf, _⟩ := h
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  filter_upwards [hk, ae_all_iff.mpr (fun n => (ho n).2.1.2.2.2)] with t ht he
  have hz (hs : t ≤ 0) : H t = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      ((he (k n)).1 hs).2.symm))
  refine ⟨hz, (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp ?_⟩
  rcases le_or_gt t 0 with hs | hs
  · rw [hz hs]
    exact (meanFree Lz).zero_mem
  · refine (meanFree_closed Lz).mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
    exact (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mpr (((he (k n)).2 hs).2.2.2.1)

/-- Every orbit covered by the smooth truncated estimate belongs to this class. -/
theorem AppendixViscousLimit.of_truncated {V : ℝ → PipeVelocity Lz}
    {U H : TimeL2 (PipeVelocity Lz)} {T : ℝ} (hT : 0 < T)
    (ho : ForcedOrbit Lz ν (c0Const * ν) T V U H) (hs : TruncatedSource Lz T H)
    (hg : ∀ R > (0 : ℝ), IntegrableOn (fun t => normGradL2Pipe Lz (U t) ^ 2) (Ioc 0 R)) :
    AppendixViscousLimit Lz ν V H :=
  ⟨ho.1, fun _ => T, fun _ => V, fun _ => U, fun _ => H, fun _ => ⟨hT, ho, hs, hg⟩,
    fun _ _ => tendsto_const_nhds, tendsto_const_nhds, ae_of_all _ fun _ => tendsto_const_nhds⟩

end PipePoiseuille
