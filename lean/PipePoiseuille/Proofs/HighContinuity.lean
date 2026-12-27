-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LowProductsBuild

/-!
# Continuity of the weighted fluctuation

Grouping the second derivatives by their inner derivative expresses the H²
norm in terms of the L² norm and three H¹ norms. This also works at time
zero, where only weak derivatives are available.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology

private lemma high_nonZero_H1 {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH1Pipe Lz f) : InH1Pipe Lz (nonZeroAxialR Lz f) :=
  ⟨(nonZeroAxialR_memLp_and_norm_le hL hf.1).1,
    fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hf i⟩⟩

private lemma high_sub_H1 {Lz : ℝ} {f g : Space3 → Space3}
    (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) : InH1Pipe Lz (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, fun i => ⟨_, real_weak_sub (real_weak hf i) (real_weak hg i)⟩⟩

-- Apply the reverse triangle inequality to the pair of L² and gradient norms.
private lemma high_normH1_sub_le {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
    |normH1Pipe Lz f - normH1Pipe Lz g| ≤ normH1Pipe Lz (fun x => f x - g x) := by
  let v (u : Space3 → Space3) := mkSpace2 (normL2Pipe Lz u) (normGradL2Pipe Lz u)
  have hv (u : Space3 → Space3) : ‖v u‖ = normH1Pipe Lz u := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  rw [← hv f, ← hv g]
  refine (abs_norm_sub_norm_le (v f) (v g)).trans ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · exact pow_le_pow_left₀ (abs_nonneg _) (normL2Pipe_sub_le hf.1 hg.1) 2
  · exact pow_le_pow_left₀ (abs_nonneg _) (normGradL2Pipe_sub_le hL hf hg) 2

/-- Recover the pipe H¹ norm from the weighted fluctuation and the two disk modes. -/
lemma high_H1_decomp {Lz μ t : ℝ} {f : Space3 → Space3} (hL : 0 < Lz)
    (hf : InH1Pipe Lz f) (hm : 0 ≤ μ) (ht : 0 ≤ t) :
    normH1Pipe Lz f ≤ normH1Pipe Lz (fluctuation Lz μ t f) +
      Real.sqrt Lz * (normH1Disk (zeroModeHoriz Lz f) + normH1Disk (zeroModeAxial Lz f)) := by
  have hmean : InH1Pipe Lz (axialMeanR Lz f) :=
    ⟨(axialMeanR_memLp_and_norm_le hL hf.1).1, fun i => ⟨_, axialMeanR_hasWeakDerivPipe hL hf i⟩⟩
  have htri : normH1Pipe Lz f ≤ normH1Pipe Lz (nonZeroAxialR Lz f) +
      normH1Pipe Lz (axialMeanR Lz f) :=
    sub_le_iff_le_add.mp ((le_abs_self _).trans (high_normH1_sub_le hL hf hmean))
  refine htri.trans (add_le_add ?_ (zeroMode_H1_identities hL hf).2.2.2.1)
  unfold fluctuation
  rw [normH1Pipe_smul hL _ (high_nonZero_H1 hL hf), abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_left (normH1Pipe_nonneg _ _) (Real.one_le_exp (mul_nonneg hm ht))

private lemma high_normH2_eq (Lz : ℝ) (f : Space3 → Space3) :
    normH2Pipe Lz f = Real.sqrt (normL2Pipe Lz f ^ 2 +
      ∑ i : Fin 3, normH1Pipe Lz (weakDerivPipe Lz i f) ^ 2) := by
  have hsq (g : Space3 → Space3) : normH1Pipe Lz g ^ 2 = normL2Pipe Lz g ^ 2 +
      ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i g) ^ 2 := by
    unfold normH1Pipe normGradL2Pipe
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  unfold normH2Pipe normHessL2Pipe
  simp_rw [hsq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_add_distrib, add_assoc, Finset.sum_comm]

private lemma high_projected_deriv_sub_le {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : InH2Pipe Lz f) (hg : InH2Pipe Lz g) (i : Fin 3) :
    |normH1Pipe Lz (nonZeroAxialR Lz (weakDerivPipe Lz i f)) -
      normH1Pipe Lz (nonZeroAxialR Lz (weakDerivPipe Lz i g))| ≤
      normH2Pipe Lz (fun x => f x - g x) := by
  have hdiff := high_sub_H1 (hf.2 i) (hg.2 i)
  refine (high_normH1_sub_le hL (high_nonZero_H1 hL (hf.2 i))
    (high_nonZero_H1 hL (hg.2 i))).trans ?_
  rw [← normH1Pipe_congr_ae hL (high_nonZero_H1 hL hdiff)
    (nonZeroAxialR_sub hL (hf.2 i).1 (hg.2 i).1)]
  refine (nonZeroAxialR_normH1_le hL hdiff).trans ?_
  have hd := real_weakDerivPipe_eq_ae hL (real_weak_sub (real_weak hf.1 i) (real_weak hg.1 i))
  rw [normH1Pipe_congr_ae hL hdiff hd.symm, high_normH2_eq]
  apply Real.le_sqrt_of_sq_le
  exact (Finset.single_le_sum (f := fun j =>
      normH1Pipe Lz (weakDerivPipe Lz j (fun x => f x - g x)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))

private lemma high_smul_deriv_norm {Lz c : ℝ} (hL : 0 < Lz) (hc : 0 < c)
    {i : Fin 3} {f g : Space3 → Space3} (hd : HasWeakDerivPipe Lz i f g) (hg : InH1Pipe Lz g) :
    normH1Pipe Lz (weakDerivPipe Lz i (fun x => c • f x)) = c * normH1Pipe Lz g := by
  have hw : InH1Pipe Lz (fun x => c • g x) :=
    ⟨hg.1.const_smul c, fun j => ⟨_, hasWeakDerivPipe_smul c (real_weak hg j)⟩⟩
  have he := real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_smul c hd)
  exact (normH1Pipe_congr_ae hL hw he.symm).symm.trans
    ((normH1Pipe_smul hL c hg).trans (congrArg (· * normH1Pipe Lz g) (abs_of_pos hc)))

private lemma high_fluctuation_deriv_norm {Lz μ t : ℝ} (hL : 0 < Lz)
    {f : Space3 → Space3} (hf : InH2Pipe Lz f) (i : Fin 3) :
    normH1Pipe Lz (weakDerivPipe Lz i (fluctuation Lz μ t f)) =
      Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (weakDerivPipe Lz i f)) :=
  high_smul_deriv_norm hL (Real.exp_pos (μ * t)) (nonZeroAxialR_hasWeakDerivPipe hL hf.1 i)
    (high_nonZero_H1 hL (hf.2 i))

/-- H² continuity of the weighted fluctuation norm up to the initial time. -/
theorem high_H2_continuous {Lz μ ν Tmax : ℝ} {u : RealFlow} {u₀ : Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ →
        normH2Pipe Lz (fun x => u t x - u t0 x) < ε) :
    ContinuousOn (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) (Ico 0 Tmax) := by
  have hval : ContinuousOn (fun t => normL2Pipe Lz (fluctuation Lz μ t (u t))) (Ico 0 Tmax) := by
    intro t ht
    obtain ⟨T, htT, hT⟩ := exists_between ht.2
    refine (fluctuation_normL2_continuousOn (μ := μ) hL hs hT t
      ⟨ht.1, htT.le⟩).mono_of_mem_nhdsWithin ?_
    have hmem : Iio T ∈ 𝓝 t := isOpen_Iio.mem_nhds htT
    exact mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hmem))
      fun _ ⟨hs₁, hs₂⟩ => ⟨hs₁.1, hs₂.le⟩
  have hderiv (i : Fin 3) : ContinuousOn
      (fun t => normH1Pipe Lz (weakDerivPipe Lz i (fluctuation Lz μ t (u t)))) (Ico 0 Tmax) := by
    refine ContinuousOn.congr ?_ (fun t ht => high_fluctuation_deriv_norm
      (μ := μ) (t := t) hL (hH2_all t ht.1 ht.2) i)
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    rw [Metric.continuousOn_iff]
    intro t0 ht0 ε hε
    obtain ⟨δ, hδ, hcont⟩ := hH2_cont t0 ht0.1 ht0.2 ε hε
    refine ⟨δ, hδ, fun t ht hdt => ?_⟩
    rw [Real.dist_eq] at hdt ⊢
    exact (high_projected_deriv_sub_le hL (hH2_all t ht.1 ht.2)
      (hH2_all t0 ht0.1 ht0.2) i).trans_lt (hcont t ht.1 ht.2 hdt)
  simp_rw [high_normH2_eq]
  exact ((hval.pow 2).add (continuousOn_finsetSum _ fun i _ => (hderiv i).pow 2)).sqrt

end PipePoiseuille
