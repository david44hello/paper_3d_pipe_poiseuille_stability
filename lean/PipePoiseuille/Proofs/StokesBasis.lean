-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PipePoiseuille.Proofs.StateSpace
public import PipePoiseuille.Proofs.ModeStokes
public import PipePoiseuille.Proofs.StokesSpectral
public import PipePoiseuille.Proofs.JetSpace
public import PipePoiseuille.Proofs.ModeBounds

/-!
# Joint eigenbasis of the Stokes operator and axial derivative on `H = P_{≠} L²_σ`

Constructs the compact self-adjoint injective Stokes inverse `S = (2 + A_S)⁻¹`
on `stateSpace Lz` from `LinearInputs.stokes_at_two`, `pipe_rellich`, and
`LinearInputs.stokes_spectrum`. Because `S` commutes with every cylindrical mode
projection `vecAvg Lz n k` (`k ≠ 0`), diagonalizing `S` inside each modal
subspace produces a countable orthonormal Hilbert basis of `stateSpace Lz`
consisting of simultaneous eigenfunctions of `A_S` and `∂_z`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ENNReal InnerProductSpace ContDiff

section CompactSpectral

/-- A compact self-adjoint operator on a complex Hilbert space has a countable
orthonormal family of eigenvectors with nonzero eigenvalues whose orthogonal
complement lies in the kernel. -/
theorem compact_selfAdjoint_nonzero_eigenvectors {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hC : IsCompactOperator T) (hS : T.toLinearMap.IsSymmetric) :
    ∃ (ι : Type) (_ : Countable ι) (v : ι → E) (μ : ι → ℂ),
      Orthonormal ℂ v ∧ (∀ i, μ i ≠ 0 ∧ T (v i) = μ i • v i) ∧
      ∀ X : E, (∀ i, inner ℂ (v i) X = 0) → T X = 0 := by
  let Ev := { lam : ℂ // lam ≠ 0 ∧ Module.End.HasEigenvalue T.toLinearMap lam }
  have hCount_ev : Countable Ev := by
    have hfin (n : ℕ) :
        { lam : ℂ | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖lam‖ ∧ Module.End.HasEigenvalue T.toLinearMap lam }.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      let emb := hinf.natEmbedding
      have hvec (k : ℕ) : ∃ v : E, ‖v‖ = 1 ∧ T v = (emb k).1 • v := by
        have hev := (emb k).2.2
        rw [Module.End.hasEigenvalue_iff] at hev
        obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hev
        refine ⟨(‖w‖ : ℂ)⁻¹ • w, ?_, ?_⟩
        · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
        · have hTw : T w = (emb k).1 • w := Module.End.mem_eigenspace_iff.mp hw_mem
          rw [map_smul, hTw, smul_comm]
      choose v hv_norm hv_eq using hvec
      have hv_ball (k : ℕ) : v k ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hv_norm k]
      obtain ⟨K, hK_comp, hK_sub⟩ :=
        (isCompactOperator_iff_exists_mem_nhds_image_subset_compact T).mp hC
      -- Use compactness of closure (T '' closedBall 0 1) via IsCompactOperator.isCompact_closure_image_closedBall
      have hK' : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) :=
        hC.isCompact_closure_image_closedBall 1
      obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ :=
        hK'.tendsto_subseq (fun k => subset_closure ⟨v k, hv_ball k, rfl⟩)
      have hcauchy := hφ_tend.cauchySeq
      rw [Metric.cauchySeq_iff] at hcauchy
      obtain ⟨N, hN⟩ := hcauchy (1 / ((n : ℝ) + 1)) (by positivity)
      have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
      have hne_idx : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
      have hne_lam : (emb (φ N)).1 ≠ (emb (φ (N + 1))).1 :=
        fun h => hne_idx (emb.injective (Subtype.ext h))
      have horth : inner ℂ (v (φ N)) (v (φ (N + 1))) = 0 := by
        have h1 : v (φ N) ∈ Module.End.eigenspace T.toLinearMap (emb (φ N)).1 :=
          Module.End.mem_eigenspace_iff.mpr (hv_eq (φ N))
        have h2 : v (φ (N + 1)) ∈ Module.End.eigenspace T.toLinearMap (emb (φ (N + 1))).1 :=
          Module.End.mem_eigenspace_iff.mpr (hv_eq (φ (N + 1)))
        exact hS.orthogonalFamily_eigenspaces hne_lam ⟨v (φ N), h1⟩ ⟨v (φ (N + 1)), h2⟩
      have hT_orth : inner ℂ (T (v (φ N))) (T (v (φ (N + 1)))) = 0 := by
        rw [hv_eq, hv_eq, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      have hsq : ‖T (v (φ N)) - T (v (φ (N + 1)))‖ ^ 2 =
          ‖(emb (φ N)).1‖ ^ 2 + ‖(emb (φ (N + 1))).1‖ ^ 2 := by
        have hT_orth' : inner ℂ (T (v (φ (N + 1)))) (T (v (φ N))) = 0 := by
          rw [← inner_conj_symm, hT_orth, map_zero]
        have h1 : inner ℂ (T (v (φ N)) - T (v (φ (N + 1)))) (T (v (φ N)) - T (v (φ (N + 1)))) =
            ((‖(emb (φ N)).1‖ ^ 2 + ‖(emb (φ (N + 1))).1‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, hT_orth, hT_orth',
            inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
            hv_eq, hv_eq, norm_smul, norm_smul, hv_norm, hv_norm, mul_one, mul_one]
          simp only [RCLike.ofReal_eq_complex_ofReal]
          push_cast; ring
        have h2 : ((‖T (v (φ N)) - T (v (φ (N + 1)))‖ ^ 2 : ℝ) : ℂ) =
            ((‖(emb (φ N)).1‖ ^ 2 + ‖(emb (φ (N + 1))).1‖ ^ 2 : ℝ) : ℂ) := by
          rw [← h1, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; rfl
        exact_mod_cast h2
      have hge1 : 1 / ((n : ℝ) + 1) ≤ ‖(emb (φ N)).1‖ := (emb (φ N)).2.1
      have hge2 : 1 / ((n : ℝ) + 1) ≤ ‖(emb (φ (N + 1))).1‖ := (emb (φ (N + 1))).2.1
      have hdist_ge : 1 / ((n : ℝ) + 1) ≤ dist (T (v (φ N))) (T (v (φ (N + 1)))) := by
        rw [dist_eq_norm]
        have h1 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ ‖T (v (φ N)) - T (v (φ (N + 1)))‖ ^ 2 := by
          rw [hsq]
          nlinarith [pow_le_pow_left₀ (by positivity) hge1 2, pow_le_pow_left₀ (by positivity) hge2 2,
            sq_nonneg (1 / ((n : ℝ) + 1))]
        exact (Real.le_sqrt_of_sq_le h1).trans_eq (Real.sqrt_sq (norm_nonneg _))
      exact not_lt_of_ge hdist_ge hdist
    have hunion : { lam : ℂ | lam ≠ 0 ∧ Module.End.HasEigenvalue T.toLinearMap lam } =
        ⋃ n : ℕ, { lam : ℂ | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖lam‖ ∧ Module.End.HasEigenvalue T.toLinearMap lam } := by
      ext lam
      simp only [Set.mem_iUnion, Set.mem_ofPred]
      constructor
      · rintro ⟨hne, hev⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
        exact ⟨n, hn.le, hev⟩
      · rintro ⟨n, hle, hev⟩
        exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hle), hev⟩
    have hct : { lam : ℂ | lam ≠ 0 ∧ Module.End.HasEigenvalue T.toLinearMap lam }.Countable := by
      rw [hunion]
      exact Set.countable_iUnion fun n => (hfin n).countable
    exact hct.to_subtype
  have hFD (lam : Ev) : FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap lam.1) :=
    T.finite_dimensional_eigenspace hC lam.1 lam.2.1
  let d_dim (lam : Ev) : ℕ := Module.finrank ℂ (Module.End.eigenspace T.toLinearMap lam.1)
  let b_lam (lam : Ev) : OrthonormalBasis (Fin (d_dim lam)) ℂ (Module.End.eigenspace T.toLinearMap lam.1) :=
    @stdOrthonormalBasis ℂ _ _ _ _ (hFD lam)
  let ι := Σ lam : Ev, Fin (d_dim lam)
  have hCount_ι : Countable ι := inferInstance
  let v : ι → E := fun i => (b_lam i.1 i.2 : E)
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h1 : i.1 = j.1
    · rcases i with ⟨l1, k1⟩
      rcases j with ⟨l2, k2⟩
      dsimp only at h1
      subst h1
      change inner ℂ ((b_lam l1 k1 : Module.End.eigenspace T.toLinearMap l1.1) : E)
        ((b_lam l1 k2 : Module.End.eigenspace T.toLinearMap l1.1) : E) = _
      have h0 := (orthonormal_iff_ite.mp (b_lam l1).orthonormal) k1 k2
      have heq_mk : (⟨l1, k1⟩ : ι) = ⟨l1, k2⟩ ↔ k1 = k2 := by simp
      exact h0.trans (by simp [heq_mk])
    · have hne : i ≠ j := fun h => h1 (congrArg Sigma.fst h)
      rw [ite_eq_right hne]
      have hne_val : i.1.1 ≠ j.1.1 := fun h => h1 (Subtype.ext h)
      exact hS.orthogonalFamily_eigenspaces hne_val (b_lam i.1 i.2) (b_lam j.1 j.2)
  refine ⟨ι, hCount_ι, v, fun i => i.1.1, hv_orth, fun i => ⟨i.1.2.1, ?_⟩, ?_⟩
  · exact Module.End.mem_eigenspace_iff.mp (b_lam i.1 i.2).2
  · intro X hX
    have hTX_mem : T X ∈ (⨆ lam : ℂ, Module.End.eigenspace T.toLinearMap lam)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hle : (⨆ lam : ℂ, Module.End.eigenspace T.toLinearMap lam) ≤
          (ℂ ∙ T X)ᗮ := by
        refine iSup_le fun lam => ?_
        intro z hz
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        have hTz : T z = lam • z := Module.End.mem_eigenspace_iff.mp hz
        have hsym : inner ℂ z (T X) = inner ℂ (T z) X := (hS z X).symm
        rw [hsym, hTz, inner_smul_left]
        by_cases hlam0 : lam = 0
        · rw [hlam0, map_zero, zero_mul]
        · by_cases hev : Module.End.HasEigenvalue T.toLinearMap lam
          · let e : Ev := ⟨lam, hlam0, hev⟩
            have hrep := (b_lam e).sum_repr ⟨z, hz⟩
            have hval : z = ∑ k : Fin (d_dim e), ((b_lam e).repr ⟨z, hz⟩ k) • v ⟨e, k⟩ := by
              have := congrArg Subtype.val hrep.symm
              simpa [v] using this
            rw [hval, sum_inner]
            have hz0 : ∑ k : Fin (d_dim e), inner ℂ (((b_lam e).repr ⟨z, hz⟩ k) • v ⟨e, k⟩) X = 0 :=
              Finset.sum_eq_zero fun k _ => by rw [inner_smul_left, hX ⟨e, k⟩, mul_zero]
            rw [hz0, mul_zero]
          · rw [Module.End.hasEigenvalue_iff, not_ne_iff] at hev
            rw [hev] at hz
            rw [Submodule.mem_bot] at hz
            rw [hz, inner_zero_left, mul_zero]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hy))
    rw [T.orthogonalComplement_iSup_eigenspaces_eq_bot hC hS, Submodule.mem_bot] at hTX_mem
    exact hTX_mem

end CompactSpectral

section StokesOperator

variable {Lz : ℝ}

/-- Complex Green identity for the weak Laplacian on `InDomainLnu Lz`. -/
lemma weak_lap_inner_complex (hL : 0 < Lz) {u v : Space3 → Space3C}
    (hu : InDomainLnu Lz u) (hv : InDomainLnu Lz v) :
    (∫ x, inner ℂ (u x) (-(weakLapPipe Lz v x)) ∂pipeMeasure Lz) =
      ∑ i : Fin 3, ∫ x, inner ℂ (weakDerivPipe Lz i u x) (weakDerivPipe Lz i v x) ∂pipeMeasure Lz := by
  have hre_pair (a b : Space3 → Space3C) (ha : InDomainLnu Lz a) (hb : InDomainLnu Lz b) (i : Fin 3) :
      (∫ x, inner ℝ (a x) (weakDerivPipe Lz i (weakDerivPipe Lz i b) x) ∂pipeMeasure Lz) +
      (∫ x, inner ℝ (weakDerivPipe Lz i a x) (weakDerivPipe Lz i b x) ∂pipeMeasure Lz) = 0 :=
    weak_pair hL (innerSL ℝ) ha.2.1 ((hb.1.2 i).weak i)
  have hcomp (i : Fin 3) :
      (∫ x, inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x)) ∂pipeMeasure Lz) =
        ∫ x, inner ℂ (weakDerivPipe Lz i u x) (weakDerivPipe Lz i v x) ∂pipeMeasure Lz := by
    have h1 : Integrable (fun x => inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x))) (pipeMeasure Lz) :=
      pipe_inner_integrable hu.1.1.1 ((hv.1.2 i).weak i).2.1.neg
    have h2 : Integrable (fun x => inner ℂ (weakDerivPipe Lz i u x) (weakDerivPipe Lz i v x)) (pipeMeasure Lz) :=
      pipe_inner_integrable (hu.1.1.weak i).2.1 (hv.1.1.weak i).2.1
    apply Complex.ext
    · change RCLike.re (∫ x, inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x)) ∂pipeMeasure Lz) =
        RCLike.re (∫ x, inner ℂ (weakDerivPipe Lz i u x) (weakDerivPipe Lz i v x) ∂pipeMeasure Lz)
      rw [← integral_re h1, ← integral_re h2]
      have hre1 : (∫ x, RCLike.re (inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x))) ∂pipeMeasure Lz) =
          -(∫ x, inner ℝ (u x) (weakDerivPipe Lz i (weakDerivPipe Lz i v) x) ∂pipeMeasure Lz) := by
        rw [← integral_neg]
        apply integral_congr_ae; filter_upwards with x
        change (inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x))).re = _
        rw [inner_neg_right, Complex.neg_re]; rfl
      have hre2 : (∫ x, RCLike.re (inner ℂ (weakDerivPipe Lz i u x) (weakDerivPipe Lz i v x)) ∂pipeMeasure Lz) =
          ∫ x, inner ℝ (weakDerivPipe Lz i u x) (weakDerivPipe Lz i v x) ∂pipeMeasure Lz := rfl
      rw [hre1, hre2]
      linarith [hre_pair u v hu hv i]
    · change RCLike.im (∫ x, inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x)) ∂pipeMeasure Lz) =
        RCLike.im (∫ x, inner ℂ (weakDerivPipe Lz i u x) (weakDerivPipe Lz i v x) ∂pipeMeasure Lz)
      rw [← integral_im h1, ← integral_im h2]
      have huI : InDomainLnu Lz (Complex.I • u) := by
        simpa only [zero_smul, add_zero] using hu.mix hL hu Complex.I 0
      have hwdI : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (Complex.I • u) x =
          Complex.I • weakDerivPipe Lz i u x := by
        have hmix := weak_mix hL hu.1.1 hu.1.1 Complex.I 0 i
        filter_upwards [hmix] with x hx
        simpa only [zero_smul, add_zero] using hx
      have him_eq (a b : Space3C) : (inner ℂ a b).im = inner ℝ (Complex.I • a) b := by
        have h0 : inner ℝ (Complex.I • a) b = (inner ℂ (Complex.I • a) b).re := rfl
        rw [h0, inner_smul_left]
        simp
      have him1 : (∫ x, RCLike.im (inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x))) ∂pipeMeasure Lz) =
          -(∫ x, inner ℝ ((Complex.I • u) x) (weakDerivPipe Lz i (weakDerivPipe Lz i v) x) ∂pipeMeasure Lz) := by
        rw [← integral_neg]
        apply integral_congr_ae; filter_upwards with x
        change (inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x))).im = _
        rw [inner_neg_right, Complex.neg_im, him_eq]; rfl
      have him2 : (∫ x, RCLike.im (inner ℂ (weakDerivPipe Lz i u x) (weakDerivPipe Lz i v x)) ∂pipeMeasure Lz) =
          ∫ x, inner ℝ (weakDerivPipe Lz i (Complex.I • u) x) (weakDerivPipe Lz i v x) ∂pipeMeasure Lz := by
        apply integral_congr_ae; filter_upwards [hwdI] with x hx
        change (inner ℂ (weakDerivPipe Lz i u x) (weakDerivPipe Lz i v x)).im = _
        rw [hx, him_eq]
      rw [him1, him2]
      linarith [hre_pair (Complex.I • u) v huI hv i]
  have hint (i : Fin 3) : Integrable (fun x => inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x)))
      (pipeMeasure Lz) := pipe_inner_integrable hu.1.1.1 ((hv.1.2 i).weak i).2.1.neg
  have hsum : (fun x => inner ℂ (u x) (-(weakLapPipe Lz v x))) =
      fun x => ∑ i : Fin 3, inner ℂ (u x) (-(weakDerivPipe Lz i (weakDerivPipe Lz i v) x)) := by
    funext x; unfold weakLapPipe; rw [← Finset.sum_neg_distrib, inner_sum]
  rw [hsum, integral_finsetSum _ fun i _ => hint i]
  exact Finset.sum_congr rfl fun i _ => hcomp i

/-- Complex pressure orthogonality on `InH10SigmaPipeC Lz`. -/
lemma weak_pressure_complex (hL : 0 < Lz) {u : Space3 → Space3C} {p : Space3 → ℂ}
    (hu : InH10SigmaPipeC Lz u) (hp : InH1Pipe Lz p) :
    (∫ x, inner ℂ (u x) (weakGradPipeC Lz p x) ∂pipeMeasure Lz) = 0 := by
  have hi : Integrable (fun x => inner ℂ (u x) (weakGradPipeC Lz p x)) (pipeMeasure Lz) :=
    pipe_inner_integrable hu.1.1.1 (gradient_mem hp)
  apply Complex.ext
  · change RCLike.re (∫ x, inner ℂ (u x) (weakGradPipeC Lz p x) ∂pipeMeasure Lz) = 0
    rw [← integral_re hi]
    exact (weak_pressure hL hu hp).2
  · change RCLike.im (∫ x, inner ℂ (u x) (weakGradPipeC Lz p x) ∂pipeMeasure Lz) = 0
    rw [← integral_im hi]
    have huI : InH10SigmaPipeC Lz (Complex.I • u) := by
      refine ⟨?_, ?_⟩
      · refine ⟨hu.1.1.mix hu.1.1 Complex.I 0 |>.congr (ae_of_all _ fun _ => by simp), fun ε hε => ?_⟩
        obtain ⟨φ, hφ, hcl⟩ := hu.1.2 (ε / 2) (half_pos hε)
        refine ⟨Complex.I • φ, ?_, ?_⟩
        · obtain ⟨⟨hc, hper⟩, r0, hr0, hvan⟩ := hφ
          exact ⟨⟨hc.const_smul Complex.I, fun x => by simp [hper x]⟩, r0, hr0, fun x hx => by simp [hvan x hx]⟩
        · have hsub : (fun x => (Complex.I • u) x - (Complex.I • φ) x) = Complex.I • (u - φ) := by
            funext x; simp [smul_sub]
          have h1 : normH1Pipe Lz (Complex.I • (u - φ)) ≤ 2 * (‖Complex.I‖ * normH1Pipe Lz (u - φ)) := by
            simpa only [zero_smul, add_zero, norm_zero, zero_mul] using
              H1_mix_bound hL (hu.1.1.sub (hφ.1.h1 hL)) (hu.1.1.sub (hφ.1.h1 hL)) Complex.I 0
          rw [hsub]
          calc normH1Pipe Lz (Complex.I • (u - φ)) ≤ 2 * (‖Complex.I‖ * normH1Pipe Lz (u - φ)) := h1
            _ = 2 * normH1Pipe Lz (u - φ) := by simp
            _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hcl two_pos
            _ = ε := by ring
      · refine ⟨hu.2.1.const_smul Complex.I, fun ψ hψ => ?_⟩
        have h0 : (fun x => inner ℂ ((Complex.I • u) x) (grad3C ψ x)) =
            fun x => star Complex.I * inner ℂ (u x) (grad3C ψ x) := by
          funext x; rw [Pi.smul_apply, inner_smul_left]; rfl
        rw [h0, integral_const_mul, hu.2.2 ψ hψ, mul_zero]
    have him : (∫ x, RCLike.im (inner ℂ (u x) (weakGradPipeC Lz p x)) ∂pipeMeasure Lz) =
        ∫ x, inner ℝ ((Complex.I • u) x) (weakGradPipeC Lz p x) ∂pipeMeasure Lz := by
      apply integral_congr_ae; filter_upwards with x
      change (inner ℂ (u x) (weakGradPipeC Lz p x)).im = _
      have h0 : inner ℝ ((Complex.I • u) x) (weakGradPipeC Lz p x) =
          (inner ℂ (Complex.I • u x) (weakGradPipeC Lz p x)).re := rfl
      rw [h0, inner_smul_left]; simp
    rw [him]
    exact (weak_pressure hL huI hp).2

/-- Lift a complex `InH2Pipe` field to `H2Data Lz`. -/
def h2JetOf (Lz : ℝ) {u : Space3 → Space3C} (hu : InH2Pipe Lz u) : H2Data Lz :=
  WithLp.toLp 2 fun k => match k with
    | none => hu.1.1.toLp u
    | some (i, none) => (hu.1.weak i).2.1.toLp (weakDerivPipe Lz i u)
    | some (i, some j) => ((hu.2 j).weak i).2.1.toLp (weakDerivPipe Lz i (weakDerivPipe Lz j u))

lemma h2JetOf_ae (Lz : ℝ) {u : Space3 → Space3C} (hu : InH2Pipe Lz u) (k : JetIndex) :
    ∀ᵐ x ∂pipeMeasure Lz, h2JetOf Lz hu k x = weakJet Lz u k x := by
  rcases k with _ | ⟨i, _ | j⟩
  · exact hu.1.1.coeFn_toLp
  · exact (hu.1.weak i).2.1.coeFn_toLp
  · exact ((hu.2 j).weak i).2.1.coeFn_toLp

lemma h2JetOf_jetData (hL : 0 < Lz) {u : Space3 → Space3C} (hu : InH2Pipe Lz u) :
    JetData Lz (h2JetOf Lz hu) := by
  have he := h2JetOf_ae Lz hu
  have hnone := he none
  have hreg : InH2Pipe Lz (h2JetOf Lz hu none) :=
    ⟨hu.1.congr (hnone.mono fun _ h => h.symm), fun j =>
      (hu.2 j).congr (weak_unique hL (weak_congr (hu.1.weak j) (hnone.mono fun _ h => h.symm)
        (ae_of_all _ fun _ => rfl)) ((hu.1.congr (hnone.mono fun _ h => h.symm)).weak j))⟩
  refine jet_data (h2JetOf Lz hu) hreg fun k => ?_
  rcases k with _ | ⟨i, _ | j⟩
  · exact ae_of_all _ fun _ => rfl
  · filter_upwards [he (some (i, none)),
      weak_unique hL (hreg.1.weak i) (weak_congr (hu.1.weak i) (hnone.mono fun _ h => h.symm)
        (ae_of_all _ fun _ => rfl))] with x h1 h2
    exact h1.trans h2.symm
  · have hwd1 := weak_unique hL (hreg.1.weak j)
      (weak_congr (hu.1.weak j) (hnone.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
    filter_upwards [he (some (i, some j)),
      weak_unique hL ((hreg.2 j).weak i) (weak_congr ((hu.2 j).weak i) (hwd1.mono fun _ h => h.symm)
        (ae_of_all _ fun _ => rfl))] with x h1 h2
    exact h1.trans h2.symm

lemma h2JetOf_norm (hL : 0 < Lz) {u : Space3 → Space3C} (hu : InH2Pipe Lz u) :
    ‖h2JetOf Lz hu‖ = normH2Pipe Lz u := by
  rw [(h2JetOf_jetData hL hu).norm hL]
  exact normH2_congr (h2JetOf_ae Lz hu none)

/-- Packaged data for the Stokes inverse `S = (2 + A_S)⁻¹` on `stateSpace Lz`. -/
structure StokesInverseData (Lz : ℝ) where
  S : stateSpace Lz →L[ℂ] stateSpace Lz
  K_st : ℝ
  hK_st : 0 ≤ K_st
  hS_sol : ∀ X : stateSpace Lz, ∃ w, ShiftedStokes Lz 1 2 X.val w ∧
    ∀ᵐ x ∂pipeMeasure Lz, (S X).val x = w x
  hS_compact : IsCompactOperator S
  hS_symm : S.toLinearMap.IsSymmetric
  hS_inj : Function.Injective S
  hS_H2 : ∀ X : stateSpace Lz, InDomainLnu Lz (S X).val ∧ normH2Pipe Lz (S X).val ≤ K_st * ‖X‖
  jetStokes : stateSpace Lz →L[ℂ] H2Data Lz
  hjet_ae : ∀ (X : stateSpace Lz) (k : JetIndex),
    ∀ᵐ x ∂pipeMeasure Lz, jetStokes X k x = weakJet Lz (S X).val k x
  hjet_norm : ∀ X : stateSpace Lz, ‖jetStokes X‖ = normH2Pipe Lz (S X).val

lemma InDomainLnu.ae_congr {u v : Space3 → Space3C} (hL : 0 < Lz) (hu : InDomainLnu Lz u)
    (he : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) : InDomainLnu Lz v := by
  have h1 : InH1Pipe Lz v := hu.1.1.congr he
  have h2 : InH2Pipe Lz v := ⟨h1, fun j => (hu.1.2 j).congr
    (weak_unique hL (weak_congr (hu.1.1.weak j) he (ae_of_all _ fun _ => rfl)) (h1.weak j))⟩
  have h10 : InH10Pipe Lz v := ⟨h1, fun ε hε => by
    obtain ⟨φ, hφ, hcl⟩ := hu.2.1.2 ε hε
    refine ⟨φ, hφ, ?_⟩
    have hnc : normH1Pipe Lz (fun x => v x - φ x) = normH1Pipe Lz (fun x => u x - φ x) :=
      normH1_congr (he.mono fun x hx => by change v x - φ x = u x - φ x; rw [hx])
    rwa [hnc]⟩
  have hsol : IsSolenoidalPipeC Lz v := ⟨hu.2.2.1.ae_eq he, fun φ hφ => by
    rw [← hu.2.2.2 φ hφ]
    exact integral_congr_ae (he.mono fun x hx => by change inner ℂ (v x) (grad3C φ x) = inner ℂ (u x) (grad3C φ x); rw [hx])⟩
  exact ⟨h2, h10, hsol⟩

/-- Construct `S = (2 + A_S)⁻¹` on `stateSpace Lz` from `LinearInputs`. -/
theorem build_stokes_inverse {hL : 0 < Lz} (HL : LinearInputs Lz hL) :
    ∃ D : StokesInverseData Lz, 4 * D.K_st ^ 2 ≤ HL.C_pde := by
  obtain ⟨K_st, hK_st, hK_pde, hspec⟩ := HL.stokes_spectrum
  choose w hw using fun X : stateSpace Lz =>
    HL.stokes_at_two 1 one_pos X.val (Lp.memLp _)
      ((meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp X.2.1)
  let mkState (X : stateSpace Lz) : stateSpace Lz :=
    ⟨(hw X).2.1.1.1.toLp (w X), (state_iff hL (hw X).2.1.1.1.coeFn_toLp).mpr (hw X).2.1⟩
  have hmk_ae (X : stateSpace Lz) : ∀ᵐ x ∂pipeMeasure Lz, (mkState X).val x = w X x :=
    (hw X).2.1.1.1.coeFn_toLp
  have hmk_mix (X Y : stateSpace Lz) (a b : ℂ) :
      mkState (a • X + b • Y) = a • mkState X + b • mkState Y := by
    have hX := hw X; have hY := hw Y
    have hZ := hw (a • X + b • Y)
    obtain ⟨dX, hHX, cX, pX, wX, qX, hqX, hqpX, eqX⟩ := hX
    obtain ⟨dY, hHY, cY, pY, wY, qY, hqY, hqpY, eqY⟩ := hY
    have hcomb : ShiftedStokes Lz 1 2 (a • X.val + b • Y.val) (a • w X + b • w Y) := by
      refine ⟨dX.mix hL dY a b,
        (by
          have hm : MemLp (a • w X + b • w Y) 2 (pipeMeasure Lz) :=
            (dX.1.1.1.const_smul a).add (dY.1.1.1.const_smul b)
          have hst : hm.toLp _ = a • (dX.1.1.1.toLp (w X)) + b • (dY.1.1.1.toLp (w Y)) := by
            apply Lp.ext
            filter_upwards [hm.coeFn_toLp, Lp.coeFn_add (a • dX.1.1.1.toLp (w X)) (b • dY.1.1.1.toLp (w Y)),
              Lp.coeFn_smul a (dX.1.1.1.toLp (w X)), Lp.coeFn_smul b (dY.1.1.1.toLp (w Y)),
              dX.1.1.1.coeFn_toLp, dY.1.1.1.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
            change (hm.toLp _) x = (a • dX.1.1.1.toLp (w X) + b • dY.1.1.1.toLp (w Y)) x
            rw [h1, h2]
            simp only [Pi.add_apply, h3, h4, Pi.smul_apply, h5, h6]
          have hmem : hm.toLp _ ∈ stateSpace Lz := by
            rw [hst]
            exact (stateSpace Lz).add_mem
              ((stateSpace Lz).smul_mem a ((state_iff hL dX.1.1.1.coeFn_toLp).mpr hHX))
              ((stateSpace Lz).smul_mem b ((state_iff hL dY.1.1.1.coeFn_toLp).mpr hHY))
          exact (state_iff hL hm.coeFn_toLp).mp hmem),
        (continuousOn_const.smul cX).add (continuousOn_const.smul cY),
        fun x => by simp [Pi.add_apply, Pi.smul_apply, pX x, pY x],
        fun x hx => by simp [Pi.add_apply, Pi.smul_apply, wX x hx, wY x hx],
        a • qX + b • qY, hqX.mix hqY a b,
        fun x => by simp [Pi.add_apply, Pi.smul_apply, hqpX x, hqpY x], ?_⟩
      filter_upwards [eqX, eqY, lap_mix hL dX.1 dY.1 a b, grad_mix hL hqX hqY a b] with x h1 h2 h3 h4
      rw [h3, h4]
      simp only [Pi.add_apply, Pi.smul_apply, Complex.ofReal_one, one_smul] at h1 h2 ⊢
      have := congrArg₂ (· + ·) (congrArg (a • ·) h1) (congrArg (b • ·) h2)
      rw [← sub_eq_zero] at this ⊢
      rw [← this]; module
    have hZ' : ShiftedStokes Lz 1 2 (a • X.val + b • Y.val) (w (a • X + b • Y)) := by
      obtain ⟨h1, h2, h3, h4, h5, q, h6, h7, h8⟩ := hZ
      refine ⟨h1, h2, h3, h4, h5, q, h6, h7, ?_⟩
      filter_upwards [h8, Lp.coeFn_add (a • X.val) (b • Y.val),
        Lp.coeFn_smul a X.val, Lp.coeFn_smul b Y.val] with x e1 e2 e3 e4
      change _ = (a • X.val + b • Y.val) x at e1
      rw [e1, e2, Pi.add_apply, e3, e4]; rfl
    have hu := shifted_stokes_unique hL one_pos (by norm_num : (0 : ℝ) < (2 : ℂ).re) hZ' hcomb
    apply Subtype.ext; apply Lp.ext
    filter_upwards [hmk_ae (a • X + b • Y), hu,
      Lp.coeFn_add (a • (mkState X).val) (b • (mkState Y).val),
      Lp.coeFn_smul a (mkState X).val, Lp.coeFn_smul b (mkState Y).val,
      hmk_ae X, hmk_ae Y] with x e1 e2 e3 e4 e5 e6 e7
    change (mkState (a • X + b • Y)).val x = (a • (mkState X).val + b • (mkState Y).val) x
    rw [e1, e2, e3]
    simp only [Pi.add_apply, e4, e5, Pi.smul_apply, e6, e7]
  let S_lin : stateSpace Lz →ₗ[ℂ] stateSpace Lz :=
    { toFun := mkState
      map_add' := fun X Y => by simpa using hmk_mix X Y 1 1
      map_smul' := fun a X => by simpa using hmk_mix X X a 0 }
  have hS_est (X : stateSpace Lz) :
      2 * normL2Pipe Lz (w X) ^ 2 + normGradL2Pipe Lz (w X) ^ 2 ≤ normL2Pipe Lz (w X) * ‖X‖ := by
    obtain ⟨hd, _, _, _, _, p, hp, _, heq⟩ := hw X
    obtain ⟨⟨hLap, h1⟩, _, hgrad⟩ := weak_green hL (w X) hd
    obtain ⟨hPress, h3⟩ := hgrad p hp
    have hself := l2_real_dot hd.1.1.1 hd.1.1.1
    have hrhs := l2_real_dot hd.1.1.1 (Lp.memLp X.val)
    have hpt : ∀ᵐ x ∂pipeMeasure Lz,
        2 * inner ℝ (w X x) (w X x) - inner ℝ (w X x) (weakLapPipe Lz (w X) x) +
        inner ℝ (w X x) (weakGradPipeC Lz p x) = inner ℝ (w X x) (X.val x) := by
      filter_upwards [heq] with x hx
      have h := congrArg (fun y => inner ℝ (w X x) y) hx
      simp only [inner_add_right, inner_sub_right, Complex.ofReal_one, one_smul] at h
      have h2 : inner ℝ (w X x) ((2 : ℂ) • w X x) = 2 * inner ℝ (w X x) (w X x) := by
        rw [show (2 : ℂ) • w X x = (2 : ℝ) • w X x from Complex.coe_smul 2 _, real_inner_smul_right]
      rw [h2] at h; exact h
    have hint := integral_congr_ae hpt
    erw [integral_add ((hself.const_mul 2).sub hLap) hPress, integral_sub (hself.const_mul 2) hLap,
      integral_const_mul, pipe_square hd.1.1.1, h1, h3, sub_neg_eq_add, add_zero] at hint
    have hcs : ∫ x, inner ℝ (w X x) (X.val x) ∂pipeMeasure Lz ≤ normL2Pipe Lz (w X) * ‖X‖ := by
      have hli : ∫ x, inner ℝ (w X x) (X.val x) ∂pipeMeasure Lz = inner ℝ (mkState X).val X.val := by
        rw [L2.inner_def]
        exact integral_congr_ae ((hmk_ae X).mono fun x hx => by
          change inner ℝ (w X x) (X.val x) = inner ℝ ((mkState X).val x) (X.val x); rw [hx])
      rw [hli, ← pipe_norm_ae (hmk_ae X)]
      exact real_inner_le_norm (mkState X).val X.val
    linarith only [hint, hcs]
  have hS_bd (X : stateSpace Lz) : ‖S_lin X‖ ≤ (1 / 2 : ℝ) * ‖X‖ := by
    have h1 := hS_est X
    have hwn : ‖S_lin X‖ = normL2Pipe Lz (w X) := pipe_norm_ae (hmk_ae X)
    rw [hwn]
    have h0 : 0 ≤ normL2Pipe Lz (w X) := ENNReal.toReal_nonneg
    nlinarith only [h1, h0, sq_nonneg (normGradL2Pipe Lz (w X)), norm_nonneg X]
  let S : stateSpace Lz →L[ℂ] stateSpace Lz := S_lin.mkContinuous (1 / 2) hS_bd
  have hS_ae (X : stateSpace Lz) : ∀ᵐ x ∂pipeMeasure Lz, (S X).val x = w X x := hmk_ae X
  have hS_symm : S.toLinearMap.IsSymmetric := by
    intro X Y
    obtain ⟨hdX, _, _, _, _, pX, hpX, _, heqX⟩ := hw X
    obtain ⟨hdY, _, _, _, _, pY, hpY, _, heqY⟩ := hw Y
    have hLHS : inner ℂ (S X) Y =
        2 * (∫ x, inner ℂ (w X x) (w Y x) ∂pipeMeasure Lz) +
        ∑ i : Fin 3, ∫ x, inner ℂ (weakDerivPipe Lz i (w X) x) (weakDerivPipe Lz i (w Y) x) ∂pipeMeasure Lz := by
      change inner ℂ (S X).val Y.val = _
      rw [L2.inner_def]
      have h1 : ∀ᵐ x ∂pipeMeasure Lz, inner ℂ ((S X).val x) (Y.val x) =
          (2 : ℂ) * inner ℂ (w X x) (w Y x) + inner ℂ (w X x) (-(weakLapPipe Lz (w Y) x)) +
          inner ℂ (w X x) (weakGradPipeC Lz pY x) := by
        filter_upwards [hS_ae X, heqY] with x h1 h2
        rw [h1, ← h2, Complex.ofReal_one, one_smul, inner_add_right, inner_sub_right, inner_smul_right, inner_neg_right]
        ring
      have i1 : Integrable (fun x => (2 : ℂ) * inner ℂ (w X x) (w Y x)) (pipeMeasure Lz) :=
        (pipe_inner_integrable hdX.1.1.1 hdY.1.1.1).const_mul (2 : ℂ)
      have i2 : Integrable (fun x => inner ℂ (w X x) (-(weakLapPipe Lz (w Y) x))) (pipeMeasure Lz) :=
        pipe_inner_integrable hdX.1.1.1 (lap_mem hdY.1).neg
      have i3 : Integrable (fun x => inner ℂ (w X x) (weakGradPipeC Lz pY x)) (pipeMeasure Lz) :=
        pipe_inner_integrable hdX.1.1.1 (gradient_mem hpY)
      rw [integral_congr_ae h1]
      erw [integral_add (i1.add i2) i3, integral_add i1 i2,
        integral_const_mul, weak_lap_inner_complex hL hdX hdY,
        weak_pressure_complex hL hdX.2 hpY, add_zero]
    have hRHS : inner ℂ X (S Y) =
        2 * (∫ x, inner ℂ (w X x) (w Y x) ∂pipeMeasure Lz) +
        ∑ i : Fin 3, ∫ x, inner ℂ (weakDerivPipe Lz i (w X) x) (weakDerivPipe Lz i (w Y) x) ∂pipeMeasure Lz := by
      rw [← inner_conj_symm]
      change starRingEnd ℂ (inner ℂ (S Y).val X.val) = _
      rw [L2.inner_def]
      have h1 : ∀ᵐ x ∂pipeMeasure Lz, inner ℂ ((S Y).val x) (X.val x) =
          (2 : ℂ) * inner ℂ (w Y x) (w X x) + inner ℂ (w Y x) (-(weakLapPipe Lz (w X) x)) +
          inner ℂ (w Y x) (weakGradPipeC Lz pX x) := by
        filter_upwards [hS_ae Y, heqX] with x h1 h2
        rw [h1, ← h2, Complex.ofReal_one, one_smul, inner_add_right, inner_sub_right, inner_smul_right, inner_neg_right]
        ring
      have i1 : Integrable (fun x => (2 : ℂ) * inner ℂ (w Y x) (w X x)) (pipeMeasure Lz) :=
        (pipe_inner_integrable hdY.1.1.1 hdX.1.1.1).const_mul (2 : ℂ)
      have i2 : Integrable (fun x => inner ℂ (w Y x) (-(weakLapPipe Lz (w X) x))) (pipeMeasure Lz) :=
        pipe_inner_integrable hdY.1.1.1 (lap_mem hdX.1).neg
      have i3 : Integrable (fun x => inner ℂ (w Y x) (weakGradPipeC Lz pX x)) (pipeMeasure Lz) :=
        pipe_inner_integrable hdY.1.1.1 (gradient_mem hpX)
      rw [integral_congr_ae h1]
      erw [integral_add (i1.add i2) i3, integral_add i1 i2,
        integral_const_mul, weak_lap_inner_complex hL hdY hdX,
        weak_pressure_complex hL hdY.2 hpX, add_zero, map_add, map_mul, map_ofNat, map_sum]
      congr 1
      · rw [← integral_conj]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun x => inner_conj_symm _ _)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_conj]
        exact integral_congr_ae (ae_of_all _ fun x => inner_conj_symm _ _)
    exact hLHS.trans hRHS.symm
  have hS_compact : IsCompactOperator S := by
    obtain ⟨K, hK, hb⟩ := pipe_rellich hL 1
    refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact S).mpr
      ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ zero_lt_one, Subtype.val ⁻¹' K,
        (stateSpace_closed Lz).isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    have h1 := hS_est X
    have h2 : normL2Pipe Lz (w X) ≤ 1 := by
      have := hS_bd X
      rw [show ‖S_lin X‖ = normL2Pipe Lz (w X) from pipe_norm_ae (hmk_ae X)] at this
      linarith only [this, hX, norm_nonneg X]
    have h3 : normGradL2Pipe Lz (w X) ≤ 1 := by
      have hwn : 0 ≤ normL2Pipe Lz (w X) := ENNReal.toReal_nonneg
      have : normGradL2Pipe Lz (w X) ^ 2 ≤ 1 := by
        nlinarith only [h1, h2, hX, hwn, sq_nonneg (normL2Pipe Lz (w X))]
      exact (Real.le_sqrt_of_sq_le this).trans_eq Real.sqrt_one
    exact hb (w X) (hw X).1.2.1 h2 h3 (S X).val (hS_ae X)
  have hS_spec (X : stateSpace Lz) :
      StokesExpansion 2 1 K_st ‖X‖ ‖S X‖ (normH1Pipe Lz (S X).val) (normH2Pipe Lz (S X).val) := by
    have hHX : InHPipeC Lz X.val := (state_iff hL (ae_of_all _ fun _ => rfl)).mp X.2
    obtain ⟨w', hw', hexp⟩ := hspec 1 2 X.val one_pos (by norm_num) hHX
    have heq := shifted_stokes_unique hL one_pos (by norm_num : (0 : ℝ) < (2 : ℂ).re) hw' (hw X)
    have hSX : ∀ᵐ x ∂pipeMeasure Lz, w' x = (S X).val x := by
      filter_upwards [heq, hS_ae X] with x h1 h2 using h1.trans h2.symm
    rwa [← pipe_norm_ae (v := X.val) (f := X.val) (ae_of_all _ fun _ => rfl),
      ← pipe_norm_ae (hSX.mono fun _ h => h.symm), normH1_congr hSX, normH2_congr hSX] at hexp
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro X hX0
    obtain ⟨d, g, v, _, _, hv, hg, hu, _, _, _, _⟩ := hS_spec X
    rw [hX0, norm_zero, sq, mul_zero] at hu
    have hv0 (i : ℕ) : v i = 0 := by
      have hle := le_hasSum hu i fun j _ => sq_nonneg _
      have hsq0 : ‖v i‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp hsq0)
    have hg0 (i : ℕ) : ‖g i‖ ^ 2 = 0 := by
      rw [← (hv i).2, hv0 i, mul_zero, norm_zero, zero_pow (by norm_num)]
    have hX2 : ‖X‖ ^ 2 = 0 := hg.unique (by simp_rw [hg0]; exact hasSum_zero)
    exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp hX2)
  have hS_H2 (X : stateSpace Lz) : InDomainLnu Lz (S X).val ∧ normH2Pipe Lz (S X).val ≤ K_st * ‖X‖ := by
    refine ⟨(hw X).1.ae_congr hL ((hS_ae X).mono fun _ h => h.symm), ?_⟩
    have h := (shifted_stokes_estimates (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) one_pos hK_st (norm_nonneg X)
      (hS_spec X)).2.2
    simpa only [Real.one_rpow, mul_one] using h
  let jetFun (X : stateSpace Lz) : H2Data Lz := h2JetOf Lz (hS_H2 X).1.1
  have hjet_ae (X : stateSpace Lz) (k : JetIndex) :
      ∀ᵐ x ∂pipeMeasure Lz, jetFun X k x = weakJet Lz (S X).val k x := h2JetOf_ae Lz (hS_H2 X).1.1 k
  have hjet_mix (X Y : stateSpace Lz) (a b : ℂ) :
      jetFun (a • X + b • Y) = a • jetFun X + b • jetFun Y := by
    have hSX := (hS_H2 X).1.1; have hSY := (hS_H2 Y).1.1; have hSZ := (hS_H2 (a • X + b • Y)).1.1
    have hlin : S (a • X + b • Y) = a • S X + b • S Y := by rw [map_add, map_smul, map_smul]
    have h0 : ∀ᵐ x ∂pipeMeasure Lz, (S (a • X + b • Y)).val x =
        a • (S X).val x + b • (S Y).val x := by
      rw [hlin]
      filter_upwards [Lp.coeFn_add (a • (S X).val) (b • (S Y).val),
        Lp.coeFn_smul a (S X).val, Lp.coeFn_smul b (S Y).val] with x e1 e2 e3
      change (a • (S X).val + b • (S Y).val) x = _
      rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply]
    have h1 (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (S (a • X + b • Y)).val x =
        a • weakDerivPipe Lz i (S X).val x + b • weakDerivPipe Lz i (S Y).val x := by
      have hm := weak_mix hL hSX.1 hSY.1 a b i
      have hwd := weak_unique hL (hSZ.1.weak i) (weak_congr ((hSX.1.mix hSY.1 a b).weak i)
        (h0.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
      filter_upwards [hwd, hm] with x e1 e2 using e1.trans e2
    have h2 (i j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
        weakDerivPipe Lz i (weakDerivPipe Lz j (S (a • X + b • Y)).val) x =
        a • weakDerivPipe Lz i (weakDerivPipe Lz j (S X).val) x +
        b • weakDerivPipe Lz i (weakDerivPipe Lz j (S Y).val) x := by
      have hm := weak_mix hL (hSX.2 j) (hSY.2 j) a b i
      have hwd := weak_unique hL ((hSZ.2 j).weak i) (weak_congr (((hSX.2 j).mix (hSY.2 j) a b).weak i)
        ((h1 j).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
      filter_upwards [hwd, hm] with x e1 e2 using e1.trans e2
    ext k : 1
    apply Lp.ext
    filter_upwards [hjet_ae (a • X + b • Y) k, hjet_ae X k, hjet_ae Y k,
      Lp.coeFn_add (a • jetFun X k) (b • jetFun Y k),
      Lp.coeFn_smul a (jetFun X k), Lp.coeFn_smul b (jetFun Y k),
      h0, ae_all_iff.mpr h1, ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h2 i j]
      with x eZ eX eY eA eS1 eS2 e0 e1 e2
    change jetFun (a • X + b • Y) k x = (a • jetFun X k + b • jetFun Y k) x
    rw [eZ, eA, Pi.add_apply, eS1, eS2, Pi.smul_apply, Pi.smul_apply, eX, eY]
    rcases k with _ | ⟨i, _ | j⟩
    · exact e0
    · exact e1 i
    · exact e2 i j
  let jetLin : stateSpace Lz →ₗ[ℂ] H2Data Lz :=
    { toFun := jetFun
      map_add' := fun X Y => by simpa using hjet_mix X Y 1 1
      map_smul' := fun a X => by simpa using hjet_mix X X a 0 }
  have hjet_norm (X : stateSpace Lz) : ‖jetFun X‖ = normH2Pipe Lz (S X).val :=
    h2JetOf_norm hL (hS_H2 X).1.1
  let jetStokes : stateSpace Lz →L[ℂ] H2Data Lz :=
    jetLin.mkContinuous K_st (fun X => (hjet_norm X).trans_le (hS_H2 X).2)
  exact ⟨⟨S, K_st, hK_st, fun X => ⟨w X, hw X, hS_ae X⟩, hS_compact, hS_symm, hS_inj, hS_H2,
    jetStokes, hjet_ae, hjet_norm⟩, hK_pde⟩

end StokesOperator

section ModeProjections

variable {Lz : ℝ}

/-- Nonzero axial mode index `(n, k)` with `k ≠ 0`. -/
abbrev NonZeroMode := ℤ × { k : ℤ // k ≠ 0 }

/-- Orthogonal mode projection `vecAvg Lz n k` restricted to `stateSpace Lz`. -/
def modeProj (hL : 0 < Lz) (p : NonZeroMode) : stateSpace Lz →L[ℂ] stateSpace Lz := by
  let f (X : stateSpace Lz) : stateSpace Lz :=
    ⟨(vecAvg_mem hL (Lp.memLp X.val) p.1 p.2.1).toLp (vecAvg Lz p.1 p.2.1 X.val),
      (state_iff hL (vecAvg_mem hL (Lp.memLp X.val) p.1 p.2.1).coeFn_toLp).mpr
        (vecAvg_state hL ((state_iff hL (ae_of_all _ fun _ => rfl)).mp X.2) p.1 p.2.2)⟩
  have hf_ae (X : stateSpace Lz) : ∀ᵐ x ∂pipeMeasure Lz, (f X).val x = vecAvg Lz p.1 p.2.1 X.val x :=
    (vecAvg_mem hL (Lp.memLp X.val) p.1 p.2.1).coeFn_toLp
  have hf_mix (X Y : stateSpace Lz) (a b : ℂ) : f (a • X + b • Y) = a • f X + b • f Y := by
    apply Subtype.ext; apply Lp.ext
    have hlin := vecAvg_linear (Lp.memLp X.val) (Lp.memLp Y.val) a b p.1 p.2.1
    have hcongr := vecAvg_congr (Lz := Lz) (f := (a • X + b • Y).val)
      (u := a • (X.val : Space3 → Space3C) + b • (Y.val : Space3 → Space3C)) (by
      filter_upwards [Lp.coeFn_add (a • X.val) (b • Y.val),
        Lp.coeFn_smul a X.val, Lp.coeFn_smul b Y.val] with x e1 e2 e3
      change (a • X.val + b • Y.val) x = _
      rw [e1, Pi.add_apply, e2, e3]; rfl) p.1 p.2.1
    filter_upwards [hf_ae (a • X + b • Y), hcongr, hlin,
      Lp.coeFn_add (a • (f X).val) (b • (f Y).val),
      Lp.coeFn_smul a (f X).val, Lp.coeFn_smul b (f Y).val,
      hf_ae X, hf_ae Y] with x e1 e2 e3 e4 e5 e6 e7 e8
    change (f (a • X + b • Y)).val x = (a • (f X).val + b • (f Y).val) x
    rw [e1, e2, e3, e4, Pi.add_apply, e5, e6, Pi.smul_apply, Pi.smul_apply, e7, e8]
  have hf_bd (X : stateSpace Lz) : ‖f X‖ ≤ 1 * ‖X‖ := by
    rw [one_mul]
    change ‖(f X).val‖ ≤ ‖X.val‖
    rw [pipe_norm_ae (hf_ae X)]
    have hs := mode_l2_sum hL (Lp.memLp X.val)
    have hle := le_hasSum hs (p.1, p.2.1) (fun _ _ => by positivity)
    rw [modeNormL2_avg hL (Lp.memLp X.val)] at hle
    exact (Real.le_sqrt_of_sq_le hle).trans_eq
      ((Real.sqrt_sq ENNReal.toReal_nonneg).trans (pipe_norm_ae (ae_of_all _ fun _ => rfl)).symm)
  exact LinearMap.mkContinuous
    { toFun := f
      map_add' := fun X Y => by simpa using hf_mix X Y 1 1
      map_smul' := fun a X => by simpa using hf_mix X X a 0 } 1 hf_bd

lemma modeProj_ae (hL : 0 < Lz) (p : NonZeroMode) (X : stateSpace Lz) :
    ∀ᵐ x ∂pipeMeasure Lz, (modeProj hL p X).val x = vecAvg Lz p.1 p.2.1 X.val x :=
  (vecAvg_mem hL (Lp.memLp X.val) p.1 p.2.1).coeFn_toLp

lemma modeProj_idem (hL : 0 < Lz) (p : NonZeroMode) (X : stateSpace Lz) :
    modeProj hL p (modeProj hL p X) = modeProj hL p X := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [modeProj_ae hL p (modeProj hL p X),
    vecAvg_congr (modeProj_ae hL p X) p.1 p.2.1, modeProj_ae hL p X] with x h1 h2 h3
  rw [h1, h2, congrFun (vecAvg_idem hL X.val p.1 p.2.1) x, ← h3]

lemma modeProj_symm (hL : 0 < Lz) (p : NonZeroMode) :
    (modeProj hL p).toLinearMap.IsSymmetric := by
  intro X Y
  change inner ℂ (modeProj hL p X).val Y.val = inner ℂ X.val (modeProj hL p Y).val
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x, inner ℂ ((modeProj hL p X).val x) (Y.val x) ∂pipeMeasure Lz =
      ∫ x, inner ℂ (vecAvg Lz p.1 p.2.1 X.val x) (Y.val x) ∂pipeMeasure Lz :=
    integral_congr_ae ((modeProj_ae hL p X).mono fun x hx => by dsimp only; rw [hx])
  have h2 : ∫ x, inner ℂ (X.val x) ((modeProj hL p Y).val x) ∂pipeMeasure Lz =
      ∫ x, inner ℂ (X.val x) (vecAvg Lz p.1 p.2.1 Y.val x) ∂pipeMeasure Lz :=
    integral_congr_ae ((modeProj_ae hL p Y).mono fun x hx => by dsimp only; rw [hx])
  rw [h1, h2]
  exact vecAvg_adjoint hL (Lp.memLp X.val) (Lp.memLp Y.val) p.1 p.2.1

lemma modeProj_orthog (hL : 0 < Lz) {p q : NonZeroMode} (hne : p ≠ q) (X : stateSpace Lz) :
    modeProj hL p (modeProj hL q X) = 0 := by
  have hs := mode_l2_sum hL (Lp.memLp (modeProj hL q X).val)
  have hle := sum_le_hasSum ({(p.1, p.2.1), (q.1, q.2.1)} : Finset (ℤ × ℤ)) (fun _ _ => by positivity) hs
  have hpair_ne : (p.1, p.2.1) ≠ (q.1, q.2.1) := by
    intro heq
    apply hne
    exact Prod.ext (Prod.mk.inj heq).1 (Subtype.ext (Prod.mk.inj heq).2)
  rw [Finset.sum_pair hpair_ne] at hle
  rw [modeNormL2_avg hL (Lp.memLp _), modeNormL2_avg hL (Lp.memLp _)] at hle
  have hqq : normL2Pipe Lz (vecAvg Lz q.1 q.2.1 (modeProj hL q X).val) =
      normL2Pipe Lz (modeProj hL q X).val := by
    rw [← pipe_norm_ae (modeProj_ae hL q (modeProj hL q X)), modeProj_idem hL q X,
      pipe_norm_ae (ae_of_all _ fun _ => rfl)]
  rw [hqq] at hle
  have hp0 : normL2Pipe Lz (vecAvg Lz p.1 p.2.1 (modeProj hL q X).val) ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  have hnorm0 : ‖modeProj hL p (modeProj hL q X)‖ = 0 := by
    change ‖(modeProj hL p (modeProj hL q X)).val‖ = 0
    rw [pipe_norm_ae (modeProj_ae hL p (modeProj hL q X))]
    exact pow_eq_zero_iff (by norm_num) |>.mp hp0
  exact norm_eq_zero.mp hnorm0

lemma modeProj_complete (hL : 0 < Lz) {X : stateSpace Lz}
    (h : ∀ p : NonZeroMode, modeProj hL p X = 0) : X = 0 := by
  have hs := mode_l2_sum hL (Lp.memLp X.val)
  have hall (q : ℤ × ℤ) : 2 * Real.pi * Lz * modeNormL2 Lz X.val q.1 q.2 ^ 2 = 0 := by
    rw [modeNormL2_avg hL (Lp.memLp X.val)]
    by_cases hk : q.2 = 0
    · rw [hk]
      have hm := mean_mode hL (Lp.memLp X.val) ((meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp X.2.1) q.1
      rw [norm_congr (v := fun _ => (0 : Space3C)) hm]
      simp [normL2Pipe, normLpPipe]
    · have hp := h (q.1, ⟨q.2, hk⟩)
      have h0 : normL2Pipe Lz (vecAvg Lz q.1 q.2 X.val) = 0 := by
        rw [← pipe_norm_ae (modeProj_ae hL (q.1, ⟨q.2, hk⟩) X), hp]
        simp
      rw [h0]; ring
  have hX2 : normL2Pipe Lz X.val ^ 2 = 0 :=
    hs.unique (by simp_rw [hall]; exact hasSum_zero)
  have hX0 : ‖X‖ = 0 := by
    change ‖X.val‖ = 0
    rw [pipe_norm_ae (ae_of_all _ fun _ => rfl)]
    exact pow_eq_zero_iff (by norm_num) |>.mp hX2
  exact norm_eq_zero.mp hX0

lemma modeProj_comm_stokesInv (hL : 0 < Lz) (D : StokesInverseData Lz) (p : NonZeroMode)
    (X : stateSpace Lz) : D.S (modeProj hL p X) = modeProj hL p (D.S X) := by
  obtain ⟨wX, hwX, hSX⟩ := D.hS_sol X
  obtain ⟨wP, hwP, hSP⟩ := D.hS_sol (modeProj hL p X)
  have hproj := hwX.project hL p.1 p.2.2
  have hproj' : ShiftedStokes Lz 1 2 (modeProj hL p X).val (vecAvg Lz p.1 p.2.1 wX) := by
    obtain ⟨h1, h2, h3, h4, h5, q, h6, h7, h8⟩ := hproj
    refine ⟨h1, h2, h3, h4, h5, q, h6, h7, ?_⟩
    filter_upwards [h8, modeProj_ae hL p X] with x e1 e2
    rw [e1, e2]
  have hu := shifted_stokes_unique hL one_pos (by norm_num : (0 : ℝ) < (2 : ℂ).re) hwP hproj'
  apply Subtype.ext; apply Lp.ext
  filter_upwards [hSP, hu, modeProj_ae hL p (D.S X), vecAvg_congr hSX p.1 p.2.1] with x e1 e2 e3 e4
  rw [e1, e2, e3, e4]

end ModeProjections

section JointBasis

variable {Lz : ℝ}

/-- Countable simultaneous eigenbasis of the Stokes operator `A_S` and `∂_z` on `stateSpace Lz`. -/
structure StokesJointBasis (Lz : ℝ) (D : StokesInverseData Lz) where
  ι : Type
  hCount : Countable ι
  b : HilbertBasis ι ℂ (stateSpace Lz)
  mode : ι → NonZeroMode
  d : ι → ℝ
  hd_pos : ∀ i, 0 < d i
  hd_lower : ∀ i, (2 * Real.pi / Lz) ^ 2 ≤ d i
  hS_eig : ∀ i, D.S (b i) = (((2 + d i : ℝ) : ℂ)⁻¹) • b i
  h_single : ∀ i, SingleMode Lz (mode i).1 (mode i).2.1 (b i).val
  h_dom : ∀ i, InDomainLnu Lz (b i).val ∧ InHPipeC Lz (b i).val
  h_dz : ∀ i, HasWeakDerivPipe Lz 2 (b i).val
    (fun x => (Complex.I * (axialWave Lz (mode i).2.1 : ℂ)) • (b i).val x)
  h_stokes : ∀ i, ∃ p : Space3 → ℂ, InH1Pipe Lz p ∧ IsAxialPeriodic Lz p ∧
    ∀ᵐ x ∂pipeMeasure Lz, -weakLapPipe Lz (b i).val x + weakGradPipeC Lz p x = (d i : ℂ) • (b i).val x

/-- Extract regularity, axial derivative, eigenvalue lower bound, and Stokes PDE for a
single normalized modal eigenvector of `D.S`. -/
private lemma stokes_eigenvector_data {hL : 0 < Lz} (D : StokesInverseData Lz)
    (p : NonZeroMode) (e : stateSpace Lz) (μ : ℂ)
    (he_norm : ‖e‖ = 1) (hμ : μ ≠ 0) (he_eig : D.S e = μ • e)
    (he_single : SingleMode Lz p.1 p.2.1 e.val) :
    let d := normGradL2Pipe Lz e.val ^ 2
    0 < d ∧ (2 * Real.pi / Lz) ^ 2 ≤ d ∧
    D.S e = (((2 + d : ℝ) : ℂ)⁻¹) • e ∧
    InDomainLnu Lz e.val ∧ InHPipeC Lz e.val ∧
    HasWeakDerivPipe Lz 2 e.val (fun x => (Complex.I * (axialWave Lz p.2.1 : ℂ)) • e.val x) ∧
    ∃ q : Space3 → ℂ, InH1Pipe Lz q ∧ IsAxialPeriodic Lz q ∧
      ∀ᵐ x ∂pipeMeasure Lz, -weakLapPipe Lz e.val x + weakGradPipeC Lz q x = (d : ℂ) • e.val x := by
  intro d
  have h_dom : InDomainLnu Lz e.val ∧ InHPipeC Lz e.val := by
    have hsc : e = μ⁻¹ • D.S e := by rw [he_eig, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have hdomS := (D.hS_H2 e).1
    have hsc_ae : ∀ᵐ x ∂pipeMeasure Lz, (μ⁻¹ • (D.S e).val : Space3 → Space3C) x = e.val x := by
      filter_upwards [Lp.coeFn_smul μ⁻¹ (D.S e).val] with x hx
      have h1 : (μ⁻¹ • D.S e).val x = e.val x := by rw [← hsc]
      exact hx.symm.trans h1
    have hdom_smul : InDomainLnu Lz (μ⁻¹ • (D.S e).val : Space3 → Space3C) := by
      simpa only [zero_smul, add_zero] using hdomS.mix hL hdomS μ⁻¹ 0
    exact ⟨hdom_smul.ae_congr hL hsc_ae, (state_iff hL (ae_of_all _ fun _ => rfl)).mp e.2⟩
  have h_dz : HasWeakDerivPipe Lz 2 e.val
      (fun x => (Complex.I * (axialWave Lz p.2.1 : ℂ)) • e.val x) :=
    weak_congr (h_dom.1.1.1.weak 2) (ae_of_all _ fun _ => rfl)
      (mode_axial hL he_single h_dom.1.1.1)
  have h_stokes_raw : ∃ q : Space3 → ℂ, InH1Pipe Lz q ∧ IsAxialPeriodic Lz q ∧
      ∀ᵐ x ∂pipeMeasure Lz, (2 : ℂ) • e.val x - weakLapPipe Lz e.val x +
        weakGradPipeC Lz q x = μ⁻¹ • e.val x := by
    obtain ⟨w, hw, hSw⟩ := D.hS_sol e
    obtain ⟨hdw, _, _, _, _, q, hqH1, hqPer, hqEq⟩ := hw
    have h_ae : ∀ᵐ x ∂pipeMeasure Lz, e.val x = μ⁻¹ • w x := by
      filter_upwards [hSw, Lp.coeFn_smul μ e.val] with x h1 h2
      have h3 : (D.S e).val x = (μ • e).val x := by rw [he_eig]
      rw [h1] at h3
      change w x = (μ • e.val) x at h3
      rw [h2, Pi.smul_apply] at h3
      rw [h3, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have hlap : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz e.val x = μ⁻¹ • weakLapPipe Lz w x := by
      have hsc_dom : InDomainLnu Lz (μ⁻¹ • w) := by
        simpa only [zero_smul, add_zero] using hdw.mix hL hdw μ⁻¹ 0
      have h1 (j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz j e.val x =
          μ⁻¹ • weakDerivPipe Lz j w x := by
        have hm := weak_mix hL hdw.1.1 hdw.1.1 μ⁻¹ 0 j
        have hu := weak_unique hL (h_dom.1.1.1.weak j)
          (weak_congr (hsc_dom.1.1.weak j) (h_ae.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
        filter_upwards [hu, hm] with x e1 e2
        simp only [zero_smul, add_zero] at e1 e2
        exact e1.trans e2
      have h2 (j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
          weakDerivPipe Lz j (weakDerivPipe Lz j e.val) x =
          μ⁻¹ • weakDerivPipe Lz j (weakDerivPipe Lz j w) x := by
        have hm := weak_mix hL (hdw.1.2 j) (hdw.1.2 j) μ⁻¹ 0 j
        have hu := weak_unique hL ((h_dom.1.1.2 j).weak j)
          (weak_congr (((hdw.1.2 j).mix (hdw.1.2 j) μ⁻¹ 0).weak j)
            (by filter_upwards [h1 j] with x hx; simp [hx]) (ae_of_all _ fun _ => rfl))
        filter_upwards [hu, hm] with x e1 e2
        simp only [zero_smul, add_zero] at e1 e2
        exact e1.trans e2
      filter_upwards [ae_all_iff.mpr h2] with x hx
      unfold weakLapPipe; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => hx j
    have hpH1 : InH1Pipe Lz (μ⁻¹ • q) := by
      simpa only [zero_smul, add_zero] using hqH1.mix hqH1 μ⁻¹ 0
    have hpGrad : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz (μ⁻¹ • q) x =
        μ⁻¹ • weakGradPipeC Lz q x := by
      have hm := grad_mix hL hqH1 hqH1 μ⁻¹ 0
      filter_upwards [hm] with x hx
      simpa only [zero_smul, add_zero] using hx
    refine ⟨μ⁻¹ • q, hpH1, fun x => by simp [hqPer x], ?_⟩
    filter_upwards [hqEq, h_ae, hlap, hpGrad] with x e1 e2 e3 e4
    conv_lhs => rw [e2, e3, e4]
    have hsc := congrArg (μ⁻¹ • ·) e1
    simp only [smul_add, smul_sub, Complex.ofReal_one, one_smul, smul_comm μ⁻¹ (2 : ℂ)] at hsc
    exact hsc
  have hμ_inv : μ⁻¹ = ((2 + d : ℝ) : ℂ) := by
    obtain ⟨q, hqH1, _, hqEq⟩ := h_stokes_raw
    have hinner1 : (∫ x, inner ℂ (e.val x) (e.val x) ∂pipeMeasure Lz) = (1 : ℂ) := by
      rw [← L2.inner_def, inner_self_eq_norm_sq_to_K]
      change (‖e‖ : ℂ) ^ 2 = 1
      rw [he_norm]; norm_num
    have hinner_grad : ∑ j : Fin 3, (∫ x,
        inner ℂ (weakDerivPipe Lz j e.val x) (weakDerivPipe Lz j e.val x) ∂pipeMeasure Lz) = (d : ℂ) := by
      have hj (j : Fin 3) : (∫ x,
          inner ℂ (weakDerivPipe Lz j e.val x) (weakDerivPipe Lz j e.val x) ∂pipeMeasure Lz) =
          ((normL2Pipe Lz (weakDerivPipe Lz j e.val) ^ 2 : ℝ) : ℂ) := by
        have hm := (h_dom.1.1.1.weak j).2.1
        rw [← pipe_norm_ae hm.coeFn_toLp, Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
          ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), L2.inner_def]
        exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx => by
          change inner ℂ (weakDerivPipe Lz j e.val x) (weakDerivPipe Lz j e.val x) =
            inner ℂ (hm.toLp _ x) (hm.toLp _ x); rw [hx])
      simp_rw [hj, ← Complex.ofReal_sum]
      congr 1; unfold d normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hpt : ∀ᵐ x ∂pipeMeasure Lz,
        (2 : ℂ) * inner ℂ (e.val x) (e.val x) +
        inner ℂ (e.val x) (-(weakLapPipe Lz e.val x)) +
        inner ℂ (e.val x) (weakGradPipeC Lz q x) =
        μ⁻¹ * inner ℂ (e.val x) (e.val x) := by
      filter_upwards [hqEq] with x hx
      have h := congrArg (fun y => inner ℂ (e.val x) y) hx
      simp only [inner_add_right, inner_sub_right, inner_smul_right] at h
      rw [inner_neg_right]
      linear_combination h
    have i1 : Integrable (fun x => (2 : ℂ) * inner ℂ (e.val x) (e.val x)) (pipeMeasure Lz) :=
      (pipe_inner_integrable (Lp.memLp e.val) (Lp.memLp e.val)).const_mul (2 : ℂ)
    have i2 : Integrable (fun x => inner ℂ (e.val x) (-(weakLapPipe Lz e.val x))) (pipeMeasure Lz) :=
      pipe_inner_integrable (Lp.memLp e.val) (lap_mem h_dom.1.1).neg
    have i3 : Integrable (fun x => inner ℂ (e.val x) (weakGradPipeC Lz q x)) (pipeMeasure Lz) :=
      pipe_inner_integrable (Lp.memLp e.val) (gradient_mem hqH1)
    have hint := integral_congr_ae hpt
    erw [integral_add (i1.add i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      hinner1, weak_lap_inner_complex hL h_dom.1 h_dom.1, hinner_grad,
      weak_pressure_complex hL h_dom.1.2 hqH1] at hint
    push_cast; linear_combination -hint
  have hd_lower : (2 * Real.pi / Lz) ^ 2 ≤ d := by
    have hwd2 : normL2Pipe Lz (weakDerivPipe Lz 2 e.val) ^ 2 = (axialWave Lz p.2.1) ^ 2 := by
      rw [norm_congr (mode_axial hL he_single h_dom.1.1.1)]
      unfold normL2Pipe normLpPipe
      change (eLpNorm ((Complex.I * (axialWave Lz p.2.1 : ℂ)) • (e.val : Space3 → Space3C)) 2 (pipeMeasure Lz)).toReal ^ 2 = _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hn : (eLpNorm (e.val : Space3 → Space3C) 2 (pipeMeasure Lz)).toReal = 1 := by
        simpa [Lp.norm_def] using he_norm
      rw [hn, mul_one, sq_abs]
    have hge_wave : (2 * Real.pi / Lz) ^ 2 ≤ (axialWave Lz p.2.1) ^ 2 := by
      unfold axialWave
      have hk1 : (1 : ℝ) ≤ |(p.2.1 : ℝ)| := by
        have : (1 : ℤ) ≤ |p.2.1| := Int.one_le_abs p.2.2
        exact_mod_cast this
      rw [mul_pow]
      exact le_mul_of_one_le_right (sq_nonneg _) (by rw [← sq_abs]; exact one_le_pow₀ hk1)
    have hsum_le : normL2Pipe Lz (weakDerivPipe Lz 2 e.val) ^ 2 ≤ d := by
      unfold d normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.single_le_sum (f := fun j : Fin 3 => normL2Pipe Lz (weakDerivPipe Lz j e.val) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
    linarith only [hge_wave, hwd2, hsum_le]
  refine ⟨lt_of_lt_of_le (by positivity) hd_lower, hd_lower, ?_, h_dom.1, h_dom.2, h_dz, ?_⟩
  · rw [he_eig, ← inv_inv μ, hμ_inv]
  · obtain ⟨q, hqH1, hqPer, hqEq⟩ := h_stokes_raw
    refine ⟨q, hqH1, hqPer, ?_⟩
    filter_upwards [hqEq] with x hx
    rw [hμ_inv] at hx
    push_cast at hx
    rw [add_smul] at hx
    rw [← sub_eq_zero] at hx ⊢
    rw [← hx]; module

private lemma mode_eigenfamily_exists {hL : 0 < Lz} (D : StokesInverseData Lz) (p : NonZeroMode) :
    ∃ (ι : Type) (_ : Countable ι) (v : ι → stateSpace Lz) (μ : ι → ℂ),
      Orthonormal ℂ v ∧
      (∀ i, μ i ≠ 0 ∧ D.S (v i) = μ i • v i ∧ modeProj hL p (v i) = v i) ∧
      ∀ X : stateSpace Lz, (∀ i, inner ℂ (v i) X = 0) → modeProj hL p X = 0 := by
  let T_p : stateSpace Lz →L[ℂ] stateSpace Lz := D.S.comp (modeProj hL p)
  have hC : IsCompactOperator T_p := D.hS_compact.comp_clm (modeProj hL p)
  have hS : LinearMap.IsSymmetric (𝕜 := ℂ) T_p.toLinearMap := by
    intro X Y
    change inner ℂ (D.S (modeProj hL p X)) Y = inner ℂ X (D.S (modeProj hL p Y))
    exact (D.hS_symm (modeProj hL p X) Y).trans
      ((modeProj_symm hL p X (D.S Y)).trans
        (congrArg (inner ℂ X) (modeProj_comm_stokesInv hL D p Y).symm))
  obtain ⟨ι, hCount, v, μ, hv_orth, hv_eig, hv_ker⟩ :=
    @compact_selfAdjoint_nonzero_eigenvectors (stateSpace Lz) _ _
      (stateSpace_closed Lz).completeSpace_coe T_p hC hS
  have hfix (i : ι) : modeProj hL p (v i) = v i := by
    have hne : μ i ≠ 0 := (hv_eig i).1
    have h1 : μ i • modeProj hL p (v i) = μ i • v i := by
      calc μ i • modeProj hL p (v i)
          = modeProj hL p (μ i • v i) := (map_smul _ _ _).symm
        _ = modeProj hL p (D.S (modeProj hL p (v i))) := by rw [← (hv_eig i).2]; rfl
        _ = D.S (modeProj hL p (modeProj hL p (v i))) := (modeProj_comm_stokesInv hL D p _).symm
        _ = D.S (modeProj hL p (v i)) := by rw [modeProj_idem hL p]
        _ = μ i • v i := (hv_eig i).2
    exact smul_right_injective (stateSpace Lz) hne h1
  refine ⟨ι, hCount, v, μ, hv_orth, fun i => ⟨(hv_eig i).1, ?_, hfix i⟩, fun X hX => ?_⟩
  · have h2 := (hv_eig i).2
    change D.S (modeProj hL p (v i)) = μ i • v i at h2
    rwa [hfix i] at h2
  · exact D.hS_inj ((hv_ker X hX).trans (map_zero D.S).symm)

private lemma exists_joint_hilbert_basis {hL : 0 < Lz} (D : StokesInverseData Lz) :
    ∃ (ι : Type) (_ : Countable ι) (hb : HilbertBasis ι ℂ (stateSpace Lz))
      (mode : ι → NonZeroMode) (μ : ι → ℂ),
      ∀ i, μ i ≠ 0 ∧ D.S (hb i) = μ i • hb i ∧ SingleMode Lz (mode i).1 (mode i).2.1 (hb i).val := by
  have hcomp : CompleteSpace (stateSpace Lz) := (stateSpace_closed Lz).completeSpace_coe
  choose ι_p hCount_p v_p μ_p hv_orth_p hv_eig_p hv_ker_p using
    fun p : NonZeroMode => mode_eigenfamily_exists D p
  let ι := Σ p : NonZeroMode, ι_p p
  have hCount_ι : Countable ι := @instCountableSigma NonZeroMode ι_p inferInstance hCount_p
  let v : ι → stateSpace Lz := fun i => v_p i.1 i.2
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hp : i.1 = j.1
    · rcases i with ⟨p1, k1⟩; rcases j with ⟨p2, k2⟩
      dsimp only at hp; subst hp
      have h0 := (orthonormal_iff_ite.mp (hv_orth_p p1)) k1 k2
      have heq_mk : (⟨p1, k1⟩ : ι) = ⟨p1, k2⟩ ↔ k1 = k2 := by simp
      exact h0.trans (by simp [heq_mk])
    · have hne : i ≠ j := fun h => hp (congrArg Sigma.fst h)
      rw [ite_eq_right hne]
      have h1 : modeProj hL i.1 (v i) = v i := (hv_eig_p i.1 i.2).2.2
      have h2 : modeProj hL j.1 (v j) = v j := (hv_eig_p j.1 j.2).2.2
      calc inner ℂ (v i) (v j)
          = inner ℂ (modeProj hL i.1 (v i)) (modeProj hL j.1 (v j)) := by rw [h1, h2]
        _ = inner ℂ (v i) (modeProj hL i.1 (modeProj hL j.1 (v j))) :=
            modeProj_symm hL i.1 (v i) (modeProj hL j.1 (v j))
        _ = inner ℂ (v i) 0 := by rw [modeProj_orthog hL hp]
        _ = 0 := inner_zero_right _
  have hspan_orth : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    rw [Submodule.mem_bot]
    apply modeProj_complete hL
    intro p
    refine hv_ker_p p X fun k => ?_
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (show v ⟨p, k⟩ ∈ Set.range v from ⟨⟨p, k⟩, rfl⟩)) hX
  let hb : HilbertBasis ι ℂ (stateSpace Lz) := HilbertBasis.mkOfOrthogonalEqBot hv_orth hspan_orth
  have hb_eq (i : ι) : hb i = v i :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_orth hspan_orth) i
  refine ⟨ι, hCount_ι, hb, fun i => i.1, fun i => μ_p i.1 i.2, fun i => ⟨(hv_eig_p i.1 i.2).1, ?_, ?_⟩⟩
  · rw [hb_eq i]; exact (hv_eig_p i.1 i.2).2.1
  · rw [single_iff (Lp.memLp _) i.1.1 i.1.2.1]
    have h1 : modeProj hL i.1 (hb i) = hb i := by rw [hb_eq i]; exact (hv_eig_p i.1 i.2).2.2
    filter_upwards [modeProj_ae hL i.1 (hb i)] with x hx
    rw [← hx, h1]

/-- Diagonalize `D.S` inside every modal subspace `range (modeProj hL p)` and assemble
the resulting countable joint Hilbert basis of `stateSpace Lz`. -/
theorem build_stokes_joint_basis {hL : 0 < Lz} (D : StokesInverseData Lz) :
    Nonempty (StokesJointBasis Lz D) := by
  obtain ⟨ι, hCount, hb, mode, μ, hμ⟩ := exists_joint_hilbert_basis (hL := hL) D
  have heig (i : ι) :=
    stokes_eigenvector_data (hL := hL) D (mode i) (hb i) (μ i) (hb.orthonormal.1 i)
      (hμ i).1 (hμ i).2.1 (hμ i).2.2
  exact ⟨⟨ι, hCount, hb, mode, fun i => normGradL2Pipe Lz (hb i).val ^ 2,
    fun i => (heig i).1, fun i => (heig i).2.1, fun i => (heig i).2.2.1,
    fun i => (hμ i).2.2, fun i => ⟨(heig i).2.2.2.1, (heig i).2.2.2.2.1⟩,
    fun i => (heig i).2.2.2.2.2.1, fun i => (heig i).2.2.2.2.2.2⟩⟩

/-- For any `u_C ∈ InH3Pipe Lz ∩ InH10SigmaPipeC Lz` with axial-complement lift `v₀ : stateSpace Lz`,
the Stokes eigenbasis coefficients satisfy `d i * ⟨e_i, v₀⟩ = ⟨e_i, -Δ u_C⟩` and
`(I * l_i) * d i * ⟨e_i, v₀⟩ = ⟨e_i, -Δ (∂_z u_C)⟩`. -/
theorem stokes_basis_lap_coeffs {hL : 0 < Lz} {D : StokesInverseData Lz}
    (B : StokesJointBasis Lz D) {u_C : Space3 → Space3C}
    (hu3 : InH3Pipe Lz u_C) (hu10 : InH10SigmaPipeC Lz u_C)
    (v₀ : stateSpace Lz) (hv₀ : ∀ᵐ x ∂pipeMeasure Lz, v₀.val x = nonZeroAxialC Lz u_C x)
    (i : B.ι) :
    (B.d i : ℂ) * inner ℂ (B.b i) v₀ =
      inner ℂ (B.b i).val ((lap_mem hu3.1).neg.toLp (-weakLapPipe Lz u_C)) ∧
    (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) * (B.d i : ℂ) * inner ℂ (B.b i) v₀ =
      inner ℂ (B.b i).val ((lap_mem (hu3.2 2)).neg.toLp (-weakLapPipe Lz (weakDerivPipe Lz 2 u_C))) := by
  let n := (B.mode i).1
  let k := (B.mode i).2.1
  have hk : k ≠ 0 := (B.mode i).2.2
  have he_sing : ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k (B.b i).val x = (B.b i).val x :=
    (single_iff (Lp.memLp _) n k).mp (B.h_single i)
  have hu_dom : InDomainLnu Lz u_C := ⟨hu3.1, hu10⟩
  have hmode_dom : InDomainLnu Lz (vecAvg Lz n k u_C) := vecAvg_domain hL hu_dom n k
  -- Helper: `⟨e_i, vecAvg Lz n k g⟩ = ⟨e_i, g⟩`
  have hadj (g : Space3 → Space3C) (hg : MemLp g 2 (pipeMeasure Lz)) :
      (∫ x, inner ℂ ((B.b i).val x) (vecAvg Lz n k g x) ∂pipeMeasure Lz) =
      ∫ x, inner ℂ ((B.b i).val x) (g x) ∂pipeMeasure Lz := by
    rw [← vecAvg_adjoint hL (Lp.memLp _) hg n k]
    exact integral_congr_ae (he_sing.mono fun x hx => by dsimp only; rw [hx])
  -- Helper: for any `w ∈ InDomainLnu Lz`, `d i * ∫ ⟨e_i, w⟩ = ∫ ⟨e_i, -Δ w⟩`
  have hgreen_w (w : Space3 → Space3C) (hw : InDomainLnu Lz w) :
      (B.d i : ℂ) * (∫ x, inner ℂ ((B.b i).val x) (w x) ∂pipeMeasure Lz) =
      ∫ x, inner ℂ ((B.b i).val x) (-(weakLapPipe Lz w x)) ∂pipeMeasure Lz := by
    obtain ⟨p, hpH1, _, hpEq⟩ := B.h_stokes i
    have h1 : (B.d i : ℂ) * (∫ x, inner ℂ ((B.b i).val x) (w x) ∂pipeMeasure Lz) =
        ∫ x, inner ℂ ((B.d i : ℂ) • (B.b i).val x) (w x) ∂pipeMeasure Lz := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [inner_smul_left]; simp
    have h2 : (∫ x, inner ℂ ((B.d i : ℂ) • (B.b i).val x) (w x) ∂pipeMeasure Lz) =
        (∫ x, inner ℂ (-(weakLapPipe Lz (B.b i).val x)) (w x) ∂pipeMeasure Lz) +
        ∫ x, inner ℂ (weakGradPipeC Lz p x) (w x) ∂pipeMeasure Lz := by
      have i1 : Integrable (fun x => inner ℂ (-(weakLapPipe Lz (B.b i).val x)) (w x)) (pipeMeasure Lz) :=
        pipe_inner_integrable (lap_mem (B.h_dom i).1.1).neg hw.1.1.1
      have i2 : Integrable (fun x => inner ℂ (weakGradPipeC Lz p x) (w x)) (pipeMeasure Lz) :=
        pipe_inner_integrable (gradient_mem hpH1) hw.1.1.1
      rw [← integral_add i1 i2]
      exact integral_congr_ae (hpEq.mono fun x hx => by dsimp only; rw [← hx, inner_add_left])
    have hp0 : (∫ x, inner ℂ (weakGradPipeC Lz p x) (w x) ∂pipeMeasure Lz) = 0 := by
      have h0 := congrArg (starRingEnd ℂ) (weak_pressure_complex hL hw.2 hpH1)
      rw [map_zero, ← integral_conj] at h0
      exact (integral_congr_ae (ae_of_all _ fun x => (inner_conj_symm _ _).symm)).trans h0
    have hsym : (∫ x, inner ℂ (-(weakLapPipe Lz (B.b i).val x)) (w x) ∂pipeMeasure Lz) =
        ∫ x, inner ℂ ((B.b i).val x) (-(weakLapPipe Lz w x)) ∂pipeMeasure Lz := by
      have hA := congrArg (starRingEnd ℂ) (weak_lap_inner_complex hL hw (B.h_dom i).1)
      rw [← integral_conj, map_sum] at hA
      have hA' : (∫ x, inner ℂ (-(weakLapPipe Lz (B.b i).val x)) (w x) ∂pipeMeasure Lz) =
          ∑ j : Fin 3, ∫ x,
            inner ℂ (weakDerivPipe Lz j (B.b i).val x) (weakDerivPipe Lz j w x) ∂pipeMeasure Lz := by
        refine (integral_congr_ae (ae_of_all _ fun x => (inner_conj_symm _ _).symm)).trans (hA.trans ?_)
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_conj]
        exact integral_congr_ae (ae_of_all _ fun x => inner_conj_symm _ _)
      exact hA'.trans (weak_lap_inner_complex hL (B.h_dom i).1 hw).symm
    rw [h1, h2, hp0, add_zero, hsym]
  -- Relate `⟨e_i, v₀⟩` to `⟨e_i, vecAvg Lz n k u_C⟩` (axial mean vanishes at mode `k ≠ 0`)
  have hmean_mem : MemLp (axialMeanC Lz u_C) 2 (pipeMeasure Lz) := by
    have hnonz : MemLp (nonZeroAxialC Lz u_C) 2 (pipeMeasure Lz) := (Lp.memLp v₀.val).ae_eq hv₀
    have heq : axialMeanC Lz u_C = fun x => u_C x - nonZeroAxialC Lz u_C x := by
      funext x; simp [nonZeroAxialC]
    rw [heq]; exact hu3.1.1.1.sub hnonz
  have hmean_zero : ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k (axialMeanC Lz u_C) x = 0 := by
    -- `axialMeanC Lz u_C` is independent of `z`, so its `k ≠ 0` axial Fourier mode vanishes!
    filter_upwards with x
    ext c
    rw [vecAvg_apply]
    apply Finset.sum_eq_zero
    intro α _
    have h0 : modeAvg Lz (Frame.vector.comp (vecComp (axialMeanC Lz u_C)) α) (n + spin α) k x = 0 := by
      rw [modeAvg_split]
      suffices h : torusAvg Lz (fun θ z =>
          Frame.vector.comp (vecComp (axialMeanC Lz u_C)) α (probe x θ z) * cylWave Lz (n + spin α) k (θ, z)) = 0 by
        rw [h, mul_zero]
      unfold torusAvg
      suffices h : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ z in Ioo (0 : ℝ) Lz,
          Frame.vector.comp (vecComp (axialMeanC Lz u_C)) α (probe x θ z) *
            cylWave Lz (n + spin α) k (θ, z) = 0 by
        rw [h, smul_zero]
      apply integral_eq_zero_of_ae
      filter_upwards with θ
      have hindep (z : ℝ) : axialMeanC Lz u_C (probe x θ z) = axialMeanC Lz u_C (probe x θ 0) := by
        have h0 : probe x θ z 0 = probe x θ 0 0 := by simp [probe_linear, basis3]
        have h1 : probe x θ z 1 = probe x θ 0 1 := by simp [probe_linear, basis3]
        unfold axialMeanC; rw [h0, h1]
      have hcw (z : ℝ) : cylWave Lz (n + spin α) k (θ, z) =
          Complex.exp (-Complex.I * (((n + spin α : ℤ) : ℝ) * θ : ℝ)) *
          Complex.exp (Complex.I * ((axialWave Lz (-k) * z : ℝ) : ℂ)) := by
        unfold cylWave
        rw [← Complex.exp_add]; congr 1
        have hneg : axialWave Lz (-k) = -axialWave Lz k := by unfold axialWave; push_cast; ring
        rw [hneg]; push_cast; ring
      have heq : (fun z => Frame.vector.comp (vecComp (axialMeanC Lz u_C)) α (probe x θ z) *
          cylWave Lz (n + spin α) k (θ, z)) = fun z =>
          (Frame.vector.comp (vecComp (axialMeanC Lz u_C)) α (probe x θ 0) *
            Complex.exp (-Complex.I * (((n + spin α : ℤ) : ℝ) * θ : ℝ))) *
          Complex.exp (Complex.I * ((axialWave Lz (-k) * z : ℝ) : ℂ)) := by
        funext z
        simp only [Frame.comp, vecComp, hindep z, hcw z]
        ring
      rw [heq, integral_const_mul, phase_mean hL (neg_ne_zero.mpr hk), mul_zero]
      rfl
    rw [h0, mul_zero]
  have hv₀_eq : inner ℂ (B.b i) v₀ =
      ∫ x, inner ℂ ((B.b i).val x) (vecAvg Lz n k u_C x) ∂pipeMeasure Lz := by
    change inner ℂ (B.b i).val v₀.val = _
    rw [L2.inner_def, integral_congr_ae (hv₀.mono fun x hx => by rw [hx]),
      ← hadj (nonZeroAxialC Lz u_C) ((Lp.memLp v₀.val).ae_eq hv₀)]
    apply integral_congr_ae
    have hlin := vecAvg_linear hu3.1.1.1 hmean_mem 1 (-1) n k
    have hnz : nonZeroAxialC Lz u_C = (1 : ℂ) • u_C + (-1 : ℂ) • axialMeanC Lz u_C := by
      funext x; simp [nonZeroAxialC, sub_eq_add_neg]
    filter_upwards [hlin, hmean_zero] with x h1 h2
    rw [hnz, h1, one_smul, neg_one_smul, h2, neg_zero, add_zero]
  constructor
  · rw [hv₀_eq, hgreen_w (vecAvg Lz n k u_C) hmode_dom]
    rw [L2.inner_def]
    refine (integral_congr_ae ((vecAvg_lap hL hu3.1 n k).mono fun x hx => by rw [hx])).trans ?_
    have hneg_avg : ∀ᵐ x ∂pipeMeasure Lz, -vecAvg Lz n k (weakLapPipe Lz u_C) x =
        vecAvg Lz n k (-weakLapPipe Lz u_C) x := by
      filter_upwards [vecAvg_linear (lap_mem hu3.1) (lap_mem hu3.1) (-1) 0 n k] with x hx
      simpa only [zero_smul, add_zero, neg_one_smul] using hx.symm
    refine (integral_congr_ae (hneg_avg.mono fun x hx => by rw [hx])).trans ?_
    rw [hadj (-weakLapPipe Lz u_C) (lap_mem hu3.1).neg]
    exact integral_congr_ae ((lap_mem hu3.1).neg.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  · let w_dz := (Complex.I * (axialWave Lz k : ℂ)) • vecAvg Lz n k u_C
    have hw_dz_dom : InDomainLnu Lz w_dz := by
      simpa only [zero_smul, add_zero] using hmode_dom.mix hL hmode_dom (Complex.I * (axialWave Lz k : ℂ)) 0
    have hw_dz_eq : ∀ᵐ x ∂pipeMeasure Lz, w_dz x = vecAvg Lz n k (weakDerivPipe Lz 2 u_C) x :=
      ((vecAvg_dz hL (hu3.1.1.weak 2) n k).2).mono fun _ h => h.symm
    have hmul : (Complex.I * (axialWave Lz k : ℂ)) * (B.d i : ℂ) * inner ℂ (B.b i) v₀ =
        (B.d i : ℂ) * ∫ x, inner ℂ ((B.b i).val x) (w_dz x) ∂pipeMeasure Lz := by
      rw [hv₀_eq, mul_comm (Complex.I * (axialWave Lz k : ℂ)) (B.d i : ℂ), mul_assoc]
      congr 1
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [w_dz, inner_smul_right])
    rw [hmul, hgreen_w w_dz hw_dz_dom]
    have hlap_eq : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz w_dz x =
        vecAvg Lz n k (weakLapPipe Lz (weakDerivPipe Lz 2 u_C)) x := by
      have h1 : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz w_dz x =
          weakLapPipe Lz (vecAvg Lz n k (weakDerivPipe Lz 2 u_C)) x := by
        have h_wd (j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz j w_dz x =
            weakDerivPipe Lz j (vecAvg Lz n k (weakDerivPipe Lz 2 u_C)) x :=
          weak_unique hL (hw_dz_dom.1.1.weak j)
            (weak_congr ((vecAvg_h1 hL (hu3.2 2).1 n k).weak j) (hw_dz_eq.mono fun _ h => h.symm)
              (ae_of_all _ fun _ => rfl))
        have h_wd2 (j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
            weakDerivPipe Lz j (weakDerivPipe Lz j w_dz) x =
            weakDerivPipe Lz j (weakDerivPipe Lz j (vecAvg Lz n k (weakDerivPipe Lz 2 u_C))) x :=
          weak_unique hL ((hw_dz_dom.1.2 j).weak j)
            (weak_congr (((vecAvg_h2 hL (hu3.2 2) n k).2 j).weak j) ((h_wd j).mono fun _ h => h.symm)
              (ae_of_all _ fun _ => rfl))
        filter_upwards [ae_all_iff.mpr h_wd2] with x hx
        unfold weakLapPipe; exact Finset.sum_congr rfl fun j _ => hx j
      filter_upwards [h1, vecAvg_lap hL (hu3.2 2) n k] with x e1 e2 using e1.trans e2
    rw [L2.inner_def]
    refine (integral_congr_ae (hlap_eq.mono fun x hx => by rw [hx])).trans ?_
    have hneg_avg : ∀ᵐ x ∂pipeMeasure Lz, -vecAvg Lz n k (weakLapPipe Lz (weakDerivPipe Lz 2 u_C)) x =
        vecAvg Lz n k (-weakLapPipe Lz (weakDerivPipe Lz 2 u_C)) x := by
      filter_upwards [vecAvg_linear (lap_mem (hu3.2 2)) (lap_mem (hu3.2 2)) (-1) 0 n k] with x hx
      simpa only [zero_smul, add_zero, neg_one_smul] using hx.symm
    refine (integral_congr_ae (hneg_avg.mono fun x hx => by rw [hx])).trans ?_
    rw [hadj (-weakLapPipe Lz (weakDerivPipe Lz 2 u_C)) (lap_mem (hu3.2 2)).neg]
    exact integral_congr_ae ((lap_mem (hu3.2 2)).neg.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])

end JointBasis

end PipePoiseuille
