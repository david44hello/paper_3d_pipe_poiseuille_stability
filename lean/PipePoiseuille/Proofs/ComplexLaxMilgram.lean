-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Complex Lax--Milgram Theorem (Used in Lemma A.2 / Theorem A.3)

Self-contained proof of the complex Lax--Milgram theorem on any complex Hilbert space `V`
from Mathlib's Riesz representation (`InnerProductSpace.toDual`) and Banach fixed-point
theorem (`ContractingWith.exists_fixedPoint`), with zero external axioms.
-/

@[expose] public section

namespace PipePoiseuille

open scoped InnerProductSpace

/-- Complex Lax--Milgram theorem: if `B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` (linear in the first slot,
    conjugate-linear in the second, matching `a₁(φ, ψ) = ⟨∂_r φ, ∂_r ψ⟩ + ...`) is bounded
    by `M > 0` and coercive with constant `c > 0`, then for every bounded conjugate-linear
    functional `ℓ : V →L⋆[ℂ] ℂ` there exists a unique `u : V` with `∀ v, B u v = ℓ v`
    and `c * ‖u‖ ≤ ‖ℓ‖`. -/
theorem complex_lax_milgram
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) {M c : ℝ} (hM : 0 < M) (hc : 0 < c)
    (hB_bdd : ∀ u v : V, ‖B u v‖ ≤ M * ‖u‖ * ‖v‖)
    (hB_coerc : ∀ u : V, c * ‖u‖ ^ 2 ≤ (B u u).re)
    (ℓ : V →L⋆[ℂ] ℂ) :
    ∃! u : V, (∀ v : V, B u v = ℓ v) ∧ c * ‖u‖ ≤ ‖ℓ‖ := by
  by_cases hV : ∃ u : V, u ≠ 0
  swap
  · push Not at hV
    refine ⟨0, ⟨fun v => by rw [hV v, map_zero, map_zero], by simp [norm_nonneg]⟩,
      fun u' _ => hV u'⟩
  -- Note: Mathlib's `⟪x, y⟫_ℂ` is conjugate-linear in the first slot and linear in the second.
  -- So `v ↦ starRingEnd ℂ (B u v)` is a continuous linear functional `V →L[ℂ] ℂ`, represented
  -- via Riesz (`InnerProductSpace.toDual ℂ V`) by a vector `A u : V` with
  -- `⟪A u, v⟫_ℂ = starRingEnd ℂ (B u v)`, i.e. `⟪v, A u⟫_ℂ = B u v`.
  have hB_clm : ∀ u : V, ∃ w : V, ∀ v : V, ⟪v, w⟫_ℂ = B u v := by
    intro u
    let f : V →ₗ[ℂ] ℂ :=
      { toFun := fun v => starRingEnd ℂ (B u v)
        map_add' := fun v1 v2 => by simp [map_add]
        map_smul' := fun r v => by simp [mul_comm] }
    let fc : V →L[ℂ] ℂ := f.mkContinuous (M * ‖u‖) (fun v => by simpa [f] using hB_bdd u v)
    refine ⟨(InnerProductSpace.toDual ℂ V).symm fc, fun v => ?_⟩
    have h1 : ⟪(InnerProductSpace.toDual ℂ V).symm fc, v⟫_ℂ = fc v :=
      InnerProductSpace.toDual_symm_apply
    have h2 : ⟪v, (InnerProductSpace.toDual ℂ V).symm fc⟫_ℂ = starRingEnd ℂ (fc v) := by
      rw [← inner_conj_symm, h1]
    rw [h2]
    change starRingEnd ℂ (starRingEnd ℂ (B u v)) = B u v
    simp
  choose A hA using hB_clm
  -- Likewise represent `ℓ` by `z : V` with `⟪v, z⟫_ℂ = ℓ v`.
  have hℓ_rep : ∃ z : V, ∀ v : V, ⟪v, z⟫_ℂ = ℓ v := by
    let f : V →ₗ[ℂ] ℂ :=
      { toFun := fun v => starRingEnd ℂ (ℓ v)
        map_add' := fun v1 v2 => by simp [map_add]
        map_smul' := fun r v => by simp }
    let fc : V →L[ℂ] ℂ := f.mkContinuous ‖ℓ‖ (fun v => by
      simpa [f] using ℓ.le_opNorm v)
    refine ⟨(InnerProductSpace.toDual ℂ V).symm fc, fun v => ?_⟩
    have h1 : ⟪(InnerProductSpace.toDual ℂ V).symm fc, v⟫_ℂ = fc v :=
      InnerProductSpace.toDual_symm_apply
    have h2 : ⟪v, (InnerProductSpace.toDual ℂ V).symm fc⟫_ℂ = starRingEnd ℂ (fc v) := by
      rw [← inner_conj_symm, h1]
    rw [h2]
    change starRingEnd ℂ (starRingEnd ℂ (ℓ v)) = ℓ v
    simp
  obtain ⟨z, hz⟩ := hℓ_rep
  -- Linearity and bounds for `A`
  have hA_sub : ∀ u1 u2 : V, A (u1 - u2) = A u1 - A u2 := by
    intro u1 u2
    apply ext_inner_left ℂ
    intro v
    rw [inner_sub_right, hA, hA, hA, map_sub]
    rfl
  have hA_norm : ∀ u : V, ‖A u‖ ≤ M * ‖u‖ := by
    intro u
    by_cases hAu : A u = 0
    · rw [hAu, norm_zero]; positivity
    · have h1 : ‖A u‖ ^ 2 ≤ M * ‖u‖ * ‖A u‖ := by
        have hre : ‖A u‖ ^ 2 = (⟪A u, A u⟫_ℂ).re := by
          rw [inner_self_eq_norm_sq_to_K]
          change ‖A u‖ ^ 2 = (((‖A u‖ : ℂ) ^ 2)).re
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hre, hA u (A u)]
        exact (Complex.re_le_norm _).trans (hB_bdd u (A u))
      have hpos : 0 < ‖A u‖ := norm_pos_iff.mpr hAu
      nlinarith
  have hA_coerc : ∀ u : V, c * ‖u‖ ^ 2 ≤ (⟪u, A u⟫_ℂ).re := by
    intro u
    rw [hA u u]
    exact hB_coerc u
  have hcM : c ≤ M := by
    obtain ⟨u, hu⟩ := hV
    have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have h1 := hA_coerc u
    have h2 : (⟪u, A u⟫_ℂ).re ≤ M * ‖u‖ ^ 2 := by
      calc (⟪u, A u⟫_ℂ).re ≤ ‖⟪u, A u⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖A u‖ := norm_inner_le_norm u (A u)
        _ ≤ ‖u‖ * (M * ‖u‖) := by gcongr; exact hA_norm u
        _ = M * ‖u‖ ^ 2 := by ring
    nlinarith
  -- Choose contraction step `t = c / M^2 > 0` and map `T u = u - t • (A u - z)`
  let t : ℝ := c / (M ^ 2)
  have ht : 0 < t := by positivity
  let T : V → V := fun u => u - (t : ℂ) • (A u - z)
  have hK_nonneg : 0 ≤ 1 - c ^ 2 / M ^ 2 := by
    have h1 : c ^ 2 ≤ M ^ 2 := by nlinarith
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    rw [sub_nonneg, div_le_one hM2]
    exact h1
  have hK_lt_one : Real.sqrt (1 - c ^ 2 / M ^ 2) < 1 := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have hpos : 0 < c ^ 2 / M ^ 2 := by positivity
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  let K : NNReal := ⟨Real.sqrt (1 - c ^ 2 / M ^ 2), Real.sqrt_nonneg _⟩
  have hK_lt : K < 1 := hK_lt_one
  have hT_lip : ContractingWith K T := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u1 u2 => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T u1 - T u2 = (u1 - u2) - (t : ℂ) • A (u1 - u2) := by
      simp only [T]
      rw [hA_sub]
      module
    rw [hdiff]
    set w := u1 - u2
    have hsq : ‖w - (t : ℂ) • A w‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖w‖ ^ 2 := by
      have hexp : ‖w - (t : ℂ) • A w‖ ^ 2 =
          ‖w‖ ^ 2 - 2 * t * (⟪w, A w⟫_ℂ).re + t ^ 2 * ‖A w‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ)]
        have hsmul : ‖(t : ℂ) • A w‖ ^ 2 = t ^ 2 * ‖A w‖ ^ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_pow]
        have hre : RCLike.re ⟪w, (t : ℂ) • A w⟫_ℂ = t * (⟪w, A w⟫_ℂ).re := by
          change (⟪w, (t : ℂ) • A w⟫_ℂ).re = t * (⟪w, A w⟫_ℂ).re
          rw [inner_smul_right]
          simp [Complex.mul_re]
        rw [hsmul, hre]
        ring
      rw [hexp]
      have hKsq : (K : ℝ) ^ 2 = 1 - c ^ 2 / M ^ 2 := Real.sq_sqrt hK_nonneg
      rw [hKsq]
      have h1 := hA_coerc w
      have h2 : ‖A w‖ ^ 2 ≤ M ^ 2 * ‖w‖ ^ 2 := by
        have := hA_norm w
        have h0 : 0 ≤ ‖A w‖ := norm_nonneg _
        nlinarith
      have hstep : -2 * t * (⟪w, A w⟫_ℂ).re + t ^ 2 * ‖A w‖ ^ 2 ≤
          -2 * t * (c * ‖w‖ ^ 2) + t ^ 2 * (M ^ 2 * ‖w‖ ^ 2) := by
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith
      have halg : ‖w‖ ^ 2 + (-2 * t * (c * ‖w‖ ^ 2) + t ^ 2 * (M ^ 2 * ‖w‖ ^ 2)) =
          (1 - c ^ 2 / M ^ 2) * ‖w‖ ^ 2 := by
        dsimp only [t]
        field_simp [hM.ne']
        ring
      linarith
    have hle := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq K.coe_nonneg, Real.sqrt_sq (norm_nonneg _)] at hle
  -- Banach fixed point!
  obtain ⟨u, hTu, _, _⟩ := hT_lip.exists_fixedPoint 0 (by simp)
  have hAu_eq : A u = z := by
    have h0 : (t : ℂ) • (A u - z) = 0 := sub_eq_self.mp hTu
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left htC)
  have hu_sol : ∀ v : V, B u v = ℓ v := by
    intro v
    rw [← hA u v, hAu_eq, hz v]
  have hu_bound : c * ‖u‖ ≤ ‖ℓ‖ := by
    by_cases hu0 : u = 0
    · rw [hu0, norm_zero, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have h1 : c * ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ := by
        calc c * ‖u‖ ^ 2 ≤ (B u u).re := hB_coerc u
          _ = (ℓ u).re := by rw [hu_sol u]
          _ ≤ ‖ℓ u‖ := Complex.re_le_norm _
          _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u
      nlinarith
  refine ⟨u, ⟨hu_sol, hu_bound⟩, ?_⟩
  intro u' ⟨hu'_sol, _⟩
  have hdiff : c * ‖u' - u‖ ^ 2 ≤ 0 := by
    have hzero : B (u' - u) (u' - u) = 0 := by
      have h1 : B (u' - u) = B u' - B u := map_sub B u' u
      rw [h1, LinearMap.sub_apply, hu'_sol, hu_sol, sub_self]
    have := hB_coerc (u' - u)
    rw [hzero, Complex.zero_re] at this
    exact this
  have hnorm0 : ‖u' - u‖ = 0 := by
    have hsq0 : ‖u' - u‖ ^ 2 ≤ 0 := by nlinarith
    have hsq_eq : ‖u' - u‖ ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq_eq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end PipePoiseuille
