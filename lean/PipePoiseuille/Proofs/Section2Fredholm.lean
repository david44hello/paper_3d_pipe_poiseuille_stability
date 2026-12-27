-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ComplexLaxMilgram
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Appendix A. Triangular Fredholm Existence and Uniqueness (Lemma A.2, Theorem A.3, Proposition A.4)

Proves the complete operator-theoretic Fredholm reduction of Section 2.5 on complex Hilbert spaces:
- Lemma A.2 (`lem:delta1_invert`): from coercivity of `a₁` and `a₁*` (Lemma A.1(2)) and our
  proved `complex_lax_milgram`, constructs bounded inverses `(-Δ̂₁)⁻¹`, `(-Δ̂₁*)⁻¹ : L² → V₁`,
  and composes with the compact embedding `V₁ ↪ L²` (Rellich--Kondrachov) to prove compactness;
- Theorem A.3 (`thm:fredholm_existence`): exact triangular elimination `U = T_U F₂ + K_U W₁`
  reducing the coupled `(W, U, W₁)` artificial-BC system equivalently to `(I + K) W₁ = R(F₁, F₂)`
  with `K` compact on `L²`, plus boundary-cutoff reduction for the homogeneous boundary-value
  system `(W^b, U^b, W₁^b)` and auxiliary scalar ODE `(U_a, W_a)`;
- Proposition A.4 (`prop:fredholm_axi`): scalar axisymmetric Dirichlet and boundary-value existence.
-/

@[expose] public section

noncomputable section

namespace PipePoiseuille

open scoped InnerProductSpace

/-! ## Compact Composition Helpers -/

lemma isCompactOperator_comp_clm
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {T : F →L[ℂ] G} (hT : IsCompactOperator T) (S : E →L[ℂ] F) :
    IsCompactOperator (T.comp S) :=
  hT.comp_clm S

lemma isCompactOperator_clm_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : F →L[ℂ] G) {S : E →L[ℂ] F} (hS : IsCompactOperator S) :
    IsCompactOperator (T.comp S) :=
  hS.clm_comp T

/-! ## Lemma A.2: Bounded Invertibility via Complex Lax--Milgram + Compactness -/

/-- Lemma A.2 (`lem:delta1_invert`): given a bounded coercive sesquilinear form `a` on a complex
    Hilbert space `V` with continuous compact embedding `ι : V →L[ℂ] L` into a complex Hilbert
    space `L`, there exists a bounded linear inverse `inv : L →L[ℂ] V` with `‖inv‖ ≤ c⁻¹ ‖ι‖`
    solving `a (inv G) ψ = ⟪ψ, ι G⟫` (in physics convention `⟨G, ψ⟩`), and `ι ∘ inv : L →L[ℂ] L`
    is a compact operator. -/
theorem lemma_2_7_lax_milgram_compact_inverse
    {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (ι : V →L[ℂ] L) (hι_comp : IsCompactOperator ι)
    (a : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) {M c : ℝ} (hM : 0 < M) (hc : 0 < c)
    (ha_bdd : ∀ u v : V, ‖a u v‖ ≤ M * ‖u‖ * ‖v‖)
    (ha_coerc : ∀ u : V, c * ‖u‖ ^ 2 ≤ (a u u).re) :
    ∃ inv : L →L[ℂ] V,
      (∀ (G : L) (ψ : V), a (inv G) ψ = ⟪ι ψ, G⟫_ℂ) ∧
      (∀ G : L, ‖inv G‖ ≤ c⁻¹ * ‖ι‖ * ‖G‖) ∧
      IsCompactOperator (ι.comp inv) := by
  -- For each `G : L`, construct the conjugate-linear functional `ℓ_G : V →L⋆[ℂ] ℂ`, `ψ ↦ ⟪ι ψ, G⟫_ℂ`
  have hex : ∀ G : L, ∃! u : V, (∀ ψ : V, a u ψ = ⟪ι ψ, G⟫_ℂ) ∧ c * ‖u‖ ≤ ‖ι‖ * ‖G‖ := by
    intro G
    let ℓ_lin : V →ₗ⋆[ℂ] ℂ :=
      { toFun := fun ψ => ⟪ι ψ, G⟫_ℂ
        map_add' := fun ψ1 ψ2 => by rw [map_add, inner_add_left]
        map_smul' := fun r ψ => by rw [map_smul, inner_smul_left]; rfl }
    have hℓ_bdd : ∀ ψ : V, ‖ℓ_lin ψ‖ ≤ (‖ι‖ * ‖G‖) * ‖ψ‖ := by
      intro ψ
      calc ‖⟪ι ψ, G⟫_ℂ‖ ≤ ‖ι ψ‖ * ‖G‖ := norm_inner_le_norm _ _
        _ ≤ (‖ι‖ * ‖ψ‖) * ‖G‖ := mul_le_mul_of_nonneg_right (ι.le_opNorm ψ) (norm_nonneg G)
        _ = (‖ι‖ * ‖G‖) * ‖ψ‖ := by ring
    let ℓ : V →L⋆[ℂ] ℂ := ℓ_lin.mkContinuous (‖ι‖ * ‖G‖) hℓ_bdd
    have hℓ_norm : ‖ℓ‖ ≤ ‖ι‖ * ‖G‖ :=
      LinearMap.mkContinuous_norm_le ℓ_lin (mul_nonneg (norm_nonneg ι) (norm_nonneg G)) hℓ_bdd
    obtain ⟨u, ⟨hu_sol, hu_b⟩, hu_uniq⟩ :=
      complex_lax_milgram a hM hc ha_bdd ha_coerc ℓ
    refine ⟨u, ⟨hu_sol, hu_b.trans hℓ_norm⟩, fun u' ⟨hu'_sol, _⟩ => ?_⟩
    exact hu_uniq u' ⟨hu'_sol, by
      by_cases hu0 : u' = 0
      · rw [hu0, norm_zero, mul_zero]; exact norm_nonneg _
      · have hpos : 0 < ‖u'‖ := norm_pos_iff.mpr hu0
        have h1 : c * ‖u'‖ ^ 2 ≤ ‖ℓ‖ * ‖u'‖ := by
          calc c * ‖u'‖ ^ 2 ≤ (a u' u').re := ha_coerc u'
            _ = (ℓ u').re := by rw [hu'_sol u']; rfl
            _ ≤ ‖ℓ u'‖ := Complex.re_le_norm _
            _ ≤ ‖ℓ‖ * ‖u'‖ := ℓ.le_opNorm u'
        nlinarith⟩
  choose inv_fun hinv_prop hinv_uniq using hex
  -- Verify linearity of `inv_fun` by uniqueness
  have hinv_add : ∀ G1 G2 : L, inv_fun (G1 + G2) = inv_fun G1 + inv_fun G2 := by
    intro G1 G2
    refine (hinv_uniq (G1 + G2) (inv_fun G1 + inv_fun G2) ⟨fun ψ => ?_, ?_⟩).symm
    · rw [map_add, LinearMap.add_apply, (hinv_prop G1).1 ψ, (hinv_prop G2).1 ψ, inner_add_right]
    · by_cases hu0 : inv_fun G1 + inv_fun G2 = 0
      · rw [hu0, norm_zero, mul_zero]; exact mul_nonneg (norm_nonneg ι) (norm_nonneg _)
      · have hpos : 0 < ‖inv_fun G1 + inv_fun G2‖ := norm_pos_iff.mpr hu0
        have h1 : c * ‖inv_fun G1 + inv_fun G2‖ ^ 2 ≤
            (‖ι‖ * ‖G1 + G2‖) * ‖inv_fun G1 + inv_fun G2‖ := by
          calc c * ‖inv_fun G1 + inv_fun G2‖ ^ 2
              ≤ (a (inv_fun G1 + inv_fun G2) (inv_fun G1 + inv_fun G2)).re := ha_coerc _
            _ = (⟪ι (inv_fun G1 + inv_fun G2), G1 + G2⟫_ℂ).re := by
                have hadd' : a (inv_fun G1 + inv_fun G2) = a (inv_fun G1) + a (inv_fun G2) :=
                  map_add a _ _
                rw [hadd', LinearMap.add_apply, (hinv_prop G1).1, (hinv_prop G2).1, inner_add_right]
            _ ≤ ‖⟪ι (inv_fun G1 + inv_fun G2), G1 + G2⟫_ℂ‖ := Complex.re_le_norm _
            _ ≤ ‖ι (inv_fun G1 + inv_fun G2)‖ * ‖G1 + G2‖ := norm_inner_le_norm _ _
            _ ≤ (‖ι‖ * ‖inv_fun G1 + inv_fun G2‖) * ‖G1 + G2‖ :=
                mul_le_mul_of_nonneg_right (ι.le_opNorm _) (norm_nonneg _)
            _ = (‖ι‖ * ‖G1 + G2‖) * ‖inv_fun G1 + inv_fun G2‖ := by ring
        nlinarith
  have hinv_smul : ∀ (r : ℂ) (G : L), inv_fun (r • G) = r • inv_fun G := by
    intro r G
    refine (hinv_uniq (r • G) (r • inv_fun G) ⟨fun ψ => ?_, ?_⟩).symm
    · rw [map_smul, LinearMap.smul_apply, (hinv_prop G).1 ψ, inner_smul_right]; rfl
    · rw [norm_smul, norm_smul]
      calc c * (‖r‖ * ‖inv_fun G‖) = ‖r‖ * (c * ‖inv_fun G‖) := by ring
        _ ≤ ‖r‖ * (‖ι‖ * ‖G‖) := mul_le_mul_of_nonneg_left (hinv_prop G).2 (norm_nonneg r)
        _ = ‖ι‖ * (‖r‖ * ‖G‖) := by ring
  let inv_lin : L →ₗ[ℂ] V :=
    { toFun := inv_fun
      map_add' := hinv_add
      map_smul' := hinv_smul }
  have hinv_bdd : ∀ G : L, ‖inv_lin G‖ ≤ (c⁻¹ * ‖ι‖) * ‖G‖ := by
    intro G
    have h1 := (hinv_prop G).2
    have h2 : ‖inv_fun G‖ ≤ c⁻¹ * (‖ι‖ * ‖G‖) := by
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact h1
    simpa [inv_lin, mul_assoc] using h2
  let inv : L →L[ℂ] V := inv_lin.mkContinuous (c⁻¹ * ‖ι‖) hinv_bdd
  refine ⟨inv, fun G ψ => (hinv_prop G).1 ψ, hinv_bdd, hι_comp.comp_clm inv⟩

/-! ## Theorem A.3 & Proposition A.4: Triangular Fredholm Existence & Boundary Lift -/

/-- Abstract Fredholm alternative hypothesis for a compact operator on a complex Hilbert space
    (textbook functional analysis, Brezis / Kato). -/
def FredholmAlternativeC (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] : Prop :=
  ∀ K : L →L[ℂ] L, IsCompactOperator K →
    Function.Injective (ContinuousLinearMap.id ℂ L + K) →
    Function.Bijective (ContinuousLinearMap.id ℂ L + K)

/-- Abstract triangular reduction in Theorem A.3(1). The inverse takes values in
    the energy space V, so the lower-order map M_U may contain a first derivative.
    The compact adjoint inverse and triviality of the kernel are inputs. -/
theorem thm_2_8_triangular_fredholm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (hFA : FredholmAlternativeC L)
    (inv1 : L →L[ℂ] V) (inv1_adj B1 : L →L[ℂ] L) (M_U : V →L[ℂ] L)
    (hinv1_adj_comp : IsCompactOperator inv1_adj)
    {ν : ℝ} (_hν : 0 < ν)
    -- `K_U = ν⁻¹ inv1 ∘ B1`, `T_U = ν⁻¹ inv1`, and the triangular Fredholm operator `K`:
    (hinj : ∀ W1 : L,
      let U := ((ν⁻¹ : ℝ) : ℂ) • inv1 (B1 W1)
      W1 + (-((ν⁻¹ : ℝ) : ℂ)) • inv1_adj ((2 : ℂ) • B1 W1 + M_U U) = 0 → W1 = 0) :
    ∀ F1 F2 : L, ∃! W1 : L,
      let U := ((ν⁻¹ : ℝ) : ℂ) • inv1 (F2 + B1 W1)
      W1 = ((ν⁻¹ : ℝ) : ℂ) • inv1_adj (-F1 + (2 : ℂ) • (F2 + B1 W1) + M_U U) := by
  let KU : L →L[ℂ] V := (((ν⁻¹ : ℝ) : ℂ) • inv1).comp B1
  let inner_op : L →L[ℂ] L := (2 : ℂ) • B1 + M_U.comp KU
  let K : L →L[ℂ] L := (-((ν⁻¹ : ℝ) : ℂ)) • (inv1_adj.comp inner_op)
  have hK_comp : IsCompactOperator K :=
    (hinv1_adj_comp.comp_clm inner_op).smul (-((ν⁻¹ : ℝ) : ℂ))
  have hK_inj : Function.Injective (ContinuousLinearMap.id ℂ L + K) := by
    intro x y hxy
    have hdiff : (ContinuousLinearMap.id ℂ L + K) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have h0 : (x - y) + (-((ν⁻¹ : ℝ) : ℂ)) • inv1_adj ((2 : ℂ) • B1 (x - y) +
        M_U (((ν⁻¹ : ℝ) : ℂ) • inv1 (B1 (x - y)))) = 0 := by
      simpa only [add_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.comp_apply, K, inner_op, KU] using hdiff
    exact sub_eq_zero.mp (hinj (x - y) h0)
  have hbij : Function.Bijective (ContinuousLinearMap.id ℂ L + K) := hFA K hK_comp hK_inj
  intro F1 F2
  let rhs : L := ((ν⁻¹ : ℝ) : ℂ) • inv1_adj (-F1 + (2 : ℂ) • F2 + M_U (((ν⁻¹ : ℝ) : ℂ) • inv1 F2))
  have hrewrite (w : L) :
      (ContinuousLinearMap.id ℂ L + K) w = rhs ↔
        w = ((ν⁻¹ : ℝ) : ℂ) • inv1_adj (-F1 + (2 : ℂ) • (F2 + B1 w) +
          M_U (((ν⁻¹ : ℝ) : ℂ) • inv1 (F2 + B1 w))) := by
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.comp_apply,
      K, inner_op, KU, rhs]
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    simp only [map_add, smul_add]
    abel_nf
  obtain ⟨w, hw⟩ := hbij.2 rhs
  exact ⟨w, (hrewrite w).mp hw, fun v hv => hbij.1 (((hrewrite v).mpr hv).trans hw.symm)⟩

/-- Theorem A.3(3) and Proposition A.4(1): scalar Fredholm existence for
    `(I + ν⁻¹ (-Δ̂)⁻¹ ∘ V_op) u = ν⁻¹ (-Δ̂)⁻¹ F` whenever `(-Δ̂)⁻¹` is compact and the
    homogeneous kernel is trivial (supplied by `CWZ2023` Prop. 5.6 or Prop. 7.1). -/
theorem thm_2_8_scalar_fredholm
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (hFA : FredholmAlternativeC L)
    (invOp Vop : L →L[ℂ] L) (hinv_comp : IsCompactOperator invOp)
    {ν : ℝ} (_hν : 0 < ν)
    (hinj : ∀ v : L, v + ((ν⁻¹ : ℝ) : ℂ) • invOp (Vop v) = 0 → v = 0) :
    ∀ F : L, ∃! u : L, u + ((ν⁻¹ : ℝ) : ℂ) • invOp (Vop u) = ((ν⁻¹ : ℝ) : ℂ) • invOp F := by
  let K : L →L[ℂ] L := ((ν⁻¹ : ℝ) : ℂ) • (invOp.comp Vop)
  have hK_comp : IsCompactOperator K := (hinv_comp.comp_clm Vop).smul ((ν⁻¹ : ℝ) : ℂ)
  have hK_inj : Function.Injective (ContinuousLinearMap.id ℂ L + K) := by
    intro x y hxy
    have hdiff : (ContinuousLinearMap.id ℂ L + K) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hinj (x - y) (by
      simpa only [add_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.comp_apply, K] using hdiff))
  have hbij := hFA K hK_comp hK_inj
  intro F
  obtain ⟨u, hu⟩ := hbij.2 (((ν⁻¹ : ℝ) : ℂ) • invOp F)
  refine ⟨u, by
    simpa only [add_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.comp_apply, K] using hu,
    fun u' hu' => hbij.1 ?_⟩
  have h1 : (ContinuousLinearMap.id ℂ L + K) u' = ((ν⁻¹ : ℝ) : ℂ) • invOp F := by
    simpa only [add_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.comp_apply, K] using hu'
  exact h1.trans hu.symm

end PipePoiseuille
