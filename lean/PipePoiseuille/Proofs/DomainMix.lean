-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.SolenoidalMix
public import PipePoiseuille.Proofs.TestDerivatives
public import PipePoiseuille.Proofs.OrbitTransfer

/-!
# Complex linearity of the no-slip domain
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {u v : Space3 → Space3C}

lemma InH1Pipe.sub (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) :
    InH1Pipe Lz (u - v) := by
  simpa [sub_eq_add_neg] using hu.mix hv 1 (-1)

lemma value_le_H1 (Lz : ℝ) (u : Space3 → Space3C) :
    normL2Pipe Lz u ≤ normH1Pipe Lz u :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma derivative_le_H1 (Lz : ℝ) (u : Space3 → Space3C) (i : Fin 3) :
    normL2Pipe Lz (weakDerivPipe Lz i u) ≤ normH1Pipe Lz u := by
  have h : normL2Pipe Lz (weakDerivPipe Lz i u) ≤ normGradL2Pipe Lz u :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => normL2Pipe Lz (weakDerivPipe Lz j u) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact h.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

lemma linear_norm_bound (hu : MemLp u 2 (pipeMeasure Lz)) (hv : MemLp v 2 (pipeMeasure Lz))
    (a b : ℂ) {f : Space3 → Space3C}
    (he : ∀ᵐ x ∂pipeMeasure Lz, f x = a • u x + b • v x) :
    normL2Pipe Lz f ≤ ‖a‖ * normL2Pipe Lz u + ‖b‖ * normL2Pipe Lz v := by
  let U := hu.toLp u
  let V := hv.toLp v
  have hp : ∀ᵐ x ∂pipeMeasure Lz, (a • U + b • V) x = f x := by
    filter_upwards [he,Lp.coeFn_add (a • U) (b • V),Lp.coeFn_smul a U,Lp.coeFn_smul b V,
      hu.coeFn_toLp,hv.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,h₁,U,V,h₅,h₆]
  rw [← pipe_norm_ae hp,← pipe_norm_ae hu.coeFn_toLp,← pipe_norm_ae hv.coeFn_toLp,
    ← norm_smul,← norm_smul]
  exact norm_add_le _ _

lemma H1_mix_bound (hL : 0 < Lz) (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) (a b : ℂ) :
    normH1Pipe Lz (a • u + b • v) ≤ 2 * (‖a‖ * normH1Pipe Lz u + ‖b‖ * normH1Pipe Lz v) := by
  let B := ‖a‖ * normH1Pipe Lz u + ‖b‖ * normH1Pipe Lz v
  have hc : 0 ≤ B := by unfold B normH1Pipe; positivity
  have he : normL2Pipe Lz (a • u + b • v) ≤ B :=
    (linear_norm_bound hu.1 hv.1 a b (ae_of_all _ fun _ => rfl)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (value_le_H1 _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (value_le_H1 _ _) (norm_nonneg _)))
  have hd (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i (a • u + b • v)) ^ 2 ≤ B ^ 2 := by
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg
    exact (linear_norm_bound (hu.weak i).2.1 (hv.weak i).2.1 a b (weak_mix hL hu hv a b i)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (derivative_le_H1 _ _ i) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (derivative_le_H1 _ _ i) (norm_nonneg _)))
  change Real.sqrt (_ + normGradL2Pipe Lz (a • u + b • v) ^ 2) ≤ 2 * B
  rw [Real.sqrt_le_iff, normGradL2Pipe,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Fin.sum_univ_three]
  refine ⟨by positivity,?_⟩
  linarith only [pow_le_pow_left₀ (by exact ENNReal.toReal_nonneg) he 2,hd 0,hd 1,hd 2]

theorem InH10Pipe.mix (hL : 0 < Lz) (hu : InH10Pipe Lz u) (hv : InH10Pipe Lz v) (a b : ℂ) :
    InH10Pipe Lz (a • u + b • v) := by
  refine ⟨hu.1.mix hv.1 a b,fun ε hε => ?_⟩
  let δ := ε / (2 * (1 + ‖a‖ + ‖b‖))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨f,hf,he⟩ := hu.2 δ hδ
  obtain ⟨g,hg,hd⟩ := hv.2 δ hδ
  refine ⟨_,hf.mix hg a b,?_⟩
  change normH1Pipe Lz (a • u + b • v - (a • f + b • g)) < ε
  rw [show a • u + b • v - (a • f + b • g) = a • (u-f) + b • (v-g) by
    rw [smul_sub,smul_sub]; abel]
  have he' : normH1Pipe Lz (u-f) < δ := he
  have hd' : normH1Pipe Lz (v-g) < δ := hd
  apply (H1_mix_bound hL (hu.1.sub (hf.1.h1 hL)) (hv.1.sub (hg.1.h1 hL)) a b).trans_lt
  have hc : δ * (2 * (1 + ‖a‖ + ‖b‖)) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hc,hδ,mul_le_mul_of_nonneg_left he'.le (norm_nonneg a),
    mul_le_mul_of_nonneg_left hd'.le (norm_nonneg b)]

theorem InDomainLnu.mix (hL : 0 < Lz) (hu : InDomainLnu Lz u) (hv : InDomainLnu Lz v)
    (a b : ℂ) : InDomainLnu Lz (a • u + b • v) :=
  ⟨hu.1.mix hL hv.1 a b,hu.2.1.mix hL hv.2.1 a b,hu.2.2.mix hv.2.2 a b⟩

end PipePoiseuille
