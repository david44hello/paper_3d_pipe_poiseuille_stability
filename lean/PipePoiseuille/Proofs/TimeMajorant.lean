-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.MixedTime

/-!
# Scalar majorants for Hilbert space valued time curves
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

def TimeMajorant (φ : ℝ → ℝ) (A : ℝ) : Prop :=
  ∃ f : TimeL2 ℝ, ‖f‖ ≤ A ∧ ∀ᵐ t : ℝ, φ t ≤ f t

namespace TimeMajorant
variable {φ ψ : ℝ → ℝ} {A B : ℝ}

lemma of_signal {f : TimeL2 ℝ} (h : ‖f‖ ≤ A) :
    TimeMajorant (fun t => ‖f t‖) A := by
  let g := (Lp.memLp f).norm.toLp (fun t => ‖f t‖)
  have he : ∀ᵐ t : ℝ, g t = ‖f t‖ := (Lp.memLp f).norm.coeFn_toLp
  refine ⟨g, le_trans ?_ h, he.mono fun _ he => he.ge⟩
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae he, eLpNorm_norm]
  exact (Lp.aestronglyMeasurable f)

lemma add (h : TimeMajorant φ A) (g : TimeMajorant ψ B) :
    TimeMajorant (fun t => φ t + ψ t) (A + B) := by
  obtain ⟨f,hf,h₁⟩ := h
  obtain ⟨v,hv,h₂⟩ := g
  refine ⟨f + v,(norm_add_le _ _).trans (add_le_add hf hv),?_⟩
  filter_upwards [h₁,h₂,Lp.coeFn_add f v] with t ht hu he
  rw [he]
  exact add_le_add ht hu

lemma mul (h : TimeMajorant φ A) {c : ℝ} (hc : 0 ≤ c) :
    TimeMajorant (fun t => c * φ t) (c * A) := by
  obtain ⟨f,hf,h₁⟩ := h
  refine ⟨c • f, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hf hc
  filter_upwards [h₁,Lp.coeFn_smul c f] with t ht he
  rw [he]
  exact mul_le_mul_of_nonneg_left ht hc

lemma norm_le {E : Type} [NormedAddCommGroup E] {v : TimeL2 E}
    (h : TimeMajorant φ A) (hw : ∀ᵐ t : ℝ, ‖v t‖ ≤ φ t) : ‖v‖ ≤ A := by
  obtain ⟨f,hf,h₁⟩ := h
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hf
  filter_upwards [hw,h₁] with t ht hu
  exact (ht.trans hu).trans (le_abs_self _)

end TimeMajorant

end PipePoiseuille
