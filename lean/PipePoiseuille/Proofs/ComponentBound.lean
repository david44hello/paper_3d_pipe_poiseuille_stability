-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PositiveParameter
public import PipePoiseuille.Proofs.LinearFacts
public import Mathlib.Tactic.Linarith

/-!
# The one-mode continuity bound used in the smooth density step
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

theorem component_bound {Lz ν : ℝ} {s : ℂ} (hL : 0 < Lz) (h : LinearInputs Lz hL) (hn : 0 < ν)
    (hker : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ v, InHPipeC Lz v → ∀ n k,
      ∀ m ∈ ({modeHatR, modeHatTheta, modeHatZ} : Set _), radL2Norm (m Lz v n k) ≤ D * normL2Pipe Lz v := by
  let a := 2 * Real.pi * Lz
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(Real.sqrt a)⁻¹,by positivity,?_⟩
  intro v hv n k m hm
  obtain ⟨u,hs⟩ := h.solve hn s hker v hv.1.1 hv.2
  obtain ⟨_,_,hsum,_,hb,_⟩ := h.fourier_components ν s v u hn hs hv.2
  have hmode : radL2Norm (m Lz v n k) ^ 2 ≤ modeNormL2 Lz v n k ^ 2 := by
    rw [modeNormL2,Real.sq_sqrt (by positivity)]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
    rcases hm with rfl|rfl|rfl <;> linarith only [sq_nonneg (radL2Norm (modeHatR Lz v n k)),
      sq_nonneg (radL2Norm (modeHatTheta Lz v n k)),sq_nonneg (radL2Norm (modeHatZ Lz v n k))]
  have hsingle := hsum.le_tsum (n,k) (fun _ _ => sq_nonneg _)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_sq_le_sq _ (show 0 ≤ normL2Pipe Lz v from ENNReal.toReal_nonneg)
  rw [mul_pow,Real.sq_sqrt ha.le,mul_comm]
  exact (mul_le_mul_of_nonneg_left (hmode.trans hsingle) ha.le).trans hb

end PipePoiseuille
