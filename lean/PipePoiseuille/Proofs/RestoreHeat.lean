-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.BilinearTime
public import PipePoiseuille.Defs.Dynamics

/-!
# Restoring the Stokes heat flow in the modal product estimate

Only the product of the two remainders needs the independent-frequency
bound. Each mixed product admits Cauchy–Schwarz in time and spatial modes.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

/-- Sum over spatial modes of the time integral of a product of norms. -/
def modalProduct {E : Type} [NormedAddCommGroup E] (r z : ℤ × ℤ → TimeL2 E) : ℝ :=
  ∑' i, ∫ t : ℝ, ‖r i t‖ * ‖z i t‖

/-- The spatial Bessel inequality integrated over time, with the
volume factor from the angular and axial Fourier coefficients. -/
def SpatialBessel {E : Type} [NormedAddCommGroup E]
    (Lz : ℝ) (v : ℤ × ℤ → E) (Y : ℝ) : Prop :=
  Summable (fun i => ‖v i‖ ^ 2) ∧
    (2 * Real.pi * Lz) * (∑' i, ‖v i‖ ^ 2) ≤ Y ^ 2

variable {E : Type} [NormedAddCommGroup E] {Lz : ℝ}

lemma SpatialBessel.bound {v : ℤ × ℤ → E} {Y : ℝ} (h : SpatialBessel Lz v Y)
    (hL : 0 < Lz) :
    (∑' i, ‖v i‖ ^ 2) ≤ (Y / Real.sqrt (2 * Real.pi * Lz)) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity), mul_comm]
  exact h.2

lemma SpatialBessel.partial {v : ℤ × ℤ → E} {Y : ℝ} (h : SpatialBessel Lz v Y)
    (hL : 0 < Lz) (hY : 0 ≤ Y) (s : Finset (ℤ × ℤ)) :
    Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) ≤ Y / Real.sqrt (2 * Real.pi * Lz) := by
  have hs := h.1.sum_le_tsum s (fun _ _ => sq_nonneg _)
  exact (Real.sqrt_le_sqrt (hs.trans (h.bound hL))).trans_eq (Real.sqrt_sq (by positivity))

private lemma product_sum {r z : ℤ × ℤ → TimeL2 E} {V W : ℝ}
    (hL : 0 < Lz) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hr : SpatialBessel Lz r V) (hz : SpatialBessel Lz z W) (s : Finset (ℤ × ℤ)) :
    (∑ i ∈ s, ∫ t : ℝ, ‖r i t‖ * ‖z i t‖) ≤ (2 * Real.pi * Lz)⁻¹ * V * W := by
  refine (Finset.sum_le_sum (fun i _ => time_cauchy_schwarz (r i) (z i))).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖r i‖) (fun i => ‖z i‖)).trans ?_
  refine (mul_le_mul (hr.partial hL hV s) (hz.partial hL hW s)
    (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity)]
  ring

private lemma integrable_product (r z : TimeL2 E) :
    Integrable (fun t : ℝ => ‖r t‖ * ‖z t‖) :=
  (Lp.memLp r).norm.integrable_mul (Lp.memLp z).norm

private lemma expand_product (r z a b : TimeL2 E) :
    (∫ t : ℝ, ‖(r + a) t‖ * ‖(z + b) t‖) ≤
      (∫ t : ℝ, ‖r t‖ * ‖z t‖) + (∫ t : ℝ, ‖r t‖ * ‖b t‖) +
      (∫ t : ℝ, ‖a t‖ * ‖z t‖) + (∫ t : ℝ, ‖a t‖ * ‖b t‖) := by
  have h₁ := integrable_product r z
  have h₂ := integrable_product r b
  have h₃ := integrable_product a z
  have h₄ := integrable_product a b
  erw [← integral_add h₁ h₂, ← integral_add (h₁.add h₂) h₃,
    ← integral_add ((h₁.add h₂).add h₃) h₄]
  apply integral_mono_ae (integrable_product _ _) (((h₁.add h₂).add h₃).add h₄)
  filter_upwards [Lp.coeFn_add r a, Lp.coeFn_add z b] with t ht hu
  rw [ht, hu]
  simp only [Pi.add_apply]
  exact (mul_le_mul (norm_add_le _ _) (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem restore_product (r z a b : ℤ × ℤ → TimeL2 E) {V S Y : ℝ}
    (hL : 0 < Lz) (hV : 0 ≤ V) (hS : 0 ≤ S)
    (hr : SpatialBessel Lz r V) (hz : SpatialBessel Lz z V)
    (ha : SpatialBessel Lz a S) (hb : SpatialBessel Lz b S)
    (hsum : Summable (fun i => ∫ t : ℝ, ‖r i t‖ * ‖z i t‖))
    (hprod : modalProduct r z ≤ Y) (s : Finset (ℤ × ℤ)) :
    ∑ i ∈ s, ∫ t : ℝ, ‖(r i + a i) t‖ * ‖(z i + b i) t‖ ≤ Y + (2 * Real.pi * Lz)⁻¹ * (2 * V * S + S ^ 2) := by
  refine (Finset.sum_le_sum (fun i _ => expand_product (r i) (z i) (a i) (b i))).trans ?_
  simp only [Finset.sum_add_distrib]
  have h₀ := (hsum.sum_le_tsum s (fun i _ => integral_nonneg fun _ => by positivity)).trans hprod
  exact (add_le_add (add_le_add (add_le_add h₀ (product_sum hL hV hS hr hb s))
    (product_sum hL hS hV ha hz s)) (product_sum hL hS hS ha hb s)).trans_eq (by ring)

end PipePoiseuille
