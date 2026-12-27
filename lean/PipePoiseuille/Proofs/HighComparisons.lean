-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighPointwise
public import PipePoiseuille.Proofs.HighContinuity
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Comparison bounds for the full pipe solution

The triangle inequality gives upper semicontinuity of the pipe H² norm,
which suffices to bound the horizontal disk H² norm on a compact time interval.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology

/-- Recover the pipe H¹ and L∞ bounds from the disk modes and fluctuation. -/
theorem high_solution_comparisons {Lz ν μ α T Tmax R Z A : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hm : 0 ≤ μ) (ha : 0 ≤ α) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hr : 0 ≤ R) (hz : 0 ≤ Z) (ha' : 0 ≤ A)
    (hh : ∀ t ∈ Icc 0 T, Real.exp (α * t) * normH1Disk (zeroModeHoriz Lz (u t)) ≤ R)
    (hax : ∀ t ∈ Icc 0 T, Real.exp (α * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ Z)
    (hfl : ∀ t ∈ Ioo 0 T, normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A) :
    let V := sSup ((fun t => normH1Pipe Lz (fluctuation Lz μ t (u t))) '' Icc 0 T)
    let D := sSup ((fun t => Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t))) '' Icc 0 T)
    ∀ t ∈ Icc 0 T, normH1Pipe Lz (u t) ≤ (1 + Real.sqrt Lz) * (V + R + Z) ∧
      normLinfPipe Lz (u t) ≤ 100 * (Real.exp (-(α * t)) * (D + Z) + Real.exp (-(μ * t)) * A) := by
  intro V D
  have hu (t : ℝ) (h : t ∈ Icc 0 T) := hH2_all t h.1 (h.2.trans_lt ht.2)
  have hc : UpperSemicontinuousOn (fun t => normH2Pipe Lz (u t)) (Icc 0 T) := by
    intro t₀ h₀ b hb
    obtain ⟨δ, hδ, hclose⟩ := hH2_cont t₀ h₀.1 (h₀.2.trans_lt ht.2)
      (b - normH2Pipe Lz (u t₀)) (sub_pos.mpr hb)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ)]
      with t h hd
    rw [Metric.mem_ball, Real.dist_eq] at hd
    refine (normH2Pipe_le_add_sub hL (hu t h) (hu t₀ h₀)).trans_lt ?_
    exact lt_sub_iff_add_lt'.mp (hclose t h.1 (h.2.trans_lt ht.2) hd)
  have hbd : BddAbove ((fun t => Real.exp (α * t) *
      normH2Disk (zeroModeHoriz Lz (u t))) '' Icc 0 T) := by
    obtain ⟨M, hM⟩ := hc.bddAbove_of_isCompact isCompact_Icc
    refine ⟨Real.exp (α * T) * (Lz ^ (-(1 / 2 : ℝ)) * M), ?_⟩
    rintro _ ⟨t, h, rfl⟩
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 ha))
      ((zeroMode_H2_le_pipe hL (hu t h)).1.trans
        (mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ h)) (Real.rpow_nonneg hL.le _)))
      (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hd (t : ℝ) (h : t ∈ Icc 0 T) :
      Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t)) ≤ D :=
    le_csSup hbd (mem_image_of_mem _ h)
  intro t h
  have hD : 0 ≤ D := (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans (hd t h)
  refine ⟨?_, high_Linf_decomp hL hs ht hD hz ha'
    (fun s hs' => hd s (Ioo_subset_Icc_self hs'))
    (fun s hs' => hax s (Ioo_subset_Icc_self hs')) hfl t h⟩
  have hv : normH1Pipe Lz (fluctuation Lz μ t (u t)) ≤ V :=
    le_csSup (isCompact_Icc.bddAbove_image
      (fluctuation_normH1_continuousOn (μ := μ) hL hs ht.2)) (mem_image_of_mem _ h)
  have hV := (normH1Pipe_nonneg _ _).trans hv
  have hw := Real.one_le_exp (mul_nonneg ha h.1)
  have hR : normH1Disk (zeroModeHoriz Lz (u t)) ≤ R :=
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) hw).trans (hh t h)
  have hZ : normH1Disk (zeroModeAxial Lz (u t)) ≤ Z := by
    have h2 : normH2Disk (zeroModeAxial Lz (u t)) ≤ Z :=
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hw).trans (hax t h)
    exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans h2
  refine (high_H1_decomp hL (hu t h).1 hm h.1).trans
    ((add_le_add hv (mul_le_mul_of_nonneg_left (add_le_add hR hZ) (Real.sqrt_nonneg _))).trans ?_)
  rw [add_assoc V R Z, add_mul, one_mul]
  exact add_le_add (le_add_of_nonneg_right (add_nonneg hr hz))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hV) (Real.sqrt_nonneg _))

end PipePoiseuille
