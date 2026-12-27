-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighDiskSup
public import PipePoiseuille.Proofs.DiskSource
public import PipePoiseuille.Proofs.LowAgmon
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The pipe velocity bound from the mean and the fluctuation

The disk estimates apply at interior times. Pipe L² continuity then
extends the bound to both endpoints, including rough initial data.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

private lemma high_mean_norm_le (Lz : ℝ) (f : Space3 → Space3) (x : Space3) :
    ‖axialMeanR Lz f x‖ ≤ ‖zeroModeHoriz Lz f (mkSpace2 (x 0) (x 1))‖ +
      ‖zeroModeAxial Lz f (mkSpace2 (x 0) (x 1))‖ := by
  let v := axialMeanR Lz f x
  change ‖v‖ ≤ ‖mkSpace2 (v 0) (v 1)‖ + ‖v 2‖
  have he : ‖v‖ ^ 2 = ‖mkSpace2 (v 0) (v 1)‖ ^ 2 + ‖v 2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he, add_sq]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

private lemma high_ae_le_Linf {Lz : ℝ} {w : Space3 → Space3}
    (hw : ContinuousOn w closedPipe) :
    ∀ᵐ x ∂pipeMeasure Lz, ‖w x‖ ≤ normLinfPipe Lz w := by
  obtain ⟨M, hM⟩ := (compactPipe_isCompact Lz).exists_bound_of_continuousOn
    (hw.mono fun _ hx => hx.1)
  have hm : MemLp w ∞ (pipeMeasure Lz) := by
    refine memLp_top_of_bound ((hw.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable
      (fund_measurable Lz)) M ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact hM x (pipeFund_subset_compactPipe Lz hx)
  exact ae_le_lpNorm_exponent_top hm

/-- A continuous upper bound valid almost everywhere in space at each interior
time passes to the endpoints by strong convergence in pipe L². -/
private lemma high_Linf_closure {Lz ν T Tmax : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} {B : ℝ → ℝ}
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hc : Continuous B) (hn : ∀ t, 0 ≤ B t)
    (hb : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂pipeMeasure Lz, ‖u t x‖ ≤ B t) :
    ∀ t ∈ Icc 0 T, normLinfPipe Lz (u t) ≤ B t := by
  intro t ht
  have ht' := ht.2.trans_lt hT.2
  have hm : MemLp (u t) 2 (pipeMeasure Lz) := (hs.2.1 t ht.1 ht').2.1
  obtain ⟨s, hsT, hst⟩ := mem_closure_iff_seq_limit.mp
    (show t ∈ closure (Ioo 0 T) by rwa [closure_Ioo hT.1.ne])
  have hsm (n : ℕ) : MemLp (u (s n) - u t) 2 (pipeMeasure Lz) :=
    ((hs.2.1 _ (hsT n).1.le ((hsT n).2.trans hT.2)).2.1).sub hm
  have hconv : TendstoInMeasure (pipeMeasure Lz) (fun n => u (s n)) atTop (u t) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    apply (ENNReal.tendsto_toReal_zero_iff (fun n => (hsm n).eLpNorm_ne_top)).mp
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := hs.2.2.2.1 t ht.1 ht' ε hε
    filter_upwards [Metric.tendsto_nhds.mp hst δ hδ] with n hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (normL2Pipe_le_normH1Pipe _).trans_lt
      (hclose _ (hsT n).1.le ((hsT n).2.trans hT.2) (by rwa [Real.dist_eq] at hdist))
  obtain ⟨k, hk, hlim⟩ := hconv.exists_seq_tendsto_ae
  have hae : ∀ᵐ x ∂pipeMeasure Lz, ‖u t x‖ ≤ B t := by
    filter_upwards [hlim, ae_all_iff.mpr (fun n => hb (s n) (hsT n))] with x hx hxB
    exact le_of_tendsto_of_tendsto' hx.norm
      ((hc.tendsto t).comp (hst.comp hk.tendsto_atTop)) (fun n => hxB (k n))
  rw [normLinfPipe, normLpPipe, eLpNorm_exponent_top hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hae)).trans_eq (ENNReal.toReal_ofReal (hn t))

private lemma high_remove_weight {a b c : ℝ} (h : Real.exp a * b ≤ c) :
    b ≤ Real.exp (-a) * c := by
  rwa [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]

/-- Reconstruct the pipe L∞ bound on the closed time interval from the
two weighted disk H² bounds and the weighted fluctuation bound. -/
theorem high_Linf_decomp {Lz ν μ α T Tmax D Z A : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) (hd : 0 ≤ D) (hz : 0 ≤ Z) (ha : 0 ≤ A)
    (hhor : ∀ t ∈ Ioo 0 T, Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t)) ≤ D)
    (hax : ∀ t ∈ Ioo 0 T, Real.exp (α * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ Z)
    (hfl : ∀ t ∈ Ioo 0 T, normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A) :
    ∀ t ∈ Icc 0 T, normLinfPipe Lz (u t) ≤ 100 * (Real.exp (-(α * t)) * (D + Z) + Real.exp (-(μ * t)) * A) := by
  refine high_Linf_closure (B := fun t =>
    100 * (Real.exp (-(α * t)) * (D + Z) + Real.exp (-(μ * t)) * A))
    hs hT (by fun_prop) (by intro t; positivity) ?_
  intro t ht
  have ht' : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  obtain ⟨hh, hz', _⟩ := disk_mean_smooth hL hs
  have hhoriz : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
    hh.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
  have haxial : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
    hz'.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht', hy⟩
  have hw : ContinuousOn (fluctuation Lz μ t (u t)) closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht', hx⟩
  filter_upwards [ae_restrict_mem (fund_measurable Lz), high_ae_le_Linf (Lz := Lz) hw]
    with x hx hwx
  have hy : mkSpace2 (x 0) (x 1) ∈ Disk := hx.1
  have hm := (high_mean_norm_le Lz (u t) x).trans
    (add_le_add (high_disk_sup hhoriz hy) (high_disk_sup haxial hy))
  have hf := hwx.trans (hfl t ht)
  rw [fluctuation, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hf
  refine (norm_le_norm_sub_add (u t x) (axialMeanR Lz (u t) x)).trans
    ((add_le_add (high_remove_weight hf) hm).trans ?_)
  linarith only [high_remove_weight (hhor t ht), high_remove_weight (hax t ht),
    mul_nonneg (Real.exp_pos (-(μ * t))).le ha]

end PipePoiseuille
