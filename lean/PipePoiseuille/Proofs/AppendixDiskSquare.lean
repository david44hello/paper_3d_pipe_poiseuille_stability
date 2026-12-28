-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskAnalysis

/-!
# A lower bound from a positive supersolution on the disk

Write `f = p * g` in the disk. Subtracting the divergence of `f * g * ∇p`
from the Dirichlet energy density leaves `p² |∇g|² - f * g * Δp`.
The flux vanishes on the wall, so its divergence integrates to zero.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Filter Topology
open scoped ContDiff

private lemma diskSquare_partial_mul {u v : Space2 → ℝ} {x : Space2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    partial2 i (fun y => u y * v y) x =
      u x * partial2 i v x + v x * partial2 i u x := by
  unfold partial2
  rw [fderiv_fun_mul hu hv]
  rfl

private lemma diskSquare_component {f g p d : Space2 → ℝ} {x : Space2} {i : Fin 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hp : DifferentiableAt ℝ p x) (hd : DifferentiableAt ℝ d x)
    (hfg : f =ᶠ[𝓝 x] fun y => p y * g y) (hdp : d =ᶠ[𝓝 x] partial2 i p) :
    partial2 i (fun y => f y * g y * d y) x ≤
      ‖partial2 i f x‖ ^ 2 + f x * g x * partial2 i (partial2 i p) x := by
  have hdf : partial2 i f x = p x * partial2 i g x + g x * partial2 i p x := by
    rw [partial2, hfg.fderiv_eq]
    exact diskSquare_partial_mul hp hg i
  have hdd : partial2 i d x = partial2 i (partial2 i p) x := by
    rw [partial2, hdp.fderiv_eq]
    rfl
  have hmul : DifferentiableAt ℝ (fun y => f y * g y) x := hf.mul hg
  rw [diskSquare_partial_mul hmul hd, diskSquare_partial_mul hf hg, hdd,
    hdp.self_of_nhds, hdf, hfg.self_of_nhds, Real.norm_eq_abs, sq_abs]
  linarith only [sq_nonneg (p x * partial2 i g x)]

/-- A positive smooth supersolution of `-Δp ≥ a p` bounds the Dirichlet energy
of each smooth disk test from below by `a` times its squared L² norm. -/
theorem disk_supersolution_bound {f : Space2 → ℝ} (hf : IsSmoothDiskTest f)
    {p : Space2 → ℝ} (hp : ContDiffOn ℝ ∞ p ClosedDisk)
    (hpos : ∀ x ∈ ClosedDisk, 0 < p x) {a : ℝ}
    (h : ∀ x ∈ Disk, a * p x ≤ - (∑ i : Fin 2, partial2 i (partial2 i p) x)) :
    a * normL2Disk f ^ 2 ≤ normGradL2Disk f ^ 2 := by
  obtain ⟨hfs, r, hr, hr1, hw⟩ := hf
  have hfc : ContDiffOn ℝ ∞ f ClosedDisk := hfs.contDiffOn
  let g := fun x => f x / p x
  have hg : ContDiffOn ℝ ∞ g ClosedDisk :=
    hfc.div hp fun x hx => (hpos x hx).ne'
  -- Use derivatives within the closed disk for smoothness at the wall.
  let d (i : Fin 2) := fun x => fderivWithin ℝ p ClosedDisk x (basis2 i)
  have hd (i : Fin 2) : ContDiffOn ℝ ∞ (d i) ClosedDisk :=
    (hp.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  let V (i : Fin 2) := fun x => f x * g x * d i x
  have hV (i : Fin 2) : ContDiffOn ℝ ∞ (V i) ClosedDisk := (hfc.mul hg).mul (hd i)
  have hi (i : Fin 2) : Integrable (partial2 i (V i)) diskMeasure :=
    (disk_classical_weakDeriv (hV i) i).2.1.integrable (by norm_num)
  have hzero : (∫ x, ∑ i : Fin 2, partial2 i (V i) x ∂diskMeasure) = 0 := by
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => disk_derivative_zero (hV i) ?_ i
    intro x hx
    have hfx := hw x (by change r ^ 2 ≤ radSq2 x; rw [hx]; nlinarith)
    simp [V, hfx]
  have hL : Integrable (fun x => a * ‖f x‖ ^ 2) diskMeasure :=
    continuous_disk_integrable (continuousOn_const.mul (hfc.continuousOn.norm.pow 2))
  have hD : Integrable (fun x => ∑ i : Fin 2, partial2 i (V i) x) diskMeasure :=
    integrable_finsetSum _ fun i _ => hi i
  have hG : Integrable (fun x => ∑ i : Fin 2, ‖partial2 i f x‖ ^ 2) diskMeasure :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm
        (disk_classical_weakDeriv hfc i).2.1.aestronglyMeasurable).mp
          (disk_classical_weakDeriv hfc i).2.1
  suffices hbound : (∫ x, a * ‖f x‖ ^ 2 + ∑ i : Fin 2, partial2 i (V i) x ∂diskMeasure) ≤
      ∫ x, ∑ i : Fin 2, ‖partial2 i f x‖ ^ 2 ∂diskMeasure by
    rw [integral_add hL hD, hzero, add_zero, integral_const_mul] at hbound
    rw [normL2Disk_sq_eq_integral (disk_memLp_two hfc.continuousOn),
      normGradL2Disk_sq_eq_classical hfc]
    exact hbound
  refine integral_mono_ae (hL.add hD) hG ?_
  filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
  have hnh : ClosedDisk ∈ 𝓝 x := mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed
  have hfg : f =ᶠ[𝓝 x] fun y => p y * g y := by
    filter_upwards [hnh] with y hy
    exact (mul_div_cancel₀ (f y) (hpos y hy).ne').symm
  have hdp (i : Fin 2) : d i =ᶠ[𝓝 x] partial2 i p := by
    filter_upwards [disk_isOpen.mem_nhds hx] with y hy
    unfold d partial2
    rw [fderivWithin_of_mem_nhds (mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed)]
  have hsum : (∑ i : Fin 2, partial2 i (V i) x) ≤
      ∑ i : Fin 2, (‖partial2 i f x‖ ^ 2 + f x * g x * partial2 i (partial2 i p) x) :=
    Finset.sum_le_sum fun i _ => diskSquare_component (hfs.differentiable (by simp) x)
      ((hg.contDiffAt hnh).differentiableAt (by simp))
      ((hp.contDiffAt hnh).differentiableAt (by simp))
      (((hd i).contDiffAt hnh).differentiableAt (by simp)) hfg (hdp i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hnonneg : 0 ≤ f x * g x := by
    rw [hfg.self_of_nhds, mul_assoc, ← sq]
    exact mul_nonneg (hpos x (disk_sub_closed hx)).le (sq_nonneg _)
  have ha := mul_le_mul_of_nonneg_left (h x hx) hnonneg
  have heq : a * ‖f x‖ ^ 2 = f x * g x * (a * p x) := by
    rw [Real.norm_eq_abs, sq_abs, hfg.self_of_nhds]
    ring
  linarith only [ha, hsum, heq]

end PipePoiseuille
