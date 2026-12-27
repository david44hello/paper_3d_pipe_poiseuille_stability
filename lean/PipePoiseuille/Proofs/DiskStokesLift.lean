-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskStokesRegularity
public import PipePoiseuille.Proofs.StateSpace
public import PipePoiseuille.Proofs.DomainMix
public import PipePoiseuille.Proofs.WeakGreen

/-!
# 2D Disk Stokes `H²(D)` Elliptic Regularity via 3D Pipe Mode Lifting

Combines `disk_bogovskii_exact` (`DiskStokesRegularity.lean`), the 3D pipe lift
`U(x₀, x₁, z) = e^{i (2π/Lz) z} (w(x₀, x₁), 0)`, `stateSpace Lz` (`StateSpace.lean`),
and `LinearInputs.stokes_spectrum` to prove
`normH2Disk w ≤ diskStokesConst Lz hL HL * ‖diskLeray (-lap2RVec w)‖`
for smooth divergence-free velocities that vanish on the wall.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Explicit 2D Disk Stokes Constant and `L²`/`H²` Lifting Identities -/

def diskStokesConst (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  let l := 2 * Real.pi / Lz
  max 1 (stokesKSpec hL HL * (2 + l ^ 2 + 2 * Real.sqrt 2 * l))

lemma diskStokesConst_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ diskStokesConst Lz hL HL := le_max_left _ _

/-- Continuous extension of `-lap2RVec w` to `ClosedDisk` via `fderivWithin`. -/
def negLap2RVecClosed (w : Space2 → Space2) (x : Space2) : Space2 :=
  let d1 (i : Fin 2) (j : Fin 2) (y : Space2) : ℝ :=
    fderivWithin ℝ (fun z => w z j) ClosedDisk y (basis2 i)
  let d2 (i : Fin 2) (j : Fin 2) (y : Space2) : ℝ :=
    fderivWithin ℝ (d1 i j) ClosedDisk y (basis2 i)
  mkSpace2 (-(d2 0 0 x + d2 1 0 x)) (-(d2 0 1 x + d2 1 1 x))

lemma negLap2RVecClosed_smooth {w : Space2 → Space2} (hw : ContDiffOn ℝ ∞ w ClosedDisk) :
    ContDiffOn ℝ ∞ (negLap2RVecClosed w) ClosedDisk := by
  have hd1 (i j : Fin 2) : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ (fun z => w z j) ClosedDisk y (basis2 i)) ClosedDisk :=
    (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw).fderivWithin
      closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd2 (i j : Fin 2) : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ
      (fun z => fderivWithin ℝ (fun a => w a j) ClosedDisk z (basis2 i)) ClosedDisk y (basis2 i)) ClosedDisk :=
    ((hd1 i j).fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have he : negLap2RVecClosed w = fun x =>
      (-(fderivWithin ℝ (fun z => fderivWithin ℝ (fun a => w a 0) ClosedDisk z (basis2 0)) ClosedDisk x (basis2 0) +
         fderivWithin ℝ (fun z => fderivWithin ℝ (fun a => w a 0) ClosedDisk z (basis2 1)) ClosedDisk x (basis2 1))) • basis2 0 +
      (-(fderivWithin ℝ (fun z => fderivWithin ℝ (fun a => w a 1) ClosedDisk z (basis2 0)) ClosedDisk x (basis2 0) +
         fderivWithin ℝ (fun z => fderivWithin ℝ (fun a => w a 1) ClosedDisk z (basis2 1)) ClosedDisk x (basis2 1))) • basis2 1 := by
    funext x; ext c; fin_cases c <;> simp [negLap2RVecClosed, mkSpace2, basis2]
  rw [he]
  exact ((((hd2 0 0).add (hd2 1 0)).neg).smul contDiffOn_const).add
    ((((hd2 0 1).add (hd2 1 1)).neg).smul contDiffOn_const)

lemma negLap2RVecClosed_eq {w : Space2 → Space2} (_hw : ContDiffOn ℝ ∞ w ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) :
    negLap2RVecClosed w x = -lap2RVec w x := by
  have hd2 (i j : Fin 2) : fderivWithin ℝ (fun z => fderivWithin ℝ (fun a => w a j) ClosedDisk z (basis2 i)) ClosedDisk x (basis2 i) =
      partial2 i (partial2 i (fun a => w a j)) x := by
    have hev : (fun z => fderivWithin ℝ (fun a => w a j) ClosedDisk z (basis2 i)) =ᶠ[𝓝 x]
        partial2 i (fun a => w a j) := by
      filter_upwards [disk_isOpen.mem_nhds hx] with y hy
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
    unfold partial2
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed), hev.fderiv_eq]; rfl
  ext c; fin_cases c
  · change -(fderivWithin ℝ (fun z => fderivWithin ℝ (fun a => w a 0) ClosedDisk z (basis2 0)) ClosedDisk x (basis2 0) +
      fderivWithin ℝ (fun z => fderivWithin ℝ (fun a => w a 0) ClosedDisk z (basis2 1)) ClosedDisk x (basis2 1)) =
      -(lap2R (fun a => w a 0) x)
    rw [hd2 0 0, hd2 1 0]; unfold lap2R; rw [Fin.sum_univ_two]
  · change -(fderivWithin ℝ (fun z => fderivWithin ℝ (fun a => w a 1) ClosedDisk z (basis2 0)) ClosedDisk x (basis2 0) +
      fderivWithin ℝ (fun z => fderivWithin ℝ (fun a => w a 1) ClosedDisk z (basis2 1)) ClosedDisk x (basis2 1)) =
      -(lap2R (fun a => w a 1) x)
    rw [hd2 0 1, hd2 1 1]; unfold lap2R; rw [Fin.sum_univ_two]

/-- Integration by parts for `⟨-Δ w, v⟩ = ⟨∇ w, ∇ v⟩` when `v|_{∂D} = 0`. -/
lemma disk_negLap_inner_eq_grad {w v : Space2 → Space2}
    (hw : ContDiffOn ℝ ∞ w ClosedDisk) (hv : ContDiffOn ℝ ∞ v ClosedDisk)
    (hvw : ∀ x : Space2, radSq2 x = 1 → v x = 0) :
    ∫ x in Disk, inner ℝ (negLap2RVecClosed w x) (v x) ≤ normGradL2Disk w * normGradL2Disk v := by
  -- Componentwise Green's identity: `∫ (-lap2R w_j) * v_j = ∫ ∑_i ∂_i w_j * ∂_i v_j`!
  have hcomp (j : Fin 2) : ∫ x in Disk, (-lap2R (fun y => w y j) x) * v x j =
      ∫ x in Disk, (partial2 0 (fun y => w y j) x * partial2 0 (fun y => v y j) x +
        partial2 1 (fun y => w y j) x * partial2 1 (fun y => v y j) x) := by
    let wj := fun y => w y j
    let vj := fun y => v y j
    have hwj : ContDiffOn ℝ ∞ wj ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
    have hvj : ContDiffOn ℝ ∞ vj ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
    have hd (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ wj ClosedDisk y (basis2 i)) ClosedDisk :=
      (hwj.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
    let V : Space2 → Space2 := fun x =>
      mkSpace2 (vj x * fderivWithin ℝ wj ClosedDisk x (basis2 0)) (vj x * fderivWithin ℝ wj ClosedDisk x (basis2 1))
    have hV : ContDiffOn ℝ ∞ V ClosedDisk := by
      have he : V = fun x => (vj x * fderivWithin ℝ wj ClosedDisk x (basis2 0)) • basis2 0 +
          (vj x * fderivWithin ℝ wj ClosedDisk x (basis2 1)) • basis2 1 := by
        funext x; ext c; fin_cases c <;> simp [V, mkSpace2, basis2]
      rw [he]; exact ((hvj.mul (hd 0)).smul contDiffOn_const).add ((hvj.mul (hd 1)).smul contDiffOn_const)
    have hdiv0 : ∫ x in Disk, div2R V x = 0 := by
      rw [disk_div_theorem hV]
      apply setIntegral_eq_zero_of_forall_eq_zero; intro θ _
      have h1 : v (diskPt 1 θ) = 0 := hvw _ (by change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1; nlinarith [Real.sin_sq_add_cos_sq θ])
      simp [V, vj, mkSpace2, h1]
    have hdiv_eq : ∀ x ∈ Disk, div2R V x =
        (partial2 0 wj x * partial2 0 vj x + partial2 1 wj x * partial2 1 vj x) + lap2R wj x * vj x := by
      intro x hx
      have hopen := disk_isOpen.mem_nhds hx
      have hdv := ((hvj.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
      have hpart_sm (i : Fin 2) : ContDiffOn ℝ ∞ (partial2 i wj) Disk :=
        ((hwj.mono disk_sub_closed).fderiv_of_isOpen disk_isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hpart_eq (i : Fin 2) : (fun y => V y i) =ᶠ[𝓝 x] fun y => vj y * partial2 i wj y := by
        filter_upwards [hopen] with y hy
        have hfw : fderivWithin ℝ wj ClosedDisk y (basis2 i) = partial2 i wj y :=
          congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
            (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
        fin_cases i
        · change vj y * fderivWithin ℝ wj ClosedDisk y (basis2 0) = vj y * partial2 0 wj y; exact congrArg (vj y * ·) hfw
        · change vj y * fderivWithin ℝ wj ClosedDisk y (basis2 1) = vj y * partial2 1 wj y; exact congrArg (vj y * ·) hfw
      unfold div2R lap2R; rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have ht (i : Fin 2) : partial2 i (fun y => V y i) x = partial2 i vj x * partial2 i wj x + vj x * partial2 i (partial2 i wj) x := by
        have hdp := ((hpart_sm i).contDiffAt hopen).differentiableAt (by simp)
        change fderiv ℝ (fun y => V y i) x (basis2 i) = _
        rw [(hpart_eq i).fderiv_eq, fderiv_fun_mul hdv hdp]
        simp only [add_apply, smul_apply, smul_eq_mul]; unfold partial2; ring
      rw [ht 0, ht 1]; ring
    have hi1 : Integrable (fun x => partial2 0 wj x * partial2 0 vj x + partial2 1 wj x * partial2 1 vj x) diskMeasure :=
      ((disk_classical_weakDeriv hwj 0).2.1.integrable_mul (disk_classical_weakDeriv hvj 0).2.1).add
        ((disk_classical_weakDeriv hwj 1).2.1.integrable_mul (disk_classical_weakDeriv hvj 1).2.1)
    have hi2 : Integrable (fun x => lap2R wj x * vj x) diskMeasure := by
      have hnl : Integrable (fun x => negLap2RVecClosed w x j * vj x) diskMeasure :=
        continuous_disk_integrable (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn
          (negLap2RVecClosed_smooth hw).continuousOn).mul hvj.continuousOn)
      refine hnl.neg.congr ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      change -(negLap2RVecClosed w x j * vj x) = lap2R wj x * vj x
      rw [negLap2RVecClosed_eq hw hx]; fin_cases j <;> simp [lap2RVec, mkSpace2, wj]
    have hsum : (∫ x in Disk, (partial2 0 wj x * partial2 0 vj x + partial2 1 wj x * partial2 1 vj x) + lap2R wj x * vj x) = 0 :=
      (setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => (hdiv_eq x hx).symm).trans hdiv0
    change (∫ x, ((partial2 0 wj x * partial2 0 vj x + partial2 1 wj x * partial2 1 vj x) + lap2R wj x * vj x) ∂diskMeasure) = 0 at hsum
    rw [integral_add hi1 hi2] at hsum
    have hneg : (∫ x in Disk, (-lap2R wj x) * vj x) = -(∫ x in Disk, lap2R wj x * vj x) := by
      rw [← integral_neg]; exact setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by ring
    change (∫ x in Disk, (-lap2R wj x) * vj x) = _
    rw [hneg]; change (∫ x in Disk, partial2 0 wj x * partial2 0 vj x + partial2 1 wj x * partial2 1 vj x) +
      (∫ x in Disk, lap2R wj x * vj x) = 0 at hsum
    linarith only [hsum]
  -- Combine `j = 0, 1` and apply Cauchy–Schwarz in `L²(Disk)`!
  have hrew : (∫ x in Disk, inner ℝ (negLap2RVecClosed w x) (v x)) =
      ∫ x in Disk, (inner ℝ (partial2 0 w x) (partial2 0 v x) + inner ℝ (partial2 1 w x) (partial2 1 v x)) := by
    have hi_c (j : Fin 2) : Integrable (fun x => (-lap2R (fun y => w y j) x) * v x j) diskMeasure := by
      have h1 : Integrable (fun x => negLap2RVecClosed w x j * v x j) diskMeasure :=
        continuous_disk_integrable (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn
          (negLap2RVecClosed_smooth hw).continuousOn).mul
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hv.continuousOn))
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      rw [negLap2RVecClosed_eq hw hx]; fin_cases j <;> simp [lap2RVec, mkSpace2]
    have hsplit : (∫ x in Disk, inner ℝ (negLap2RVecClosed w x) (v x)) =
        (∫ x in Disk, (-lap2R (fun y => w y 0) x) * v x 0) + (∫ x in Disk, (-lap2R (fun y => w y 1) x) * v x 1) := by
      change _ = (∫ x, (-lap2R (fun y => w y 0) x) * v x 0 ∂diskMeasure) + ∫ x, (-lap2R (fun y => w y 1) x) * v x 1 ∂diskMeasure
      rw [← integral_add (hi_c 0) (hi_c 1)]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => ?_
      rw [negLap2RVecClosed_eq hw hx, PiLp.inner_apply, Fin.sum_univ_two]
      simp [lap2RVec, mkSpace2, mul_comm]
    rw [hsplit, hcomp 0, hcomp 1]
    have hi_g (j : Fin 2) : Integrable (fun x => partial2 0 (fun y => w y j) x * partial2 0 (fun y => v y j) x +
        partial2 1 (fun y => w y j) x * partial2 1 (fun y => v y j) x) diskMeasure := by
      have hwj : ContDiffOn ℝ ∞ (fun y => w y j) ClosedDisk :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
      have hvj : ContDiffOn ℝ ∞ (fun y => v y j) ClosedDisk :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
      exact ((disk_classical_weakDeriv hwj 0).2.1.integrable_mul (disk_classical_weakDeriv hvj 0).2.1).add
        ((disk_classical_weakDeriv hwj 1).2.1.integrable_mul (disk_classical_weakDeriv hvj 1).2.1)
    change (∫ x, (partial2 0 (fun y => w y 0) x * partial2 0 (fun y => v y 0) x +
        partial2 1 (fun y => w y 0) x * partial2 1 (fun y => v y 0) x) ∂diskMeasure) +
      (∫ x, (partial2 0 (fun y => w y 1) x * partial2 0 (fun y => v y 1) x +
        partial2 1 (fun y => w y 1) x * partial2 1 (fun y => v y 1) x) ∂diskMeasure) = _
    rw [← integral_add (hi_g 0) (hi_g 1)]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => ?_
    have hdw := ((hw.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hdv := ((hv.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hcw (i j : Fin 2) : partial2 i w x j = partial2 i (fun y => w y j) x := by
      unfold partial2
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp x hdw.hasFDerivAt).fderiv.symm
    have hcv (i j : Fin 2) : partial2 i v x j = partial2 i (fun y => v y j) x := by
      unfold partial2
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp x hdv.hasFDerivAt).fderiv.symm
    simp only [PiLp.inner_apply, Fin.sum_univ_two, hcw, hcv, Real.inner_apply]; ring
  rw [hrew]
  have hi_w : Integrable (fun x => ∑ i : Fin 2, ‖partial2 i w x‖ ^ 2) diskMeasure :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv hw i).2.1.aestronglyMeasurable).mp
        (disk_classical_weakDeriv hw i).2.1
  have hi_v : Integrable (fun x => ∑ i : Fin 2, ‖partial2 i v x‖ ^ 2) diskMeasure :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv hv i).2.1.aestronglyMeasurable).mp
        (disk_classical_weakDeriv hv i).2.1
  have hcs := integral_sqrt_mul_le hi_w hi_v (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hi_lhs : Integrable (fun x => inner ℝ (partial2 0 w x) (partial2 0 v x) +
      inner ℝ (partial2 1 w x) (partial2 1 v x)) diskMeasure := by
    have hin_i (i : Fin 2) : Integrable (fun x => inner ℝ (partial2 i w x) (partial2 i v x)) diskMeasure :=
      ((disk_classical_weakDeriv hw i).2.1.norm.integrable_mul (disk_classical_weakDeriv hv i).2.1.norm).mono'
        ((disk_classical_weakDeriv hw i).2.1.aestronglyMeasurable.inner (disk_classical_weakDeriv hv i).2.1.aestronglyMeasurable)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    exact (hin_i 0).add (hin_i 1)
  have hm_w : MemLp (fun x => Real.sqrt (∑ i : Fin 2, ‖partial2 i w x‖ ^ 2)) 2 diskMeasure := by
    rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hi_w.aestronglyMeasurable)]
    exact hi_w.congr (ae_of_all _ fun x => by
      change (∑ i : Fin 2, ‖partial2 i w x‖ ^ 2) = ‖Real.sqrt (∑ i : Fin 2, ‖partial2 i w x‖ ^ 2)‖ ^ 2
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)])
  have hm_v : MemLp (fun x => Real.sqrt (∑ i : Fin 2, ‖partial2 i v x‖ ^ 2)) 2 diskMeasure := by
    rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hi_v.aestronglyMeasurable)]
    exact hi_v.congr (ae_of_all _ fun x => by
      change (∑ i : Fin 2, ‖partial2 i v x‖ ^ 2) = ‖Real.sqrt (∑ i : Fin 2, ‖partial2 i v x‖ ^ 2)‖ ^ 2
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)])
  have hpt : ∀ x : Space2, inner ℝ (partial2 0 w x) (partial2 0 v x) + inner ℝ (partial2 1 w x) (partial2 1 v x) ≤
      Real.sqrt (∑ i : Fin 2, ‖partial2 i w x‖ ^ 2) * Real.sqrt (∑ i : Fin 2, ‖partial2 i v x‖ ^ 2) := fun x => by
    have h0 := real_inner_le_norm (partial2 0 w x) (partial2 0 v x)
    have h1 := real_inner_le_norm (partial2 1 w x) (partial2 1 v x)
    have hcs2 : ‖partial2 0 w x‖ * ‖partial2 0 v x‖ + ‖partial2 1 w x‖ * ‖partial2 1 v x‖ ≤
        Real.sqrt (‖partial2 0 w x‖ ^ 2 + ‖partial2 1 w x‖ ^ 2) *
        Real.sqrt (‖partial2 0 v x‖ ^ 2 + ‖partial2 1 v x‖ ^ 2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖partial2 0 w x‖ * ‖partial2 1 v x‖ - ‖partial2 1 w x‖ * ‖partial2 0 v x‖)]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; linarith
  refine (integral_mono_ae hi_lhs (hm_w.integrable_mul hm_v) (ae_of_all _ hpt)).trans ?_
  refine hcs.trans_eq ?_
  change Real.sqrt (∫ x in Disk, ∑ i : Fin 2, ‖partial2 i w x‖ ^ 2) *
      Real.sqrt (∫ x in Disk, ∑ i : Fin 2, ‖partial2 i v x‖ ^ 2) = _
  rw [← normGradL2Disk_sq_eq_classical hw, ← normGradL2Disk_sq_eq_classical hv,
    Real.sqrt_sq (show 0 ≤ normGradL2Disk w from Real.sqrt_nonneg _),
    Real.sqrt_sq (show 0 ≤ normGradL2Disk v from Real.sqrt_nonneg _)]

/-- Bogovskii `L²` pressure bound for the `N`-th harmonic pressure partial sum `q_N = harmPot uL2 N`. -/
lemma disk_harmPot_L2_le {w : Space2 → Space2} (hw : ContDiffOn ℝ ∞ w ClosedDisk)
    (hlam : 1 ≤ lambda1Disk) (N : ℕ) :
    let uL2 := (disk_memLp_two (negLap2RVecClosed_smooth hw).continuousOn).toLp (negLap2RVecClosed w)
    normL2Disk (harmPot uL2 N) ≤ Real.sqrt 2 *
      (normGradL2Disk w + ‖diskLeray uL2‖ + ‖harmProj uL2 - harmPartial uL2 N‖) := by
  intro uL2
  set q := harmPot uL2 N
  obtain ⟨hv_sm, hv_wall, hv_div, hv_grad⟩ := disk_bogovskii_exact uL2 N
  set v : Space2 → Space2 := fun x => (-(1 / 2 : ℝ) * (1 - radSq2 x)) • grad2R (harmAntideriv uL2 N) x
  let vL2 : DiskSlice := (disk_memLp_two hv_sm.continuous.continuousOn).toLp v
  have hq_sm : ContDiff ℝ ∞ q :=
    ContDiff.sum fun k _ => contDiff_const.mul
      ((contDiff_const.mul (harmC_contDiff k)).add (contDiff_const.mul (harmS_contDiff k)))
  -- 1. `inner ℝ (harmPartial uL2 N) vL2 = -normL2Disk q ^ 2`!
  have hpart_ae : ∀ᵐ x ∂diskMeasure, (harmPartial uL2 N) x = grad2R q x := by
    have hsum_fn : ∀ x : Space2, grad2R q x = ∑ k ∈ Finset.range N,
        (inner ℝ uL2 (eHarmC k) • eHarmCFn k x + inner ℝ uL2 (eHarmS k) • eHarmSFn k x) := fun x => by
      have hp (i : Fin 2) : partial2 i q x = ∑ k ∈ Finset.range N,
          (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹ *
          (inner ℝ uL2 (eHarmC k) * partial2 i (harmC k) x + inner ℝ uL2 (eHarmS k) * partial2 i (harmS k) x) := by
        unfold q harmPot partial2
        have hfd := HasFDerivAt.fun_sum (u := Finset.range N) fun k _ =>
          ((((harmC_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul (inner ℝ uL2 (eHarmC k))).add
           (((harmS_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul (inner ℝ uL2 (eHarmS k)))).const_mul
            (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹
        exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hfd.fderiv).trans
          (by simp [smul_eq_mul]; exact Finset.sum_congr rfl fun k _ => by ring)
      ext i
      have hproj_sum : (∑ k ∈ Finset.range N, (inner ℝ uL2 (eHarmC k) • eHarmCFn k x + inner ℝ uL2 (eHarmS k) • eHarmSFn k x)) i =
          ∑ k ∈ Finset.range N, (inner ℝ uL2 (eHarmC k) • eHarmCFn k x + inner ℝ uL2 (eHarmS k) • eHarmSFn k x) i :=
        map_sum (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ) _ _
      rw [hproj_sum]
      fin_cases i
      · change partial2 0 q x = _; rw [hp 0]
        refine Finset.sum_congr rfl fun k _ => by simp [eHarmCFn, eHarmSFn, grad2R, mkSpace2]; ring
      · change partial2 1 q x = _; rw [hp 1]
        refine Finset.sum_congr rfl fun k _ => by simp [eHarmCFn, eHarmSFn, grad2R, mkSpace2]; ring
    have hlp_sum : ∀ M : ℕ, ∀ᵐ x ∂diskMeasure, (harmPartial uL2 M) x = ∑ k ∈ Finset.range M,
        (inner ℝ uL2 (eHarmC k) • eHarmCFn k x + inner ℝ uL2 (eHarmS k) • eHarmSFn k x) := by
      intro M; induction M with
      | zero =>
        filter_upwards [Lp.coeFn_zero Space2 2 diskMeasure] with x hx
        dsimp only [harmPartial]; rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]; exact hx
      | succ m ih =>
        have hstep : harmPartial uL2 (m + 1) = harmPartial uL2 m +
            (inner ℝ uL2 (eHarmC m) • eHarmC m + inner ℝ uL2 (eHarmS m) • eHarmS m) := by
          unfold harmPartial; rw [Finset.sum_range_succ]
        rw [hstep]
        filter_upwards [ih, Lp.coeFn_add (harmPartial uL2 m) _,
          Lp.coeFn_add (inner ℝ uL2 (eHarmC m) • eHarmC m) (inner ℝ uL2 (eHarmS m) • eHarmS m),
          Lp.coeFn_smul (inner ℝ uL2 (eHarmC m)) (eHarmC m),
          Lp.coeFn_smul (inner ℝ uL2 (eHarmS m)) (eHarmS m),
          (disk_memLp_two (eHarmCFn_contDiff m).continuous.continuousOn).coeFn_toLp,
          (disk_memLp_two (eHarmSFn_contDiff m).continuous.continuousOn).coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
        rw [h2, Pi.add_apply, h1, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, Finset.sum_range_succ]
        change _ + (inner ℝ uL2 (eHarmC m) • (disk_memLp_two (eHarmCFn_contDiff m).continuous.continuousOn).toLp (eHarmCFn m) x +
          inner ℝ uL2 (eHarmS m) • (disk_memLp_two (eHarmSFn_contDiff m).continuous.continuousOn).toLp (eHarmSFn m) x) = _
        rw [h6, h7]
    filter_upwards [hlp_sum N] with x hx; rw [hx, hsum_fn x]
  have hin_q : inner ℝ (harmPartial uL2 N) vL2 = -(normL2Disk q ^ 2) := by
    rw [L2.inner_def]
    have hcongr : (∫ x, inner ℝ ((harmPartial uL2 N) x) (vL2 x) ∂diskMeasure) = ∫ x in Disk, inner ℝ (grad2R q x) (v x) := by
      refine integral_congr_ae ?_
      filter_upwards [hpart_ae, (disk_memLp_two hv_sm.continuous.continuousOn).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [hcongr]
    have hqv_sm : ContDiffOn ℝ ∞ (fun y => q y • v y) ClosedDisk := hq_sm.contDiffOn.smul hv_sm.contDiffOn
    have hdiv0 : ∫ x in Disk, div2R (fun y => q y • v y) x = 0 := by
      rw [disk_div_theorem hqv_sm]
      apply setIntegral_eq_zero_of_forall_eq_zero; intro θ _
      have h1 : v (diskPt 1 θ) = 0 := hv_wall _ (by change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1; nlinarith [Real.sin_sq_add_cos_sq θ])
      simp [h1]
    have hdiv_eq : ∀ x ∈ Disk, div2R (fun y => q y • v y) x = inner ℝ (grad2R q x) (v x) + q x ^ 2 := fun x _ => by
      have hterm (i : Fin 2) : partial2 i (fun y => q y * v y i) x =
          partial2 i q x * v x i + q x * partial2 i (fun y => v y i) x := by
        have hd_vi : DifferentiableAt ℝ (fun y => v y i) x :=
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp hv_sm).differentiable (by simp) x
        change fderiv ℝ (fun y => q y * v y i) x (basis2 i) = _
        rw [fderiv_fun_mul (hq_sm.differentiable (by simp) x) hd_vi]
        simp only [add_apply, smul_apply, smul_eq_mul]; unfold partial2; ring
      unfold div2R; rw [Fin.sum_univ_two]
      change partial2 0 (fun y => q y * v y 0) x + partial2 1 (fun y => q y * v y 1) x = _
      rw [hterm 0, hterm 1]
      have hdv := hv_div x; unfold div2R at hdv; rw [Fin.sum_univ_two] at hdv
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [grad2R, mkSpace2]
      linear_combination q x * hdv
    have hiA : Integrable (fun x => inner ℝ (grad2R q x) (v x)) diskMeasure :=
      continuous_disk_integrable ((grad2R_contDiff_global hq_sm).continuous.continuousOn.inner hv_sm.continuous.continuousOn)
    have hiB : Integrable (fun x => q x ^ 2) diskMeasure := continuous_disk_integrable (hq_sm.continuous.continuousOn.pow 2)
    have hsum : (∫ x in Disk, inner ℝ (grad2R q x) (v x) + q x ^ 2) = 0 :=
      (setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => (hdiv_eq x hx).symm).trans hdiv0
    change (∫ x, (inner ℝ (grad2R q x) (v x) + q x ^ 2) ∂diskMeasure) = 0 at hsum
    rw [integral_add hiA hiB] at hsum
    have hq2 : normL2Disk q ^ 2 = ∫ x in Disk, q x ^ 2 := by
      rw [normL2Disk_sq_eq_integral (disk_memLp_two hq_sm.continuous.continuousOn)]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by simp [Real.norm_eq_abs]
    change (∫ x in Disk, inner ℝ (grad2R q x) (v x)) + (∫ x in Disk, q x ^ 2) = 0 at hsum
    rw [hq2]; linarith only [hsum]
  -- 2. Split `harmPartial uL2 N = uL2 - diskLeray uL2 - (harmProj uL2 - harmPartial uL2 N)`!
  have hdecomp : harmPartial uL2 N = uL2 - diskLeray uL2 - (harmProj uL2 - harmPartial uL2 N) := by
    unfold diskLeray; abel
  have hmain := congrArg (fun f => inner ℝ f vL2) hdecomp
  rw [hin_q, inner_sub_left, inner_sub_left] at hmain
  -- Bound each of the 3 terms using `‖vL2‖ ≤ normGradL2Disk v = √2 * normL2Disk q`!
  have hv_grad_eq : normGradL2Disk v = Real.sqrt 2 * normL2Disk q := by
    have h1 : normGradL2Disk v ^ 2 = (Real.sqrt 2 * normL2Disk q) ^ 2 := by
      rw [hv_grad, mul_pow, Real.sq_sqrt (by norm_num)]
    have h2 := congrArg Real.sqrt h1
    rwa [Real.sqrt_sq (show 0 ≤ normGradL2Disk v from Real.sqrt_nonneg _),
      Real.sqrt_sq (show 0 ≤ Real.sqrt 2 * normL2Disk q from mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)] at h2
  have hv_L2_le : ‖vL2‖ ≤ Real.sqrt 2 * normL2Disk q := by
    rw [Lp.norm_toLp _ (disk_memLp_two hv_sm.continuous.continuousOn)]
    have hpoin := disk_poincare_vec hv_sm.contDiffOn hv_wall
    have hle : normL2Disk v ≤ normGradL2Disk v := by
      apply le_of_sq_le_sq _ (show 0 ≤ normGradL2Disk v from Real.sqrt_nonneg _)
      nlinarith [hpoin, sq_nonneg (normL2Disk v)]
    exact hle.trans_eq hv_grad_eq
  have ht1 : -inner ℝ uL2 vL2 ≤ Real.sqrt 2 * normGradL2Disk w * normL2Disk q := by
    have hneg_sm : ContDiffOn ℝ ∞ (fun x => -v x) ClosedDisk := hv_sm.contDiffOn.neg
    have hneg_wall : ∀ x : Space2, radSq2 x = 1 → -v x = 0 := fun x hx => by rw [hv_wall x hx, neg_zero]
    have hle := disk_negLap_inner_eq_grad hw hneg_sm hneg_wall
    have hin_eq : -inner ℝ uL2 vL2 = ∫ x in Disk, inner ℝ (negLap2RVecClosed w x) (-v x) := by
      rw [L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [(disk_memLp_two (negLap2RVecClosed_smooth hw).continuousOn).coeFn_toLp,
        (disk_memLp_two hv_sm.continuous.continuousOn).coeFn_toLp] with x h1 h2
      rw [h1, h2, inner_neg_right]
    have hgn : normGradL2Disk (fun x => -v x) = normGradL2Disk v := by
      have hsq : normGradL2Disk (fun x => -v x) ^ 2 = normGradL2Disk v ^ 2 := by
        rw [normGradL2Disk_sq_eq_classical hneg_sm, normGradL2Disk_sq_eq_classical hv_sm.contDiffOn]
        refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => Finset.sum_congr rfl fun i _ => ?_
        have hd : partial2 i (fun y => -v y) x = -(partial2 i v x) := by
          unfold partial2; rw [fderiv_fun_neg]; rfl
        rw [hd, norm_neg]
      have h2 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (show 0 ≤ normGradL2Disk (fun x => -v x) from Real.sqrt_nonneg _),
        Real.sqrt_sq (show 0 ≤ normGradL2Disk v from Real.sqrt_nonneg _)] at h2
    rw [hin_eq]
    refine hle.trans_eq ?_; rw [hgn, hv_grad_eq]; ring
  have ht2 : inner ℝ (diskLeray uL2) vL2 ≤ ‖diskLeray uL2‖ * (Real.sqrt 2 * normL2Disk q) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv_L2_le (norm_nonneg _))
  have ht3 : inner ℝ (harmProj uL2 - harmPartial uL2 N) vL2 ≤
      ‖harmProj uL2 - harmPartial uL2 N‖ * (Real.sqrt 2 * normL2Disk q) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv_L2_le (norm_nonneg _))
  have hsq_le : normL2Disk q ^ 2 ≤
      (Real.sqrt 2 * (normGradL2Disk w + ‖diskLeray uL2‖ + ‖harmProj uL2 - harmPartial uL2 N‖)) * normL2Disk q := by
    linarith only [hmain, ht1, ht2, ht3]
  rcases (show 0 ≤ normL2Disk q from ENNReal.toReal_nonneg).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  · exact le_of_mul_le_mul_right (by linarith [sq (normL2Disk q)]) hpos

private lemma complex_vector_classical {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3C}
    (hf : ContinuousOn f closedPipe) (hd : DifferentiableOn ℝ f PipeOpen)
    (hg : ContinuousOn g closedPipe) {i : Fin 3} (heq : ∀ x ∈ PipeOpen, partial3 i f x = g x)
    (hper : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) : HasWeakDerivPipe Lz i f g := by
  have hmf : MemLp f 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm ((hf.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.norm.pow 2))
  have hmg : MemLp g 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm ((hg.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hg.norm.pow 2))
  refine ⟨hmf, hmg, fun φ hφ => ?_⟩
  apply ext_inner_left ℝ
  intro v
  let e := innerSL ℝ v
  have he : ∀ x ∈ PipeOpen, partial3 i (e ∘ f) x = e (g x) := fun x hx => by
    have hdx := hd.differentiableAt (pipeOpen_isOpen.mem_nhds hx)
    rw [← heq x hx]
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i))
      (e.hasFDerivAt.comp x hdx.hasFDerivAt).fderiv
  have hsc := scalar_classical hL (e.continuous.comp_continuousOn hf)
    (fun x hx => e.differentiableAt.comp_differentiableWithinAt x (hd x hx))
    (e.continuous.comp_continuousOn hg) he (fun x hx => congrArg e (hper x hx))
  have hi1 := test_integrable hmf (test_partial_continuous hφ.1.1 i)
  have hi2 := test_integrable hmg hφ.1.1.continuous
  rw [inner_neg_right]
  change inner ℝ v (∫ x, partial3 i φ x • f x ∂pipeMeasure Lz) =
    -inner ℝ v (∫ x, φ x • g x ∂pipeMeasure Lz)
  rw [← integral_inner hi1 v, ← integral_inner hi2 v]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ← integral_complex_ofReal, ← integral_complex_ofReal]
  simpa only [real_inner_smul_right, Complex.ofReal_mul, Complex.real_smul, smul_eq_mul,
    Function.comp_apply, e, innerSL_apply_apply, pipeMeasure] using hsc.2.2 φ hφ

/-! ## 2. 3D Mode Lift `U = e^{i l z} (w, 0)` and 2D Stokes `H²(D)` Regularity -/

set_option maxHeartbeats 800000 in
/-- 2D Cattabriga–Solonnikov `H²(D)` Stokes regularity on the unit disk `D`, derived directly from
`LinearInputs.stokes_spectrum` via the 3D mode lift `U = e^{i (2π/Lz) z} (w, 0)` and `disk_harmPot_L2_le`. -/
theorem disk_stokes_H2_le {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    {w : Space2 → Space2} (hw : ContDiffOn ℝ ∞ w ClosedDisk)
    (hdiv : ∀ x ∈ Disk, div2R w x = 0)
    (hwall : ∀ x : Space2, radSq2 x = 1 → w x = 0) :
    let uL2 := (disk_memLp_two (negLap2RVecClosed_smooth hw).continuousOn).toLp (negLap2RVecClosed w)
    normH2Disk w ≤ diskStokesConst Lz hL HL * ‖diskLeray uL2‖ := by
  intro uL2
  have hlam : 1 ≤ lambda1Disk := by linarith [HL.lambda1_disk_gt]
  set A_h := diskLeray uL2
  set l : ℝ := 2 * Real.pi / Lz
  have hl_pos : 0 < l := div_pos (by positivity) hL
  -- Define 3D lifted velocity `U(x) = e^{i l x₂} (w(x₀, x₁), 0)`
  let proj2 : Space3 → Space2 := fun x => mkSpace2 (x 0) (x 1)
  have hproj2_sm : ContDiff ℝ ∞ proj2 := by
    have he : proj2 = fun x => x 0 • basis2 0 + x 1 • basis2 1 := by
      funext x; ext c; fin_cases c <;> simp [proj2, mkSpace2, basis2]
    rw [he]
    exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.smul contDiff_const)
  let phase (z : ℝ) : ℂ := Complex.exp (Complex.I * ((l * z : ℝ) : ℂ))
  have hphase_sm : ContDiff ℝ ∞ phase := by
    unfold phase
    exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))
  have hphase_norm (z : ℝ) : ‖phase z‖ = 1 := by
    unfold phase
    rw [show Complex.I * ((l * z : ℝ) : ℂ) = ((l * z : ℝ) : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I (l * z)
  have hphase_per (z : ℝ) : phase (z + Lz) = phase z := by
    unfold phase
    have h1 : l * (z + Lz) = l * z + 2 * Real.pi := by dsimp only [l]; field_simp [hL.ne']
    rw [h1, Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2 : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h2, Complex.exp_two_pi_mul_I, mul_one]
  have hphase_der (z : ℝ) : HasDerivAt phase (Complex.I * (l : ℂ) * phase z) z := by
    unfold phase
    have ha : HasDerivAt (fun s : ℝ => Complex.I * ((l * s : ℝ) : ℂ)) (Complex.I * (l : ℂ)) z := by
      have := ((hasDerivAt_id' z).const_mul l).ofReal_comp.const_mul Complex.I
      simpa using this
    simpa [mul_comm] using ha.cexp
  have hph (x : Space3) : HasFDerivAt (fun y : Space3 => phase (y 2))
      ((ContinuousLinearMap.toSpanSingleton ℝ (Complex.I * (l : ℂ) * phase (x 2))).comp
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ)) x := by
    exact (hphase_der (x 2)).hasFDerivAt.comp (f := fun y : Space3 => y 2) x
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hphase_mean : ∫ z in Ioo (0 : ℝ) Lz, phase z = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => ((Complex.I * (l : ℂ))⁻¹) * phase z) (f' := phase)
      (fun z _ => by
        have h2 := (hphase_der z).const_mul ((Complex.I * (l : ℂ))⁻¹)
        refine h2.congr_deriv ?_
        have hne : Complex.I * (l : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl_pos.ne')
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul])
      (hphase_sm.continuous.intervalIntegrable 0 Lz)
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc, show Lz = 0 + Lz by ring, hphase_per 0, sub_self]
  let U : Space3 → Space3C := fun x =>
    phase (x 2) • mkSpace3C ((w (proj2 x) 0 : ℝ) : ℂ) ((w (proj2 x) 1 : ℝ) : ℂ) 0
  -- First note: `normL2Disk w ≤ normGradL2Disk w ≤ ‖A_h‖`!
  have hL2_le_G : normL2Disk w ≤ normGradL2Disk w := by
    apply le_of_sq_le_sq _ (show 0 ≤ normGradL2Disk w from Real.sqrt_nonneg _)
    nlinarith [disk_poincare_vec hw hwall, sq_nonneg (normL2Disk w)]
  have hG_le_A : normGradL2Disk w ≤ ‖A_h‖ := by
    -- `inner ℝ wL2 A_h = inner ℝ wL2 uL2 = normGradL2Disk w ^ 2`!
    let wL2 : DiskSlice := (disk_memLp_two hw.continuousOn).toLp w
    have horth := inner_zeroBC_divFree_harmProj hw hdiv hwall uL2
    have hin_A : inner ℝ wL2 A_h = inner ℝ wL2 uL2 := by
      dsimp only [A_h]; unfold diskLeray; rw [inner_sub_right, horth, sub_zero]
    have hin_u : inner ℝ wL2 uL2 = normGradL2Disk w ^ 2 := by
      rw [L2.inner_def]
      have hcongr : (∫ x, inner ℝ (wL2 x) (uL2 x) ∂diskMeasure) =
          ∫ x in Disk, inner ℝ (w x) (negLap2RVecClosed w x) := by
        refine integral_congr_ae ?_
        filter_upwards [(disk_memLp_two hw.continuousOn).coeFn_toLp,
          (disk_memLp_two (negLap2RVecClosed_smooth hw).continuousOn).coeFn_toLp] with x h1 h2
        rw [h1, h2]
      rw [hcongr]
      have hwc (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => w x j) ClosedDisk :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
      have h0 := disk_lap_work_zero_scalar (hwc 0) (fun x hx => by rw [hwall x hx]; rfl)
      have h1 := disk_lap_work_zero_scalar (hwc 1) (fun x hx => by rw [hwall x hx]; rfl)
      have hG_sum : normGradL2Disk w ^ 2 = normGradL2Disk (fun x => w x 0) ^ 2 + normGradL2Disk (fun x => w x 1) ^ 2 := by
        rw [normGradL2Disk_sq_eq_classical hw, normGradL2Disk_sq_eq_classical (hwc 0), normGradL2Disk_sq_eq_classical (hwc 1)]
        have hi (j : Fin 2) : Integrable (fun x => ∑ i : Fin 2, ‖partial2 i (fun y => w y j) x‖ ^ 2) diskMeasure :=
          integrable_finsetSum _ fun i _ =>
            (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv (hwc j) i).2.1.aestronglyMeasurable).mp
              (disk_classical_weakDeriv (hwc j) i).2.1
        change (∫ x, ∑ i : Fin 2, ‖partial2 i w x‖ ^ 2 ∂diskMeasure) =
          (∫ x, ∑ i : Fin 2, ‖partial2 i (fun y => w y 0) x‖ ^ 2 ∂diskMeasure) +
          (∫ x, ∑ i : Fin 2, ‖partial2 i (fun y => w y 1) x‖ ^ 2 ∂diskMeasure)
        rw [← integral_add (hi 0) (hi 1)]
        refine setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => ?_
        have hd := ((hw.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
        have hcomp (i j : Fin 2) : partial2 i w x j = partial2 i (fun y => w y j) x := by
          unfold partial2
          exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
            ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv.symm
        simp only [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, hcomp]; ring
      have hi_c (j : Fin 2) : Integrable (fun x => lap2R (fun y => w y j) x * w x j) diskMeasure := by
        have h1' : Integrable (fun x => negLap2RVecClosed w x j * w x j) diskMeasure :=
          continuous_disk_integrable (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn
            (negLap2RVecClosed_smooth hw).continuousOn).mul
            ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hw.continuousOn))
        refine h1'.neg.congr ?_
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
        change -(negLap2RVecClosed w x j * w x j) = _
        rw [negLap2RVecClosed_eq hw hx]; fin_cases j <;> simp [lap2RVec, mkSpace2]
      have hsplit : (∫ x in Disk, inner ℝ (w x) (negLap2RVecClosed w x)) =
          -((∫ x in Disk, lap2R (fun y => w y 0) x * w x 0) + (∫ x in Disk, lap2R (fun y => w y 1) x * w x 1)) := by
        change (∫ x, inner ℝ (w x) (negLap2RVecClosed w x) ∂diskMeasure) =
          -((∫ x, lap2R (fun y => w y 0) x * w x 0 ∂diskMeasure) + ∫ x, lap2R (fun y => w y 1) x * w x 1 ∂diskMeasure)
        rw [← integral_add (hi_c 0) (hi_c 1), ← integral_neg]
        refine setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => ?_
        rw [negLap2RVecClosed_eq hw hx, PiLp.inner_apply, Fin.sum_univ_two]
        simp [lap2RVec, mkSpace2]; ring
      rw [hsplit, h0, h1, hG_sum]; ring
    have hcs := real_inner_le_norm wL2 A_h
    rw [hin_A, hin_u, Lp.norm_toLp _ (disk_memLp_two hw.continuousOn)] at hcs
    have hsq : normGradL2Disk w ^ 2 ≤ normGradL2Disk w * ‖A_h‖ :=
      hcs.trans (mul_le_mul_of_nonneg_right hL2_le_G (norm_nonneg _))
    rcases (show 0 ≤ normGradL2Disk w from Real.sqrt_nonneg _).eq_or_lt with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by linarith [sq (normGradL2Disk w)]) hpos
  -- Helper: Fubini `L²` norm of a mode-`l` lifted field `x ↦ phase (x 2) • f (proj2 x)`!
  have hmode_norm {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace ℂ F]
      (hsn : ∀ (c : ℂ) (v : F), ‖c • v‖ = ‖c‖ * ‖v‖)
      {f : Space2 → F} (hf_c : ContinuousOn f ClosedDisk) :
      MemLp (fun x : Space3 => phase (x 2) • f (proj2 x)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (fun x : Space3 => phase (x 2) • f (proj2 x)) = Real.sqrt Lz * normL2Disk f := by
    have hf_pipe_c : ContinuousOn (fun x : Space3 => phase (x 2) • f (proj2 x)) closedPipe :=
      (hphase_sm.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).continuousOn.smul
        (hf_c.comp hproj2_sm.continuous.continuousOn fun x hx => hx)
    have hmem : MemLp (fun x : Space3 => phase (x 2) • f (proj2 x)) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hf_pipe_c.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hf_pipe_c.norm.pow 2))
    refine ⟨hmem, ?_⟩
    have hsq : normL2Pipe Lz (fun x : Space3 => phase (x 2) • f (proj2 x)) ^ 2 = Lz * normL2Disk f ^ 2 := by
      rw [normL2Pipe_sq_eq_integral hmem, normL2Disk_sq_eq_integral (disk_memLp_two hf_c)]
      have hmp := pipe_preserving Lz
      have hint : Integrable (fun x : Space3 => ‖phase (x 2) • f (proj2 x)‖ ^ 2) (pipeMeasure Lz) :=
        continuous_pipe_integrable (hf_pipe_c.norm.pow 2)
      have hcomp := (hmp.integrable_comp hint.aestronglyMeasurable).mpr hint
      change (∫ x, ‖phase (x 2) • f (proj2 x)‖ ^ 2 ∂pipeMeasure Lz) = _
      rw [← hmp.integral_comp assemble.measurableEmbedding (fun x => ‖phase (x 2) • f (proj2 x)‖ ^ 2)]
      change (∫ p, ((fun x => ‖phase (x 2) • f (proj2 x)‖ ^ 2) ∘ assemble) p ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)))) = _
      rw [integral_prod _ hcomp]
      have hconst (xh : Horizontal) : (∫ z in Ioo (0 : ℝ) Lz, ‖phase (assemble (xh, z) 2) • f (proj2 (assemble (xh, z)))‖ ^ 2) =
          Lz * ‖f (mkSpace2 (xh 0) (xh 1))‖ ^ 2 := by
        have heq (z : ℝ) : ‖phase (assemble (xh, z) 2) • f (proj2 (assemble (xh, z)))‖ ^ 2 =
            ‖f (mkSpace2 (xh 0) (xh 1))‖ ^ 2 := by
          rw [hsn, hphase_norm, one_mul]; congr 2
        simp_rw [heq, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
      simp_rw [Function.comp_apply, hconst, integral_const_mul]
      congr 1
      let eD : Horizontal ≃ᵐ Space2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
      have hmpD : MeasurePreserving eD (volume.restrict splitDisk) diskMeasure := by
        have h1 : MeasurePreserving eD volume volume := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _
        have hpre : eD ⁻¹' Disk = splitDisk := by ext xh; rfl
        rw [← hpre]; exact h1.restrict_preimage_emb eD.measurableEmbedding Disk
      have hcov := hmpD.integral_comp eD.measurableEmbedding (fun y : Space2 => ‖f y‖ ^ 2)
      refine Eq.trans ?_ hcov
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      have he : mkSpace2 (a 0) (a 1) = eD a := by ext i; fin_cases i <;> rfl
      exact congrArg (fun y => ‖f y‖ ^ 2) he
    have h2 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (show 0 ≤ normL2Pipe Lz _ from ENNReal.toReal_nonneg),
      Real.sqrt_mul hL.le, Real.sqrt_sq (show 0 ≤ normL2Disk f from ENNReal.toReal_nonneg)] at h2
  -- Helper: classical complex partials of `U` and `InDomainLnu Lz U ∧ InHPipeC Lz U`
  have hU_sm : ContDiffOn ℝ ∞ U closedPipe := by
    have hw0 : ContDiffOn ℝ ∞ (fun x : Space3 => ((w (proj2 x) 0 : ℝ) : ℂ)) closedPipe :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw).comp
          hproj2_sm.contDiffOn fun x hx => hx)
    have hw1 : ContDiffOn ℝ ∞ (fun x : Space3 => ((w (proj2 x) 1 : ℝ) : ℂ)) closedPipe :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw).comp
          hproj2_sm.contDiffOn fun x hx => hx)
    have he : U = fun x => phase (x 2) • (((w (proj2 x) 0 : ℝ) : ℂ) • (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![1, 0, 0] +
        ((w (proj2 x) 1 : ℝ) : ℂ) • (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![0, 1, 0]) := by
      funext x; ext c; fin_cases c <;> simp [U, mkSpace3C]
    rw [he]
    exact (hphase_sm.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff).contDiffOn.smul
      ((hw0.smul contDiffOn_const).add (hw1.smul contDiffOn_const))
  have hU_per : IsAxialPeriodic Lz U := fun x => by
    dsimp only [U, shiftZ, proj2, mkSpace3, mkSpace2]
    simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hphase_per]
  have hU_wall : ∀ x : Space3, radSq3 x = 1 → U x = 0 := fun x hx => by
    dsimp only [U]
    have hw0 : w (proj2 x) = 0 := hwall (proj2 x) hx
    rw [hw0]; simp [mkSpace3C]
  -- First derivatives of the lifted mode on the open pipe.
  let hlift : Space2 →L[ℝ] Space3C :=
    ({ toFun := fun v => mkSpace3C (v 0 : ℂ) (v 1 : ℂ) 0
       map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace3C]
       map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace3C] } : Space2 →ₗ[ℝ] Space3C).toContinuousLinearMap
  have hproj2_fd (x : Space3) : fderiv ℝ proj2 x =
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).smulRight (basis2 0) +
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).smulRight (basis2 1) := by
    have he2 : proj2 = fun y => y 0 • basis2 0 + y 1 • basis2 1 := by
      funext y; ext c; fin_cases c <;> simp [proj2, mkSpace2, basis2]
    have h1 : HasFDerivAt proj2 ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).smulRight (basis2 0) +
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).smulRight (basis2 1)) x := by
      rw [he2]; exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).hasFDerivAt.smul_const _).add
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).hasFDerivAt.smul_const _)
    exact h1.fderiv
  have hmode_p01 (f : Space2 → Space2) (hf_o : ContDiffOn ℝ ∞ f Disk) (j : Fin 2)
      (x : Space3) (hx : x ∈ PipeOpen) :
      partial3 j.castSucc (fun y => phase (y 2) • hlift (f (proj2 y))) x =
      phase (x 2) • hlift (partial2 j f (proj2 x)) := by
    have hdf := (hf_o.contDiffAt (disk_isOpen.mem_nhds (show proj2 x ∈ Disk from hx))).differentiableAt (by simp)
    have hcomp := (hlift.hasFDerivAt.comp (proj2 x) hdf.hasFDerivAt).comp x
      (hproj2_sm.differentiable (by simp) x).hasFDerivAt
    unfold partial3
    rw [show fderiv ℝ (fun y => phase (y 2) • hlift (f (proj2 y))) x = _ from
      ((hph x).smul hcomp).fderiv]
    fin_cases j <;> simp [basis3, hproj2_fd, basis2, partial2]
  have hU_p1 (j : Fin 2) (x : Space3) (hx : x ∈ PipeOpen) :
      partial3 j.castSucc U x = phase (x 2) • hlift (partial2 j w (proj2 x)) :=
    hmode_p01 w (hw.mono disk_sub_closed) j x hx
  have hU_p2 (x : Space3) (hx : x ∈ PipeOpen) : partial3 2 U x = (Complex.I * (l : ℂ)) • U x := by
    have hdf := ((hw.mono disk_sub_closed).contDiffAt
      (disk_isOpen.mem_nhds (show proj2 x ∈ Disk from hx))).differentiableAt (by simp)
    have hcomp := (hlift.hasFDerivAt.comp (proj2 x) hdf.hasFDerivAt).comp x
      (hproj2_sm.differentiable (by simp) x).hasFDerivAt
    unfold partial3
    rw [show fderiv ℝ U x = _ from ((hph x).smul hcomp).fderiv]
    change _ = (Complex.I * (l : ℂ)) • (phase (x 2) • hlift (w (proj2 x)))
    simp [basis3, hproj2_fd, smul_smul]
  have hlift_norm (v : Space2) : ‖hlift v‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [hlift, mkSpace3C]
  have hU_norm (x : Space3) : ‖U x‖ = ‖w (proj2 x)‖ := by
    change ‖phase (x 2) • hlift (w (proj2 x))‖ = _
    rw [norm_smul, hphase_norm, one_mul, hlift_norm]
  -- The same weak derivatives are used in the domain and in the norm comparison.
  have hU_m : MemLp U 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hU_sm.continuousOn.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hU_sm.continuousOn.norm.pow 2))
  have hwk1 (i : Fin 3) : HasWeakDerivPipe Lz i U (partial3 i U) := by
    let gi : Space3 → Space3C := fun x => fderivWithin ℝ U closedPipe x (basis3 i)
    have hgi_c : ContinuousOn gi closedPipe :=
      ((hU_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hgi_eq : ∀ x ∈ PipeOpen, partial3 i U x = gi x := fun x hx =>
      (congrArg (fun L : Space3 →L[ℝ] Space3C => L (basis3 i))
        (fderivWithin_of_mem_nhds (s := closedPipe) (f := U)
          (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed))).symm
    have hvc := complex_vector_classical hL hU_sm.continuousOn ((hU_sm.mono open_sub_closed).differentiableOn (by simp))
      hgi_c hgi_eq (fun x _ => hU_per x)
    refine weak_congr hvc (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hgi_eq x hx.1).symm
  have hU_H1 : InH1Pipe Lz U := ⟨hU_m, fun i => ⟨_, hwk1 i⟩⟩
  have hU_wd1 (j : Fin 3) : weakDerivPipe Lz j U =ᵐ[pipeMeasure Lz] partial3 j U :=
    weak_unique hL (hU_H1.weak j) (hwk1 j)
  have hwk2 (i j : Fin 3) : HasWeakDerivPipe Lz i (weakDerivPipe Lz j U) (partial3 i (partial3 j U)) := by
    let gj : Space3 → Space3C := fun x => fderivWithin ℝ U closedPipe x (basis3 j)
    have hgj_sm : ContDiffOn ℝ ∞ gj closedPipe :=
      (hU_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
    let gij : Space3 → Space3C := fun x => fderivWithin ℝ gj closedPipe x (basis3 i)
    have hgij_c : ContinuousOn gij closedPipe :=
      ((hgj_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hgj_eq : ∀ x ∈ PipeOpen, partial3 j U x = gj x := fun x hx =>
      (congrArg (fun L : Space3 →L[ℝ] Space3C => L (basis3 j))
        (fderivWithin_of_mem_nhds (s := closedPipe) (f := U)
          (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed))).symm
    have hgj_per : ∀ x ∈ PipeOpen, gj (shiftZ Lz x) = gj x := fun x hx => by
      rw [← hgj_eq _ hx, ← hgj_eq _ (show shiftZ Lz x ∈ PipeOpen from hx)]
      exact partial3_periodic hU_per j x
    have hgij_eq : ∀ x ∈ PipeOpen, partial3 i gj x = gij x := fun x hx =>
      (congrArg (fun L : Space3 →L[ℝ] Space3C => L (basis3 i))
        (fderivWithin_of_mem_nhds (s := closedPipe) (f := gj)
          (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed))).symm
    have hvc := complex_vector_classical hL hgj_sm.continuousOn ((hgj_sm.mono open_sub_closed).differentiableOn (by simp))
      hgij_c hgij_eq hgj_per
    have hae1 : gj =ᵐ[pipeMeasure Lz] weakDerivPipe Lz j U := by
      filter_upwards [hU_wd1 j, ae_restrict_mem (fund_measurable Lz)] with x h1 hx
      rw [h1, hgj_eq x hx.1]
    have hae2 : gij =ᵐ[pipeMeasure Lz] partial3 i (partial3 j U) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hev : gj =ᶠ[𝓝 x] partial3 j U := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using (hgj_eq y hy).symm
      rw [← hgij_eq x hx.1]; unfold partial3; rw [hev.fderiv_eq]; rfl
    exact weak_congr hvc hae1 hae2
  have hU_H2 : InH2Pipe Lz U :=
    ⟨hU_H1, fun j => ⟨(hU_H1.weak j).2.1, fun i => ⟨_, hwk2 i j⟩⟩⟩
  have hU_wd2 (i j : Fin 3) : weakDerivPipe Lz i (weakDerivPipe Lz j U) =ᵐ[pipeMeasure Lz]
      partial3 i (partial3 j U) := weak_unique hL ((hU_H2.2 j).weak i) (hwk2 i j)
  have hU_dom : InDomainLnu Lz U ∧ InHPipeC Lz U := by
    have hU_div : ∀ x ∈ PipeOpen, div3C U x = 0 := fun x hx => by
      have hdU := ((hU_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
      have hdw := ((hw.mono disk_sub_closed).contDiffAt
        (disk_isOpen.mem_nhds (show proj2 x ∈ Disk from hx))).differentiableAt (by simp)
      have hcoord (j : Fin 2) : partial3 j.castSucc (fun y => U y j.castSucc) x =
          phase (x 2) * ((partial2 j (fun y => w y j) (proj2 x) : ℝ) : ℂ) := by
        have h3 : partial3 j.castSucc (fun y => U y j.castSucc) x = partial3 j.castSucc U x j.castSucc :=
          congrArg (fun L : Space3 →L[ℝ] ℂ => L (basis3 j.castSucc))
            ((PiLp.proj 2 (fun _ : Fin 3 => ℂ) j.castSucc : Space3C →L[ℝ] ℂ).hasFDerivAt.comp x hdU.hasFDerivAt).fderiv
        have h2 : partial2 j (fun y => w y j) (proj2 x) = partial2 j w (proj2 x) j :=
          congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 j))
            ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp (proj2 x) hdw.hasFDerivAt).fderiv
        rw [h3, hU_p1 j x hx, h2]
        fin_cases j <;> rfl
      have h0 := hcoord 0
      have h1 := hcoord 1
      have h2 : partial3 2 (fun y => U y 2) x = 0 := by
        have he : (fun y => U y 2) = fun _ => (0 : ℂ) := funext fun y => by simp [U, mkSpace3C]
        rw [he]; simp [partial3]
      unfold div3C
      rw [Fin.sum_univ_three, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, h0, h1, h2, add_zero, ← mul_add, ← Complex.ofReal_add]
      have hd := hdiv (proj2 x) hx; unfold div2R at hd; rw [Fin.sum_univ_two] at hd
      rw [hd, Complex.ofReal_zero, mul_zero]
    have hU_sol : IsSolenoidalPipeC Lz U := by
      refine ⟨hU_m, fun φ hφ => ?_⟩
      -- Integrate by parts using `pressure_work_zero` on real & imaginary parts of `U` and `φ`!
      have hreal_ibp (uR : Space3 → Space3) (pR : Space3 → ℝ)
          (huR : ContDiffOn ℝ ∞ uR closedPipe) (huP : IsAxialPeriodic Lz uR)
          (huW : ∀ x, radSq3 x = 1 → uR x = 0) (huD : ∀ x ∈ PipeOpen, div3R uR x = 0)
          (hpR : ContDiffOn ℝ ∞ pR closedPipe) (hpP : ∀ x ∈ PipeOpen, pR (shiftZ Lz x) = pR x) :
          ∫ x in PipeFund Lz, inner ℝ (uR x) (grad3R pR x) = 0 := by
        have h := (pressure_work_zero hL huR huP huW huD hpR hpP).2
        rw [← h]; exact setIntegral_congr_fun (fund_measurable Lz) fun x _ => real_inner_comm _ _
      let Ur : Space3 → Space3 := fun x => mkSpace3 (U x 0).re (U x 1).re (U x 2).re
      let Ui : Space3 → Space3 := fun x => mkSpace3 (U x 0).im (U x 1).im (U x 2).im
      let φr : Space3 → ℝ := fun x => (φ x).re
      let φi : Space3 → ℝ := fun x => (φ x).im
      let hreC : Space3C →L[ℝ] Space3 :=
        ({ toFun := fun v => mkSpace3 (v 0).re (v 1).re (v 2).re
           map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace3]
           map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace3] } : Space3C →ₗ[ℝ] Space3).toContinuousLinearMap
      let himC : Space3C →L[ℝ] Space3 :=
        ({ toFun := fun v => mkSpace3 (v 0).im (v 1).im (v 2).im
           map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace3]
           map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace3] } : Space3C →ₗ[ℝ] Space3).toContinuousLinearMap
      have hUr_sm : ContDiffOn ℝ ∞ Ur closedPipe := hreC.contDiff.comp_contDiffOn hU_sm
      have hUi_sm : ContDiffOn ℝ ∞ Ui closedPipe := himC.contDiff.comp_contDiffOn hU_sm
      have hUr_per : IsAxialPeriodic Lz Ur := fun x => congrArg hreC (hU_per x)
      have hUi_per : IsAxialPeriodic Lz Ui := fun x => congrArg himC (hU_per x)
      have hUr_w : ∀ x, radSq3 x = 1 → Ur x = 0 := fun x hx => by change hreC (U x) = 0; rw [hU_wall x hx, map_zero]
      have hUi_w : ∀ x, radSq3 x = 1 → Ui x = 0 := fun x hx => by change himC (U x) = 0; rw [hU_wall x hx, map_zero]
      have hdiv_re_im (x : Space3) (hx : x ∈ PipeOpen) : div3R Ur x = 0 ∧ div3R Ui x = 0 := by
        have hd := hU_div x hx
        have hcomp (i : Fin 3) : partial3 i (fun y => Ur y i) x = (partial3 i (fun y => U y i) x).re ∧
            partial3 i (fun y => Ui y i) x = (partial3 i (fun y => U y i) x).im := by
          have hdi : DifferentiableAt ℝ (fun y => U y i) x :=
            (((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : Space3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
              (hU_sm.mono open_sub_closed) |>.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
          have hr_eq : (fun y => Ur y i) = fun y => Complex.reCLM (U y i) := funext fun y => by fin_cases i <;> simp [Ur, mkSpace3]
          have hi_eq : (fun y => Ui y i) = fun y => Complex.imCLM (U y i) := funext fun y => by fin_cases i <;> simp [Ui, mkSpace3]
          constructor
          · rw [hr_eq]; unfold partial3
            exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) (Complex.reCLM.hasFDerivAt.comp x hdi.hasFDerivAt).fderiv
          · rw [hi_eq]; unfold partial3
            exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) (Complex.imCLM.hasFDerivAt.comp x hdi.hasFDerivAt).fderiv
        constructor
        · unfold div3R; simp_rw [(hcomp _).1, ← Complex.re_sum]; exact congrArg Complex.re hd
        · unfold div3R; simp_rw [(hcomp _).2, ← Complex.im_sum]; exact congrArg Complex.im hd
      have hφr_sm : ContDiffOn ℝ ∞ φr closedPipe := (Complex.reCLM.contDiff.comp hφ.1).contDiffOn
      have hφi_sm : ContDiffOn ℝ ∞ φi closedPipe := (Complex.imCLM.contDiff.comp hφ.1).contDiffOn
      have h00 := hreal_ibp Ur φr hUr_sm hUr_per hUr_w (fun x hx => (hdiv_re_im x hx).1) hφr_sm (fun x _ => congrArg Complex.re (hφ.2 x))
      have h11 := hreal_ibp Ui φi hUi_sm hUi_per hUi_w (fun x hx => (hdiv_re_im x hx).2) hφi_sm (fun x _ => congrArg Complex.im (hφ.2 x))
      have h01 := hreal_ibp Ur φi hUr_sm hUr_per hUr_w (fun x hx => (hdiv_re_im x hx).1) hφi_sm (fun x _ => congrArg Complex.im (hφ.2 x))
      have h10 := hreal_ibp Ui φr hUi_sm hUi_per hUi_w (fun x hx => (hdiv_re_im x hx).2) hφr_sm (fun x _ => congrArg Complex.re (hφ.2 x))
      have hgrad_c : Continuous (grad3C φ) := by
        have he : grad3C φ = fun x => WithLp.toLp 2 fun i => partial3 i φ x := rfl
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => test_partial_continuous hφ.1 i)
      have hint_in : Integrable (fun x => inner ℂ (U x) (grad3C φ x)) (pipeMeasure Lz) :=
        pipe_inner_integrable hU_m (pipe_continuous_l2 hgrad_c Lz)
      have hpart_ri (i : Fin 3) (x : Space3) : (partial3 i φ x).re = partial3 i φr x ∧ (partial3 i φ x).im = partial3 i φi x := by
        have hdi := hφ.1.differentiable (by simp) x
        exact ⟨(congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) (Complex.reCLM.hasFDerivAt.comp x hdi.hasFDerivAt).fderiv).symm,
               (congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) (Complex.imCLM.hasFDerivAt.comp x hdi.hasFDerivAt).fderiv).symm⟩
      have hpt_re (x : Space3) : (inner ℂ (U x) (grad3C φ x)).re =
          inner ℝ (Ur x) (grad3R φr x) + inner ℝ (Ui x) (grad3R φi x) := by
        rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, grad3C, grad3R,
          WithLp.equiv_symm_apply, Ur, Ui, mkSpace3, (hpart_ri i x).1, (hpart_ri i x).2]
        fin_cases i <;> simp
      have hpt_im (x : Space3) : (inner ℂ (U x) (grad3C φ x)).im =
          inner ℝ (Ur x) (grad3R φi x) - inner ℝ (Ui x) (grad3R φr x) := by
        rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Complex.im_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im, grad3C, grad3R,
          WithLp.equiv_symm_apply, Ur, Ui, mkSpace3, (hpart_ri i x).1, (hpart_ri i x).2]
        fin_cases i <;> simp <;> ring
      apply Complex.ext
      · rw [Complex.zero_re]; change Complex.reCLM (∫ x, inner ℂ (U x) (grad3C φ x) ∂pipeMeasure Lz) = 0
        rw [← Complex.reCLM.integral_comp_comm hint_in]
        have hi_a : Integrable (fun x => inner ℝ (Ur x) (grad3R φr x)) (pipeMeasure Lz) :=
          continuous_pipe_integrable (hUr_sm.continuousOn.inner
            ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => test_partial_continuous (Complex.reCLM.contDiff.comp hφ.1) i) |>.continuousOn))
        have hi_b : Integrable (fun x => inner ℝ (Ui x) (grad3R φi x)) (pipeMeasure Lz) :=
          continuous_pipe_integrable (hUi_sm.continuousOn.inner
            ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => test_partial_continuous (Complex.imCLM.contDiff.comp hφ.1) i) |>.continuousOn))
        have hcongr : (∫ x, Complex.reCLM (inner ℂ (U x) (grad3C φ x)) ∂pipeMeasure Lz) =
            (∫ x, inner ℝ (Ur x) (grad3R φr x) ∂pipeMeasure Lz) + ∫ x, inner ℝ (Ui x) (grad3R φi x) ∂pipeMeasure Lz := by
          rw [← integral_add hi_a hi_b]; exact integral_congr_ae (ae_of_all _ fun x => hpt_re x)
        rw [hcongr]; change (∫ x in PipeFund Lz, inner ℝ (Ur x) (grad3R φr x)) + ∫ x in PipeFund Lz, inner ℝ (Ui x) (grad3R φi x) = 0
        rw [h00, h11, add_zero]
      · rw [Complex.zero_im]; change Complex.imCLM (∫ x, inner ℂ (U x) (grad3C φ x) ∂pipeMeasure Lz) = 0
        rw [← Complex.imCLM.integral_comp_comm hint_in]
        have hi_a : Integrable (fun x => inner ℝ (Ur x) (grad3R φi x)) (pipeMeasure Lz) :=
          continuous_pipe_integrable (hUr_sm.continuousOn.inner
            ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => test_partial_continuous (Complex.imCLM.contDiff.comp hφ.1) i) |>.continuousOn))
        have hi_b : Integrable (fun x => inner ℝ (Ui x) (grad3R φr x)) (pipeMeasure Lz) :=
          continuous_pipe_integrable (hUi_sm.continuousOn.inner
            ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => test_partial_continuous (Complex.reCLM.contDiff.comp hφ.1) i) |>.continuousOn))
        have hcongr : (∫ x, Complex.imCLM (inner ℂ (U x) (grad3C φ x)) ∂pipeMeasure Lz) =
            (∫ x, inner ℝ (Ur x) (grad3R φi x) ∂pipeMeasure Lz) - ∫ x, inner ℝ (Ui x) (grad3R φr x) ∂pipeMeasure Lz := by
          rw [← integral_sub hi_a hi_b]; exact integral_congr_ae (ae_of_all _ fun x => hpt_im x)
        rw [hcongr]; change (∫ x in PipeFund Lz, inner ℝ (Ur x) (grad3R φi x)) - ∫ x in PipeFund Lz, inner ℝ (Ui x) (grad3R φr x) = 0
        rw [h01, h10, sub_self]
    have hU_zero_mean : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz U x = 0 := by
      refine ae_of_all _ fun x => ?_
      unfold axialMeanC U
      have he (z : ℝ) : phase (mkSpace3 (x 0) (x 1) z 2) •
          mkSpace3C ((w (proj2 (mkSpace3 (x 0) (x 1) z)) 0 : ℝ) : ℂ) ((w (proj2 (mkSpace3 (x 0) (x 1) z)) 1 : ℝ) : ℂ) 0 =
          phase z • mkSpace3C ((w (proj2 x) 0 : ℝ) : ℂ) ((w (proj2 x) 1 : ℝ) : ℂ) 0 := by
        congr 1
      simp_rw [he, integral_smul_const, hphase_mean, zero_smul, smul_zero]
    -- Approximate the lifted velocity in H¹ by smooth periodic tests.
    have hU_H10 : InH10Pipe Lz U := by
      refine ⟨hU_H1, fun ε hε => ?_⟩
      -- The radial cutoff preserves periodicity and vanishes near the wall.
      let B0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
      let η : ℝ → ℝ := fun t => 1 - B0 t
      have hη_sm : ContDiff ℝ ∞ η := contDiff_const.sub B0.contDiff
      have hη_zero : ∀ t : ℝ, |t| ≤ 1 / 2 → η t = 0 := fun t ht => by
        dsimp only [η]
        have hm : t ∈ Metric.closedBall (0 : ℝ) B0.rIn := by
          change dist t 0 ≤ (1 / 2 : ℝ); rwa [Real.dist_eq, sub_zero]
        rw [B0.one_of_mem_closedBall hm, sub_self]
      have hη_one : ∀ t : ℝ, 1 ≤ |t| → η t = 1 := fun t ht => by
        dsimp only [η]
        have hnot : t ∉ Metric.ball (0 : ℝ) 1 := by simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]; exact ht
        have h0 : B0 t = 0 := by by_contra hne; exact hnot (B0.support_eq ▸ Function.mem_support.mpr hne)
        rw [h0, sub_zero]
      -- Derivative bound for `B0` and vanishing rate of `w` near `∂D`
      obtain ⟨M_B, hM_B⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv B0 t| ≤ M := by
        have hB : ContDiff ℝ ∞ B0 := B0.contDiff
        obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)).bddAbove_image
          (f := fun t : ℝ => |deriv B0 t|) ((hB.continuous_deriv (by simp)).abs.continuousOn)
        refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
        by_cases ht : t ∈ Icc (-2 : ℝ) 2
        · exact (hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)
        · have hnot : t ∉ Metric.closedBall (0 : ℝ) 1 := by
            simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
            simp only [mem_Icc, not_and_or, not_le] at ht
            rcases ht with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hev : B0 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnot] with s hs
            by_contra hne
            have hmem : s ∈ Metric.ball (0 : ℝ) 1 := B0.support_eq ▸ Function.mem_support.mpr hne
            exact hs (Metric.ball_subset_closedBall hmem)
          rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
      obtain ⟨M_w, hM_w_nn, hM_w_val, hM_w_grad⟩ : ∃ M : ℝ, 0 ≤ M ∧
          (∀ y ∈ ClosedDisk, ‖w y‖ ≤ M * (1 - radSq2 y)) ∧
          (∀ x ∈ PipeOpen, ‖U x‖ ≤ M ∧ ∀ i : Fin 3, ‖partial3 i U x‖ ≤ M) := by
        -- Compactness on `ClosedDisk` gives `M0` for `‖w‖` and `‖fderivWithin w‖`
        have hCD_convex : Convex ℝ ClosedDisk := by
          have he : ClosedDisk = Metric.closedBall (0 : Space2) 1 := by
            ext x; simp only [ClosedDisk, Metric.mem_closedBall, dist_zero_right,
              EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sqrt_le_one]; rfl
          rw [he]; exact convex_closedBall 0 1
        have hd_c : ContinuousOn (fun y => ‖fderivWithin ℝ w ClosedDisk y‖) ClosedDisk :=
          (hw.fderivWithin closedDisk_unique (m := ∞) (by simp)).continuousOn.norm
        obtain ⟨M1, hM1⟩ := closedDisk_compact.bddAbove_image hw.continuousOn.norm
        obtain ⟨M2, hM2⟩ := closedDisk_compact.bddAbove_image hd_c
        let M : ℝ := max 1 (max (2 * max M1 0 + 2 * max M2 0) ((1 + l) * max M1 0 + max M2 0))
        have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
        have hM1_bd : ∀ y ∈ ClosedDisk, ‖w y‖ ≤ max M1 0 := fun y hy => (hM1 (mem_image_of_mem _ hy)).trans (le_max_left _ _)
        have hM2_bd : ∀ y ∈ ClosedDisk, ‖fderivWithin ℝ w ClosedDisk y‖ ≤ max M2 0 := fun y hy =>
          (hM2 (mem_image_of_mem _ hy)).trans (le_max_left _ _)
        have hval : ∀ y ∈ ClosedDisk, ‖w y‖ ≤ M * (1 - radSq2 y) := by
          intro y hy
          by_cases hy0 : radSq2 y ≤ 1 / 4
          · have h1 : (3 / 4 : ℝ) ≤ 1 - radSq2 y := by linarith
            have h2 : max M1 0 ≤ M * (3 / 4) := by
              have : 2 * max M1 0 ≤ M := le_trans (le_add_of_nonneg_right (by positivity))
                (le_trans (le_max_left _ _) (le_max_right _ _))
              nlinarith [le_max_right M1 0]
            exact (hM1_bd y hy).trans (h2.trans (mul_le_mul_of_nonneg_left h1 hM_nn))
          · push Not at hy0
            have hr_pos : 0 < Real.sqrt (radSq2 y) := Real.sqrt_pos.mpr (by linarith)
            have hr_le : Real.sqrt (radSq2 y) ≤ 1 := by
              rw [Real.sqrt_le_one]; exact hy
            let r := Real.sqrt (radSq2 y)
            let dir : Space2 := r⁻¹ • y
            have hdir_norm : ‖dir‖ = 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
              have hny : ‖y‖ = r := by
                rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
                simp only [Real.norm_eq_abs, sq_abs]; rfl
              rw [hny, inv_mul_cancel₀ hr_pos.ne']
            have hdir_wall : radSq2 dir = 1 := by
              have hny : ‖dir‖ ^ 2 = radSq2 dir := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]; rfl
              rw [← hny, hdir_norm, one_pow]
            have hγ_mvt : ‖w y‖ ≤ max M2 0 * (1 - r) := by
              have hdir : dir ∈ ClosedDisk := hdir_wall.le
              have hdist : ‖y - dir‖ = 1 - r := by
                have he : y - dir = (r - 1) • dir := by
                  rw [sub_smul, one_smul]
                  dsimp only [dir]
                  rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
                rw [he, norm_smul, hdir_norm, mul_one, Real.norm_eq_abs,
                  abs_of_nonpos (sub_nonpos.mpr hr_le), neg_sub]
              have h := hCD_convex.norm_image_sub_le_of_norm_fderivWithin_le
                (hw.differentiableOn (by simp)) hM2_bd hdir hy
              rwa [hwall dir hdir_wall, sub_zero, hdist] at h
            have h1mr : 1 - r ≤ 1 - radSq2 y := by
              have hsq : r ^ 2 = radSq2 y := Real.sq_sqrt (by linarith)
              nlinarith [hr_pos, hr_le, hsq]
            have hM2_le : max M2 0 ≤ M := le_trans (by linarith [le_max_right M1 0, le_max_right M2 0])
              (le_trans (le_max_left _ _) (le_max_right _ _))
            exact hγ_mvt.trans (mul_le_mul hM2_le h1mr (sub_nonneg.mpr hr_le) hM_nn)
        refine ⟨M, hM_nn, hval, fun x hx => ⟨?_, fun i => ?_⟩⟩
        · rw [hU_norm]
          exact (hM1_bd _ (disk_sub_closed hx)).trans (by
            have : 2 * max M1 0 ≤ M := le_trans (le_add_of_nonneg_right (by positivity))
              (le_trans (le_max_left _ _) (le_max_right _ _))
            linarith [le_max_right M1 0])
        · -- Bound `‖partial3 i U x‖ ≤ M`
          have hnorm_le : ‖partial3 i U x‖ ≤ (1 + l) * max M1 0 + max M2 0 := by
            have hp : proj2 x ∈ Disk := hx
            have hhor (j : Fin 2) : ‖partial3 j.castSucc U x‖ ≤ (1 + l) * max M1 0 + max M2 0 := by
              rw [hU_p1 j x hx, norm_smul, hphase_norm, one_mul, hlift_norm]
              unfold partial2
              rw [← fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hp) disk_sub_closed)]
              refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
              rw [show ‖basis2 j‖ = 1 by simp [basis2], mul_one]
              exact (hM2_bd _ (disk_sub_closed hp)).trans (le_add_of_nonneg_left
                (mul_nonneg (by positivity) (le_max_right _ _)))
            fin_cases i
            · exact hhor 0
            · exact hhor 1
            · change ‖partial3 2 U x‖ ≤ _
              rw [hU_p2 x hx, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg hl_pos.le, hU_norm]
              have h1' := mul_le_mul_of_nonneg_left (hM1_bd _ (disk_sub_closed hp)) hl_pos.le
              linarith [le_max_right M1 0, le_max_right M2 0]
          exact hnorm_le.trans (le_trans (le_max_right _ _) (le_max_right _ _))
      have radSq3_contDiff : ContDiff ℝ ∞ radSq3 :=
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.pow 2).add
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.pow 2)
      -- Construct `φ n (x) = η((1 - radSq3 x)*(n+2)) • U x` on `PipeOpen`, `0` outside
      let φ : ℕ → Space3 → Space3C := fun n x =>
        if radSq3 x < 1 then (η ((1 - radSq3 x) * ((n : ℝ) + 2)) : ℝ) • U x else 0
      have hφ_test (n : ℕ) : IsSmoothPeriodicPipeTest Lz (φ n) := by
        have hc : ContDiff ℝ ∞ (φ n) := by
          rw [contDiff_iff_contDiffAt]
          intro x
          by_cases hx : radSq3 x < 1
          · have hev : φ n =ᶠ[𝓝 x] fun y => (η ((1 - radSq3 y) * ((n : ℝ) + 2)) : ℝ) • U y := by
              filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
              dsimp only [φ]; rw [ite_eq_left (show radSq3 y < 1 from hy)]
            refine ContDiffAt.congr_of_eventuallyEq ?_ hev
            have h1 : ContDiffAt ℝ ∞ (fun y : Space3 => η ((1 - radSq3 y) * ((n : ℝ) + 2))) x :=
              (hη_sm.comp ((contDiff_const.sub radSq3_contDiff).mul contDiff_const)).contDiffAt
            have h2 : ContDiffAt ℝ ∞ U x := (hU_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)
            exact h1.smul h2
          · push Not at hx
            have hopen : IsOpen {y : Space3 | 1 - 1 / (2 * ((n : ℝ) + 2)) < radSq3 y} :=
              isOpen_lt continuous_const radSq3_contDiff.continuous
            have hmem : 1 - 1 / (2 * ((n : ℝ) + 2)) < radSq3 x := by
              have : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
              linarith
            have hev : φ n =ᶠ[𝓝 x] fun _ => (0 : Space3C) := by
              filter_upwards [hopen.mem_nhds hmem] with y hy
              dsimp only [φ]
              by_cases hyl : radSq3 y < 1
              · rw [ite_eq_left hyl]
                have hle : |(1 - radSq3 y) * ((n : ℝ) + 2)| ≤ 1 / 2 := by
                  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hyl.le) (by positivity))]
                  have h1 : 1 - radSq3 y < 1 / (2 * ((n : ℝ) + 2)) := by linarith [hy]
                  have h2 := mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
                  calc (1 - radSq3 y) * ((n : ℝ) + 2) ≤ (1 / (2 * ((n : ℝ) + 2))) * ((n : ℝ) + 2) := h2
                    _ = 1 / 2 := by field_simp
                rw [hη_zero _ hle, zero_smul]
              · rw [ite_eq_right hyl]
            exact contDiffAt_const.congr_of_eventuallyEq hev
        have hper : IsAxialPeriodic Lz (φ n) := fun x => by
          have hr : radSq3 (shiftZ Lz x) = radSq3 x := by simp [radSq3, shiftZ, mkSpace3]
          dsimp only [φ]; rw [hr, hU_per x]
        let r0 : ℝ := Real.sqrt (1 - 1 / (2 * ((n : ℝ) + 2)))
        have hr0_lt : r0 < 1 := by
          rw [Real.sqrt_lt' one_pos, one_pow]
          exact sub_lt_self _ (by positivity)
        refine ⟨⟨hc, hper⟩, r0, hr0_lt, fun x hx => ?_⟩
        have hge : 1 - 1 / (2 * ((n : ℝ) + 2)) ≤ radSq3 x := by
          have h1 : r0 ^ 2 ≤ rad3 x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
          have hnn : 0 ≤ 1 - 1 / (2 * ((n : ℝ) + 2)) := by
            have : 1 / (2 * ((n : ℝ) + 2)) ≤ (1 / 4 : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith
          dsimp only [r0] at h1
          rw [Real.sq_sqrt hnn, rad3, Real.sq_sqrt (by unfold radSq3; positivity)] at h1
          exact h1
        dsimp only [φ]
        by_cases hxl : radSq3 x < 1
        · rw [ite_eq_left hxl]
          have hle : |(1 - radSq3 x) * ((n : ℝ) + 2)| ≤ 1 / 2 := by
            rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hxl.le) (by positivity))]
            have h1 : 1 - radSq3 x ≤ 1 / (2 * ((n : ℝ) + 2)) := by linarith
            calc (1 - radSq3 x) * ((n : ℝ) + 2) ≤ (1 / (2 * ((n : ℝ) + 2))) * ((n : ℝ) + 2) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = 1 / 2 := by field_simp
          rw [hη_zero _ hle, zero_smul]
        · rw [ite_eq_right hxl]
      -- Show `normH1Pipe Lz (U - φ n) → 0` via DCT!
      have hψ_L2 : Tendsto (fun n => normL2Pipe Lz (fun x => U x - φ n x) ^ 2) atTop (𝓝 0) := by
        have hsq (n : ℕ) : normL2Pipe Lz (fun x => U x - φ n x) ^ 2 = ∫ x in PipeFund Lz, ‖U x - φ n x‖ ^ 2 := by
          have hsm : ContDiffOn ℝ ∞ (fun x => U x - φ n x) closedPipe := hU_sm.sub (hφ_test n).1.1.contDiffOn
          have hm : MemLp (fun x => U x - φ n x) 2 (pipeMeasure Lz) :=
            (memLp_two_iff_integrable_sq_norm
              ((hsm.continuousOn.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz))).mpr
              (continuous_pipe_integrable (hsm.continuousOn.norm.pow 2))
          exact normL2Pipe_sq_eq_integral hm
        simp_rw [hsq]
        have h0 : (0 : ℝ) = ∫ _ in PipeFund Lz, (0 : ℝ) := by simp
        rw [h0]
        have : IsFiniteMeasure (volume.restrict (PipeFund Lz)) := pipe_finite Lz
        refine tendsto_integral_of_dominated_convergence (fun _ => M_w ^ 2) ?_ (integrable_const _) ?_ ?_
        · intro n
          exact (((hU_sm.sub (hφ_test n).1.1.contDiffOn).continuousOn.mono fun _ h => open_sub_closed h.1).norm.pow 2).aestronglyMeasurable
            (fund_measurable Lz)
        · intro n; filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          have hxl : radSq3 x < 1 := hx.1
          have hsub : U x - φ n x = (B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) : ℝ) • U x := by
            dsimp only [φ]; rw [ite_eq_left hxl]; dsimp only [η]; rw [sub_smul, one_smul]; abel
          rw [hsub, Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg B0.nonneg]
          have hle : B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) * ‖U x‖ ≤ M_w :=
            (mul_le_mul B0.le_one (hM_w_grad x hx.1).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact pow_le_pow_left₀ (mul_nonneg B0.nonneg (norm_nonneg _)) hle 2
        · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          have h1mx : 0 < 1 - radSq3 x := sub_pos.mpr hx.1
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (1 - radSq3 x)⁻¹
          filter_upwards [eventually_ge_atTop N] with n hn
          have hxl : radSq3 x < 1 := hx.1
          dsimp only [φ]; rw [ite_eq_left hxl]
          have hge1 : 1 ≤ |(1 - radSq3 x) * ((n : ℝ) + 2)| := by
            rw [abs_of_nonneg (mul_nonneg h1mx.le (by positivity))]
            have hlt : (1 - radSq3 x)⁻¹ < (n : ℝ) + 2 := by linarith [hN, (Nat.cast_le (α := ℝ)).mpr hn]
            have hmul := mul_le_mul_of_nonneg_left hlt.le h1mx.le
            rwa [mul_inv_cancel₀ h1mx.ne'] at hmul
          rw [hη_one _ hge1, one_smul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      have hψ_Grad (i : Fin 3) : Tendsto (fun n => normL2Pipe Lz (weakDerivPipe Lz i (fun x => U x - φ n x)) ^ 2) atTop (𝓝 0) := by
        have hsq (n : ℕ) : normL2Pipe Lz (weakDerivPipe Lz i (fun x => U x - φ n x)) ^ 2 =
            ∫ x in PipeFund Lz, ‖partial3 i (fun y => U y - φ n y) x‖ ^ 2 := by
          have hsm : ContDiffOn ℝ ∞ (fun x => U x - φ n x) closedPipe := hU_sm.sub (hφ_test n).1.1.contDiffOn
          have hper : ∀ x ∈ PipeOpen, (U (shiftZ Lz x) - φ n (shiftZ Lz x)) = U x - φ n x := fun x _ => by
            rw [hU_per x, (hφ_test n).1.2 x]
          have hcl_c : ContinuousOn (fun y => fderivWithin ℝ (fun z => U z - φ n z) closedPipe y (basis3 i)) closedPipe :=
            ((hsm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
          have hcl_eq : ∀ x ∈ PipeOpen, partial3 i (fun y => U y - φ n y) x =
              fderivWithin ℝ (fun z => U z - φ n z) closedPipe x (basis3 i) := fun x hx =>
            (congrArg (fun L : Space3 →L[ℝ] Space3C => L (basis3 i))
              (fderivWithin_of_mem_nhds (s := closedPipe) (f := fun z => U z - φ n z)
                (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed))).symm
          have hwk := complex_vector_classical hL hsm.continuousOn ((hsm.mono open_sub_closed).differentiableOn (by simp))
            hcl_c hcl_eq hper
          have hae : weakDerivPipe Lz i (fun x => U x - φ n x) =ᵐ[pipeMeasure Lz] partial3 i (fun y => U y - φ n y) := by
            have hex : ∃ g, HasWeakDerivPipe Lz i (fun x => U x - φ n x) g := ⟨_, hwk⟩
            have hspec : HasWeakDerivPipe Lz i (fun x => U x - φ n x) (weakDerivPipe Lz i (fun x => U x - φ n x)) := by
              unfold weakDerivPipe; rw [dite_eq_left hex]; exact Classical.choose_spec hex
            have h1 := weak_unique hL hspec hwk
            filter_upwards [h1, ae_restrict_mem (fund_measurable Lz)] with x hx1 hx2
            rw [hx1, hcl_eq x hx2.1]
          rw [normL2Pipe_congr_ae hae]
          have hm : MemLp (partial3 i (fun y => U y - φ n y)) 2 (pipeMeasure Lz) :=
            hwk.2.1.ae_eq (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hcl_eq x hx.1).symm)
          exact normL2Pipe_sq_eq_integral hm
        simp_rw [hsq]
        have h0 : (0 : ℝ) = ∫ _ in PipeFund Lz, (0 : ℝ) := by simp
        rw [h0]
        have : IsFiniteMeasure (volume.restrict (PipeFund Lz)) := pipe_finite Lz
        refine tendsto_integral_of_dominated_convergence (fun _ => (2 * M_B * M_w + M_w) ^ 2) ?_ (integrable_const _) ?_ ?_
        · intro n
          have hsm : ContDiffOn ℝ ∞ (fun x => U x - φ n x) closedPipe := hU_sm.sub (hφ_test n).1.1.contDiffOn
          have hcl_c : ContinuousOn (fun y => ‖fderivWithin ℝ (fun z => U z - φ n z) closedPipe y (basis3 i)‖ ^ 2) closedPipe :=
            (((hsm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).norm.pow 2
          refine (hcl_c.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz) |>.congr ?_
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          have hfw := congrArg (fun L : Space3 →L[ℝ] Space3C => L (basis3 i))
            (fderivWithin_of_mem_nhds (s := closedPipe) (f := fun z => U z - φ n z)
              (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed))
          dsimp only [partial3]; rw [hfw]
        · intro n; filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          have hxl : radSq3 x < 1 := hx.1
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hev : (fun y => U y - φ n y) =ᶠ[𝓝 x] fun y => (B0 ((1 - radSq3 y) * ((n : ℝ) + 2)) : ℝ) • U y := by
            filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
            dsimp only [φ]; rw [ite_eq_left (show radSq3 y < 1 from hy)]; dsimp only [η]; rw [sub_smul, one_smul]; abel
          have hd_sub : HasFDerivAt (fun y : Space3 => 1 - radSq3 y)
              (-((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) +
                 (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ))) x := by
            have h0' : HasFDerivAt (fun y : Space3 => y 0 ^ 2)
                ((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ)) x := by
              simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).hasFDerivAt.pow 2
            have h1' : HasFDerivAt (fun y : Space3 => y 1 ^ 2)
                ((2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ)) x := by
              simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).hasFDerivAt.pow 2
            exact ((hasFDerivAt_const (1 : ℝ) x).sub (h0'.add h1')).congr_fderiv (by ext v; simp [smul_eq_mul])
          have hd_B : HasFDerivAt (fun y : Space3 => B0 ((1 - radSq3 y) * ((n : ℝ) + 2)))
              (deriv B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) •
                (((n : ℝ) + 2) • (-((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) +
                  (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ))))) x := by
            have hd_arg := hd_sub.mul_const ((n : ℝ) + 2)
            exact ((show ContDiff ℝ ∞ B0 from B0.contDiff).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hd_arg
          have hdU := ((hU_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
          have hder_val : partial3 i (fun y => U y - φ n y) x =
              ((deriv B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) * ((n : ℝ) + 2) *
                (if i = 2 then (0 : ℝ) else -(2 * x i))) : ℝ) • U x +
              (B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) : ℝ) • partial3 i U x := by
            unfold partial3
            rw [hev.fderiv_eq, (hd_B.fun_smul hdU.hasFDerivAt).fderiv,
              add_apply, ContinuousLinearMap.smulRight_apply,
              smul_apply, add_comm]
            congr 2
            fin_cases i <;> simp [basis3, smul_eq_mul] <;> ring
          rw [hder_val]
          have ht1 : ‖((deriv B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) * ((n : ℝ) + 2) *
              (if i = 2 then (0 : ℝ) else -(2 * x i))) : ℝ) • U x‖ ≤ 2 * M_B * M_w := by
            by_cases hbig : 1 < (1 - radSq3 x) * ((n : ℝ) + 2)
            · have hev0 : B0 =ᶠ[𝓝 ((1 - radSq3 x) * ((n : ℝ) + 2))] fun _ => (0 : ℝ) := by
                filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hbig] with s hs
                by_contra hne
                have hmem : s ∈ Metric.ball (0 : ℝ) 1 := B0.support_eq ▸ Function.mem_support.mpr hne
                simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
                change 1 < s at hs
                exact (not_lt_of_ge (hs.le.trans (le_abs_self s))) hmem
              rw [hev0.deriv_eq, deriv_const, zero_mul, zero_mul, zero_smul, norm_zero]
              exact mul_nonneg (mul_nonneg (by norm_num) hM_B.1) hM_w_nn
            · push Not at hbig
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2), hU_norm]
              have hcoef : |if i = 2 then (0 : ℝ) else -(2 * x i)| ≤ 2 := by
                change x 0 ^ 2 + x 1 ^ 2 < 1 at hxl
                have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 1)]⟩
                have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 0)]⟩
                fin_cases i
                · simp [abs_neg, abs_mul]; linarith
                · simp [abs_neg, abs_mul]; linarith
                · simp
              calc |deriv B0 _| * ((n : ℝ) + 2) * |if i = 2 then (0 : ℝ) else -(2 * x i)| * ‖w (proj2 x)‖
                  ≤ M_B * ((n : ℝ) + 2) * 2 * (M_w * (1 - radSq3 x)) :=
                    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hM_B.2 _) (by positivity)) hcoef (abs_nonneg _)
                      (mul_nonneg hM_B.1 (by positivity))) (hM_w_val (proj2 x) (disk_sub_closed hx.1)) (norm_nonneg _)
                      (mul_nonneg (mul_nonneg hM_B.1 (by positivity)) (by norm_num))
                _ = 2 * M_B * M_w * ((1 - radSq3 x) * ((n : ℝ) + 2)) := by ring
                _ ≤ 2 * M_B * M_w * 1 := mul_le_mul_of_nonneg_left hbig (mul_nonneg (mul_nonneg (by norm_num) hM_B.1) hM_w_nn)
                _ = 2 * M_B * M_w := mul_one _
          have ht2 : ‖(B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) : ℝ) • partial3 i U x‖ ≤ M_w := by
            rw [norm_smul, Real.norm_of_nonneg B0.nonneg]
            exact (mul_le_mul B0.le_one ((hM_w_grad x hx.1).2 i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ht1 ht2)) 2
        · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          have h1mx : 0 < 1 - radSq3 x := sub_pos.mpr hx.1
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (2 * (1 - radSq3 x)⁻¹)
          filter_upwards [eventually_ge_atTop N] with n hn
          have hgt1 : 1 < (1 - radSq3 x) * ((n : ℝ) + 2) := by
            have hlt : 2 * (1 - radSq3 x)⁻¹ < (n : ℝ) + 2 := by linarith [hN, (Nat.cast_le (α := ℝ)).mpr hn]
            have := mul_lt_mul_of_pos_left hlt h1mx
            rw [← mul_assoc, mul_comm (1 - radSq3 x) 2, mul_assoc, mul_inv_cancel₀ h1mx.ne', mul_one] at this
            linarith
          have hev : (fun y => U y - φ n y) =ᶠ[𝓝 x] fun _ => (0 : Space3C) := by
            have hopen_nbhd : IsOpen {y : Space3 | radSq3 y < 1 ∧ 1 < (1 - radSq3 y) * ((n : ℝ) + 2)} :=
              pipeOpen_isOpen.inter (isOpen_lt continuous_const ((continuous_const.sub radSq3_contDiff.continuous).mul continuous_const))
            filter_upwards [hopen_nbhd.mem_nhds ⟨hx.1, hgt1⟩] with y hy
            dsimp only [φ]; rw [ite_eq_left hy.1]
            have hge : 1 ≤ |(1 - radSq3 y) * ((n : ℝ) + 2)| := by
              rw [abs_of_nonneg (by linarith [hy.2])]; exact hy.2.le
            rw [hη_one _ hge, one_smul, sub_self]
          unfold partial3; rw [hev.fderiv_eq]; simp
      have hH1_lim : Tendsto (fun n => normH1Pipe Lz (fun x => U x - φ n x)) atTop (𝓝 0) := by
        have hsum : Tendsto (fun n => normL2Pipe Lz (fun x => U x - φ n x) ^ 2 +
            ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (fun x => U x - φ n x)) ^ 2) atTop (𝓝 0) := by
          simpa using hψ_L2.add (tendsto_finsetSum Finset.univ fun i _ => hψ_Grad i)
        have hsqrt := hsum.sqrt
        rw [Real.sqrt_zero] at hsqrt
        refine hsqrt.congr fun n => ?_
        unfold normH1Pipe normGradL2Pipe
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      obtain ⟨n, hn⟩ := (hH1_lim.eventually (gt_mem_nhds hε)).exists
      exact ⟨φ n, hφ_test n, hn⟩
    exact ⟨⟨hU_H2, hU_H10, hU_sol⟩, hU_sol, hU_zero_mean⟩
  -- Now prove the `N`-th lifted `stokes_spectrum` bound!
  have hbound_N (N : ℕ) :
      normH2Disk w ≤ stokesKSpec hL HL *
        (‖A_h‖ + ‖harmProj uL2 - harmPartial uL2 N‖ + (1 + l ^ 2) * normL2Disk w + l * normL2Disk (harmPot uL2 N)) := by
    let q := harmPot uL2 N
    have hq_sm : ContDiff ℝ ∞ q :=
      ContDiff.sum fun k _ => contDiff_const.mul
        ((contDiff_const.mul (harmC_contDiff k)).add (contDiff_const.mul (harmS_contDiff k)))
    let r2 : Space2 → Space2 := fun x => negLap2RVecClosed w x - grad2R q x
    have hr2_sm : ContDiffOn ℝ ∞ r2 ClosedDisk := (negLap2RVecClosed_smooth hw).sub (grad2R_contDiff_global hq_sm).contDiffOn
    let g2 : Space2 → Space3C := fun y =>
      mkSpace3C (((r2 y 0 + (1 + l ^ 2) * w y 0 : ℝ) : ℂ))
        (((r2 y 1 + (1 + l ^ 2) * w y 1 : ℝ) : ℂ))
        (-(Complex.I * (l : ℂ) * (q y : ℂ)))
    have hg2_c : ContinuousOn g2 ClosedDisk := by
      have hc0 : ContinuousOn (fun y => ((r2 y 0 + (1 + l ^ 2) * w y 0 : ℝ) : ℂ)) ClosedDisk :=
        Complex.continuous_ofReal.comp_continuousOn
          (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hr2_sm.continuousOn).add
            (continuousOn_const.mul ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hw.continuousOn)))
      have hc1 : ContinuousOn (fun y => ((r2 y 1 + (1 + l ^ 2) * w y 1 : ℝ) : ℂ)) ClosedDisk :=
        Complex.continuous_ofReal.comp_continuousOn
          (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hr2_sm.continuousOn).add
            (continuousOn_const.mul ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hw.continuousOn)))
      have hc2 : ContinuousOn (fun y => -(Complex.I * (l : ℂ) * (q y : ℂ))) ClosedDisk :=
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hq_sm.continuous.continuousOn)).neg
      have he : g2 = fun y =>
          (((r2 y 0 + (1 + l ^ 2) * w y 0 : ℝ) : ℂ)) • (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![1, 0, 0] +
          (((r2 y 1 + (1 + l ^ 2) * w y 1 : ℝ) : ℂ)) • (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![0, 1, 0] +
          (-(Complex.I * (l : ℂ) * (q y : ℂ))) • (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![0, 0, 1] := by
        funext y; ext c; fin_cases c <;> simp [g2, mkSpace3C]
      rw [he]
      exact ((hc0.smul continuousOn_const).add (hc1.smul continuousOn_const)).add (hc2.smul continuousOn_const)
    let gRawFn : Space3 → Space3C := fun x => phase (x 2) • g2 (proj2 x)
    obtain ⟨hgRaw_m, hgRaw_norm⟩ := hmode_norm (fun c v => norm_smul c v) hg2_c
    let gRaw_lp : PipeVelocity Lz := hgRaw_m.toLp gRawFn
    have : CompleteSpace (stateSpace Lz) := (stateSpace_closed Lz).completeSpace_coe
    let g_N : PipeVelocity Lz := (stateSpace Lz).starProjection gRaw_lp
    have hgN_inH : InHPipeC Lz g_N := (state_iff hL (ae_of_all _ fun _ => rfl)).mp ((stateSpace Lz).starProjection_apply_mem gRaw_lp)
    have hspec_all := HL.stokes_spectrum.choose_spec
    obtain ⟨W_N, hWN_ss, hWN_exp⟩ := hspec_all.2.2 1 1 g_N one_pos (by norm_num) hgN_inH
    have hWN_H2 : normH2Pipe Lz W_N ≤ stokesKSpec hL HL * normL2Pipe Lz g_N := by
      have h := (shifted_stokes_estimates (by norm_num : (1 : ℝ) ≤ (1 : ℂ).re) one_pos hspec_all.1
        (show 0 ≤ normL2Pipe Lz g_N from ENNReal.toReal_nonneg) hWN_exp).2.2
      rwa [Real.one_rpow, mul_one] at h
    have hgN_le : normL2Pipe Lz g_N ≤ normL2Pipe Lz gRawFn := by
      have h1 : ‖g_N‖ ≤ ‖gRaw_lp‖ := (stateSpace Lz).norm_starProjection_apply_le gRaw_lp
      rw [pipe_norm_ae (v := g_N) (f := g_N) (ae_of_all _ fun _ => rfl), pipe_norm_ae hgRaw_m.coeFn_toLp] at h1
      exact h1
    -- Uniqueness: `W_N =ᵐ U`, hence `√Lz * normH2Disk w ≤ normH2Pipe Lz U = normH2Pipe Lz W_N ≤ K * ‖gRawFn‖`!
    -- Step A: `p_U (x) = -(phase (x 2) * q (proj2 x))` satisfies `U - weakLapPipe Lz U + weakGradPipeC Lz p_U =ᵐ gRawFn`
    let p_U : Space3 → ℂ := fun x => -(phase (x 2) * (q (proj2 x) : ℂ))
    have hpU_sm : IsSmoothPeriodicPipe Lz p_U := by
      refine ⟨((hphase_sm.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff).mul
        (Complex.ofRealCLM.contDiff.comp (hq_sm.comp hproj2_sm))).neg, fun x => ?_⟩
      dsimp only [p_U, shiftZ, proj2, mkSpace3, mkSpace2]
      simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hphase_per]
    have hpU_H1 : InH1Pipe Lz p_U := hpU_sm.h1 hL
    have hpU_grad : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz p_U x = grad3C p_U x := by
      have hcomp (i : Fin 3) : weakDerivPipe Lz i p_U =ᵐ[pipeMeasure Lz] partial3 i p_U :=
        weak_unique hL (hpU_H1.weak i) (smooth_weak hL hpU_sm i)
      filter_upwards [ae_all_iff.mpr hcomp] with x hx
      exact PiLp.ext fun i => hx i
    -- Second derivatives of the velocity mode and gradient of the pressure mode.
    have hU_p11 (i j : Fin 2) (x : Space3) (hx : x ∈ PipeOpen) :
        partial3 i.castSucc (partial3 j.castSucc U) x = phase (x 2) • hlift (partial2 i (partial2 j w) (proj2 x)) := by
      have hev : partial3 j.castSucc U =ᶠ[𝓝 x] fun y => phase (y 2) • hlift (partial2 j w (proj2 y)) := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hU_p1 j y hy
      have hsm : ContDiffOn ℝ ∞ (partial2 j w) Disk :=
        ((hw.mono disk_sub_closed).fderiv_of_isOpen disk_isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
      change fderiv ℝ (partial3 j.castSucc U) x (basis3 i.castSucc) = _
      rw [hev.fderiv_eq]
      exact hmode_p01 (partial2 j w) hsm i x hx
    have hU_p22 (x : Space3) (hx : x ∈ PipeOpen) : partial3 2 (partial3 2 U) x = -((l ^ 2 : ℝ) : ℂ) • U x := by
      have hev : partial3 2 U =ᶠ[𝓝 x] fun y => (Complex.I * (l : ℂ)) • U y := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hU_p2 y hy
      have hdU := ((hU_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (partial3 2 U) x (basis3 2) = _
      rw [hev.fderiv_eq, (hdU.hasFDerivAt.fun_const_smul (Complex.I * (l : ℂ))).fderiv]
      simp only [smul_apply]
      change (Complex.I * (l : ℂ)) • partial3 2 U x = _
      rw [hU_p2 x hx, smul_smul]
      congr 1
      push_cast
      rw [mul_mul_mul_comm, ← sq, Complex.I_sq, sq, neg_one_mul]
    have hpU_grad_val (x : Space3) :
        grad3C p_U x = phase (x 2) • mkSpace3C (-((partial2 0 q (proj2 x) : ℝ) : ℂ))
          (-((partial2 1 q (proj2 x) : ℝ) : ℂ)) (-(Complex.I * (l : ℂ) * (q (proj2 x) : ℂ))) := by
      have hdq := (hq_sm.differentiable (by simp) (proj2 x)).hasFDerivAt
      have hqC : HasFDerivAt (fun y : Space3 => (q (proj2 y) : ℂ))
          ((Complex.ofRealCLM.comp (fderiv ℝ q (proj2 x))).comp (fderiv ℝ proj2 x)) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp (proj2 x) hdq).comp x (hproj2_sm.differentiable (by simp) x).hasFDerivAt
      have hp := ((hph x).fun_mul hqC).fun_neg
      ext c
      change fderiv ℝ p_U x (basis3 c) = _
      rw [show fderiv ℝ p_U x = _ from hp.fderiv]
      fin_cases c <;> simp [basis3, hproj2_fd, basis2, partial2, mkSpace3C]
      ring
    have hU_eq : ∀ᵐ x ∂pipeMeasure Lz, (1 : ℂ) • U x - (1 : ℂ) • weakLapPipe Lz U x + weakGradPipeC Lz p_U x = gRawFn x := by
      filter_upwards [hU_wd2 0 0, hU_wd2 1 1, hU_wd2 2 2, hpU_grad, ae_restrict_mem (fund_measurable Lz)] with x h00 h11 h22 hpg hx
      have hlap : weakLapPipe Lz U x = phase (x 2) • hlift (partial2 0 (partial2 0 w) (proj2 x) + partial2 1 (partial2 1 w) (proj2 x)) -
          ((l ^ 2 : ℝ) : ℂ) • U x := by
        unfold weakLapPipe; rw [Fin.sum_univ_three, h00, h11, h22]
        rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
          hU_p11 0 0 x hx.1, hU_p11 1 1 x hx.1, hU_p22 x hx.1, map_add, smul_add, neg_smul, sub_eq_add_neg]
      rw [one_smul, one_smul, hlap, hpg, hpU_grad_val x]
      -- Check componentwise equality using `negLap2RVecClosed_eq hw hx.1`
      have hdw_comp (i j : Fin 2) : partial2 i (partial2 i w) (proj2 x) j = partial2 i (partial2 i (fun y => w y j)) (proj2 x) := by
        have h1 : ∀ y ∈ Disk, partial2 i w y j = partial2 i (fun z => w z j) y := fun y hy => by
          have hd := ((hw.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hy)).differentiableAt (by simp)
          unfold partial2
          exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
            ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv.symm
        have hev : (fun y => partial2 i w y j) =ᶠ[𝓝 (proj2 x)] partial2 i (fun z => w z j) := by
          filter_upwards [disk_isOpen.mem_nhds hx.1] with y hy using h1 y hy
        have hsm : ContDiffOn ℝ ∞ (partial2 i w) Disk :=
          ((hw.mono disk_sub_closed).fderiv_of_isOpen disk_isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
        have hd2 := (hsm.contDiffAt (disk_isOpen.mem_nhds (show proj2 x ∈ Disk from hx.1))).differentiableAt (by simp)
        change partial2 i (partial2 i w) (proj2 x) j =
          fderiv ℝ (partial2 i (fun z => w z j)) (proj2 x) (basis2 i)
        rw [← hev.fderiv_eq]
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp (proj2 x) hd2.hasFDerivAt).fderiv.symm
      have hnl := negLap2RVecClosed_eq hw (show proj2 x ∈ Disk from hx.1)
      have hlift_apply (v : Space2) : hlift v = mkSpace3C (v 0 : ℂ) (v 1 : ℂ) 0 := rfl
      ext c
      fin_cases c <;>
        simp [hlift_apply, U, gRawFn, g2, r2, hnl, mkSpace3C, hdw_comp,
          lap2RVec, lap2R, grad2R, mkSpace2, Fin.sum_univ_two] <;> ring
    -- Step B: Uniqueness `W_N =ᵐ U` via `weak_green` and `starProjection_inner_eq_zero`!
    obtain ⟨p_W, hpW_H1, _, hpW_eq⟩ := hWN_ss.2.2.2.2.2
    let d : Space3 → Space3C := (1 : ℂ) • W_N + (-1 : ℂ) • U
    have hd_dom : InDomainLnu Lz d := hWN_ss.1.mix hL hU_dom.1 1 (-1)
    have hd_H : InHPipeC Lz d := by
      refine ⟨hd_dom.2.2, ?_⟩
      filter_upwards [axial_mix hWN_ss.2.1.1.1 hU_dom.2.1.1 1 (-1), hWN_ss.2.1.2, hU_dom.2.2] with x h1 h2 h3
      rw [h1, h2, h3, smul_zero, smul_zero, add_zero]
    let d_lp : PipeVelocity Lz := hd_dom.1.1.1.toLp d
    have hd_mem : d_lp ∈ stateSpace Lz := (state_iff hL hd_dom.1.1.1.coeFn_toLp).mpr hd_H
    have hd_lap_ae : weakLapPipe Lz d =ᵐ[pipeMeasure Lz] fun x => weakLapPipe Lz W_N x - weakLapPipe Lz U x := by
      filter_upwards [lap_mix hL hWN_ss.1.1 hU_dom.1.1 1 (-1)] with x hx
      simpa only [d, one_smul, neg_one_smul, sub_eq_add_neg] using hx
    have hd_eq : ∀ᵐ x ∂pipeMeasure Lz,
        d x - weakLapPipe Lz d x + weakGradPipeC Lz p_W x - weakGradPipeC Lz p_U x = g_N x - gRawFn x := by
      filter_upwards [hpW_eq, hU_eq, hd_lap_ae] with x h1 h2 h3
      have hd_pt : d x = W_N x - U x := by simp [d, sub_eq_add_neg]
      simp only [Complex.ofReal_one, one_smul] at h1 h2
      rw [hd_pt, h3, ← h1, ← h2]; abel
    have hrhs_zero : (∫ x, inner ℝ (d x) (g_N x - gRawFn x) ∂pipeMeasure Lz) = 0 := by
      have hre : (∫ x, inner ℝ (d x) (g_N x - gRawFn x) ∂pipeMeasure Lz) = (inner ℂ d_lp (g_N - gRaw_lp)).re := by
        rw [L2.inner_def]
        refine Eq.trans (integral_congr_ae ?_)
          (integral_re (pipe_inner_integrable (Lp.memLp d_lp) (Lp.memLp (g_N - gRaw_lp))))
        filter_upwards [hd_dom.1.1.1.coeFn_toLp, Lp.coeFn_sub g_N gRaw_lp, hgRaw_m.coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.sub_apply, h3]
        exact real_inner_eq_re_inner ℂ _ _
      rw [hre]
      have hor : inner ℂ (gRaw_lp - g_N) d_lp = 0 :=
        Submodule.starProjection_inner_eq_zero gRaw_lp d_lp hd_mem
      rw [← neg_sub gRaw_lp g_N, inner_neg_right, inner_eq_zero_symm.mp hor, neg_zero, Complex.zero_re]
    have hlhs_val : (∫ x, inner ℝ (d x) (d x - weakLapPipe Lz d x + weakGradPipeC Lz p_W x - weakGradPipeC Lz p_U x) ∂pipeMeasure Lz) =
        normL2Pipe Lz d ^ 2 + normGradL2Pipe Lz d ^ 2 := by
      have h1 : Integrable (fun x => inner ℝ (d x) (d x)) (pipeMeasure Lz) := l2_real_dot hd_dom.1.1.1 hd_dom.1.1.1
      have h2 := weak_diffusion hL hd_dom
      have h3 := weak_pressure hL hd_dom.2 hpW_H1
      have h4 := weak_pressure hL hd_dom.2 hpU_H1
      have hrew : (fun x => inner ℝ (d x) (d x - weakLapPipe Lz d x + weakGradPipeC Lz p_W x - weakGradPipeC Lz p_U x)) =
          fun x => ((inner ℝ (d x) (d x) - inner ℝ (d x) (weakLapPipe Lz d x)) +
            inner ℝ (d x) (weakGradPipeC Lz p_W x)) - inner ℝ (d x) (weakGradPipeC Lz p_U x) := by
        funext x; simp only [inner_sub_right, inner_add_right]
      rw [hrew]
      erw [integral_sub ((h1.sub h2.1).add h3.1) h4.1, integral_add (h1.sub h2.1) h3.1,
        integral_sub h1 h2.1, pipe_square hd_dom.1.1.1, h2.2, h3.2, h4.2]
      ring
    have hd_zero_sq : normL2Pipe Lz d ^ 2 + normGradL2Pipe Lz d ^ 2 = 0 := by
      rw [← hlhs_val, ← hrhs_zero]
      exact integral_congr_ae (hd_eq.mono fun x hx => congrArg (inner ℝ (d x)) hx)
    have hd_ae0 : d =ᵐ[pipeMeasure Lz] 0 := by
      have h0 : normL2Pipe Lz d = 0 := by nlinarith [sq_nonneg (normL2Pipe Lz d), sq_nonneg (normGradL2Pipe Lz d)]
      unfold normL2Pipe normLpPipe at h0
      have hne : eLpNorm d 2 (pipeMeasure Lz) ≠ ⊤ := hd_dom.1.1.1.eLpNorm_ne_top
      have he0 : eLpNorm d 2 (pipeMeasure Lz) = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
        · exact h
        · exact absurd h hne
      exact (eLpNorm_eq_zero_iff (by norm_num)).mp he0
    have hWN_eq_U : W_N =ᵐ[pipeMeasure Lz] U := by
      filter_upwards [hd_ae0] with x hx
      have : W_N x - U x = 0 := by simpa [d, sub_eq_add_neg] using hx
      exact sub_eq_zero.mp this
    -- Step C: `normH2Pipe Lz U = normH2Pipe Lz W_N`
    have hH2_eq : normH2Pipe Lz U = normH2Pipe Lz W_N := by
      have hL2 : normL2Pipe Lz U = normL2Pipe Lz W_N := normL2Pipe_congr_ae hWN_eq_U.symm
      have hwd1 (j : Fin 3) : weakDerivPipe Lz j U =ᵐ[pipeMeasure Lz] weakDerivPipe Lz j W_N :=
        weak_unique hL (hU_dom.1.1.1.weak j) (weak_congr (hWN_ss.1.1.1.weak j) hWN_eq_U EventuallyEq.rfl)
      have hwd2 (i j : Fin 3) : weakDerivPipe Lz i (weakDerivPipe Lz j U) =ᵐ[pipeMeasure Lz]
          weakDerivPipe Lz i (weakDerivPipe Lz j W_N) :=
        weak_unique hL ((hU_dom.1.1.2 j).weak i) (weak_congr ((hWN_ss.1.1.2 j).weak i) (hwd1 j).symm EventuallyEq.rfl)
      have hG : normGradL2Pipe Lz U = normGradL2Pipe Lz W_N := by
        unfold normGradL2Pipe; congr 1
        exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (normL2Pipe_congr_ae (hwd1 j))
      have hHe : normHessL2Pipe Lz U = normHessL2Pipe Lz W_N := by
        unfold normHessL2Pipe; congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          congrArg (· ^ 2) (normL2Pipe_congr_ae (hwd2 i j))
      unfold normH2Pipe normH1Pipe; rw [hL2, hG, hHe]
    -- Step D: `Real.sqrt Lz * normH2Disk w ≤ normH2Pipe Lz U`
    have hlift_H2 : Real.sqrt Lz * normH2Disk w ≤ normH2Pipe Lz U := by
      apply le_of_sq_le_sq _ (by unfold normH2Pipe; exact Real.sqrt_nonneg _)
      rw [mul_pow, Real.sq_sqrt hL.le]
      have hH2_d : normH2Disk w ^ 2 = normL2Disk w ^ 2 + normGradL2Disk w ^ 2 + normHessL2Disk w ^ 2 := by
        unfold normH2Disk normH1Disk
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hH2_p : normH2Pipe Lz U ^ 2 = normL2Pipe Lz U ^ 2 + normGradL2Pipe Lz U ^ 2 + normHessL2Pipe Lz U ^ 2 := by
        unfold normH2Pipe normH1Pipe
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      rw [hH2_d, hH2_p]
      have hmode_sq {f : Space2 → Space2} (hf : ContinuousOn f ClosedDisk) :
          normL2Pipe Lz (fun x => phase (x 2) • hlift (f (proj2 x))) ^ 2 = Lz * normL2Disk f ^ 2 := by
        have h1 := (hmode_norm (f := fun y => hlift (f y)) (fun c v => norm_smul c v)
          (hlift.continuous.comp_continuousOn hf)).2
        have h2 : normL2Disk (fun y => hlift (f y)) = normL2Disk f := by
          unfold normL2Disk normLpDisk; congr 1
          exact eLpNorm_congr_norm_ae
            (disk_memLp_two (hlift.continuous.comp_continuousOn hf)).aestronglyMeasurable
            (disk_memLp_two hf).aestronglyMeasurable (ae_of_all _ fun y => hlift_norm (f y))
        rw [h1, h2, mul_pow, Real.sq_sqrt hL.le]
      have hL2_id : normL2Pipe Lz U ^ 2 = Lz * normL2Disk w ^ 2 := hmode_sq hw.continuousOn
      have hG_le : Lz * normGradL2Disk w ^ 2 ≤ normGradL2Pipe Lz U ^ 2 := by
        unfold normGradL2Disk normGradL2Pipe
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two, Fin.sum_univ_three]
        have hpart (j : Fin 2) : normL2Pipe Lz (weakDerivPipe Lz j.castSucc U) ^ 2 = Lz * normL2Disk (weakDerivDisk j w) ^ 2 := by
          let dj : Space2 → Space2 := fun y => fderivWithin ℝ w ClosedDisk y (basis2 j)
          have hdj_c : ContinuousOn dj ClosedDisk :=
            ((hw.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
          have hdj_eq : ∀ y ∈ Disk, dj y = partial2 j w y := fun y hy =>
            congrArg (fun L : Space2 →L[ℝ] Space2 => L (basis2 j))
              (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
          have hae_p : weakDerivPipe Lz j.castSucc U =ᵐ[pipeMeasure Lz] fun x => phase (x 2) • hlift (dj (proj2 x)) := by
            filter_upwards [hU_wd1 j.castSucc, ae_restrict_mem (fund_measurable Lz)] with x h1' hx
            rw [h1', hU_p1 j x hx.1, hdj_eq _ hx.1]
          have hae_d : weakDerivDisk j w =ᵐ[diskMeasure] dj := by
            filter_upwards [disk_weakDeriv_eq_ae hw j, ae_restrict_mem disk_isOpen.measurableSet] with y h1' hy
            rw [h1', hdj_eq y hy]
          rw [normL2Pipe_congr_ae hae_p, hmode_sq hdj_c, normL2Disk_congr_ae hae_d]
        have h0 := hpart 0; have h1 := hpart 1
        change Lz * (normL2Disk (weakDerivDisk 0 w) ^ 2 + normL2Disk (weakDerivDisk 1 w) ^ 2) ≤
          normL2Pipe Lz (weakDerivPipe Lz (0 : Fin 2).castSucc U) ^ 2 +
          normL2Pipe Lz (weakDerivPipe Lz (1 : Fin 2).castSucc U) ^ 2 +
          normL2Pipe Lz (weakDerivPipe Lz 2 U) ^ 2
        linarith [sq_nonneg (normL2Pipe Lz (weakDerivPipe Lz 2 U))]
      have hHe_le : Lz * normHessL2Disk w ^ 2 ≤ normHessL2Pipe Lz U ^ 2 := by
        unfold normHessL2Disk normHessL2Pipe
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hpart2 (i j : Fin 2) : normL2Pipe Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc U)) ^ 2 =
            Lz * normL2Disk (weakDerivDisk i (weakDerivDisk j w)) ^ 2 := by
          let dj : Space2 → Space2 := fun y => fderivWithin ℝ w ClosedDisk y (basis2 j)
          have hdj_sm : ContDiffOn ℝ ∞ dj ClosedDisk :=
            ((hw.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const)
          let dij : Space2 → Space2 := fun y => fderivWithin ℝ dj ClosedDisk y (basis2 i)
          have hdij_c : ContinuousOn dij ClosedDisk :=
            ((hdj_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
          have hdij_eq : ∀ y ∈ Disk, dij y = partial2 i (partial2 j w) y := fun y hy => by
            have hev : dj =ᶠ[𝓝 y] partial2 j w := by
              filter_upwards [disk_isOpen.mem_nhds hy] with z hz
              exact congrArg (fun L : Space2 →L[ℝ] Space2 => L (basis2 j))
                (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hz) disk_sub_closed))
            dsimp only [dij]; unfold partial2
            rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed), hev.fderiv_eq]; rfl
          have hae_p : weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc U) =ᵐ[pipeMeasure Lz]
              fun x => phase (x 2) • hlift (dij (proj2 x)) := by
            filter_upwards [hU_wd2 i.castSucc j.castSucc, ae_restrict_mem (fund_measurable Lz)] with x h1' hx
            rw [h1', hU_p11 i j x hx.1, hdij_eq _ hx.1]
          have hae_d : weakDerivDisk i (weakDerivDisk j w) =ᵐ[diskMeasure] dij := by
            have hwd_j : weakDerivDisk j w =ᵐ[diskMeasure] dj := by
              filter_upwards [disk_weakDeriv_eq_ae hw j, ae_restrict_mem disk_isOpen.measurableSet] with y hy hmem
              rw [hy]
              exact (congrArg (fun L : Space2 →L[ℝ] Space2 => L (basis2 j))
                (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hmem) disk_sub_closed))).symm
            have hwk_ij : HasWeakDerivDisk i (weakDerivDisk j w) dij := by
              have hcl := disk_classical_weakDeriv hdj_sm i
              have hae_r : partial2 i dj =ᵐ[diskMeasure] dij := by
                filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
                exact (congrArg (fun L : Space2 →L[ℝ] Space2 => L (basis2 i))
                  (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))).symm
              exact ⟨hcl.1.ae_eq hwd_j.symm, hcl.2.1.ae_eq hae_r, fun φ hφ => by
                refine Eq.trans (integral_congr_ae ?_) ((hcl.2.2 φ hφ).trans (congrArg Neg.neg (integral_congr_ae ?_)))
                · filter_upwards [hwd_j] with y hy
                  rw [hy]
                · filter_upwards [hae_r] with y hy
                  rw [hy]⟩
            have hex : ∃ g, HasWeakDerivDisk i (weakDerivDisk j w) g := ⟨_, hwk_ij⟩
            have hspec : HasWeakDerivDisk i (weakDerivDisk j w) (weakDerivDisk i (weakDerivDisk j w)) := by
              change HasWeakDerivDisk i (weakDerivDisk j w)
                (if h : ∃ g, HasWeakDerivDisk i (weakDerivDisk j w) g then Classical.choose h else 0)
              rw [dite_eq_left hex]; exact Classical.choose_spec hex
            exact disk_weak_unique hspec hwk_ij
          rw [normL2Pipe_congr_ae hae_p, hmode_sq hdij_c, normL2Disk_congr_ae hae_d]
        rw [Finset.mul_sum, Fin.sum_univ_castSucc (n := 2)]
        refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum, Fin.sum_univ_castSucc (n := 2)]
        refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
        exact le_of_eq (Finset.sum_congr rfl fun j _ => (hpart2 i j).symm)
      linarith
    -- Step E: `normL2Pipe Lz gRawFn ≤ Real.sqrt Lz * (‖A_h‖ + ‖harmProj uL2 - harmPartial uL2 N‖ + (1 + l^2) * normL2Disk w + l * normL2Disk q)`
    have hgRaw_bd : normL2Pipe Lz gRawFn ≤ Real.sqrt Lz *
        (‖A_h‖ + ‖harmProj uL2 - harmPartial uL2 N‖ + (1 + l ^ 2) * normL2Disk w + l * normL2Disk q) := by
      rw [hgRaw_norm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg Lz)
      have hpt (y : Space2) : ‖g2 y‖ ≤ ‖r2 y‖ + (1 + l ^ 2) * ‖w y‖ + l * |q y| := by
        have hv : g2 y = hlift (r2 y) + ((1 + l ^ 2 : ℝ) • hlift (w y)) +
            mkSpace3C 0 0 (-(Complex.I * (l : ℂ) * (q y : ℂ))) := by
          ext c; fin_cases c <;> simp [g2, hlift, mkSpace3C]
        rw [hv]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]; simp [hlift, mkSpace3C]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]; simp [hlift, mkSpace3C]
        · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
          simp [mkSpace3C, Real.norm_eq_abs, abs_of_nonneg hl_pos.le]
          rw [Real.sqrt_sq (by positivity)]
      have hm_r : MemLp (fun y => ‖r2 y‖) 2 diskMeasure := (disk_memLp_two hr2_sm.continuousOn).norm
      have hm_w : MemLp (fun y => (1 + l ^ 2) * ‖w y‖) 2 diskMeasure := (disk_memLp_two hw.continuousOn).norm.const_mul _
      have hm_q : MemLp (fun y => l * |q y|) 2 diskMeasure := (disk_memLp_two hq_sm.continuous.continuousOn).norm.const_mul _
      have hmono : normL2Disk g2 ≤ normL2Disk (fun y => ‖r2 y‖ + (1 + l ^ 2) * ‖w y‖ + l * |q y|) := by
        unfold normL2Disk normLpDisk
        refine ENNReal.toReal_mono (MemLp.eLpNorm_ne_top ((hm_r.add hm_w).add hm_q)) ?_
        exact eLpNorm_mono_ae_real (disk_memLp_two hg2_c).aestronglyMeasurable (ae_of_all _ hpt)
      have htri : normL2Disk (fun y => ‖r2 y‖ + (1 + l ^ 2) * ‖w y‖ + l * |q y|) ≤
          normL2Disk r2 + (1 + l ^ 2) * normL2Disk w + l * normL2Disk q := by
        have h1 := norm_add_le (hm_r.toLp _ + hm_w.toLp _) (hm_q.toLp _)
        have h2 := norm_add_le (hm_r.toLp _) (hm_w.toLp _)
        have hlp_eq : ‖hm_r.toLp _ + hm_w.toLp _ + hm_q.toLp _‖ =
            normL2Disk (fun y => ‖r2 y‖ + (1 + l ^ 2) * ‖w y‖ + l * |q y|) := by
          rw [Lp.norm_def]; unfold normL2Disk normLpDisk; congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_add (hm_r.toLp _ + hm_w.toLp _) (hm_q.toLp _),
            Lp.coeFn_add (hm_r.toLp _) (hm_w.toLp _), hm_r.coeFn_toLp, hm_w.coeFn_toLp, hm_q.coeFn_toLp] with y ha hb hc hd he
          rw [ha, Pi.add_apply, hb, Pi.add_apply, hc, hd, he]
        rw [hlp_eq, Lp.norm_toLp _ hm_q] at h1
        rw [Lp.norm_toLp _ hm_r, Lp.norm_toLp _ hm_w] at h2
        have hr_n : (eLpNorm (fun y => ‖r2 y‖) 2 diskMeasure).toReal = normL2Disk r2 := by
          unfold normL2Disk normLpDisk; rw [eLpNorm_norm _ (disk_memLp_two hr2_sm.continuousOn).aestronglyMeasurable]
        have hw_n : (eLpNorm (fun y => (1 + l ^ 2) * ‖w y‖) 2 diskMeasure).toReal = (1 + l ^ 2) * normL2Disk w := by
          have : (fun y => (1 + l ^ 2) * ‖w y‖) = (1 + l ^ 2 : ℝ) • fun y => ‖w y‖ := funext fun _ => rfl
          unfold normL2Disk normLpDisk
          rw [this, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal (by positivity),
            ENNReal.toReal_ofReal (by positivity), eLpNorm_norm _ (disk_memLp_two hw.continuousOn).aestronglyMeasurable]
        have hq_n : (eLpNorm (fun y => l * |q y|) 2 diskMeasure).toReal = l * normL2Disk q := by
          have : (fun y => l * |q y|) = l • fun y => ‖q y‖ := funext fun _ => rfl
          unfold normL2Disk normLpDisk
          rw [this, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hl_pos.le,
            ENNReal.toReal_ofReal hl_pos.le, eLpNorm_norm _ (disk_memLp_two hq_sm.continuous.continuousOn).aestronglyMeasurable]
        rw [hr_n, hw_n] at h2
        rw [hq_n] at h1
        exact h1.trans (add_le_add_left h2 _)
      have hr2_le : normL2Disk r2 ≤ ‖A_h‖ + ‖harmProj uL2 - harmPartial uL2 N‖ := by
        have hae_part : ∀ᵐ y ∂diskMeasure, (harmPartial uL2 N) y = grad2R q y := by
          have hsum_fn : ∀ x : Space2, grad2R q x = ∑ k ∈ Finset.range N,
              (inner ℝ uL2 (eHarmC k) • eHarmCFn k x + inner ℝ uL2 (eHarmS k) • eHarmSFn k x) := fun x => by
            have hp (i : Fin 2) : partial2 i q x = ∑ k ∈ Finset.range N,
                (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹ *
                (inner ℝ uL2 (eHarmC k) * partial2 i (harmC k) x + inner ℝ uL2 (eHarmS k) * partial2 i (harmS k) x) := by
              unfold q harmPot partial2
              have hfd := HasFDerivAt.fun_sum (u := Finset.range N) fun k _ =>
                ((((harmC_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul (inner ℝ uL2 (eHarmC k))).add
                 (((harmS_contDiff k).differentiable (by simp) x).hasFDerivAt.const_mul (inner ℝ uL2 (eHarmS k)))).const_mul
                  (Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)))⁻¹
              exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hfd.fderiv).trans
                (by simp [smul_eq_mul]; exact Finset.sum_congr rfl fun k _ => by ring)
            ext i
            have hproj_sum : (∑ k ∈ Finset.range N, (inner ℝ uL2 (eHarmC k) • eHarmCFn k x + inner ℝ uL2 (eHarmS k) • eHarmSFn k x)) i =
                ∑ k ∈ Finset.range N, (inner ℝ uL2 (eHarmC k) • eHarmCFn k x + inner ℝ uL2 (eHarmS k) • eHarmSFn k x) i :=
              map_sum (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ) _ _
            rw [hproj_sum]
            fin_cases i
            · change partial2 0 q x = _; rw [hp 0]
              refine Finset.sum_congr rfl fun k _ => by simp [eHarmCFn, eHarmSFn, grad2R, mkSpace2]; ring
            · change partial2 1 q x = _; rw [hp 1]
              refine Finset.sum_congr rfl fun k _ => by simp [eHarmCFn, eHarmSFn, grad2R, mkSpace2]; ring
          have hlp_sum : ∀ M : ℕ, ∀ᵐ x ∂diskMeasure, (harmPartial uL2 M) x = ∑ k ∈ Finset.range M,
              (inner ℝ uL2 (eHarmC k) • eHarmCFn k x + inner ℝ uL2 (eHarmS k) • eHarmSFn k x) := by
            intro M; induction M with
            | zero => filter_upwards [Lp.coeFn_zero Space2 2 diskMeasure] with x hx; dsimp only [harmPartial]; rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]; exact hx
            | succ m ih =>
              have hstep : harmPartial uL2 (m + 1) = harmPartial uL2 m +
                  (inner ℝ uL2 (eHarmC m) • eHarmC m + inner ℝ uL2 (eHarmS m) • eHarmS m) := by
                unfold harmPartial; rw [Finset.sum_range_succ]
              rw [hstep]
              filter_upwards [ih, Lp.coeFn_add (harmPartial uL2 m) _,
                Lp.coeFn_add (inner ℝ uL2 (eHarmC m) • eHarmC m) (inner ℝ uL2 (eHarmS m) • eHarmS m),
                Lp.coeFn_smul (inner ℝ uL2 (eHarmC m)) (eHarmC m),
                Lp.coeFn_smul (inner ℝ uL2 (eHarmS m)) (eHarmS m),
                (disk_memLp_two (eHarmCFn_contDiff m).continuous.continuousOn).coeFn_toLp,
                (disk_memLp_two (eHarmSFn_contDiff m).continuous.continuousOn).coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
              rw [h2, Pi.add_apply, h1, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, Finset.sum_range_succ]
              change _ + (inner ℝ uL2 (eHarmC m) • (disk_memLp_two (eHarmCFn_contDiff m).continuous.continuousOn).toLp (eHarmCFn m) x +
                inner ℝ uL2 (eHarmS m) • (disk_memLp_two (eHarmSFn_contDiff m).continuous.continuousOn).toLp (eHarmSFn m) x) = _
              rw [h6, h7]
          filter_upwards [hlp_sum N] with x hx; rw [hx, hsum_fn x]
        have hr2_lp : normL2Disk r2 = ‖uL2 - harmPartial uL2 N‖ := by
          rw [Lp.norm_def]; unfold normL2Disk normLpDisk; congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub uL2 (harmPartial uL2 N),
            (disk_memLp_two (negLap2RVecClosed_smooth hw).continuousOn).coeFn_toLp, hae_part] with y h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        rw [hr2_lp, show uL2 - harmPartial uL2 N = A_h + (harmProj uL2 - harmPartial uL2 N) by
          dsimp only [A_h, diskLeray]; abel]
        exact norm_add_le _ _
      exact (hmono.trans htri).trans (by linarith)
    -- Step F: Combine & cancel `Real.sqrt Lz > 0`!
    have hcomb : Real.sqrt Lz * normH2Disk w ≤ Real.sqrt Lz * (stokesKSpec hL HL *
        (‖A_h‖ + ‖harmProj uL2 - harmPartial uL2 N‖ + (1 + l ^ 2) * normL2Disk w + l * normL2Disk q)) := by
      calc Real.sqrt Lz * normH2Disk w
          ≤ normH2Pipe Lz U := hlift_H2
        _ = normH2Pipe Lz W_N := hH2_eq
        _ ≤ stokesKSpec hL HL * normL2Pipe Lz g_N := hWN_H2
        _ ≤ stokesKSpec hL HL * normL2Pipe Lz gRawFn := mul_le_mul_of_nonneg_left hgN_le (stokesKSpec_nonneg hL HL)
        _ ≤ stokesKSpec hL HL * (Real.sqrt Lz * (‖A_h‖ + ‖harmProj uL2 - harmPartial uL2 N‖ +
              (1 + l ^ 2) * normL2Disk w + l * normL2Disk q)) :=
            mul_le_mul_of_nonneg_left hgRaw_bd (stokesKSpec_nonneg hL HL)
        _ = Real.sqrt Lz * (stokesKSpec hL HL * (‖A_h‖ + ‖harmProj uL2 - harmPartial uL2 N‖ +
              (1 + l ^ 2) * normL2Disk w + l * normL2Disk q)) := by ring
    exact le_of_mul_le_mul_left hcomb (Real.sqrt_pos.mpr hL)
  -- Pass to the limit `N → ∞` using `harmPartial_tendsto uL2` and `disk_harmPot_L2_le`!
  have hlim_rhs : Tendsto (fun N => stokesKSpec hL HL *
      (‖A_h‖ + ‖harmProj uL2 - harmPartial uL2 N‖ + (1 + l ^ 2) * normL2Disk w +
        l * (Real.sqrt 2 * (normGradL2Disk w + ‖A_h‖ + ‖harmProj uL2 - harmPartial uL2 N‖))))
      atTop (𝓝 (stokesKSpec hL HL *
        (‖A_h‖ + 0 + (1 + l ^ 2) * normL2Disk w + l * (Real.sqrt 2 * (normGradL2Disk w + ‖A_h‖ + 0))))) := by
    have hzero : Tendsto (fun N => ‖harmProj uL2 - harmPartial uL2 N‖) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := harmProj uL2)).sub (harmPartial_tendsto uL2)
      rw [sub_self] at h1
      simpa using h1.norm
    exact tendsto_const_nhds.mul (((tendsto_const_nhds.add hzero).add tendsto_const_nhds).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((tendsto_const_nhds.add tendsto_const_nhds).add hzero))))
  have hle_lim : normH2Disk w ≤ stokesKSpec hL HL *
      (‖A_h‖ + 0 + (1 + l ^ 2) * normL2Disk w + l * (Real.sqrt 2 * (normGradL2Disk w + ‖A_h‖ + 0))) :=
    ge_of_tendsto hlim_rhs (Eventually.of_forall fun N => (hbound_N N).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (disk_harmPot_L2_le hw hlam N) hl_pos.le) _)
        (stokesKSpec_nonneg hL HL)))
  refine hle_lim.trans ?_
  have hinner : ‖A_h‖ + 0 + (1 + l ^ 2) * normL2Disk w + l * (Real.sqrt 2 * (normGradL2Disk w + ‖A_h‖ + 0)) ≤
      (2 + l ^ 2 + 2 * Real.sqrt 2 * l) * ‖A_h‖ := by
    have h1 : (1 + l ^ 2) * normL2Disk w ≤ (1 + l ^ 2) * ‖A_h‖ :=
      mul_le_mul_of_nonneg_left (hL2_le_G.trans hG_le_A) (by positivity)
    have h2 : l * (Real.sqrt 2 * (normGradL2Disk w + ‖A_h‖ + 0)) ≤ 2 * Real.sqrt 2 * l * ‖A_h‖ := by
      have : normGradL2Disk w + ‖A_h‖ + 0 ≤ 2 * ‖A_h‖ := by linarith
      calc l * (Real.sqrt 2 * (normGradL2Disk w + ‖A_h‖ + 0))
          ≤ l * (Real.sqrt 2 * (2 * ‖A_h‖)) := by gcongr
        _ = 2 * Real.sqrt 2 * l * ‖A_h‖ := by ring
    linarith
  calc stokesKSpec hL HL * _ ≤ stokesKSpec hL HL * ((2 + l ^ 2 + 2 * Real.sqrt 2 * l) * ‖A_h‖) :=
        mul_le_mul_of_nonneg_left hinner (stokesKSpec_nonneg hL HL)
    _ = (stokesKSpec hL HL * (2 + l ^ 2 + 2 * Real.sqrt 2 * l)) * ‖A_h‖ := by ring
    _ ≤ diskStokesConst Lz hL HL * ‖A_h‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end PipePoiseuille
