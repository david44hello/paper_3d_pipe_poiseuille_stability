-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskStokesRegularity
public import PipePoiseuille.Proofs.StokesDataBuild
public import PipePoiseuille.Proofs.MeanEquation
public import PipePoiseuille.Proofs.MeanLaplacian

/-!
# Weighted zero-mode equations on a disk at a positive time

Project the averaged momentum equation at the disk embedded at height zero.
The exponential weight is constant for all spatial derivatives on the slice.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace DiskMean

private def horiz : Space3 →L[ℝ] Space2 :=
  ({ toFun := fun v => mkSpace2 (v 0) (v 1)
     map_add' := by intro a b; ext i; fin_cases i <;> simp [mkSpace2]
     map_smul' := by intro r a; ext i; fin_cases i <;> simp [mkSpace2] } :
    Space3 →ₗ[ℝ] Space2).toContinuousLinearMap

private def coord (i : Fin 3) : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ i

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Lz : ℝ} {u : Space3 → Space3} {y : Space2}

private def slice (e : Space3 →L[ℝ] F) (c Lz : ℝ) (u : Space3 → Space3) (y : Space2) : F :=
  c • e (axialMeanR Lz u (embedDisk y))

private lemma slice_partial (e : Space3 →L[ℝ] F) (c : ℝ) (hL : 0 < Lz)
    (hu : ContDiffOn ℝ ∞ u PipeOpen) (hp : IsAxialPeriodic Lz u)
    (hy : y ∈ Disk) (i : Fin 2) :
    partial2 i (slice e c Lz u) y = slice e c Lz (partial3 i.castSucc u) y := by
  have hx : embedDisk y ∈ PipeOpen := hy
  have hd := (mean_derivative Lz hu hx).differentiableAt.hasFDerivAt
  have he := ((e.hasFDerivAt.comp _ hd).comp y embedDisk.hasFDerivAt).const_smul c
  unfold partial2 slice
  erw [he.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, embedDisk_basis]
  exact congrArg (fun v => c • e v) (mean_partial hL hu hp hx i.castSucc)

private lemma axial_partial_zero (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u PipeOpen)
    (hp : IsAxialPeriodic Lz u) (hy : y ∈ Disk) :
    axialMeanR Lz (partial3 2 u) (embedDisk y) = 0 := by
  have hz := (axial_periodic_derivative hy hu hp).2
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at hz
  exact (congrArg (fun v : Space3 => Lz⁻¹ • v) hz).trans (smul_zero _)

private lemma slice_lap (e : Space3 →L[ℝ] ℝ) (c : ℝ) (hL : 0 < Lz)
    (hu : ContDiffOn ℝ ∞ u PipeOpen) (hp : IsAxialPeriodic Lz u) (hy : y ∈ Disk) :
    lap2R (slice e c Lz u) y = slice e c Lz (lap3R u) y := by
  let D := fun i => partial3 i (partial3 i u)
  have hd (i : Fin 2) : partial2 i (partial2 i (slice e c Lz u)) y =
      slice e c Lz (D i.castSucc) y := by
    have he : partial2 i (slice e c Lz u) =ᶠ[𝓝 y] slice e c Lz (partial3 i.castSucc u) := by
      filter_upwards [disk_isOpen.mem_nhds hy] with z hz using slice_partial e c hL hu hp hz i
    exact (congrArg (fun d : Space2 →L[ℝ] ℝ => d (basis2 i)) (he.fderiv_eq (𝕜 := ℝ))).trans
      (slice_partial e c hL (partial3_smooth hu _) (partial3_periodic hp _) hy i)
  have hx : embedDisk y ∈ PipeOpen := hy
  have hi (i : Fin 3) : IntegrableOn (fun z => D i (setAxial (embedDisk y,z))) (Ioo 0 Lz) :=
    axial_integrable Lz hx (partial3_smooth (partial3_smooth hu i) i).continuousOn
  have hsum : axialMeanR Lz (lap3R u) (embedDisk y) =
      ∑ i : Fin 3, axialMeanR Lz (D i) (embedDisk y) := by
    have he (z : ℝ) : lap3R u (setAxial (embedDisk y,z)) =
        ∑ i : Fin 3, D i (setAxial (embedDisk y,z)) :=
      lap_vector (hu.differentiableOn (by simp))
        (fun i => (partial3_smooth hu i).differentiableOn (by simp)) hx
    change Lz⁻¹ • (∫ z in Ioo 0 Lz, lap3R u (setAxial (embedDisk y,z))) = _
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => hi i), Finset.smul_sum]
    rfl
  have hz : axialMeanR Lz (D 2) (embedDisk y) = 0 :=
    axial_partial_zero hL (partial3_smooth hu 2) (partial3_periodic hp 2) hy
  unfold lap2R
  rw [Fin.sum_univ_two, hd, hd]
  unfold slice
  rw [hsum, Fin.sum_univ_three, hz, add_zero, map_add, smul_add]
  rfl

private lemma mean_coord (hL : 0 < Lz) (hu : ContinuousOn u PipeOpen)
    (hy : y ∈ Disk) (i : Fin 3) :
    coord i (axialMeanR Lz u (embedDisk y)) = lineMean Lz y (fun x => coord i (u x)) := by
  change coord i (Lz⁻¹ • ∫ z in Ioo 0 Lz, u (axialLine y z)) =
    Lz⁻¹ * ∫ z in (0 : ℝ)..Lz, coord i (u (axialLine y z))
  rw [map_smul, smul_eq_mul, (coord i).intervalIntegral_comp_comm (axialLine_integrable hy hu),
    intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]

private lemma slice_div (c : ℝ) (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u PipeOpen)
    (hp : IsAxialPeriodic Lz u) (hdiv : ∀ x ∈ PipeOpen, div3R u x = 0) (hy : y ∈ Disk) :
    div2R (slice horiz c Lz u) y = 0 := by
  let d := fun (i : Fin 3) x => coord i (partial3 i u x)
  have hi (i : Fin 3) : IntervalIntegrable (fun z => d i (axialLine y z)) volume 0 Lz :=
    axialLine_integrable hy
      ((coord i).continuous.comp_continuousOn (partial3_smooth hu i).continuousOn)
  have hsum (z : ℝ) :
      d 0 (axialLine y z) + d 1 (axialLine y z) + d 2 (axialLine y z) = 0 := by
    have hx := axialLine_inside hy z
    have hd := (hu.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have h := hdiv _ hx
    unfold div3R at h
    simp_rw [Fin.sum_univ_three, component_partial hd] at h
    exact h
  have hmean : lineMean Lz y (d 0) + lineMean Lz y (d 1) + lineMean Lz y (d 2) = 0 := by
    unfold lineMean
    rw [← mul_add, ← mul_add, ← intervalIntegral.integral_add (hi 0) (hi 1),
      ← intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2)]
    simp [hsum]
  have he (i : Fin 3) : lineMean Lz y (d i) =
      coord i (axialMeanR Lz (partial3 i u) (embedDisk y)) :=
    (mean_coord hL (partial3_smooth hu i).continuousOn hy i).symm
  rw [he 0, he 1, he 2, axial_partial_zero hL hu hp hy, map_zero, add_zero] at hmean
  unfold div2R
  rw [Fin.sum_univ_two]
  change partial2 0 (slice (coord 0) c Lz u) y + partial2 1 (slice (coord 1) c Lz u) y = 0
  rw [slice_partial _ _ hL hu hp hy, slice_partial _ _ hL hu hp hy]
  unfold slice
  rw [← smul_add]
  exact (congrArg (fun r : ℝ => c • r) hmean).trans (smul_zero _)

private lemma pressure_smooth (hL : 0 < Lz) {p : Space3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p closedPipe) :
    ContDiffOn ℝ ∞ (fun y => lineMean Lz y p) ClosedDisk := by
  have hm : MapsTo embedDisk ClosedDisk closedPipe := fun _ hx => hx
  have hc := (scalar_mean_closed_smooth hL.le hp).comp embedDisk.contDiff.contDiffOn hm
  unfold lineMean
  simp_rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  exact hc

private lemma pressure_slice (c : ℝ) (hL : 0 < Lz) {p : Space3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p closedPipe) (hpz : IsAxialPeriodic Lz p) (hy : y ∈ Disk) :
    slice horiz c Lz (grad3R p) y = grad2R (fun x => c * lineMean Lz x p) y ∧
    slice (coord 2) c Lz (grad3R p) y = 0 := by
  have ho := hp.mono open_sub_closed
  have he (i : Fin 3) : slice (coord i) c Lz (grad3R p) y =
      c * lineMean Lz y (partial3 i p) := by
    unfold slice
    rw [mean_coord hL (grad_continuous ho) hy]
    rfl
  constructor
  · have hd := (((pressure_smooth hL hp).mono disk_sub_closed).contDiffAt
      (disk_isOpen.mem_nhds hy)).differentiableAt (by simp)
    have h (i : Fin 2) : slice (coord i.castSucc) c Lz (grad3R p) y =
        partial2 i (fun x => c * lineMean Lz x p) y := by
      rw [he, ← lineMean_partial hL hy ho i]
      unfold partial2
      erw [(hd.hasFDerivAt.const_mul c).fderiv, smul_apply]
      rfl
    ext i
    fin_cases i
    · exact h 0
    · exact h 1
  · rw [he]
    unfold lineMean
    rw [(axial_periodic_derivative hy ho hpz).2, mul_zero, mul_zero]

private lemma slice_advection (e : Space3 →L[ℝ] F) (c : ℝ) (hL : 0 < Lz)
    (hu : ContDiffOn ℝ ∞ u PipeOpen) (hp : IsAxialPeriodic Lz u) (hy : y ∈ Disk) :
    e (c • advect3R (axialMeanR Lz u) (axialMeanR Lz u) (embedDisk y)) =
      ∑ i : Fin 2, zeroModeHoriz Lz u y i • partial2 i (slice e c Lz u) y := by
  have hx : embedDisk y ∈ PipeOpen := hy
  unfold advect3R
  rw [Fin.sum_univ_three, Fin.sum_univ_two]
  simp_rw [slice_partial e c hL hu hp hy, mean_partial hL hu hp hx, axial_partial_zero hL hu hp hy]
  simp only [smul_zero, add_zero, map_smul, map_add, smul_add, slice]
  rw [smul_comm c (axialMeanR Lz u (embedDisk y) 0),
    smul_comm c (axialMeanR Lz u (embedDisk y) 1)]
  rfl

private lemma slice_rate {T t α : ℝ} {v : RealFlow} (e : Space3 →L[ℝ] F)
    (hv : JointSmooth T v) (ht : t ∈ Ioo (0 : ℝ) T) (hy : y ∈ Disk) :
    e (meanRate Lz α v (t,embedDisk y)) =
      deriv (fun s => slice e (Real.exp (α * s)) Lz (v s) y) t := by
  have hm := (mean_time_vector (Lz := Lz) hv ht hy).2
  have hd := ((hasDerivAt_id' t).const_mul α).exp.smul hm
  have he : (fun s => slice e (Real.exp (α * s)) Lz (v s) y) =
      fun s => e (Real.exp (α * s) • axialMeanR Lz (v s) (axialLine y 0)) := by
    funext s
    rw [map_smul]
    rfl
  rw [he]
  unfold meanRate meanWeighted
  erw [hd.deriv, (e.hasFDerivAt.comp_hasDerivAt t hd).deriv]

private lemma projected {ν α Tmax t : ℝ} {u₀ : Space3 → Space3} {v : RealFlow}
    {P : ℝ → Space3 → ℝ} (e : Space3 →L[ℝ] F) (hL : 0 < Lz)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax v P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) (hy : y ∈ Disk) :
    let c := Real.exp (α * t)
    let n := nonZeroAxialR Lz (v t)
    let h := slice horiz c Lz (v t)
    deriv (fun s => slice e (Real.exp (α * s)) Lz (v s) y) t +
        ν • (-slice e c Lz (lap3R (v t)) y) - α • slice e c Lz (v t) y =
      e (mkSpace3 0 0 (2 * (y 0 * h y 0 + y 1 * h y 1))) -
        slice e c Lz (advect3R n n) y -
        (∑ i : Fin 2, zeroModeHoriz Lz (v t) y i • partial2 i (slice e c Lz (v t)) y) -
        slice e c Lz (grad3R (P t)) y := by
  have hx : embedDisk y ∈ PipeOpen := hy
  have he := congrArg e (mean_equation (α := α) hL hs ht hx)
  obtain ⟨_,_,_,_,_,hreg,hjoint,_⟩ := hs
  obtain ⟨hu,hp,_⟩ := hreg t ht.1 ht.2
  have hv : JointSmooth Tmax v := hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) open_sub_closed)
  have ha : e (meanAdvection Lz α v (t,embedDisk y)) =
      ∑ i : Fin 2, zeroModeHoriz Lz (v t) y i •
        partial2 i (slice e (Real.exp (α * t)) Lz (v t)) y :=
    slice_advection e _ hL hu hp hy
  simp only [map_sub, map_add, map_neg, map_smul, meanDiffusion, meanSource, meanWeighted,
    slice_rate e hv ht hy, ha] at he
  rw [← add_sub_assoc, ← sub_eq_add_neg] at he
  exact he

end DiskMean

open DiskMean in
/-- The weighted horizontal and axial zero modes solve the disk equations at each
interior time. The disk pressure is the weighted axial mean of the pipe pressure. -/
theorem mean_disk_slices {Lz ν α Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let h := fun s y => Real.exp (α * s) • zeroModeHoriz Lz (u s) y
    let z := fun s y => Real.exp (α * s) * zeroModeAxial Lz (u s) y
    let n := nonZeroAxialR Lz (u t)
    let m := zeroModeHoriz Lz (u t)
    (∀ y ∈ Disk, div2R (h t) y = 0) ∧
    ∃ p : Space2 → ℝ, ContDiffOn ℝ ∞ p ClosedDisk ∧ ∀ y ∈ Disk,
      (deriv (fun s => h s y) t + ν • (-lap2RVec (h t) y) - α • h t y =
        -(Real.exp (α * t) • zeroModeHoriz Lz (advect3R n n) y) -
          (∑ i : Fin 2, m y i • partial2 i (h t) y) - grad2R p y) ∧
      (deriv (fun s => z s y) t + ν * (-lap2R (z t) y) - α * z t y =
        2 * (y 0 * h t y 0 + y 1 * h t y 1) - Real.exp (α * t) * zeroModeAxial Lz (advect3R n n) y -
          (∑ i : Fin 2, m y i • partial2 i (z t) y)) := by
  intro h z n m
  let c := Real.exp (α * t)
  obtain ⟨hu,hper,_,hpz,_⟩ := hs.2.2.2.2.2.1 t ht.1 ht.2
  have hp : ContDiffOn ℝ ∞ (P t) closedPipe := (hs.2.2.2.2.2.2.1.2 t ht).2.2
  constructor
  · intro y hy
    exact slice_div c hL hu hper (fun x hx => (hs.2.2.2.2.2.2.2 t ht.1 ht.2 x hx).2) hy
  refine ⟨fun x => c * lineMean Lz x (P t), contDiffOn_const.mul (pressure_smooth hL hp), ?_⟩
  intro y hy
  obtain ⟨hgrad,hzero⟩ := pressure_slice c hL hp hpz hy
  constructor
  · have he := projected (α := α) horiz hL hs ht hy
    have hl : lap2RVec (h t) y = slice horiz c Lz (lap3R (u t)) y := by
      ext i
      fin_cases i
      · exact slice_lap (coord 0) c hL hu hper hy
      · exact slice_lap (coord 1) c hL hu hper hy
    have hsource (a : ℝ) : horiz (mkSpace3 0 0 a) = 0 := by
      ext i
      fin_cases i <;> rfl
    dsimp only at he
    rw [hsource, zero_sub, hgrad, ← hl] at he
    exact he
  · have he := projected (α := α) (coord 2) hL hs ht hy
    dsimp only at he
    rw [hzero, sub_zero, ← slice_lap (coord 2) c hL hu hper hy] at he
    exact he

end PipePoiseuille
