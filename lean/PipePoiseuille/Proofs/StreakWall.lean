-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.WallContinuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.LinearCombination

/-!
# Axial averaging and the wall trace in Lemma 5.2

Both axial derivatives disappear by periodicity. We establish the wall
condition as an interior limit so it is independent of the extension
of the velocity outside the physical pipe.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

lemma mean_axial_partial {x : Space2} {u : Space3 → Space3} {Lz : ℝ} (hx : x ∈ Disk)
    (hu : ContDiffOn ℝ ∞ u PipeOpen) (hp : IsAxialPeriodic Lz u) :
    IntervalIntegrable (fun z => partial3 2 u (axialLine x z) 2) volume (0 : ℝ) Lz ∧
    (∫ z in (0 : ℝ)..Lz, partial3 2 u (axialLine x z) 2) = 0 := by
  obtain ⟨hi,hz⟩ := axial_periodic_derivative hx hu hp
  let P : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 2
  have h₁ := P.intervalIntegral_comp_comm hi
  rw [hz, map_zero] at h₁
  exact ⟨⟨P.integrable_comp hi.1, P.integrable_comp hi.2⟩,h₁⟩

lemma mean_axis_momentum {Lz ν t : ℝ} {u : ℝ → Space3 → Space3} {P : Space3 → ℝ}
    {x : Space2} (hx : x ∈ Disk) (hu : ContDiffOn ℝ ∞ (u t) PipeOpen)
    (hp : IsAxialPeriodic Lz (u t)) (hP : ContDiffOn ℝ ∞ P PipeOpen) (hper : IsAxialPeriodic Lz P)
    (htime : IntervalIntegrable (fun z => axialRate u t (axialLine x z)) volume 0 Lz)
    (hlap : IntervalIntegrable (fun z => axialComponent (lap3R (u t)) (axialLine x z)) volume 0 Lz)
    (he : ∀ y ∈ PipeOpen, deriv (fun s : ℝ => u s y) t - ν • lap3R (u t) y +
      poiseuilleV y • partial3 2 (u t) y + mkSpace3 0 0 (-2 * WfieldR (u t) y) + grad3R P y =
      -advect3R (u t) (u t) y) :
    ν * lineMean Lz x (axialComponent (lap3R (u t))) = lineMean Lz x (axialRate u t) -
      2 * lineMean Lz x (WfieldR (u t)) + lineMean Lz x (axialComponent (advect3R (u t) (u t))) := by
  obtain ⟨hD, hd⟩ := mean_axial_partial hx hu hp
  obtain ⟨hQ, hq⟩ := axial_periodic_derivative hx hP hper
  let V := 1 - (x 0 ^ 2 + x 1 ^ 2)
  have hW : IntervalIntegrable (fun z => WfieldR (u t) (axialLine x z)) volume 0 Lz := by
    have hc : Continuous (fun z => u t (axialLine x z)) := by
      rw [continuous_iff_continuousAt]
      exact fun z => (hu.continuousOn.continuousAt (pipeOpen_isOpen.mem_nhds
        (axialLine_inside hx z))).comp (axialLine_deriv x z).continuousAt
    change IntervalIntegrable (fun z => x 0 * u t (axialLine x z) 0 + x 1 * u t (axialLine x z) 1) volume 0 Lz
    have e (i : Fin 3) : Continuous (fun z => u t (axialLine x z) i) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp hc
    exact ((continuous_const.mul (e 0)).add (continuous_const.mul (e 1))).intervalIntegrable _ _
  have hpoint : (fun z => axialComponent (advect3R (u t) (u t)) (axialLine x z)) =
      (fun z => -(axialRate u t (axialLine x z) - ν * axialComponent (lap3R (u t)) (axialLine x z) +
        V * partial3 2 (u t) (axialLine x z) 2 + -2 * WfieldR (u t) (axialLine x z) +
        partial3 2 P (axialLine x z))) := by
    funext z
    have h := congrArg (fun v : Space3 => v 2) (he _ (axialLine_inside hx z))
    change axialRate u t (axialLine x z) - ν * axialComponent (lap3R (u t)) (axialLine x z) +
        V * partial3 2 (u t) (axialLine x z) 2 + -2 * WfieldR (u t) (axialLine x z) +
        partial3 2 P (axialLine x z) = -axialComponent (advect3R (u t) (u t)) (axialLine x z) at h
    exact (neg_eq_iff_eq_neg.mp h.symm)
  unfold lineMean
  rw [hpoint]
  have h₁ := htime.sub (hlap.const_mul ν)
  have h₂ := h₁.add (hD.const_mul V)
  have h₃ := h₂.add (hW.const_mul (-2))
  erw [intervalIntegral.integral_neg, intervalIntegral.integral_add h₃ hQ,
    intervalIntegral.integral_add h₂ (hW.const_mul (-2)), intervalIntegral.integral_add h₁ (hD.const_mul V),
    intervalIntegral.integral_sub htime (hlap.const_mul ν)]
  simp only [intervalIntegral.integral_const_mul, hd, hq]
  ring


/-- Interior streak equation obtained by averaging the physical PDE.
The last equality identifies the averaged time derivative. -/
theorem streak_interior {Lz ν T t : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hsol : IsStrongPertNSSolOn Lz ν u₀ T u P)
    (ht : t ∈ Ioo (0 : ℝ) T) {x : Space2} (hx : x ∈ Disk) :
    ν * lap2R (zeroModeAxial Lz (u t)) x = lineMean Lz x (axialRate u t) -
      2 * lineMean Lz x (WfieldR (u t)) + lineMean Lz x (axialComponent (advect3R (u t) (u t))) ∧
    lineMean Lz x (axialRate u t) = deriv (fun s => zeroModeAxial Lz (u s) x) t := by
  obtain ⟨_,_,_,_,_,hreg,hjoint,he⟩ := hsol
  obtain ⟨hu,hup,hp,hpp,_⟩ := hreg t ht.1 ht.2
  obtain ⟨hil,h₂⟩ := laplacian_mean hL hx hu hup
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 T ×ˢ PipeOpen) :=
    hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) open_sub_closed)
  obtain ⟨hit,h₁⟩ := axial_time_derivative hL hc ht hx
  have hm := mean_axis_momentum hx hu hup hp hpp hit hil (fun z hz => (he t ht.1 ht.2 z hz).1)
  rw [h₂] at hm
  exact ⟨hm,h₁⟩

lemma boundary_lift_and_transport {u : Space3 → Space3} {Lz : ℝ} (h : ∀ y, radSq3 y = 1 → u y = 0)
    {x : Space2} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
    lineMean Lz x (WfieldR u) = 0 ∧ lineMean Lz x (axialComponent (advect3R u u)) = 0 := by
  have hz : ∀ z, u (axialLine x z) = 0 := fun z => h _ hx
  simp [lineMean, WfieldR, axialComponent, advect3R, hz]

theorem streak_wall {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hν : 0 < ν) (hsol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) : ZeroStreakTrace Lz Tmax u := by
  have hreg := hsol.2.2.2.2.2.1
  have hjoint := hsol.2.2.2.2.2.2.1
  intro t ht x hx
  have hw := (hreg t ht.1 ht.2).2.2.2.2
  have hwall : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ y, radSq3 y = 1 → u s y = 0 :=
    fun s hs => (hreg s hs.1 hs.2).2.2.2.2
  obtain ⟨hdt,hW,hA⟩ := solution_wall_continuity (Lz := Lz) ht hjoint.1 hw
  have hd : lineMean Lz x (axialRate u t) = 0 := by
    have hz (z : ℝ) : axialRate u t (axialLine x z) = 0 := by
      have heq : (fun s => u s (axialLine x z)) =ᶠ[𝓝 t] (fun _ => (0 : Space3)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hwall s hs _ hx
      simp [axialRate,heq.deriv_eq]
    simp [lineMean,hz]
  obtain ⟨h1,h2⟩ := boundary_lift_and_transport (Lz := Lz) hw hx
  have hsub : Disk ⊆ ClosedDisk := fun y h => (show y 0 ^ 2 + y 1 ^ 2 < 1 from h).le
  have hx' : x ∈ ClosedDisk := hx.le
  have hlim := (((hdt x hx').mono hsub).tendsto.sub (((hW x hx').mono hsub).tendsto.const_mul 2)).add
    ((hA x hx').mono hsub).tendsto
  have hl := hlim.const_mul ν⁻¹
  rw [hd, h1, h2, mul_zero, sub_zero, add_zero, mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hm := (streak_interior hL hsol ht hy).1
  rw [← hm, inv_mul_cancel_left₀ hν.ne']

end PipePoiseuille
