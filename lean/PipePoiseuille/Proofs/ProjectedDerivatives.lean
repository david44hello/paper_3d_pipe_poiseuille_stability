-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.MeanLaplacian
public import Mathlib.Tactic.Module

/-!
# Differentiating the weighted fluctuation

In the open pipe axial averaging commutes with all three spatial
derivatives. For the third coordinate both sides vanish separately.
Iterating this identity gives the Laplacian of the nonzero modes.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz μ t : ℝ} {u : Space3 → Space3} {x : Space3}

lemma mean_partial (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u PipeOpen)
    (hp : IsAxialPeriodic Lz u) (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i (axialMeanR Lz u) x = axialMeanR Lz (partial3 i u) x := by
  let d := fun z => (fderiv ℝ u (setAxial (x,z))).comp horizontalPart
  have ha : Continuous (fun z => setAxial (x,z)) :=
    axialLine_joint.comp (continuous_const (y := mkSpace2 (x 0) (x 1)) |>.prodMk continuous_id)
  have hc : Continuous d := ((hu.continuousOn_fderiv_of_isOpen pipeOpen_isOpen
    (by simp)).comp_continuous ha (fun z => hx)).clm_comp continuous_const
  have hi : IntegrableOn d (Ioo 0 Lz) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold partial3
  rw [(mean_derivative Lz hu hx).fderiv, smul_apply, ContinuousLinearMap.integral_apply hi]
  simp only [d,ContinuousLinearMap.comp_apply]
  by_cases h : i = 2
  · subst i
    have he : horizontalPart (basis3 2) = 0 := by
      ext j
      fin_cases j <;> simp [basis3,horizontalPart,mkSpace3]
    obtain ⟨_, hz⟩ := axial_periodic_derivative (x := mkSpace2 (x 0) (x 1)) hx hu hp
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at hz
    rw [he]
    change _ = Lz⁻¹ • ∫ z in Ioo 0 Lz, partial3 2 u (axialLine (mkSpace2 (x 0) (x 1)) z)
    simp [hz]
  · have he : horizontalPart (basis3 i) = basis3 i := by
      ext j
      fin_cases i <;> fin_cases j <;> simp_all [horizontalPart,basis3,mkSpace3]
    rw [he]
    rfl

lemma fluctuation_partial (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u PipeOpen)
    (hp : IsAxialPeriodic Lz u) (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i (fluctuation Lz μ t u) x = fluctuation Lz μ t (partial3 i u) x := by
  have hd := (hu.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hm := (mean_derivative Lz hu hx).differentiableAt
  have he : DifferentiableAt ℝ (fun y => u y - axialMeanR Lz u y) x := hd.sub hm
  unfold fluctuation nonZeroAxialR partial3
  erw [fderiv_fun_const_smul he (Real.exp (μ * t)), fderiv_sub hd hm]
  change Real.exp (μ * t) • (partial3 i u x - partial3 i (axialMeanR Lz u) x) = _
  rw [mean_partial hL hu hp hx]
  rfl

lemma fluctuation_second (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u PipeOpen)
    (hp : IsAxialPeriodic Lz u) (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i (partial3 i (fluctuation Lz μ t u)) x =
      fluctuation Lz μ t (partial3 i (partial3 i u)) x := by
  have he : partial3 i (fluctuation Lz μ t u) =ᶠ[𝓝 x] fluctuation Lz μ t (partial3 i u) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using fluctuation_partial hL hu hp hy i
  rw [← fluctuation_partial hL (partial3_smooth hu i) (partial3_periodic hp i) hx i]
  exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (he.fderiv_eq (𝕜 := ℝ))

lemma component_partial (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    partial3 i (fun y => u y j) x = partial3 i u x j := by
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ j
  exact congrArg (fun d : Space3 →L[ℝ] ℝ => d (basis3 i)) (e.hasFDerivAt.comp x hu.hasFDerivAt).fderiv

lemma lap_vector (hu : DifferentiableOn ℝ u PipeOpen)
    (hd : ∀ i, DifferentiableOn ℝ (partial3 i u) PipeOpen) (hx : x ∈ PipeOpen) :
    lap3R u x = ∑ i, partial3 i (partial3 i u) x := by
  ext j
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ j
  change (∑ i : Fin 3, partial3 i (partial3 i (fun y => u y j)) x) =
    e (∑ i, partial3 i (partial3 i u) x)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : partial3 i (fun y => u y j) =ᶠ[𝓝 x] (fun y => partial3 i u y j) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
    exact component_partial (hu.differentiableAt (pipeOpen_isOpen.mem_nhds hy)) i j
  exact (congrArg (fun d : Space3 →L[ℝ] ℝ => d (basis3 i)) (he.fderiv_eq (𝕜 := ℝ))).trans
    (component_partial ((hd i).differentiableAt (pipeOpen_isOpen.mem_nhds hx)) i j)

lemma fluctuation_diff (μ t Lz : ℝ) (hu : ContDiffOn ℝ ∞ u PipeOpen) :
    DifferentiableOn ℝ (fluctuation Lz μ t u) PipeOpen := by
  intro x hx
  exact (((hu.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt
    (by simp)).sub (mean_derivative Lz hu hx).differentiableAt).const_smul
    (Real.exp (μ * t)) |>.differentiableWithinAt

lemma axial_integrable (Lz : ℝ) (hx : x ∈ PipeOpen) (hu : ContinuousOn u PipeOpen) :
    IntegrableOn (fun z => u (setAxial (x,z))) (Ioo 0 Lz) := by
  have hc : Continuous (fun z => setAxial (x,z)) := by
    exact continuous_iff_continuousAt.mpr fun z => (axialLine_deriv (mkSpace2 (x 0) (x 1)) z).continuousAt
  exact (hu.comp_continuous hc fun _ => hx).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma fluctuation_lap (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u PipeOpen)
    (hp : IsAxialPeriodic Lz u) (hx : x ∈ PipeOpen) :
    lap3R (fluctuation Lz μ t u) x = fluctuation Lz μ t (lap3R u) x := by
  have h₁ : ∀ i, DifferentiableOn ℝ (partial3 i (fluctuation Lz μ t u)) PipeOpen := by
    intro i
    exact (fluctuation_diff μ t Lz (partial3_smooth hu i)).congr
      (fun y hy => fluctuation_partial hL hu hp hy i)
  rw [lap_vector (fluctuation_diff μ t Lz hu) h₁ hx]
  simp_rw [fluctuation_second hL hu hp hx]
  let D := fun i => partial3 i (partial3 i u)
  have he (y) (hy : y ∈ PipeOpen) : lap3R u y = ∑ i, D i y :=
    lap_vector (hu.differentiableOn (by simp)) (fun i =>
      (partial3_smooth hu i).differentiableOn (by simp)) hy
  have hi (i : Fin 3) : IntegrableOn (fun z => D i (setAxial (x,z))) (Ioo 0 Lz) :=
    axial_integrable Lz hx (partial3_smooth (partial3_smooth hu i) i).continuousOn
  have hr : (fun z => lap3R u (setAxial (x,z))) = (fun z => ∑ i, D i (setAxial (x,z))) :=
    funext fun z => he _ hx
  unfold fluctuation nonZeroAxialR axialMeanR
  rw [he x hx]
  change _ = Real.exp (μ * t) • ((∑ i, D i x) - Lz⁻¹ • ∫ z in Ioo 0 Lz, lap3R u (setAxial (x,z)))
  rw [hr, integral_finsetSum _ (fun i _ => hi i)]
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
  rfl

lemma fluctuation_time {u : ℝ → Space3 → Space3} {T : ℝ}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 T ×ˢ PipeOpen))
    (ht : t ∈ Ioo (0 : ℝ) T) (hx : x ∈ PipeOpen) :
    deriv (fun s => fluctuation Lz μ s (u s) x) t =
      μ • fluctuation Lz μ t (u t) x + fluctuation Lz μ t (fun y => deriv (fun s => u s y) t) x := by
  have hc : ContDiffOn ℝ ∞ (fun s => u s x) (Ioo 0 T) :=
    h.comp (f := fun s : ℝ => (s,x)) (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => ⟨hs,hx⟩)
  have hu := (hc.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  have hm : HasDerivAt (fun s => axialMeanR Lz (u s) x)
      (axialMeanR Lz (fun y => deriv (fun s => u s y) t) x) t :=
    (mean_time_vector (Lz := Lz) h ht (x := mkSpace2 (x 0) (x 1)) hx).2
  have he := ((hasDerivAt_id' t).const_mul μ).exp
  have hd := he.smul (hu.hasDerivAt.sub hm)
  unfold fluctuation nonZeroAxialR
  erw [hd.deriv]
  simp only [mul_one,smul_smul,Pi.sub_apply]
  rw [add_comm, mul_comm (Real.exp (μ * t)) μ]

end PipePoiseuille
