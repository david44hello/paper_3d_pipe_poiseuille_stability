-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StreakWall
public import PipePoiseuille.Proofs.AxialProjection
public import PipePoiseuille.Proofs.TimeMajorant
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.Module

/-!
# The three nonlinear interactions on a pipe

The mean and its derivatives are invariant under axial translations.
The projection removes mean self-advection even after weighting.
All identities here are for the actual velocity field.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open scoped ContDiff

theorem convection_split (Lz μ t : ℝ) {u : Space3 → Space3} {x : Space3}
    (hu : DifferentiableAt ℝ u x) (hm : DifferentiableAt ℝ (axialMeanR Lz u) x) :
    interactions Lz μ t u x =
      weightedConvection μ t u x - Real.exp (μ * t) • advect3R (axialMeanR Lz u) (axialMeanR Lz u) x := by
  let v := fluctuation Lz μ t u
  let m := axialMeanR Lz u
  let a := Real.exp (μ * t)
  have hd (i : Fin 3) : partial3 i v x = a • (partial3 i u x - partial3 i m x) := by
    unfold partial3 v fluctuation nonZeroAxialR
    erw [fderiv_fun_const_smul (hu.sub hm) (Real.exp (μ * t)), fderiv_sub hu hm]
    rfl
  have hv (i : Fin 3) : v x i = a * (u x i - m x i) := rfl
  change Real.exp (-(μ * t)) • advect3R v v x + advect3R m v x + advect3R v m x =
    a • advect3R u u x - a • advect3R m m x
  simp only [advect3R,Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hd i, hv i, smul_smul, Real.exp_neg]
  have ha : a ≠ 0 := (Real.exp_pos _).ne'
  rw [show Real.exp (μ * t) = a from rfl, inv_mul_cancel_left₀ ha]
  module

lemma mean_invariant (Lz : ℝ) (u : Space3 → Space3) (x : Space3) (s : ℝ) :
    axialMeanR Lz u (x + mkSpace3 0 0 s) = axialMeanR Lz u x := by
  simp [axialMeanR, mkSpace3]

lemma mean_transport_invariant (Lz : ℝ) (u : Space3 → Space3) (x : Space3) (s : ℝ) :
    let m := axialMeanR Lz u
    advect3R m m (x + mkSpace3 0 0 s) = advect3R m m x := by
  intro m
  have he : (fun y => m (y + mkSpace3 0 0 s)) = m := funext (fun _ => mean_invariant _ _ _ _)
  have hd : fderiv ℝ m (x + mkSpace3 0 0 s) = fderiv ℝ m x := by
    rw [← fderiv_comp_add_right,he]
  unfold advect3R partial3
  rw [hd, show m (x + mkSpace3 0 0 s) = m x from mean_invariant _ _ _ _]

theorem mean_self_cancels {Lz : ℝ} (hL : 0 < Lz) (μ t : ℝ) {u : Space3 → Space3}
    (hu : DifferentiableOn ℝ u PipeOpen) (hm : DifferentiableOn ℝ (axialMeanR Lz u) PipeOpen)
    {x : Space3} (hx : x ∈ PipeOpen)
    (hi : IntegrableOn (fun z => weightedConvection μ t u (mkSpace3 (x 0) (x 1) z))
      (Ioo 0 Lz)) :
    nonZeroAxialR Lz (weightedConvection μ t u) x = nonZeroAxialR Lz (interactions Lz μ t u) x := by
  let m := axialMeanR Lz u
  let b := Real.exp (μ * t) • advect3R m m x
  have hopen : IsOpen PipeOpen := by
    apply isOpen_lt _ continuous_const
    fun_prop
  have he (y : Space3) (hy : y ∈ PipeOpen) := convection_split Lz μ t
    (hu.differentiableAt (hopen.mem_nhds hy)) (hm.differentiableAt (hopen.mem_nhds hy))
  have hshift (z : ℝ) : x + mkSpace3 0 0 (z - x 2) = mkSpace3 (x 0) (x 1) z := by
    ext i
    fin_cases i <;> simp [mkSpace3]
  have hfn : (fun z => interactions Lz μ t u (mkSpace3 (x 0) (x 1) z)) =
      (fun z => weightedConvection μ t u (mkSpace3 (x 0) (x 1) z) - b) := by
    funext z
    rw [he (mkSpace3 (x 0) (x 1) z) hx]
    have hv := mean_transport_invariant Lz u x (z - x 2)
    dsimp only at hv
    rw [hshift] at hv
    rw [hv]
  have hb : IntegrableOn (fun _ : ℝ => b) (Ioo (0 : ℝ) Lz) :=
    integrableOn_const (by simp)
  unfold nonZeroAxialR axialMeanR
  rw [he x hx,hfn,integral_sub hi hb,setIntegral_const]
  simp only [Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hL.le]
  rw [smul_sub, inv_smul_smul₀ hL.ne']
  unfold b m
  abel

lemma convection_integrability {Lz : ℝ} (μ t : ℝ) {u : Space3 → Space3} {x : Space3}
    (hu : ContDiffOn ℝ ∞ u PipeOpen) (hx : x ∈ PipeOpen) :
    IntegrableOn (fun z => weightedConvection μ t u (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) := by
  let a := fun z => mkSpace3 (x 0) (x 1) z
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (axialLine_deriv (mkSpace2 (x 0) (x 1)) z).continuousAt
  have hc : Continuous (fun z => u (a z)) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hm : a z ∈ PipeOpen := hx
    exact (hu.continuousOn.continuousAt (pipeOpen_isOpen.mem_nhds hm)).comp ha.continuousAt
  have hd (i : Fin 3) : Continuous (fun z => partial3 i u (a z)) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hm : a z ∈ PipeOpen := hx
    have h := (hu.contDiffAt (pipeOpen_isOpen.mem_nhds hm)).continuousAt_fderiv (by simp)
    exact (h.comp ha.continuousAt).clm_apply continuousAt_const
  have hfull : Continuous (fun z => weightedConvection μ t u (a z)) := by
    unfold weightedConvection advect3R
    refine Continuous.const_smul ?_ (Real.exp (μ * t))
    apply continuous_finsetSum
    intro i _
    exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp hc).smul (hd i)
  exact (hfull.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

lemma projection_comparison {Lz : ℝ} (hproj : MeanOrthogonal Lz)
    {u : Space3 → Space3} {p q : Lp Space3 2 (pipeMeasure Lz)}
    (he : ∀ᵐ x ∂pipeMeasure Lz, p x = u x ∧ q x = nonZeroAxialR Lz u x) : ‖q‖ ≤ ‖p‖ := by
  have h := hproj u p q he
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
  rcases (norm_nonneg q).eq_or_lt with hq|hq
  · exact hq.ge.trans (norm_nonneg p)
  exact le_of_mul_le_mul_right (by rw [← sq, ← sub_eq_zero.mp h]; exact real_inner_le_norm _ _) hq

theorem integrate_interactions {Lz ν μ T Tmax : ℝ} {u : ℝ → Space3 → Space3}
    {u₀ : Space3 → Space3} {P : ℝ → Space3 → ℝ} {p q r : TimeL2 ℝ}
    {F : TimeL2 (Lp Space3 2 (pipeMeasure Lz))} (hL : 0 < Lz)
    (hT : T < Tmax)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (h : ProductSlices Lz μ T u p q r F) :
    ‖F‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ := by
  obtain ⟨_,_,_,_,_,hreg,_,_⟩ := hs
  have h₁ := TimeMajorant.of_signal (f := p) le_rfl
  have h₂ := TimeMajorant.of_signal (f := q) le_rfl
  have h₃ := TimeMajorant.of_signal (f := r) le_rfl
  apply ((h₁.add h₂).add h₃).norm_le
  filter_upwards [h] with t ht
  split at ht
  · rename_i ht'
    obtain ⟨X,Y,Z,hX,hY,hZ,hrep⟩ := ht
    have hu := (hreg t ht'.1 (ht'.2.trans hT)).1
    have hm : DifferentiableOn ℝ (axialMeanR Lz (u t)) PipeOpen :=
      fun _ hx => (mean_derivative Lz hu hx).differentiableAt.differentiableWithinAt
    have hb : ‖F t‖ ≤ ‖X + Y + Z‖ := by
      apply projection_comparison (mean_orthogonal hL) (u := interactions Lz μ t (u t))
      filter_upwards [hrep,Lp.coeFn_add X Y,Lp.coeFn_add (X + Y) Z,
        ae_restrict_mem (show MeasurableSet (PipeFund Lz) by
          have hz : Measurable (fun x : Space3 => x 2) := by fun_prop
          have hr : Measurable (fun x : Space3 => x 0 ^ 2 + x 1 ^ 2) := by fun_prop
          exact (measurableSet_lt hr (measurable_const (a := (1 : ℝ)))).inter
            ((measurableSet_lt (measurable_const (a := (0 : ℝ))) hz).inter
              (measurableSet_lt hz (measurable_const (a := Lz)))))] with x hx h₄ h₅ hx'
      have hx0 : x ∈ PipeOpen := hx'.1
      refine ⟨?_, hx.1.trans (mean_self_cancels hL μ t (hu.differentiableOn (by simp)) hm hx0
        (convection_integrability μ t hu hx0))⟩
      simp only [h₅,Pi.add_apply,h₄,hx.2.1,hx.2.2.1,hx.2.2.2]
      rfl
    exact hb.trans ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hX.le hY.le)) hZ.le))
  · rw [ht,norm_zero]
    positivity

end PipePoiseuille
