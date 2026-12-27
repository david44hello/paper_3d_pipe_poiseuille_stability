-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.CylMeasure
public import PipePoiseuille.Proofs.KineticDataBuild
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polar Divergence Theorem, Radial Trace, Axial Poincaré, and 3D Bochner Identity on `Ω_L`

Provides all integral identities on `PipeFund Lz` needed for Lemma 4.2 (Stokes pressure
interpolation):
1. `pipe_div_theorem`: polar 1D FTC divergence theorem with boundary flux on `∂D × (0, Lz)`.
2. `pipe_radial_trace_le`: radial trace inequality `‖g|_{∂Ω}‖² ≤ 2‖g‖² + 2‖g‖‖∇_h g‖`.
3. `pipe_axial_poincare_scalar`: 1D FTC axial Poincaré `‖p‖_{L²} ≤ Lz ‖∂_z p‖_{L²}` for `P₀ p = 0`.
4. `pipe_neumann_green` & `pipe_lap_grad_ibp`: scalar Neumann Green and vector-gradient IBP.
5. `pipe_neumann_bochner`: 3D Bochner/Grisvard identity `‖D² φ‖² ≤ ‖Δ φ‖²` and `‖φ‖_{H²} ≤ C(Lz) ‖Δ φ‖`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-- Scalar 3D Laplacian on `Space3`. -/
def lap3RScalar (φ : Space3 → ℝ) (x : Space3) : ℝ :=
  ∑ i : Fin 3, partial3 i (partial3 i φ) x

/-- Smooth `Lz`-periodic scalar on `Space3` with homogeneous Neumann boundary condition
`∂_r φ = 0` on `∂D × ℝ` and zero axial mean `P₀ φ = 0`. -/
def IsSmoothNeumannPipe (Lz : ℝ) (φ : Space3 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ IsAxialPeriodic Lz φ ∧
    (∀ θ z : ℝ, Real.cos θ * partial3 0 φ (cylPt 1 θ z) +
      Real.sin θ * partial3 1 φ (cylPt 1 θ z) = 0) ∧
    (∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, φ (mkSpace3 (x 0) (x 1) z) = 0)

/-! ## 1. Polar coordinate derivatives and integral conversion -/

private lemma cylPt_mem_closedPipe {r θ z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    cylPt r θ z ∈ closedPipe := by
  change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ 1
  have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [h1]; nlinarith

private lemma cylPt_mem_pipeOpen {r θ z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cylPt r θ z ∈ PipeOpen := by
  change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
  have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [h1]; nlinarith

private lemma cylPt_continuous : Continuous cylMap := by
  have he : cylMap = fun p : ℝ × ℝ × ℝ => mkSpace3 (p.1 * Real.cos p.2.1) (p.1 * Real.sin p.2.1) p.2.2 := rfl
  rw [he]
  apply Continuous.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

private lemma hasDerivAt_cylPt_r (r θ z : ℝ) :
    HasDerivAt (fun s => cylPt s θ z) (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) r := by
  have heq : (fun s => cylPt s θ z) =
      fun s => s • (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) + z • basis3 2 := by
    funext s; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
  rw [heq]
  simpa using ((hasDerivAt_id r).smul_const (Real.cos θ • basis3 0 + Real.sin θ • basis3 1)).add_const (z • basis3 2)

private lemma hasDerivAt_cylPt_theta (r θ z : ℝ) :
    HasDerivAt (fun τ => cylPt r τ z)
      ((-r * Real.sin θ) • basis3 0 + (r * Real.cos θ) • basis3 1) θ := by
  have heq : (fun τ => cylPt r τ z) =
      fun τ => (r * Real.cos τ) • basis3 0 + (r * Real.sin τ) • basis3 1 + z • basis3 2 := by
    funext τ; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
  rw [heq]
  have h0 := ((Real.hasDerivAt_cos θ).const_mul r).smul_const (basis3 0)
  have h1 := ((Real.hasDerivAt_sin θ).const_mul r).smul_const (basis3 1)
  refine ((h0.add h1).add_const (z • basis3 2)).congr_deriv ?_
  ext i; fin_cases i <;> simp [basis3] <;> ring

private lemma hasDerivAt_cylPt_z (r θ z : ℝ) :
    HasDerivAt (fun s => cylPt r θ s) (basis3 2) z := by
  have heq : (fun s => cylPt r θ s) =
      fun s => (r * Real.cos θ) • basis3 0 + (r * Real.sin θ) • basis3 1 + s • basis3 2 := by
    funext s; ext i; fin_cases i <;> simp [cylPt, mkSpace3, basis3]
  rw [heq]
  simpa using ((hasDerivAt_id z).smul_const (basis3 2)).const_add
    ((r * Real.cos θ) • basis3 0 + (r * Real.sin θ) • basis3 1)

private lemma hasDerivAt_comp_cylPt_r {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → E} {r θ z : ℝ} (hd : DifferentiableAt ℝ f (cylPt r θ z)) :
    HasDerivAt (fun s => f (cylPt s θ z))
      (Real.cos θ • partial3 0 f (cylPt r θ z) + Real.sin θ • partial3 1 f (cylPt r θ z)) r := by
  have hc := hd.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_cylPt_r r θ z)
  refine hc.congr_deriv ?_
  simp only [map_add, map_smul, partial3]

private lemma hasDerivAt_comp_cylPt_theta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → E} {r θ z : ℝ} (hd : DifferentiableAt ℝ f (cylPt r θ z)) :
    HasDerivAt (fun τ => f (cylPt r τ z))
      ((-r * Real.sin θ) • partial3 0 f (cylPt r θ z) + (r * Real.cos θ) • partial3 1 f (cylPt r θ z)) θ := by
  have hc := hd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_cylPt_theta r θ z)
  refine hc.congr_deriv ?_
  simp only [map_add, map_smul, partial3]

private lemma hasDerivAt_comp_cylPt_z {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → E} {r θ z : ℝ} (hd : DifferentiableAt ℝ f (cylPt r θ z)) :
    HasDerivAt (fun s => f (cylPt r θ s)) (partial3 2 f (cylPt r θ z)) z :=
  hd.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_cylPt_z r θ z)

/-- Convert an integral on `PipeFund Lz` to an iterated cylindrical integral `(z, θ, r)` with weight `r`. -/
lemma pipe_integral_eq_cyl {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → ℝ} (hf : ContinuousOn f closedPipe) :
    ∫ x in PipeFund Lz, f x =
      ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        ∫ r in Ioo (0 : ℝ) 1, r * f (cylPt r θ z) := by
  change ∫ x, f x ∂pipeMeasure Lz = _
  have hmeas_f : AEStronglyMeasurable f (pipeMeasure Lz) :=
    (hf.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
  rw [← (cyl_preserving Lz).map_eq, integral_map (cyl_preserving Lz).measurable.aemeasurable
    (by rwa [(cyl_preserving Lz).map_eq])]
  have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => f (cylMap p))
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)) :=
    hf.comp cylPt_continuous.continuousOn fun p hp => cylPt_mem_closedPipe hp.1.1 hp.1.2
  have hcomp_int : Integrable (fun p : ℝ × ℝ × ℝ => f (cylMap p)) (cylMeasure Lz) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hcomp_cont
    have : IsFiniteMeasure (cylMeasure Lz) := by
      have : IsFiniteMeasure (axisMeasure Lz) := ⟨by unfold axisMeasure; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have : IsFiniteMeasure angleMeasure := ⟨by unfold angleMeasure; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      unfold cylMeasure; infer_instance
    refine (integrable_const (max M 0)).mono' ?_ ?_
    · have hm : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Lz)) :=
        measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
      have hc' := hcomp_cont.mono (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      have hmeas_vol : AEStronglyMeasurable (fun p => f (cylMap p))
          (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Lz))) :=
        hc'.aestronglyMeasurable hm
      have hac : cylMeasure Lz ≪ volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Lz)) := by
        unfold cylMeasure radialMeasure angleMeasure axisMeasure
        have hvol : volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Lz)) =
            (volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioo (0 : ℝ) Lz))) := by
          rw [Measure.prod_restrict, Measure.prod_restrict]; rfl
        rw [hvol]
        exact (withDensity_absolutelyContinuous _ _).prod Measure.AbsolutelyContinuous.rfl
      exact hmeas_vol.mono_ac hac
    · have hae : ∀ᵐ p ∂cylMeasure Lz, p ∈ Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Lz) := by
        have hm : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Lz)) :=
          measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
        have hac : cylMeasure Lz ≪ volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Lz)) := by
          unfold cylMeasure radialMeasure angleMeasure axisMeasure
          have hvol : volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Lz)) =
              (volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioo (0 : ℝ) Lz))) := by
            rw [Measure.prod_restrict, Measure.prod_restrict]; rfl
          rw [hvol]
          exact (withDensity_absolutelyContinuous _ _).prod Measure.AbsolutelyContinuous.rfl
        exact hac (ae_restrict_mem hm)
      filter_upwards [hae] with p hp
      exact (hM p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩).trans (le_max_left _ _)
  rw [integral_prod_symm _ hcomp_int]
  have hswap : Integrable (fun q : (ℝ × ℝ) × ℝ => f (cylMap (q.2, q.1)))
      ((angleMeasure.prod (axisMeasure Lz)).prod radialMeasure) := hcomp_int.swap
  -- Unpack `radialMeasure` as `r * ...` on `Ioo 0 1`
  have hinner (θ z : ℝ) : ∫ r, f (cylPt r θ z) ∂radialMeasure =
      ∫ r in Ioo (0 : ℝ) 1, r * f (cylPt r θ z) := by
    unfold radialMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]
  have hprod_int : Integrable (fun q : ℝ × ℝ => ∫ r in Ioo (0 : ℝ) 1, r * f (cylPt r q.1 q.2))
      (angleMeasure.prod (axisMeasure Lz)) := by
    have h1 := hcomp_int.integral_prod_right
    exact h1.congr (ae_of_all _ fun q => hinner q.1 q.2)
  have hstep1 : ∫ q, (∫ r, f (cylMap (r, q)) ∂radialMeasure) ∂(angleMeasure.prod (axisMeasure Lz)) =
      ∫ q, (∫ r in Ioo (0 : ℝ) 1, r * f (cylPt r q.1 q.2)) ∂(angleMeasure.prod (axisMeasure Lz)) :=
    integral_congr_ae (ae_of_all _ fun q => hinner q.1 q.2)
  rw [hstep1, integral_prod_symm _ hprod_int]

/-! ## 2. Polar Divergence Theorem with Boundary Term -/

/-- Polar 1D FTC Divergence Theorem on `PipeFund Lz` with explicit wall flux on `∂D × (0, Lz)`. -/
theorem pipe_div_theorem {Lz : ℝ} (hL : 0 < Lz) {F : Space3 → Space3}
    (hF : ContDiff ℝ ∞ F) (hper : IsAxialPeriodic Lz F) :
    ∫ x in PipeFund Lz, div3R F x =
      ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        (Real.cos θ * F (cylPt 1 θ z) 0 + Real.sin θ * F (cylPt 1 θ z) 1) := by
  have hdiv_cont : Continuous (div3R F) := by
    unfold div3R
    refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (fun x => fderiv ℝ (fun y => F y i) x (basis3 i)) :=
      (((((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp hF).fderiv_right (m := ∞) (by simp)).continuous).clm_apply continuous_const)
    exact hc
  rw [pipe_integral_eq_cyl hL hdiv_cont.continuousOn]
  let Fr : ℝ → ℝ → ℝ → ℝ := fun r θ z => Real.cos θ * F (cylPt r θ z) 0 + Real.sin θ * F (cylPt r θ z) 1
  let Fth : ℝ → ℝ → ℝ → ℝ := fun r θ z => -Real.sin θ * F (cylPt r θ z) 0 + Real.cos θ * F (cylPt r θ z) 1
  let d1 : ℝ → ℝ → ℝ → ℝ := fun r θ z =>
    Fr r θ z + r * (Real.cos θ * (Real.cos θ * partial3 0 (fun y => F y 0) (cylPt r θ z) +
        Real.sin θ * partial3 1 (fun y => F y 0) (cylPt r θ z)) +
      Real.sin θ * (Real.cos θ * partial3 0 (fun y => F y 1) (cylPt r θ z) +
        Real.sin θ * partial3 1 (fun y => F y 1) (cylPt r θ z)))
  let d2 : ℝ → ℝ → ℝ → ℝ := fun r θ z =>
    -Fr r θ z + r * (-Real.sin θ * (-Real.sin θ * partial3 0 (fun y => F y 0) (cylPt r θ z) +
        Real.cos θ * partial3 1 (fun y => F y 0) (cylPt r θ z)) +
      Real.cos θ * (-Real.sin θ * partial3 0 (fun y => F y 1) (cylPt r θ z) +
        Real.cos θ * partial3 1 (fun y => F y 1) (cylPt r θ z)))
  let d3 : ℝ → ℝ → ℝ → ℝ := fun r θ z => r * partial3 2 (fun y => F y 2) (cylPt r θ z)
  have hsplit (r θ z : ℝ) : r * div3R F (cylPt r θ z) = d1 r θ z + d2 r θ z + d3 r θ z := by
    have hdiv3 : div3R F (cylPt r θ z) =
        partial3 0 (fun y => F y 0) (cylPt r θ z) +
        partial3 1 (fun y => F y 1) (cylPt r θ z) +
        partial3 2 (fun y => F y 2) (cylPt r θ z) := by
      unfold div3R; exact Fin.sum_univ_three _
    rw [hdiv3]
    dsimp only [d1, d2, d3, Fr]
    set a00 := partial3 0 (fun y => F y 0) (cylPt r θ z)
    set a10 := partial3 1 (fun y => F y 0) (cylPt r θ z)
    set a01 := partial3 0 (fun y => F y 1) (cylPt r θ z)
    set a11 := partial3 1 (fun y => F y 1) (cylPt r θ z)
    set a22 := partial3 2 (fun y => F y 2) (cylPt r θ z)
    have hcs := Real.cos_sq_add_sin_sq θ
    calc r * (a00 + a11 + a22)
        = r * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * a00 + (Real.cos θ ^ 2 + Real.sin θ ^ 2) * a11 + a22) := by
          rw [hcs, one_mul, one_mul]
      _ = _ := by ring
  have hFi_cont (i : Fin 3) : Continuous (fun y => F y i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hF.continuous
  have hFi_diff (i : Fin 3) : ContDiff ℝ ∞ (fun y => F y i) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp hF
  have hpart_cont (i j : Fin 3) : Continuous (partial3 i (fun y => F y j)) :=
    (((hFi_diff j).fderiv_right (m := ∞) (by simp)).continuous).clm_apply continuous_const
  have hcos_p : Continuous (fun p : ℝ × ℝ × ℝ => Real.cos p.2.1) :=
    Real.continuous_cos.comp (continuous_fst.comp continuous_snd)
  have hsin_p : Continuous (fun p : ℝ × ℝ × ℝ => Real.sin p.2.1) :=
    Real.continuous_sin.comp (continuous_fst.comp continuous_snd)
  have hFr_cont : Continuous (fun p : ℝ × ℝ × ℝ => Fr p.1 p.2.1 p.2.2) :=
    (hcos_p.mul ((hFi_cont 0).comp cylPt_continuous)).add (hsin_p.mul ((hFi_cont 1).comp cylPt_continuous))
  have hd1_cont : Continuous (fun p : ℝ × ℝ × ℝ => d1 p.1 p.2.1 p.2.2) :=
    hFr_cont.add (continuous_fst.mul
      ((hcos_p.mul ((hcos_p.mul ((hpart_cont 0 0).comp cylPt_continuous)).add
        (hsin_p.mul ((hpart_cont 1 0).comp cylPt_continuous)))).add
       (hsin_p.mul ((hcos_p.mul ((hpart_cont 0 1).comp cylPt_continuous)).add
        (hsin_p.mul ((hpart_cont 1 1).comp cylPt_continuous))))))
  have hd2_cont : Continuous (fun p : ℝ × ℝ × ℝ => d2 p.1 p.2.1 p.2.2) :=
    hFr_cont.neg.add (continuous_fst.mul
      ((hsin_p.neg.mul ((hsin_p.neg.mul ((hpart_cont 0 0).comp cylPt_continuous)).add
        (hcos_p.mul ((hpart_cont 1 0).comp cylPt_continuous)))).add
       (hcos_p.mul ((hsin_p.neg.mul ((hpart_cont 0 1).comp cylPt_continuous)).add
        (hcos_p.mul ((hpart_cont 1 1).comp cylPt_continuous))))))
  have hd3_cont : Continuous (fun p : ℝ × ℝ × ℝ => d3 p.1 p.2.1 p.2.2) :=
    continuous_fst.mul ((hpart_cont 2 2).comp cylPt_continuous)
  have hint_box {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g) :
      Integrable g ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioo (0 : ℝ) Lz)))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  -- Split the triple integral into `I₁ + I₂ + I₃`
  have hI1 (z θ : ℝ) : ∫ r in Ioo (0 : ℝ) 1, d1 r θ z = Fr 1 θ z := by
    have hder (r : ℝ) (_ : r ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun s => s * Fr s θ z) (d1 r θ z) r := by
      have h0 := hasDerivAt_comp_cylPt_r (r := r) (θ := θ) (z := z) ((hFi_diff 0).differentiable (by simp) _)
      have h1 := hasDerivAt_comp_cylPt_r (r := r) (θ := θ) (z := z) ((hFi_diff 1).differentiable (by simp) _)
      have hFr := (h0.const_mul (Real.cos θ)).add (h1.const_mul (Real.sin θ))
      have hmul := (hasDerivAt_id r).mul hFr
      refine hmul.congr_deriv ?_
      change 1 * Fr r θ z + r * _ = d1 r θ z
      simp only [smul_eq_mul, d1, Fr]; ring
    have hc : Continuous (fun r => d1 r θ z) :=
      hd1_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable 0 1)]
    ring
  have hI2 (r z : ℝ) : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), d2 r θ z = 0 := by
    have hder (θ : ℝ) (_ : θ ∈ uIcc (0 : ℝ) (2 * Real.pi)) :
        HasDerivAt (fun τ => Fth r τ z) (d2 r θ z) θ := by
      have h0 := hasDerivAt_comp_cylPt_theta (r := r) (θ := θ) (z := z) ((hFi_diff 0).differentiable (by simp) _)
      have h1 := hasDerivAt_comp_cylPt_theta (r := r) (θ := θ) (z := z) ((hFi_diff 1).differentiable (by simp) _)
      have ht0 := ((Real.hasDerivAt_sin θ).fun_neg).mul h0
      have ht1 := (Real.hasDerivAt_cos θ).mul h1
      refine (ht0.add ht1).congr_deriv ?_
      simp only [smul_eq_mul, d2, Fr]; ring
    have hc : Continuous (fun θ => d2 r θ z) :=
      hd2_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable 0 (2 * Real.pi))]
    have hc2 : cylPt r (2 * Real.pi) z = cylPt r 0 z := by
      simp [cylPt, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    simp [Fth, hc2, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  have hI3 (r θ : ℝ) : ∫ z in Ioo (0 : ℝ) Lz, d3 r θ z = 0 := by
    have hder (z : ℝ) (_ : z ∈ uIcc (0 : ℝ) Lz) :
        HasDerivAt (fun s => r * F (cylPt r θ s) 2) (d3 r θ z) z := by
      have h2 := hasDerivAt_comp_cylPt_z (r := r) (θ := θ) (z := z) ((hFi_diff 2).differentiable (by simp) _)
      exact h2.const_mul r
    have hc : Continuous (fun z => d3 r θ z) :=
      hd3_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable 0 Lz)]
    have hsh : cylPt r θ Lz = shiftZ Lz (cylPt r θ 0) := by
      ext i; fin_cases i <;> simp [cylPt, shiftZ, mkSpace3]
    rw [hsh, hper, sub_self]
  -- Evaluate the triple integral of `d1 + d2 + d3`
  have hsum_inner (z θ : ℝ) :
      ∫ r in Ioo (0 : ℝ) 1, r * div3R F (cylPt r θ z) =
        Fr 1 θ z + (∫ r in Ioo (0 : ℝ) 1, d2 r θ z) + (∫ r in Ioo (0 : ℝ) 1, d3 r θ z) := by
    have hi1 : IntegrableOn (fun r => d1 r θ z) (Ioo 0 1) :=
      ((hd1_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun r => d2 r θ z) (Ioo 0 1) :=
      ((hd2_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hi3 : IntegrableOn (fun r => d3 r θ z) (Ioo 0 1) :=
      ((hd3_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    simp_rw [hsplit]
    erw [integral_add (hi1.add hi2) hi3, integral_add hi1 hi2]
    rw [hI1 z θ]
  simp_rw [hsum_inner]
  have hint_Fr : Integrable (fun q : ℝ × ℝ => Fr 1 q.1 q.2)
      ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioo (0 : ℝ) Lz))) := by
    rw [Measure.prod_restrict]
    have hc : Continuous (fun q : ℝ × ℝ => Fr 1 q.1 q.2) :=
      hFr_cont.comp ((continuous_const (y := (1 : ℝ))).prodMk continuous_id)
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hint_2 := (hint_box hd2_cont).integral_prod_right
  have hint_3 := (hint_box hd3_cont).integral_prod_right
  have hadd_z (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) Lz) :
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        (Fr 1 θ z + (∫ r in Ioo (0 : ℝ) 1, d2 r θ z) + (∫ r in Ioo (0 : ℝ) 1, d3 r θ z)) =
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Fr 1 θ z) +
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, d2 r θ z) +
      (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, d3 r θ z) := by
    have hfr_th : IntegrableOn (fun θ => Fr 1 θ z) (Ioo 0 (2 * Real.pi)) := by
      have hc : Continuous (fun θ => Fr 1 θ z) :=
        hFr_cont.comp ((continuous_const (y := (1 : ℝ))).prodMk (continuous_id.prodMk (continuous_const (y := z))))
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have h2_th : IntegrableOn (fun θ => ∫ r in Ioo (0 : ℝ) 1, d2 r θ z) (Ioo 0 (2 * Real.pi)) := by
      have h2p : Integrable (fun p : ℝ × ℝ => d2 p.1 p.2 z)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        have hc : Continuous (fun p : ℝ × ℝ => d2 p.1 p.2 z) :=
          hd2_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      exact h2p.integral_prod_right
    have h3_th : IntegrableOn (fun θ => ∫ r in Ioo (0 : ℝ) 1, d3 r θ z) (Ioo 0 (2 * Real.pi)) := by
      have h3p : Integrable (fun p : ℝ × ℝ => d3 p.1 p.2 z)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        have hc : Continuous (fun p : ℝ × ℝ => d3 p.1 p.2 z) :=
          hd3_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      exact h3p.integral_prod_right
    erw [integral_add (hfr_th.add h2_th) h3_th, integral_add hfr_th h2_th]
  have h2_zero (z : ℝ) : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, d2 r θ z = 0 := by
    have h2p : Integrable (fun p : ℝ × ℝ => d2 p.1 p.2 z)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      have hc : Continuous (fun p : ℝ × ℝ => d2 p.1 p.2 z) :=
        hd2_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [← integral_prod_symm _ h2p, integral_prod _ h2p]
    exact integral_eq_zero_of_ae (ae_of_all _ fun r => hI2 r z)
  have h3_zero : ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
      ∫ r in Ioo (0 : ℝ) 1, d3 r θ z = 0 := by
    have h3_swap := integral_prod_symm (fun q : ℝ × ℝ => ∫ r in Ioo (0 : ℝ) 1, d3 r q.1 q.2) hint_3
    have h3_lhs := (integral_prod (fun q : ℝ × ℝ => ∫ r in Ioo (0 : ℝ) 1, d3 r q.1 q.2) hint_3).symm.trans h3_swap
    rw [← h3_lhs]
    refine integral_eq_zero_of_ae (ae_of_all _ fun θ => ?_)
    dsimp only
    have h3p : Integrable (fun p : ℝ × ℝ => d3 p.1 θ p.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) Lz))) := by
      rw [Measure.prod_restrict]
      have hc : Continuous (fun p : ℝ × ℝ => d3 p.1 θ p.2) :=
        hd3_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [← integral_prod_symm _ h3p, integral_prod _ h3p]
    exact integral_eq_zero_of_ae (ae_of_all _ fun r => hI3 r θ)
  rw [setIntegral_congr_fun measurableSet_Ioo hadd_z]
  simp_rw [h2_zero, add_zero]
  erw [integral_add (hint_Fr.swap.integral_prod_left) (hint_3.swap.integral_prod_left)]
  dsimp only [Function.comp_def, Prod.swap]
  rw [h3_zero, add_zero]

/-! ## 3. Radial Trace Inequality on `∂D × (0, Lz)` -/

/-- Radial wall trace bound via 1D FTC on `r ↦ r² ‖g(cylPt r θ z)‖²`:
`∫_0^{Lz} ∫_0^{2π} ‖g(1, θ, z)‖² ≤ 2 ‖g‖²_{L²} + 2 ‖g‖_{L²} √(‖∂₀ g‖² + ‖∂₁ g‖²)`. -/
theorem pipe_radial_trace_le {Lz : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hL : 0 < Lz) {g : Space3 → E} (hg : ContDiffOn ℝ ∞ g closedPipe) :
    ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ‖g (cylPt 1 θ z)‖ ^ 2 ≤
      2 * (∫ x in PipeFund Lz, ‖g x‖ ^ 2) +
      2 * Real.sqrt (∫ x in PipeFund Lz, ‖g x‖ ^ 2) *
        Real.sqrt (∫ x in PipeFund Lz, ‖partial3 0 g x‖ ^ 2 + ‖partial3 1 g x‖ ^ 2) := by
  let d0 : Space3 → E := fun x => fderivWithin ℝ g closedPipe x (basis3 0)
  let d1 : Space3 → E := fun x => fderivWithin ℝ g closedPipe x (basis3 1)
  have hd0_c : ContinuousOn d0 closedPipe :=
    ((hg.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hd1_c : ContinuousOn d1 closedPipe :=
    ((hg.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hd0_eq : ∀ x ∈ PipeOpen, partial3 0 g x = d0 x := fun x hx => by
    unfold d0 partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hd1_eq : ∀ x ∈ PipeOpen, partial3 1 g x = d1 x := fun x hx => by
    unfold d1 partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have h1d (z θ : ℝ) : ‖g (cylPt 1 θ z)‖ ^ 2 ≤
      ∫ r in Ioo (0 : ℝ) 1, r * (2 * ‖g (cylPt r θ z)‖ ^ 2 +
        2 * ‖g (cylPt r θ z)‖ * Real.sqrt (‖d0 (cylPt r θ z)‖ ^ 2 + ‖d1 (cylPt r θ z)‖ ^ 2)) := by
    let F : ℝ → ℝ := fun r => r ^ 2 * ‖g (cylPt r θ z)‖ ^ 2
    let F' : ℝ → ℝ := fun r => 2 * r * ‖g (cylPt r θ z)‖ ^ 2 +
      2 * r ^ 2 * inner ℝ (g (cylPt r θ z)) (Real.cos θ • d0 (cylPt r θ z) + Real.sin θ • d1 (cylPt r θ z))
    have hF_cont : ContinuousOn F (Icc 0 1) :=
      (continuousOn_id.pow 2).mul ((hg.continuousOn.comp
        (cylPt_continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
        fun r hr => cylPt_mem_closedPipe hr.1 hr.2).norm.pow 2)
    have hF'_cont : ContinuousOn F' (Icc 0 1) := by
      have hmap : ContinuousOn (fun r => cylPt r θ z) (Icc 0 1) :=
        (cylPt_continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
      have hsub : ∀ r ∈ Icc (0 : ℝ) 1, cylPt r θ z ∈ closedPipe := fun r hr => cylPt_mem_closedPipe hr.1 hr.2
      have hgc := hg.continuousOn.comp hmap hsub
      have h0c := hd0_c.comp hmap hsub
      have h1c := hd1_c.comp hmap hsub
      exact ((continuousOn_const.mul continuousOn_id).mul (hgc.norm.pow 2)).add
        ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
          (hgc.inner ((continuousOn_const.smul h0c).add (continuousOn_const.smul h1c))))
    have hF_deriv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (F' r) r := by
      have hop : cylPt r θ z ∈ PipeOpen := cylPt_mem_pipeOpen hr.1.le hr.2
      have hdiff : DifferentiableAt ℝ g (cylPt r θ z) :=
        ((hg.mono open_sub_closed).differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hop)
      have hgr := hasDerivAt_comp_cylPt_r hdiff
      have hsq : HasDerivAt (fun s => ‖g (cylPt s θ z)‖ ^ 2)
          (2 * inner ℝ (g (cylPt r θ z)) (Real.cos θ • d0 (cylPt r θ z) + Real.sin θ • d1 (cylPt r θ z))) r := by
        have h1 := hgr.inner ℝ hgr
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s =>
          (real_inner_self_eq_norm_sq (x := g (cylPt s θ z))).symm)).congr_deriv ?_
        rw [hd0_eq _ hop, hd1_eq _ hop, real_inner_comm (g (cylPt r θ z))]; ring
      have hr2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      refine (hr2.mul hsq).congr_deriv ?_
      dsimp only [F']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        ((hF'_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self))
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
    have hF1 : F 1 = ‖g (cylPt 1 θ z)‖ ^ 2 := by simp [F]
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF1, hF0, sub_zero] at hftc
    rw [← hftc]
    have hdom_cont : ContinuousOn (fun r : ℝ => r * (2 * ‖g (cylPt r θ z)‖ ^ 2 +
        2 * ‖g (cylPt r θ z)‖ * Real.sqrt (‖d0 (cylPt r θ z)‖ ^ 2 + ‖d1 (cylPt r θ z)‖ ^ 2))) (Icc 0 1) := by
      have hmap : ContinuousOn (fun r => cylPt r θ z) (Icc 0 1) :=
        (cylPt_continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
      have hsub : ∀ r ∈ Icc (0 : ℝ) 1, cylPt r θ z ∈ closedPipe := fun r hr => cylPt_mem_closedPipe hr.1 hr.2
      have hgc := hg.continuousOn.comp hmap hsub
      have h0c := hd0_c.comp hmap hsub
      have h1c := hd1_c.comp hmap hsub
      exact continuousOn_id.mul ((continuousOn_const.mul (hgc.norm.pow 2)).add
        ((continuousOn_const.mul hgc.norm).mul (((h0c.norm.pow 2).add (h1c.norm.pow 2)).sqrt)))
    refine integral_mono_ae ((hF'_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((hdom_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    dsimp only [F']
    have hcs : inner ℝ (g (cylPt r θ z)) (Real.cos θ • d0 (cylPt r θ z) + Real.sin θ • d1 (cylPt r θ z)) ≤
        ‖g (cylPt r θ z)‖ * Real.sqrt (‖d0 (cylPt r θ z)‖ ^ 2 + ‖d1 (cylPt r θ z)‖ ^ 2) := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have htri : ‖Real.cos θ • d0 (cylPt r θ z) + Real.sin θ • d1 (cylPt r θ z)‖ ≤
          |Real.cos θ| * ‖d0 (cylPt r θ z)‖ + |Real.sin θ| * ‖d1 (cylPt r θ z)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine htri.trans (Real.le_sqrt_of_sq_le ?_)
      have hcs2 : (|Real.cos θ| * ‖d0 (cylPt r θ z)‖ + |Real.sin θ| * ‖d1 (cylPt r θ z)‖) ^ 2 ≤
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (‖d0 (cylPt r θ z)‖ ^ 2 + ‖d1 (cylPt r θ z)‖ ^ 2) := by
        have hsq : 0 ≤ (|Real.cos θ| * ‖d1 (cylPt r θ z)‖ - |Real.sin θ| * ‖d0 (cylPt r θ z)‖) ^ 2 := sq_nonneg _
        have hc2 : |Real.cos θ| ^ 2 = Real.cos θ ^ 2 := sq_abs _
        have hs2 : |Real.sin θ| ^ 2 = Real.sin θ ^ 2 := sq_abs _
        nlinarith [hsq, hc2, hs2]
      rwa [Real.cos_sq_add_sin_sq, one_mul] at hcs2
    have hr2 : r ^ 2 ≤ r := by nlinarith [hr.1, hr.2]
    have hnn : 0 ≤ ‖g (cylPt r θ z)‖ * Real.sqrt (‖d0 (cylPt r θ z)‖ ^ 2 + ‖d1 (cylPt r θ z)‖ ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * r ^ 2),
      mul_le_mul_of_nonneg_right hr2 hnn]
  -- Integrate over `θ ∈ (0, 2π)` and `z ∈ (0, Lz)`, then convert back to `PipeFund Lz`
  let rhsFn : Space3 → ℝ := fun x => 2 * ‖g x‖ ^ 2 + 2 * ‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2)
  have hrhs_cont : ContinuousOn rhsFn closedPipe :=
    (continuousOn_const.mul (hg.continuousOn.norm.pow 2)).add
      ((continuousOn_const.mul hg.continuousOn.norm).mul (((hd0_c.norm.pow 2).add (hd1_c.norm.pow 2)).sqrt))
  have hwall_int : Integrable (fun q : ℝ × ℝ => ‖g (cylPt 1 q.1 q.2)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioo (0 : ℝ) Lz))) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun q : ℝ × ℝ => ‖g (cylPt 1 q.1 q.2)‖ ^ 2)
        (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz) :=
      (hg.continuousOn.comp (cylPt_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun q _ => cylPt_mem_closedPipe zero_le_one le_rfl).norm.pow 2
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hrhs_cyl_int : Integrable (fun p : ℝ × ℝ × ℝ => p.1 * rhsFn (cylMap p))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioo (0 : ℝ) Lz)))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 * rhsFn (cylMap p))
        (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)) :=
      continuousOn_fst.mul (hrhs_cont.comp cylPt_continuous.continuousOn fun p hp => cylPt_mem_closedPipe hp.1.1 hp.1.2)
    exact (hc.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hstep1 : ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ‖g (cylPt 1 θ z)‖ ^ 2 ≤
      ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, r * rhsFn (cylPt r θ z) := by
    have h1 := integral_mono_ae hwall_int.swap (hrhs_cyl_int.integral_prod_right).swap
      (ae_of_all _ fun q => h1d q.1 q.2)
    rwa [integral_prod _ hwall_int.swap, integral_prod _ (hrhs_cyl_int.integral_prod_right).swap] at h1
  rw [← pipe_integral_eq_cyl hL hrhs_cont] at hstep1
  refine hstep1.trans ?_
  have hint1 : Integrable (fun x => 2 * ‖g x‖ ^ 2) (pipeMeasure Lz) :=
    continuous_pipe_integrable (continuousOn_const.mul (hg.continuousOn.norm.pow 2))
  have hint2 : Integrable (fun x => 2 * ‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2)) (pipeMeasure Lz) :=
    continuous_pipe_integrable ((continuousOn_const.mul hg.continuousOn.norm).mul
      (((hd0_c.norm.pow 2).add (hd1_c.norm.pow 2)).sqrt))
  change ∫ x, (2 * ‖g x‖ ^ 2 + 2 * ‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2)) ∂pipeMeasure Lz ≤ _
  rw [integral_add hint1 hint2, integral_const_mul]
  have hcs_pipe : ∫ x, 2 * ‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2) ∂pipeMeasure Lz ≤
      2 * Real.sqrt (∫ x in PipeFund Lz, ‖g x‖ ^ 2) *
        Real.sqrt (∫ x in PipeFund Lz, ‖partial3 0 g x‖ ^ 2 + ‖partial3 1 g x‖ ^ 2) := by
    have hmul : (fun x => 2 * ‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2)) =
        fun x => 2 * (‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2)) := by funext x; ring
    rw [hmul, integral_const_mul]
    have hmg : MemLp (fun x => ‖g x‖) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hg.continuousOn.norm.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable ((hg.continuousOn.norm.pow 2).congr fun _ _ => by simp [Real.norm_eq_abs, sq_abs]))
    have hmd : MemLp (fun x => Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2)) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((((hd0_c.norm.pow 2).add (hd1_c.norm.pow 2)).sqrt.mono
          (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (((hd0_c.norm.pow 2).add (hd1_c.norm.pow 2)).congr fun x _ => by
          dsimp only [Pi.add_apply, Pi.pow_apply]
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]))
    have hinner := abs_real_inner_le_norm (hmg.toLp _) (hmd.toLp _)
    have hlhs : inner ℝ (hmg.toLp _) (hmd.toLp _) =
        ∫ x, ‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2) ∂pipeMeasure Lz := by
      rw [L2.inner_def]
      exact integral_congr_ae (by
        filter_upwards [hmg.coeFn_toLp, hmd.coeFn_toLp] with x a b
        rw [a, b, Real.inner_apply, mul_comm])
    have hn1 : ‖hmg.toLp _‖ = Real.sqrt (∫ x in PipeFund Lz, ‖g x‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      exact integral_congr_ae (hmg.coeFn_toLp.mono fun x hx => by
        change inner ℝ ((hmg.toLp _) x) ((hmg.toLp _) x) = ‖g x‖ ^ 2
        rw [hx, Real.inner_apply, sq])
    have hn2 : ‖hmd.toLp _‖ = Real.sqrt (∫ x in PipeFund Lz, ‖partial3 0 g x‖ ^ 2 + ‖partial3 1 g x‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hmd.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x hx hmem
      rw [hx, Real.inner_apply, ← sq, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), hd0_eq x hmem.1, hd1_eq x hmem.1]
    rw [hlhs, hn1, hn2] at hinner
    have hle := (le_abs_self _).trans hinner
    linarith [mul_le_mul_of_nonneg_left hle zero_le_two]
  have hsplit_int : ∫ x in PipeFund Lz, rhsFn x =
      2 * (∫ x in PipeFund Lz, ‖g x‖ ^ 2) +
      ∫ x, 2 * ‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2) ∂pipeMeasure Lz := by
    change ∫ x, (2 * ‖g x‖ ^ 2 + 2 * ‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2)) ∂pipeMeasure Lz = _
    rw [integral_add hint1 hint2, integral_const_mul]
    rfl
  change 2 * (∫ x in PipeFund Lz, ‖g x‖ ^ 2) +
      ∫ x, 2 * ‖g x‖ * Real.sqrt (‖d0 x‖ ^ 2 + ‖d1 x‖ ^ 2) ∂pipeMeasure Lz ≤ _
  linarith [hcs_pipe]

/-! ## 4. Axial 1D FTC Poincaré Inequality for Mean-Zero Scalars -/

/-- 1D Poincaré inequality on `(0, Lz)` for a continuous differentiable function with zero mean:
`∫_0^{Lz} f(z)² dz ≤ Lz² ∫_0^{Lz} f'(z)² dz`. -/
lemma interval_poincare_zero_mean {Lz : ℝ} (hL : 0 < Lz) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 Lz)) (hf' : ContinuousOn f' (Icc 0 Lz))
    (hder : ∀ z ∈ Ioo (0 : ℝ) Lz, HasDerivAt f (f' z) z)
    (hzero : ∫ z in Ioo (0 : ℝ) Lz, f z = 0) :
    ∫ z in Ioo (0 : ℝ) Lz, f z ^ 2 ≤ Lz ^ 2 * ∫ z in Ioo (0 : ℝ) Lz, f' z ^ 2 := by
  have hex0 : ∃ z0 ∈ Icc (0 : ℝ) Lz, f z0 = 0 := by
    by_contra hne; push Not at hne
    have hpos_or_neg : (∀ z ∈ Icc (0 : ℝ) Lz, 0 < f z) ∨ (∀ z ∈ Icc (0 : ℝ) Lz, f z < 0) := by
      rcases lt_or_gt_of_ne (hne 0 ⟨le_rfl, hL.le⟩) with hneg | hpos
      · right; intro z hz
        rcases lt_or_gt_of_ne (hne z hz) with h | h
        · exact h
        · exfalso
          have := intermediate_value_Icc hz.1 (hf.mono (Icc_subset_Icc le_rfl hz.2))
          obtain ⟨c, hc, hfc⟩ := this ⟨hneg.le, h.le⟩
          exact hne c ⟨hc.1, hc.2.trans hz.2⟩ hfc
      · left; intro z hz
        rcases lt_or_gt_of_ne (hne z hz) with h | h
        · exfalso
          have := intermediate_value_Icc' hz.1 (hf.mono (Icc_subset_Icc le_rfl hz.2))
          obtain ⟨c, hc, hfc⟩ := this ⟨h.le, hpos.le⟩
          exact hne c ⟨hc.1, hc.2.trans hz.2⟩ hfc
        · exact h
    have hf_int : IntegrableOn f (Ioo 0 Lz) := (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rcases hpos_or_neg with hpos | hneg
    · obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hL.le⟩ hf
      have hcpos : 0 < f c := hpos c hc
      have hge : Lz * f c ≤ ∫ z in Ioo (0 : ℝ) Lz, f z := by
        have h1 := integral_mono_ae (integrableOn_const (C := f c) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) hf_int
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using hmin (Ioo_subset_Icc_self hz))
        simpa [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le] using h1
      linarith [mul_pos hL hcpos]
    · obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL.le⟩ hf
      have hcneg : f c < 0 := hneg c hc
      have hle : ∫ z in Ioo (0 : ℝ) Lz, f z ≤ Lz * f c := by
        have h1 := integral_mono_ae hf_int (integrableOn_const (C := f c) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using hmax (Ioo_subset_Icc_self hz))
        simpa [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le] using h1
      linarith [mul_neg_of_pos_of_neg hL hcneg]
  obtain ⟨z0, hz0, hfz0⟩ := hex0
  have hpt (z : ℝ) (hz : z ∈ Icc (0 : ℝ) Lz) : f z ^ 2 ≤ Lz * ∫ s in Ioo (0 : ℝ) Lz, f' s ^ 2 := by
    have hftc : |f z| ≤ ∫ s in Ioo (0 : ℝ) Lz, |f' s| := by
      rcases le_total z0 z with hle | hle
      · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
          (hf.mono (Icc_subset_Icc hz0.1 hz.2))
          (fun s hs => hder s ⟨hz0.1.trans_lt hs.1, hs.2.trans_le hz.2⟩)
          ((hf'.mono (Icc_subset_Icc hz0.1 hz.2)).intervalIntegrable_of_Icc hle)
        rw [hfz0, sub_zero, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at h1
        rw [← h1]
        refine (abs_integral_le_integral_abs).trans ?_
        exact setIntegral_mono_set ((hf'.abs.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
          (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall (Ioo_subset_Ioo hz0.1 hz.2))
      · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
          (hf.mono (Icc_subset_Icc hz.1 hz0.2))
          (fun s hs => hder s ⟨hz.1.trans_lt hs.1, hs.2.trans_le hz0.2⟩)
          ((hf'.mono (Icc_subset_Icc hz.1 hz0.2)).intervalIntegrable_of_Icc hle)
        rw [hfz0, zero_sub, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at h1
        have heq : |f z| = |∫ s in Ioo z z0, f' s| := by rw [← abs_neg, ← h1]
        rw [heq]
        refine (abs_integral_le_integral_abs).trans ?_
        exact setIntegral_mono_set ((hf'.abs.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
          (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall (Ioo_subset_Ioo hz.1 hz0.2))
    have hcs : (∫ s in Ioo (0 : ℝ) Lz, |f' s|) ^ 2 ≤ Lz * ∫ s in Ioo (0 : ℝ) Lz, f' s ^ 2 := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Lz)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hm1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) Lz)) := memLp_const (1 : ℝ)
      have hm2 : MemLp (fun s => |f' s|) 2 (volume.restrict (Ioo (0 : ℝ) Lz)) :=
        (memLp_two_iff_integrable_sq_norm
          ((hf'.abs.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
          (((hf'.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self |>.congr
            (ae_of_all _ fun s => by simp [Real.norm_eq_abs, sq_abs]))
      have hinner := abs_real_inner_le_norm (hm1.toLp _) (hm2.toLp _)
      have hl : inner ℝ (hm1.toLp _) (hm2.toLp _) = ∫ s in Ioo (0 : ℝ) Lz, |f' s| := by
        rw [L2.inner_def]
        exact integral_congr_ae (by
          filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp] with s a b
          change inner ℝ ((hm1.toLp _) s) ((hm2.toLp _) s) = |f' s|
          rw [a, b, Real.inner_apply, one_mul])
      have hsq1 : ‖hm1.toLp _‖ ^ 2 = Lz := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine (integral_congr_ae (hm1.coeFn_toLp.mono fun s hs => by
          change inner ℝ ((hm1.toLp _) s) ((hm1.toLp _) s) = (1 : ℝ)
          rw [hs, Real.inner_apply, mul_one])).trans ?_
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le]
      have hsq2 : ‖hm2.toLp _‖ ^ 2 = ∫ s in Ioo (0 : ℝ) Lz, f' s ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (hm2.coeFn_toLp.mono fun s hs => by
          change inner ℝ ((hm2.toLp _) s) ((hm2.toLp _) s) = f' s ^ 2
          rw [hs, Real.inner_apply, ← sq, sq_abs])
      rw [hl] at hinner
      have hsq := pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) ((le_abs_self _).trans hinner) 2
      rwa [mul_pow, hsq1, hsq2] at hsq
    calc f z ^ 2 = |f z| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s in Ioo (0 : ℝ) Lz, |f' s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hftc 2
      _ ≤ Lz * ∫ s in Ioo (0 : ℝ) Lz, f' s ^ 2 := hcs
  have h1 := integral_mono_ae ((hf.pow 2).integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
    (integrableOn_const (C := Lz * ∫ s in Ioo (0 : ℝ) Lz, f' s ^ 2) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using hpt z (Ioo_subset_Icc_self hz))
  simpa [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le, sq, mul_assoc] using h1

/-- 3D axial Poincaré inequality for smooth scalars on `closedPipe` with zero axial mean:
`normL2Pipe Lz p ≤ Lz * normL2Pipe Lz (partial3 2 p) ≤ Lz * normL2Pipe Lz (grad3R p)`. -/
lemma pipe_axial_poincare_scalar {Lz : ℝ} (hL : 0 < Lz) {p : Space3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p closedPipe)
    (hzero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p (mkSpace3 (x 0) (x 1) z) = 0) :
    ∫ x in PipeFund Lz, p x ^ 2 ≤ Lz ^ 2 * ∫ x in PipeFund Lz, ‖grad3R p x‖ ^ 2 := by
  let D : Set Horizontal := {xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 < 1}
  let d2 : Space3 → ℝ := fun x => fderivWithin ℝ p closedPipe x (basis3 2)
  have hd2_c : ContinuousOn d2 closedPipe :=
    ((hp.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hd2_eq : ∀ x ∈ PipeOpen, partial3 2 p x = d2 x := fun x hx => by
    unfold d2 partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hconv (f : Space3 → ℝ) (hf : ContinuousOn f closedPipe) :
      ∫ x in PipeFund Lz, f x = ∫ xh in D, ∫ z in Ioo (0 : ℝ) Lz, f (assemble (xh, z)) := by
    have hpre : assemble ⁻¹' PipeFund Lz = D ×ˢ Ioo 0 Lz := by
      ext ⟨xh, z⟩; simp [PipeFund, D, assemble_point, mkSpace3]
    have hmp : MeasurePreserving assemble (volume.restrict (D ×ˢ Ioo 0 Lz)) (volume.restrict (PipeFund Lz)) := by
      rw [← hpre]; exact assemble_preserving.restrict_preimage_emb assemble.measurableEmbedding (PipeFund Lz)
    rw [← hmp.integral_comp' (g := f)]
    have ha_c : Continuous assemble := by
      have he : (assemble : Horizontal × ℝ → Space3) = fun q => mkSpace3 (q.1 0) (q.1 1) q.2 :=
        funext fun q => assemble_point q.1 q.2
      rw [he]
      apply Continuous.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
      rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
    have hK_c : IsCompact ({xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 ≤ 1} ×ˢ Icc (0 : ℝ) Lz) := by
      refine IsCompact.prod ?_ isCompact_Icc
      refine (isCompact_closedBall (0 : Horizontal) 1).of_isClosed_subset
        (isClosed_le (by fun_prop : Continuous fun xh : Horizontal => xh 0 ^ 2 + xh 1 ^ 2) continuous_const) ?_
      intro xh hxh
      change xh 0 ^ 2 + xh 1 ^ 2 ≤ 1 at hxh
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i
      · change ‖xh 0‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]; have : xh 0 ^ 2 ≤ 1 := by linarith [hxh, sq_nonneg (xh 1)]
        exact ⟨by nlinarith, by nlinarith⟩
      · change ‖xh 1‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]; have : xh 1 ^ 2 ≤ 1 := by linarith [hxh, sq_nonneg (xh 0)]
        exact ⟨by nlinarith, by nlinarith⟩
    have hint : Integrable (fun q : Horizontal × ℝ => f (assemble q)) ((volume.restrict D).prod (volume.restrict (Ioo 0 Lz))) := by
      rw [Measure.prod_restrict]
      exact ((hf.comp ha_c.continuousOn fun ⟨xh, z⟩ hq => by
        change (assemble (xh, z)) 0 ^ 2 + (assemble (xh, z)) 1 ^ 2 ≤ 1
        simpa [assemble_point, mkSpace3] using hq.1).integrableOn_compact hK_c).mono_set
        (Set.prod_mono (fun xh (hxh : xh 0 ^ 2 + xh 1 ^ 2 < 1) => le_of_lt hxh) Ioo_subset_Icc_self)
    have hpr : volume.restrict (D ×ˢ Ioo 0 Lz) = (volume.restrict D).prod (volume.restrict (Ioo 0 Lz)) := by
      rw [Measure.prod_restrict]; rfl
    change ∫ q, f (assemble q) ∂volume.restrict (D ×ˢ Ioo 0 Lz) = _
    rw [hpr]
    exact integral_prod _ hint
  have hstep1 : ∫ x in PipeFund Lz, p x ^ 2 ≤ Lz ^ 2 * ∫ x in PipeFund Lz, d2 x ^ 2 := by
    rw [hconv (fun x => p x ^ 2) (hp.continuousOn.pow 2), hconv (fun x => d2 x ^ 2) (hd2_c.pow 2), ← integral_const_mul]
    have hD_meas : MeasurableSet D :=
      (isOpen_lt (by fun_prop : Continuous fun xh : Horizontal => xh 0 ^ 2 + xh 1 ^ 2) continuous_const).measurableSet
    have ha_c : Continuous assemble := by
      have he : (assemble : Horizontal × ℝ → Space3) = fun q => mkSpace3 (q.1 0) (q.1 1) q.2 :=
        funext fun q => assemble_point q.1 q.2
      rw [he]
      apply Continuous.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
      rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
    have hint_D (f : Space3 → ℝ) (hf : ContinuousOn f closedPipe) :
        IntegrableOn (fun xh => ∫ z in Ioo (0 : ℝ) Lz, f (assemble (xh, z))) D := by
      have hK_c : IsCompact ({xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 ≤ 1} ×ˢ Icc (0 : ℝ) Lz) := by
        refine IsCompact.prod ?_ isCompact_Icc
        refine (isCompact_closedBall (0 : Horizontal) 1).of_isClosed_subset
          (isClosed_le (by fun_prop : Continuous fun xh : Horizontal => xh 0 ^ 2 + xh 1 ^ 2) continuous_const) ?_
        intro xh hxh
        change xh 0 ^ 2 + xh 1 ^ 2 ≤ 1 at hxh
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i
        · change ‖xh 0‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]; have : xh 0 ^ 2 ≤ 1 := by linarith [hxh, sq_nonneg (xh 1)]
          exact ⟨by nlinarith, by nlinarith⟩
        · change ‖xh 1‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]; have : xh 1 ^ 2 ≤ 1 := by linarith [hxh, sq_nonneg (xh 0)]
          exact ⟨by nlinarith, by nlinarith⟩
      have hi : Integrable (fun q : Horizontal × ℝ => f (assemble q)) ((volume.restrict D).prod (volume.restrict (Ioo 0 Lz))) := by
        rw [Measure.prod_restrict]
        exact ((hf.comp ha_c.continuousOn fun ⟨xh, z⟩ hq => by
          change (assemble (xh, z)) 0 ^ 2 + (assemble (xh, z)) 1 ^ 2 ≤ 1
          simpa [assemble_point, mkSpace3] using hq.1).integrableOn_compact hK_c).mono_set
          (Set.prod_mono (fun xh (hxh : xh 0 ^ 2 + xh 1 ^ 2 < 1) => le_of_lt hxh) Ioo_subset_Icc_self)
      exact hi.integral_prod_left
    refine integral_mono_ae (hint_D _ (hp.continuousOn.pow 2)) ((hint_D _ (hd2_c.pow 2)).const_mul (Lz ^ 2)) ?_
    filter_upwards [ae_restrict_mem hD_meas] with xh hxh
    change xh 0 ^ 2 + xh 1 ^ 2 < 1 at hxh
    have hop (z : ℝ) : assemble (xh, z) ∈ PipeOpen := by
      simpa [PipeOpen, assemble_point, mkSpace3] using hxh
    have hline_c : Continuous (fun z => assemble (xh, z)) :=
      ha_c.comp (continuous_const.prodMk continuous_id)
    refine interval_poincare_zero_mean hL
      (hp.continuousOn.comp hline_c.continuousOn fun z _ => open_sub_closed (hop z))
      (hd2_c.comp hline_c.continuousOn fun z _ => open_sub_closed (hop z))
      (fun z _ => ?_) ?_
    · have hdiff : DifferentiableAt ℝ p (assemble (xh, z)) :=
        ((hp.mono open_sub_closed).differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds (hop z))
      have he : (fun s => assemble (xh, s)) = fun s => mkSpace3 (xh 0) (xh 1) 0 + s • basis3 2 := by
        funext s; ext i; fin_cases i <;> simp [assemble_point, mkSpace3, basis3]
      have hs : HasDerivAt (fun s => assemble (xh, s)) (basis3 2) z := by
        rw [he]; simpa using ((hasDerivAt_id z).smul_const (basis3 2)).const_add (mkSpace3 (xh 0) (xh 1) 0)
      have hc := hdiff.hasFDerivAt.comp_hasDerivAt z hs
      rwa [show fderiv ℝ p (assemble (xh, z)) (basis3 2) = d2 (assemble (xh, z)) from hd2_eq _ (hop z)] at hc
    · have hpt : mkSpace3 (xh 0) (xh 1) 0 ∈ PipeOpen := by
        simpa [PipeOpen, mkSpace3] using hxh
      simpa [assemble_point, mkSpace3] using hzero (mkSpace3 (xh 0) (xh 1) 0) hpt
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg Lz))
  have hg_int : Integrable (fun x => ‖grad3R p x‖ ^ 2) (pipeMeasure Lz) := by
    let gp : Space3 → Space3 := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
      fderivWithin ℝ p closedPipe x (basis3 i)
    have hgp_c : ContinuousOn gp closedPipe := by
      have hc (i : Fin 3) : ContinuousOn (fun x => fderivWithin ℝ p closedPipe x (basis3 i)) closedPipe :=
        ((hp.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have he : gp = fun x => ∑ i : Fin 3, fderivWithin ℝ p closedPipe x (basis3 i) • basis3 i := by
        funext x; ext j; fin_cases j <;> simp [gp, basis3, Fin.sum_univ_three]
      rw [he]
      exact continuousOn_finsetSum _ fun i _ => (hc i).smul continuousOn_const
    refine (continuous_pipe_integrable (hgp_c.norm.pow 2)).congr ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hgx : gp x = grad3R p x := by
      ext i
      change fderivWithin ℝ p closedPipe x (basis3 i) = partial3 i p x
      unfold partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
    dsimp only [Pi.pow_apply]; rw [hgx]
  refine integral_mono_ae (continuous_pipe_integrable (hd2_c.pow 2)) hg_int ?_
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  rw [← hd2_eq x hx.1]
  have h1 : |partial3 2 p x| ≤ ‖grad3R p x‖ := by
    simpa [grad3R, Real.norm_eq_abs] using PiLp.norm_apply_le (grad3R p x) 2
  calc partial3 2 p x ^ 2 = |partial3 2 p x| ^ 2 := (sq_abs _).symm
    _ ≤ ‖grad3R p x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2

/-! ## 5. Neumann Green Identity, Vector-Gradient IBP, and 3D Bochner Identity -/

/-- Scalar Neumann Green identity: for smooth periodic `p` and smooth Neumann `φ`,
`∫ p Δ φ = -∫ ⟨∇ p, ∇ φ⟩`. -/
theorem pipe_neumann_green {Lz : ℝ} (hL : 0 < Lz) {p φ : Space3 → ℝ}
    (hp : ContDiff ℝ ∞ p) (hp_per : IsAxialPeriodic Lz p) (hφ : IsSmoothNeumannPipe Lz φ) :
    ∫ x in PipeFund Lz, p x * lap3RScalar φ x =
      -(∫ x in PipeFund Lz, inner ℝ (grad3R p x) (grad3R φ x)) := by
  let F : Space3 → Space3 := fun x => p x • grad3R φ x
  have hgradφ_sm : ContDiff ℝ ∞ (grad3R φ) := by
    have he : grad3R φ = fun x => ∑ i : Fin 3, partial3 i φ x • basis3 i := by
      funext x; ext j; fin_cases j <;> simp [grad3R, basis3, Fin.sum_univ_three]
    rw [he]
    refine ContDiff.sum fun i _ => ?_
    exact (((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).smul contDiff_const
  have hF_sm : ContDiff ℝ ∞ F := hp.smul hgradφ_sm
  have hF_per : IsAxialPeriodic Lz F := fun x => by
    dsimp only [F]; rw [hp_per x]
    congr 1; ext i
    change partial3 i φ (shiftZ Lz x) = partial3 i φ x
    unfold partial3
    have hev : (fun y => φ (y + mkSpace3 0 0 Lz)) = φ := by
      funext y
      have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh]; exact hφ.2.1 y
    have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    have hfd := congrArg (fun f => fderiv ℝ f x) hev
    rw [fderiv_comp_add_right, hsh] at hfd
    exact congrArg (fun L => L (basis3 i)) hfd
  have hdiv : ∀ x : Space3, div3R F x = p x * lap3RScalar φ x + inner ℝ (grad3R p x) (grad3R φ x) := fun x => by
    unfold div3R lap3RScalar
    have hterm (i : Fin 3) : partial3 i (fun y => F y i) x =
        partial3 i p x * partial3 i φ x + p x * partial3 i (partial3 i φ) x := by
      have he : (fun y => F y i) = fun y => p y * partial3 i φ y := by
        funext y; simp [F, grad3R]
      rw [he]
      change fderiv ℝ (fun y => p y * partial3 i φ y) x (basis3 i) = _
      have hdp : DifferentiableAt ℝ p x := hp.differentiable (by simp) x
      have hdφ : DifferentiableAt ℝ (partial3 i φ) x :=
        ((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
      rw [fderiv_fun_mul hdp hdφ]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, partial3]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [add_comm]; congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [grad3R, mul_comm]
  have hdt := pipe_div_theorem hL hF_sm hF_per
  have hbd_zero : ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
      (Real.cos θ * F (cylPt 1 θ z) 0 + Real.sin θ * F (cylPt 1 θ z) 1) = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => integral_eq_zero_of_ae (ae_of_all _ fun θ => ?_))
    dsimp only
    have hbn := hφ.2.2.1 θ z
    have h0 : F (cylPt 1 θ z) 0 = p (cylPt 1 θ z) * partial3 0 φ (cylPt 1 θ z) := by simp [F, grad3R]
    have h1 : F (cylPt 1 θ z) 1 = p (cylPt 1 θ z) * partial3 1 φ (cylPt 1 θ z) := by simp [F, grad3R]
    rw [h0, h1]
    calc Real.cos θ * (p (cylPt 1 θ z) * partial3 0 φ (cylPt 1 θ z)) +
          Real.sin θ * (p (cylPt 1 θ z) * partial3 1 φ (cylPt 1 θ z))
        = p (cylPt 1 θ z) * (Real.cos θ * partial3 0 φ (cylPt 1 θ z) +
            Real.sin θ * partial3 1 φ (cylPt 1 θ z)) := by ring
      _ = 0 := by rw [hbn, mul_zero]
  rw [hbd_zero] at hdt
  have h1 : Integrable (fun x => p x * lap3RScalar φ x) (pipeMeasure Lz) := by
    have hlap_c : Continuous (lap3RScalar φ) := by
      unfold lap3RScalar
      refine continuous_finsetSum _ fun i _ => ?_
      have hpi : ContDiff ℝ ∞ (partial3 i φ) := (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact ((hpi.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact continuous_pipe_integrable (hp.continuous.mul hlap_c).continuousOn
  have h2 : Integrable (fun x => inner ℝ (grad3R p x) (grad3R φ x)) (pipeMeasure Lz) := by
    have hgp_c : Continuous (grad3R p) := by
      have he : grad3R p = fun x => ∑ i : Fin 3, partial3 i p x • basis3 i := by
        funext x; ext j; fin_cases j <;> simp [grad3R, basis3, Fin.sum_univ_three]
      rw [he]
      exact continuous_finsetSum _ fun i _ =>
        (((hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).smul continuous_const
    exact continuous_pipe_integrable (hgp_c.inner hgradφ_sm.continuous).continuousOn
  simp_rw [hdiv] at hdt
  change ∫ x, (p x * lap3RScalar φ x + inner ℝ (grad3R p x) (grad3R φ x)) ∂pipeMeasure Lz = 0 at hdt
  rw [integral_add h1 h2] at hdt
  have hdt' : (∫ x in PipeFund Lz, p x * lap3RScalar φ x) +
      (∫ x in PipeFund Lz, inner ℝ (grad3R p x) (grad3R φ x)) = 0 := hdt
  linarith [hdt']

set_option maxHeartbeats 600000 in
/-- Vector-gradient integration by parts with explicit radial boundary term on `∂D × (0, Lz)`:
for `w : Space3 → Space3` smooth periodic on `closedPipe` (here we take `ContDiff ℝ ∞` or smooth on `PipeFund`?
Wait: for `w` only `ContDiffOn ℝ ∞ w closedPipe`, we prove it directly via polar 1D FTC!). -/
theorem pipe_lap_grad_ibp {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3} {φ : Space3 → ℝ}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hw_per : IsAxialPeriodic Lz w)
    (hφ : ContDiff ℝ ∞ φ) (hφ_per : IsAxialPeriodic Lz φ) :
    -(∫ x in PipeFund Lz, inner ℝ (lap3R w x) (grad3R φ x)) =
      (∫ x in PipeFund Lz, ∑ i : Fin 3, ∑ j : Fin 3,
        partial3 i (fun y => w y j) x * partial3 i (partial3 j φ) x) -
      ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        ∑ j : Fin 3, (Real.cos θ * fderivWithin ℝ (fun y => w y j) closedPipe (cylPt 1 θ z) (basis3 0) +
          Real.sin θ * fderivWithin ℝ (fun y => w y j) closedPipe (cylPt 1 θ z) (basis3 1)) *
          partial3 j φ (cylPt 1 θ z) := by
  -- Use polar 1D FTC directly on `F_i(x) = ∑ j, ∂_i w_j(x) * ∂_j φ(x)` with closedPipe derivatives!
  let dw (i j : Fin 3) (x : Space3) : ℝ := fderivWithin ℝ (fun y => w y j) closedPipe x (basis3 i)
  let d2w (i j : Fin 3) (x : Space3) : ℝ := fderivWithin ℝ (dw i j) closedPipe x (basis3 i)
  have hwi_sm (j : Fin 3) : ContDiffOn ℝ ∞ (fun y => w y j) closedPipe :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
  have hdw_sm (i j : Fin 3) : ContDiffOn ℝ ∞ (dw i j) closedPipe :=
    ((hwi_sm j).fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd2w_sm (i j : Fin 3) : ContDiffOn ℝ ∞ (d2w i j) closedPipe :=
    ((hdw_sm i j).fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hdw_eq (i j : Fin 3) : ∀ x ∈ PipeOpen, partial3 i (fun y => w y j) x = dw i j x := fun x hx => by
    unfold dw partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hd2w_eq (i j : Fin 3) : ∀ x ∈ PipeOpen,
      partial3 i (partial3 i (fun y => w y j)) x = d2w i j x := fun x hx => by
    have hev : partial3 i (fun y => w y j) =ᶠ[𝓝 x] dw i j := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hdw_eq i j y hy
    change fderiv ℝ (partial3 i (fun y => w y j)) x (basis3 i) = fderivWithin ℝ (dw i j) closedPipe x (basis3 i)
    rw [hev.fderiv_eq (𝕜 := ℝ),
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  let F : Space3 → Space3 := fun x =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => ∑ j : Fin 3, dw i j x * partial3 j φ x
  have hF_c (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => F x i) closedPipe := by
    have he : (fun x => F x i) = fun x => ∑ j : Fin 3, dw i j x * partial3 j φ x := by
      funext x; simp [F]
    rw [he]
    refine ContDiffOn.sum fun j _ => (hdw_sm i j).mul ?_
    exact ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffOn
  have hF_per (i : Fin 3) (x : Space3) (hx : x ∈ PipeOpen) : F (shiftZ Lz x) i = F x i := by
    simp only [F, WithLp.equiv_symm_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hx' : shiftZ Lz x ∈ PipeOpen := hx
    have hdw_p : dw i j (shiftZ Lz x) = dw i j x := by
      rw [← hdw_eq i j _ hx', ← hdw_eq i j _ hx]; unfold partial3
      have hev : (fun y => w (y + mkSpace3 0 0 Lz) j) =ᶠ[𝓝 x] (fun y => w y j) := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y _
        have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
        rw [hsh, hw_per y]
      have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      have hfd := hev.fderiv_eq (𝕜 := ℝ); rw [fderiv_comp_add_right (f := fun y => w y j), hsh] at hfd
      exact congrArg (fun L => L (basis3 i)) hfd
    have hφ_p : partial3 j φ (shiftZ Lz x) = partial3 j φ x := by
      unfold partial3
      have hev : (fun y => φ (y + mkSpace3 0 0 Lz)) = φ := by
        funext y; have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
        rw [hsh, hφ_per y]
      have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      have hfd := congrArg (fun f => fderiv ℝ f x) hev; rw [fderiv_comp_add_right, hsh] at hfd
      exact congrArg (fun L => L (basis3 j)) hfd
    rw [hdw_p, hφ_p]
  -- Define continuous closed-pipe divergence `D(x) = ∑ i, ∑ j, (d2w i j x * ∂_j φ x + dw i j x * ∂_i ∂_j φ x)`
  let D : Space3 → ℝ := fun x =>
    ∑ i : Fin 3, ∑ j : Fin 3, (d2w i j x * partial3 j φ x + dw i j x * partial3 i (partial3 j φ) x)
  have hD_c : ContinuousOn D closedPipe := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    have h1 : ContinuousOn (partial3 j φ) closedPipe :=
      ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := basis3 j))).continuous.continuousOn
    have h2 : ContinuousOn (partial3 i (partial3 j φ)) closedPipe :=
      ((((hφ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := basis3 j))).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := basis3 i))).continuous.continuousOn
    exact ((hd2w_sm i j).continuousOn.mul h1).add ((hdw_sm i j).continuousOn.mul h2)
  -- Show `∫ x in PipeFund Lz, D x = boundary integral` via polar 1D FTC
  let Fr : ℝ → ℝ → ℝ → ℝ := fun r θ z => Real.cos θ * F (cylPt r θ z) 0 + Real.sin θ * F (cylPt r θ z) 1
  let Fth : ℝ → ℝ → ℝ → ℝ := fun r θ z => -Real.sin θ * F (cylPt r θ z) 0 + Real.cos θ * F (cylPt r θ z) 1
  let pF (i k : Fin 3) (x : Space3) : ℝ := fderivWithin ℝ (fun y => F y k) closedPipe x (basis3 i)
  have hpF_c (i k : Fin 3) : ContinuousOn (pF i k) closedPipe :=
    (((hF_c k).fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hpF_eq (i k : Fin 3) : ∀ x ∈ PipeOpen, partial3 i (fun y => F y k) x = pF i k x := fun x hx => by
    unfold pF partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hD_eq : ∀ x ∈ PipeOpen, D x = pF 0 0 x + pF 1 1 x + pF 2 2 x := fun x hx => by
    have hterm (i : Fin 3) : pF i i x =
        ∑ j : Fin 3, (d2w i j x * partial3 j φ x + dw i j x * partial3 i (partial3 j φ) x) := by
      rw [← hpF_eq i i x hx]
      have he : (fun y => F y i) = fun y => ∑ j : Fin 3, dw i j y * partial3 j φ y := by
        funext y; simp [F]
      rw [he]
      change fderiv ℝ (fun y => ∑ j : Fin 3, dw i j y * partial3 j φ y) x (basis3 i) = _
      have hd1 (j : Fin 3) : DifferentiableAt ℝ (dw i j) x :=
        (((hdw_sm i j).mono open_sub_closed).differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hx)
      have hd2 (j : Fin 3) : DifferentiableAt ℝ (partial3 j φ) x :=
        ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := basis3 j))).differentiable (by simp) x
      rw [fderiv_fun_sum (A := fun j y => dw i j y * partial3 j φ y) fun j _ => (hd1 j).fun_mul (hd2 j)]
      simp only [ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_fun_mul (hd1 j) (hd2 j)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hd2_i : fderiv ℝ (dw i j) x (basis3 i) = d2w i j x := by
        unfold d2w; rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      rw [hd2_i]; unfold partial3; ring
    dsimp only [D]; rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
  let d1 : ℝ → ℝ → ℝ → ℝ := fun r θ z =>
    Fr r θ z + r * (Real.cos θ * (Real.cos θ * pF 0 0 (cylPt r θ z) + Real.sin θ * pF 1 0 (cylPt r θ z)) +
      Real.sin θ * (Real.cos θ * pF 0 1 (cylPt r θ z) + Real.sin θ * pF 1 1 (cylPt r θ z)))
  let d2 : ℝ → ℝ → ℝ → ℝ := fun r θ z =>
    -Fr r θ z + r * (-Real.sin θ * (-Real.sin θ * pF 0 0 (cylPt r θ z) + Real.cos θ * pF 1 0 (cylPt r θ z)) +
      Real.cos θ * (-Real.sin θ * pF 0 1 (cylPt r θ z) + Real.cos θ * pF 1 1 (cylPt r θ z)))
  let d3 : ℝ → ℝ → ℝ → ℝ := fun r θ z => r * pF 2 2 (cylPt r θ z)
  have hsplit (r θ z : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
      r * D (cylPt r θ z) = d1 r θ z + d2 r θ z + d3 r θ z := by
    rw [hD_eq _ (cylPt_mem_pipeOpen hr0 hr1)]
    dsimp only [d1, d2, d3, Fr]
    set a00 := pF 0 0 (cylPt r θ z)
    set a10 := pF 1 0 (cylPt r θ z)
    set a01 := pF 0 1 (cylPt r θ z)
    set a11 := pF 1 1 (cylPt r θ z)
    set a22 := pF 2 2 (cylPt r θ z)
    have hcs := Real.cos_sq_add_sin_sq θ
    calc r * (a00 + a11 + a22)
        = r * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * a00 + (Real.cos θ ^ 2 + Real.sin θ ^ 2) * a11 + a22) := by
          rw [hcs, one_mul, one_mul]
      _ = _ := by ring
  have hd_cont (f : ℝ × ℝ × ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz))) :
      Integrable f ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioo (0 : ℝ) Lz)))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hcomp_c {g : Space3 → ℝ} (hg : ContinuousOn g closedPipe) :
      ContinuousOn (fun p : ℝ × ℝ × ℝ => g (cylMap p))
        (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)) :=
    hg.comp cylPt_continuous.continuousOn fun p hp => cylPt_mem_closedPipe hp.1.1 hp.1.2
  have hFr_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => Fr p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)) :=
    ((Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).continuousOn.mul (hcomp_c (hF_c 0).continuousOn)).add
      ((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn.mul (hcomp_c (hF_c 1).continuousOn))
  have hd1_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => d1 p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)) := by
    let B : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)
    have hcos : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.cos p.2.1) B :=
      (Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).continuousOn
    have hsin : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.sin p.2.1) B :=
      (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn
    exact hFr_c.add (continuousOn_fst.mul
      ((hcos.mul ((hcos.mul (hcomp_c (hpF_c 0 0))).add (hsin.mul (hcomp_c (hpF_c 1 0))))).add
       (hsin.mul ((hcos.mul (hcomp_c (hpF_c 0 1))).add (hsin.mul (hcomp_c (hpF_c 1 1)))))))
  have hd2_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => d2 p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)) := by
    let B : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)
    have hcos : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.cos p.2.1) B :=
      (Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).continuousOn
    have hsin : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.sin p.2.1) B :=
      (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn
    exact hFr_c.neg.add (continuousOn_fst.mul
      ((hsin.neg.mul ((hsin.neg.mul (hcomp_c (hpF_c 0 0))).add (hcos.mul (hcomp_c (hpF_c 1 0))))).add
       (hcos.mul ((hsin.neg.mul (hcomp_c (hpF_c 0 1))).add (hcos.mul (hcomp_c (hpF_c 1 1)))))))
  have hd3_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => d3 p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)) :=
    continuousOn_fst.mul (hcomp_c (hpF_c 2 2))
  have hI1 (z : ℝ) (hz : z ∈ Icc (0 : ℝ) Lz) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
      ∫ r in Ioo (0 : ℝ) 1, d1 r θ z = Fr 1 θ z := by
    have hcont_r : ContinuousOn (fun r => r * Fr r θ z) (Icc 0 1) :=
      continuousOn_id.mul (hFr_c.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
        fun r hr => ⟨hr, hθ, hz⟩)
    have hder (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun s => s * Fr s θ z) (d1 r θ z) r := by
      have hop := cylPt_mem_pipeOpen hr.1.le hr.2 (θ := θ) (z := z)
      have h0 := hasDerivAt_comp_cylPt_r (r := r) (θ := θ) (z := z)
        ((((hF_c 0).mono open_sub_closed).differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hop))
      have h1 := hasDerivAt_comp_cylPt_r (r := r) (θ := θ) (z := z)
        ((((hF_c 1).mono open_sub_closed).differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hop))
      have hmul := (hasDerivAt_id r).mul ((h0.const_mul (Real.cos θ)).add (h1.const_mul (Real.sin θ)))
      refine hmul.congr_deriv ?_
      change 1 * Fr r θ z + r * _ = d1 r θ z
      simp only [smul_eq_mul, d1, Fr, hpF_eq 0 0 _ hop, hpF_eq 1 0 _ hop, hpF_eq 0 1 _ hop, hpF_eq 1 1 _ hop]; ring
    have hint1 : IntegrableOn (fun r => d1 r θ z) (Ioo 0 1) :=
      ((hd1_c.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
        fun r hr => ⟨hr, hθ, hz⟩).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_r hder
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint1)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
    linarith
  have hI2 (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) Lz) :
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), d2 r θ z = 0 := by
    have hder (θ : ℝ) (_ : θ ∈ uIcc (0 : ℝ) (2 * Real.pi)) : HasDerivAt (fun τ => Fth r τ z) (d2 r θ z) θ := by
      have hop := cylPt_mem_pipeOpen hr.1.le hr.2 (θ := θ) (z := z)
      have h0 := hasDerivAt_comp_cylPt_theta (r := r) (θ := θ) (z := z)
        ((((hF_c 0).mono open_sub_closed).differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hop))
      have h1 := hasDerivAt_comp_cylPt_theta (r := r) (θ := θ) (z := z)
        ((((hF_c 1).mono open_sub_closed).differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hop))
      refine (((Real.hasDerivAt_sin θ).fun_neg.mul h0).add ((Real.hasDerivAt_cos θ).mul h1)).congr_deriv ?_
      simp only [smul_eq_mul, d2, Fr, hpF_eq 0 0 _ hop, hpF_eq 1 0 _ hop, hpF_eq 0 1 _ hop, hpF_eq 1 1 _ hop]; ring
    have hint2 : IntervalIntegrable (fun θ => d2 r θ z) volume 0 (2 * Real.pi) :=
      (hd2_c.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        fun θ hθ => ⟨Ioo_subset_Icc_self hr, hθ, hz⟩).intervalIntegrable_of_Icc (by positivity)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint2]
    have hc2 : cylPt r (2 * Real.pi) z = cylPt r 0 z := by
      simp [cylPt, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    simp [Fth, hc2, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  have hI3 (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
      ∫ z in Ioo (0 : ℝ) Lz, d3 r θ z = 0 := by
    have hder (z : ℝ) (_ : z ∈ uIcc (0 : ℝ) Lz) : HasDerivAt (fun s => r * F (cylPt r θ s) 2) (d3 r θ z) z := by
      have hop := cylPt_mem_pipeOpen hr.1.le hr.2 (θ := θ) (z := z)
      have h2 := hasDerivAt_comp_cylPt_z (r := r) (θ := θ) (z := z)
        ((((hF_c 2).mono open_sub_closed).differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hop))
      refine (h2.const_mul r).congr_deriv ?_
      simp only [d3, hpF_eq 2 2 _ hop]
    have hint3 : IntervalIntegrable (fun z => d3 r θ z) volume 0 Lz :=
      (hd3_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun z hz => ⟨Ioo_subset_Icc_self hr, hθ, hz⟩).intervalIntegrable_of_Icc hL.le
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint3]
    have hsh : cylPt r θ Lz = shiftZ Lz (cylPt r θ 0) := by
      ext i; fin_cases i <;> simp [cylPt, shiftZ, mkSpace3]
    rw [hsh, hF_per 2 _ (cylPt_mem_pipeOpen hr.1.le hr.2), sub_self]
  have hD_int : ∫ x in PipeFund Lz, D x =
      ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Fr 1 θ z := by
    rw [pipe_integral_eq_cyl hL hD_c]
    have hstep_r (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) Lz) (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
        ∫ r in Ioo (0 : ℝ) 1, r * D (cylPt r θ z) =
          Fr 1 θ z + (∫ r in Ioo (0 : ℝ) 1, d2 r θ z) + (∫ r in Ioo (0 : ℝ) 1, d3 r θ z) := by
      have hi1 : IntegrableOn (fun r => d1 r θ z) (Ioo 0 1) :=
        ((hd1_c.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
          fun r hr => ⟨hr, Ioo_subset_Icc_self hθ, Ioo_subset_Icc_self hz⟩).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun r => d2 r θ z) (Ioo 0 1) :=
        ((hd2_c.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
          fun r hr => ⟨hr, Ioo_subset_Icc_self hθ, Ioo_subset_Icc_self hz⟩).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hi3 : IntegrableOn (fun r => d3 r θ z) (Ioo 0 1) :=
        ((hd3_c.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
          fun r hr => ⟨hr, Ioo_subset_Icc_self hθ, Ioo_subset_Icc_self hz⟩).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [setIntegral_congr_fun measurableSet_Ioo fun r hr => hsplit r θ z hr.1.le hr.2]
      erw [integral_add (hi1.add hi2) hi3, integral_add hi1 hi2]
      rw [hI1 z (Ioo_subset_Icc_self hz) θ (Ioo_subset_Icc_self hθ)]
    have hFr_int : Integrable (fun q : ℝ × ℝ => Fr 1 q.1 q.2)
        ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioo (0 : ℝ) Lz))) := by
      rw [Measure.prod_restrict]
      exact ((hFr_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun q hq => ⟨⟨zero_le_one, le_rfl⟩, hq.1, hq.2⟩).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hint2 := (hd_cont _ hd2_c).integral_prod_right
    have hint3 := (hd_cont _ hd3_c).integral_prod_right
    have h2_zero (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) Lz) :
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, d2 r θ z = 0 := by
      have h2p : Integrable (fun p : ℝ × ℝ => d2 p.1 p.2 z)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((hd2_c.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          fun p hp => ⟨hp.1, hp.2, Ioo_subset_Icc_self hz⟩).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      rw [← integral_prod_symm _ h2p, integral_prod _ h2p]
      exact integral_eq_zero_of_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hI2 r hr z (Ioo_subset_Icc_self hz))
    have h3_zero : ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        ∫ r in Ioo (0 : ℝ) 1, d3 r θ z = 0 := by
      have h3_eq := (integral_prod (fun q : ℝ × ℝ => ∫ r in Ioo (0 : ℝ) 1, d3 r q.1 q.2) hint3).symm.trans
        (integral_prod_symm _ hint3)
      rw [← h3_eq]
      refine integral_eq_zero_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        have h3p : Integrable (fun p : ℝ × ℝ => d3 p.1 θ p.2)
            ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) Lz))) := by
          rw [Measure.prod_restrict]
          exact ((hd3_c.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
            fun p hp => ⟨hp.1, Ioo_subset_Icc_self hθ, hp.2⟩).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        rw [← integral_prod_symm _ h3p, integral_prod _ h3p]
        exact integral_eq_zero_of_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hI3 r hr θ (Ioo_subset_Icc_self hθ)))
    have hstep_z (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) Lz) :
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, r * D (cylPt r θ z) =
          (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Fr 1 θ z) +
          (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ r in Ioo (0 : ℝ) 1, d3 r θ z) := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun θ hθ => hstep_r z hz θ hθ]
      have hfr_th : IntegrableOn (fun θ => Fr 1 θ z) (Ioo 0 (2 * Real.pi)) :=
        ((hFr_c.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          fun θ hθ => ⟨⟨zero_le_one, le_rfl⟩, hθ, Ioo_subset_Icc_self hz⟩).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have h2_th : IntegrableOn (fun θ => ∫ r in Ioo (0 : ℝ) 1, d2 r θ z) (Ioo 0 (2 * Real.pi)) := by
        have h2p : Integrable (fun p : ℝ × ℝ => d2 p.1 p.2 z)
            ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) := by
          rw [Measure.prod_restrict]
          exact ((hd2_c.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
            fun p hp => ⟨hp.1, hp.2, Ioo_subset_Icc_self hz⟩).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        exact h2p.integral_prod_right
      have h3_th : IntegrableOn (fun θ => ∫ r in Ioo (0 : ℝ) 1, d3 r θ z) (Ioo 0 (2 * Real.pi)) := by
        have h3p : Integrable (fun p : ℝ × ℝ => d3 p.1 p.2 z)
            ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) := by
          rw [Measure.prod_restrict]
          exact ((hd3_c.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
            fun p hp => ⟨hp.1, hp.2, Ioo_subset_Icc_self hz⟩).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        exact h3p.integral_prod_right
      erw [integral_add (hfr_th.add h2_th) h3_th, integral_add hfr_th h2_th]
      rw [h2_zero z hz, add_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hstep_z]
    erw [integral_add hFr_int.swap.integral_prod_left hint3.swap.integral_prod_left]
    dsimp only [Function.comp_def, Prod.swap]
    rw [h3_zero, add_zero]
  -- Rewrite `D` as `⟨lap3R w, grad3R φ⟩ + ∑ i j, ∂_i w_j * ∂_i ∂_j φ` a.e. on `PipeFund Lz`
  have hD_split : ∫ x in PipeFund Lz, D x =
      (∫ x in PipeFund Lz, inner ℝ (lap3R w x) (grad3R φ x)) +
      (∫ x in PipeFund Lz, ∑ i : Fin 3, ∑ j : Fin 3,
        partial3 i (fun y => w y j) x * partial3 i (partial3 j φ) x) := by
    let T1 : Space3 → ℝ := fun x => ∑ j : Fin 3, (∑ i : Fin 3, d2w i j x) * partial3 j φ x
    let T2 : Space3 → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3, dw i j x * partial3 i (partial3 j φ) x
    have hT1_c : ContinuousOn T1 closedPipe :=
      continuousOn_finset_sum _ fun j _ =>
        (continuousOn_finset_sum _ fun i _ => (hd2w_sm i j).continuousOn).mul
          ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.continuousOn
    have hT2_c : ContinuousOn T2 closedPipe :=
      continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
        (hdw_sm i j).continuousOn.mul
          ((((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.continuousOn
    have hD_eq_T : ∀ x, D x = T1 x + T2 x := fun x => by
      dsimp only [D, T1, T2]
      simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => d2w i j x * partial3 j φ x)]
    change ∫ x, D x ∂pipeMeasure Lz = _
    simp_rw [hD_eq_T]
    rw [integral_add (continuous_pipe_integrable hT1_c) (continuous_pipe_integrable hT2_c)]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [lap3R, grad3R, WithLp.equiv_symm_apply, star_trivial, mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (hd2w_eq i j x hx.1).symm
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hdw_eq i j x hx.1]
  have hFr_eq (z θ : ℝ) : Fr 1 θ z =
      ∑ j : Fin 3, (Real.cos θ * dw 0 j (cylPt 1 θ z) + Real.sin θ * dw 1 j (cylPt 1 θ z)) *
        partial3 j φ (cylPt 1 θ z) := by
    simp only [Fr, F, WithLp.equiv_symm_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hFr_eq] at hD_int
  linarith

/-- 3D Bochner / Grisvard identity for smooth Neumann functions on `PipeFund Lz`:
`∫ |D² φ|² ≤ ∫ (Δ φ)²`, plus `∫ |∇ φ|² ≤ Lz² ∫ (Δ φ)²` and `∫ φ² ≤ Lz⁴ ∫ (Δ φ)²`. -/
theorem pipe_neumann_bochner {Lz : ℝ} (hL : 0 < Lz) {φ : Space3 → ℝ}
    (hφ : IsSmoothNeumannPipe Lz φ) :
    (∫ x in PipeFund Lz, ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2) ≤
      ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2 ∧
    (∫ x in PipeFund Lz, ‖grad3R φ x‖ ^ 2) ≤
      Lz ^ 2 * ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2 ∧
    (∫ x in PipeFund Lz, φ x ^ 2) ≤
      Lz ^ 4 * ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2 := by
  have hpi (i : Fin 3) : ContDiff ℝ ∞ (partial3 i φ) :=
    (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpij (i j : Fin 3) : ContDiff ℝ ∞ (partial3 i (partial3 j φ)) :=
    ((hpi j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hlap_sm : ContDiff ℝ ∞ (lap3RScalar φ) :=
    ContDiff.sum fun i _ => hpij i i
  have hsymm (i j : Fin 3) (x : Space3) : partial3 i (partial3 j φ) x = partial3 j (partial3 i φ) x := by
    have hd := (hφ.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hs := (hφ.1.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    unfold partial3
    rw [fderiv_clm_apply hd (differentiableAt_const (basis3 j)),
      fderiv_clm_apply hd (differentiableAt_const (basis3 i))]
    simpa using hs (basis3 i) (basis3 j)
  have hsymm3 (i j k : Fin 3) (x : Space3) :
      partial3 i (partial3 j (partial3 k φ)) x = partial3 j (partial3 i (partial3 k φ)) x := by
    have hpk := hpi k
    have hd := (hpk.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hs := (hpk.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    change fderiv ℝ (fun y => fderiv ℝ (partial3 k φ) y (basis3 j)) x (basis3 i) =
      fderiv ℝ (fun y => fderiv ℝ (partial3 k φ) y (basis3 i)) x (basis3 j)
    rw [fderiv_clm_apply hd (differentiableAt_const (basis3 j)),
      fderiv_clm_apply hd (differentiableAt_const (basis3 i))]
    simpa using hs (basis3 i) (basis3 j)
  -- Bochner vector field `F_i = (Δ φ) ∂_i φ - ∑_j (∂_j φ) ∂_i ∂_j φ`
  let F : Space3 → Space3 := fun x =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
      lap3RScalar φ x * partial3 i φ x - ∑ j : Fin 3, partial3 j φ x * partial3 i (partial3 j φ) x
  have hF_sm : ContDiff ℝ ∞ F := by
    have he : F = fun x => ∑ i : Fin 3,
        (lap3RScalar φ x * partial3 i φ x - ∑ j : Fin 3, partial3 j φ x * partial3 i (partial3 j φ) x) • basis3 i := by
      funext x; ext k; fin_cases k <;> simp [F, basis3, Fin.sum_univ_three]
    rw [he]
    exact ContDiff.sum fun i _ =>
      ((hlap_sm.mul (hpi i)).sub (ContDiff.sum fun j _ => (hpi j).mul (hpij i j))).smul contDiff_const
  have hper_p (f : Space3 → ℝ) (hf : IsAxialPeriodic Lz f) (i : Fin 3) (x : Space3) :
      partial3 i f (shiftZ Lz x) = partial3 i f x := by
    unfold partial3
    have hev : (fun y => f (y + mkSpace3 0 0 Lz)) = f := by
      funext y; have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh, hf y]
    have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    have hfd := congrArg (fun g => fderiv ℝ g x) hev; rw [fderiv_comp_add_right, hsh] at hfd
    exact congrArg (fun L => L (basis3 i)) hfd
  have hF_per : IsAxialPeriodic Lz F := fun x => by
    ext i
    simp only [F, WithLp.equiv_symm_apply, lap3RScalar]
    have h1 (j : Fin 3) := hper_p φ hφ.2.1 j x
    have h2 (a b : Fin 3) := hper_p (partial3 b φ) (hper_p φ hφ.2.1 b) a x
    simp_rw [h1, h2]
  have hdiv_F (x : Space3) : div3R F x =
      lap3RScalar φ x ^ 2 - ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2 := by
    unfold div3R
    have hterm (i : Fin 3) : partial3 i (fun y => F y i) x =
        (partial3 i (lap3RScalar φ) x * partial3 i φ x + lap3RScalar φ x * partial3 i (partial3 i φ) x) -
        ∑ j : Fin 3, (partial3 i (partial3 j φ) x ^ 2 + partial3 j φ x * partial3 i (partial3 i (partial3 j φ)) x) := by
      have he : (fun y => F y i) = fun y =>
          lap3RScalar φ y * partial3 i φ y - ∑ j : Fin 3, partial3 j φ y * partial3 i (partial3 j φ) y := by
        funext y; simp [F]
      rw [he]
      change fderiv ℝ (fun y => lap3RScalar φ y * partial3 i φ y -
          ∑ j : Fin 3, partial3 j φ y * partial3 i (partial3 j φ) y) x (basis3 i) = _
      have hd_a : DifferentiableAt ℝ (fun y => lap3RScalar φ y * partial3 i φ y) x :=
        (hlap_sm.mul (hpi i)).differentiable (by simp) x
      have hd_b : DifferentiableAt ℝ (fun y => ∑ j : Fin 3, partial3 j φ y * partial3 i (partial3 j φ) y) x :=
        (ContDiff.sum fun j _ => (hpi j).mul (hpij i j)).differentiable (by simp) x
      rw [fderiv_fun_sub hd_a hd_b, sub_apply,
        fderiv_fun_mul (hlap_sm.differentiable (by simp) x) ((hpi i).differentiable (by simp) x),
        fderiv_fun_sum (A := fun j y => partial3 j φ y * partial3 i (partial3 j φ) y) fun j _ =>
          ((hpi j).differentiable (by simp) x).fun_mul ((hpij i j).differentiable (by simp) x)]
      simp only [add_apply, smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
      congr 1
      · unfold partial3; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [fderiv_fun_mul ((hpi j).differentiable (by simp) x) ((hpij i j).differentiable (by simp) x)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        unfold partial3; ring
    have hlap_p (j : Fin 3) : partial3 j (lap3RScalar φ) x =
        ∑ i : Fin 3, partial3 i (partial3 i (partial3 j φ)) x := by
      change fderiv ℝ (fun y => ∑ i : Fin 3, partial3 i (partial3 i φ) y) x (basis3 j) = _
      rw [fderiv_fun_sum fun i _ => (hpij i i).differentiable (by simp) x, ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change partial3 j (partial3 i (partial3 i φ)) x = partial3 i (partial3 i (partial3 j φ)) x
      rw [hsymm3 j i i x]
      have hev : partial3 j (partial3 i φ) = partial3 i (partial3 j φ) := funext (hsymm j i)
      rw [hev]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcancel : (∑ i : Fin 3, partial3 i (lap3RScalar φ) x * partial3 i φ x) =
        ∑ i : Fin 3, ∑ j : Fin 3, partial3 j φ x * partial3 i (partial3 i (partial3 j φ)) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hlap_p j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hsq : lap3RScalar φ x * ∑ i : Fin 3, partial3 i (partial3 i φ) x = lap3RScalar φ x ^ 2 := by
      unfold lap3RScalar; rw [sq]
    rw [hcancel, hsq]; ring
  -- Nonnegativity of wall flux `F_r(1, θ, z) = (∂_θ φ(1, θ, z))² ≥ 0`
  have hflux_nonneg (θ z : ℝ) :
      0 ≤ Real.cos θ * F (cylPt 1 θ z) 0 + Real.sin θ * F (cylPt 1 θ z) 1 := by
    let p1 := cylPt 1 θ z
    have hN : ∀ τ s : ℝ, Real.cos τ * partial3 0 φ (cylPt 1 τ s) + Real.sin τ * partial3 1 φ (cylPt 1 τ s) = 0 :=
      hφ.2.2.1
    -- Differentiate `N(θ, s) = 0` in `s` at `s = z`
    have hNz : Real.cos θ * partial3 0 (partial3 2 φ) p1 + Real.sin θ * partial3 1 (partial3 2 φ) p1 = 0 := by
      have hd0 := hasDerivAt_comp_cylPt_z (r := 1) (θ := θ) (z := z) ((hpi 0).differentiable (by simp) p1)
      have hd1 := hasDerivAt_comp_cylPt_z (r := 1) (θ := θ) (z := z) ((hpi 1).differentiable (by simp) p1)
      have htot := ((hd0.const_mul (Real.cos θ)).add (hd1.const_mul (Real.sin θ))).congr_of_eventuallyEq
        (Eventually.of_forall fun s => (hN θ s).symm)
      have heq := htot.unique (hasDerivAt_const z (0 : ℝ))
      rwa [hsymm 2 0 p1, hsymm 2 1 p1] at heq
    -- Differentiate `N(τ, z) = 0` in `τ` at `τ = θ`
    have hNth : (-Real.sin θ * partial3 0 φ p1 + Real.cos θ * partial3 1 φ p1) +
        Real.cos θ * (-Real.sin θ * partial3 0 (partial3 0 φ) p1 + Real.cos θ * partial3 1 (partial3 0 φ) p1) +
        Real.sin θ * (-Real.sin θ * partial3 0 (partial3 1 φ) p1 + Real.cos θ * partial3 1 (partial3 1 φ) p1) = 0 := by
      have hd0 := hasDerivAt_comp_cylPt_theta (r := 1) (θ := θ) (z := z) ((hpi 0).differentiable (by simp) p1)
      have hd1 := hasDerivAt_comp_cylPt_theta (r := 1) (θ := θ) (z := z) ((hpi 1).differentiable (by simp) p1)
      have htot := (((Real.hasDerivAt_cos θ).mul hd0).add ((Real.hasDerivAt_sin θ).mul hd1)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ => (hN τ z).symm)
      have heq := htot.unique (hasDerivAt_const θ (0 : ℝ))
      simp only [smul_eq_mul, neg_mul, one_mul] at heq
      linarith
    set T := -Real.sin θ * partial3 0 φ p1 + Real.cos θ * partial3 1 φ p1
    have hcs := Real.cos_sq_add_sin_sq θ
    have hg0 : partial3 0 φ p1 = -Real.sin θ * T := by
      have h0 := hN θ z
      calc partial3 0 φ p1 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * partial3 0 φ p1 := by rw [hcs, one_mul]
        _ = -Real.sin θ * T + Real.cos θ * (Real.cos θ * partial3 0 φ p1 + Real.sin θ * partial3 1 φ p1) := by
            dsimp only [T]; ring
        _ = -Real.sin θ * T := by rw [h0, mul_zero, add_zero]
    have hg1 : partial3 1 φ p1 = Real.cos θ * T := by
      have h0 := hN θ z
      calc partial3 1 φ p1 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * partial3 1 φ p1 := by rw [hcs, one_mul]
        _ = Real.cos θ * T + Real.sin θ * (Real.cos θ * partial3 0 φ p1 + Real.sin θ * partial3 1 φ p1) := by
            dsimp only [T]; ring
        _ = Real.cos θ * T := by rw [h0, mul_zero, add_zero]
    have hflux_eq : Real.cos θ * F p1 0 + Real.sin θ * F p1 1 = T ^ 2 := by
      simp only [F, WithLp.equiv_symm_apply, Fin.sum_univ_three]
      have hs01 := hsymm 0 1 p1
      have hN0 := hN θ z
      have h1 : lap3RScalar φ p1 * (Real.cos θ * partial3 0 φ p1 + Real.sin θ * partial3 1 φ p1) = 0 := by
        rw [hN0, mul_zero]
      have h2 : partial3 2 φ p1 * (Real.cos θ * partial3 0 (partial3 2 φ) p1 + Real.sin θ * partial3 1 (partial3 2 φ) p1) = 0 := by
        rw [hNz, mul_zero]
      have h3 : T * (T +
          Real.cos θ * (-Real.sin θ * partial3 0 (partial3 0 φ) p1 + Real.cos θ * partial3 1 (partial3 0 φ) p1) +
          Real.sin θ * (-Real.sin θ * partial3 0 (partial3 1 φ) p1 + Real.cos θ * partial3 1 (partial3 1 φ) p1)) = 0 := by
        rw [hNth, mul_zero]
      calc Real.cos θ * (lap3RScalar φ p1 * partial3 0 φ p1 -
              (partial3 0 φ p1 * partial3 0 (partial3 0 φ) p1 +
               partial3 1 φ p1 * partial3 0 (partial3 1 φ) p1 +
               partial3 2 φ p1 * partial3 0 (partial3 2 φ) p1)) +
            Real.sin θ * (lap3RScalar φ p1 * partial3 1 φ p1 -
              (partial3 0 φ p1 * partial3 1 (partial3 0 φ) p1 +
               partial3 1 φ p1 * partial3 1 (partial3 1 φ) p1 +
               partial3 2 φ p1 * partial3 1 (partial3 2 φ) p1))
          = lap3RScalar φ p1 * (Real.cos θ * partial3 0 φ p1 + Real.sin θ * partial3 1 φ p1) -
            partial3 2 φ p1 * (Real.cos θ * partial3 0 (partial3 2 φ) p1 + Real.sin θ * partial3 1 (partial3 2 φ) p1) -
            (partial3 0 φ p1 * (Real.cos θ * partial3 0 (partial3 0 φ) p1 + Real.sin θ * partial3 1 (partial3 0 φ) p1) +
             partial3 1 φ p1 * (Real.cos θ * partial3 0 (partial3 1 φ) p1 + Real.sin θ * partial3 1 (partial3 1 φ) p1)) := by ring
        _ = -(partial3 0 φ p1 * (Real.cos θ * partial3 0 (partial3 0 φ) p1 + Real.sin θ * partial3 1 (partial3 0 φ) p1) +
              partial3 1 φ p1 * (Real.cos θ * partial3 0 (partial3 1 φ) p1 + Real.sin θ * partial3 1 (partial3 1 φ) p1)) := by
            rw [h1, h2]; ring
        _ = T ^ 2 - T * (T +
              Real.cos θ * (-Real.sin θ * partial3 0 (partial3 0 φ) p1 + Real.cos θ * partial3 1 (partial3 0 φ) p1) +
              Real.sin θ * (-Real.sin θ * partial3 0 (partial3 1 φ) p1 + Real.cos θ * partial3 1 (partial3 1 φ) p1)) := by
            rw [hg0, hg1, hs01]; ring
        _ = T ^ 2 := by rw [h3, sub_zero]
    rw [hflux_eq]; exact sq_nonneg T
  -- Apply `pipe_div_theorem` to `F`
  have hdt := pipe_div_theorem hL hF_sm hF_per
  have hrhs_nn : 0 ≤ ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
      (Real.cos θ * F (cylPt 1 θ z) 0 + Real.sin θ * F (cylPt 1 θ z) 1) :=
    integral_nonneg fun z => integral_nonneg fun θ => hflux_nonneg θ z
  have h1_int : Integrable (fun x => lap3RScalar φ x ^ 2) (pipeMeasure Lz) :=
    continuous_pipe_integrable (hlap_sm.continuous.pow 2).continuousOn
  have h2_int : Integrable (fun x => ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2) (pipeMeasure Lz) :=
    continuous_pipe_integrable (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((hpij i j).continuous.pow 2)).continuousOn
  simp_rw [hdiv_F] at hdt
  change ∫ x, (lap3RScalar φ x ^ 2 - ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2) ∂pipeMeasure Lz = _ at hdt
  rw [integral_sub h1_int h2_int] at hdt
  have hdt' : (∫ x in PipeFund Lz, lap3RScalar φ x ^ 2) -
      (∫ x in PipeFund Lz, ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2) =
      ∫ z in Ioo (0 : ℝ) Lz, ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        (Real.cos θ * F (cylPt 1 θ z) 0 + Real.sin θ * F (cylPt 1 θ z) 1) := hdt
  have hbochner : (∫ x in PipeFund Lz, ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j φ) x ^ 2) ≤
      ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2 := by linarith [hdt', hrhs_nn]
  -- Derive `H¹` and `L²` bounds from `pipe_neumann_green` + `pipe_axial_poincare_scalar`
  have hpoin := pipe_axial_poincare_scalar hL hφ.1.contDiffOn hφ.2.2.2
  have hgreen := pipe_neumann_green hL hφ.1 hφ.2.1 hφ
  have hgrad_eq : ∫ x in PipeFund Lz, ‖grad3R φ x‖ ^ 2 = -(∫ x in PipeFund Lz, φ x * lap3RScalar φ x) := by
    have h1 : ∀ x, inner ℝ (grad3R φ x) (grad3R φ x) = ‖grad3R φ x‖ ^ 2 := fun x => real_inner_self_eq_norm_sq (grad3R φ x)
    simp_rw [h1] at hgreen; linarith
  have hcs_g : ∫ x in PipeFund Lz, ‖grad3R φ x‖ ^ 2 ≤
      Real.sqrt (∫ x in PipeFund Lz, φ x ^ 2) * Real.sqrt (∫ x in PipeFund Lz, lap3RScalar φ x ^ 2) := by
    have hm1 : MemLp φ 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm (hφ.1.continuous.aestronglyMeasurable)).mpr
        (continuous_pipe_integrable ((hφ.1.continuous.pow 2).continuousOn.congr fun _ _ => by simp [Real.norm_eq_abs, sq_abs]))
    have hm2 : MemLp (lap3RScalar φ) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm (hlap_sm.continuous.aestronglyMeasurable)).mpr
        (continuous_pipe_integrable ((hlap_sm.continuous.pow 2).continuousOn.congr fun _ _ => by simp [Real.norm_eq_abs, sq_abs]))
    have hinner := abs_real_inner_le_norm (hm1.toLp _) (hm2.toLp _)
    have hl : inner ℝ (hm1.toLp _) (hm2.toLp _) = ∫ x in PipeFund Lz, φ x * lap3RScalar φ x := by
      rw [L2.inner_def]
      exact integral_congr_ae (by filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp] with x a b; rw [a, b, Real.inner_apply, mul_comm])
    have hn1 : ‖hm1.toLp _‖ = Real.sqrt (∫ x in PipeFund Lz, φ x ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; exact integral_congr_ae (hm1.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx, Real.inner_apply, sq])
    have hn2 : ‖hm2.toLp _‖ = Real.sqrt (∫ x in PipeFund Lz, lap3RScalar φ x ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; exact integral_congr_ae (hm2.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx, Real.inner_apply, sq])
    rw [hl, hn1, hn2] at hinner
    rw [hgrad_eq]; exact (neg_le_abs _).trans hinner
  have hgrad_bd : ∫ x in PipeFund Lz, ‖grad3R φ x‖ ^ 2 ≤ Lz ^ 2 * ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2 := by
    set G := ∫ x in PipeFund Lz, ‖grad3R φ x‖ ^ 2
    set L := ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2
    have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
    have hL0 : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
    have h1 : Real.sqrt (∫ x in PipeFund Lz, φ x ^ 2) ≤ Lz * Real.sqrt G := by
      refine (Real.sqrt_le_sqrt hpoin).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg Lz), Real.sqrt_sq hL.le]
    have h2 : G ≤ Lz * Real.sqrt G * Real.sqrt L :=
      hcs_g.trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
    have hsq : G ^ 2 ≤ Lz ^ 2 * G * L := by
      have := pow_le_pow_left₀ hG0 h2 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hG0, Real.sq_sqrt hL0] at this
      linarith
    rcases hG0.eq_or_lt with hGzero | hGpos
    · rw [← hGzero]; positivity
    · nlinarith [hsq, hGpos]
  have hl2_bd : ∫ x in PipeFund Lz, φ x ^ 2 ≤ Lz ^ 4 * ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2 := by
    calc ∫ x in PipeFund Lz, φ x ^ 2
        ≤ Lz ^ 2 * ∫ x in PipeFund Lz, ‖grad3R φ x‖ ^ 2 := hpoin
      _ ≤ Lz ^ 2 * (Lz ^ 2 * ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2) :=
          mul_le_mul_of_nonneg_left hgrad_bd (sq_nonneg Lz)
      _ = Lz ^ 4 * ∫ x in PipeFund Lz, lap3RScalar φ x ^ 2 := by ring
  exact ⟨hbochner, hgrad_bd, hl2_bd⟩

end PipePoiseuille
