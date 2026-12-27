-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LowSobolev

/-!
# L³ interpolation on the periodic pipe

The interior cutoff and an estimate in polar coordinates on the outer
annulus give `pipe_L3_sq_le_L2_H1` without a wall condition.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Full-pipe 3D `L³` Gagliardo–Nirenberg (no zero-BC required) -/

private lemma memLp_sqrt_two' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)]
  refine hf.congr ?_
  filter_upwards [hf0] with x hx
  change f x = ‖Real.sqrt (f x)‖ ^ 2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]

private lemma radSq3_contDiff : ContDiff ℝ ∞ radSq3 :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.pow 2).add
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.pow 2)

/-- Zero-BC 3D `L³` bound: `‖f‖_{L³}² ≤ (2 + Lz⁻¹) * ‖f‖_{L²} * ‖f‖_{H¹}` from `pipe_loomis_zero`
applied to `g = ‖f‖²`. -/
lemma pipe_L3_of_H1_zero {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x)
    (hw : ∀ x, radSq3 x = 1 → f x = 0) :
    ∫ x in PipeFund Lz, ‖f x‖ ^ 3 ≤
      (2 + Lz⁻¹) ^ (3 / 2 : ℝ) * (normL2Pipe Lz f * normH1Pipe Lz f) ^ (3 / 2 : ℝ) := by
  let g : Space3 → ℝ := fun x => ‖f x‖ ^ 2
  have hg_sm : ContDiffOn ℝ ∞ g closedPipe := by
    have he : g = fun x => inner ℝ (f x) (f x) := funext fun x => (real_inner_self_eq_norm_sq _).symm
    rw [he]; exact hf.inner ℝ hf
  have hg_nn : ∀ x ∈ closedPipe, 0 ≤ g x := fun x _ => sq_nonneg _
  have hg_wall : ∀ x, radSq3 x = 1 → g x = 0 := fun x hx => by dsimp only [g]; rw [hw x hx]; simp
  have hlw := pipe_loomis_zero hL hg_sm hg_nn hg_wall
  have hdg_le (i : Fin 3) : ∀ x ∈ PipeOpen, |partial3 i g x| ≤ 2 * ‖f x‖ * ‖partial3 i f x‖ := by
    intro x hx
    have hfd := ((hf.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have he : g = fun y => inner ℝ (f y) (f y) := funext fun y => (real_inner_self_eq_norm_sq _).symm
    have hder : partial3 i g x = 2 * inner ℝ (f x) (partial3 i f x) := by
      unfold partial3; rw [he]
      have h1 : HasFDerivAt (fun y => inner ℝ (f y) (f y))
          (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x)) x := by
        have hi := hfd.hasFDerivAt.inner ℝ hfd.hasFDerivAt
        refine hi.congr_fderiv ?_
        ext v; simp [real_inner_comm]; ring
      rw [h1.fderiv]; simp [innerSL_apply_apply]
    rw [hder, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |inner ℝ (f x) (partial3 i f x)|
        ≤ 2 * (‖f x‖ * ‖partial3 i f x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ = 2 * ‖f x‖ * ‖partial3 i f x‖ := by ring
  have hf_m2 : MemLp f 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hf.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.continuousOn.norm.pow 2))
  have hi_f2 : Integrable (fun x => ‖f x‖ ^ 2) (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm hf_m2.aestronglyMeasurable).mp hf_m2
  have hg_eq_L2 : (∫ x in PipeFund Lz, g x) ≤ normL2Pipe Lz f * normH1Pipe Lz f := by
    change (∫ x, ‖f x‖ ^ 2 ∂pipeMeasure Lz) ≤ _
    rw [← normL2Pipe_sq_eq_integral hf_m2, sq]
    exact mul_le_mul_of_nonneg_left (normL2Pipe_le_normH1Pipe f) ENNReal.toReal_nonneg
  have hdi_bd (i : Fin 3) : (∫ x in PipeFund Lz, |partial3 i g x|) ≤ 2 * normL2Pipe Lz f * normH1Pipe Lz f := by
    have hi_lhs : Integrable (fun x => |partial3 i g x|) (pipeMeasure Lz) := by
      simpa only [Real.norm_eq_abs] using (smooth_partial_integrable hg_sm i).norm
    have hpi_wk := pipe_classical_partial_le_grad hL hf hp i
    have hi_d2 : Integrable (fun x => ‖partial3 i f x‖ ^ 2) (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm hpi_wk.1.2.1.aestronglyMeasurable).mp hpi_wk.1.2.1
    have hcs := integral_sqrt_mul_le hi_f2 hi_d2 (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => sq_nonneg _)
    have hpt : ∀ᵐ x ∂pipeMeasure Lz, |partial3 i g x| ≤ 2 * (Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖partial3 i f x‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      exact (hdg_le i x hx.1).trans_eq (by ring)
    have hrhs_int : Integrable (fun x => 2 * (Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖partial3 i f x‖ ^ 2))) (pipeMeasure Lz) :=
      ((memLp_sqrt_two' hi_f2 (ae_of_all _ fun _ => sq_nonneg _)).integrable_mul
        (memLp_sqrt_two' hi_d2 (ae_of_all _ fun _ => sq_nonneg _))).const_mul 2
    have hmono := (integral_mono_ae hi_lhs hrhs_int hpt).trans_eq (integral_const_mul 2 _)
    refine hmono.trans ((mul_le_mul_of_nonneg_left hcs (by norm_num)).trans ?_)
    have hs1 : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂pipeMeasure Lz) = normL2Pipe Lz f := by
      rw [← normL2Pipe_sq_eq_integral hf_m2, Real.sqrt_sq (show 0 ≤ normL2Pipe Lz f from ENNReal.toReal_nonneg)]
    have hs2 : Real.sqrt (∫ x, ‖partial3 i f x‖ ^ 2 ∂pipeMeasure Lz) ≤ normH1Pipe Lz f := by
      rw [← normL2Pipe_sq_eq_integral hpi_wk.1.2.1, Real.sqrt_sq (show 0 ≤ normL2Pipe Lz (partial3 i f) from ENNReal.toReal_nonneg)]
      exact hpi_wk.2.trans (normGradL2Pipe_le_normH1Pipe f)
    rw [hs1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 ENNReal.toReal_nonneg) (by norm_num)
  have hg32 : (∫ x in PipeFund Lz, g x ^ (3 / 2 : ℝ)) = ∫ x in PipeFund Lz, ‖f x‖ ^ 3 := by
    refine setIntegral_congr_fun (fund_measurable Lz) fun x _ => ?_
    dsimp only [g]
    rw [← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [← hg32]
  set P := normL2Pipe Lz f * normH1Pipe Lz f
  have hP_nn : 0 ≤ P := mul_nonneg ENNReal.toReal_nonneg (normH1Pipe_nonneg _ _)
  have h0' : (∫ x in PipeFund Lz, |partial3 0 g x|) ≤ (2 + Lz⁻¹) * P := by
    have h0 := hdi_bd 0
    have hnn : 0 ≤ Lz⁻¹ * P := by positivity
    linarith only [h0, hnn]
  have h1' : (∫ x in PipeFund Lz, |partial3 1 g x|) ≤ (2 + Lz⁻¹) * P := by
    have h1 := hdi_bd 1
    have hnn : 0 ≤ Lz⁻¹ * P := by positivity
    linarith only [h1, hnn]
  have h2' : Lz⁻¹ * (∫ x in PipeFund Lz, g x) + ∫ x in PipeFund Lz, |partial3 2 g x| ≤ (2 + Lz⁻¹) * P := by
    have h1 := mul_le_mul_of_nonneg_left hg_eq_L2 (inv_nonneg.mpr hL.le)
    have h2 := hdi_bd 2; linarith
  have hr := hlw.trans (mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt h0') (Real.sqrt_le_sqrt h1')
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt h2') (Real.sqrt_nonneg _) (by positivity))
  refine hr.trans_eq ?_
  have ha (x : ℝ) (hx : 0 ≤ x) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
    rcases hx.eq_or_lt with rfl | hpos
    · norm_num
    · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
  calc Real.sqrt ((2 + Lz⁻¹) * P) * Real.sqrt ((2 + Lz⁻¹) * P) * Real.sqrt ((2 + Lz⁻¹) * P)
      = ((2 + Lz⁻¹) * P) ^ (1 / 2 : ℝ) * ((2 + Lz⁻¹) * P) ^ (1 / 2 : ℝ) * ((2 + Lz⁻¹) * P) ^ (1 / 2 : ℝ) := by
          simp only [Real.sqrt_eq_rpow]
    _ = ((2 + Lz⁻¹) * P) ^ (3 / 2 : ℝ) := ha _ (by positivity)
    _ = (2 + Lz⁻¹) ^ (3 / 2 : ℝ) * P ^ (3 / 2 : ℝ) := Real.mul_rpow (by positivity) hP_nn

/-- Polar-annulus Loomis–Whitney on `(1/2, 1) × (0, 2π) × (0, Lz)` for any smooth `Lz`-periodic
vector field on `closedPipe` (NO boundary condition required!). -/
lemma pipe_L3_outer_annulus {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    ∫ x in {y : Space3 | y ∈ PipeFund Lz ∧ (1 / 4 : ℝ) < radSq3 y}, ‖f x‖ ^ 3 ≤
      (12 + 2 * Lz⁻¹) ^ (3 / 2 : ℝ) * (normL2Pipe Lz f * normH1Pipe Lz f) ^ (3 / 2 : ℝ) := by
  let Ir := Ioo (1 / 2 : ℝ) 1
  let Iθ := Ioo (0 : ℝ) (2 * Real.pi)
  let Iz := Ioo (0 : ℝ) Lz
  let μr : Measure ℝ := volume.restrict Ir
  let μθ : Measure ℝ := volume.restrict Iθ
  let μz : Measure ℝ := volume.restrict Iz
  have : IsFiniteMeasure μr := ⟨by unfold μr Ir; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μθ := ⟨by unfold μθ Iθ; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μz := ⟨by unfold μz Iz; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hcyl_cont : Continuous cylMap := by
    have he : cylMap = fun p : ℝ × ℝ × ℝ =>
        (p.1 * Real.cos p.2.1) • basis3 0 + (p.1 * Real.sin p.2.1) • basis3 1 + p.2.2 • basis3 2 := by
      funext p; ext i; fin_cases i <;> simp [cylMap, cylPt, mkSpace3, basis3]
    rw [he]; fun_prop
  have hcyl_rad (p : ℝ × ℝ × ℝ) : radSq3 (cylMap p) = p.1 ^ 2 := by
    simp only [cylMap, cylPt, radSq3, mkSpace3, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq p.2.1]
  let g : Space3 → ℝ := fun x => ‖f x‖ ^ 2
  have hg_sm : ContDiffOn ℝ ∞ g closedPipe := by
    have he : g = fun x => inner ℝ (f x) (f x) := funext fun x => (real_inner_self_eq_norm_sq _).symm
    rw [he]; exact hf.inner ℝ hf
  -- Helper: comparing unweighted polar integral over `Ir × Iθ × Iz` to `pipeMeasure Lz` via `r ≥ 1/2`
  have hpol_le (φ : Space3 → ℝ) (hφ_c : ContinuousOn φ closedPipe) (hφ_nn : ∀ x ∈ closedPipe, 0 ≤ φ x) :
      Integrable (fun p : ℝ × ℝ × ℝ => φ (cylMap p)) (μr.prod (μθ.prod μz)) ∧
      (∫ p, φ (cylMap p) ∂(μr.prod (μθ.prod μz))) ≤ 2 * ∫ x in PipeFund Lz, φ x := by
    have hK : IsCompact (Icc (1 / 2 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hmaps : MapsTo cylMap (Icc (1 / 2 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Lz)) closedPipe := by
      intro p hp; change radSq3 (cylMap p) ≤ 1; rw [hcyl_rad]; nlinarith [hp.1.1, hp.1.2]
    have hint : Integrable (fun p : ℝ × ℝ × ℝ => φ (cylMap p)) (μr.prod (μθ.prod μz)) := by
      have hprod : μr.prod (μθ.prod μz) = volume.restrict (Ir ×ˢ (Iθ ×ˢ Iz)) := by
        simp only [μr, μθ, μz, Measure.prod_restrict]; rfl
      rw [hprod]
      exact ((hφ_c.comp hcyl_cont.continuousOn hmaps).integrableOn_compact hK).mono_set
        (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    refine ⟨hint, ?_⟩
    have hphi_pipe : Integrable φ (pipeMeasure Lz) := continuous_pipe_integrable hφ_c
    have hcyl_int := ((cyl_preserving Lz).integrable_comp hphi_pipe.aestronglyMeasurable).mpr hphi_pipe
    have hcyl_eq : (∫ p, φ (cylMap p) ∂cylMeasure Lz) = ∫ x in PipeFund Lz, φ x := by
      change (∫ p, φ (cylMap p) ∂cylMeasure Lz) = ∫ x, φ x ∂pipeMeasure Lz
      rw [← (cyl_preserving Lz).map_eq, integral_map (cyl_preserving Lz).measurable.aemeasurable
        ((cyl_preserving Lz).map_eq.symm ▸ hphi_pipe.aestronglyMeasurable)]
    rw [← hcyl_eq]
    change (∫ p, φ (cylMap p) ∂(μr.prod (μθ.prod μz))) ≤ 2 * ∫ p, (φ ∘ cylMap) p ∂cylMeasure Lz
    rw [integral_prod _ hint, integral_prod _ hcyl_int]
    have hinner_int : Integrable (fun r : ℝ => ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz)) radialMeasure :=
      hcyl_int.integral_prod_left
    have hinner_nn (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz) := by
      refine integral_nonneg_of_ae ?_
      have hprod : μθ.prod μz = volume.restrict (Iθ ×ˢ Iz) := by simp only [μθ, μz, Measure.prod_restrict]; rfl
      rw [hprod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q _
      exact hφ_nn _ (by change radSq3 (cylMap (r, q)) ≤ 1; rw [hcyl_rad]; nlinarith [hr.1, hr.2])
    have hwd : (∫ r, (∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz)) ∂radialMeasure) =
        ∫ r in Ioo (0 : ℝ) 1, r * ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz) := by
      unfold radialMeasure
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]
    change (∫ r in Ir, ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz)) ≤
      2 * ∫ r, (∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz)) ∂radialMeasure
    rw [hwd, ← integral_const_mul]
    have hint01 : IntegrableOn (fun r : ℝ => 2 * (r * ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz))) (Ioo 0 1) := by
      have h1 : IntegrableOn (fun r : ℝ => r * ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz)) (Ioo 0 1) := by
        have hcomp_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => φ (cylMap p)) (Icc 0 1 ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc 0 Lz)) :=
          hφ_c.comp hcyl_cont.continuousOn fun p hp => by
            change radSq3 (cylMap p) ≤ 1; rw [hcyl_rad]; nlinarith [hp.1.1, hp.1.2]
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hcomp_c
        have hmeas : AEStronglyMeasurable (fun r : ℝ => ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz)) (volume.restrict (Ioo 0 1)) := by
          refine hinner_int.aestronglyMeasurable.mono_ac (Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_)
          unfold radialMeasure at h0
          have hnz := (withDensity_apply_eq_zero' (by fun_prop : AEMeasurable (fun r : ℝ => ENNReal.ofReal r) (volume.restrict (Ioo 0 1)))).mp h0
          have hsub : s ∩ Ioo (0 : ℝ) 1 ⊆ ({x : ℝ | ENNReal.ofReal x ≠ 0} ∩ s) ∩ Ioo (0 : ℝ) 1 :=
            fun r hr => ⟨⟨(ENNReal.ofReal_pos.mpr hr.2.1).ne', hr.1⟩, hr.2⟩
          rw [Measure.restrict_apply hs]
          have hm_ne : MeasurableSet {x : ℝ | ENNReal.ofReal x ≠ 0} :=
            (measurableSet_eq_fun (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal r) measurable_const).compl
          rw [Measure.restrict_apply (hm_ne.inter hs)] at hnz
          exact measure_mono_null hsub hnz
        refine (integrableOn_const (C := max M 0 * (μθ.prod μz).real univ) (by simp)).mono'
          ((continuous_id.aestronglyMeasurable).mul hmeas) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [norm_mul, Real.norm_of_nonneg hr.1.le]
        have hbd_in : ‖∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz)‖ ≤ max M 0 * (μθ.prod μz).real univ := by
          refine (norm_integral_le_of_norm_le_const (C := max M 0) ?_).trans_eq (by rw [mul_comm])
          have hprod_qz : μθ.prod μz = volume.restrict (Iθ ×ˢ Iz) := by simp only [μθ, μz, Measure.prod_restrict]; rfl
          rw [hprod_qz]
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
          exact (hM (r, q) ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩).trans (le_max_left _ _)
        exact (mul_le_mul hr.2.le hbd_in (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact h1.const_mul 2
    have hsub : Ir ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
    calc (∫ r in Ir, ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz))
        ≤ ∫ r in Ir, 2 * (r * ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz)) := by
          refine integral_mono_ae hint.integral_prod_left (hint01.mono_set hsub) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hnn := hinner_nn r (hsub hr)
          nlinarith [hr.1, hnn]
      _ ≤ ∫ r in Ioo (0 : ℝ) 1, 2 * (r * ∫ q, φ (cylMap (r, q)) ∂(μθ.prod μz)) := by
          refine setIntegral_mono_set hint01 ?_ (Eventually.of_forall hsub)
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact mul_nonneg (by norm_num) (mul_nonneg hr.1.le (hinner_nn r hr))
  -- Also relate the LHS integral over `PipeFund Lz ∩ {radSq3 > 1/4}` to `∫ p in Ir × Iθ × Iz, ‖f(cylMap p)‖^3`
  have hlhs_le : (∫ x in {y : Space3 | y ∈ PipeFund Lz ∧ (1 / 4 : ℝ) < radSq3 y}, ‖f x‖ ^ 3) ≤
      ∫ p, ‖f (cylMap p)‖ ^ 3 ∂(μr.prod (μθ.prod μz)) := by
    let S : Set Space3 := {y : Space3 | y ∈ PipeFund Lz ∧ (1 / 4 : ℝ) < radSq3 y}
    have hS_meas : MeasurableSet S :=
      (fund_measurable Lz).inter (measurableSet_lt measurable_const radSq3_contDiff.continuous.measurable)
    have hS_int : Integrable (S.indicator fun x => ‖f x‖ ^ 3) (pipeMeasure Lz) :=
      (continuous_pipe_integrable (hf.continuousOn.norm.pow 3)).indicator hS_meas
    have hlhs_eq : (∫ x in S, ‖f x‖ ^ 3) = ∫ x, S.indicator (fun y => ‖f y‖ ^ 3) x ∂pipeMeasure Lz := by
      unfold pipeMeasure
      rw [integral_indicator hS_meas, Measure.restrict_restrict hS_meas, inter_eq_left.mpr fun _ h => h.1]
    rw [hlhs_eq, ← (cyl_preserving Lz).map_eq,
      integral_map (cyl_preserving Lz).measurable.aemeasurable
        ((cyl_preserving Lz).map_eq.symm ▸ hS_int.aestronglyMeasurable)]
    have hcyl_s := ((cyl_preserving Lz).integrable_comp hS_int.aestronglyMeasurable).mpr hS_int
    change (∫ p, ((S.indicator fun y => ‖f y‖ ^ 3) ∘ cylMap) p ∂cylMeasure Lz) ≤ _
    rw [integral_prod _ hcyl_s]
    have hwd : (∫ r, (∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz)) ∂radialMeasure) =
        ∫ r in Ioo (0 : ℝ) 1, r * ∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz) := by
      unfold radialMeasure
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]
    change (∫ r, (∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz)) ∂radialMeasure) ≤ _
    rw [hwd]
    have hsplit : (∫ r in Ioo (0 : ℝ) 1, r * ∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz)) =
        ∫ r in Ir, r * ∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz) := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      by_cases h1 : r ∈ Ir
      · rw [indicator_of_mem (Ioo_subset_Ioo (by norm_num) le_rfl h1), indicator_of_mem h1]
      · rw [indicator_of_notMem h1]
        by_cases h2 : r ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem h2]
          have hr_le : r ≤ 1 / 2 := by
            by_contra hgt; push_neg at hgt; exact h1 ⟨hgt, h2.2⟩
          have hzero : ∀ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) = 0 := fun q => by
            rw [indicator_of_notMem]; intro hmem
            have hlt := hmem.2; rw [hcyl_rad] at hlt; nlinarith [h2.1, hr_le]
          simp [hzero]
        · rw [indicator_of_notMem h2]
    rw [hsplit]
    obtain ⟨hf3_int, _⟩ := hpol_le (fun x => ‖f x‖ ^ 3) (hf.continuousOn.norm.pow 3) (fun _ _ => by positivity)
    rw [integral_prod _ hf3_int]
    have hint_lhs : IntegrableOn (fun r : ℝ => r * ∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz)) Ir := by
      have hmeas : AEStronglyMeasurable (fun r : ℝ => ∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz)) (volume.restrict Ir) := by
        refine hcyl_s.integral_prod_left.aestronglyMeasurable.mono_ac (Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_)
        unfold radialMeasure at h0
        have hnz := (withDensity_apply_eq_zero' (by fun_prop : AEMeasurable (fun r : ℝ => ENNReal.ofReal r) (volume.restrict (Ioo 0 1)))).mp h0
        have hsub : s ∩ Ir ⊆ ({x : ℝ | ENNReal.ofReal x ≠ 0} ∩ s) ∩ Ioo (0 : ℝ) 1 :=
          fun r hr => ⟨⟨(ENNReal.ofReal_pos.mpr (by linarith [hr.2.1])).ne', hr.1⟩, Ioo_subset_Ioo (by norm_num) le_rfl hr.2⟩
        rw [Measure.restrict_apply hs]
        have hm_ne : MeasurableSet {x : ℝ | ENNReal.ofReal x ≠ 0} :=
          (measurableSet_eq_fun (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal r) measurable_const).compl
        rw [Measure.restrict_apply (hm_ne.inter hs)] at hnz
        exact measure_mono_null hsub hnz
      refine hf3_int.integral_prod_left.mono' ((continuous_id.aestronglyMeasurable).mul hmeas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hf3_int.prod_right_ae] with r hr hfr
      have hnn : 0 ≤ ∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz) :=
        integral_nonneg fun q => by by_cases h : cylMap (r, q) ∈ S <;> simp [h, pow_nonneg (norm_nonneg _) 3]
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hr.1]) hnn)]
      have hS_pre : MeasurableSet ((fun q : ℝ × ℝ => cylMap (r, q)) ⁻¹' S) :=
        hS_meas.preimage (hcyl_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have hind_eq : (fun q => S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q))) =
          ((fun q : ℝ × ℝ => cylMap (r, q)) ⁻¹' S).indicator (fun q => ‖f (cylMap (r, q))‖ ^ 3) := by
        funext q; by_cases h : cylMap (r, q) ∈ S <;> simp [h]
      have hq_le : (∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz)) ≤
          ∫ q, ‖f (cylMap (r, q))‖ ^ 3 ∂(μθ.prod μz) := by
        rw [hind_eq]; exact integral_mono_ae (hfr.indicator hS_pre) hfr (ae_of_all _ fun q => by
          by_cases h : q ∈ (fun q : ℝ × ℝ => cylMap (r, q)) ⁻¹' S <;> simp [h, pow_nonneg (norm_nonneg _) 3])
      exact (mul_le_mul hr.2.le hq_le hnn zero_le_one).trans_eq (one_mul _)
    refine integral_mono_ae hint_lhs hf3_int.integral_prod_left ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf3_int.prod_right_ae] with r hr hfr
    have hq_le : (∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz)) ≤
        ∫ q, ‖f (cylMap (r, q))‖ ^ 3 ∂(μθ.prod μz) := by
      have hS_pre : MeasurableSet ((fun q : ℝ × ℝ => cylMap (r, q)) ⁻¹' S) :=
        hS_meas.preimage (hcyl_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have hind_eq : (fun q => S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q))) =
          ((fun q : ℝ × ℝ => cylMap (r, q)) ⁻¹' S).indicator (fun q => ‖f (cylMap (r, q))‖ ^ 3) := by
        funext q; by_cases h : cylMap (r, q) ∈ S <;> simp [h]
      rw [hind_eq]
      exact integral_mono_ae (hfr.indicator hS_pre) hfr (ae_of_all _ fun q => by
        by_cases h : q ∈ (fun q : ℝ × ℝ => cylMap (r, q)) ⁻¹' S <;> simp [h, pow_nonneg (norm_nonneg _) 3])
    calc r * ∫ q, S.indicator (fun y => ‖f y‖ ^ 3) (cylMap (r, q)) ∂(μθ.prod μz)
        ≤ 1 * ∫ q, ‖f (cylMap (r, q))‖ ^ 3 ∂(μθ.prod μz) :=
          mul_le_mul hr.2.le hq_le (integral_nonneg fun q => by by_cases h : cylMap (r, q) ∈ S <;> simp [h, pow_nonneg (norm_nonneg _) 3]) zero_le_one
      _ = ∫ q, ‖f (cylMap (r, q))‖ ^ 3 ∂(μθ.prod μz) := one_mul _
  -- Now apply `loomis_whitney_3d` on `Ir × Iθ × Iz` to `h(r, θ, z) = ‖f(cylMap(r, θ, z))‖^3`!
  let d0 : Space3 → ℝ := fun y => ‖fderivWithin ℝ g closedPipe y (basis3 0)‖
  let d1 : Space3 → ℝ := fun y => ‖fderivWithin ℝ g closedPipe y (basis3 1)‖
  let d2 : Space3 → ℝ := fun y => ‖fderivWithin ℝ g closedPipe y (basis3 2)‖
  have hd_cont (i : Fin 3) : ContinuousOn (fun y => ‖fderivWithin ℝ g closedPipe y (basis3 i)‖) closedPipe :=
    (((hg_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).norm
  have hd_eq (i : Fin 3) (y : Space3) (hy : y ∈ PipeOpen) :
      ‖fderivWithin ℝ g closedPipe y (basis3 i)‖ = |partial3 i g y| := by
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
    rfl
  let Φ0 : Space3 → ℝ := fun y => 2 * g y + d0 y + d1 y
  let Φ1 : Space3 → ℝ := fun y => (2 * Real.pi)⁻¹ * g y + d0 y + d1 y
  let Φ2 : Space3 → ℝ := fun y => Lz⁻¹ * g y + d2 y
  have hΦ0_c : ContinuousOn Φ0 closedPipe := ((hg_sm.continuousOn.const_mul 2).add (hd_cont 0)).add (hd_cont 1)
  have hΦ1_c : ContinuousOn Φ1 closedPipe := ((hg_sm.continuousOn.const_mul _).add (hd_cont 0)).add (hd_cont 1)
  have hΦ2_c : ContinuousOn Φ2 closedPipe := (hg_sm.continuousOn.const_mul _).add (hd_cont 2)
  have hΦ0_nn : ∀ y ∈ closedPipe, 0 ≤ Φ0 y := fun y _ => by dsimp only [Φ0, g, d0, d1]; positivity
  have hΦ1_nn : ∀ y ∈ closedPipe, 0 ≤ Φ1 y := fun y _ => by dsimp only [Φ1, g, d0, d1]; positivity
  have hΦ2_nn : ∀ y ∈ closedPipe, 0 ≤ Φ2 y := fun y _ => by dsimp only [Φ2, g, d2]; positivity
  obtain ⟨hh_int, _⟩ := hpol_le (fun y => ‖f y‖ ^ 3) (hf.continuousOn.norm.pow 3) (fun _ _ => by positivity)
  obtain ⟨hI0, hL0⟩ := hpol_le Φ0 hΦ0_c hΦ0_nn
  obtain ⟨hI1, hL1⟩ := hpol_le Φ1 hΦ1_c hΦ1_nn
  obtain ⟨hI2, hL2⟩ := hpol_le Φ2 hΦ2_c hΦ2_nn
  let f0 : ℝ × ℝ → ℝ := fun q => ∫ r in Ir, Φ0 (cylMap (r, q.1, q.2))
  let f1 : ℝ × ℝ → ℝ := fun q => ∫ θ in Iθ, Φ1 (cylMap (q.1, θ, q.2))
  let f2 : ℝ × ℝ → ℝ := fun q => ∫ z in Iz, Φ2 (cylMap (q.1, q.2, z))
  have hf0_int : Integrable f0 (μθ.prod μz) := hI0.integral_prod_right
  have hmp_sw := swapFirstTwo_preserving μr μθ μz
  have hI1_sw := (hmp_sw.integrable_comp hI1.aestronglyMeasurable).mpr hI1
  have hf1_int : Integrable f1 (μr.prod μz) := hI1_sw.integral_prod_right
  have hmp_as := prodAssoc_preserving μr μθ μz
  have hI2_as := (hmp_as.integrable_comp hI2.aestronglyMeasurable).mpr hI2
  have hf2_int : Integrable f2 (μr.prod μθ) := hI2_as.integral_prod_left
  -- Pointwise 1D FTC bounds in `r`, `θ`, `z`
  have hle : ∀ᵐ p ∂(μr.prod (μθ.prod μz)),
      (‖f (cylMap p)‖ ^ 3) ^ 2 ≤ f0 (p.2.1, p.2.2) * f1 (p.1, p.2.2) * f2 (p.1, p.2.1) := by
    have hprod : μr.prod (μθ.prod μz) = volume.restrict (Ir ×ˢ (Iθ ×ˢ Iz)) := by
      simp only [μr, μθ, μz, Measure.prod_restrict]; rfl
    rw [hprod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))] with p hp
    rcases p with ⟨r, θ, z⟩
    have hr_in : r ∈ Ioo (1 / 2 : ℝ) 1 := hp.1
    have hθ_in : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := hp.2.1
    have hz_in : z ∈ Ioo (0 : ℝ) Lz := hp.2.2
    -- 1. Radial FTC on `[1/2, 1]`
    have hb0 : g (cylMap (r, θ, z)) ≤ f0 (θ, z) := by
      let γ : ℝ → Space3 := fun s => cylMap (s, θ, z)
      have hγ_c : Continuous γ := hcyl_cont.comp (continuous_id.prodMk continuous_const)
      have hγ_cl : MapsTo γ (Icc (1 / 2 : ℝ) 1) closedPipe := fun s hs => by
        change radSq3 (cylMap (s, θ, z)) ≤ 1; rw [hcyl_rad]; nlinarith [hs.1, hs.2]
      have hγ_der (s : ℝ) : HasDerivAt γ (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) s := by
        have he : γ = fun s : ℝ => z • basis3 2 + s • (Real.cos θ • basis3 0 + Real.sin θ • basis3 1) := by
          funext s; ext i; fin_cases i <;> simp [γ, cylMap, cylPt, mkSpace3, basis3]
        rw [he]; simpa [one_smul] using ((hasDerivAt_id' s).smul_const (Real.cos θ • basis3 0 + Real.sin θ • basis3 1)).const_add (z • basis3 2)
      let gp : ℝ → ℝ := fun s => Real.cos θ * partial3 0 g (γ s) + Real.sin θ * partial3 1 g (γ s)
      have hgd (s : ℝ) (hs : s ∈ Ir) : HasDerivAt (g ∘ γ) (gp s) s := by
        have hpo : γ s ∈ PipeOpen := by change radSq3 (cylMap (s, θ, z)) < 1; rw [hcyl_rad]; nlinarith [hs.1, hs.2]
        have hfd := ((hg_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hpo)).differentiableAt (by simp)
        refine (hfd.hasFDerivAt.comp_hasDerivAt s (hγ_der s)).congr_deriv ?_
        simp only [map_add, map_smul, smul_eq_mul, partial3, gp]
      have hgp_le (s : ℝ) (hs : s ∈ Ir) : |gp s| ≤ d0 (γ s) + d1 (γ s) := by
        have hpo : γ s ∈ PipeOpen := by change radSq3 (cylMap (s, θ, z)) < 1; rw [hcyl_rad]; nlinarith [hs.1, hs.2]
        dsimp only [d0, d1]; rw [hd_eq 0 _ hpo, hd_eq 1 _ hpo]
        calc |Real.cos θ * partial3 0 g (γ s) + Real.sin θ * partial3 1 g (γ s)|
            ≤ |Real.cos θ * partial3 0 g (γ s)| + |Real.sin θ * partial3 1 g (γ s)| := abs_add_le _ _
          _ = |Real.cos θ| * |partial3 0 g (γ s)| + |Real.sin θ| * |partial3 1 g (γ s)| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |partial3 0 g (γ s)| + 1 * |partial3 1 g (γ s)| :=
              add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
          _ = |partial3 0 g (γ s)| + |partial3 1 g (γ s)| := by ring
      have hgp_int : IntegrableOn gp Ir := by
        let gp_cl : ℝ → ℝ := fun s => Real.cos θ * (fderivWithin ℝ g closedPipe (γ s) (basis3 0)) +
            Real.sin θ * (fderivWithin ℝ g closedPipe (γ s) (basis3 1))
        have hc : ContinuousOn gp_cl (Icc (1 / 2 : ℝ) 1) :=
          (continuousOn_const.mul ((((hg_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply
            contDiffOn_const).continuousOn).comp hγ_c.continuousOn hγ_cl)).add
          (continuousOn_const.mul ((((hg_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply
            contDiffOn_const).continuousOn).comp hγ_c.continuousOn hγ_cl))
        refine (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self |>.congr_fun (fun s hs => ?_) measurableSet_Ioo
        have hpo : γ s ∈ PipeOpen := by change radSq3 (cylMap (s, θ, z)) < 1; rw [hcyl_rad]; nlinarith [hs.1, hs.2]
        have hfw := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 0))
          (fderivWithin_of_mem_nhds (s := closedPipe) (f := g)
            (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hpo) open_sub_closed))
        have hfw1 := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 1))
          (fderivWithin_of_mem_nhds (s := closedPipe) (f := g)
            (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hpo) open_sub_closed))
        dsimp only [gp_cl, gp, partial3]; rw [hfw, hfw1]
      have hftc := abs_le_avg_add_integral_deriv (by norm_num : (1 / 2 : ℝ) < 1)
        (hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl) hgd hgp_int (Ioo_subset_Icc_self hr_in)
      rw [show ((1 : ℝ) - 1 / 2)⁻¹ = 2 by norm_num, abs_of_nonneg (sq_nonneg _)] at hftc
      have hi1 : IntegrableOn (fun s => 2 * g (γ s)) Ir :=
        (((hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl).const_mul 2).integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun s => d0 (γ s) + d1 (γ s)) Ir :=
        ((((hd_cont 0).comp hγ_c.continuousOn hγ_cl).add ((hd_cont 1).comp hγ_c.continuousOn hγ_cl)).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hgp_abs : IntegrableOn (fun s => |gp s|) Ir := by
        change Integrable (fun s => |gp s|) (volume.restrict Ir); simpa only [Real.norm_eq_abs] using hgp_int.norm
      have h1 : 2 * ∫ s in Ir, |g (γ s)| = ∫ s in Ir, 2 * g (γ s) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by rw [abs_of_nonneg (sq_nonneg _)]
      have h2 : (∫ s in Ir, |gp s|) ≤ ∫ s in Ir, (d0 (γ s) + d1 (γ s)) :=
        integral_mono_ae hgp_abs hi2 (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hgp_le s hs)
      have h3 : (∫ s in Ir, 2 * g (γ s)) + ∫ s in Ir, (d0 (γ s) + d1 (γ s)) = f0 (θ, z) := by
        rw [← integral_add hi1 hi2]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by dsimp only [Φ0, γ]; ring
      change g (γ r) ≤ f0 (θ, z); rw [← h3]
      dsimp only [Function.comp_apply] at hftc
      have hftc' : g (γ r) ≤ (2 * ∫ s in Ir, |g (γ s)|) + ∫ s in Ir, |gp s| := hftc
      linarith only [hftc', h1, h2]
    -- 2. Angular FTC on `[0, 2π]`
    have hb1 : g (cylMap (r, θ, z)) ≤ f1 (r, z) := by
      let γ : ℝ → Space3 := fun s => cylMap (r, s, z)
      have hγ_c : Continuous γ := hcyl_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      have hγ_open : ∀ s : ℝ, γ s ∈ PipeOpen := fun s => by
        change radSq3 (cylMap (r, s, z)) < 1; rw [hcyl_rad]; nlinarith [hr_in.1, hr_in.2]
      have hγ_cl : MapsTo γ (Icc (0 : ℝ) (2 * Real.pi)) closedPipe := fun s _ => open_sub_closed (hγ_open s)
      have hγ_der (s : ℝ) : HasDerivAt γ ((-(r * Real.sin s)) • basis3 0 + (r * Real.cos s) • basis3 1) s := by
        have he : γ = fun s : ℝ => (r * Real.cos s) • basis3 0 + (r * Real.sin s) • basis3 1 + z • basis3 2 := by
          funext s; ext i; fin_cases i <;> simp [γ, cylMap, cylPt, mkSpace3, basis3]
        rw [he]
        have h0 := ((Real.hasDerivAt_cos s).const_mul r).smul_const (basis3 0)
        have h1 := ((Real.hasDerivAt_sin s).const_mul r).smul_const (basis3 1)
        refine ((h0.add h1).add_const (z • basis3 2)).congr_deriv ?_; ring_nf
      let gp : ℝ → ℝ := fun s => -(r * Real.sin s) * partial3 0 g (γ s) + (r * Real.cos s) * partial3 1 g (γ s)
      have hgd (s : ℝ) (_ : s ∈ Iθ) : HasDerivAt (g ∘ γ) (gp s) s := by
        have hfd := ((hg_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds (hγ_open s))).differentiableAt (by simp)
        refine (hfd.hasFDerivAt.comp_hasDerivAt s (hγ_der s)).congr_deriv ?_
        simp only [map_add, map_smul, smul_eq_mul, partial3, gp]
      have hgp_le (s : ℝ) : |gp s| ≤ d0 (γ s) + d1 (γ s) := by
        dsimp only [d0, d1]; rw [hd_eq 0 _ (hγ_open s), hd_eq 1 _ (hγ_open s)]
        have hr0 : 0 ≤ r := by linarith [hr_in.1]
        have hr1 : r ≤ 1 := hr_in.2.le
        have hsin : |-(r * Real.sin s)| ≤ 1 := by
          rw [abs_neg, abs_mul, abs_of_nonneg hr0]
          exact (mul_le_mul hr1 (Real.abs_sin_le_one s) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hcos : |r * Real.cos s| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hr0]
          exact (mul_le_mul hr1 (Real.abs_cos_le_one s) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        calc |-(r * Real.sin s) * partial3 0 g (γ s) + (r * Real.cos s) * partial3 1 g (γ s)|
            ≤ |-(r * Real.sin s) * partial3 0 g (γ s)| + |(r * Real.cos s) * partial3 1 g (γ s)| := abs_add_le _ _
          _ = |-(r * Real.sin s)| * |partial3 0 g (γ s)| + |r * Real.cos s| * |partial3 1 g (γ s)| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |partial3 0 g (γ s)| + 1 * |partial3 1 g (γ s)| :=
              add_le_add (mul_le_mul_of_nonneg_right hsin (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hcos (abs_nonneg _))
          _ = |partial3 0 g (γ s)| + |partial3 1 g (γ s)| := by ring
      have hgp_int : IntegrableOn gp Iθ := by
        let gp_cl : ℝ → ℝ := fun s => -(r * Real.sin s) * (fderivWithin ℝ g closedPipe (γ s) (basis3 0)) +
            (r * Real.cos s) * (fderivWithin ℝ g closedPipe (γ s) (basis3 1))
        have hc : ContinuousOn gp_cl (Icc (0 : ℝ) (2 * Real.pi)) :=
          ((by fun_prop : Continuous fun s => -(r * Real.sin s)).continuousOn.mul
            ((((hg_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply
              contDiffOn_const).continuousOn).comp hγ_c.continuousOn hγ_cl)).add
          ((by fun_prop : Continuous fun s => r * Real.cos s).continuousOn.mul
            ((((hg_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply
              contDiffOn_const).continuousOn).comp hγ_c.continuousOn hγ_cl))
        refine (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self |>.congr_fun (fun s _ => ?_) measurableSet_Ioo
        have hfw := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 0))
          (fderivWithin_of_mem_nhds (s := closedPipe) (f := g)
            (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (hγ_open s)) open_sub_closed))
        have hfw1 := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 1))
          (fderivWithin_of_mem_nhds (s := closedPipe) (f := g)
            (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (hγ_open s)) open_sub_closed))
        dsimp only [gp_cl, gp, partial3]; rw [hfw, hfw1]
      have hftc := abs_le_avg_add_integral_deriv (by positivity : (0 : ℝ) < 2 * Real.pi)
        (hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl) hgd hgp_int (Ioo_subset_Icc_self hθ_in)
      rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hftc
      have hi1 : IntegrableOn (fun s => (2 * Real.pi)⁻¹ * g (γ s)) Iθ :=
        (((hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl).const_mul _).integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun s => d0 (γ s) + d1 (γ s)) Iθ :=
        ((((hd_cont 0).comp hγ_c.continuousOn hγ_cl).add ((hd_cont 1).comp hγ_c.continuousOn hγ_cl)).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hgp_abs : IntegrableOn (fun s => |gp s|) Iθ := by
        change Integrable (fun s => |gp s|) (volume.restrict Iθ); simpa only [Real.norm_eq_abs] using hgp_int.norm
      have h1 : (2 * Real.pi)⁻¹ * ∫ s in Iθ, |g (γ s)| = ∫ s in Iθ, (2 * Real.pi)⁻¹ * g (γ s) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by rw [abs_of_nonneg (sq_nonneg _)]
      have h2 : (∫ s in Iθ, |gp s|) ≤ ∫ s in Iθ, (d0 (γ s) + d1 (γ s)) :=
        integral_mono_ae hgp_abs hi2 (ae_of_all _ fun s => hgp_le s)
      have h3 : (∫ s in Iθ, (2 * Real.pi)⁻¹ * g (γ s)) + ∫ s in Iθ, (d0 (γ s) + d1 (γ s)) = f1 (r, z) := by
        rw [← integral_add hi1 hi2]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by dsimp only [Φ1, γ]; ring
      change g (γ θ) ≤ f1 (r, z); rw [← h3]
      dsimp only [Function.comp_apply] at hftc
      have hftc' : g (γ θ) ≤ ((2 * Real.pi)⁻¹ * ∫ s in Iθ, |g (γ s)|) + ∫ s in Iθ, |gp s| := hftc
      linarith only [hftc', h1, h2]
    -- 3. Axial FTC on `[0, Lz]`
    have hb2 : g (cylMap (r, θ, z)) ≤ f2 (r, θ) := by
      have hpo : cylMap (r, θ, z) ∈ PipeOpen := by change radSq3 (cylMap (r, θ, z)) < 1; rw [hcyl_rad]; nlinarith [hr_in.1, hr_in.2]
      let γ : ℝ → Space3 := fun s => cylMap (r, θ, s)
      have hγ_c : Continuous γ := hcyl_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hγ_open (s : ℝ) : γ s ∈ PipeOpen := hpo
      have hγ_cl : MapsTo γ (Icc 0 Lz) closedPipe := fun s _ => open_sub_closed (hγ_open s)
      have hγ_der (s : ℝ) : HasDerivAt γ (basis3 2) s := by
        have he : γ = fun s => mkSpace3 (r * Real.cos θ) (r * Real.sin θ) 0 + s • basis3 2 := by
          funext s; ext c; fin_cases c <;> simp [γ, cylMap, cylPt, mkSpace3, basis3]
        rw [he]; simpa using ((hasDerivAt_id' s).smul_const (basis3 2)).const_add (mkSpace3 (r * Real.cos θ) (r * Real.sin θ) 0)
      have hgd (s : ℝ) (_ : s ∈ Iz) : HasDerivAt (g ∘ γ) (partial3 2 g (γ s)) s := by
        have hfd := ((hg_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds (hγ_open s))).differentiableAt (by simp)
        exact hfd.hasFDerivAt.comp_hasDerivAt s (hγ_der s)
      have hgp_int : IntegrableOn (fun s => partial3 2 g (γ s)) Iz := by
        let d2c : Space3 → ℝ := fun y => fderivWithin ℝ g closedPipe y (basis3 2)
        have hc : ContinuousOn d2c closedPipe :=
          ((hg_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        refine ((hc.comp hγ_c.continuousOn hγ_cl).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self |>.congr_fun
          (fun s _ => congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 2))
            (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (hγ_open s)) open_sub_closed)))
          measurableSet_Ioo
      have hftc := abs_le_avg_add_integral_deriv hL (hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl)
        hgd hgp_int (Ioo_subset_Icc_self hz_in)
      rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hftc
      have hi1 : IntegrableOn (fun s => Lz⁻¹ * g (γ s)) Iz :=
        (((hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl).const_mul Lz⁻¹).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun s => d2 (γ s)) Iz :=
        (((hd_cont 2).comp hγ_c.continuousOn hγ_cl).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have h1 : Lz⁻¹ * ∫ s in Iz, |g (γ s)| = ∫ s in Iz, Lz⁻¹ * g (γ s) := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by rw [abs_of_nonneg (sq_nonneg _)]
      have h2 : (∫ s in Iz, |partial3 2 g (γ s)|) = ∫ s in Iz, d2 (γ s) :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ => (hd_eq 2 _ (hγ_open s)).symm
      have h3 : (∫ s in Iz, Lz⁻¹ * g (γ s)) + ∫ s in Iz, d2 (γ s) = f2 (r, θ) := by
        rw [← integral_add hi1 hi2]
      change g (γ z) ≤ f2 (r, θ); rw [← h3]
      dsimp only [Function.comp_apply] at hftc
      have hftc' : g (γ z) ≤ (Lz⁻¹ * ∫ s in Iz, |g (γ s)|) + ∫ s in Iz, |partial3 2 g (γ s)| := hftc
      linarith only [hftc', h1, h2]
    have hg0 : 0 ≤ g (cylMap (r, θ, z)) := sq_nonneg _
    have hsq : (‖f (cylMap (r, θ, z))‖ ^ 3) ^ 2 = g (cylMap (r, θ, z)) * g (cylMap (r, θ, z)) * g (cylMap (r, θ, z)) := by
      dsimp only [g]; ring
    rw [hsq]
    exact mul_le_mul (mul_le_mul hb0 hb1 hg0 (hg0.trans hb0)) hb2 hg0 (mul_nonneg (hg0.trans hb0) (hg0.trans hb1))
  have hlw := loomis_whitney_3d hh_int hf0_int hf1_int hf2_int
    (ae_of_all _ fun q => integral_nonneg fun s => by
      by_cases hs : s ∈ Ir
      · exact hΦ0_nn _ (by change radSq3 (cylMap (s, q.1, q.2)) ≤ 1; rw [hcyl_rad]; nlinarith [hs.1, hs.2])
      · exact by dsimp only [Φ0, g, d0, d1]; positivity)
    (ae_of_all _ fun q => integral_nonneg fun s => by dsimp only [Φ1, g, d0, d1]; positivity)
    (ae_of_all _ fun q => integral_nonneg fun s => by dsimp only [Φ2, g, d2]; positivity)
    hle
  -- Bound `∫ f0, ∫ f1, ∫ f2` using `hL0, hL1, hL2` and Cauchy–Schwarz on `PipeFund Lz`
  have hf0_le : (∫ q, f0 q ∂(μθ.prod μz)) ≤ 2 * ∫ x in PipeFund Lz, Φ0 x := by
    rw [← integral_prod_symm _ hI0]; exact hL0
  have hf1_le : (∫ q, f1 q ∂(μr.prod μz)) ≤ 2 * ∫ x in PipeFund Lz, Φ1 x := by
    have h1 := (integral_prod_symm _ hI1_sw).symm
    have h2 := hmp_sw.integral_comp (swapFirstTwo ℝ ℝ ℝ).measurableEmbedding (fun p => Φ1 (cylMap p))
    exact (h1.trans (by dsimp only [Function.comp_apply] at h2 ⊢; exact h2)).le.trans hL1
  have hf2_le : (∫ q, f2 q ∂(μr.prod μθ)) ≤ 2 * ∫ x in PipeFund Lz, Φ2 x := by
    have h1 := (integral_prod _ hI2_as).symm
    have h2 := hmp_as.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding (fun p => Φ2 (cylMap p))
    exact (h1.trans (by dsimp only [Function.comp_apply] at h2 ⊢; exact h2)).le.trans hL2
  have hf_m2 : MemLp f 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hf.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.continuousOn.norm.pow 2))
  have hi_f2 : Integrable (fun x => ‖f x‖ ^ 2) (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm hf_m2.aestronglyMeasurable).mp hf_m2
  set P := normL2Pipe Lz f * normH1Pipe Lz f
  have hP_nn : 0 ≤ P := mul_nonneg ENNReal.toReal_nonneg (normH1Pipe_nonneg _ _)
  have hg_bd : (∫ x in PipeFund Lz, g x) ≤ P := by
    change (∫ x, ‖f x‖ ^ 2 ∂pipeMeasure Lz) ≤ _
    rw [← normL2Pipe_sq_eq_integral hf_m2, sq]
    exact mul_le_mul_of_nonneg_left (normL2Pipe_le_normH1Pipe f) ENNReal.toReal_nonneg
  have hdi_bd (i : Fin 3) : (∫ x in PipeFund Lz, ‖fderivWithin ℝ g closedPipe x (basis3 i)‖) ≤ 2 * P := by
    have heq : (∫ x in PipeFund Lz, ‖fderivWithin ℝ g closedPipe x (basis3 i)‖) =
        ∫ x in PipeFund Lz, |partial3 i g x| :=
      setIntegral_congr_fun (fund_measurable Lz) fun x hx => hd_eq i x hx.1
    rw [heq]
    have hi_lhs : Integrable (fun x => |partial3 i g x|) (pipeMeasure Lz) := by
      simpa only [Real.norm_eq_abs] using (smooth_partial_integrable hg_sm i).norm
    have hpi_wk := pipe_classical_partial_le_grad hL hf hp i
    have hi_d2 : Integrable (fun x => ‖partial3 i f x‖ ^ 2) (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm hpi_wk.1.2.1.aestronglyMeasurable).mp hpi_wk.1.2.1
    have hcs := integral_sqrt_mul_le hi_f2 hi_d2 (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => sq_nonneg _)
    have hdg_le : ∀ x ∈ PipeOpen, |partial3 i g x| ≤ 2 * ‖f x‖ * ‖partial3 i f x‖ := by
      intro x hx
      have hfd := ((hf.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
      have he : g = fun y => inner ℝ (f y) (f y) := funext fun y => (real_inner_self_eq_norm_sq _).symm
      have hder : partial3 i g x = 2 * inner ℝ (f x) (partial3 i f x) := by
        unfold partial3; rw [he]
        have h1 : HasFDerivAt (fun y => inner ℝ (f y) (f y))
            (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x)) x := by
          have hi := hfd.hasFDerivAt.inner ℝ hfd.hasFDerivAt
          refine hi.congr_fderiv ?_; ext v; simp [real_inner_comm]; ring
        rw [h1.fderiv]; simp [innerSL_apply_apply]
      rw [hder, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |inner ℝ (f x) (partial3 i f x)|
          ≤ 2 * (‖f x‖ * ‖partial3 i f x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ = 2 * ‖f x‖ * ‖partial3 i f x‖ := by ring
    have hpt : ∀ᵐ x ∂pipeMeasure Lz, |partial3 i g x| ≤ 2 * (Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖partial3 i f x‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      exact (hdg_le x hx.1).trans_eq (by ring)
    have hrhs_int : Integrable (fun x => 2 * (Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖partial3 i f x‖ ^ 2))) (pipeMeasure Lz) :=
      ((memLp_sqrt_two' hi_f2 (ae_of_all _ fun _ => sq_nonneg _)).integrable_mul
        (memLp_sqrt_two' hi_d2 (ae_of_all _ fun _ => sq_nonneg _))).const_mul 2
    have hmono := (integral_mono_ae hi_lhs hrhs_int hpt).trans_eq (integral_const_mul 2 _)
    refine hmono.trans ((mul_le_mul_of_nonneg_left hcs (by norm_num)).trans ?_)
    have hs1 : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂pipeMeasure Lz) = normL2Pipe Lz f := by
      rw [← normL2Pipe_sq_eq_integral hf_m2, Real.sqrt_sq (show 0 ≤ normL2Pipe Lz f from ENNReal.toReal_nonneg)]
    have hs2 : Real.sqrt (∫ x, ‖partial3 i f x‖ ^ 2 ∂pipeMeasure Lz) ≤ normH1Pipe Lz f := by
      rw [← normL2Pipe_sq_eq_integral hpi_wk.1.2.1, Real.sqrt_sq (show 0 ≤ normL2Pipe Lz (partial3 i f) from ENNReal.toReal_nonneg)]
      exact hpi_wk.2.trans (normGradL2Pipe_le_normH1Pipe f)
    rw [hs1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 ENNReal.toReal_nonneg) (by norm_num)
  have hpi_ge1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hi_g : Integrable g (pipeMeasure Lz) := continuous_pipe_integrable hg_sm.continuousOn
  have hi_d (i : Fin 3) : Integrable (fun x => ‖fderivWithin ℝ g closedPipe x (basis3 i)‖) (pipeMeasure Lz) :=
    continuous_pipe_integrable (hd_cont i)
  have hB0 : (∫ q, f0 q ∂(μθ.prod μz)) ≤ (12 + 2 * Lz⁻¹) * P := by
    refine hf0_le.trans ?_
    have heq : (∫ x in PipeFund Lz, Φ0 x) = 2 * (∫ x in PipeFund Lz, g x) +
        (∫ x in PipeFund Lz, ‖fderivWithin ℝ g closedPipe x (basis3 0)‖) +
        ∫ x in PipeFund Lz, ‖fderivWithin ℝ g closedPipe x (basis3 1)‖ := by
      have h1 := integral_add ((hi_g.const_mul 2).add (hi_d 0)) (hi_d 1)
      have h2 := integral_add (hi_g.const_mul 2) (hi_d 0)
      have h3 := integral_const_mul (2 : ℝ) g (μ := pipeMeasure Lz)
      exact h1.trans (by dsimp only [Pi.add_apply]; rw [h2, h3]; rfl)
    rw [heq]
    have h0 := hdi_bd 0; have h1 := hdi_bd 1
    have hnn : 0 ≤ 2 * Lz⁻¹ * P := by positivity
    linarith only [hg_bd, h0, h1, hnn]
  have hB1 : (∫ q, f1 q ∂(μr.prod μz)) ≤ (12 + 2 * Lz⁻¹) * P := by
    refine hf1_le.trans ?_
    have heq : (∫ x in PipeFund Lz, Φ1 x) = (2 * Real.pi)⁻¹ * (∫ x in PipeFund Lz, g x) +
        (∫ x in PipeFund Lz, ‖fderivWithin ℝ g closedPipe x (basis3 0)‖) +
        ∫ x in PipeFund Lz, ‖fderivWithin ℝ g closedPipe x (basis3 1)‖ := by
      have h1 := integral_add ((hi_g.const_mul (2 * Real.pi)⁻¹).add (hi_d 0)) (hi_d 1)
      have h2 := integral_add (hi_g.const_mul (2 * Real.pi)⁻¹) (hi_d 0)
      have h3 := integral_const_mul (2 * Real.pi)⁻¹ g (μ := pipeMeasure Lz)
      exact h1.trans (by dsimp only [Pi.add_apply]; rw [h2, h3]; rfl)
    rw [heq]
    have h1 : (2 * Real.pi)⁻¹ * (∫ x in PipeFund Lz, g x) ≤ P :=
      (mul_le_mul_of_nonneg_left hg_bd (by positivity)).trans (mul_le_of_le_one_left hP_nn hpi_ge1)
    have h0 := hdi_bd 0; have h2 := hdi_bd 1
    have hnn : 0 ≤ 2 * Lz⁻¹ * P := by positivity
    linarith only [h1, h0, h2, hnn, hP_nn]
  have hB2 : (∫ q, f2 q ∂(μr.prod μθ)) ≤ (12 + 2 * Lz⁻¹) * P := by
    refine hf2_le.trans ?_
    have heq : (∫ x in PipeFund Lz, Φ2 x) = Lz⁻¹ * (∫ x in PipeFund Lz, g x) +
        ∫ x in PipeFund Lz, ‖fderivWithin ℝ g closedPipe x (basis3 2)‖ := by
      have h1 := integral_add (hi_g.const_mul Lz⁻¹) (hi_d 2)
      have h2 := integral_const_mul Lz⁻¹ g (μ := pipeMeasure Lz)
      exact h1.trans (by rw [h2]; rfl)
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hg_bd (inv_nonneg.mpr hL.le)
    have h2 := hdi_bd 2; linarith only [h1, h2, hP_nn]
  have hr := hlhs_le.trans (hlw.trans (mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt hB0) (Real.sqrt_le_sqrt hB1)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt hB2) (Real.sqrt_nonneg _) (by positivity)))
  refine hr.trans_eq ?_
  have ha (x : ℝ) (hx : 0 ≤ x) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
    rcases hx.eq_or_lt with rfl | hpos
    · norm_num
    · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
  calc Real.sqrt ((12 + 2 * Lz⁻¹) * P) * Real.sqrt ((12 + 2 * Lz⁻¹) * P) * Real.sqrt ((12 + 2 * Lz⁻¹) * P)
      = ((12 + 2 * Lz⁻¹) * P) ^ (1 / 2 : ℝ) * ((12 + 2 * Lz⁻¹) * P) ^ (1 / 2 : ℝ) * ((12 + 2 * Lz⁻¹) * P) ^ (1 / 2 : ℝ) := by
          simp only [Real.sqrt_eq_rpow]
    _ = ((12 + 2 * Lz⁻¹) * P) ^ (3 / 2 : ℝ) := ha _ (by positivity)
    _ = (12 + 2 * Lz⁻¹) ^ (3 / 2 : ℝ) * P ^ (3 / 2 : ℝ) := Real.mul_rpow (by positivity) hP_nn

/-- Explicit constant for full-pipe 3D `L³` Gagliardo–Nirenberg (no zero-BC needed). -/
def pipeL3Const (Lz : ℝ) : ℝ := 128 * (12 + 2 * Lz⁻¹)

/-- Full-pipe 3D Gagliardo–Nirenberg `‖f‖_{L³(Ω_L)}² ≤ pipeL3Const Lz * ‖f‖_{L²(Ω_L)} * ‖f‖_{H¹(Ω_L)}`
for ANY smooth `Lz`-periodic vector field `f` on `closedPipe` (NO boundary condition required!). -/
theorem pipe_L3_sq_le_L2_H1 {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    MemLp f 3 (pipeMeasure Lz) ∧
    normLpPipe Lz 3 f ^ 2 ≤ pipeL3Const Lz * (normL2Pipe Lz f * normH1Pipe Lz f) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hf_m3 : MemLp f 3 (pipeMeasure Lz) := by
    have hmeas : AEStronglyMeasurable f (pipeMeasure Lz) :=
      (hf.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    obtain ⟨M, hM⟩ := (compactPipe_isCompact Lz).bddAbove_image ((hf.continuousOn.mono fun _ h => h.1).norm)
    refine MemLp.of_bound hmeas (max M 0) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact (hM (mem_image_of_mem _ (pipeFund_subset_compactPipe Lz hx))).trans (le_max_left _ _)
  refine ⟨hf_m3, ?_⟩
  let f_in : Space3 → F := fun x => (1 - radSq3 x) • f x
  have hcut_sm : ContDiff ℝ ∞ (fun x : Space3 => 1 - radSq3 x) := contDiff_const.sub radSq3_contDiff
  have hfin_sm : ContDiffOn ℝ ∞ f_in closedPipe := hcut_sm.contDiffOn.smul hf
  have hfin_per : ∀ x ∈ PipeOpen, f_in (shiftZ Lz x) = f_in x := fun x hx => by
    dsimp only [f_in]; rw [hp x hx]; simp [radSq3, shiftZ, mkSpace3]
  have hfin_wall : ∀ x, radSq3 x = 1 → f_in x = 0 := fun x hx => by dsimp only [f_in]; rw [hx, sub_self, zero_smul]
  -- Compare `normL2Pipe Lz f_in ≤ normL2Pipe Lz f` and `normH1Pipe Lz f_in ≤ 5 * normH1Pipe Lz f`
  have hf_m2 : MemLp f 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hf.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.continuousOn.norm.pow 2))
  have hfin_m2 : MemLp f_in 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hfin_sm.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hfin_sm.continuousOn.norm.pow 2))
  have hfin_L2 : normL2Pipe Lz f_in ≤ normL2Pipe Lz f := by
    apply le_of_sq_le_sq _ (show 0 ≤ normL2Pipe Lz f from ENNReal.toReal_nonneg)
    have hsq1 := normL2Pipe_sq_eq_integral hfin_m2
    have hsq2 := normL2Pipe_sq_eq_integral hf_m2
    rw [hsq1, hsq2]
    refine integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm hfin_m2.aestronglyMeasurable).mp hfin_m2)
      ((memLp_two_iff_integrable_sq_norm hf_m2.aestronglyMeasurable).mp hf_m2) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    dsimp only [f_in]; rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ 1 - radSq3 x by unfold radSq3; linarith [hx.1])]
    have h1 : 1 - radSq3 x ≤ 1 := by unfold radSq3; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h2 : (1 - radSq3 x) * ‖f x‖ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [one_mul] at h2
    exact pow_le_pow_left₀ (mul_nonneg (show 0 ≤ 1 - radSq3 x by unfold radSq3; linarith [hx.1]) (norm_nonneg _)) h2 2
  have hfin_H1 : normH1Pipe Lz f_in ≤ 5 * normH1Pipe Lz f := by
    have hpart (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i f_in) ≤
        normL2Pipe Lz (partial3 i f) + 2 * normL2Pipe Lz f := by
      have hwk_in := pipe_classical_partial_le_grad hL hfin_sm hfin_per i
      have hwk_f := pipe_classical_partial_le_grad hL hf hp i
      have hwd_in : weakDerivPipe Lz i f_in =ᵐ[pipeMeasure Lz] partial3 i f_in := by
        have hspec : HasWeakDerivPipe Lz i f_in (weakDerivPipe Lz i f_in) := by
          rw [weakDerivPipe, dite_eq_left ⟨_, hwk_in.1⟩]
          exact (⟨_, hwk_in.1⟩ : ∃ g, HasWeakDerivPipe Lz i f_in g).choose_spec
        exact weak_unique hL hspec hwk_in.1
      rw [normL2Pipe_congr_ae hwd_in]
      have hpt : ∀ᵐ x ∂pipeMeasure Lz, ‖partial3 i f_in x‖ ≤ ‖partial3 i f x‖ + 2 * ‖f x‖ := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        have hd1 := hcut_sm.differentiable (by simp) x
        have hd2 := ((hf.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
        have hder : partial3 i f_in x = (1 - radSq3 x) • partial3 i f x + partial3 i (fun y => 1 - radSq3 y) x • f x := by
          unfold partial3 f_in
          rw [fderiv_fun_smul hd1 hd2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        have hcut_d : |partial3 i (fun y => 1 - radSq3 y) x| ≤ 2 := by
          have hx0 : |x 0| ≤ 1 := by
            have : x 0 ^ 2 ≤ 1 := by linarith [hx.1, sq_nonneg (x 1)]
            exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          have hx1 : |x 1| ≤ 1 := by
            have : x 1 ^ 2 ≤ 1 := by linarith [hx.1, sq_nonneg (x 0)]
            exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          have hfd_r : fderiv ℝ (fun y : Space3 => 1 - (y 0 ^ 2 + y 1 ^ 2)) x =
              -((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) +
                (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ)) := by
            have h0 : HasFDerivAt (fun y : Space3 => y 0 ^ 2)
                ((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ)) x := by
              simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).hasFDerivAt.pow 2
            have h1 : HasFDerivAt (fun y : Space3 => y 1 ^ 2)
                ((2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ)) x := by
              simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).hasFDerivAt.pow 2
            exact ((hasFDerivAt_const (1 : ℝ) x).sub (h0.add h1)).fderiv.trans (by simp)
          unfold partial3 radSq3; rw [hfd_r]
          fin_cases i
          · simp [basis3, abs_mul]; linarith
          · simp [basis3, abs_mul]; linarith
          · simp [basis3]
        rw [hder]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ 1 - radSq3 x by unfold radSq3; linarith [hx.1])]
          have h1 : 1 - radSq3 x ≤ 1 := by unfold radSq3; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hcut_d (norm_nonneg _)
      have htri : normL2Pipe Lz (partial3 i f_in) ≤ normL2Pipe Lz (fun x => ‖partial3 i f x‖ + 2 * ‖f x‖) := by
        unfold normL2Pipe normLpPipe
        refine ENNReal.toReal_mono (MemLp.eLpNorm_ne_top (hwk_f.1.2.1.norm.add (hf_m2.norm.const_mul 2))) ?_
        exact eLpNorm_mono_ae hwk_in.1.2.1.aestronglyMeasurable (hpt.mono fun x hx => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hx)
      have hsum_lp : normL2Pipe Lz (fun x => ‖partial3 i f x‖ + 2 * ‖f x‖) ≤
          normL2Pipe Lz (partial3 i f) + 2 * normL2Pipe Lz f := by
        have h1 := norm_add_le (hwk_f.1.2.1.norm.toLp (fun x => ‖partial3 i f x‖))
          ((hf_m2.norm.const_mul 2).toLp (fun x => 2 * ‖f x‖))
        have hlp_eq : ‖hwk_f.1.2.1.norm.toLp (fun x => ‖partial3 i f x‖) +
            (hf_m2.norm.const_mul 2).toLp (fun x => 2 * ‖f x‖)‖ =
            normL2Pipe Lz (fun x => ‖partial3 i f x‖ + 2 * ‖f x‖) := by
          rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_add (hwk_f.1.2.1.norm.toLp (fun x => ‖partial3 i f x‖))
            ((hf_m2.norm.const_mul 2).toLp (fun x => 2 * ‖f x‖)),
            hwk_f.1.2.1.norm.coeFn_toLp, (hf_m2.norm.const_mul 2).coeFn_toLp] with x ha hb hc
          rw [ha, Pi.add_apply, hb, hc]
        rw [hlp_eq, Lp.norm_toLp _ hwk_f.1.2.1.norm, Lp.norm_toLp _ (hf_m2.norm.const_mul 2)] at h1
        have hn1 : normL2Pipe Lz (fun x => ‖partial3 i f x‖) = normL2Pipe Lz (partial3 i f) := by
          unfold normL2Pipe normLpPipe; rw [eLpNorm_norm _ hwk_f.1.2.1.aestronglyMeasurable]
        have hn2 : normL2Pipe Lz (fun x => 2 * ‖f x‖) = 2 * normL2Pipe Lz f := by
          have : (fun x => 2 * ‖f x‖) = (2 : ℝ) • (fun x => ‖f x‖) := funext fun _ => rfl
          unfold normL2Pipe normLpPipe; rw [this, eLpNorm_const_smul, ENNReal.toReal_mul,
            Real.enorm_eq_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), eLpNorm_norm _ hf_m2.aestronglyMeasurable]
        change normL2Pipe Lz (fun x => ‖partial3 i f x‖ + 2 * ‖f x‖) ≤ _
        rw [← hn1, ← hn2]; exact h1
      exact htri.trans hsum_lp
    have hgrad_sq : normGradL2Pipe Lz f_in ^ 2 ≤ 24 * normH1Pipe Lz f ^ 2 := by
      unfold normGradL2Pipe; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hterm (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i f_in) ^ 2 ≤
          2 * normL2Pipe Lz (partial3 i f) ^ 2 + 8 * normL2Pipe Lz f ^ 2 := by
        have h1 := hpart i
        have h2 : normL2Pipe Lz (weakDerivPipe Lz i f_in) ^ 2 ≤
            (normL2Pipe Lz (partial3 i f) + 2 * normL2Pipe Lz f) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
        nlinarith [sq_nonneg (normL2Pipe Lz (partial3 i f) - 2 * normL2Pipe Lz f)]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsum
      have hgrad_f : ∑ i : Fin 3, normL2Pipe Lz (partial3 i f) ^ 2 ≤ normGradL2Pipe Lz f ^ 2 := by
        unfold normGradL2Pipe; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_le_sum fun i _ => ?_
        have hwk := pipe_classical_partial_le_grad hL hf hp i
        have hwd : weakDerivPipe Lz i f =ᵐ[pipeMeasure Lz] partial3 i f := by
          have hspec : HasWeakDerivPipe Lz i f (weakDerivPipe Lz i f) := by
            rw [weakDerivPipe, dite_eq_left ⟨_, hwk.1⟩]; exact (⟨_, hwk.1⟩ : ∃ g, HasWeakDerivPipe Lz i f g).choose_spec
          exact weak_unique hL hspec hwk.1
        rw [normL2Pipe_congr_ae hwd]
      have hH1_sq : normL2Pipe Lz f ^ 2 + normGradL2Pipe Lz f ^ 2 = normH1Pipe Lz f ^ 2 := by
        unfold normH1Pipe; rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (normL2Pipe Lz f), sq_nonneg (normGradL2Pipe Lz f)]
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (normH1Pipe_nonneg _ _))
    have hH1_in : normH1Pipe Lz f_in ^ 2 = normL2Pipe Lz f_in ^ 2 + normGradL2Pipe Lz f_in ^ 2 := by
      unfold normH1Pipe; rw [Real.sq_sqrt (by positivity)]
    rw [hH1_in, mul_pow]
    have hL2_sq : normL2Pipe Lz f_in ^ 2 ≤ normH1Pipe Lz f ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (hfin_L2.trans (normL2Pipe_le_normH1Pipe f)) 2
    nlinarith only [hL2_sq, hgrad_sq]
  set P := normL2Pipe Lz f * normH1Pipe Lz f
  have hP_nn : 0 ≤ P := mul_nonneg ENNReal.toReal_nonneg (normH1Pipe_nonneg _ _)
  have hinner_bd : (∫ x in {y : Space3 | y ∈ PipeFund Lz ∧ radSq3 y ≤ 1 / 4}, ‖f x‖ ^ 3) ≤
      8 * (2 + Lz⁻¹) ^ (3 / 2 : ℝ) * (5 * P) ^ (3 / 2 : ℝ) := by
    let Sin := {y : Space3 | y ∈ PipeFund Lz ∧ radSq3 y ≤ 1 / 4}
    have hSin_sub : Sin ⊆ PipeFund Lz := fun _ h => h.1
    have hi_fin3 : IntegrableOn (fun x => 8 * ‖f_in x‖ ^ 3) (PipeFund Lz) :=
      (continuous_pipe_integrable (hfin_sm.continuousOn.norm.pow 3)).const_mul 8
    have h1 : (∫ x in Sin, ‖f x‖ ^ 3) ≤ ∫ x in Sin, 8 * ‖f_in x‖ ^ 3 := by
      refine integral_mono_ae
        ((continuous_pipe_integrable (hf.continuousOn.norm.pow 3)).mono_measure (Measure.restrict_mono hSin_sub le_rfl))
        (hi_fin3.mono_set hSin_sub) ?_
      have hSin_m : MeasurableSet Sin :=
        (fund_measurable Lz).inter (measurableSet_le radSq3_contDiff.continuous.measurable measurable_const)
      filter_upwards [ae_restrict_mem hSin_m] with x hx
      dsimp only [f_in]; rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ 1 - radSq3 x by unfold radSq3; linarith [hx.1.1]), mul_pow]
      have hc : (1 / 2 : ℝ) ≤ 1 - radSq3 x := by linarith [hx.2]
      have hc3 : (1 / 8 : ℝ) ≤ (1 - radSq3 x) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hc 3; norm_num at this; exact this
      nlinarith [pow_nonneg (norm_nonneg (f x)) 3]
    have h2 : (∫ x in Sin, 8 * ‖f_in x‖ ^ 3) ≤ 8 * ∫ x in PipeFund Lz, ‖f_in x‖ ^ 3 :=
      (setIntegral_mono_set hi_fin3 (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hSin_sub)).trans_eq
        (integral_const_mul 8 _)
    have h3 := pipe_L3_of_H1_zero hL hfin_sm hfin_per hfin_wall
    have h4 : normL2Pipe Lz f_in * normH1Pipe Lz f_in ≤ 5 * P := by
      calc normL2Pipe Lz f_in * normH1Pipe Lz f_in
          ≤ normL2Pipe Lz f * (5 * normH1Pipe Lz f) :=
            mul_le_mul hfin_L2 hfin_H1 (normH1Pipe_nonneg _ _) ENNReal.toReal_nonneg
        _ = 5 * P := by dsimp only [P]; ring
    have h5 : (normL2Pipe Lz f_in * normH1Pipe Lz f_in) ^ (3 / 2 : ℝ) ≤ (5 * P) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg ENNReal.toReal_nonneg (normH1Pipe_nonneg _ _)) h4 (by norm_num)
    exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))
      (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring))
  have houter_bd := pipe_L3_outer_annulus hL hf hp
  have hsplit : (∫ x in PipeFund Lz, ‖f x‖ ^ 3) =
      (∫ x in {y : Space3 | y ∈ PipeFund Lz ∧ radSq3 y ≤ 1 / 4}, ‖f x‖ ^ 3) +
      (∫ x in {y : Space3 | y ∈ PipeFund Lz ∧ (1 / 4 : ℝ) < radSq3 y}, ‖f x‖ ^ 3) := by
    let S1 := {y : Space3 | y ∈ PipeFund Lz ∧ radSq3 y ≤ 1 / 4}
    let S2 := {y : Space3 | y ∈ PipeFund Lz ∧ (1 / 4 : ℝ) < radSq3 y}
    have hu : PipeFund Lz = S1 ∪ S2 := by
      ext y; simp only [S1, S2, mem_union, mem_setOf_eq]
      constructor
      · intro h; rcases le_or_gt (radSq3 y) (1 / 4 : ℝ) with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd : Disjoint S1 S2 := Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2 h2.2
    have hm2 : MeasurableSet S2 :=
      (fund_measurable Lz).inter (measurableSet_lt measurable_const radSq3_contDiff.continuous.measurable)
    have hi : IntegrableOn (fun x => ‖f x‖ ^ 3) (PipeFund Lz) := continuous_pipe_integrable (hf.continuousOn.norm.pow 3)
    conv_lhs => rw [hu]
    exact setIntegral_union hd hm2 (hi.mono_set fun _ h => h.1) (hi.mono_set fun _ h => h.1)
  have hI3 : (∫ x in PipeFund Lz, ‖f x‖ ^ 3) = normLpPipe Lz 3 f ^ 3 :=
    pipe_normLp_pow_eq_integral (p := 3) (by decide) hf.continuousOn
  have htot : normLpPipe Lz 3 f ^ 3 ≤ (pipeL3Const Lz * P) ^ (3 / 2 : ℝ) := by
    rw [← hI3, hsplit]
    have h2le : (2 + Lz⁻¹) ^ (3 / 2 : ℝ) ≤ (12 + 2 * Lz⁻¹) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [inv_pos.mpr hL]) (by norm_num)
    have h5 : (5 : ℝ) ^ (3 / 2 : ℝ) ≤ 12 := by
      have hsq : ((5 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 12 ^ 2 := by
        rw [← Real.rpow_natCast ((5 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    have h128 : (97 : ℝ) ≤ (128 : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : (97 : ℝ) ^ 2 ≤ ((128 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((128 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_sq_le_sq hsq (by positivity)
    have hcomb1 : 8 * (2 + Lz⁻¹) ^ (3 / 2 : ℝ) * (5 * P) ^ (3 / 2 : ℝ) ≤
        96 * (12 + 2 * Lz⁻¹) ^ (3 / 2 : ℝ) * P ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hP_nn]
      have h1 : 8 * (2 + Lz⁻¹) ^ (3 / 2 : ℝ) * 5 ^ (3 / 2 : ℝ) ≤ 96 * (12 + 2 * Lz⁻¹) ^ (3 / 2 : ℝ) := by
        calc 8 * (2 + Lz⁻¹) ^ (3 / 2 : ℝ) * 5 ^ (3 / 2 : ℝ)
            ≤ 8 * (12 + 2 * Lz⁻¹) ^ (3 / 2 : ℝ) * 12 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2le (by norm_num)) h5 (by positivity) (by positivity)
          _ = 96 * (12 + 2 * Lz⁻¹) ^ (3 / 2 : ℝ) := by ring
      calc 8 * (2 + Lz⁻¹) ^ (3 / 2 : ℝ) * (5 ^ (3 / 2 : ℝ) * P ^ (3 / 2 : ℝ))
          = (8 * (2 + Lz⁻¹) ^ (3 / 2 : ℝ) * 5 ^ (3 / 2 : ℝ)) * P ^ (3 / 2 : ℝ) := by ring
        _ ≤ (96 * (12 + 2 * Lz⁻¹) ^ (3 / 2 : ℝ)) * P ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsum_le : (∫ x in {y : Space3 | y ∈ PipeFund Lz ∧ radSq3 y ≤ 1 / 4}, ‖f x‖ ^ 3) +
        (∫ x in {y : Space3 | y ∈ PipeFund Lz ∧ (1 / 4 : ℝ) < radSq3 y}, ‖f x‖ ^ 3) ≤
        97 * (12 + 2 * Lz⁻¹) ^ (3 / 2 : ℝ) * P ^ (3 / 2 : ℝ) := by
      linarith [hinner_bd, houter_bd, hcomb1]
    refine hsum_le.trans ?_
    unfold pipeL3Const
    rw [Real.mul_rpow (by positivity : 0 ≤ 128 * (12 + 2 * Lz⁻¹)) hP_nn,
      Real.mul_rpow (by norm_num) (by positivity : 0 ≤ 12 + 2 * Lz⁻¹)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h128 (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg hP_nn _)
  have hN3_nn : 0 ≤ normLpPipe Lz 3 f := ENNReal.toReal_nonneg
  have h23 := Real.rpow_le_rpow (pow_nonneg hN3_nn 3) htot (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← Real.rpow_natCast (normLpPipe Lz 3 f) 3, ← Real.rpow_mul hN3_nn,
    ← Real.rpow_mul (by unfold pipeL3Const; exact mul_nonneg (by positivity) hP_nn)] at h23
  norm_num at h23
  exact h23

end PipePoiseuille
