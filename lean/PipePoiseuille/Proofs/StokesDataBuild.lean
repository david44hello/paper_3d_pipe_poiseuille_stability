-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.NeumannRegularity
public import PipePoiseuille.Proofs.StokesBasis
public import PipePoiseuille.Proofs.StokesSpectral
public import PipePoiseuille.Proofs.ShearFlux
public import PipePoiseuille.Proofs.KineticDataBuild
public import PipePoiseuille.Proofs.AdvectiveDataBuild
public import PipePoiseuille.Proofs.FluctuationOrbit
public import PipePoiseuille.Proofs.ForcedContinuation
public import PipePoiseuille.Proofs.Section4And5Core

/-!
# Direct slicewise proof of Level 2 Stokes energy (eliminating `StokesData`)

Combines the Neumann pressure interpolation (`stokes_pressure_interpolation` from
`NeumannRegularity.lean`), the shifted Stokes elliptic estimate (`LinearInputs.stokes_spectrum`),
the slicewise Stokes work identity (`lap_work_zero`, `pressure_work_zero`, `shear_work_zero`),
and 1D fundamental theorem of calculus on `[b, c] ⊆ (0, T)` to prove both the `H³` and `H¹`
Level 2 Stokes energy inequalities for a strong solution. The H³ argument uses
`jetSlices` for the forcing. The H¹ argument uses an L² forcing representative.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Explicit Stokes energy constants -/

def stokesKSpec {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  HL.stokes_spectrum.choose

lemma stokesKSpec_nonneg {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    0 ≤ stokesKSpec hL HL :=
  HL.stokes_spectrum.choose_spec.1

def stokesKe (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  (stokesKSpec hL HL + 1) * (1 + Lz ^ 2)

lemma stokesKe_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ stokesKe Lz hL HL := by
  unfold stokesKe
  have h1 : 1 ≤ stokesKSpec hL HL + 1 := by linarith [stokesKSpec_nonneg hL HL]
  have h2 : 1 ≤ 1 + Lz ^ 2 := by nlinarith
  nlinarith

def stokesPc (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  (5 + 4 * Lz) * stokesKe Lz hL HL ^ (1 / 2 : ℝ)

def stokesCp (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * (2 * stokesPc Lz hL HL) ^ (4 / 3 : ℝ)

def stokesConst (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  8 * (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL)

lemma stokesPc_nonneg (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    0 ≤ stokesPc Lz hL HL := by
  unfold stokesPc
  have hKe : 0 ≤ stokesKe Lz hL HL := by linarith [stokesKe_ge_one Lz hL HL]
  positivity

lemma stokesCp_nonneg (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    0 ≤ stokesCp Lz hL HL := by
  unfold stokesCp
  have hPc := stokesPc_nonneg Lz hL HL
  positivity

lemma stokesConst_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ stokesConst Lz hL HL := by
  unfold stokesConst
  have hKe := stokesKe_ge_one Lz hL HL
  have hCp := stokesCp_nonneg Lz hL HL
  nlinarith [sq_nonneg Lz]

/-! ## 2. Zero-axial-mean preservation and `H¹` continuity of `fluctuation` -/

/-- If `A : PipeSlice Lz` has a.e. zero axial mean, it is orthogonal to every `z`-independent
continuous field on `closedPipe`. -/
lemma orth_z_indep_of_axialMeanR_zero {Lz : ℝ} (hL : 0 < Lz) {A : PipeSlice Lz}
    (hA : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz A x = 0)
    (f : Space3 → Space3) (hf : ContinuousOn f closedPipe)
    (hz : ∀ x y : ℝ, ∀ p : Space3, p 0 = x → p 1 = y → f p = f (mkSpace3 x y 0)) :
    ∫ x in PipeFund Lz, inner ℝ (A x) (f x) = 0 := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hmp := pipe_preserving Lz
  have hf_m : MemLp f 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hf.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.norm.pow 2))
  have hint : Integrable (fun x => inner ℝ (A x) (f x)) (pipeMeasure Lz) :=
    (L2.integrable_inner (𝕜 := ℝ) A (hf_m.toLp f)).congr
      (hf_m.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  have hcomp := (hmp.integrable_comp hint.aestronglyMeasurable).mpr hint
  have hA_int : Integrable (fun x => A x) (pipeMeasure Lz) := (Lp.memLp A).integrable one_le_two
  have hA_comp := (hmp.integrable_comp hA_int.aestronglyMeasurable).mpr hA_int
  have hA_zero_prod : ∀ᵐ p ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo (0 : ℝ) Lz))),
      axialMeanR Lz A (assemble p) = 0 :=
    hmp.quasiMeasurePreserving.ae hA
  have hA_zero_xh : ∀ᵐ xh ∂volume.restrict splitDisk,
      ∫ z in Ioo (0 : ℝ) Lz, A (assemble (xh, z)) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hA_zero_prod] with xh hxh
    have hne_z : (volume.restrict (Ioo (0 : ℝ) Lz)) ≠ 0 := by
      intro h0
      have hv : volume (Ioo (0 : ℝ) Lz) = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun μ => μ univ) h0
      rw [Real.volume_Ioo, sub_zero] at hv
      exact (ENNReal.ofReal_pos.mpr hL).ne' hv
    haveI : NeZero (volume.restrict (Ioo (0 : ℝ) Lz)) := ⟨hne_z⟩
    obtain ⟨z₀, hz₀⟩ := hxh.exists
    unfold axialMeanR at hz₀
    have hsm : Lz⁻¹ • ∫ z in Ioo (0 : ℝ) Lz, A (assemble (xh, z)) = 0 := by
      simpa [assemble_point, mkSpace3] using hz₀
    have h1 := congrArg (fun v : Space3 => Lz • v) hsm
    simpa [smul_smul, mul_inv_cancel₀ hL.ne'] using h1
  change ∫ x, inner ℝ (A x) (f x) ∂pipeMeasure Lz = 0
  rw [← hmp.integral_comp assemble.measurableEmbedding (fun x => inner ℝ (A x) (f x))]
  change ∫ p, ((fun x => inner ℝ (A x) (f x)) ∘ assemble) p ∂_ = 0
  rw [integral_prod _ hcomp]
  apply integral_eq_zero_of_ae
  filter_upwards [hA_comp.prod_right_ae, hA_zero_xh] with xh hi hzero
  have hf_eq (z : ℝ) : f (assemble (xh, z)) = f (mkSpace3 (xh 0) (xh 1) 0) :=
    hz (xh 0) (xh 1) (assemble (xh, z)) (by rw [assemble_point]; rfl) (by rw [assemble_point]; rfl)
  dsimp only [Function.comp_apply]
  simp_rw [hf_eq]
  have hL_eq : (∫ z in Ioo (0 : ℝ) Lz, inner ℝ (A (assemble (xh, z))) (f (mkSpace3 (xh 0) (xh 1) 0))) =
      inner ℝ (∫ z in Ioo (0 : ℝ) Lz, A (assemble (xh, z))) (f (mkSpace3 (xh 0) (xh 1) 0)) := by
    let L : Space3 →L[ℝ] ℝ := (innerSL ℝ).flip (f (mkSpace3 (xh 0) (xh 1) 0))
    have hi' : IntegrableOn (fun z => A (assemble (xh, z))) (Ioo (0 : ℝ) Lz) := hi
    exact L.integral_comp_comm hi'
  rw [hL_eq, hzero, inner_zero_left]; rfl

/-- The gradient of any smooth `Lz`-periodic zero-axial-mean scalar has zero axial mean. -/
lemma axialMeanR_grad3R_zero {Lz : ℝ} (hL : 0 < Lz) {p : Space3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p closedPipe) (hp_per : ∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x)
    (hp_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p (mkSpace3 (x 0) (x 1) z) = 0) :
    ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz (grad3R p) x = 0 := by
  -- Use `mean_partial` on `p_vec := fun x => p x • basis3 0` after extending periodically
  let p_ext : Space3 → Space3 := fun x =>
    if radSq3 x < 1 then p x • basis3 0 else 0
  have hp_open : ContDiffOn ℝ ∞ (fun x => p x • basis3 0) PipeOpen :=
    (hp.mono open_sub_closed).smul contDiffOn_const
  have hp_ext_per : IsAxialPeriodic Lz p_ext := fun x => by
    dsimp only [p_ext]
    have hr : radSq3 (shiftZ Lz x) = radSq3 x := by simp [radSq3, shiftZ, mkSpace3]
    rw [hr]
    split_ifs with h
    · rw [hp_per x h]
    · rfl
  have hp_ext_sm : ContDiffOn ℝ ∞ p_ext PipeOpen :=
    hp_open.congr fun x hx => by
      have hlt : radSq3 x < 1 := hx
      simp [p_ext, hlt]
  have hp_ext_mean_zero (x : Space3) (hx : x ∈ PipeOpen) : axialMeanR Lz p_ext x = 0 := by
    unfold axialMeanR
    have he : (fun z => p_ext (mkSpace3 (x 0) (x 1) z)) = fun z => p (mkSpace3 (x 0) (x 1) z) • basis3 0 := by
      funext z
      have hmem : radSq3 (mkSpace3 (x 0) (x 1) z) < 1 := hx
      simp [p_ext, hmem]
    rw [he, integral_smul_const, hp_zero x hx, zero_smul, smul_zero]
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  ext i
  have hmp_i := mean_partial hL hp_ext_sm hp_ext_per hx.1 i
  have hzero_d : partial3 i (axialMeanR Lz p_ext) x = 0 := by
    have he : axialMeanR Lz p_ext =ᶠ[𝓝 x] fun _ => (0 : Space3) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using hp_ext_mean_zero y hy
    unfold partial3; rw [he.fderiv_eq]; simp
  rw [hzero_d] at hmp_i
  have hpart_eq (z : ℝ) : partial3 i p_ext (mkSpace3 (x 0) (x 1) z) = partial3 i p (mkSpace3 (x 0) (x 1) z) • basis3 0 := by
    have hmem : mkSpace3 (x 0) (x 1) z ∈ PipeOpen := by simpa [PipeOpen, radSq3, mkSpace3] using hx.1
    have he : p_ext =ᶠ[𝓝 (mkSpace3 (x 0) (x 1) z)] fun y => p y • basis3 0 := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hmem] with y hy
      have hlt : radSq3 y < 1 := hy
      simp [p_ext, hlt]
    unfold partial3; rw [he.fderiv_eq]
    have hdp := ((hp.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hmem)).differentiableAt (by simp)
    rw [fderiv_fun_smul hdp (differentiableAt_const _)]
    simp [partial3]
  have h0_coord := congrArg (fun v : Space3 => v 0) hmp_i.symm
  have h_int_0 : (axialMeanR Lz (partial3 i p_ext) x) 0 = Lz⁻¹ * ∫ z in Ioo (0 : ℝ) Lz, partial3 i p (mkSpace3 (x 0) (x 1) z) := by
    unfold axialMeanR
    simp_rw [hpart_eq]
    rw [integral_smul_const, smul_smul]
    simp [basis3]
  rw [h_int_0] at h0_coord
  have hgi_int : IntegrableOn (fun z => grad3R p (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    axial_integrable Lz hx.1 (grad_continuous (hp.mono open_sub_closed))
  unfold axialMeanR
  change Lz⁻¹ * (∫ z in Ioo (0 : ℝ) Lz, grad3R p (mkSpace3 (x 0) (x 1) z)) i = 0
  let e_i : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hproj : (∫ z in Ioo (0 : ℝ) Lz, grad3R p (mkSpace3 (x 0) (x 1) z)) i =
      ∫ z in Ioo (0 : ℝ) Lz, partial3 i p (mkSpace3 (x 0) (x 1) z) := by
    change e_i (∫ z in Ioo (0 : ℝ) Lz, grad3R p (mkSpace3 (x 0) (x 1) z)) = _
    rw [← e_i.integral_comp_comm hgi_int]; rfl
  rw [hproj]
  exact h0_coord

/-- Every element of `closedZeroAxialGradSubmodule Lz` has a.e. zero axial mean. -/
lemma axialMeanR_closedZeroAxialGrad_zero {Lz : ℝ} (hL : 0 < Lz) {g : PipeSlice Lz}
    (hg : g ∈ closedZeroAxialGradSubmodule Lz) :
    ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz g x = 0 := by
  have hm_g := (axialMeanR_memLp_and_norm_le hL (Lp.memLp g)).1
  suffices hnorm : normL2Pipe Lz (axialMeanR Lz g) = 0 by
    have hlp : hm_g.toLp (axialMeanR Lz g) = 0 := by
      apply norm_eq_zero.mp; rw [Lp.norm_toLp _ hm_g]; exact hnorm
    filter_upwards [hm_g.coeFn_toLp, Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x h1 h2
    rw [← h1, hlp, h2]; rfl
  apply le_antisymm _ ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have hg_cl : g ∈ closure (zeroAxialGradSubmodule Lz : Set (PipeSlice Lz)) := hg
  rw [Metric.mem_closure_iff] at hg_cl
  obtain ⟨u, hu_mem, hu_dist⟩ := hg_cl ε hε
  obtain ⟨p, hp_sm, hp_per, hp_zero, hu_ae⟩ := hu_mem
  have hu_mean0 : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz u x = 0 := by
    have hdiff_ae : ∀ᵐ x ∂pipeMeasure Lz, u x - grad3R p x = 0 :=
      hu_ae.mono fun x hx => sub_eq_zero.mpr hx
    have hdiff_m : MemLp (fun x => u x - grad3R p x) 2 (pipeMeasure Lz) :=
      (Lp.memLp u).sub (grad3R_memLp_closed hp_sm)
    have hmean_diff : normL2Pipe Lz (axialMeanR Lz (fun x => u x - grad3R p x)) = 0 := by
      apply le_antisymm _ ENNReal.toReal_nonneg
      calc normL2Pipe Lz (axialMeanR Lz (fun x => u x - grad3R p x))
          ≤ normL2Pipe Lz (fun x => u x - grad3R p x) := (axialMeanR_memLp_and_norm_le hL hdiff_m).2
        _ = normL2Pipe Lz (fun _ : Space3 => (0 : Space3)) := normL2Pipe_congr_ae hdiff_ae
        _ = 0 := by unfold normL2Pipe normLpPipe; simp
    have hmd_m := (axialMeanR_memLp_and_norm_le hL hdiff_m).1
    have hmd_zero : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz (fun y => u y - grad3R p y) x = 0 := by
      have hlp : hmd_m.toLp _ = 0 := by apply norm_eq_zero.mp; rw [Lp.norm_toLp _ hmd_m]; exact hmean_diff
      filter_upwards [hmd_m.coeFn_toLp, Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x h1 h2
      rw [← h1, hlp, h2]; rfl
    filter_upwards [hmd_zero, axialMeanR_grad3R_zero hL hp_sm hp_per hp_zero,
      pipe_slice_ae_real (Lp.memLp u), pipe_slice_ae_real (grad3R_memLp_closed (Lz := Lz) hp_sm)] with x h1 h2 h3 h4
    have hsub : axialMeanR Lz (fun y => u y - grad3R p y) x = axialMeanR Lz u x - axialMeanR Lz (grad3R p) x := by
      unfold axialMeanR; rw [integral_sub h3 h4, smul_sub]
    rw [hsub, h2, sub_zero] at h1; exact h1
  have hsub_mean : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz g x = axialMeanR Lz (fun y => g y - u y) x := by
    filter_upwards [hu_mean0, pipe_slice_ae_real (Lp.memLp g), pipe_slice_ae_real (Lp.memLp u)] with x hu0 h1 h2
    have hsub : axialMeanR Lz (fun y => g y - u y) x = axialMeanR Lz g x - axialMeanR Lz u x := by
      unfold axialMeanR; rw [integral_sub h1 h2, smul_sub]
    rw [hsub, hu0, sub_zero]
  change normL2Pipe Lz (axialMeanR Lz g) ≤ ε
  rw [normL2Pipe_congr_ae hsub_mean]
  have hgu_norm : normL2Pipe Lz (fun y => g y - u y) = ‖g - u‖ := by
    rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
    exact eLpNorm_congr_ae ((Lp.coeFn_sub g u).mono fun x hx => by rw [hx]; rfl)
  calc normL2Pipe Lz (axialMeanR Lz (fun y => g y - u y))
      ≤ normL2Pipe Lz (fun y => g y - u y) := (axialMeanR_memLp_and_norm_le hL ((Lp.memLp g).sub (Lp.memLp u))).2
    _ = ‖g - u‖ := hgu_norm
    _ = dist g u := (dist_eq_norm g u).symm
    _ ≤ ε := hu_dist.le

/-- Axial averaging commutes with weak derivatives on `InH1Pipe Lz` (real vector fields). -/
lemma axialMeanR_hasWeakDerivPipe {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3}
    (hu : InH1Pipe Lz u) (i : Fin 3) :
    HasWeakDerivPipe Lz i (axialMeanR Lz u) (axialMeanR Lz (weakDerivPipe Lz i u)) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hmp := pipe_preserving Lz
  have hwu := real_weak hu i
  refine ⟨(axialMeanR_memLp_and_norm_le hL hu.1).1, (axialMeanR_memLp_and_norm_le hL hwu.2.1).1, fun φ hφ => ?_⟩
  -- Build smooth periodic test function `ψ := axialMeanScalar Lz φ`
  let φ_vec : Space3 → Space3 := fun x => φ x • basis3 0
  have hφ_vec_sm : ContDiff ℝ ∞ φ_vec := hφ.1.1.smul contDiff_const
  have hφ_vec_per : IsAxialPeriodic Lz φ_vec := fun x => by simp [φ_vec, hφ.1.2 x]
  have hφ_vec_test : IsSmoothPeriodicPipeTest Lz φ_vec := by
    obtain ⟨r0, hr0, hvan⟩ := hφ.2
    exact ⟨⟨hφ_vec_sm, hφ_vec_per⟩, r0, hr0, fun x hx => by simp [φ_vec, hvan x hx]⟩
  have hψ_vec_test := nonZeroAxialR_test_smooth hφ_vec_test
  let ψ : Space3 → ℝ := fun x => axialMeanScalar Lz φ x
  have hψ_eq (x : Space3) : ψ x = (φ_vec x - nonZeroAxialR Lz φ_vec x) 0 := by
    unfold ψ axialMeanScalar nonZeroAxialR axialMeanR φ_vec
    rw [sub_sub_cancel, integral_smul_const, smul_smul]
    simp [basis3]
  have hψ_test : IsSmoothPeriodicPipeTest Lz ψ := by
    obtain ⟨⟨hsm, hper⟩, r0, hr0, hvan⟩ := hψ_vec_test
    obtain ⟨r1, hr1, hvan1⟩ := hφ.2
    refine ⟨⟨?_, fun x => ?_⟩, max r0 r1, max_lt hr0 hr1, fun x hx => ?_⟩
    · have he : ψ = fun x => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) (φ_vec x - nonZeroAxialR Lz φ_vec x) :=
        funext hψ_eq
      rw [he]; exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp (hφ_vec_sm.sub hsm)
    · rw [hψ_eq, hψ_eq, hφ_vec_per x, hper x]
    · rw [hψ_eq, hvan x (le_trans (le_max_left _ _) hx)]
      simp [φ_vec, hvan1 x (le_trans (le_max_right _ _) hx)]
  -- `partial3 i ψ x = axialMeanScalar Lz (partial3 i φ) x` on `PipeOpen`
  have hψ_part (x : Space3) (hx : x ∈ PipeOpen) :
      partial3 i ψ x = axialMeanScalar Lz (partial3 i φ) x := by
    have hmp_i := mean_partial hL hφ_vec_sm.contDiffOn hφ_vec_per hx i
    have h0 := congrArg (fun v : Space3 => v 0) hmp_i
    have hl : partial3 i (axialMeanR Lz φ_vec) x 0 = partial3 i ψ x := by
      have he : (fun y => (axialMeanR Lz φ_vec y) 0) = ψ := funext fun y => by
        unfold axialMeanR ψ axialMeanScalar φ_vec
        rw [integral_smul_const, smul_smul]; simp [basis3]
      have hd := (mean_derivative Lz hφ_vec_sm.contDiffOn hx).differentiableAt
      rw [← component_partial hd i 0, he]
    have hr : axialMeanR Lz (partial3 i φ_vec) x 0 = axialMeanScalar Lz (partial3 i φ) x := by
      have hp (y : Space3) : partial3 i φ_vec y = partial3 i φ y • basis3 0 := by
        unfold partial3 φ_vec
        rw [fderiv_fun_smul (hφ.1.1.differentiable (by simp) y) (differentiableAt_const _)]
        simp [partial3]
      unfold axialMeanR axialMeanScalar
      simp_rw [hp]; rw [integral_smul_const, smul_smul]; simp [basis3]
    rw [← hl, ← hr]; exact h0
  -- Self-adjointness of axial averaging: `∫ f x • axialMeanR Lz g x = ∫ axialMeanScalar Lz f x • g x`
  have hself {f : Space3 → ℝ} (hf : Continuous f) {g : Space3 → Space3} (hg : MemLp g 2 (pipeMeasure Lz)) :
      (∫ x in PipeFund Lz, f x • axialMeanR Lz g x) = ∫ x in PipeFund Lz, axialMeanScalar Lz f x • g x := by
    have hm_g := (axialMeanR_memLp_and_norm_le hL hg).1
    have hi_l : Integrable (fun x => f x • axialMeanR Lz g x) (pipeMeasure Lz) :=
      memLp_one_iff_integrable.mp ((pipe_continuous_l2 hf Lz).smul hm_g)
    have hf_sc_m : MemLp (axialMeanScalar Lz f) 2 (pipeMeasure Lz) := by
      have hc : ContinuousOn (axialMeanScalar Lz f) closedPipe := meanScalar_continuous Lz hf.continuousOn
      exact (memLp_two_iff_integrable_sq_norm
        ((hc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hc.norm.pow 2))
    have hi_r : Integrable (fun x => axialMeanScalar Lz f x • g x) (pipeMeasure Lz) :=
      memLp_one_iff_integrable.mp (hf_sc_m.smul hg)
    have hcl := (hmp.integrable_comp hi_l.aestronglyMeasurable).mpr hi_l
    have hcr := (hmp.integrable_comp hi_r.aestronglyMeasurable).mpr hi_r
    have hcg := (hmp.integrable_comp (hg.integrable one_le_two).aestronglyMeasurable).mpr (hg.integrable one_le_two)
    change ∫ x, f x • axialMeanR Lz g x ∂pipeMeasure Lz = ∫ x, axialMeanScalar Lz f x • g x ∂pipeMeasure Lz
    rw [← hmp.integral_comp assemble.measurableEmbedding (fun x => f x • axialMeanR Lz g x),
      ← hmp.integral_comp assemble.measurableEmbedding (fun x => axialMeanScalar Lz f x • g x)]
    change (∫ p, ((fun x => f x • axialMeanR Lz g x) ∘ assemble) p ∂_) =
      ∫ p, ((fun x => axialMeanScalar Lz f x • g x) ∘ assemble) p ∂_
    rw [integral_prod _ hcl, integral_prod _ hcr]
    refine integral_congr_ae ?_
    filter_upwards [hcg.prod_right_ae] with xh hgi
    have hg_eq (z : ℝ) : axialMeanR Lz g (assemble (xh, z)) = Lz⁻¹ • ∫ s in Ioo (0 : ℝ) Lz, g (assemble (xh, s)) := by
      unfold axialMeanR; congr 1; apply integral_congr_ae; refine ae_of_all _ fun s => ?_
      simp [assemble_point, mkSpace3]
    have hf_eq (z : ℝ) : axialMeanScalar Lz f (assemble (xh, z)) = Lz⁻¹ * ∫ s in Ioo (0 : ℝ) Lz, f (assemble (xh, s)) := by
      unfold axialMeanScalar; congr 1; apply integral_congr_ae; refine ae_of_all _ fun s => ?_
      simp [assemble_point, mkSpace3]
    dsimp only [Function.comp_apply]
    simp_rw [hg_eq, hf_eq]
    rw [integral_smul_const, integral_smul, smul_smul, mul_comm Lz⁻¹, ← smul_smul]
  rw [hself (test_partial_continuous hφ.1.1 i) hu.1, hself hφ.1.1.continuous hwu.2.1]
  have hcongr : (∫ x in PipeFund Lz, axialMeanScalar Lz (partial3 i φ) x • u x) =
      ∫ x in PipeFund Lz, partial3 i ψ x • u x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [hψ_part x hx.1]
  rw [hcongr]
  exact hwu.2.2 ψ hψ_test

lemma nonZeroAxialR_hasWeakDerivPipe {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3}
    (hu : InH1Pipe Lz u) (i : Fin 3) :
    HasWeakDerivPipe Lz i (nonZeroAxialR Lz u) (nonZeroAxialR Lz (weakDerivPipe Lz i u)) :=
  real_weak_sub (real_weak hu i) (axialMeanR_hasWeakDerivPipe hL hu i)

lemma nonZeroAxialR_normGrad_le {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3} (hu : InH1Pipe Lz u) :
    normGradL2Pipe Lz (nonZeroAxialR Lz u) ≤ normGradL2Pipe Lz u := by
  unfold normGradL2Pipe
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have hwd := real_weakDerivPipe_eq_ae hL (nonZeroAxialR_hasWeakDerivPipe hL hu i)
  rw [normL2Pipe_congr_ae hwd]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (nonZeroAxialR_memLp_and_norm_le hL (real_weak hu i).2.1).2 2

lemma nonZeroAxialR_normH1_le {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3} (hu : InH1Pipe Lz u) :
    normH1Pipe Lz (nonZeroAxialR Lz u) ≤ normH1Pipe Lz u := by
  unfold normH1Pipe
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · exact pow_le_pow_left₀ ENNReal.toReal_nonneg (nonZeroAxialR_memLp_and_norm_le hL hu.1).2 2
  · exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (nonZeroAxialR_normGrad_le hL hu) 2

lemma normGradL2Pipe_sub_le {Lz : ℝ} (hL : 0 < Lz) {u v : Space3 → Space3}
    (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) :
    |normGradL2Pipe Lz u - normGradL2Pipe Lz v| ≤ normGradL2Pipe Lz (fun x => u x - v x) := by
  let g1 : PiLp 2 (fun _ : Fin 3 => PipeSlice Lz) :=
    WithLp.toLp 2 fun i => (real_weak hu i).2.1.toLp (weakDerivPipe Lz i u)
  let g2 : PiLp 2 (fun _ : Fin 3 => PipeSlice Lz) :=
    WithLp.toLp 2 fun i => (real_weak hv i).2.1.toLp (weakDerivPipe Lz i v)
  have hn1 : ‖g1‖ = normGradL2Pipe Lz u := by
    apply le_antisymm
    · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2]; unfold normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      change ‖(real_weak hu i).2.1.toLp (weakDerivPipe Lz i u)‖ ^ 2 = _
      rw [Lp.norm_toLp _ (real_weak hu i).2.1]; rfl
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2]; unfold normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_).symm
      change ‖(real_weak hu i).2.1.toLp (weakDerivPipe Lz i u)‖ ^ 2 = _
      rw [Lp.norm_toLp _ (real_weak hu i).2.1]; rfl
  have hn2 : ‖g2‖ = normGradL2Pipe Lz v := by
    apply le_antisymm
    · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2]; unfold normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      change ‖(real_weak hv i).2.1.toLp (weakDerivPipe Lz i v)‖ ^ 2 = _
      rw [Lp.norm_toLp _ (real_weak hv i).2.1]; rfl
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2]; unfold normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_).symm
      change ‖(real_weak hv i).2.1.toLp (weakDerivPipe Lz i v)‖ ^ 2 = _
      rw [Lp.norm_toLp _ (real_weak hv i).2.1]; rfl
  have hsub : ‖g1 - g2‖ = normGradL2Pipe Lz (fun x => u x - v x) := by
    have hwd (i : Fin 3) : weakDerivPipe Lz i (fun x => u x - v x) =ᵐ[pipeMeasure Lz]
        fun x => weakDerivPipe Lz i u x - weakDerivPipe Lz i v x :=
      real_weakDerivPipe_eq_ae hL (real_weak_sub (real_weak hu i) (real_weak hv i))
    have hci (i : Fin 3) : ‖(g1 - g2) i‖ = normL2Pipe Lz (weakDerivPipe Lz i (fun x => u x - v x)) := by
      rw [normL2Pipe_congr_ae (hwd i), Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (g1 i) (g2 i), (real_weak hu i).2.1.coeFn_toLp,
        (real_weak hv i).2.1.coeFn_toLp] with x h1 h2 h3
      change ((g1 i - g2 i) : PipeSlice Lz) x = _
      rw [h1, Pi.sub_apply, h2, h3]
    apply le_antisymm
    · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2]; unfold normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hci i])
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2]; unfold normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hci i]).symm
  rw [← hn1, ← hn2, ← hsub]
  exact abs_norm_sub_norm_le g1 g2

private lemma real_weak_smul {Lz : ℝ} {i : Fin 3} {f f' : Space3 → Space3}
    (hf : HasWeakDerivPipe Lz i f f') (c : ℝ) :
    HasWeakDerivPipe Lz i (fun x => c • f x) (fun x => c • f' x) :=
  ⟨hf.1.const_smul c, hf.2.1.const_smul c, fun φ hφ => by
    have h1 : (fun x => partial3 i φ x • (c • f x)) = fun x => c • (partial3 i φ x • f x) :=
      funext fun x => smul_comm _ c _
    have h2 : (fun x => φ x • (c • f' x)) = fun x => c • (φ x • f' x) :=
      funext fun x => smul_comm _ c _
    rw [h1, h2, integral_smul, integral_smul, hf.2.2 φ hφ, smul_neg]⟩

lemma normGradL2Pipe_smul {Lz : ℝ} (hL : 0 < Lz) (c : ℝ) {u : Space3 → Space3} (hu : InH1Pipe Lz u) :
    normGradL2Pipe Lz (fun x => c • u x) = |c| * normGradL2Pipe Lz u := by
  have hwd (i : Fin 3) : weakDerivPipe Lz i (fun x => c • u x) =ᵐ[pipeMeasure Lz]
      fun x => c • weakDerivPipe Lz i u x :=
    real_weakDerivPipe_eq_ae hL (real_weak_smul (real_weak hu i) c)
  unfold normGradL2Pipe
  have hsum : (∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (fun x => c • u x)) ^ 2) =
      |c| ^ 2 * ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i u) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normL2Pipe_congr_ae (hwd i), normL2Pipe_smul, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

lemma normH1Pipe_smul {Lz : ℝ} (hL : 0 < Lz) (c : ℝ) {u : Space3 → Space3} (hu : InH1Pipe Lz u) :
    normH1Pipe Lz (fun x => c • u x) = |c| * normH1Pipe Lz u := by
  unfold normH1Pipe
  rw [normL2Pipe_smul, normGradL2Pipe_smul hL c hu, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

lemma normGradL2Pipe_congr_ae {Lz : ℝ} (hL : 0 < Lz) {u v : Space3 → Space3}
    (hu : InH1Pipe Lz u) (h : u =ᵐ[pipeMeasure Lz] v) :
    normGradL2Pipe Lz u = normGradL2Pipe Lz v := by
  unfold normGradL2Pipe; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hwd : HasWeakDerivPipe Lz i v (weakDerivPipe Lz i u) :=
    weak_congr (real_weak hu i) h (ae_of_all _ fun _ => rfl)
  rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwd)]

lemma normH1Pipe_congr_ae {Lz : ℝ} (hL : 0 < Lz) {u v : Space3 → Space3}
    (hu : InH1Pipe Lz u) (h : u =ᵐ[pipeMeasure Lz] v) :
    normH1Pipe Lz u = normH1Pipe Lz v := by
  unfold normH1Pipe
  rw [normL2Pipe_congr_ae h, normGradL2Pipe_congr_ae hL hu h]

/-- Continuity of `t ↦ normGradL2Pipe Lz (fluctuation Lz μ t (u t))` on `Icc 0 T`. -/
lemma fluctuation_normGrad_continuousOn {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t))) (Icc 0 T) := by
  have heq : EqOn (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t)))
      (fun t => Real.exp (μ * t) * normGradL2Pipe Lz (nonZeroAxialR Lz (u t))) (Icc 0 T) := by
    intro t ht
    have hu1 : InH1Pipe Lz (u t) := (hs.2.1 t ht.1 (ht.2.trans_lt hT)).1.1
    have hnz1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hL hu1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu1 i⟩⟩
    dsimp only; unfold fluctuation
    rw [normGradL2Pipe_smul hL _ hnz1, abs_of_pos (Real.exp_pos _)]
  refine ContinuousOn.congr ?_ heq
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
  rw [Metric.continuousOn_iff]
  intro t0 ht0 ε hε
  obtain ⟨δ, hδ, hcont⟩ := hs.2.2.2.1 t0 ht0.1 (ht0.2.trans_lt hT) ε hε
  refine ⟨δ, hδ, fun t ht hdt => ?_⟩
  have hu1 : InH1Pipe Lz (u t) := (hs.2.1 t ht.1 (ht.2.trans_lt hT)).1.1
  have hu2 : InH1Pipe Lz (u t0) := (hs.2.1 t0 ht0.1 (ht0.2.trans_lt hT)).1.1
  have hnz1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
    ⟨(nonZeroAxialR_memLp_and_norm_le hL hu1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu1 i⟩⟩
  have hnz2 : InH1Pipe Lz (nonZeroAxialR Lz (u t0)) :=
    ⟨(nonZeroAxialR_memLp_and_norm_le hL hu2.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu2 i⟩⟩
  have hsub_h1 : InH1Pipe Lz (fun x => u t x - u t0 x) :=
    ⟨hu1.1.sub hu2.1, fun i => ⟨_, real_weak_sub (real_weak hu1 i) (real_weak hu2 i)⟩⟩
  have hsub_nz : InH1Pipe Lz (fun x => nonZeroAxialR Lz (u t) x - nonZeroAxialR Lz (u t0) x) :=
    ⟨hnz1.1.sub hnz2.1, fun i => ⟨_, real_weak_sub (real_weak hnz1 i) (real_weak hnz2 i)⟩⟩
  rw [Real.dist_eq]
  calc |normGradL2Pipe Lz (nonZeroAxialR Lz (u t)) - normGradL2Pipe Lz (nonZeroAxialR Lz (u t0))|
      ≤ normGradL2Pipe Lz (fun x => nonZeroAxialR Lz (u t) x - nonZeroAxialR Lz (u t0) x) :=
        normGradL2Pipe_sub_le hL hnz1 hnz2
    _ = normGradL2Pipe Lz (nonZeroAxialR Lz (fun x => u t x - u t0 x)) :=
        normGradL2Pipe_congr_ae hL hsub_nz (nonZeroAxialR_sub hL hu1.1 hu2.1).symm
    _ ≤ normGradL2Pipe Lz (fun x => u t x - u t0 x) := nonZeroAxialR_normGrad_le hL hsub_h1
    _ ≤ normH1Pipe Lz (fun x => u t x - u t0 x) := normGradL2Pipe_le_normH1Pipe _
    _ < ε := hcont t ht.1 (ht.2.trans_lt hT) (by rwa [Real.dist_eq] at hdt)

/-- Continuity of `t ↦ normH1Pipe Lz (fluctuation Lz μ t (u t))` on `Icc 0 T`. -/
lemma fluctuation_normH1_continuousOn {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normH1Pipe Lz (fluctuation Lz μ t (u t))) (Icc 0 T) := by
  unfold normH1Pipe
  exact (((fluctuation_normL2_continuousOn hL hs hT).pow 2).add
    ((fluctuation_normGrad_continuousOn hL hs hT).pow 2)).sqrt

/-- Axial Poincaré inequality for smooth zero-axial-mean vector fields on `closedPipe`. -/
lemma pipe_axial_poincare_vec {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hw_per : IsAxialPeriodic Lz w)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w (mkSpace3 (x 0) (x 1) z) = 0) :
    normL2Pipe Lz w ≤ Lz * normGradL2Pipe Lz w := by
  have hw_m : MemLp w 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hw.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hw.continuousOn.norm.pow 2))
  have hcomp_poin (j : Fin 3) :
      (∫ x in PipeFund Lz, w x j ^ 2) ≤ Lz ^ 2 * ∫ x in PipeFund Lz, ‖grad3R (fun y => w y j) x‖ ^ 2 := by
    have hsm_j : ContDiffOn ℝ ∞ (fun y => w y j) closedPipe :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
    refine pipe_axial_poincare_scalar hL hsm_j fun x hx => ?_
    let e_j : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
    have hi : IntegrableOn (fun z => w (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
      axial_integrable Lz hx (hw.mono open_sub_closed).continuousOn
    change ∫ z in Ioo (0 : ℝ) Lz, e_j (w (mkSpace3 (x 0) (x 1) z)) = 0
    rw [e_j.integral_comp_comm hi, hw_zero x hx, map_zero]
  have hG_nn : 0 ≤ normGradL2Pipe Lz w := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hL.le hG_nn)
  have hgn := normGradL2Pipe_eq_classical hL hw (fun x _ => hw_per x)
  rw [normL2Pipe_sq_eq_integral hw_m, mul_pow, hgn]
  have hi_comp (j : Fin 3) : Integrable (fun x => w x j ^ 2) (pipeMeasure Lz) := by
    have hc : ContinuousOn (fun x => w x j ^ 2) closedPipe :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw.continuousOn).pow 2
    exact continuous_pipe_integrable hc
  have hi_grad (j : Fin 3) : Integrable (fun x => ‖grad3R (fun y => w y j) x‖ ^ 2) (pipeMeasure Lz) := by
    have hsm_j : ContDiffOn ℝ ∞ (fun y => w y j) closedPipe :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
    exact (memLp_two_iff_integrable_sq_norm (grad3R_memLp_closed hsm_j).aestronglyMeasurable).mp
      (grad3R_memLp_closed hsm_j)
  have hl : (∫ x, ‖w x‖ ^ 2 ∂pipeMeasure Lz) = ∑ j : Fin 3, ∫ x in PipeFund Lz, w x j ^ 2 := by
    change (∫ x, ‖w x‖ ^ 2 ∂pipeMeasure Lz) = ∑ j : Fin 3, ∫ x, w x j ^ 2 ∂pipeMeasure Lz
    rw [← integral_finsetSum _ fun j _ => hi_comp j]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
  have hr : (∫ x, ∑ i : Fin 3, ‖partial3 i w x‖ ^ 2 ∂pipeMeasure Lz) =
      ∑ j : Fin 3, ∫ x in PipeFund Lz, ‖grad3R (fun y => w y j) x‖ ^ 2 := by
    change (∫ x, ∑ i : Fin 3, ‖partial3 i w x‖ ^ 2 ∂pipeMeasure Lz) =
      ∑ j : Fin 3, ∫ x, ‖grad3R (fun y => w y j) x‖ ^ 2 ∂pipeMeasure Lz
    rw [← integral_finsetSum _ fun j _ => hi_grad j]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hdiff := ((hw.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    have h1 : (∑ i : Fin 3, ‖partial3 i w x‖ ^ 2) = ∑ i : Fin 3, ∑ j : Fin 3, partial3 i w x j ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    have h2 : (∑ j : Fin 3, ‖grad3R (fun y => w y j) x‖ ^ 2) = ∑ j : Fin 3, ∑ i : Fin 3, partial3 i w x j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [grad3R, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]
          rw [component_partial hdiff i j]
    rw [h1, h2, Finset.sum_comm]
  rw [hl, hr, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hcomp_poin j

private lemma fluctuation_zero_axial {Lz μ t : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContinuousOn f PipeOpen) {x : Space3} (hx : x ∈ PipeOpen) :
    ∫ z in Ioo (0 : ℝ) Lz, fluctuation Lz μ t f (mkSpace3 (x 0) (x 1) z) = 0 := by
  have hi : IntegrableOn (fun z => f (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    axial_integrable Lz hx hf
  have hmc (z : ℝ) : axialMeanR Lz f (mkSpace3 (x 0) (x 1) z) = axialMeanR Lz f x := by
    unfold axialMeanR; simp [mkSpace3]
  unfold fluctuation nonZeroAxialR
  simp_rw [hmc]
  rw [integral_smul, integral_sub hi (integrableOn_const (by simp)), setIntegral_const,
    Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
  unfold axialMeanR
  rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_self, smul_zero]

private lemma closedPipe_slab_compact {Lz : ℝ} (hL : 0 < Lz) :
    IsCompact {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} := by
  have hcl : IsClosed {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} :=
    (isClosed_le (by unfold radSq3; fun_prop : Continuous radSq3) continuous_const).inter
      (isClosed_Icc.preimage (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).continuous)
  have hbd : Bornology.IsBounded {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (1 + Lz ^ 2), fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx.1
    have h2 : x 2 ^ 2 ≤ Lz ^ 2 := by nlinarith [hx.2.1, hx.2.2, hL]
    linarith
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

/-! ## 3. Step A: Slicewise Stokes elliptic `H²` regularity -/

set_option maxHeartbeats 1200000 in
/-- At any positive time `t ∈ (0, Tmax)` of a strong NS solution, the fluctuation
`w = fluctuation Lz μ t (u t)` satisfies `normH2Pipe Lz w ≤ stokesKe Lz hL HL * ‖A_E‖`,
where `A_E = -lap_E + starProjection_{closedZeroAxialGradSubmodule Lz} lap_E`. -/
theorem stokes_elliptic_H2 {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hlap_m : MemLp (lap3R (fluctuation Lz μ t (u t))) 2 (pipeMeasure Lz)) :
    let w := fluctuation Lz μ t (u t)
    let lap_E : PipeSlice Lz := hlap_m.toLp (lap3R w)
    let dq_E : PipeSlice Lz :=
      haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
        (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
      (closedZeroAxialGradSubmodule Lz).starProjection lap_E
    let A_E : PipeSlice Lz := -lap_E + dq_E
    normH2Pipe Lz w ≤ stokesKe Lz hL HL * ‖A_E‖ := by
  intro w lap_E dq_E A_E
  haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨hvc_dom, hvc_H, hvc_wd1, hvc_lap, _⟩ := fluctuation_at_positive_time (μ := μ) hL hs ht
  let vc : Space3 → Space3C := fun x => realToComplex (w x)
  have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hu_per : IsAxialPeriodic Lz (u t) := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have hu_wall : ∀ x, radSq3 x = 1 → u t x = 0 := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.2.2
  have hw_sm : ContDiffOn ℝ ∞ w closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hw_per : IsAxialPeriodic Lz w := fun x => by
    unfold w fluctuation nonZeroAxialR; rw [hu_per x]; rfl
  have hw_wall : ∀ x, radSq3 x = 1 → w x = 0 := fun x hx => by
    unfold w fluctuation nonZeroAxialR axialMeanR
    have he (z : ℝ) : u t (mkSpace3 (x 0) (x 1) z) = 0 := hu_wall _ hx
    simp [hu_wall x hx, he]
  have hw_div : ∀ x ∈ PipeOpen, div3R w x = 0 := fun x hx =>
    fluctuation_div hL (hu_sm.mono open_sub_closed) hu_per (fun y hy => (hs.2.2.2.2.2.2.2 t ht.1 ht.2 y hy).2) μ t hx
  have hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w (mkSpace3 (x 0) (x 1) z) = 0 :=
    fun _ hx => fluctuation_zero_axial hL (hu_sm.mono open_sub_closed).continuousOn hx
  have hw_m : MemLp w 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hw_sm.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hw_sm.continuousOn.norm.pow 2))
  -- 1. `A_E` has zero axial mean and is orthogonal to `closedZeroAxialGradSubmodule Lz`
  have hA_orth : ∀ g ∈ closedZeroAxialGradSubmodule Lz, inner ℝ A_E g = 0 := fun g hg => by
    have hor := Submodule.starProjection_inner_eq_zero lap_E g hg
    have hA_eq : A_E = -(lap_E - dq_E) := by dsimp only [A_E]; abel
    rw [hA_eq, inner_neg_left, hor, neg_zero]
  have hlap_zero : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz lap_E x = 0 := by
    have hlap_ae : ∀ᵐ x ∂pipeMeasure Lz, lap_E x = fluctuation Lz μ t (lap3R (u t)) x := by
      filter_upwards [hlap_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x hx hmem
      rw [hx, fluctuation_lap hL (hu_sm.mono open_sub_closed) hu_per hmem.1]
    have hfl_m : MemLp (fluctuation Lz μ t (lap3R (u t))) 2 (pipeMeasure Lz) :=
      (Lp.memLp lap_E).ae_eq hlap_ae
    have hdiff_zero : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz (fun y => lap_E y - fluctuation Lz μ t (lap3R (u t)) y) x = 0 := by
      have hsub_m : MemLp (fun y => lap_E y - fluctuation Lz μ t (lap3R (u t)) y) 2 (pipeMeasure Lz) :=
        (Lp.memLp lap_E).sub hfl_m
      have hm := (axialMeanR_memLp_and_norm_le hL hsub_m).1
      have hn : normL2Pipe Lz (axialMeanR Lz (fun y => lap_E y - fluctuation Lz μ t (lap3R (u t)) y)) = 0 := by
        apply le_antisymm _ ENNReal.toReal_nonneg
        calc _ ≤ normL2Pipe Lz (fun y => lap_E y - fluctuation Lz μ t (lap3R (u t)) y) :=
              (axialMeanR_memLp_and_norm_le hL hsub_m).2
          _ = normL2Pipe Lz (fun _ : Space3 => (0 : Space3)) :=
              normL2Pipe_congr_ae (hlap_ae.mono fun y hy => sub_eq_zero.mpr hy)
          _ = 0 := by unfold normL2Pipe normLpPipe; simp
      have hlp : hm.toLp _ = 0 := by apply norm_eq_zero.mp; rw [Lp.norm_toLp _ hm]; exact hn
      filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x h1 h2
      rw [← h1, hlp, h2]; rfl
    filter_upwards [hdiff_zero, pipe_slice_ae_real (Lp.memLp lap_E), pipe_slice_ae_real hfl_m,
      ae_restrict_mem (fund_measurable Lz)] with x hdz h1 h2 hmem
    have hsub : axialMeanR Lz (fun y => lap_E y - fluctuation Lz μ t (lap3R (u t)) y) x =
        axialMeanR Lz lap_E x - axialMeanR Lz (fluctuation Lz μ t (lap3R (u t))) x := by
      unfold axialMeanR; dsimp only; rw [integral_sub h1 h2, smul_sub]
    have hfl_mean0 : axialMeanR Lz (fluctuation Lz μ t (lap3R (u t))) x = 0 := by
      unfold axialMeanR
      rw [fluctuation_zero_axial hL (lap_continuous (hu_sm.mono open_sub_closed)) hmem.1, smul_zero]
    rw [hsub, hfl_mean0, sub_zero] at hdz; exact hdz
  have hdq_zero : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz dq_E x = 0 :=
    axialMeanR_closedZeroAxialGrad_zero hL ((closedZeroAxialGradSubmodule Lz).starProjection_apply_mem lap_E)
  have hA_zero : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz A_E x = 0 := by
    have hA_ae : ∀ᵐ x ∂pipeMeasure Lz, A_E x = -(lap_E x) + dq_E x := by
      filter_upwards [Lp.coeFn_add (-lap_E) dq_E, Lp.coeFn_neg lap_E] with x h1 h2
      rw [h1, Pi.add_apply, h2, Pi.neg_apply]
    have hm_rhs : MemLp (fun x => -(lap_E x) + dq_E x) 2 (pipeMeasure Lz) := (Lp.memLp lap_E).neg.add (Lp.memLp dq_E)
    have hdiff_zero : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz (fun y => A_E y - (-(lap_E y) + dq_E y)) x = 0 := by
      have hsub_m : MemLp (fun y => A_E y - (-(lap_E y) + dq_E y)) 2 (pipeMeasure Lz) :=
        (Lp.memLp A_E).sub hm_rhs
      have hm := (axialMeanR_memLp_and_norm_le hL hsub_m).1
      have hn : normL2Pipe Lz (axialMeanR Lz (fun y => A_E y - (-(lap_E y) + dq_E y))) = 0 := by
        apply le_antisymm _ ENNReal.toReal_nonneg
        calc _ ≤ normL2Pipe Lz (fun y => A_E y - (-(lap_E y) + dq_E y)) :=
              (axialMeanR_memLp_and_norm_le hL hsub_m).2
          _ = normL2Pipe Lz (fun _ : Space3 => (0 : Space3)) :=
              normL2Pipe_congr_ae (hA_ae.mono fun y hy => sub_eq_zero.mpr hy)
          _ = 0 := by unfold normL2Pipe normLpPipe; simp
      have hlp : hm.toLp _ = 0 := by apply norm_eq_zero.mp; rw [Lp.norm_toLp _ hm]; exact hn
      filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x h1 h2
      rw [← h1, hlp, h2]; rfl
    filter_upwards [hdiff_zero, hlap_zero, hdq_zero, pipe_slice_ae_real (Lp.memLp A_E),
      pipe_slice_ae_real hm_rhs, pipe_slice_ae_real (Lp.memLp lap_E), pipe_slice_ae_real (Lp.memLp dq_E)]
      with x hdz hl0 hd0 h1 h2 h3 h4
    have hsub : axialMeanR Lz (fun y => A_E y - (-(lap_E y) + dq_E y)) x =
        axialMeanR Lz A_E x - axialMeanR Lz (fun y => -(lap_E y) + dq_E y) x := by
      unfold axialMeanR; dsimp only; rw [integral_sub h1 h2, smul_sub]
    have hlin : axialMeanR Lz (fun y => -(lap_E y) + dq_E y) x = -(axialMeanR Lz lap_E x) + axialMeanR Lz dq_E x := by
      have h3n : IntegrableOn (fun z => -(lap_E (mkSpace3 (x 0) (x 1) z))) (Ioo (0 : ℝ) Lz) := h3.neg
      unfold axialMeanR; dsimp only; rw [integral_add h3n h4, integral_neg, smul_add, smul_neg]
    rw [hsub, hlin, hl0, hd0, neg_zero, add_zero, sub_zero] at hdz; exact hdz
  -- 2. Apply `HL.stokes_spectrum` at `ν = 1`, `s = 1`, `gC := realToComplex ∘ (w + A_E)`
  let gC : Space3 → Space3C := fun x => realToComplex (w x + A_E x)
  have hgC_mem : MemLp gC 2 (pipeMeasure Lz) :=
    realToComplexCLM.comp_memLp' (hw_m.add (Lp.memLp A_E))
  have hgC_inH : InHPipeC Lz gC := by
    refine ⟨⟨hgC_mem, fun φ hφ => ?_⟩, ?_⟩
    · -- Solenoidal: split `gC = vc + realToComplex ∘ A_E`
      have hAC_mem : MemLp (fun x => realToComplex (A_E x)) 2 (pipeMeasure Lz) :=
        realToComplexCLM.comp_memLp' (Lp.memLp A_E)
      have hgradC_mem : MemLp (grad3C φ) 2 (pipeMeasure Lz) := by
        have hc : Continuous (grad3C φ) := by
          have he : grad3C φ = fun x => WithLp.toLp 2 fun i => partial3 i φ x := rfl
          exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => test_partial_continuous hφ.1 i)
        exact pipe_continuous_l2 hc Lz
      have hpt : ∀ x, inner ℂ (gC x) (grad3C φ x) =
          inner ℂ (vc x) (grad3C φ x) + inner ℂ (realToComplex (A_E x)) (grad3C φ x) := fun x => by
        change inner ℂ (realToComplexCLM (w x + A_E x)) (grad3C φ x) = _
        rw [map_add, inner_add_left]; rfl
      simp_rw [hpt]
      change (∫ x, (inner ℂ (vc x) (grad3C φ x) + inner ℂ (realToComplex (A_E x)) (grad3C φ x)) ∂pipeMeasure Lz) = 0
      rw [integral_add (pipe_inner_integrable hvc_dom.1.1.1 hgradC_mem) (pipe_inner_integrable hAC_mem hgradC_mem)]
      erw [hvc_H.1.2 φ hφ, zero_add]
      let φr : Space3 → ℝ := fun x => (φ x).re
      let φi : Space3 → ℝ := fun x => (φ x).im
      have hφr : IsSmoothPeriodicPipe Lz φr := ⟨Complex.reCLM.contDiff.comp hφ.1, fun x => congrArg Complex.re (hφ.2 x)⟩
      have hφi : IsSmoothPeriodicPipe Lz φi := ⟨Complex.imCLM.contDiff.comp hφ.1, fun x => congrArg Complex.im (hφ.2 x)⟩
      have hpart (j : Fin 3) (x : Space3) :
          partial3 j φ x = ((partial3 j φr x : ℝ) : ℂ) + Complex.I * ((partial3 j φi x : ℝ) : ℂ) := by
        have hfd := (hφ.1.differentiable (by simp) x).hasFDerivAt
        have hr : partial3 j φr x = (partial3 j φ x).re := by
          unfold partial3; change (fderiv ℝ (Complex.reCLM ∘ φ) x) (basis3 j) = _
          rw [(Complex.reCLM.hasFDerivAt.comp x hfd).fderiv]; rfl
        have hi : partial3 j φi x = (partial3 j φ x).im := by
          unfold partial3; change (fderiv ℝ (Complex.imCLM ∘ φ) x) (basis3 j) = _
          rw [(Complex.imCLM.hasFDerivAt.comp x hfd).fderiv]; rfl
        rw [hr, hi]; exact (Complex.re_add_im _).symm.trans (by ring)
      have hinner_split (x : Space3) : inner ℂ (realToComplex (A_E x)) (grad3C φ x) =
          (inner ℝ (A_E x) (grad3R φr x) : ℂ) + Complex.I * (inner ℝ (A_E x) (grad3R φi x) : ℂ) := by
        rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        have hr_c (v : Space3) (j : Fin 3) : realToComplex v j = (v j : ℂ) := by fin_cases j <;> rfl
        have hgC (j : Fin 3) : grad3C φ x j = partial3 j φ x := rfl
        have hgR (ψ : Space3 → ℝ) (j : Fin 3) : grad3R ψ x j = partial3 j ψ x := rfl
        simp only [hgC, hgR, hr_c, hpart, RCLike.inner_apply, Complex.conj_ofReal]
        change _ = (((partial3 0 φr x * A_E x 0 + partial3 1 φr x * A_E x 1 + partial3 2 φr x * A_E x 2 : ℝ) : ℂ)) +
          Complex.I * (((partial3 0 φi x * A_E x 0 + partial3 1 φi x * A_E x 1 + partial3 2 φi x * A_E x 2 : ℝ) : ℂ))
        push_cast; ring
      simp_rw [hinner_split]
      have hir : Integrable (fun x => inner ℝ (A_E x) (grad3R φr x)) (pipeMeasure Lz) :=
        real_inner_integrable (Lp.memLp A_E) (grad3R_memLp_closed hφr.1.contDiffOn)
      have hii : Integrable (fun x => inner ℝ (A_E x) (grad3R φi x)) (pipeMeasure Lz) :=
        real_inner_integrable (Lp.memLp A_E) (grad3R_memLp_closed hφi.1.contDiffOn)
      have hirC : Integrable (fun x => (inner ℝ (A_E x) (grad3R φr x) : ℂ)) (pipeMeasure Lz) :=
        Complex.ofRealCLM.integrable_comp hir
      have hiiC : Integrable (fun x => Complex.I * (inner ℝ (A_E x) (grad3R φi x) : ℂ)) (pipeMeasure Lz) :=
        (Complex.ofRealCLM.integrable_comp hii).const_mul Complex.I
      rw [integral_add hirC hiiC, integral_const_mul]
      have h0r : (∫ x, (inner ℝ (A_E x) (grad3R φr x) : ℂ) ∂pipeMeasure Lz) = 0 := by
        change (∫ x, Complex.ofRealCLM (inner ℝ (A_E x) (grad3R φr x)) ∂pipeMeasure Lz) = 0
        rw [Complex.ofRealCLM.integral_comp_comm hir]
        erw [orth_grad3R_of_orth_zeroAxial hL hA_orth (orth_z_indep_of_axialMeanR_zero hL hA_zero)
          hφr.1.contDiffOn (fun x _ => hφr.2 x)]
        exact map_zero _
      have h0i : (∫ x, (inner ℝ (A_E x) (grad3R φi x) : ℂ) ∂pipeMeasure Lz) = 0 := by
        change (∫ x, Complex.ofRealCLM (inner ℝ (A_E x) (grad3R φi x)) ∂pipeMeasure Lz) = 0
        rw [Complex.ofRealCLM.integral_comp_comm hii]
        erw [orth_grad3R_of_orth_zeroAxial hL hA_orth (orth_z_indep_of_axialMeanR_zero hL hA_zero)
          hφi.1.contDiffOn (fun x _ => hφi.2 x)]
        exact map_zero _
      rw [h0r, h0i, mul_zero, add_zero]
    · -- Zero axial mean of `gC`
      filter_upwards [hvc_H.2, hA_zero, pipe_slice_ae_real hw_m, pipe_slice_ae_real (Lp.memLp A_E)] with x h1 h2 h3 h4
      have hg_eq (z : ℝ) : gC (mkSpace3 (x 0) (x 1) z) =
          vc (mkSpace3 (x 0) (x 1) z) + realToComplexCLM (A_E (mkSpace3 (x 0) (x 1) z)) := by
        change realToComplexCLM (w _ + A_E _) = _; rw [map_add]; rfl
      unfold axialMeanC at h1 ⊢
      simp_rw [hg_eq]
      have hi3 : IntegrableOn (fun z => vc (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
        realToComplexCLM.integrable_comp h3
      have hi4 : IntegrableOn (fun z => realToComplexCLM (A_E (mkSpace3 (x 0) (x 1) z))) (Ioo (0 : ℝ) Lz) :=
        realToComplexCLM.integrable_comp h4
      rw [integral_add hi3 hi4, smul_add, h1, zero_add, realToComplexCLM.integral_comp_comm h4]
      change Lz⁻¹ • realToComplexCLM (∫ z in Ioo 0 Lz, A_E (mkSpace3 (x 0) (x 1) z)) = 0
      rw [← realToComplexCLM.map_smul]; exact (congrArg realToComplexCLM h2).trans (map_zero _)
  -- Extract `w'` from `HL.stokes_spectrum`
  have hspec_all := HL.stokes_spectrum.choose_spec
  obtain ⟨w', hw'_ss, hw'_exp⟩ := hspec_all.2.2 1 1 gC one_pos (by norm_num) hgC_inH
  have hw'_H2 : normH2Pipe Lz w' ≤ stokesKSpec hL HL * normL2Pipe Lz gC := by
    have h := (shifted_stokes_estimates (by norm_num : (1 : ℝ) ≤ (1 : ℂ).re) one_pos hspec_all.1
      (show 0 ≤ normL2Pipe Lz gC from ENNReal.toReal_nonneg) hw'_exp).2.2
    rw [Real.one_rpow, mul_one] at h
    exact h
  -- 3. Uniqueness: `w' =ᵐ vc` via energy pairing with `d := w' - vc`
  obtain ⟨_, p_seq, _, hgp_m, hp_prop, _, hgrad_tend, _⟩ :=
    stokes_pressure_interpolation hL hw_sm hw_per hw_zero hlap_m
  obtain ⟨hw'_dom, _, _, _, _, p', hp'_H1, _, hw'_pde⟩ := hw'_ss
  let d : Space3 → Space3C := fun x => w' x - vc x
  have hd_mix : InDomainLnu Lz ((1 : ℂ) • w' + (-1 : ℂ) • vc) := hw'_dom.mix hL hvc_dom 1 (-1)
  have hd_mix_ae : ∀ᵐ x ∂pipeMeasure Lz, ((1 : ℂ) • w' + (-1 : ℂ) • vc) x = d x :=
    ae_of_all _ fun x => by change (1 : ℂ) • w' x + (-1 : ℂ) • vc x = w' x - vc x; module
  have hd_dom : InDomainLnu Lz d := hd_mix.ae_congr hL hd_mix_ae
  have hd_pde : ∀ᵐ x ∂pipeMeasure Lz,
      d x - weakLapPipe Lz d x + weakGradPipeC Lz p' x = realToComplex (dq_E x) := by
    have hlap_d : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz d x = weakLapPipe Lz w' x - weakLapPipe Lz vc x := by
      have hm := lap_mix hL hw'_dom.1 hvc_dom.1 1 (-1)
      have h1 : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz ((1 : ℂ) • w' + (-1 : ℂ) • vc) x = weakLapPipe Lz d x := by
        have hwd (i : Fin 3) := weak_unique hL (hd_mix.1.1.weak i)
          (weak_congr (hd_dom.1.1.weak i) (hd_mix_ae.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
        have hwd2 (i : Fin 3) := weak_unique hL ((hd_mix.1.2 i).weak i)
          (weak_congr ((hd_dom.1.2 i).weak i) ((hwd i).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
        filter_upwards [ae_all_iff.mpr hwd2] with x hx
        unfold weakLapPipe; exact Finset.sum_congr rfl fun i _ => hx i
      filter_upwards [hm, h1] with x hmx h1x
      rw [← h1x, hmx]; module
    filter_upwards [hw'_pde, hlap_d, hvc_lap, hlap_m.coeFn_toLp,
      Lp.coeFn_add (-lap_E) dq_E, Lp.coeFn_neg lap_E] with x hwp hld hvl hl_to hadd hneg
    have hA_x : A_E x = -(lap3R w x) + dq_E x := by
      change (-lap_E + dq_E) x = _; rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hl_to]
    have hg_x : gC x = vc x - realToComplex (lap3R w x) + realToComplex (dq_E x) := by
      change realToComplexCLM (w x + A_E x) = _
      rw [hA_x, map_add, map_add, map_neg]; change vc x + (-realToComplex (lap3R w x) + realToComplex (dq_E x)) = _; abel
    simp only [one_smul, Complex.ofReal_one] at hwp
    rw [hg_x] at hwp
    rw [hld, hvl]
    change (w' x - vc x) - (weakLapPipe Lz w' x - realToComplex (lap3R w x)) + weakGradPipeC Lz p' x = _
    have h2 : w' x - weakLapPipe Lz w' x + weakGradPipeC Lz p' x =
        vc x - realToComplex (lap3R w x) + realToComplex (dq_E x) := hwp
    rw [← sub_eq_zero] at h2 ⊢; rw [← h2]; abel
  -- `∫ inner ℂ (d x) (realToComplex (dq_E x)) = 0` by passing `weak_pressure_complex` on `p_seq m` to the limit
  have hd_dq_zero : (∫ x, inner ℂ (d x) (realToComplex (dq_E x)) ∂pipeMeasure Lz) = 0 := by
    let d_lp : PipeVelocity Lz := hd_dom.1.1.1.toLp d
    let dq_lp : PipeVelocity Lz := (realToComplexCLM.comp_memLp' (Lp.memLp dq_E)).toLp (fun x => realToComplex (dq_E x))
    let gp_lp (m : ℕ) : PipeVelocity Lz := (realToComplexCLM.comp_memLp' (hgp_m m)).toLp (fun x => realToComplex (grad3R (p_seq m) x))
    have htend_C : Tendsto (fun m => inner ℂ d_lp (gp_lp m)) atTop (𝓝 (inner ℂ d_lp dq_lp)) := by
      refine tendsto_const_nhds.inner ?_
      rw [Metric.tendsto_atTop] at hgrad_tend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hgrad_tend ε hε
      refine ⟨N, fun m hm => ?_⟩
      have hdist_eq : dist (gp_lp m) dq_lp = dist ((hgp_m m).toLp (grad3R (p_seq m))) dq_E := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : ‖gp_lp m - dq_lp‖ = normL2Pipe Lz (fun x => realToComplex (grad3R (p_seq m) x - dq_E x)) := by
          rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (gp_lp m) dq_lp, (realToComplexCLM.comp_memLp' (hgp_m m)).coeFn_toLp,
            (realToComplexCLM.comp_memLp' (Lp.memLp dq_E)).coeFn_toLp] with x a b c
          change (gp_lp m - dq_lp) x = _
          rw [a, Pi.sub_apply]; erw [b, c]; exact (realToComplexCLM.map_sub _ _).symm
        have h2 : ‖(hgp_m m).toLp (grad3R (p_seq m)) - dq_E‖ = normL2Pipe Lz (fun x => grad3R (p_seq m) x - dq_E x) := by
          rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ((hgp_m m).toLp (grad3R (p_seq m))) dq_E, (hgp_m m).coeFn_toLp] with x a b
          rw [a, Pi.sub_apply, b]
        have hsm : MemLp (fun x => grad3R (p_seq m) x - dq_E x) 2 (pipeMeasure Lz) :=
          (hgp_m m).sub (Lp.memLp dq_E)
        rw [h1, h2, real_to_complex_normL2 hsm]
      rw [hdist_eq]; exact hN m hm
    have hzero_m (m : ℕ) : inner ℂ d_lp (gp_lp m) = 0 := by
      let qm : Space3 → ℂ := fun x => (p_seq m x : ℂ)
      have hqm_w (i : Fin 3) : HasWeakDerivPipe Lz i qm (fun x => ((partial3 i (p_seq m) x : ℝ) : ℂ)) := by
        let gi : Space3 → ℝ := fun x => fderivWithin ℝ (p_seq m) closedPipe x (basis3 i)
        have hgi_c : ContinuousOn gi closedPipe :=
          (((hp_prop m).1.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have hgi_eq (x : Space3) (hx : x ∈ PipeOpen) : partial3 i (p_seq m) x = gi x := by
          unfold gi partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have hsc := scalar_classical hL (hp_prop m).1.continuousOn
          (((hp_prop m).1.mono open_sub_closed).differentiableOn (by simp)) hgi_c hgi_eq (hp_prop m).2.1
        refine weak_congr hsc (ae_of_all _ fun _ => rfl) ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx; rw [← hgi_eq x hx.1]
      have hqm_H1 : InH1Pipe Lz qm := ⟨(hqm_w 0).1, fun i => ⟨_, hqm_w i⟩⟩
      have hqm_grad : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz qm x = realToComplex (grad3R (p_seq m) x) := by
        have he (i : Fin 3) : weakDerivPipe Lz i qm =ᵐ[pipeMeasure Lz] fun x => ((partial3 i (p_seq m) x : ℝ) : ℂ) := by
          have hex : ∃ g, HasWeakDerivPipe Lz i qm g := ⟨_, hqm_w i⟩
          have hch : HasWeakDerivPipe Lz i qm (weakDerivPipe Lz i qm) := by
            unfold weakDerivPipe; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
          exact weak_unique hL hch (hqm_w i)
        filter_upwards [ae_all_iff.mpr he] with x hx
        ext i; change weakDerivPipe Lz i qm x = realToComplex (grad3R (p_seq m) x) i
        rw [hx i]; fin_cases i <;> rfl
      rw [L2.inner_def]
      have heq : (∫ x, inner ℂ (d_lp x) (gp_lp m x) ∂pipeMeasure Lz) =
          ∫ x, inner ℂ (d x) (weakGradPipeC Lz qm x) ∂pipeMeasure Lz := by
        refine integral_congr_ae ?_
        filter_upwards [hd_dom.1.1.1.coeFn_toLp, (realToComplexCLM.comp_memLp' (hgp_m m)).coeFn_toLp, hqm_grad]
          with x a b c
        change inner ℂ (d_lp x) (gp_lp m x) = inner ℂ (d x) (weakGradPipeC Lz qm x)
        rw [a, c]; exact congrArg (inner ℂ (d x)) b
      rw [heq]; exact weak_pressure_complex hL hd_dom.2 hqm_H1
    have hlim0 : inner ℂ d_lp dq_lp = 0 :=
      tendsto_nhds_unique htend_C (tendsto_const_nhds.congr fun m => (hzero_m m).symm)
    rw [L2.inner_def] at hlim0
    refine (integral_congr_ae ?_).symm.trans hlim0
    filter_upwards [hd_dom.1.1.1.coeFn_toLp, (realToComplexCLM.comp_memLp' (Lp.memLp dq_E)).coeFn_toLp] with x a b
    change inner ℂ (d_lp x) (dq_lp x) = inner ℂ (d x) (realToComplex (dq_E x))
    rw [a]; exact congrArg (inner ℂ (d x)) b
  -- Pair `hd_pde` with `d`
  have hw'_eq_vc : ∀ᵐ x ∂pipeMeasure Lz, w' x = vc x := by
    have h1 : Integrable (fun x => inner ℂ (d x) (d x)) (pipeMeasure Lz) :=
      pipe_inner_integrable hd_dom.1.1.1 hd_dom.1.1.1
    have h2 : Integrable (fun x => inner ℂ (d x) (-(weakLapPipe Lz d x))) (pipeMeasure Lz) :=
      pipe_inner_integrable hd_dom.1.1.1 (lap_mem hd_dom.1).neg
    have h3 : Integrable (fun x => inner ℂ (d x) (weakGradPipeC Lz p' x)) (pipeMeasure Lz) :=
      pipe_inner_integrable hd_dom.1.1.1 (gradient_mem hp'_H1)
    have h12 : Integrable (fun x => inner ℂ (d x) (d x) + inner ℂ (d x) (-(weakLapPipe Lz d x))) (pipeMeasure Lz) :=
      h1.add h2
    have hpair : (∫ x, inner ℂ (d x) (d x) ∂pipeMeasure Lz) +
        (∫ x, inner ℂ (d x) (-(weakLapPipe Lz d x)) ∂pipeMeasure Lz) +
        (∫ x, inner ℂ (d x) (weakGradPipeC Lz p' x) ∂pipeMeasure Lz) = 0 := by
      rw [← integral_add h1 h2, ← integral_add h12 h3]
      refine (integral_congr_ae ?_).trans hd_dq_zero
      filter_upwards [hd_pde] with x hx
      rw [← hx, inner_add_right, inner_neg_right, inner_sub_right (d x) (d x) (weakLapPipe Lz d x)]; ring
    rw [weak_lap_inner_complex hL hd_dom hd_dom, weak_pressure_complex hL hd_dom.2 hp'_H1, add_zero] at hpair
    have hre := congrArg Complex.re hpair
    simp only [Complex.add_re, Complex.zero_re] at hre
    have hr1 : (∫ x, inner ℂ (d x) (d x) ∂pipeMeasure Lz).re = ∫ x, ‖d x‖ ^ 2 ∂pipeMeasure Lz := by
      change RCLike.re (∫ x, inner ℂ (d x) (d x) ∂pipeMeasure Lz) = _
      rw [← integral_re h1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (inner ℂ (d x) (d x)).re = ‖d x‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hr2 : (∑ i : Fin 3, ∫ x, inner ℂ (weakDerivPipe Lz i d x) (weakDerivPipe Lz i d x) ∂pipeMeasure Lz).re =
        ∑ i : Fin 3, ∫ x, ‖weakDerivPipe Lz i d x‖ ^ 2 ∂pipeMeasure Lz := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := pipe_inner_integrable (hd_dom.1.1.weak i).2.1 (hd_dom.1.1.weak i).2.1
      change RCLike.re (∫ x, inner ℂ (weakDerivPipe Lz i d x) (weakDerivPipe Lz i d x) ∂pipeMeasure Lz) = _
      rw [← integral_re hi]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (inner ℂ (weakDerivPipe Lz i d x) (weakDerivPipe Lz i d x)).re = ‖weakDerivPipe Lz i d x‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hr1, hr2] at hre
    have hd_sq0 : ∫ x, ‖d x‖ ^ 2 ∂pipeMeasure Lz = 0 := by
      have hnn1 : 0 ≤ ∫ x, ‖d x‖ ^ 2 ∂pipeMeasure Lz := integral_nonneg fun _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ i : Fin 3, ∫ x, ‖weakDerivPipe Lz i d x‖ ^ 2 ∂pipeMeasure Lz :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      linarith
    have hd_ae0 : ∀ᵐ x ∂pipeMeasure Lz, ‖d x‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm hd_dom.1.1.1.aestronglyMeasurable).mp hd_dom.1.1.1)).mp hd_sq0
    filter_upwards [hd_ae0] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp hx))
  -- 4. Compare `normH2Pipe Lz w = normH2Pipe Lz vc = normH2Pipe Lz w'` and bound `normL2Pipe Lz gC`
  have hH2_eq : normH2Pipe Lz w = normH2Pipe Lz vc := by
    have hL2 : normL2Pipe Lz w = normL2Pipe Lz vc := (real_to_complex_normL2 hw_m).symm
    have hdw_eq (i : Fin 3) : weakDerivPipe Lz i w =ᵐ[pipeMeasure Lz] partial3 i w := by
      let g : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 i)
      have hg_c : ContinuousOn g closedPipe :=
        ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have hge (x : Space3) (hx : x ∈ PipeOpen) : partial3 i w x = g x := by
        unfold g partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl := real_vector_classical hL hw_sm.continuousOn
        ((hw_sm.mono open_sub_closed).differentiableOn (by simp)) hg_c hge (fun x _ => hw_per x)
      filter_upwards [real_weakDerivPipe_eq_ae hL hcl, ae_restrict_mem (fund_measurable Lz)] with x a b
      rw [a, hge x b.1]
    have hdw_m (i : Fin 3) : MemLp (partial3 i w) 2 (pipeMeasure Lz) := by
      let g : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 i)
      have hg_c : ContinuousOn g closedPipe :=
        ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      refine ((memLp_two_iff_integrable_sq_norm
        ((hg_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hg_c.norm.pow 2))).ae_eq ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      unfold g partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
    have hGrad : normGradL2Pipe Lz w = normGradL2Pipe Lz vc := by
      unfold normGradL2Pipe; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [normL2Pipe_congr_ae (hdw_eq i), normL2Pipe_congr_ae (hvc_wd1 i), real_to_complex_normL2 (hdw_m i)]
    have hHess : normHessL2Pipe Lz w = normHessL2Pipe Lz vc := by
      unfold normHessL2Pipe; congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      let gj : Space3 → Space3 := fun x => fderivWithin ℝ w closedPipe x (basis3 j)
      have hgj_sm : ContDiffOn ℝ ∞ gj closedPipe :=
        (hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hgj_ae : weakDerivPipe Lz j w =ᵐ[pipeMeasure Lz] gj := by
        filter_upwards [hdw_eq j, ae_restrict_mem (fund_measurable Lz)] with x a b
        rw [a]; unfold gj partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds b.1) open_sub_closed)]
      have hgj_per (x : Space3) (hx : x ∈ PipeOpen) : gj (shiftZ Lz x) = gj x := by
        have h1 : gj x = partial3 j w x := by
          unfold gj partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have h2 : gj (shiftZ Lz x) = partial3 j w (shiftZ Lz x) := by
          unfold gj partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (show shiftZ Lz x ∈ PipeOpen from hx)) open_sub_closed)]
        rw [h1, h2, partial3_periodic hw_per j]
      let gij : Space3 → Space3 := fun x => fderivWithin ℝ gj closedPipe x (basis3 i)
      have hgij_sm : ContDiffOn ℝ ∞ gij closedPipe :=
        (hgj_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hgij_eq (x : Space3) (hx : x ∈ PipeOpen) : partial3 i gj x = gij x := by
        unfold gij partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl0 := real_vector_classical hL hgj_sm.continuousOn
        ((hgj_sm.mono open_sub_closed).differentiableOn (by simp)) hgij_sm.continuousOn hgij_eq hgj_per
      have hcl_r : HasWeakDerivPipe Lz i (weakDerivPipe Lz j w) gij :=
        weak_congr hcl0 hgj_ae.symm (ae_of_all _ fun _ => rfl)
      have hcl_c : HasWeakDerivPipe Lz i (weakDerivPipe Lz j vc) (fun x => realToComplex (gij x)) := by
        have hgj_c : weakDerivPipe Lz j vc =ᵐ[pipeMeasure Lz] fun x => realToComplex (gj x) := by
          filter_upwards [hvc_wd1 j, hgj_ae, hdw_eq j] with x a b c
          rw [a, ← c, b]
        exact weak_congr (real_to_complex_weak hcl0) hgj_c.symm (ae_of_all _ fun _ => rfl)
      rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_r),
        normL2Pipe_congr_ae (weak_unique hL ((hvc_dom.1.2 j).weak i) hcl_c),
        real_to_complex_normL2 hcl0.2.1]
    unfold normH2Pipe normH1Pipe; rw [hL2, hGrad, hHess]
  -- 5. Bound `normL2Pipe Lz w ≤ Lz ^ 2 * ‖A_E‖` via `pipe_axial_poincare_vec` + `lap_work_zero` + `pressure_work_zero`
  have hw_poin : normL2Pipe Lz w ≤ Lz * normGradL2Pipe Lz w :=
    pipe_axial_poincare_vec hL hw_sm hw_per hw_zero
  have hwork_v : inner ℝ (hw_m.toLp w) A_E = normGradL2Pipe Lz w ^ 2 := by
    have h_dq0 : inner ℝ (hw_m.toLp w) dq_E = 0 := by
      have ht := (hgrad_tend.inner tendsto_const_nhds : Tendsto (fun m => inner ℝ ((hgp_m m).toLp (grad3R (p_seq m))) (hw_m.toLp w)) atTop (𝓝 (inner ℝ dq_E (hw_m.toLp w))))
      have hz (m : ℕ) : inner ℝ ((hgp_m m).toLp (grad3R (p_seq m))) (hw_m.toLp w) = 0 := by
        rw [L2.inner_def]
        refine (integral_congr_ae ?_).trans (pressure_work_zero hL hw_sm hw_per hw_wall hw_div (hp_prop m).1 (hp_prop m).2.1).2
        filter_upwards [(hgp_m m).coeFn_toLp, hw_m.coeFn_toLp] with x a b; rw [a, b]
      rw [real_inner_comm]
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m => (hz m).symm)
    have h_lap : inner ℝ (hw_m.toLp w) (-lap_E) = normGradL2Pipe Lz w ^ 2 := by
      rw [inner_neg_right, real_inner_comm, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      have hlz := lap_work_zero hL hw_sm hw_per hw_wall
      have hG_i : Integrable (fun x => ‖gradArray w x‖ ^ 2) (pipeMeasure Lz) := by
        have h1 : Integrable (fun x => inner ℝ (lap3R w x) (w x)) (pipeMeasure Lz) :=
          real_inner_integrable hlap_m hw_m
        have h2 := hlz.1.sub h1
        exact h2.congr (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring)
      have hL_i : Integrable (fun x => inner ℝ (lap3R w x) (w x)) (pipeMeasure Lz) :=
        real_inner_integrable hlap_m hw_m
      have hsum0 := hlz.2
      erw [integral_add hG_i hL_i] at hsum0
      have hcongr1 : (∫ x, inner ℝ (lap_E x) ((hw_m.toLp w) x) ∂pipeMeasure Lz) =
          ∫ x, inner ℝ (lap3R w x) (w x) ∂pipeMeasure Lz :=
        integral_congr_ae (by filter_upwards [hlap_m.coeFn_toLp, hw_m.coeFn_toLp] with x a b; rw [a, b])
      have hcongr2 : (∫ x, ‖gradArray w x‖ ^ 2 ∂pipeMeasure Lz) =
          ∫ x, ∑ i : Fin 3, ‖partial3 i w x‖ ^ 2 ∂pipeMeasure Lz :=
        integral_congr_ae (ae_of_all _ fun x => by
          dsimp only; rw [PiLp.norm_sq_eq_of_L2]; rfl)
      rw [hcongr1, ← hcongr2]; linarith
    dsimp only [A_E]
    rw [inner_add_right, h_lap, h_dq0, add_zero]
  have hgrad_le_A : normGradL2Pipe Lz w ≤ Lz * ‖A_E‖ := by
    have h1 : normGradL2Pipe Lz w ^ 2 ≤ Lz * normGradL2Pipe Lz w * ‖A_E‖ := by
      calc normGradL2Pipe Lz w ^ 2 = inner ℝ (hw_m.toLp w) A_E := hwork_v.symm
        _ ≤ ‖hw_m.toLp w‖ * ‖A_E‖ := real_inner_le_norm _ _
        _ = normL2Pipe Lz w * ‖A_E‖ := by rw [Lp.norm_toLp _ hw_m]; rfl
        _ ≤ (Lz * normGradL2Pipe Lz w) * ‖A_E‖ := mul_le_mul_of_nonneg_right hw_poin (norm_nonneg _)
    have hG_nn : 0 ≤ normGradL2Pipe Lz w := Real.sqrt_nonneg _
    rcases hG_nn.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  have hw_le_A : normL2Pipe Lz w ≤ Lz ^ 2 * ‖A_E‖ := by
    calc normL2Pipe Lz w ≤ Lz * normGradL2Pipe Lz w := hw_poin
      _ ≤ Lz * (Lz * ‖A_E‖) := mul_le_mul_of_nonneg_left hgrad_le_A hL.le
      _ = Lz ^ 2 * ‖A_E‖ := by ring
  have hgC_norm : normL2Pipe Lz gC ≤ (1 + Lz ^ 2) * ‖A_E‖ := by
    dsimp only [gC]
    have hm_add : MemLp (fun x => w x + A_E x) 2 (pipeMeasure Lz) := hw_m.add (Lp.memLp A_E)
    rw [real_to_complex_normL2 hm_add]
    have htri : normL2Pipe Lz (fun x => w x + A_E x) ≤ normL2Pipe Lz w + ‖A_E‖ := by
      have h1 := norm_add_le (hw_m.toLp w) A_E
      have heq : ‖hw_m.toLp w + A_E‖ = normL2Pipe Lz (fun x => w x + A_E x) := by
        rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_add (hw_m.toLp w) A_E, hw_m.coeFn_toLp] with x a b
        rw [a, Pi.add_apply, b]
      have hw_lp : ‖hw_m.toLp w‖ = normL2Pipe Lz w := Lp.norm_toLp _ hw_m
      rwa [heq, hw_lp] at h1
    linarith [htri, hw_le_A]
  calc normH2Pipe Lz w = normH2Pipe Lz vc := hH2_eq
    _ = normH2Pipe Lz w' := (normH2_congr hw'_eq_vc).symm
    _ ≤ stokesKSpec hL HL * normL2Pipe Lz gC := hw'_H2
    _ ≤ stokesKSpec hL HL * ((1 + Lz ^ 2) * ‖A_E‖) :=
        mul_le_mul_of_nonneg_left hgC_norm (stokesKSpec_nonneg hL HL)
    _ ≤ (stokesKSpec hL HL + 1) * (1 + Lz ^ 2) * ‖A_E‖ := by
        nlinarith [norm_nonneg A_E, sq_nonneg Lz]

/-! ## 4. Step B: Time derivative of `‖∇ w(t)‖² / 2` and slicewise Stokes inequality -/

set_option maxHeartbeats 800000 in
private lemma hasDerivAt_normGrad_sq_half {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hdt_m : MemLp (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) 2 (pipeMeasure Lz))
    (hlap_m : MemLp (lap3R (fluctuation Lz μ t (u t))) 2 (pipeMeasure Lz)) :
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let dt_E : PipeSlice Lz := hdt_m.toLp (fun x => deriv (fun s => w s x) t)
    let lap_E : PipeSlice Lz := hlap_m.toLp (lap3R (w t))
    let dq_E : PipeSlice Lz :=
      haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
        (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
      (closedZeroAxialGradSubmodule Lz).starProjection lap_E
    HasDerivAt (fun s => normGradL2Pipe Lz (w s) ^ 2 / 2) (inner ℝ dt_E (-lap_E + dq_E)) t := by
  intro w dt_E lap_E dq_E
  haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hw_joint : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => w q.1 q.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  -- Smoothness of spatial partial derivatives on `(0, Tmax) × closedPipe`
  have htube_unique : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
  let D_sp (i : Fin 3) : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (0, basis3 i)
  let D_t : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (1, 0)
  let D_tsp (i : Fin 3) : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (D_sp i) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (1, 0)
  have hD_sp_sm (i : Fin 3) : ContDiffOn ℝ ∞ (D_sp i) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    (hw_joint.fderivWithin htube_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD_t_sm : ContDiffOn ℝ ∞ D_t (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    (hw_joint.fderivWithin htube_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD_tsp_sm (i : Fin 3) : ContDiffOn ℝ ∞ (D_tsp i) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    ((hD_sp_sm i).fderivWithin htube_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD_sp_eq (i : Fin 3) {s : ℝ} (hs_m : s ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
      D_sp i (s, x) = partial3 i (w s) x := by
    have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
    have hmem : (s, x) ∈ Ioo (0 : ℝ) Tmax ×ˢ PipeOpen := ⟨hs_m, hx⟩
    have hnhds : Ioo (0 : ℝ) Tmax ×ˢ closedPipe ∈ 𝓝 (s, x) :=
      Filter.mem_of_superset (hopen.mem_nhds hmem) (Set.prod_mono Subset.rfl open_sub_closed)
    dsimp only [D_sp]
    rw [fderivWithin_of_mem_nhds hnhds]
    have hd := (hw_joint.contDiffAt hnhds).differentiableAt (by simp)
    have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    unfold partial3
    change fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) (s, x) (0, basis3 i) = fderiv ℝ (w s) x (basis3 i)
    erw [hcomp.fderiv]; rfl
  have hD_t_eq {s : ℝ} (hs_m : s ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ closedPipe) :
      D_t (s, x) = deriv (fun r => w r x) s := by
    have hcd : HasFDerivWithinAt (fun p : ℝ × Space3 => w p.1 p.2)
        (fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) (s, x))
        (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) (s, x) :=
      (hw_joint.differentiableOn (by simp) (s, x) ⟨hs_m, hx⟩).hasFDerivWithinAt
    have hline : HasDerivAt (fun r : ℝ => (r, x)) (1, (0 : Space3)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hmaps : MapsTo (fun r : ℝ => (r, x)) (Ioo (0 : ℝ) Tmax) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
      fun r hr => ⟨hr, hx⟩
    have hcomp := hcd.comp_hasDerivWithinAt s hline.hasDerivWithinAt hmaps
    have hopen : HasDerivAt (fun r => w r x) (D_t (s, x)) s :=
      hcomp.hasDerivAt (isOpen_Ioo.mem_nhds hs_m)
    exact hopen.deriv.symm
  have hD_sp_deriv (i : Fin 3) {s : ℝ} (hs_m : s ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ closedPipe) :
      HasDerivAt (fun r => D_sp i (r, x)) (D_tsp i (s, x)) s := by
    have hcd := ((hD_sp_sm i).differentiableOn (by simp) (s, x) ⟨hs_m, hx⟩).hasFDerivWithinAt
    have hline : HasDerivAt (fun r : ℝ => (r, x)) (1, (0 : Space3)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hmaps : MapsTo (fun r : ℝ => (r, x)) (Ioo (0 : ℝ) Tmax) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
      fun r hr => ⟨hr, hx⟩
    exact (hcd.comp_hasDerivWithinAt s hline.hasDerivWithinAt hmaps).hasDerivAt
      (isOpen_Ioo.mem_nhds hs_m)
  -- Pick `δ > 0` so `closedBall t δ ⊆ Ioo 0 Tmax` and bound `F'(s, x)` uniformly on `closedBall t δ × closedPipe`
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  set ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_sub : Metric.closedBall t ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
    rw [Metric.mem_closedBall] at hs_m
    have hε_eq : ε = δ / 2 := rfl
    exact hδ_sub (show dist s t < δ by linarith)
  let F : ℝ → Space3 → ℝ := fun s x => (∑ i : Fin 3, ‖D_sp i (s, x)‖ ^ 2) / 2
  let F' : ℝ → Space3 → ℝ := fun s x => ∑ i : Fin 3, inner ℝ (D_tsp i (s, x)) (D_sp i (s, x))
  have hF'_cont : ContinuousOn (fun q : ℝ × Space3 => F' q.1 q.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    continuousOn_finset_sum _ fun i _ => (hD_tsp_sm i).continuousOn.inner (hD_sp_sm i).continuousOn
  have hK_comp : IsCompact (Metric.closedBall t ε ×ˢ ({x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz})) :=
    (isCompact_closedBall t ε).prod (closedPipe_slab_compact hL)
  have hK_sub : Metric.closedBall t ε ×ˢ {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} ⊆
      Ioo (0 : ℝ) Tmax ×ˢ closedPipe :=
    Set.prod_mono hε_sub fun _ hx => hx.1
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF'_cont.mono hK_sub)
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hbd_int : Integrable (fun _ : Space3 => max M 0) (pipeMeasure Lz) := integrable_const (max M 0)
  have hdiff_int : HasDerivAt (fun s => ∫ x, F s x ∂pipeMeasure Lz) (∫ x, F' t x ∂pipeMeasure Lz) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := fun _ => max M 0)
      (Metric.ball_mem_nhds t hε_pos) ?_ ?_ ?_ ?_ hbd_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hε_pos] with s hs_b
      have hsm : s ∈ Ioo (0 : ℝ) Tmax := hε_sub (Metric.ball_subset_closedBall hs_b)
      have hc : ContinuousOn (F s) closedPipe :=
        (continuousOn_finset_sum _ fun i _ =>
          ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hx => ⟨hsm, hx⟩).norm.pow 2).div_const 2
      exact (hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
    · have hc : ContinuousOn (F t) closedPipe :=
        (continuousOn_finset_sum _ fun i _ =>
          ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hx => ⟨ht, hx⟩).norm.pow 2).div_const 2
      exact continuous_pipe_integrable hc
    · have hc : ContinuousOn (F' t) closedPipe :=
        continuousOn_finsetSum _ fun i _ =>
          ((hD_tsp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩).inner
            ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
      exact (hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs_b
      have hs_cb : s ∈ Metric.closedBall t ε := Metric.ball_subset_closedBall hs_b
      have hq_mem : (s, x) ∈ Metric.closedBall t ε ×ˢ {y : Space3 | radSq3 y ≤ 1 ∧ y 2 ∈ Icc (0 : ℝ) Lz} :=
        ⟨hs_cb, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩
      exact (hM (s, x) hq_mem).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs_b
      have hsm : s ∈ Ioo (0 : ℝ) Tmax := hε_sub (Metric.ball_subset_closedBall hs_b)
      have hx_cl : x ∈ closedPipe := open_sub_closed hx.1
      have hterm (i : Fin 3) : HasDerivAt (fun r => ‖D_sp i (r, x)‖ ^ 2)
          (2 * inner ℝ (D_tsp i (s, x)) (D_sp i (s, x))) s := by
        have hd := hD_sp_deriv i hsm hx_cl
        have h1 := hd.inner ℝ hd
        have heq : (fun r => inner ℝ (D_sp i (r, x)) (D_sp i (r, x))) = fun r => ‖D_sp i (r, x)‖ ^ 2 :=
          funext fun r => real_inner_self_eq_norm_sq _
        rw [heq] at h1
        refine h1.congr_deriv ?_
        rw [real_inner_comm (D_sp i (s, x)) (D_tsp i (s, x))]; ring
      have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
      have hdiv := hsum.div_const 2
      refine hdiv.congr_deriv ?_
      dsimp only [F']
      rw [← Finset.mul_sum]; ring
  -- `∫ F s = normGradL2Pipe Lz (w s) ^ 2 / 2` near `t`
  have hfeq : (fun s => ∫ x, F s x ∂pipeMeasure Lz) =ᶠ[𝓝 t]
      fun s => normGradL2Pipe Lz (w s) ^ 2 / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_m
    have hws_sm : ContDiffOn ℝ ∞ (w s) closedPipe :=
      hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hs_m, hx⟩
    have hws_per : ∀ x ∈ PipeOpen, w s (shiftZ Lz x) = w s x := fun x _ => by
      unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.1 x]; rfl
    rw [normGradL2Pipe_eq_classical hL hws_sm hws_per, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    dsimp only [F]; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hD_sp_eq i hs_m hx.1]
  have hd_grad := hdiff_int.congr_of_eventuallyEq hfeq.symm
  -- Identify `∫ F' t = inner ℝ dt_E (-lap_E + dq_E)`
  have hwt_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hwt_per : IsAxialPeriodic Lz (w t) := fun x => by
    unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
  have hwt_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w t (mkSpace3 (x 0) (x 1) z) = 0 := by
    intro x hx
    have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
      hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
    exact fluctuation_zero_axial hL (hu_sm.mono open_sub_closed).continuousOn hx
  let dt_g : Space3 → Space3 := fun x => if radSq3 x ≤ 1 then D_t (t, x) else 0
  have hdt_sm : ContDiffOn ℝ ∞ dt_g closedPipe :=
    (hD_t_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩).congr fun x hx => by
      simp [dt_g, show radSq3 x ≤ 1 from hx]
  have hdt_eq_deriv (x : Space3) (hx : x ∈ closedPipe) : dt_g x = deriv (fun s => w s x) t := by
    simp [dt_g, show radSq3 x ≤ 1 from hx, hD_t_eq ht hx]
  have hdt_per : IsAxialPeriodic Lz dt_g := fun x => by
    have hr : radSq3 (shiftZ Lz x) = radSq3 x := by simp [radSq3, shiftZ, mkSpace3]
    by_cases hx : radSq3 x ≤ 1
    · have hxs : shiftZ Lz x ∈ closedPipe := by simpa [closedPipe, hr] using hx
      rw [hdt_eq_deriv _ hxs, hdt_eq_deriv _ hx]
      have hfun : (fun s => w s (shiftZ Lz x)) =ᶠ[𝓝 t] fun s => w s x := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_m
        unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.1 x]; rfl
      exact hfun.deriv_eq
    · simp [dt_g, hr, hx]
  have hdt_wall : ∀ x, radSq3 x = 1 → dt_g x = 0 := fun x hx => by
    rw [hdt_eq_deriv x (by show radSq3 x ≤ 1; linarith)]
    have hfun : (fun s => w s x) =ᶠ[𝓝 t] fun _ => (0 : Space3) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_m
      have huw := (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.2.2.2
      have he (z : ℝ) : u s (mkSpace3 (x 0) (x 1) z) = 0 := huw _ hx
      simp [w, fluctuation, nonZeroAxialR, axialMeanR, huw x hx, he]
    rw [hfun.deriv_eq, deriv_const]
  have hdt_div : ∀ x ∈ PipeOpen, div3R dt_g x = 0 := fun x hx => by
    have hdiv_all : ∀ q ∈ Tube Tmax, div3R (timeSlice (fun p : ℝ × Space3 => w p.1 p.2) q.1) q.2 = 0 := by
      rintro ⟨s, y⟩ ⟨hs_m, hy⟩
      have hu_open := (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).1
      have hu_per := (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.1
      exact fluctuation_div hL hu_open hu_per (fun z hz => (hs.2.2.2.2.2.2.2 s hs_m.1 hs_m.2 z hz).2) μ s hy
    have hw_open : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (Tube Tmax) :=
      hw_joint.mono (Set.prod_mono Subset.rfl open_sub_closed)
    have htd := tested_div hw_open hdiv_all (some (1, 0)) (p := (t, x)) ⟨ht, hx⟩
    have hcongr : dt_g =ᶠ[𝓝 x] fun y => timeSlice (tested (some (1, 0)) (fun p : ℝ × Space3 => w p.1 p.2)) t y := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      rw [hdt_eq_deriv y (open_sub_closed hy)]
      have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
      have hmem_ty : (t, y) ∈ Ioo (0 : ℝ) Tmax ×ˢ PipeOpen := ⟨ht, hy⟩
      have hd := (hw_open.contDiffAt (hopen.mem_nhds hmem_ty)).differentiableAt (by simp)
      have hline : HasDerivAt (fun r : ℝ => (r, y)) (1, (0 : Space3)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv
    unfold div3R partial3 at htd ⊢
    refine (Finset.sum_congr rfl fun i _ => ?_).trans htd
    have hc_i : (fun y => dt_g y i) =ᶠ[𝓝 x]
        fun y => timeSlice (tested (some (1, 0)) (fun p : ℝ × Space3 => w p.1 p.2)) t y i :=
      hcongr.mono fun y hy => congrArg (fun v : Space3 => v i) hy
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) hc_i.fderiv_eq
  -- Symmetry of mixed partials: `D_tsp i (t, x) = partial3 i dt_g x` on `PipeOpen`
  have hsym (i : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) : D_tsp i (t, x) = partial3 i dt_g x := by
    have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
    have hnhds : Ioo (0 : ℝ) Tmax ×ˢ closedPipe ∈ 𝓝 (t, x) :=
      Filter.mem_of_superset (hopen.mem_nhds ⟨ht, hx⟩) (Set.prod_mono Subset.rfl open_sub_closed)
    have hcd := hw_joint.contDiffAt hnhds
    have hdsym := hcd.isSymmSndFDerivAt (by simp) (1, (0 : Space3)) (0, basis3 i)
    have hfd_sp : D_sp i =ᶠ[𝓝 (t, x)] fun q => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) q (0, basis3 i) := by
      filter_upwards [hopen.mem_nhds ⟨ht, hx⟩] with q hq
      dsimp only [D_sp]
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hq) (Set.prod_mono Subset.rfl open_sub_closed))]
    have hfd_t : D_t =ᶠ[𝓝 (t, x)] fun q => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) q (1, 0) := by
      filter_upwards [hopen.mem_nhds ⟨ht, hx⟩] with q hq
      dsimp only [D_t]
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hq) (Set.prod_mono Subset.rfl open_sub_closed))]
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2)) (t, x) :=
      (hcd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hlhs : D_tsp i (t, x) = fderiv ℝ (fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2)) (t, x) (1, 0) (0, basis3 i) := by
      dsimp only [D_tsp]
      rw [fderivWithin_of_mem_nhds hnhds, hfd_sp.fderiv_eq,
        fderiv_clm_apply hd_fderiv (differentiableAt_const _)]
      simp
    have hrhs : partial3 i dt_g x = fderiv ℝ (fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2)) (t, x) (0, basis3 i) (1, 0) := by
      have hdt_eq : dt_g =ᶠ[𝓝 x] fun y => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) (t, y) (1, 0) := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
        have hmem_y : (t, y) ∈ Ioo (0 : ℝ) Tmax ×ˢ PipeOpen := ⟨ht, hy⟩
        have hnhds_y : Ioo (0 : ℝ) Tmax ×ˢ closedPipe ∈ 𝓝 (t, y) :=
          Filter.mem_of_superset (hopen.mem_nhds hmem_y) (Set.prod_mono Subset.rfl open_sub_closed)
        simp only [dt_g, show radSq3 y ≤ 1 from open_sub_closed hy, ↓reduceIte, D_t]
        rw [fderivWithin_of_mem_nhds hnhds_y]
      unfold partial3
      rw [hdt_eq.fderiv_eq]
      have hinner : DifferentiableAt ℝ (fun q => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) q (1, 0)) (t, x) :=
        hd_fderiv.clm_apply (differentiableAt_const _)
      have hcomp := hinner.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      change fderiv ℝ (fun y => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) (t, y) (1, 0)) x (basis3 i) = _
      erw [hcomp.fderiv]
      change fderiv ℝ (fun q => fderiv ℝ (fun p : ℝ × Space3 => w p.1 p.2) q (1, 0)) (t, x) (0, basis3 i) = _
      rw [fderiv_clm_apply hd_fderiv (differentiableAt_const _)]
      simp
    rw [hlhs, hrhs, hdsym]
  -- Integration by parts: `∫ F' t = -∫ inner (dt_g x) (lap3R (w t) x) = inner dt_E (-lap_E)`
  have hibp : (∫ x, F' t x ∂pipeMeasure Lz) = inner ℝ dt_E (-lap_E) := by
    let f_div (i : Fin 3) (x : Space3) : ℝ := inner ℝ (dt_g x) (D_sp i (t, x))
    have hf_sm (i : Fin 3) : ContDiffOn ℝ ∞ (f_div i) closedPipe :=
      hdt_sm.inner ℝ ((hD_sp_sm i).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩)
    have hf_wall (i : Fin 3) (x : Space3) (hx : radSq3 x = 1) : f_div i x = 0 := by
      simp [f_div, hdt_wall x hx]
    have hf_per (i : Fin 3) (x : Space3) (hx : x ∈ PipeOpen) : f_div i (shiftZ Lz x) = f_div i x := by
      have hxs : shiftZ Lz x ∈ PipeOpen := hx
      dsimp only [f_div]
      rw [hdt_per x, hD_sp_eq i ht hxs, partial3_periodic hwt_per i, ← hD_sp_eq i ht hx]
    have hdiv_zero := integrate_divergence (f := f_div) (g := fun x => F' t x + inner ℝ (dt_g x) (lap3R (w t) x)) hL
      hf_wall hf_per hf_sm fun x hx => by
        have hwt_o := hwt_sm.mono open_sub_closed
        have hdt_o := hdt_sm.mono open_sub_closed
        rw [lap_vector (hwt_o.differentiableOn (by simp)) (fun i => (partial3_smooth hwt_o i).differentiableOn (by simp)) hx,
          inner_sum]
        dsimp only [F']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfeq_i : f_div i =ᶠ[𝓝 x] fun y => inner ℝ (dt_g y) (partial3 i (w t) y) := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
          simp only [f_div, hD_sp_eq i ht hy]
        have hd1 := (hdt_o.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
        have hd2 := ((partial3_smooth hwt_o i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
        have hfd_inner := fderiv_inner_apply ℝ hd1 hd2 (basis3 i)
        change inner ℝ (D_tsp i (t, x)) (D_sp i (t, x)) + inner ℝ (dt_g x) (partial3 i (partial3 i (w t)) x) =
          fderiv ℝ (f_div i) x (basis3 i)
        rw [hfeq_i.fderiv_eq, hfd_inner, hsym i hx, hD_sp_eq i ht hx]
        change inner ℝ (partial3 i dt_g x) (partial3 i (w t) x) + inner ℝ (dt_g x) (partial3 i (partial3 i (w t)) x) =
          inner ℝ (dt_g x) (partial3 i (partial3 i (w t)) x) + inner ℝ (partial3 i dt_g x) (partial3 i (w t) x)
        rw [add_comm]
    have hi_F' : Integrable (fun x => F' t x) (pipeMeasure Lz) :=
      continuous_pipe_integrable (continuousOn_finsetSum _ fun i _ =>
        ((hD_tsp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩).inner
          ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩))
    have hdt_g_m : MemLp dt_g 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hdt_sm.continuousOn.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hdt_sm.continuousOn.norm.pow 2))
    have hi_lap : Integrable (fun x => inner ℝ (dt_g x) (lap3R (w t) x)) (pipeMeasure Lz) :=
      real_inner_integrable hdt_g_m hlap_m
    have hsum0 : (∫ x, (F' t x + inner ℝ (dt_g x) (lap3R (w t) x)) ∂pipeMeasure Lz) = 0 := hdiv_zero.2
    rw [integral_add hi_F' hi_lap] at hsum0
    rw [inner_neg_right, L2.inner_def]
    have hcongr : (∫ x, inner ℝ (dt_E x) (lap_E x) ∂pipeMeasure Lz) =
        ∫ x, inner ℝ (dt_g x) (lap3R (w t) x) ∂pipeMeasure Lz := by
      refine integral_congr_ae ?_
      filter_upwards [hdt_m.coeFn_toLp, hlap_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
      rw [a, b, hdt_eq_deriv x (open_sub_closed hx.1)]
    rw [hcongr]; linarith
  -- Pressure orthogonality: `inner ℝ dt_E dq_E = 0`
  have hdt_dq0 : inner ℝ dt_E dq_E = 0 := by
    obtain ⟨_, p_seq, _, hgp_m, hp_prop, _, hgrad_tend, _⟩ :=
      stokes_pressure_interpolation hL hwt_sm hwt_per hwt_zero hlap_m
    have ht_lim : Tendsto (fun m => inner ℝ dt_E ((hgp_m m).toLp (grad3R (p_seq m)))) atTop (𝓝 (inner ℝ dt_E dq_E)) :=
      tendsto_const_nhds.inner hgrad_tend
    have hz (m : ℕ) : inner ℝ dt_E ((hgp_m m).toLp (grad3R (p_seq m))) = 0 := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans
        (pressure_work_zero hL hdt_sm hdt_per hdt_wall hdt_div (hp_prop m).1 (hp_prop m).2.1).2
      filter_upwards [hdt_m.coeFn_toLp, (hgp_m m).coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
      rw [a, b, hdt_eq_deriv x (open_sub_closed hx.1), real_inner_comm]
    exact tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr fun m => (hz m).symm)
  rw [inner_add_right, ← hibp, hdt_dq0, add_zero]
  exact hd_grad

/-- Elementary weighted Young inequality: `a^{4/3} b^{2/3} ≤ (2/3) (B/A)^{2/3} a^2 + (1/3) (A/B)^{4/3} b^2`. -/
private lemma young_four_thirds_two_thirds {a b A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 < A) (hB : 0 < B) :
    a ^ (4 / 3 : ℝ) * b ^ (2 / 3 : ℝ) ≤
      (2 / 3 : ℝ) * (B / A) ^ (2 / 3 : ℝ) * a ^ 2 +
      (1 / 3 : ℝ) * (A / B) ^ (4 / 3 : ℝ) * b ^ 2 := by
  set x := (a / A) ^ (2 / 3 : ℝ)
  set y := (b / B) ^ (2 / 3 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg (div_nonneg ha hA.le) _
  have hy : 0 ≤ y := Real.rpow_nonneg (div_nonneg hb hB.le) _
  have hcubic : 3 * (x ^ 2 * y) ≤ 2 * x ^ 3 + y ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (x - y)) (show 0 ≤ 2 * x + y by linarith)]
  have hx2 : x ^ 2 = (a / A) ^ (4 / 3 : ℝ) := by
    dsimp only [x]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_nonneg ha hA.le)]; norm_num
  have hx3 : x ^ 3 = (a / A) ^ 2 := by
    dsimp only [x]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_nonneg ha hA.le)]; norm_num
  have hy3 : y ^ 3 = (b / B) ^ 2 := by
    dsimp only [y]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_nonneg hb hB.le)]; norm_num
  rw [hx2, hx3, hy3] at hcubic
  have h1 : (a / A) ^ (4 / 3 : ℝ) * (b / B) ^ (2 / 3 : ℝ) ≤
      (2 / 3 : ℝ) * (a / A) ^ 2 + (1 / 3 : ℝ) * (b / B) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg hA.le (4 / 3 : ℝ)) (Real.rpow_nonneg hB.le (2 / 3 : ℝ)))
  have hl : A ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ) * ((a / A) ^ (4 / 3 : ℝ) * (b / B) ^ (2 / 3 : ℝ)) =
      a ^ (4 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
    rw [Real.div_rpow ha hA.le, Real.div_rpow hb hB.le]
    have hA' : A ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    have hB' : B ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    field_simp [hA', hB']
  have hr1 : A ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ) * ((2 / 3 : ℝ) * (a / A) ^ 2) =
      (2 / 3 : ℝ) * (B / A) ^ (2 / 3 : ℝ) * a ^ 2 := by
    rw [div_pow, Real.div_rpow hB.le hA.le]
    have hA2 : A ^ (4 / 3 : ℝ) * A ^ (2 / 3 : ℝ) = A ^ 2 := by
      rw [← Real.rpow_add hA]; norm_num
    have hAp : A ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    have hAn : A ^ 2 ≠ 0 := (pow_pos hA 2).ne'
    field_simp [hAp, hAn]; rw [← hA2]; ring
  have hr2 : A ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ) * ((1 / 3 : ℝ) * (b / B) ^ 2) =
      (1 / 3 : ℝ) * (A / B) ^ (4 / 3 : ℝ) * b ^ 2 := by
    rw [div_pow, Real.div_rpow hA.le hB.le]
    have hB2 : B ^ (2 / 3 : ℝ) * B ^ (4 / 3 : ℝ) = B ^ 2 := by
      rw [← Real.rpow_add hB]; norm_num
    have hBp : B ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have hBn : B ^ 2 ≠ 0 := (pow_pos hB 2).ne'
    field_simp [hBp, hBn]; rw [← hB2]; ring
  rw [hl, mul_add, hr1, hr2] at hmul
  exact hmul

set_option maxHeartbeats 1200000 in
/-- Single-slice Stokes energy differential inequality at `t ∈ Ioo 0 Tmax`. -/
private lemma stokes_slice_ineq {Lz ν μ Tmax t D_t R_t H_t : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hDt : normL2Pipe Lz (WfieldR (partial3 2 (fluctuation Lz μ t (u t)))) ≤ D_t)
    (hRt : normL2Pipe Lz (WfieldR (fluctuation Lz μ t (u t))) ≤ R_t)
    (hHt : normL2Pipe Lz (forcingField Lz μ u t) ≤ H_t) :
    let w := fun s => fluctuation Lz μ s (u s)
    let G := fun s => normGradL2Pipe Lz (w s)
    ν * normH2Pipe Lz (w t) ≤ stokesKe Lz hL HL *
        (normL2Pipe Lz (fun x => deriv (fun s => w s x) t) + μ * normL2Pipe Lz (w t) +
          normL2Pipe Lz (weakDerivPipe Lz 2 (w t)) + 2 * R_t + H_t) ∧
    ∃ dG2 : ℝ, HasDerivAt (fun s => G s ^ 2) dG2 t ∧
      dG2 + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2 ≤
        (16 + 2 * stokesCp Lz hL HL) *
          ((1 + μ) * G t ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * R_t ^ 2 +
           ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
  intro w G
  haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hu_per : IsAxialPeriodic Lz (u t) := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have hu_wall : ∀ x, radSq3 x = 1 → u t x = 0 := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.2.2
  have hw_joint : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => w q.1 q.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
    unfold w fluctuation nonZeroAxialR; rw [hu_per x]; rfl
  have hw_wall : ∀ x, radSq3 x = 1 → w t x = 0 := fun x hx => by
    unfold w fluctuation nonZeroAxialR axialMeanR
    have he (z : ℝ) : u t (mkSpace3 (x 0) (x 1) z) = 0 := hu_wall _ hx
    simp [hu_wall x hx, he]
  have hw_div : ∀ x ∈ PipeOpen, div3R (w t) x = 0 := fun x hx =>
    fluctuation_div hL (hu_sm.mono open_sub_closed) hu_per (fun y hy => (hs.2.2.2.2.2.2.2 t ht.1 ht.2 y hy).2) μ t hx
  have hw_dz_div : ∀ x ∈ PipeOpen, div3R (partial3 2 (w t)) x = 0 := fun x hx => by
    have hdiv_all : ∀ q ∈ Tube Tmax, div3R (timeSlice (fun p : ℝ × Space3 => w p.1 p.2) q.1) q.2 = 0 := by
      rintro ⟨s, y⟩ ⟨hs_m, hy⟩
      exact fluctuation_div hL (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).1 (hs.2.2.2.2.2.1 s hs_m.1 hs_m.2).2.1
        (fun z hz => (hs.2.2.2.2.2.2.2 s hs_m.1 hs_m.2 z hz).2) μ s hy
    have hw_open := hw_joint.mono (Set.prod_mono Subset.rfl open_sub_closed)
    have htd := tested_div hw_open hdiv_all (some Zdirection) (p := (t, x)) ⟨ht, hx⟩
    have he : partial3 2 (w t) =ᶠ[𝓝 x] timeSlice (tested (some Zdirection) (fun p : ℝ × Space3 => w p.1 p.2)) t := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      exact tube_axial hw_open (p := (t, y)) ⟨ht, hy⟩
    unfold div3R partial3 at htd ⊢
    refine (Finset.sum_congr rfl fun i _ => ?_).trans htd
    have hc_i : (fun y => partial3 2 (w t) y i) =ᶠ[𝓝 x]
        fun y => timeSlice (tested (some Zdirection) (fun p : ℝ × Space3 => w p.1 p.2)) t y i :=
      he.mono fun y hy => congrArg (fun v : Space3 => v i) hy
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) hc_i.fderiv_eq
  have hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w t (mkSpace3 (x 0) (x 1) z) = 0 :=
    fun _ hx => fluctuation_zero_axial hL (hu_sm.mono open_sub_closed).continuousOn hx
  -- MemLp for all terms in `fluctuation_equation`
  have hmem_of_cont {F : Type} [NormedAddCommGroup F] {f g : Space3 → F}
      (hf : ContinuousOn f closedPipe) (hae : ∀ x ∈ PipeOpen, f x = g x) : MemLp g 2 (pipeMeasure Lz) :=
    ((memLp_two_iff_integrable_sq_norm
      ((hf.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.norm.pow 2))).ae_eq
      (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hae x hx.1)
  have hw_m : MemLp (w t) 2 (pipeMeasure Lz) := hmem_of_cont hw_sm.continuousOn fun _ _ => rfl
  have hdt_m : MemLp (fun x => deriv (fun s => w s x) t) 2 (pipeMeasure Lz) := by
    have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) := isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
    let dt_c : Space3 → Space3 := fun x =>
      fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) (t, x) (1, 0)
    have hc : ContinuousOn dt_c closedPipe :=
      ((hw_joint.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩
    refine hmem_of_cont hc fun x hx => ?_
    have hcd := (hw_joint.differentiableOn (by simp) (t, x) ⟨ht, open_sub_closed hx⟩).hasFDerivWithinAt
    have hline : HasDerivAt (fun r : ℝ => (r, x)) (1, (0 : Space3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hmaps : MapsTo (fun r : ℝ => (r, x)) (Ioo (0 : ℝ) Tmax) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
      fun r hr => ⟨hr, open_sub_closed hx⟩
    exact ((hcd.comp_hasDerivWithinAt t hline.hasDerivWithinAt hmaps).hasDerivAt
      (isOpen_Ioo.mem_nhds ht)).deriv.symm
  have hlap_m : MemLp (lap3R (w t)) 2 (pipeMeasure Lz) := by
    let l_c : Space3 → Space3 := fun x => ∑ i : Fin 3,
      fderivWithin ℝ (fun y => fderivWithin ℝ (w t) closedPipe y (basis3 i)) closedPipe x (basis3 i)
    have hc : ContinuousOn l_c closedPipe :=
      continuousOn_finset_sum _ fun i _ =>
        (((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).fderivWithin
          closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const |>.continuousOn
    refine hmem_of_cont hc fun x hx => ?_
    rw [lap_vector ((hw_sm.mono open_sub_closed).differentiableOn (by simp))
      (fun i => (partial3_smooth (hw_sm.mono open_sub_closed) i).differentiableOn (by simp)) hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn := Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed
    rw [fderivWithin_of_mem_nhds hn]
    have he : (fun y => fderivWithin ℝ (w t) closedPipe y (basis3 i)) =ᶠ[𝓝 x] partial3 i (w t) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      unfold partial3; rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
    unfold partial3; rw [he.fderiv_eq]; rfl
  have hadv_m : MemLp (shear (w t)) 2 (pipeMeasure Lz) := by
    let a_c : Space3 → Space3 := fun x => poiseuilleV x • fderivWithin ℝ (w t) closedPipe x (basis3 2)
    have hc : ContinuousOn a_c closedPipe :=
      base_smooth.continuous.continuousOn.smul
        ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    refine hmem_of_cont hc fun x hx => ?_
    unfold a_c shear partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hlift_m : MemLp (fun x => pipeLift x (w t x)) 2 (pipeMeasure Lz) := by
    have hc : ContinuousOn (fun x => pipeLift x (w t x)) closedPipe := by
      have he : (fun x => pipeLift x (w t x)) = fun x => (x 0 * w t x 0 + x 1 * w t x 1) • basis3 2 := by
        funext x; ext i; fin_cases i <;> simp [pipeLift, mkSpace3, basis3]
      rw [he]
      have h0 : ContinuousOn (fun x => w t x 0) closedPipe :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn
      have h1 : ContinuousOn (fun x => w t x 1) closedPipe :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn
      exact ((((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul h0).add
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul h1)).smul continuousOn_const)
    exact hmem_of_cont hc fun _ _ => rfl
  -- Pressure potential `p_P x := exp(μ t) * nonZeroAxialScalar Lz (P t) x` is in `zeroAxialGradSubmodule Lz`!
  have hP_sm : ContDiffOn ℝ ∞ (P t) closedPipe := (hs.2.2.2.2.2.2.1.2 t ht).2.2
  have hP_per : IsAxialPeriodic Lz (P t) := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.2.1
  let p_P : Space3 → ℝ := fun x => Real.exp (μ * t) * nonZeroAxialScalar Lz (P t) x
  have hpP_sm : ContDiffOn ℝ ∞ p_P closedPipe := by
    let p_vec : ℝ → Space3 → Space3 := fun _ x => P t x • basis3 0
    have hpv_sm : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => p_vec q.1 q.2) (closedTube 1) :=
      (hP_sm.comp contDiffOn_snd fun _ hq => hq.2).smul contDiffOn_const
    have hfl_sm := fluctuation_closed_smooth (T := 1) hL.le 0 hpv_sm
    have hcomp : ContDiffOn ℝ ∞ (fun x : Space3 => Real.exp (μ * t) * fluctuation Lz 0 (1 / 2) (p_vec (1 / 2)) x 0) closedPipe :=
      contDiffOn_const.mul (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hfl_sm).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨⟨by norm_num, by norm_num⟩, hx⟩)
    refine hcomp.congr fun x _ => ?_
    unfold p_P nonZeroAxialScalar axialMeanScalar fluctuation nonZeroAxialR axialMeanR p_vec
    simp only [zero_mul, Real.exp_zero, one_smul, integral_smul_const, smul_smul]
    simp [basis3]
  have hpP_per : ∀ x ∈ PipeOpen, p_P (shiftZ Lz x) = p_P x := fun x _ => by
    unfold p_P nonZeroAxialScalar axialMeanScalar; rw [hP_per x]; simp [shiftZ, mkSpace3]
  have hpP_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p_P (mkSpace3 (x 0) (x 1) z) = 0 := fun x hx => by
    have hline_c : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
      have he : (fun z => mkSpace3 (x 0) (x 1) z) = fun z => x 0 • basis3 0 + x 1 • basis3 1 + z • basis3 2 := by
        funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
      rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hi : IntegrableOn (fun z => P t (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
      ((hP_sm.continuousOn.comp hline_c.continuousOn fun z _ => by
        simpa [closedPipe, radSq3, mkSpace3] using open_sub_closed hx).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hmc (z : ℝ) : axialMeanScalar Lz (P t) (mkSpace3 (x 0) (x 1) z) = axialMeanScalar Lz (P t) x := by
      unfold axialMeanScalar; simp [mkSpace3]
    unfold p_P nonZeroAxialScalar; simp_rw [hmc]
    rw [integral_const_mul, integral_sub hi (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
    unfold axialMeanScalar; field_simp [hL.ne']; ring
  have hgradP_ae : ∀ᵐ x ∂pipeMeasure Lz, fluctuation Lz μ t (grad3R (P t)) x = grad3R p_P x := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    ext i
    have hd : DifferentiableAt ℝ (nonZeroAxialScalar Lz (P t)) x :=
      ((hP_sm.mono open_sub_closed).sub (meanScalar_smooth_open Lz (hP_sm.mono open_sub_closed))).differentiableOn
        (by simp) |>.differentiableAt (pipeOpen_isOpen.mem_nhds hx.1)
    change Real.exp (μ * t) * nonZeroAxialR Lz (grad3R (P t)) x i = partial3 i p_P x
    unfold p_P partial3
    rw [fderiv_const_mul hd (Real.exp (μ * t))]
    simpa [partial3] using (congrArg (Real.exp (μ * t) * ·)
      (nonZeroAxialScalar_partial hL (hP_sm.mono open_sub_closed) hP_per hx.1 i)).symm
  have hgradP_m : MemLp (fluctuation Lz μ t (grad3R (P t))) 2 (pipeMeasure Lz) :=
    (grad3R_memLp_closed hpP_sm).ae_eq (hgradP_ae.mono fun _ h => h.symm)
  have hh_m : MemLp (fun x => -fluctuation Lz μ t (advect3R (u t) (u t)) x) 2 (pipeMeasure Lz) := by
    -- From `fluctuation_equation`, `-fluctuation (advect3R) = dt - ν lap + shear + gradP - μ v - 2 lift`
    have h2lift : MemLp (fun x => (2 : ℝ) • pipeLift x (w t x)) 2 (pipeMeasure Lz) := hlift_m.const_smul (2 : ℝ)
    have hrhs_m : MemLp (fun x => deriv (fun s => w s x) t - ν • lap3R (w t) x + shear (w t) x +
        fluctuation Lz μ t (grad3R (P t)) x - μ • w t x - (2 : ℝ) • pipeLift x (w t x)) 2 (pipeMeasure Lz) :=
      ((((hdt_m.sub (hlap_m.const_smul ν)).add hadv_m).add hgradP_m).sub (hw_m.const_smul μ)).sub h2lift
    refine hrhs_m.ae_eq ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have heq := fluctuation_equation (μ := μ) hL hs ht hx.1
    dsimp only at heq
    change deriv (fun s => w s x) t - ν • lap3R (w t) x + poiseuilleV x • partial3 2 (w t) x +
      fluctuation Lz μ t (grad3R (P t)) x - μ • w t x - (2 : ℝ) • pipeLift x (w t x) =
      -fluctuation Lz μ t (advect3R (u t) (u t)) x
    rw [← sub_eq_zero] at heq ⊢; rw [← heq]; abel
  -- Build `PipeSlice Lz` elements
  let v_E : PipeSlice Lz := hw_m.toLp (w t)
  let dt_E : PipeSlice Lz := hdt_m.toLp (fun x => deriv (fun s => w s x) t)
  let lap_E : PipeSlice Lz := hlap_m.toLp (lap3R (w t))
  let dq_E : PipeSlice Lz := (closedZeroAxialGradSubmodule Lz).starProjection lap_E
  let A_E : PipeSlice Lz := -lap_E + dq_E
  let adv_E : PipeSlice Lz := hadv_m.toLp (shear (w t))
  let gradP_E : PipeSlice Lz := hgradP_m.toLp (fluctuation Lz μ t (grad3R (P t)))
  let lift_E : PipeSlice Lz := hlift_m.toLp (fun x => pipeLift x (w t x))
  let h_E : PipeSlice Lz := hh_m.toLp (fun x => -fluctuation Lz μ t (advect3R (u t) (u t)) x)
  -- Momentum equation in `PipeSlice Lz`
  have hmom : dt_E + ν • A_E + adv_E + (gradP_E - ν • dq_E) = μ • v_E + (2 : ℝ) • lift_E + h_E := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (dt_E + ν • A_E + adv_E) (gradP_E - ν • dq_E),
      Lp.coeFn_add (dt_E + ν • A_E) adv_E, Lp.coeFn_add dt_E (ν • A_E),
      Lp.coeFn_smul ν A_E, Lp.coeFn_add (-lap_E) dq_E, Lp.coeFn_neg lap_E,
      Lp.coeFn_sub gradP_E (ν • dq_E), Lp.coeFn_smul ν dq_E,
      Lp.coeFn_add (μ • v_E + (2 : ℝ) • lift_E) h_E, Lp.coeFn_add (μ • v_E) ((2 : ℝ) • lift_E),
      Lp.coeFn_smul μ v_E, Lp.coeFn_smul (2 : ℝ) lift_E,
      hdt_m.coeFn_toLp, hlap_m.coeFn_toLp, hadv_m.coeFn_toLp, hgradP_m.coeFn_toLp,
      hw_m.coeFn_toLp, hlift_m.coeFn_toLp, hh_m.coeFn_toLp,
      ae_restrict_mem (fund_measurable Lz)] with x e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
        fdt flap fadv fgp fv flift fh hx
    simp only [e1, e2, e3, e4, e7, e8, e9, e10, e11, e12, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    have hA_x : A_E x = -(lap3R (w t) x) + dq_E x := by
      change (-lap_E + dq_E) x = _; rw [e5, Pi.add_apply, e6, Pi.neg_apply, flap]
    rw [hA_x,
      show dt_E x = deriv (fun s => w s x) t from fdt,
      show adv_E x = shear (w t) x from fadv,
      show gradP_E x = fluctuation Lz μ t (grad3R (P t)) x from fgp,
      show v_E x = w t x from fv,
      show lift_E x = pipeLift x (w t x) from flift,
      show h_E x = -fluctuation Lz μ t (advect3R (u t) (u t)) x from fh]
    have heq := fluctuation_equation (μ := μ) hL hs ht hx.1
    dsimp only at heq
    have heq' : deriv (fun s => w s x) t - ν • lap3R (w t) x + shear (w t) x +
        fluctuation Lz μ t (grad3R (P t)) x =
        μ • w t x + (2 : ℝ) • pipeLift x (w t x) + (-fluctuation Lz μ t (advect3R (u t) (u t)) x) := by
      simpa [shear, sub_eq_add_neg] using heq
    rw [smul_add, smul_neg]
    rw [← sub_eq_zero] at heq' ⊢; rw [← heq']; abel
  -- Pair with `A_E`!
  have hA_orth : ∀ g ∈ closedZeroAxialGradSubmodule Lz, inner ℝ g A_E = 0 := fun g hg => by
    rw [real_inner_comm]
    have hor := Submodule.starProjection_inner_eq_zero lap_E g hg
    have hA_eq : A_E = -(lap_E - dq_E) := by dsimp only [A_E]; abel
    rw [hA_eq, inner_neg_left, hor, neg_zero]
  have hgp_mem : gradP_E ∈ closedZeroAxialGradSubmodule Lz :=
    Submodule.le_topologicalClosure (zeroAxialGradSubmodule Lz)
      ⟨p_P, hpP_sm, hpP_per, hpP_zero, by
        filter_upwards [hgradP_m.coeFn_toLp, hgradP_ae] with x a b; exact a.trans b⟩
  have hdq_mem : dq_E ∈ closedZeroAxialGradSubmodule Lz :=
    (closedZeroAxialGradSubmodule Lz).starProjection_apply_mem lap_E
  have hpress_orth : inner ℝ (gradP_E - ν • dq_E) A_E = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hA_orth gradP_E hgp_mem, hA_orth dq_E hdq_mem]
    simp
  -- Extract `q_t` and `p_seq` from `stokes_pressure_interpolation`
  obtain ⟨q_t, p_seq, hp_m, hgp_m, hp_prop, hq_tend, hgrad_tend, hq_norm⟩ :=
    stokes_pressure_interpolation hL hw_sm hw_per hw_zero hlap_m
  -- Work identities: `⟨v_E, A_E⟩ = G t ^ 2` and `⟨adv_E, A_E⟩ = -2 ⟨M, G_arr⟩ + 2 ⟨N, q_t⟩`
  have hwork_v : inner ℝ v_E A_E = G t ^ 2 := by
    have h_dq0 : inner ℝ v_E dq_E = 0 := by
      have ht_lim : Tendsto (fun m => inner ℝ v_E ((hgp_m m).toLp (grad3R (p_seq m)))) atTop (𝓝 (inner ℝ v_E dq_E)) :=
        tendsto_const_nhds.inner hgrad_tend
      have hz (m : ℕ) : inner ℝ v_E ((hgp_m m).toLp (grad3R (p_seq m))) = 0 := by
        rw [L2.inner_def]
        refine (integral_congr_ae ?_).trans
          (pressure_work_zero hL hw_sm hw_per hw_wall hw_div (hp_prop m).1 (hp_prop m).2.1).2
        filter_upwards [hw_m.coeFn_toLp, (hgp_m m).coeFn_toLp] with x a b; rw [a, b, real_inner_comm]
      exact tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr fun m => (hz m).symm)
    have h_lap : inner ℝ v_E (-lap_E) = G t ^ 2 := by
      rw [inner_neg_right, real_inner_comm, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      have hlz := lap_work_zero hL hw_sm hw_per hw_wall
      have hL_i : Integrable (fun x => inner ℝ (lap3R (w t) x) (w t x)) (pipeMeasure Lz) :=
        real_inner_integrable hlap_m hw_m
      have hG_i : Integrable (fun x => ‖gradArray (w t) x‖ ^ 2) (pipeMeasure Lz) :=
        (hlz.1.sub hL_i).congr (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring)
      have hsum0 := hlz.2; erw [integral_add hG_i hL_i] at hsum0
      have hc1 : (∫ x, inner ℝ (lap_E x) (v_E x) ∂pipeMeasure Lz) = ∫ x, inner ℝ (lap3R (w t) x) (w t x) ∂pipeMeasure Lz :=
        integral_congr_ae (by filter_upwards [hlap_m.coeFn_toLp, hw_m.coeFn_toLp] with x a b; rw [a, b])
      have hc2 : (∫ x, ‖gradArray (w t) x‖ ^ 2 ∂pipeMeasure Lz) = ∫ x, ∑ i : Fin 3, ‖partial3 i (w t) x‖ ^ 2 ∂pipeMeasure Lz :=
        integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [PiLp.norm_sq_eq_of_L2]; rfl)
      rw [hc1, ← hc2]; linarith
    dsimp only [A_E]; rw [inner_add_right, h_lap, h_dq0, add_zero]
  have hGarr_m : MemLp (gradArray (w t)) 2 (pipeMeasure Lz) := by
    let gc : Space3 → PiLp 2 (fun _ : Fin 3 => Space3) := fun x =>
      WithLp.toLp 2 fun i => fderivWithin ℝ (w t) closedPipe x (basis3 i)
    have hc : ContinuousOn gc closedPipe :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → Space3)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i =>
          ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
    refine hmem_of_cont hc fun x hx => ?_
    ext i : 1; change fderivWithin ℝ (w t) closedPipe x (basis3 i) = partial3 i (w t) x
    unfold partial3; rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hM_m : MemLp (fun x => shearTensor x (partial3 2 (w t) x)) 2 (pipeMeasure Lz) := by
    let mc : Space3 → PiLp 2 (fun _ : Fin 3 => Space3) := fun x =>
      shearTensor x (fderivWithin ℝ (w t) closedPipe x (basis3 2))
    have hc : ContinuousOn mc closedPipe :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → Space3)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i => by
          have hco : ContinuousOn (coordH i) closedPipe := by
            unfold coordH; split_ifs
            · exact continuousOn_const
            · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.continuousOn
          exact hco.smul ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
    refine hmem_of_cont hc fun x hx => ?_
    unfold mc partial3; rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hN_m : MemLp (WfieldR (partial3 2 (w t))) 2 (pipeMeasure Lz) := by
    let nc : Space3 → ℝ := fun x =>
      x 0 * fderivWithin ℝ (w t) closedPipe x (basis3 2) 0 + x 1 * fderivWithin ℝ (w t) closedPipe x (basis3 2) 1
    have hd2 : ContinuousOn (fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)) closedPipe :=
      ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hc : ContinuousOn nc closedPipe :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hd2)).add
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hd2))
    refine hmem_of_cont hc fun x hx => ?_
    unfold nc WfieldR partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  let G_E := hGarr_m.toLp (gradArray (w t))
  let M_E := hM_m.toLp (fun x => shearTensor x (partial3 2 (w t) x))
  let N_E := hN_m.toLp (WfieldR (partial3 2 (w t)))
  have hG_E_norm : ‖G_E‖ = G t := by
    apply le_antisymm
    · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [hGarr_m.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]; rfl
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      refine le_of_eq (integral_congr_ae ?_).symm
      filter_upwards [hGarr_m.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]; rfl
  have hM_E_le : ‖M_E‖ ≤ G t := by
    rw [← hG_E_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hM_m.coeFn_toLp, hGarr_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
    rw [a, b]; exact shearTensor_bound hx.1 (gradArray (w t) x)
  have hwork_adv : inner ℝ adv_E A_E = -2 * inner ℝ M_E G_E + 2 * inner ℝ N_E q_t := by
    have ht1 : Tendsto (fun m => inner ℝ adv_E (-lap_E + (hgp_m m).toLp (grad3R (p_seq m))) +
        2 * inner ℝ M_E G_E - 2 * inner ℝ N_E ((hp_m m).toLp (p_seq m))) atTop
        (𝓝 (inner ℝ adv_E A_E + 2 * inner ℝ M_E G_E - 2 * inner ℝ N_E q_t)) :=
      ((tendsto_const_nhds.inner (tendsto_const_nhds.add hgrad_tend)).add tendsto_const_nhds).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.inner hq_tend))
    have hz (m : ℕ) : inner ℝ adv_E (-lap_E + (hgp_m m).toLp (grad3R (p_seq m))) +
        2 * inner ℝ M_E G_E - 2 * inner ℝ N_E ((hp_m m).toLp (p_seq m)) = 0 := by
      have i1 := L2.integrable_inner (𝕜 := ℝ) adv_E (-lap_E + (hgp_m m).toLp (grad3R (p_seq m)))
      have i2 := (L2.integrable_inner (𝕜 := ℝ) M_E G_E).const_mul (2 : ℝ)
      have i3 := (L2.integrable_inner (𝕜 := ℝ) N_E ((hp_m m).toLp (p_seq m))).const_mul (2 : ℝ)
      rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_const_mul]
      erw [← integral_add i1 i2, ← integral_sub (i1.add i2) i3]
      refine (integral_congr_ae ?_).trans
        (shear_work_zero hL hw_sm (hp_prop m).1 hw_per (hp_prop m).2.1 hw_dz_div)
      filter_upwards [hadv_m.coeFn_toLp, Lp.coeFn_add (-lap_E) ((hgp_m m).toLp (grad3R (p_seq m))),
        Lp.coeFn_neg lap_E, hlap_m.coeFn_toLp, (hgp_m m).coeFn_toLp, hM_m.coeFn_toLp, hGarr_m.coeFn_toLp,
        hN_m.coeFn_toLp, (hp_m m).coeFn_toLp] with x a b c d e f g h1 h2
      change inner ℝ (adv_E x) ((-lap_E + (hgp_m m).toLp (grad3R (p_seq m))) x) +
        2 * inner ℝ (M_E x) (G_E x) - 2 * inner ℝ (N_E x) (((hp_m m).toLp (p_seq m)) x) = _
      rw [a, b, Pi.add_apply, c, Pi.neg_apply, d, e, f, g, h1, h2, Real.inner_apply]
    have hlim0 := tendsto_nhds_unique ht1 (tendsto_const_nhds.congr fun m => (hz m).symm)
    linarith
  -- Norm bounds on `N_E`, `lift_E`, `h_E`, `q_t`
  have hN_le : ‖N_E‖ ≤ D_t := by rw [Lp.norm_toLp _ hN_m]; exact hDt
  have hlift_le : ‖lift_E‖ ≤ R_t := by
    refine le_trans ?_ hRt
    rw [Lp.norm_toLp _ hlift_m]
    unfold normL2Pipe normLpPipe
    have hwm : MemLp (WfieldR (w t)) 2 (pipeMeasure Lz) := by
      have hc : ContinuousOn (WfieldR (w t)) closedPipe :=
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn)).add
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
            ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn))
      exact (memLp_two_iff_integrable_sq_norm
        ((hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hc.norm.pow 2))
    refine ENNReal.toReal_mono hwm.eLpNorm_lt_top.ne (eLpNorm_mono_ae hlift_m.aestronglyMeasurable (ae_of_all _ fun x => ?_))
    have he : ‖pipeLift x (w t x)‖ = ‖WfieldR (w t) x‖ := by
      apply le_antisymm <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [pipeLift, mkSpace3, WfieldR]
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [pipeLift, mkSpace3, WfieldR]
    exact he.le
  have hh_le : ‖h_E‖ ≤ H_t := by
    refine le_trans ?_ hHt
    rw [Lp.norm_toLp _ hh_m]
    refine le_of_eq ?_
    have hconv_eq (x : Space3) :
        fluctuation Lz μ t (advect3R (u t) (u t)) x = forcingField Lz μ u t x := by
      unfold forcingField fluctuation weightedConvection nonZeroAxialR axialMeanR
      rw [smul_sub, smul_comm (Real.exp (μ * t)) Lz⁻¹, ← integral_smul]
    unfold normL2Pipe normLpPipe; congr 1
    refine eLpNorm_congr_norm_ae hh_m.aestronglyMeasurable ?_ ?_
    · refine hh_m.neg.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
      change -(-fluctuation Lz μ t (advect3R (u t) (u t)) x) = forcingField Lz μ u t x
      rw [neg_neg, hconv_eq x]
    · exact ae_of_all _ fun x => by rw [norm_neg, hconv_eq x]
  -- Cleanly combine all bounds
  have hdt_deriv := hasDerivAt_normGrad_sq_half hL hs ht hdt_m hlap_m
  have h2_deriv : HasDerivAt (fun s => G s ^ 2) (2 * inner ℝ dt_E A_E) t := by
    have h1 := hdt_deriv.const_mul 2
    have heq : (fun s => 2 * (normGradL2Pipe Lz (w s) ^ 2 / 2)) = fun s => G s ^ 2 := funext fun s => by ring
    rwa [heq] at h1
  have hell := stokes_elliptic_H2 (μ := μ) hL HL hs ht hlap_m
  have hKe_ge1 := stokesKe_ge_one Lz hL HL
  have hKe_pos : 0 < stokesKe Lz hL HL := by linarith
  have hdz : ‖adv_E‖ ≤ normL2Pipe Lz (weakDerivPipe Lz 2 (w t)) := by
    have hwd2 : HasWeakDerivPipe Lz 2 (w t) (partial3 2 (w t)) := by
      let g : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)
      have hg_c : ContinuousOn g closedPipe :=
        ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have hge (x : Space3) (hx : x ∈ PipeOpen) : partial3 2 (w t) x = g x := by
        unfold g partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl := real_vector_classical hL hw_sm.continuousOn ((hw_sm.mono open_sub_closed).differentiableOn (by simp))
        hg_c hge (fun x _ => hw_per x)
      exact weak_congr hcl (ae_of_all _ fun _ => rfl)
        (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm)
    rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwd2), Lp.norm_toLp _ hadv_m]
    apply ENNReal.toReal_mono hwd2.2.1.eLpNorm_ne_top
    apply eLpNorm_mono_ae hadv_m.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [shear, norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx.1
    rw [poiseuilleV, radSq3, abs_le]
    constructor <;> nlinarith only [hx', sq_nonneg (x 0), sq_nonneg (x 1)]
  have hv0 : ‖v_E‖ = normL2Pipe Lz (w t) := Lp.norm_toLp _ hw_m
  have hdt0 : ‖dt_E‖ = normL2Pipe Lz (fun x => deriv (fun s => w s x) t) := Lp.norm_toLp _ hdt_m
  have hraw : ν * ‖A_E‖ ≤ ‖dt_E‖ + μ * ‖v_E‖ + ‖adv_E‖ + 2 * ‖lift_E‖ + ‖h_E‖ := by
    rcases (norm_nonneg A_E).eq_or_lt with ha|ha
    · rw [← ha, mul_zero]; positivity
    have htest := congrArg (fun x => inner ℝ x A_E) hmom
    simp only [inner_add_left, real_inner_smul_left, hpress_orth, real_inner_self_eq_norm_sq] at htest
    apply le_of_mul_le_mul_right _ ha
    linarith only [htest, mul_le_mul_of_nonneg_left (real_inner_le_norm v_E A_E) hμ,
      (neg_le_abs (inner ℝ dt_E A_E)).trans (abs_real_inner_le_norm dt_E A_E),
      (neg_le_abs (inner ℝ adv_E A_E)).trans (abs_real_inner_le_norm adv_E A_E),
      real_inner_le_norm lift_E A_E, real_inner_le_norm h_E A_E]
  have hhigh : ν * normH2Pipe Lz (w t) ≤ stokesKe Lz hL HL *
        (normL2Pipe Lz (fun x => deriv (fun s => w s x) t) + μ * normL2Pipe Lz (w t) +
          normL2Pipe Lz (weakDerivPipe Lz 2 (w t)) + 2 * R_t + H_t) := by
    refine (mul_le_mul_of_nonneg_left hell hν.le).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (hraw.trans ?_) hKe_pos.le
    rw [hv0, hdt0]
    exact add_le_add (add_le_add (add_le_add le_rfl hdz)
      (mul_le_mul_of_nonneg_left hlift_le (by norm_num))) hh_le
  refine ⟨hhigh, ?_⟩
  have hq_bd : ‖q_t‖ ≤ stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ) := by
    have hrpow_le : normH2Pipe Lz (w t) ^ (1 / 2 : ℝ) ≤ (stokesKe Lz hL HL * ‖A_E‖) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hell (by norm_num)
    calc ‖q_t‖ ≤ (5 + 4 * Lz) * G t ^ (1 / 2 : ℝ) * normH2Pipe Lz (w t) ^ (1 / 2 : ℝ) := hq_norm
      _ ≤ (5 + 4 * Lz) * G t ^ (1 / 2 : ℝ) * (stokesKe Lz hL HL * ‖A_E‖) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (by linarith) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      _ = stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow hKe_pos.le (norm_nonneg _)]; unfold stokesPc; ring
  have hG_nn : 0 ≤ G t := Real.sqrt_nonneg _
  have hD_nn : 0 ≤ D_t := ENNReal.toReal_nonneg.trans hDt
  have hR_nn : 0 ≤ R_t := ENNReal.toReal_nonneg.trans hRt
  have hH_nn : 0 ≤ H_t := ENNReal.toReal_nonneg.trans hHt
  have htest := congrArg (fun x => inner ℝ x A_E) hmom
  simp only [inner_add_left, real_inner_smul_left, hwork_v, hwork_adv, hpress_orth,
    real_inner_self_eq_norm_sq, add_zero] at htest
  -- Slicewise identity + Cauchy-Schwarz + Young
  have h1 : inner ℝ M_E G_E ≤ G t ^ 2 := by
    calc inner ℝ M_E G_E ≤ ‖M_E‖ * ‖G_E‖ := real_inner_le_norm _ _
      _ ≤ G t * G t := mul_le_mul hM_E_le hG_E_norm.le (norm_nonneg _) hG_nn
      _ = G t ^ 2 := (sq _).symm
  have h2 : -(inner ℝ N_E q_t) ≤ D_t * (stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ)) := by
    calc -(inner ℝ N_E q_t) ≤ |inner ℝ N_E q_t| := neg_le_abs _
      _ ≤ ‖N_E‖ * ‖q_t‖ := abs_real_inner_le_norm _ _
      _ ≤ D_t * (stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul hN_le hq_bd (norm_nonneg _) hD_nn
  have h3 : inner ℝ lift_E A_E ≤ R_t * ‖A_E‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hlift_le (norm_nonneg _))
  have h4 : inner ℝ h_E A_E ≤ H_t * ‖A_E‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hh_le (norm_nonneg _))
  have hP_young : (2 * stokesPc Lz hL HL * D_t * G t ^ (1 / 2 : ℝ)) * ‖A_E‖ ^ (1 / 2 : ℝ) ≤
      ν / 8 * ‖A_E‖ ^ 2 + stokesCp Lz hL HL * (ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ)) := by
    have hPc := stokesPc_nonneg Lz hL HL
    apply le_trans (young_four_four_thirds (by positivity) (norm_nonneg A_E) hν)
    have hp : (G t ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) = G t ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul hG_nn]; norm_num
    unfold stokesCp
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hG_nn _), hp,
      Real.mul_rpow (by positivity) hD_nn, Real.div_rpow zero_le_two hν.le, Real.rpow_neg hν.le]
    exact le_of_eq (by ring)
  have hR_young : 2 * R_t * ‖A_E‖ ≤ ν / 8 * ‖A_E‖ ^ 2 + 8 * (ν ^ (-(1 : ℝ)) * R_t ^ 2) := by
    rw [Real.rpow_neg_one]; field_simp; nlinarith only [sq_nonneg (ν * ‖A_E‖ - 8 * R_t)]
  have hH_young : H_t * ‖A_E‖ ≤ ν / 8 * ‖A_E‖ ^ 2 + 8 * (ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
    have h1 : 2 * H_t * ‖A_E‖ ≤ ν / 8 * ‖A_E‖ ^ 2 + 8 * (ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
      rw [Real.rpow_neg_one]; field_simp; nlinarith only [sq_nonneg (ν * ‖A_E‖ - 8 * H_t)]
    linarith [mul_nonneg hH_nn (norm_nonneg A_E)]
  have hH2_le_A : (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2 ≤ ν * ‖A_E‖ ^ 2 := by
    have hsq : normH2Pipe Lz (w t) ^ 2 ≤ stokesKe Lz hL HL ^ 2 * ‖A_E‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hell 2
    calc (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2
        ≤ (ν / stokesKe Lz hL HL ^ 2) * (stokesKe Lz hL HL ^ 2 * ‖A_E‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ν * ‖A_E‖ ^ 2 := by field_simp [(pow_pos hKe_pos 2).ne']
  have hCp_nn := stokesCp_nonneg Lz hL HL
  have hbase : 2 * inner ℝ dt_E A_E + ν * ‖A_E‖ ^ 2 ≤
      (16 + 2 * stokesCp Lz hL HL) *
        ((1 + μ) * G t ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * R_t ^ 2 +
         ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
    have hrem : 0 ≤ 2 * stokesCp Lz hL HL *
        ((1 + μ) * G t ^ 2 + ν ^ (-(1 : ℝ)) * R_t ^ 2 + ν ^ (-(1 : ℝ)) * H_t ^ 2) := by positivity
    have hrem2 : 0 ≤ 16 * (ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ)) := by positivity
    have hrem3 : 0 ≤ (12 + 14 * μ) * G t ^ 2 := by positivity
    have hrem4 : 0 ≤ (ν / 4) * ‖A_E‖ ^ 2 := by positivity
    linarith only [htest, h1, h2, h3, h4, hP_young, hR_young, hH_young, hrem, hrem2, hrem3, hrem4]
  exact ⟨2 * inner ℝ dt_E A_E, h2_deriv, by linarith only [hbase, hH2_le_A]⟩

/-! ## 5. Integration on `[b, c] ⊆ (0, T)` and limits `b → 0+`, `c → T-` -/

/-- `normH2Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t)` at `t ∈ Ioo 0 Tmax`. -/
lemma fluctuation_normH2_le {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    normH2Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t) := by
  have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hu_per : IsAxialPeriodic Lz (u t) := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have hu_H1 : InH1Pipe Lz (u t) := (hs.2.1 t ht.1.le ht.2).1.1
  have hnz_H1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
    ⟨(nonZeroAxialR_memLp_and_norm_le hL hu_H1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu_H1 i⟩⟩
  have hH1_le : normH1Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normH1Pipe Lz (u t) := by
    unfold fluctuation
    rw [normH1Pipe_smul hL _ hnz_H1, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (nonZeroAxialR_normH1_le hL hu_H1) (Real.exp_pos _).le
  have hHess_le : normHessL2Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normHessL2Pipe Lz (u t) := by
    have hwd_u (i : Fin 3) : HasWeakDerivPipe Lz i (u t) (partial3 i (u t)) := by
      let g : Space3 → Space3 := fun x => fderivWithin ℝ (u t) closedPipe x (basis3 i)
      have hg_c : ContinuousOn g closedPipe :=
        ((hu_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have hge (x : Space3) (hx : x ∈ PipeOpen) : partial3 i (u t) x = g x := by
        unfold g partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl := real_vector_classical hL hu_sm.continuousOn ((hu_sm.mono open_sub_closed).differentiableOn (by simp))
        hg_c hge (fun x _ => hu_per x)
      exact weak_congr hcl (ae_of_all _ fun _ => rfl)
        (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm)
    have hwd2_u (i j : Fin 3) : HasWeakDerivPipe Lz i (weakDerivPipe Lz j (u t)) (partial3 i (partial3 j (u t))) := by
      let gj : Space3 → Space3 := fun x => fderivWithin ℝ (u t) closedPipe x (basis3 j)
      have hgj_sm : ContDiffOn ℝ ∞ gj closedPipe :=
        (hu_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hgj_per (x : Space3) (hx : x ∈ PipeOpen) : gj (shiftZ Lz x) = gj x := by
        have h1 : gj x = partial3 j (u t) x := by
          unfold gj partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have h2 : gj (shiftZ Lz x) = partial3 j (u t) (shiftZ Lz x) := by
          unfold gj partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (show shiftZ Lz x ∈ PipeOpen from hx)) open_sub_closed)]
        rw [h1, h2, partial3_periodic hu_per j]
      let gij : Space3 → Space3 := fun x => fderivWithin ℝ gj closedPipe x (basis3 i)
      have hgij_sm : ContDiffOn ℝ ∞ gij closedPipe :=
        (hgj_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hgij_eq (x : Space3) (hx : x ∈ PipeOpen) : partial3 i gj x = gij x := by
        unfold gij partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl := real_vector_classical hL hgj_sm.continuousOn
        ((hgj_sm.mono open_sub_closed).differentiableOn (by simp)) hgij_sm.continuousOn hgij_eq hgj_per
      refine weak_congr hcl ?_ ?_
      · filter_upwards [real_weakDerivPipe_eq_ae hL (hwd_u j), ae_restrict_mem (fund_measurable Lz)] with x a b
        rw [a]; unfold gj partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds b.1) open_sub_closed)]
      · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        have h1 : gij x = partial3 i gj x := (hgij_eq x hx.1).symm
        have he : gj =ᶠ[𝓝 x] partial3 j (u t) := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
          unfold gj partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
        rw [h1]; unfold partial3; rw [he.fderiv_eq]; rfl
    have hu_H2 : InH2Pipe Lz (u t) :=
      ⟨hu_H1, fun j => ⟨(hwd2_u 0 j).1, fun i => ⟨_, hwd2_u i j⟩⟩⟩
    have hterm (i j : Fin 3) :
        normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (fluctuation Lz μ t (u t)))) ≤
        Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (u t))) := by
      have hwd_j : weakDerivPipe Lz j (fluctuation Lz μ t (u t)) =ᵐ[pipeMeasure Lz]
          fun x => Real.exp (μ * t) • nonZeroAxialR Lz (weakDerivPipe Lz j (u t)) x := by
        unfold fluctuation
        exact real_weakDerivPipe_eq_ae hL (real_weak_smul (nonZeroAxialR_hasWeakDerivPipe hL hu_H1 j) (Real.exp (μ * t)))
      have hwd_ij : HasWeakDerivPipe Lz i (weakDerivPipe Lz j (fluctuation Lz μ t (u t)))
          (fun x => Real.exp (μ * t) • nonZeroAxialR Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (u t))) x) :=
        weak_congr (real_weak_smul (nonZeroAxialR_hasWeakDerivPipe hL (hu_H2.2 j) i) (Real.exp (μ * t)))
          hwd_j.symm (ae_of_all _ fun _ => rfl)
      rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwd_ij), normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (nonZeroAxialR_memLp_and_norm_le hL (real_weak (hu_H2.2 j) i).2.1).2 (Real.exp_pos _).le
    unfold normHessL2Pipe
    rw [← Real.sqrt_sq (Real.exp_pos (μ * t)).le, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm i j) 2).trans_eq (mul_pow _ _ _)
  unfold normH2Pipe
  rw [← Real.sqrt_sq (Real.exp_pos (μ * t)).le, ← Real.sqrt_mul (sq_nonneg _), mul_add]
  exact Real.sqrt_le_sqrt (add_le_add
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hH1_le 2).trans_eq (mul_pow _ _ _))
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hHess_le 2).trans_eq (mul_pow _ _ _)))

/-- `t ↦ normH2Pipe Lz (fluctuation Lz μ t (u t))` is continuous on `Ioo 0 Tmax` and `MemLp 2` on `Ioo 0 T`. -/
lemma fluctuation_normH2_memLp {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    ContinuousOn (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) (Ioo (0 : ℝ) Tmax) ∧
    MemLp (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hw_joint := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) := isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
  let D1 (j : Fin 3) : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (fun p : ℝ × Space3 => fluctuation Lz μ p.1 (u p.1) p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (0, basis3 j)
  let D2 (i j : Fin 3) : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (D1 j) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (0, basis3 i)
  have hD1_sm (j : Fin 3) : ContDiffOn ℝ ∞ (D1 j) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    (hw_joint.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD2_sm (i j : Fin 3) : ContDiffOn ℝ ∞ (D2 i j) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    ((hD1_sm j).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hcont_int (g : ℝ × Space3 → Space3) (hg : ContinuousOn g (Ioo (0 : ℝ) Tmax ×ˢ closedPipe)) :
      ContinuousOn (fun t => ∫ x in PipeFund Lz, ‖g (t, x)‖ ^ 2) (Ioo (0 : ℝ) Tmax) := by
    intro t0 ht0
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
    set ε := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hcb : Metric.closedBall t0 ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
      rw [Metric.mem_closedBall] at hs_m
      have hε_eq : ε = δ / 2 := rfl
      exact hsub (show dist s t0 < δ by linarith)
    have hK_comp : IsCompact (Metric.closedBall t0 ε ×ˢ {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz}) :=
      (isCompact_closedBall t0 ε).prod (closedPipe_slab_compact hL)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      ((hg.norm.pow 2).mono (Set.prod_mono hcb fun _ hx => hx.1))
    have hca : ContinuousAt (fun t => ∫ x, ‖g (t, x)‖ ^ 2 ∂pipeMeasure Lz) t0 := by
      refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
        have hsm := hcb (Metric.ball_subset_closedBall hs_b)
        exact ((hg.norm.pow 2).comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hsm, hx⟩).mono
          (fun _ hx => open_sub_closed hx.1) |>.aestronglyMeasurable (fund_measurable Lz)
      · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact (hM (s, x) ⟨Metric.ball_subset_closedBall hs_b, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans
          (le_max_left M 0)
      · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact ((hg.norm.pow 2).comp (continuousOn_id.prodMk continuousOn_const) fun s hs_m =>
          ⟨hs_m, open_sub_closed hx.1⟩).continuousAt (isOpen_Ioo.mem_nhds ht0)
    exact hca.continuousWithinAt
  have hHess_cont : ContinuousOn (fun t => normHessL2Pipe Lz (fluctuation Lz μ t (u t))) (Ioo (0 : ℝ) Tmax) := by
    have heq : EqOn (fun t => normHessL2Pipe Lz (fluctuation Lz μ t (u t)))
        (fun t => Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ∫ x in PipeFund Lz, ‖D2 i j (t, x)‖ ^ 2)) (Ioo (0 : ℝ) Tmax) := by
      intro t ht
      dsimp only; unfold normHessL2Pipe; congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hw_sm : ContDiffOn ℝ ∞ (fluctuation Lz μ t (u t)) closedPipe :=
        hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
      have hw_per : IsAxialPeriodic Lz (fluctuation Lz μ t (u t)) := fun x => by
        unfold fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
      have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
      have hD1_eq (x : Space3) (hx : x ∈ PipeOpen) : D1 j (t, x) = partial3 j (fluctuation Lz μ t (u t)) x := by
        have hmem_tx : (t, x) ∈ Ioo (0 : ℝ) Tmax ×ˢ PipeOpen := ⟨ht, hx⟩
        have hnhds := Filter.mem_of_superset (hopen.mem_nhds hmem_tx) (Set.prod_mono Subset.rfl open_sub_closed)
        dsimp only [D1]; rw [fderivWithin_of_mem_nhds hnhds]
        have hd := (hw_joint.contDiffAt hnhds).differentiableAt (by simp)
        have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
        unfold partial3; change fderiv ℝ _ (t, x) (0, basis3 j) = _; erw [hcomp.fderiv]; rfl
      have hD2_eq (x : Space3) (hx : x ∈ PipeOpen) :
          D2 i j (t, x) = partial3 i (fun y => D1 j (t, y)) x := by
        have hmem_tx : (t, x) ∈ Ioo (0 : ℝ) Tmax ×ˢ PipeOpen := ⟨ht, hx⟩
        have hnhds := Filter.mem_of_superset (hopen.mem_nhds hmem_tx) (Set.prod_mono Subset.rfl open_sub_closed)
        dsimp only [D2]; rw [fderivWithin_of_mem_nhds hnhds]
        have hd := ((hD1_sm j).contDiffAt hnhds).differentiableAt (by simp)
        have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
        unfold partial3; change fderiv ℝ _ (t, x) (0, basis3 i) = _; erw [hcomp.fderiv]; rfl
      have hwd_j : weakDerivPipe Lz j (fluctuation Lz μ t (u t)) =ᵐ[pipeMeasure Lz] fun x => D1 j (t, x) := by
        have hcl := real_vector_classical hL hw_sm.continuousOn
          ((hw_sm.mono open_sub_closed).differentiableOn (by simp))
          ((hD1_sm j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
          (fun x hx => (hD1_eq x hx).symm) (fun x _ => hw_per x)
        exact real_weakDerivPipe_eq_ae hL hcl
      have hD1_per (x : Space3) (hx : x ∈ PipeOpen) : D1 j (t, shiftZ Lz x) = D1 j (t, x) := by
        rw [hD1_eq (shiftZ Lz x) hx, hD1_eq x hx, partial3_periodic hw_per j]
      have hcl2 := real_vector_classical hL
        ((hD1_sm j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
        (((hD1_sm j).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩).mono open_sub_closed |>.differentiableOn (by simp))
        ((hD2_sm i j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
        (fun x hx => (hD2_eq x hx).symm) hD1_per
      have hwd_ij := real_weakDerivPipe_eq_ae hL (weak_congr hcl2 hwd_j.symm (ae_of_all _ fun _ => rfl))
      rw [normL2Pipe_congr_ae hwd_ij, normL2Pipe_sq_eq_integral hcl2.2.1]; rfl
    refine ContinuousOn.congr ?_ heq
    exact (continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
      hcont_int (D2 i j) (hD2_sm i j).continuousOn).sqrt
  have hH2_cont : ContinuousOn (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) (Ioo (0 : ℝ) Tmax) := by
    have hH1_c : ContinuousOn (fun t => normH1Pipe Lz (fluctuation Lz μ t (u t))) (Ioo (0 : ℝ) Tmax) := by
      intro t ht
      obtain ⟨T', hT'1, hT'2⟩ := exists_between ht.2
      have h1 := (fluctuation_normH1_continuousOn (μ := μ) hL hs hT'2).continuousWithinAt ⟨ht.1.le, hT'1.le⟩
      have hnhds : Icc 0 T' ∈ 𝓝 t := Icc_mem_nhds ht.1 hT'1
      exact (h1.continuousAt hnhds).continuousWithinAt
    unfold normH2Pipe
    exact ((hH1_c.pow 2).add (hHess_cont.pow 2)).sqrt
  refine ⟨hH2_cont, ?_⟩
  have hmeas : AEStronglyMeasurable (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hH2_cont.mono (Ioo_subset_Ioo le_rfl hT.2.le)).aestronglyMeasurable measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : IntegrableOn (fun t => Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2) (Ioo (0 : ℝ) T) :=
    (hs.2.2.2.2.1 T hT.1 hT.2).const_mul _
  refine hdom.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (show 0 ≤ normH2Pipe Lz (fluctuation Lz μ t (u t)) from Real.sqrt_nonneg _)]
  have h1 := fluctuation_normH2_le (μ := μ) hL hs ⟨ht.1, ht.2.trans hT.2⟩
  have hexp : Real.exp (μ * t) ^ 2 ≤ Real.exp (2 * μ * T) := by
    rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
  calc normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ 2
      ≤ (Real.exp (μ * t) * normH2Pipe Lz (u t)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = Real.exp (μ * t) ^ 2 * normH2Pipe Lz (u t) ^ 2 := mul_pow _ _ _
    _ ≤ Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)

set_option maxHeartbeats 1200000 in
/-- Master Level 2 Stokes energy inequality on `[0, T]` for any `MemLp` upper bounds `D, R, H_fn`. -/
theorem stokes_energy_master {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {D R H_fn : ℝ → ℝ}
    (hD_m : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hR_m : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hH_m : MemLp H_fn 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hD_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (WfieldR (partial3 2 (fluctuation Lz μ t (u t)))) ≤ D t)
    (hR_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (WfieldR (fluctuation Lz μ t (u t))) ≤ R t)
    (hH_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (forcingField Lz μ u t) ≤ H_fn t) :
    let w := fun t => fluctuation Lz μ t (u t)
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let gradv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤
      (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL) *
        (normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
  intro w v_LinfH1 v_L2H2 gradv_L2
  have hG_cont := fluctuation_normGrad_continuousOn (μ := μ) hL hs hT.2
  have hH1_cont := fluctuation_normH1_continuousOn (μ := μ) hL hs hT.2
  have ⟨hH2_cont, hH2_m⟩ := fluctuation_normH2_memLp (μ := μ) hL hμ hs hT
  have hG_m : MemLp (fun t => normGradL2Pipe Lz (w t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas : AEStronglyMeasurable (fun t => normGradL2Pipe Lz (w t)) (volume.restrict (Ioo (0 : ℝ) T)) :=
      (hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    exact (((hG_cont.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have hKe_pos : 0 < stokesKe Lz hL HL := by linarith [stokesKe_ge_one Lz hL HL]
  have hCp_nn := stokesCp_nonneg Lz hL HL
  set M_c := 16 + 2 * stokesCp Lz hL HL
  have hMc_pos : 0 < M_c := by dsimp only [M_c]; linarith
  -- Step 1: Integrate slicewise bound on `[b, c] ⊆ (0, T)` with `ε > 0` regularization for Young `(3/2, 3)`
  have hbc_eps : ∀ b c ε : ℝ, 0 < b → b < c → c < T → 0 < ε →
      normGradL2Pipe Lz (w c) ^ 2 + (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo b c, normH2Pipe Lz (w t) ^ 2 ≤
        normGradL2Pipe Lz (w b) ^ 2 + M_c *
          ((1 + μ) * gradv_L2 ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * (timeL2 T D + ε) ^ (4 / 3 : ℝ) * (gradv_L2 + ε) ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
           ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
    intro b c ε hb hbc hc hε
    set Aε := timeL2 T D + ε
    set Bε := gradv_L2 + ε
    have hAε : 0 < Aε := by dsimp only [Aε]; linarith [show 0 ≤ timeL2 T D from ENNReal.toReal_nonneg]
    have hBε : 0 < Bε := by dsimp only [Bε]; linarith [show 0 ≤ gradv_L2 from ENNReal.toReal_nonneg]
    -- `t ↦ normGradL2Pipe Lz (w t) ^ 2` is `C^1` on `[b, c]` with continuous derivative `dG2 t`
    have h_exist (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) :=
      (stokes_slice_ineq (μ := μ) hL HL hν hμ hs ht le_rfl le_rfl le_rfl).2
    let dG2 : ℝ → ℝ := fun t => deriv (fun s => normGradL2Pipe Lz (w s) ^ 2) t
    have hd_all : ∀ t ∈ Icc b c, HasDerivAt (fun s => normGradL2Pipe Lz (w s) ^ 2) (dG2 t) t := fun t ht => by
      obtain ⟨d, hd, _⟩ := h_exist t ⟨hb.trans_le ht.1, ht.2.trans_lt (hc.trans hT.2)⟩
      dsimp only [dG2]; rwa [hd.deriv]
    -- Show `dG2` is continuous on `[b, c]` (it equals `2 * ∫ ∑ inner (D_tsp i) (D_sp i)`) -> wait:
    -- Even simpler! For `intervalIntegral.integral_eq_sub_of_hasDerivAt` we just need `IntervalIntegrable dG2 volume b c`!
    -- And `dG2` IS continuous on `Ioo 0 Tmax` because `hasDerivAt_normGrad_sq_half` showed `dG2 t = 2 * ∫ x, F' t x`!
    -- Wait: we can ALSO prove `dG2 t` is bounded on `[b, c]` via `dG2` being continuous on `[b, c]` — let's check:
    -- `dG2 t = 2 * ∫ x in PipeFund Lz, ∑ i, inner (D_tsp i (t, x)) (D_sp i (t, x))` which is continuous on `Ioo 0 Tmax`!
    -- Even simpler: since `dG2 t` is the derivative of `G^2` everywhere on `[b, c]`, and `t ↦ G(t)^2` is `C^1` on `Ioo 0 Tmax`!
    -- Let's verify `ContinuousOn dG2 (Icc b c)` using `hD_sp_sm` and `hD_tsp_sm`!
    have hdG2_cont : ContinuousOn dG2 (Icc b c) := by
      have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
      have hw_joint := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
      have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) := isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
      let D_sp (i : Fin 3) : ℝ × Space3 → Space3 := fun q =>
        fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (0, basis3 i)
      let D_tsp (i : Fin 3) : ℝ × Space3 → Space3 := fun q =>
        fderivWithin ℝ (D_sp i) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (1, 0)
      have hD_sp_sm (i : Fin 3) : ContDiffOn ℝ ∞ (D_sp i) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
        (hw_joint.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hD_tsp_sm (i : Fin 3) : ContDiffOn ℝ ∞ (D_tsp i) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
        ((hD_sp_sm i).fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
      let F' : ℝ → Space3 → ℝ := fun s x => 2 * ∑ i : Fin 3, inner ℝ (D_tsp i (s, x)) (D_sp i (s, x))
      have hF'_c : ContinuousOn (fun q : ℝ × Space3 => F' q.1 q.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
        continuousOn_const.mul (continuousOn_finset_sum _ fun i _ =>
          (hD_tsp_sm i).continuousOn.inner (hD_sp_sm i).continuousOn)
      have hK_comp : IsCompact (Icc b c ×ˢ {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz}) :=
        isCompact_Icc.prod (closedPipe_slab_compact hL)
      have hsub_bc : Icc b c ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => ⟨hb.trans_le hs_m.1, hs_m.2.trans_lt (hc.trans hT.2)⟩
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF'_c.mono (Set.prod_mono hsub_bc fun _ hx => hx.1))
      have hcont_F' : ContinuousOn (fun t => ∫ x, F' t x ∂pipeMeasure Lz) (Icc b c) := by
        intro t0 ht0
        refine continuousWithinAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
        · filter_upwards [self_mem_nhdsWithin] with s hs_m
          exact (hF'_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hsub_bc hs_m, hx⟩).mono
            (fun _ hx => open_sub_closed hx.1) |>.aestronglyMeasurable (fund_measurable Lz)
        · filter_upwards [self_mem_nhdsWithin] with s hs_m
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          exact (hM (s, x) ⟨hs_m, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans (le_max_left M 0)
        · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          exact (hF'_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs_m =>
            ⟨hsub_bc hs_m, open_sub_closed hx.1⟩) t0 ht0
      refine hcont_F'.congr fun t ht => ?_
      -- Show `dG2 t = ∫ x, F' t x ∂pipeMeasure Lz` by differentiating `s ↦ ∫ x, ∑ i, ‖D_sp i (s, x)‖^2` at `t`
      have ht_o := hsub_bc ht
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht_o
      set r := δ / 2
      have hr_pos : 0 < r := half_pos hδ
      have hr_sub : Metric.closedBall t r ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
        rw [Metric.mem_closedBall] at hs_m
        have hr_eq : r = δ / 2 := rfl
        exact hδ_sub (show dist s t < δ by linarith)
      have hK_r : IsCompact (Metric.closedBall t r ×ˢ {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz}) :=
        (isCompact_closedBall t r).prod (closedPipe_slab_compact hL)
      obtain ⟨Mr, hMr⟩ := hK_r.exists_bound_of_continuousOn (hF'_c.mono (Set.prod_mono hr_sub fun _ hx => hx.1))
      have hbd_int_r : Integrable (fun _ : Space3 => max Mr 0) (pipeMeasure Lz) := integrable_const (max Mr 0)
      have hdi : HasDerivAt (fun s => ∫ x, ∑ i : Fin 3, ‖D_sp i (s, x)‖ ^ 2 ∂pipeMeasure Lz)
          (∫ x, F' t x ∂pipeMeasure Lz) t := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun s x => ∑ i : Fin 3, ‖D_sp i (s, x)‖ ^ 2) (F' := F') (bound := fun _ => max Mr 0)
          (Metric.ball_mem_nhds t hr_pos) ?_ ?_ ?_ ?_ hbd_int_r ?_).2
        · filter_upwards [Metric.ball_mem_nhds t hr_pos] with s hs_b
          exact ((continuousOn_finset_sum _ fun i _ =>
            ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
              fun _ hx => ⟨hr_sub (Metric.ball_subset_closedBall hs_b), hx⟩).norm.pow 2).mono
            fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
        · exact continuous_pipe_integrable (continuousOn_finset_sum _ fun i _ =>
            ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht_o, hx⟩).norm.pow 2)
        · exact ((hF'_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht_o, hx⟩).mono
            fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
        · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs_b
          exact (hMr (s, x) ⟨Metric.ball_subset_closedBall hs_b, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans
            (le_max_left Mr 0)
        · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs_b
          have hsm := hr_sub (Metric.ball_subset_closedBall hs_b)
          have hterm (i : Fin 3) : HasDerivAt (fun q => ‖D_sp i (q, x)‖ ^ 2)
              (2 * inner ℝ (D_tsp i (s, x)) (D_sp i (s, x))) s := by
            have hcd := ((hD_sp_sm i).differentiableOn (by simp) (s, x) ⟨hsm, open_sub_closed hx.1⟩).hasFDerivWithinAt
            have hmaps : MapsTo (fun q : ℝ => (q, x)) (Ioo (0 : ℝ) Tmax) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
              fun q hq => ⟨hq, open_sub_closed hx.1⟩
            have hline : HasDerivAt (fun q : ℝ => (q, x)) (1, (0 : Space3)) s :=
              (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
            have hd : HasDerivAt (fun q => D_sp i (q, x)) (D_tsp i (s, x)) s :=
              ((hcd.comp_hasDerivWithinAt s hline.hasDerivWithinAt hmaps).hasDerivAt
                (isOpen_Ioo.mem_nhds hsm)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
            have h1 := hd.inner ℝ hd
            have heq : (fun q => inner ℝ (D_sp i (q, x)) (D_sp i (q, x))) = fun q => ‖D_sp i (q, x)‖ ^ 2 :=
              funext fun q => real_inner_self_eq_norm_sq _
            rw [heq] at h1
            exact h1.congr_deriv (by rw [real_inner_comm (D_sp i (s, x)) (D_tsp i (s, x))]; ring)
          exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i).congr_deriv (by dsimp only [F']; rw [Finset.mul_sum])
      have hfeq : (fun s => ∫ x, ∑ i : Fin 3, ‖D_sp i (s, x)‖ ^ 2 ∂pipeMeasure Lz) =ᶠ[𝓝 t]
          fun s => normGradL2Pipe Lz (w s) ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_o] with s hsm
        have hws_sm : ContDiffOn ℝ ∞ (w s) closedPipe :=
          hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hsm, hx⟩
        have hws_per : ∀ x ∈ PipeOpen, w s (shiftZ Lz x) = w s x := fun x _ => by
          unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 s hsm.1 hsm.2).2.1 x]; rfl
        rw [normGradL2Pipe_eq_classical hL hws_sm hws_per]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        refine Finset.sum_congr rfl fun i _ => ?_
        have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
        have hmem_sx : (s, x) ∈ Ioo (0 : ℝ) Tmax ×ˢ PipeOpen := ⟨hsm, hx.1⟩
        have hnhds := Filter.mem_of_superset (hopen.mem_nhds hmem_sx) (Set.prod_mono Subset.rfl open_sub_closed)
        have hd := (hw_joint.contDiffAt hnhds).differentiableAt (by simp)
        have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
        congr 2; dsimp only [D_sp]; rw [fderivWithin_of_mem_nhds hnhds]
        unfold partial3; change fderiv ℝ _ (s, x) (0, basis3 i) = _; erw [hcomp.fderiv]; rfl
      exact (hdi.congr_of_eventuallyEq hfeq.symm).deriv
    -- FTC on `[b, c]`
    have hftc : (∫ t in Ioo b c, dG2 t) = normGradL2Pipe Lz (w c) ^ 2 - normGradL2Pipe Lz (w b) ^ 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbc.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd_all t (by rwa [uIcc_of_le hbc.le] at ht))
        (hdG2_cont.intervalIntegrable_of_Icc hbc.le)
    -- Pointwise a.e. domination on `Ioo b c` using `stokes_slice_ineq` + `young_four_thirds_two_thirds`
    let RHS : ℝ → ℝ := fun t => M_c *
      ((1 + μ) * normGradL2Pipe Lz (w t) ^ 2 +
       ν ^ (-(1 / 3 : ℝ)) * ((2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ) * D t ^ 2 +
         (1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ) * normGradL2Pipe Lz (w t) ^ 2) +
       ν ^ (-(1 : ℝ)) * R t ^ 2 +
       ν ^ (-(1 : ℝ)) * H_fn t ^ 2)
    have hsub_T : Ioo b c ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo hb.le hc.le
    have hsq_int {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
        IntegrableOn (fun t => g t ^ 2) (Ioo b c) := by
      have hi : IntegrableOn (fun t => g t ^ 2) (Ioo (0 : ℝ) T) :=
        ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).congr
          (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
      exact hi.mono_set hsub_T
    have hLHS_int : IntegrableOn (fun t => dG2 t + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2) (Ioo b c) :=
      (hdG2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add ((hsq_int hH2_m).const_mul _)
    have hRHS_int : IntegrableOn RHS (Ioo b c) := by
      dsimp only [RHS]
      exact ((((hsq_int hG_m).const_mul (1 + μ)).add
        ((((hsq_int hD_m).const_mul _).add ((hsq_int hG_m).const_mul _)).const_mul _)).add
        ((hsq_int hR_m).const_mul _)).add ((hsq_int hH_m).const_mul _) |>.const_mul M_c
    have hae_le : ∀ᵐ t ∂volume.restrict (Ioo b c),
        dG2 t + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2 ≤ RHS t := by
      have hsub_ae {P : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), P t) :
          ∀ᵐ t ∂volume.restrict (Ioo b c), P t :=
        ae_mono (Measure.restrict_mono hsub_T le_rfl) h
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hsub_ae hD_ae, hsub_ae hR_ae, hsub_ae hH_ae]
        with t ht hDt hRt hHt
      obtain ⟨_, d, hd, hineq⟩ := stokes_slice_ineq (μ := μ) hL HL hν hμ hs
        ⟨hb.trans ht.1, ht.2.trans (hc.trans hT.2)⟩ hDt hRt hHt
      have hd_eq : dG2 t = d := hd.deriv
      rw [hd_eq]
      refine hineq.trans (mul_le_mul_of_nonneg_left ?_ hMc_pos.le)
      have hy := young_four_thirds_two_thirds (ENNReal.toReal_nonneg.trans hDt)
        (show 0 ≤ normGradL2Pipe Lz (w t) from Real.sqrt_nonneg _) hAε hBε
      have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hν.le (-(1 / 3 : ℝ)))
      linarith only [hmul]
    have hint_le := integral_mono_ae hLHS_int hRHS_int hae_le
    have hL_split : (∫ t in Ioo b c, (dG2 t + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2)) =
        (normGradL2Pipe Lz (w c) ^ 2 - normGradL2Pipe Lz (w b) ^ 2) +
          (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo b c, normH2Pipe Lz (w t) ^ 2 := by
      rw [integral_add (hdG2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ((hsq_int hH2_m).const_mul _),
        integral_const_mul, hftc]
    have hR_split : (∫ t in Ioo b c, RHS t) ≤ M_c *
        ((1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
      dsimp only [RHS]
      have i1 := (hsq_int hG_m).const_mul (1 + μ)
      have i2a := (hsq_int hD_m).const_mul ((2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ))
      have i2b := (hsq_int hG_m).const_mul ((1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ))
      have i2 := (i2a.add i2b).const_mul (ν ^ (-(1 / 3 : ℝ)))
      have i3 := (hsq_int hR_m).const_mul (ν ^ (-(1 : ℝ)))
      have i4 := (hsq_int hH_m).const_mul (ν ^ (-(1 : ℝ)))
      rw [integral_const_mul]
      erw [integral_add ((i1.add i2).add i3) i4,
        integral_add (i1.add i2) i3, integral_add i1 i2,
        integral_const_mul, integral_const_mul, integral_add i2a i2b,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hMc_pos.le
      have iG := integral_Ioo_le_timeL2_sq hb.le hc.le hG_m
      have iD := integral_Ioo_le_timeL2_sq hb.le hc.le hD_m
      have iR := integral_Ioo_le_timeL2_sq hb.le hc.le hR_m
      have iH := integral_Ioo_le_timeL2_sq hb.le hc.le hH_m
      have hD_le : timeL2 T D ^ 2 ≤ Aε ^ 2 := by
        dsimp only [Aε]; nlinarith [show 0 ≤ timeL2 T D from ENNReal.toReal_nonneg]
      have hG_le : gradv_L2 ^ 2 ≤ Bε ^ 2 := by
        dsimp only [Bε]; nlinarith [show 0 ≤ gradv_L2 from ENNReal.toReal_nonneg]
      have hY_comb : (2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ) * (∫ t in Ioo b c, D t ^ 2) +
          (1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ) * (∫ t in Ioo b c, normGradL2Pipe Lz (w t) ^ 2) ≤
          Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ) := by
        have ht1 : (2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ) * (∫ t in Ioo b c, D t ^ 2) ≤
            (2 / 3 : ℝ) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) := by
          calc _ ≤ (2 / 3 : ℝ) * (Bε / Aε) ^ (2 / 3 : ℝ) * Aε ^ 2 :=
                mul_le_mul_of_nonneg_left (iD.trans hD_le) (by positivity)
            _ = (2 / 3 : ℝ) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) := by
                rw [Real.div_rpow hBε.le hAε.le]
                have hA2 : Aε ^ (4 / 3 : ℝ) * Aε ^ (2 / 3 : ℝ) = Aε ^ 2 := by
                  rw [← Real.rpow_add hAε]; norm_num
                have hAp : Aε ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hAε _).ne'
                field_simp [hAp]; rw [← hA2]; ring
        have ht2 : (1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ) * (∫ t in Ioo b c, normGradL2Pipe Lz (w t) ^ 2) ≤
            (1 / 3 : ℝ) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) := by
          calc _ ≤ (1 / 3 : ℝ) * (Aε / Bε) ^ (4 / 3 : ℝ) * Bε ^ 2 :=
                mul_le_mul_of_nonneg_left (iG.trans hG_le) (by positivity)
            _ = (1 / 3 : ℝ) * (Aε ^ (4 / 3 : ℝ) * Bε ^ (2 / 3 : ℝ)) := by
                rw [Real.div_rpow hAε.le hBε.le]
                have hB2 : Bε ^ (2 / 3 : ℝ) * Bε ^ (4 / 3 : ℝ) = Bε ^ 2 := by
                  rw [← Real.rpow_add hBε]; norm_num
                have hBp : Bε ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hBε _).ne'
                field_simp [hBp]; rw [← hB2]; ring
        linarith
      have h1 := mul_le_mul_of_nonneg_left iG (by linarith : 0 ≤ 1 + μ)
      have h2 := mul_le_mul_of_nonneg_left hY_comb (Real.rpow_nonneg hν.le (-(1 / 3 : ℝ)))
      have h3 := mul_le_mul_of_nonneg_left iR (Real.rpow_nonneg hν.le (-(1 : ℝ)))
      have h4 := mul_le_mul_of_nonneg_left iH (Real.rpow_nonneg hν.le (-(1 : ℝ)))
      linarith
    rw [hL_split] at hint_le
    linarith [hint_le.trans hR_split]
  -- Step 2: Let `ε → 0+`
  set RHS_tot := normH1Pipe Lz u₀ ^ 2 + M_c *
    ((1 + μ) * gradv_L2 ^ 2 +
     ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
     ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
     ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2)
  have hbc : ∀ b c : ℝ, 0 < b → b < c → c < T →
      normGradL2Pipe Lz (w c) ^ 2 + (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo b c, normH2Pipe Lz (w t) ^ 2 ≤
        normGradL2Pipe Lz (w b) ^ 2 + M_c *
          ((1 + μ) * gradv_L2 ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
           ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
    intro b c hb hbc hc
    have hcont_eps : ContinuousAt (fun ε : ℝ => normGradL2Pipe Lz (w b) ^ 2 + M_c *
        ((1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * (timeL2 T D + ε) ^ (4 / 3 : ℝ) * (gradv_L2 + ε) ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2)) 0 := by
      have h1 : ContinuousAt (fun ε : ℝ => (timeL2 T D + ε) ^ (4 / 3 : ℝ)) 0 :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).continuousAt.comp
          (continuousAt_const.add continuousAt_id)
      have h2 : ContinuousAt (fun ε : ℝ => (gradv_L2 + ε) ^ (2 / 3 : ℝ)) 0 :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.comp
          (continuousAt_const.add continuousAt_id)
      exact continuousAt_const.add (continuousAt_const.mul (((continuousAt_const.add
        ((continuousAt_const.mul h1).mul h2)).add continuousAt_const).add continuousAt_const))
    have htend : Tendsto (fun n : ℕ => normGradL2Pipe Lz (w b) ^ 2 + M_c *
        ((1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * (timeL2 T D + 1 / ((n : ℝ) + 1)) ^ (4 / 3 : ℝ) * (gradv_L2 + 1 / ((n : ℝ) + 1)) ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2)) atTop
        (𝓝 (normGradL2Pipe Lz (w b) ^ 2 + M_c *
          ((1 + μ) * gradv_L2 ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
           ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2))) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, add_zero] using hcont_eps.tendsto.comp h0
    exact ge_of_tendsto htend (Eventually.of_forall fun n => hbc_eps b c (1 / ((n : ℝ) + 1)) hb hbc hc (by positivity))
  -- Step 3: Bound `normGradL2Pipe Lz (w 0) ^ 2 ≤ normH1Pipe Lz u₀ ^ 2`
  have hG0_le : normGradL2Pipe Lz (w 0) ^ 2 ≤ normH1Pipe Lz u₀ ^ 2 := by
    have hu0_H1 : InH1Pipe Lz (u 0) := (hs.2.1 0 le_rfl (hT.1.trans hT.2)).1.1
    have hnz0 : InH1Pipe Lz (nonZeroAxialR Lz (u 0)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hL hu0_H1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu0_H1 i⟩⟩
    have hw0_eq : normGradL2Pipe Lz (w 0) = normGradL2Pipe Lz (nonZeroAxialR Lz (u 0)) := by
      unfold w fluctuation; rw [mul_zero, Real.exp_zero, normGradL2Pipe_smul hL 1 hnz0]; simp
    have h1 : normGradL2Pipe Lz (w 0) ≤ normH1Pipe Lz u₀ := by
      rw [hw0_eq]
      calc normGradL2Pipe Lz (nonZeroAxialR Lz (u 0)) ≤ normGradL2Pipe Lz (u 0) := nonZeroAxialR_normGrad_le hL hu0_H1
        _ = normGradL2Pipe Lz u₀ := normGradL2Pipe_congr_ae hL hu0_H1 hs.2.2.1
        _ ≤ normH1Pipe Lz u₀ := normGradL2Pipe_le_normH1Pipe u₀
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  -- Step 4: Let `b → 0+` to get for every `c ∈ Ioo 0 T`:
  -- `normGradL2Pipe Lz (w c) ^ 2 + (ν / K_e^2) * ∫_0^c normH2Pipe Lz (w t)^2 ≤ RHS_tot`
  have hc_bound : ∀ c ∈ Ioo (0 : ℝ) T,
      normGradL2Pipe Lz (w c) ^ 2 + (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo 0 c, normH2Pipe Lz (w t) ^ 2 ≤ RHS_tot := by
    intro c hc
    let b_seq : ℕ → ℝ := fun n => c / ((n : ℝ) + 2)
    have hb_pos (n : ℕ) : 0 < b_seq n := div_pos hc.1 (by positivity)
    have hb_lt (n : ℕ) : b_seq n < c := div_lt_self hc.1 (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    have hb_lim : Tendsto b_seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h0 : Tendsto (fun n : ℕ => c * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (c * 0)) :=
        tendsto_const_nhds.mul h1
      rw [mul_zero] at h0
      exact h0.congr fun n => by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        dsimp only [b_seq]; push_cast; field_simp [hn.ne']; ring
    have hH2_sq_int : IntegrableOn (fun t => normH2Pipe Lz (w t) ^ 2) (Ioo 0 c) := by
      have hi : IntegrableOn (fun t => normH2Pipe Lz (w t) ^ 2) (Ioo 0 T) :=
        ((memLp_two_iff_integrable_sq_norm hH2_m.aestronglyMeasurable).mp hH2_m).congr
          (ae_of_all _ fun t => by simp [Real.norm_eq_abs]; rfl)
      exact hi.mono_set (Ioo_subset_Ioo le_rfl hc.2.le)
    have hL_lim : Tendsto (fun n => normGradL2Pipe Lz (w c) ^ 2 +
        (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo (b_seq n) c, normH2Pipe Lz (w t) ^ 2) atTop
        (𝓝 (normGradL2Pipe Lz (w c) ^ 2 + (ν / stokesKe Lz hL HL ^ 2) * ∫ t in Ioo 0 c, normH2Pipe Lz (w t) ^ 2)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_setIntegral_Ioo_left hc.1 hH2_sq_int hb_pos (fun n => (hb_lt n).le) hb_lim))
    have hGb_lim : Tendsto (fun n => normGradL2Pipe Lz (w (b_seq n)) ^ 2) atTop (𝓝 (normGradL2Pipe Lz (w 0) ^ 2)) := by
      have hcw := (hG_cont.pow 2) 0 ⟨le_rfl, hT.1.le⟩
      have hmem : ∀ n, b_seq n ∈ Icc (0 : ℝ) T := fun n => ⟨(hb_pos n).le, (hb_lt n).le.trans hc.2.le⟩
      exact hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim (Eventually.of_forall hmem))
    have hR_lim : Tendsto (fun n => normGradL2Pipe Lz (w (b_seq n)) ^ 2 + M_c *
        ((1 + μ) * gradv_L2 ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
         ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2)) atTop
        (𝓝 (normGradL2Pipe Lz (w 0) ^ 2 + M_c *
          ((1 + μ) * gradv_L2 ^ 2 +
           ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
           ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
           ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2))) :=
      hGb_lim.add tendsto_const_nhds
    have hle := le_of_tendsto_of_tendsto hL_lim hR_lim (Eventually.of_forall fun n =>
      hbc (b_seq n) c (hb_pos n) (hb_lt n) hc.2)
    linarith only [hle, hG0_le]
  -- Step 5: Extract `v_LinfH1 ^ 2 ≤ (1 + Lz ^ 2) * RHS_tot` and `ν * v_L2H2 ^ 2 ≤ stokesKe ^ 2 * RHS_tot`
  have hRHS_nn : 0 ≤ RHS_tot := by
    dsimp only [RHS_tot]
    have h1 : 0 ≤ timeL2 T D := ENNReal.toReal_nonneg
    have h2 : 0 ≤ gradv_L2 := ENNReal.toReal_nonneg
    positivity
  have hH1_sup_sq : v_LinfH1 ^ 2 ≤ (1 + Lz ^ 2) * RHS_tot := by
    have hpt_open : ∀ t ∈ Ioo (0 : ℝ) T, normH1Pipe Lz (w t) ≤ Real.sqrt ((1 + Lz ^ 2) * RHS_tot) := by
      intro t ht
      have hG_le : normGradL2Pipe Lz (w t) ^ 2 ≤ RHS_tot := by
        have hnn : 0 ≤ (ν / stokesKe Lz hL HL ^ 2) * ∫ s in Ioo 0 t, normH2Pipe Lz (w s) ^ 2 :=
          mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
        linarith only [hc_bound t ht, hnn]
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
        (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
      have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
        unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
      have hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w t (mkSpace3 (x 0) (x 1) z) = 0 := by
        intro x hx
        have hu_sm := hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
        exact fluctuation_zero_axial hL (hu_sm.mono open_sub_closed).continuousOn hx
      have hpoin := pipe_axial_poincare_vec hL hw_sm hw_per hw_zero
      unfold normH1Pipe
      refine Real.sqrt_le_sqrt ?_
      have hL2_sq : normL2Pipe Lz (w t) ^ 2 ≤ Lz ^ 2 * normGradL2Pipe Lz (w t) ^ 2 :=
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hpoin 2).trans_eq (mul_pow _ _ _)
      nlinarith [hL2_sq, hG_le, sq_nonneg Lz]
    have hpt_closed : ∀ t ∈ Icc (0 : ℝ) T, normH1Pipe Lz (w t) ≤ Real.sqrt ((1 + Lz ^ 2) * RHS_tot) := by
      intro t ht
      have hmem_cl : t ∈ closure (Ioo (0 : ℝ) T) := by rw [closure_Ioo hT.1.ne]; exact ht
      rw [mem_closure_iff_seq_limit] at hmem_cl
      obtain ⟨s, hs_mem, hs_lim⟩ := hmem_cl
      have hcw := hH1_cont t ht
      have hlim := hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hs_mem n)))
      exact le_of_tendsto hlim (Eventually.of_forall fun n => hpt_open (s n) (hs_mem n))
    have hsup_le : v_LinfH1 ≤ Real.sqrt ((1 + Lz ^ 2) * RHS_tot) := by
      refine csSup_le ⟨normH1Pipe Lz (w 0), ⟨0, ⟨le_rfl, hT.1.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; exact hpt_closed t ht
    have hsup_nn : 0 ≤ v_LinfH1 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ hsup_nn hsup_le 2).trans_eq (Real.sq_sqrt (by positivity))
  have hH2_sq_le : ν * v_L2H2 ^ 2 ≤ stokesKe Lz hL HL ^ 2 * RHS_tot := by
    let c_seq : ℕ → ℝ := fun n => T * (1 - 1 / ((n : ℝ) + 2))
    have hc_mem (n : ℕ) : c_seq n ∈ Ioo (0 : ℝ) T := by
      dsimp only [c_seq]
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      exact ⟨mul_pos hT.1 (by linarith), by nlinarith [hT.1]⟩
    have hc_lim : Tendsto c_seq atTop (𝓝 T) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun n : ℕ => T * (1 - 1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (T * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
      rw [sub_zero, mul_one] at h1
      exact h1.congr fun n => by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        dsimp only [c_seq]; push_cast; field_simp [hn.ne']; ring
    have hH2_int : IntegrableOn (fun t => normH2Pipe Lz (w t) ^ 2) (Ioo 0 T) :=
      ((memLp_two_iff_integrable_sq_norm hH2_m.aestronglyMeasurable).mp hH2_m).congr
        (ae_of_all _ fun t => by simp [Real.norm_eq_abs]; rfl)
    have hint_lim : Tendsto (fun n => ∫ t in Ioo 0 (c_seq n), normH2Pipe Lz (w t) ^ 2) atTop
        (𝓝 (∫ t in Ioo 0 T, normH2Pipe Lz (w t) ^ 2)) := by
      have heq (n : ℕ) : (∫ t in Ioo 0 (c_seq n), normH2Pipe Lz (w t) ^ 2) =
          ∫ t in Ioo 0 T, (Ioo 0 (c_seq n)).indicator (fun s => normH2Pipe Lz (w s) ^ 2) t := by
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo le_rfl (hc_mem n).2.le)]
      simp_rw [heq]
      refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖normH2Pipe Lz (w t) ^ 2‖) ?_ ?_ hH2_int.norm ?_
      · exact Eventually.of_forall fun n => hH2_int.aestronglyMeasurable.indicator measurableSet_Ioo
      · exact Eventually.of_forall fun n => ae_of_all _ fun t => by
          by_cases h : t ∈ Ioo 0 (c_seq n)
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hev : ∀ᶠ n in atTop, t ∈ Ioo 0 (c_seq n) := by
          filter_upwards [hc_lim.eventually (lt_mem_nhds ht.2)] with n hn using ⟨ht.1, hn⟩
        exact tendsto_const_nhds.congr' (hev.mono fun n hn => (indicator_of_mem hn _).symm)
    have hle_int : (ν / stokesKe Lz hL HL ^ 2) * (∫ t in Ioo 0 T, normH2Pipe Lz (w t) ^ 2) ≤ RHS_tot :=
      le_of_tendsto (tendsto_const_nhds.mul hint_lim) (Eventually.of_forall fun n => by
        linarith only [hc_bound (c_seq n) (hc_mem n), sq_nonneg (normGradL2Pipe Lz (w (c_seq n)))])
    have htm_eq := timeL2_sq_eq_integral hH2_m
    rw [← htm_eq] at hle_int
    have hmul := mul_le_mul_of_nonneg_left hle_int (pow_pos hKe_pos 2).le
    have hlhs : stokesKe Lz hL HL ^ 2 * ((ν / stokesKe Lz hL HL ^ 2) * v_L2H2 ^ 2) = ν * v_L2H2 ^ 2 := by
      field_simp [(pow_pos hKe_pos 2).ne']
    rwa [hlhs] at hmul
  -- Combine `hH1_sup_sq` and `hH2_sq_le`
  have hcomb : v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * RHS_tot := by
    linarith only [hH1_sup_sq, hH2_sq_le]
  have hRHS_le : RHS_tot ≤ M_c *
      (normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2 ^ 2 +
       ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
       ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 +
       ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2) := by
    dsimp only [RHS_tot, M_c]
    nlinarith [sq_nonneg (normH1Pipe Lz u₀), hCp_nn]
  exact hcomb.trans (by
    calc (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * RHS_tot
        ≤ (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (M_c * _) :=
          mul_le_mul_of_nonneg_left hRHS_le (by positivity)
      _ = (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * M_c * _ := by ring)

/-! ## 6. Direct `H³` and `H¹` Stokes energy theorems -/

private lemma compR_R_memLp {Lz : ℝ} {f : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) :
    MemLp (compR_R f) 2 (pipeMeasure Lz) := by
  have hrad : Measurable rad3 := by unfold rad3 radSq3; fun_prop
  have hm_pair : AEStronglyMeasurable (fun x : Space3 => (x, f x)) (pipeMeasure Lz) :=
    measurable_id.aestronglyMeasurable.prodMk hf.aestronglyMeasurable
  have hm_W : Measurable (fun p : Space3 × Space3 => p.1 0 * p.2 0 + p.1 1 * p.2 1) := by fun_prop
  have hm_c : Measurable (fun p : Space3 × Space3 =>
      if rad3 p.1 = 0 then (0 : ℝ) else (p.1 0 * p.2 0 + p.1 1 * p.2 1) / rad3 p.1) :=
    Measurable.ite (measurableSet_eq_fun (hrad.comp measurable_fst) measurable_const) measurable_const
      (hm_W.div (hrad.comp measurable_fst))
  exact hf.mono ((hm_c.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable.congr
    (ae_of_all _ fun _ => rfl))
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact compR_R_norm_le x (f x))

private lemma normL2Pipe_WfieldR_le_compR_R {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (WfieldR f) ≤ normL2Pipe Lz (compR_R f) := by
  have hW_meas : AEStronglyMeasurable (WfieldR f) (pipeMeasure Lz) := by
    have hm_pair : AEStronglyMeasurable (fun x : Space3 => (x, f x)) (pipeMeasure Lz) :=
      measurable_id.aestronglyMeasurable.prodMk hf.aestronglyMeasurable
    have hm_W : Measurable (fun p : Space3 × Space3 => p.1 0 * p.2 0 + p.1 1 * p.2 1) := by fun_prop
    exact (hm_W.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable
  unfold normL2Pipe normLpPipe
  refine ENNReal.toReal_mono (compR_R_memLp hf).eLpNorm_lt_top.ne (eLpNorm_mono_ae hW_meas ?_)
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  unfold compR_R
  split_ifs with hr
  · have hsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      have h1 : rad3 x ^ 2 = 0 := by rw [hr]; simp
      unfold rad3 radSq3 at h1
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    simp [WfieldR, hx0, hx1]
  · have hpos : 0 < rad3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hle1 : rad3 x ≤ 1 := by
      unfold rad3; exact (Real.sqrt_le_sqrt hx.1.le).trans_eq Real.sqrt_one
    rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos]
    exact mul_le_of_le_one_right (abs_nonneg _) hle1

private lemma normL2Pipe_compR_R_le {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (compR_R f) ≤ normL2Pipe Lz f := by
  unfold normL2Pipe normLpPipe
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_ae (compR_R_memLp hf).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact compR_R_norm_le x (f x)))

/-- A stationary estimate for the fluctuation on each positive time slice.
Only the axial derivative is needed for the transport by the background flow. -/
theorem high_stokes_slice {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let w := fun s => fluctuation Lz μ s (u s)
    ν * normH2Pipe Lz (w t) ≤ stokesKe Lz hL HL *
        (normL2Pipe Lz (fun x => deriv (fun s => w s x) t) + μ * normL2Pipe Lz (w t) +
          normL2Pipe Lz (weakDerivPipe Lz 2 (w t)) + 2 * normL2Pipe Lz (w t) +
            normL2Pipe Lz (forcingField Lz μ u t)) := by
  intro w
  have hw : MemLp (w t) 2 (pipeMeasure Lz) :=
    (nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t ht.1.le ht.2).1.1.1).1.const_smul (Real.exp (μ * t))
  have hr := (normL2Pipe_WfieldR_le_compR_R hw).trans (normL2Pipe_compR_R_le hw)
  exact (stokes_slice_ineq (μ := μ) hL HL hν hμ hs ht le_rfl hr le_rfl).1

set_option maxHeartbeats 600000 in
private lemma compR_R_fluctuation_memLp {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    MemLp (fun t => normL2Pipe Lz (compR_R (fluctuation Lz μ t (u t)))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
  have hL2_cont := fluctuation_normL2_continuousOn (μ := μ) hL hs hT.2
  have hcont : ContinuousOn (fun t => normL2Pipe Lz (compR_R (w t))) (Ioo (0 : ℝ) T) := by
    rw [Metric.continuousOn_iff]
    intro t0 ht0 ε hε
    have heq_w (s : ℝ) (hs_m : s ∈ Ioo (0 : ℝ) T) : MemLp (w s) 2 (pipeMeasure Lz) :=
      ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 s hs_m.1.le (hs_m.2.trans hT.2)).1.1.1).1).const_smul (Real.exp (μ * s))
    have he_cont : ContinuousAt (fun s => Real.exp (μ * s)) t0 := by fun_prop
    set M0 := normL2Pipe Lz (nonZeroAxialR Lz (u t0)) + 1
    set E0 := Real.exp (μ * T) + 1
    have hM0 : 0 < M0 := by dsimp only [M0]; linarith [show 0 ≤ normL2Pipe Lz (nonZeroAxialR Lz (u t0)) from ENNReal.toReal_nonneg]
    have hE0 : 0 < E0 := by dsimp only [E0]; linarith [Real.exp_pos (μ * T)]
    obtain ⟨δ1, hδ1, hd1⟩ := Metric.continuousAt_iff.mp he_cont (ε / (2 * M0)) (by positivity)
    obtain ⟨δ2, hδ2, hd2⟩ := hs.2.2.2.1 t0 ht0.1.le (ht0.2.trans hT.2) (ε / (2 * E0)) (by positivity)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs_o hs_d => ?_⟩
    have hu1 := (hs.2.1 s hs_o.1.le (hs_o.2.trans hT.2)).1.1.1
    have hu2 := (hs.2.1 t0 ht0.1.le (ht0.2.trans hT.2)).1.1.1
    have hnz1 := (nonZeroAxialR_memLp_and_norm_le hL hu1).1
    have hnz2 := (nonZeroAxialR_memLp_and_norm_le hL hu2).1
    have hsplit : normL2Pipe Lz (fun x => w s x - w t0 x) ≤
        Real.exp (μ * s) * normL2Pipe Lz (fun x => nonZeroAxialR Lz (u s) x - nonZeroAxialR Lz (u t0) x) +
        |Real.exp (μ * s) - Real.exp (μ * t0)| * normL2Pipe Lz (nonZeroAxialR Lz (u t0)) := by
      let a := ((hnz1.sub hnz2).const_smul (Real.exp (μ * s))).toLp _
      let b := (hnz2.const_smul (Real.exp (μ * s) - Real.exp (μ * t0))).toLp _
      have htri := norm_add_le a b
      have hab : ‖a + b‖ = normL2Pipe Lz (fun x => w s x - w t0 x) := by
        rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_add a b, ((hnz1.sub hnz2).const_smul (Real.exp (μ * s))).coeFn_toLp,
          (hnz2.const_smul (Real.exp (μ * s) - Real.exp (μ * t0))).coeFn_toLp] with x e1 e2 e3
        rw [e1, Pi.add_apply, e2, e3]
        simp only [Pi.smul_apply, Pi.sub_apply, w, fluctuation]; module
      have ha_n : ‖a‖ = Real.exp (μ * s) * normL2Pipe Lz (fun x => nonZeroAxialR Lz (u s) x - nonZeroAxialR Lz (u t0) x) := by
        have h1 : ‖a‖ = normL2Pipe Lz (fun x => Real.exp (μ * s) • (nonZeroAxialR Lz (u s) x - nonZeroAxialR Lz (u t0) x)) :=
          Lp.norm_toLp _ _
        rw [h1, normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
      have hb_n : ‖b‖ = |Real.exp (μ * s) - Real.exp (μ * t0)| * normL2Pipe Lz (nonZeroAxialR Lz (u t0)) := by
        have h1 : ‖b‖ = normL2Pipe Lz (fun x => (Real.exp (μ * s) - Real.exp (μ * t0)) • nonZeroAxialR Lz (u t0) x) :=
          Lp.norm_toLp _ _
        rw [h1, normL2Pipe_smul]
      rwa [hab, ha_n, hb_n] at htri
    have ht1 : Real.exp (μ * s) * normL2Pipe Lz (fun x => nonZeroAxialR Lz (u s) x - nonZeroAxialR Lz (u t0) x) < ε / 2 := by
      have hex : Real.exp (μ * s) ≤ E0 := by
        dsimp only [E0]; linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_o.2.le hμ)]
      have hn : normL2Pipe Lz (fun x => nonZeroAxialR Lz (u s) x - nonZeroAxialR Lz (u t0) x) < ε / (2 * E0) := by
        calc _ = normL2Pipe Lz (nonZeroAxialR Lz (fun x => u s x - u t0 x)) :=
              normL2Pipe_congr_ae (nonZeroAxialR_sub hL hu1 hu2).symm
          _ ≤ normL2Pipe Lz (fun x => u s x - u t0 x) := (nonZeroAxialR_memLp_and_norm_le hL (hu1.sub hu2)).2
          _ ≤ normH1Pipe Lz (fun x => u s x - u t0 x) := normL2Pipe_le_normH1Pipe _
          _ < ε / (2 * E0) := hd2 s hs_o.1.le (hs_o.2.trans hT.2)
              (by rw [← Real.dist_eq]; exact lt_of_lt_of_le hs_d (min_le_right _ _))
      calc _ ≤ E0 * normL2Pipe Lz (fun x => nonZeroAxialR Lz (u s) x - nonZeroAxialR Lz (u t0) x) :=
            mul_le_mul_of_nonneg_right hex ENNReal.toReal_nonneg
        _ < E0 * (ε / (2 * E0)) := mul_lt_mul_of_pos_left hn hE0
        _ = ε / 2 := by field_simp [hE0.ne']
    have ht2 : |Real.exp (μ * s) - Real.exp (μ * t0)| * normL2Pipe Lz (nonZeroAxialR Lz (u t0)) < ε / 2 := by
      have hd := hd1 (lt_of_lt_of_le hs_d (min_le_left _ _))
      rw [Real.dist_eq] at hd
      calc _ ≤ |Real.exp (μ * s) - Real.exp (μ * t0)| * M0 :=
            mul_le_mul_of_nonneg_left (by dsimp only [M0]; linarith) (abs_nonneg _)
        _ < (ε / (2 * M0)) * M0 := mul_lt_mul_of_pos_right hd hM0
        _ = ε / 2 := by field_simp [hM0.ne']
    have hdiff_eq : (fun x => compR_R (w s) x - compR_R (w t0) x) = compR_R (fun x => w s x - w t0 x) :=
      funext fun x => by unfold compR_R WfieldR; split_ifs <;> simp <;> ring
    rw [Real.dist_eq]
    calc |normL2Pipe Lz (compR_R (w s)) - normL2Pipe Lz (compR_R (w t0))|
        ≤ normL2Pipe Lz (fun x => compR_R (w s) x - compR_R (w t0) x) :=
          normL2Pipe_sub_le (compR_R_memLp (heq_w s hs_o)) (compR_R_memLp (heq_w t0 ht0))
      _ = normL2Pipe Lz (compR_R (fun x => w s x - w t0 x)) := by rw [hdiff_eq]
      _ ≤ normL2Pipe Lz (fun x => w s x - w t0 x) := normL2Pipe_compR_R_le ((heq_w s hs_o).sub (heq_w t0 ht0))
      _ < ε := by linarith
  have hmeas : AEStronglyMeasurable (fun t => normL2Pipe Lz (compR_R (w t))) (volume.restrict (Ioo (0 : ℝ) T)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : IntegrableOn (fun t => normL2Pipe Lz (w t) ^ 2) (Ioo (0 : ℝ) T) :=
    ((hL2_cont.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine hdom.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz (compR_R (w t)) from ENNReal.toReal_nonneg)]
  have hwm := ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t ht.1.le (ht.2.trans hT.2)).1.1.1).1).const_smul (Real.exp (μ * t))
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (normL2Pipe_compR_R_le hwm) 2

private lemma compR_R_dz_fluctuation_memLp {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    MemLp (fun t => normL2Pipe Lz (compR_R (partial3 2 (fluctuation Lz μ t (u t))))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
  have hw_joint := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hG_cont := fluctuation_normGrad_continuousOn (μ := μ) hL hs hT.2
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) := isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
  let D2 : ℝ × Space3 → Space3 := fun q =>
    fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) q (0, basis3 2)
  have hD2_sm : ContDiffOn ℝ ∞ D2 (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    (hw_joint.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD2_eq (s : ℝ) (hs_m : s ∈ Ioo (0 : ℝ) T) (x : Space3) (hx : x ∈ PipeOpen) :
      D2 (s, x) = partial3 2 (w s) x := by
    have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
    have hmem_sx : (s, x) ∈ Ioo (0 : ℝ) Tmax ×ˢ PipeOpen := ⟨⟨hs_m.1, hs_m.2.trans hT.2⟩, hx⟩
    have hnhds := Filter.mem_of_superset (hopen.mem_nhds hmem_sx)
      (Set.prod_mono Subset.rfl open_sub_closed)
    have hd := (hw_joint.contDiffAt hnhds).differentiableAt (by simp)
    have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    dsimp only [D2]; rw [fderivWithin_of_mem_nhds hnhds]
    unfold partial3; change fderiv ℝ _ (s, x) (0, basis3 2) = _; erw [hcomp.fderiv]; rfl
  have hm_s (s : ℝ) (hs_m : s ∈ Ioo (0 : ℝ) T) : MemLp (partial3 2 (w s)) 2 (pipeMeasure Lz) := by
    have hc : ContinuousOn (fun x => D2 (s, x)) closedPipe :=
      hD2_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨⟨hs_m.1, hs_m.2.trans hT.2⟩, hx⟩
    exact ((memLp_two_iff_integrable_sq_norm
      ((hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hc.norm.pow 2))).ae_eq
      (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hD2_eq s hs_m x hx.1)
  have hcont : ContinuousOn (fun t => normL2Pipe Lz (compR_R (partial3 2 (w t)))) (Ioo (0 : ℝ) T) := by
    rw [Metric.continuousOn_iff]
    intro t0 ht0 ε hε
    haveI : IsFiniteMeasure (volume.restrict (PipeFund Lz)) := pipe_finite Lz
    have hfg : ContinuousOn (fun q : ℝ × Space3 => ‖D2 q - D2 (t0, q.2)‖ ^ 2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
      (hD2_sm.continuousOn.sub (hD2_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd)
        fun _ hq => ⟨⟨ht0.1, ht0.2.trans hT.2⟩, hq.2⟩)).norm.pow 2
    obtain ⟨δ0, hδ0, hsub0⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
    set r := δ0 / 2
    have hr_pos : 0 < r := half_pos hδ0
    have hcb : Metric.closedBall t0 r ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
      rw [Metric.mem_closedBall] at hs_m
      have hr_eq : r = δ0 / 2 := rfl
      have hsT := hsub0 (show dist s t0 < δ0 by linarith)
      exact ⟨hsT.1, hsT.2.trans hT.2⟩
    have hK : IsCompact (Metric.closedBall t0 r ×ˢ {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz}) :=
      (isCompact_closedBall t0 r).prod (closedPipe_slab_compact hL)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hfg.mono (Set.prod_mono hcb fun _ hx => hx.1))
    have hca : ContinuousAt (fun s => ∫ x in PipeFund Lz, ‖D2 (s, x) - D2 (t0, x)‖ ^ 2) t0 := by
      refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Metric.ball_mem_nhds t0 hr_pos] with s hs_b
        exact ((hfg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx =>
          ⟨hcb (Metric.ball_subset_closedBall hs_b), hx⟩).mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable
          (fund_measurable Lz)
      · filter_upwards [Metric.ball_mem_nhds t0 hr_pos] with s hs_b
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact (hM (s, x) ⟨Metric.ball_subset_closedBall hs_b, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans
          (le_max_left M 0)
      · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact (hfg.comp (continuousOn_id.prodMk continuousOn_const) fun s hs_m =>
          ⟨hs_m, open_sub_closed hx.1⟩).continuousAt (isOpen_Ioo.mem_nhds ⟨ht0.1, ht0.2.trans hT.2⟩)
    obtain ⟨δ, hδ, hlt⟩ := Metric.continuousAt_iff.mp hca (ε ^ 2) (by positivity)
    refine ⟨δ, hδ, fun t ht hdt => ?_⟩
    have hval := hlt hdt
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, Real.dist_eq, sub_zero] at hval
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hval
    have hdiff_eq : (fun x => compR_R (partial3 2 (w t)) x - compR_R (partial3 2 (w t0)) x) =
        compR_R (fun x => partial3 2 (w t) x - partial3 2 (w t0) x) := funext fun x => by
      unfold compR_R WfieldR; split_ifs <;> simp <;> ring
    have hnorm_sq : normL2Pipe Lz (fun x => partial3 2 (w t) x - partial3 2 (w t0) x) ^ 2 =
        ∫ x in PipeFund Lz, ‖D2 (t, x) - D2 (t0, x)‖ ^ 2 := by
      have hsub_m : MemLp (fun x => partial3 2 (w t) x - partial3 2 (w t0) x) 2 (pipeMeasure Lz) :=
        (hm_s t ht).sub (hm_s t0 ht0)
      rw [normL2Pipe_sq_eq_integral hsub_m]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [hD2_eq t ht x hx.1, hD2_eq t0 ht0 x hx.1]
    have hlt_norm : normL2Pipe Lz (fun x => partial3 2 (w t) x - partial3 2 (w t0) x) < ε := by
      by_contra hge; push Not at hge
      have hsq_ge : ε ^ 2 ≤ normL2Pipe Lz (fun x => partial3 2 (w t) x - partial3 2 (w t0) x) ^ 2 :=
        pow_le_pow_left₀ hε.le hge 2
      linarith
    rw [Real.dist_eq]
    calc |normL2Pipe Lz (compR_R (partial3 2 (w t))) - normL2Pipe Lz (compR_R (partial3 2 (w t0)))|
        ≤ normL2Pipe Lz (fun x => compR_R (partial3 2 (w t)) x - compR_R (partial3 2 (w t0)) x) :=
          normL2Pipe_sub_le (compR_R_memLp (hm_s t ht)) (compR_R_memLp (hm_s t0 ht0))
      _ = normL2Pipe Lz (compR_R (fun x => partial3 2 (w t) x - partial3 2 (w t0) x)) := by rw [hdiff_eq]
      _ ≤ normL2Pipe Lz (fun x => partial3 2 (w t) x - partial3 2 (w t0) x) :=
          normL2Pipe_compR_R_le ((hm_s t ht).sub (hm_s t0 ht0))
      _ < ε := hlt_norm
  have hmeas : AEStronglyMeasurable (fun t => normL2Pipe Lz (compR_R (partial3 2 (w t)))) (volume.restrict (Ioo (0 : ℝ) T)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : IntegrableOn (fun t => normGradL2Pipe Lz (w t) ^ 2) (Ioo (0 : ℝ) T) :=
    ((hG_cont.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine hdom.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz (compR_R (partial3 2 (w t))) from ENNReal.toReal_nonneg)]
  have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
    unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
  have hwd2 : HasWeakDerivPipe Lz 2 (w t) (partial3 2 (w t)) := by
    let g : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)
    have hg_c : ContinuousOn g closedPipe :=
      ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hge (x : Space3) (hx : x ∈ PipeOpen) : partial3 2 (w t) x = g x := by
      unfold g partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hcl := real_vector_classical hL hw_sm.continuousOn ((hw_sm.mono open_sub_closed).differentiableOn (by simp))
      hg_c hge (fun x _ => hw_per x)
    exact weak_congr hcl (ae_of_all _ fun _ => rfl)
      (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm)
  have hle : normL2Pipe Lz (compR_R (partial3 2 (w t))) ≤ normGradL2Pipe Lz (w t) := by
    calc normL2Pipe Lz (compR_R (partial3 2 (w t)))
        ≤ normL2Pipe Lz (partial3 2 (w t)) := normL2Pipe_compR_R_le hwd2.2.1
      _ = normL2Pipe Lz (weakDerivPipe Lz 2 (w t)) := normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwd2).symm
      _ ≤ normGradL2Pipe Lz (w t) := by
          unfold normGradL2Pipe; apply Real.le_sqrt_of_sq_le
          exact Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i (w t)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2

set_option maxHeartbeats 600000 in
/-- Direct proof of the Level 2 Stokes energy bound in the `H³` bootstrap (`HighInputs`),
eliminating `StokesData` completely. -/
theorem stokes_energy_H3_direct {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (PipeSlice Lz)}
    (hjets : jetSlices Lz T (forcingField Lz μ u) F dF) :
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let fl : ℝ → Space3 → Space3C := fun t x => realToComplex (w t x)
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let dzvrz_L2 := timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))) +
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t))))
    let vr_L2L2 := timeL2 T (fun t => normL2Pipe Lz (compR_C (fl t)))
    v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ stokesConst Lz hL HL *
      (normH3Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
       ν ^ (-(1 / 3 : ℝ)) * dzvrz_L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
       ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 +
       ν ^ (-(1 : ℝ)) * ‖F‖ ^ 2) := by
  intro w fl v_LinfH1 v_L2H2 gradv_L2L2 dzvrz_L2 vr_L2L2
  let D : ℝ → ℝ := fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))
  let R : ℝ → ℝ := fun t => normL2Pipe Lz (compR_C (fl t))
  let H_fn : ℝ → ℝ := fun t => ‖F t‖
  have hw_joint := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hD_ae_eq : ∀ t ∈ Ioo (0 : ℝ) T, D t = normL2Pipe Lz (compR_R (partial3 2 (w t))) := by
    intro t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
      hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
      unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
    have hwd := hasWeakDerivPipe_compR_C_two hL hw_sm hw_per
    have hex : ∃ g, HasWeakDerivPipe Lz 2 (compR_C (fl t)) g := ⟨_, hwd⟩
    have hch : HasWeakDerivPipe Lz 2 (compR_C (fl t)) (weakDerivPipe Lz 2 (compR_C (fl t))) := by
      unfold weakDerivPipe; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
    change normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t))) = normL2Pipe Lz (compR_R (partial3 2 (w t)))
    rw [normL2Pipe_congr_ae (weak_unique hL hch hwd)]
    unfold normL2Pipe normLpPipe; congr 1
    exact eLpNorm_congr_norm_ae hwd.2.1.aestronglyMeasurable
      ((Complex.reCLM.comp_memLp' hwd.2.1).aestronglyMeasurable.congr (ae_of_all _ fun _ => by simp))
      (ae_of_all _ fun x => by rw [Complex.norm_real])
  have hR_ae_eq : ∀ t ∈ Ioo (0 : ℝ) T, R t = normL2Pipe Lz (compR_R (w t)) := by
    intro t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
      hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
      unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
    have hwd := hasWeakDerivPipe_compR_C_two hL hw_sm hw_per
    change normL2Pipe Lz (compR_C (fl t)) = normL2Pipe Lz (compR_R (w t))
    unfold normL2Pipe normLpPipe; congr 1
    have heq : compR_C (fl t) = fun x => (compR_R (w t) x : ℂ) := funext fun x => by
      unfold compR_C compR_R WfieldC WfieldR fl realToComplex mkSpace3C; split_ifs <;> simp
    have h1 : MemLp (fun x => (compR_R (w t) x : ℂ)) 2 (pipeMeasure Lz) := heq ▸ hwd.1
    rw [heq]
    exact eLpNorm_congr_norm_ae h1.aestronglyMeasurable
      ((Complex.reCLM.comp_memLp' h1).aestronglyMeasurable.congr (ae_of_all _ fun _ => by simp))
      (ae_of_all _ fun x => by rw [Complex.norm_real])
  have hD_m : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (compR_R_dz_fluctuation_memLp (μ := μ) hL hs hT).ae_eq
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hD_ae_eq t ht).symm)
  have hR_m : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (compR_R_fluctuation_memLp (μ := μ) hL hμ hs hT).ae_eq
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hR_ae_eq t ht).symm)
  have hH_m : MemLp H_fn 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp F).norm.restrict (Ioo (0 : ℝ) T)
  have hD_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (WfieldR (partial3 2 (w t))) ≤ D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hD_ae_eq t ht]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hw_sm := hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    let g : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)
    have hg_c : ContinuousOn g closedPipe :=
      ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hpm : MemLp (partial3 2 (w t)) 2 (pipeMeasure Lz) :=
      ((memLp_two_iff_integrable_sq_norm
        ((hg_c.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hg_c.norm.pow 2))).ae_eq
        (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
            unfold g partial3
            rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)])
    exact normL2Pipe_WfieldR_le_compR_R hpm
  have hR_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (WfieldR (w t)) ≤ R t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hR_ae_eq t ht]
    have hwm := ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t ht.1.le (ht.2.trans hT.2)).1.1.1).1).const_smul (Real.exp (μ * t))
    exact normL2Pipe_WfieldR_le_compR_R hwm
  have hH_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (forcingField Lz μ u t) ≤ H_fn t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hjets] with t ht hjt
    simp only [ht, ↓reduceIte] at hjt
    have h1 : normL2Pipe Lz (forcingField Lz μ u t) = ‖F t none‖ := by
      rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
      exact eLpNorm_congr_ae ((hjt.1 none).mono fun _ h => h.symm)
    rw [h1]; exact PiLp.norm_apply_le (F t) none
  have hmaster := stokes_energy_master hL HL hν hμ hs hT hD_m hR_m hH_m hD_ae hR_ae hH_ae
  have hD_le : timeL2 T D ≤ dzvrz_L2 := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hH_le : timeL2 T H_fn ≤ ‖F‖ := by
    rw [Lp.norm_def]; unfold timeL2 timeLp H_fn
    refine ENNReal.toReal_mono (Lp.memLp F).eLpNorm_lt_top.ne ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    exact le_of_eq (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable F).norm (Lp.aestronglyMeasurable F)
      (ae_of_all _ fun _ => norm_norm _))
  have hu_le : normH1Pipe Lz u₀ ≤ normH3Pipe Lz u₀ :=
    (normH1Pipe_le_normH2Pipe u₀).trans (normH2Pipe_le_normH3Pipe u₀)
  refine hmaster.trans ?_
  have hC_le : (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL) ≤ stokesConst Lz hL HL := by
    unfold stokesConst
    have hCp := stokesCp_nonneg Lz hL HL
    nlinarith [sq_nonneg Lz, sq_nonneg (stokesKe Lz hL HL)]
  have hterm_le :
      normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
        ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
        ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2 ≤
      normH3Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
        ν ^ (-(1 / 3 : ℝ)) * dzvrz_L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
        ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * ‖F‖ ^ 2 := by
    have h1 : normH1Pipe Lz u₀ ^ 2 ≤ normH3Pipe Lz u₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_le 2
    have h2 : timeL2 T D ^ (4 / 3 : ℝ) ≤ dzvrz_L2 ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hD_le (by norm_num)
    have h3 : timeL2 T H_fn ^ 2 ≤ ‖F‖ ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hH_le 2
    have h2' : ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) ≤
        ν ^ (-(1 / 3 : ℝ)) * dzvrz_L2 ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hν.le _))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    have h3' : ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2 ≤ ν ^ (-(1 : ℝ)) * ‖F‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hν.le _)
    linarith only [h1, h2', h3']
  have hpos_rhs : 0 ≤ normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2L2 ^ 2 +
      ν ^ (-(1 / 3 : ℝ)) * timeL2 T D ^ (4 / 3 : ℝ) * gradv_L2L2 ^ (2 / 3 : ℝ) +
      ν ^ (-(1 : ℝ)) * vr_L2L2 ^ 2 + ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2 := by
    have h1 : 0 ≤ timeL2 T D := ENNReal.toReal_nonneg
    have h2 : 0 ≤ gradv_L2L2 := ENNReal.toReal_nonneg
    positivity
  exact mul_le_mul hC_le hterm_le hpos_rhs (by linarith [stokesConst_ge_one Lz hL HL])

set_option maxHeartbeats 600000 in
/-- Direct proof of the Level 2 Stokes energy bound in the `H¹` bootstrap (`LowInputs`),
eliminating `StokesData` completely. -/
theorem stokes_energy_H1_direct {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {H : TimeL2 (PipeSlice Lz)}
    (hH_slices : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ∀ᵐ x ∂pipeMeasure Lz, H t x = nonZeroAxialR Lz (weightedConvection μ t (u t)) x) :
    let Y := normH1Pipe Lz u₀ + ‖H‖
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let v_LinfH1 := sSup ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T)
    let v_L2H2 := timeL2 T (fun s => normH2Pipe Lz (w s))
    let gradv_L2 := timeL2 T (fun s => normGradL2Pipe Lz (w s))
    let vrz_L2 := timeL2 T (fun s => normL2Pipe Lz (compR_R (w s))) +
      timeL2 T (fun s => normL2Pipe Lz (fun x => w s x 2))
    v_LinfH1 ^ 2 + ν * v_L2H2 ^ 2 ≤ stokesConst Lz hL HL *
      (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
       ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2) := by
  intro Y w v_LinfH1 v_L2H2 gradv_L2 vrz_L2
  let D : ℝ → ℝ := fun t => normGradL2Pipe Lz (w t)
  let R : ℝ → ℝ := fun t => normL2Pipe Lz (compR_R (w t))
  let H_fn : ℝ → ℝ := fun t => ‖H t‖
  have hw_joint := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hG_cont := fluctuation_normGrad_continuousOn (μ := μ) hL hs hT.2
  have hD_m : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas : AEStronglyMeasurable D (volume.restrict (Ioo (0 : ℝ) T)) :=
      (hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    exact ((hG_cont.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hR_m : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    compR_R_fluctuation_memLp (μ := μ) hL hμ hs hT
  have hH_m : MemLp H_fn 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp H).norm.restrict (Ioo (0 : ℝ) T)
  have hD_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (WfieldR (partial3 2 (w t))) ≤ D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hw_sm := hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hw_per : IsAxialPeriodic Lz (w t) := fun x => by
      unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
    have hwd2 : HasWeakDerivPipe Lz 2 (w t) (partial3 2 (w t)) := by
      let g : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)
      have hg_c : ContinuousOn g closedPipe :=
        ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have hge (x : Space3) (hx : x ∈ PipeOpen) : partial3 2 (w t) x = g x := by
        unfold g partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl := real_vector_classical hL hw_sm.continuousOn ((hw_sm.mono open_sub_closed).differentiableOn (by simp))
        hg_c hge (fun x _ => hw_per x)
      exact weak_congr hcl (ae_of_all _ fun _ => rfl)
        (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm)
    calc normL2Pipe Lz (WfieldR (partial3 2 (w t)))
        ≤ normL2Pipe Lz (compR_R (partial3 2 (w t))) := normL2Pipe_WfieldR_le_compR_R hwd2.2.1
      _ ≤ normL2Pipe Lz (partial3 2 (w t)) := normL2Pipe_compR_R_le hwd2.2.1
      _ = normL2Pipe Lz (weakDerivPipe Lz 2 (w t)) := normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwd2).symm
      _ ≤ normGradL2Pipe Lz (w t) := by
          unfold normGradL2Pipe; apply Real.le_sqrt_of_sq_le
          exact Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i (w t)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)
  have hR_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (WfieldR (w t)) ≤ R t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hwm := ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t ht.1.le (ht.2.trans hT.2)).1.1.1).1).const_smul (Real.exp (μ * t))
    exact normL2Pipe_WfieldR_le_compR_R hwm
  have hH_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (forcingField Lz μ u t) ≤ H_fn t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hH_slices] with t ht hst
    have h1 : normL2Pipe Lz (forcingField Lz μ u t) = ‖H t‖ := by
      rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
      exact eLpNorm_congr_ae ((hst ht).mono fun _ h => h.symm)
    exact h1.le
  have hmaster := stokes_energy_master hL HL hν hμ hs hT hD_m hR_m hH_m hD_ae hR_ae hH_ae
  have hR_le : timeL2 T R ≤ vrz_L2 := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hH_le : timeL2 T H_fn ≤ Y := by
    have h1 : timeL2 T H_fn ≤ ‖H‖ := by
      rw [Lp.norm_def]; unfold timeL2 timeLp H_fn
      refine ENNReal.toReal_mono (Lp.memLp H).eLpNorm_lt_top.ne ?_
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      exact le_of_eq (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable H).norm (Lp.aestronglyMeasurable H)
        (ae_of_all _ fun _ => norm_norm _))
    exact h1.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hu_le : normH1Pipe Lz u₀ ≤ Y := le_add_of_nonneg_right (norm_nonneg H)
  have hg_pow : gradv_L2 ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) = gradv_L2 ^ 2 := by
    rw [← Real.rpow_add' (show 0 ≤ gradv_L2 from ENNReal.toReal_nonneg) (by norm_num)]; norm_num
  have hνp : 1 ≤ ν ^ (-(1 / 3 : ℝ)) := rpow_one_le_of_nonpos hν hν1 (by norm_num)
  have hcomb_g : (1 + μ) * gradv_L2 ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) ≤
      3 * (ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2) := by
    rw [mul_assoc, hg_pow]
    nlinarith [hμ1, hνp, sq_nonneg gradv_L2]
  have hterm_le :
      normH1Pipe Lz u₀ ^ 2 + (1 + μ) * gradv_L2 ^ 2 +
        ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ (4 / 3 : ℝ) * gradv_L2 ^ (2 / 3 : ℝ) +
        ν ^ (-(1 : ℝ)) * timeL2 T R ^ 2 + ν ^ (-(1 : ℝ)) * timeL2 T H_fn ^ 2 ≤
      3 * (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
        ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2) := by
    have h1 : normH1Pipe Lz u₀ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_le 2
    have h2 : timeL2 T R ^ 2 ≤ vrz_L2 ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hR_le 2
    have h3 : timeL2 T H_fn ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hH_le 2
    have h2' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hν.le (-(1 : ℝ)))
    have h3' := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hν.le (-(1 : ℝ)))
    have hnn1 : 0 ≤ Y ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 := by positivity
    have hnn3 : 0 ≤ ν ^ (-(1 : ℝ)) * Y ^ 2 := by positivity
    linarith only [h1, hcomb_g, h2', h3', hnn1, hnn2, hnn3]
  refine hmaster.trans ?_
  have hC_le : 3 * ((1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL)) ≤ stokesConst Lz hL HL := by
    unfold stokesConst
    have hCp := stokesCp_nonneg Lz hL HL
    nlinarith [sq_nonneg Lz, sq_nonneg (stokesKe Lz hL HL)]
  calc (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL) * _
      ≤ (1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL) *
          (3 * (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
            ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2)) :=
        mul_le_mul_of_nonneg_left hterm_le (by have := stokesCp_nonneg Lz hL HL; positivity)
    _ = 3 * ((1 + Lz ^ 2 + stokesKe Lz hL HL ^ 2) * (16 + 2 * stokesCp Lz hL HL)) *
          (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
            ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2) := by ring
    _ ≤ stokesConst Lz hL HL *
          (Y ^ 2 + ν ^ (-(1 / 3 : ℝ)) * gradv_L2 ^ 2 +
            ν ^ (-(1 : ℝ)) * vrz_L2 ^ 2 + ν ^ (-(1 : ℝ)) * Y ^ 2) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)

end PipePoiseuille
