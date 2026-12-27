-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.KineticSlabs
public import PipePoiseuille.Proofs.KineticEnergy
public import PipePoiseuille.Proofs.WeakRepresentatives
public import PipePoiseuille.Defs.Products

/-!
# Constructing `KineticData` directly from a strong perturbed Navier--Stokes solution

Eliminates all four `KineticData` hypotheses (Level 1 in `LowInputs`, and Levels 1, 3 (`∂_z`),
and 4 (`∂_t`) in `HighInputs`) using `build_kinetic_slab`, `IsStrongPertNSSolOn`,
`LocalTheory` `H²` continuity, `InitialConvection`, and `kinetic_equation` + `time_lift`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Spatial `L²`, weak-derivative, and `timeL2` helpers -/

lemma normL2Pipe_sq_eq_integral {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂pipeMeasure Lz := by
  let g := hf.toLp f
  have hgn : ‖g‖ = normL2Pipe Lz f := Lp.norm_toLp f hf
  rw [← hgn, ← real_inner_self_eq_norm_sq (x := g), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

lemma normL2Pipe_congr_ae {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f g : Space3 → F} (h : f =ᵐ[pipeMeasure Lz] g) :
    normL2Pipe Lz f = normL2Pipe Lz g := by
  unfold normL2Pipe normLpPipe
  rw [eLpNorm_congr_ae h]

lemma normL2Pipe_smul {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (f : Space3 → F) :
    normL2Pipe Lz (fun x => c • f x) = |c| * normL2Pipe Lz f := by
  unfold normL2Pipe normLpPipe
  change (eLpNorm (c • f) 2 (pipeMeasure Lz)).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← Real.norm_eq_abs, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg c)]

lemma normL2Pipe_sub_le {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f g : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    |normL2Pipe Lz f - normL2Pipe Lz g| ≤ normL2Pipe Lz (fun x => f x - g x) := by
  let fp := hf.toLp f
  let gp := hg.toLp g
  have hfn : ‖fp‖ = normL2Pipe Lz f := Lp.norm_toLp f hf
  have hgn : ‖gp‖ = normL2Pipe Lz g := Lp.norm_toLp g hg
  have hsub : ‖fp - gp‖ = normL2Pipe Lz (fun x => f x - g x) := by
    rw [Lp.norm_def]
    unfold normL2Pipe normLpPipe
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub fp gp, hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply]
    exact congrArg₂ (· - ·) h2 h3
  rw [← hfn, ← hgn, ← hsub]
  exact abs_norm_sub_norm_le fp gp

lemma normL2Pipe_le_normH1Pipe {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Space3 → F) : normL2Pipe Lz u ≤ normH1Pipe Lz u :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma normGradL2Pipe_le_normH1Pipe {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Space3 → F) : normGradL2Pipe Lz u ≤ normH1Pipe Lz u :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

lemma normH1Pipe_le_normH2Pipe {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Space3 → F) : normH1Pipe Lz u ≤ normH2Pipe Lz u :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma normH2Pipe_le_normH3Pipe {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Space3 → F) : normH2Pipe Lz u ≤ normH3Pipe Lz u :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma timeL2_sq_eq_integral {T : ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    timeL2 T g ^ 2 = ∫ t in Ioo 0 T, g t ^ 2 := by
  let gp := hg.toLp g
  have hgn : ‖gp‖ = timeL2 T g := Lp.norm_toLp g hg
  rw [← hgn, ← real_inner_self_eq_norm_sq (x := gp), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with t ht
  rw [real_inner_self_eq_norm_sq, ht, Real.norm_eq_abs, sq_abs]

lemma integral_Ioo_le_timeL2_sq {T b c : ℝ} (hb : 0 ≤ b) (hc : c ≤ T) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    (∫ t in Ioo b c, g t ^ 2) ≤ timeL2 T g ^ 2 := by
  rw [timeL2_sq_eq_integral hg]
  have hint : IntegrableOn (fun t => g t ^ 2) (Ioo 0 T) := by
    have h1 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    exact h1.congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
  exact setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ (Ioo_subset_Ioo hb hc))

lemma tendsto_setIntegral_Ioo_left {T : ℝ} (_hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) {b : ℕ → ℝ}
    (hb0 : ∀ j, 0 < b j) (_hbT : ∀ j, b j ≤ T) (hblim : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t in Ioo (b j) T, f t) atTop (𝓝 (∫ t in Ioo 0 T, f t)) := by
  have heq (j : ℕ) : (∫ t in Ioo (b j) T, f t) =
      ∫ t in Ioo 0 T, (Ioo (b j) T).indicator f t := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo (hb0 j).le le_rfl)]
  simp_rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun j => hf.aestronglyMeasurable.indicator measurableSet_Ioo
  · exact Eventually.of_forall fun j => ae_of_all _ fun t => by
      by_cases h : t ∈ Ioo (b j) T
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hev : ∀ᶠ j in atTop, t ∈ Ioo (b j) T := by
      filter_upwards [hblim.eventually (gt_mem_nhds ht.1)] with j hj
      exact ⟨hj, ht.2⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with j hj
    exact (indicator_of_mem hj f).symm

lemma axialMeanR_memLp_and_norm_le {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    MemLp (axialMeanR Lz f) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (axialMeanR Lz f) ≤ normL2Pipe Lz f := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hmp := pipe_preserving Lz
  have hf_int : Integrable f (pipeMeasure Lz) := hf.integrable one_le_two
  have hf2_int : Integrable (fun x => ‖f x‖ ^ 2) (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hfc := (hmp.integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
  have hf2c := (hmp.integrable_comp hf2_int.aestronglyMeasurable).mpr hf2_int
  let m : Horizontal → Space3 := fun xh => Lz⁻¹ • ∫ z in Ioo 0 Lz, f (assemble (xh, z))
  have hm_meas : AEStronglyMeasurable m (volume.restrict splitDisk) :=
    (hfc.aestronglyMeasurable.integral_prod_right').const_smul Lz⁻¹
  have hm_ae : ∀ᵐ p ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))),
      axialMeanR Lz f (assemble p) = m p.1 := by
    refine ae_of_all _ fun p => ?_
    unfold axialMeanR m
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [assemble_point, assemble_point]
    rfl
  have hm_comp_meas : AEStronglyMeasurable (fun x => axialMeanR Lz f x) (pipeMeasure Lz) := by
    have h1 : AEStronglyMeasurable (fun p : Horizontal × ℝ => m p.1)
        ((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))) :=
      hm_meas.comp_fst
    have h2 : AEStronglyMeasurable ((axialMeanR Lz f) ∘ assemble)
        ((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))) :=
      h1.congr (hm_ae.mono fun _ h => h.symm)
    exact (hmp.aestronglyMeasurable_comp_iff assemble.measurableEmbedding).mp h2
  have hm_cs : ∀ᵐ xh ∂volume.restrict splitDisk,
      ‖m xh‖ ^ 2 ≤ Lz⁻¹ * ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖ ^ 2 := by
    filter_upwards [hfc.prod_right_ae, hf2c.prod_right_ae] with xh h1 h2
    have hnorm : ‖m xh‖ ≤ Lz⁻¹ * ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖ := by
      unfold m
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hL.le)
    have hcs1 : (∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖) ^ 2 ≤
        Lz * ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖ ^ 2 := by
      let c_avg : ℝ := Lz⁻¹ * ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖
      have hnn : 0 ≤ ∫ z in Ioo 0 Lz, (‖f (assemble (xh, z))‖ - c_avg) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hi1 : IntegrableOn (fun z => ‖f (assemble (xh, z))‖) (Ioo 0 Lz) := h1.norm
      have hi2 : IntegrableOn (fun z => ‖f (assemble (xh, z))‖ ^ 2) (Ioo 0 Lz) := h2
      have hexp : (∫ z in Ioo 0 Lz, (‖f (assemble (xh, z))‖ - c_avg) ^ 2) =
          (∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖ ^ 2) -
          2 * c_avg * (∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖) + Lz * c_avg ^ 2 := by
        have heq : (fun z => (‖f (assemble (xh, z))‖ - c_avg) ^ 2) =
            fun z => ‖f (assemble (xh, z))‖ ^ 2 - (2 * c_avg) * ‖f (assemble (xh, z))‖ + c_avg ^ 2 := by
          funext z; ring
        have hi12 : IntegrableOn (fun z => ‖f (assemble (xh, z))‖ ^ 2 - (2 * c_avg) * ‖f (assemble (xh, z))‖) (Ioo 0 Lz) :=
          hi2.sub (hi1.const_mul _)
        rw [heq, integral_add hi12 (integrableOn_const (by simp)),
          integral_sub hi2 (hi1.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
      have hmul : 2 * c_avg * (∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖) =
          2 * Lz⁻¹ * (∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖) ^ 2 := by dsimp only [c_avg]; ring
      have hsq : Lz * c_avg ^ 2 = Lz⁻¹ * (∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖) ^ 2 := by
        dsimp only [c_avg]; field_simp [hL.ne']
      have h0 : Lz⁻¹ * (∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖) ^ 2 ≤
          ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖ ^ 2 := by linarith only [hnn, hexp, hmul, hsq]
      have h3 := mul_le_mul_of_nonneg_left h0 hL.le
      rwa [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at h3
    calc ‖m xh‖ ^ 2
        ≤ (Lz⁻¹ * ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = Lz⁻¹ ^ 2 * (∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖) ^ 2 := by ring
      _ ≤ Lz⁻¹ ^ 2 * (Lz * ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs1 (by positivity)
      _ = Lz⁻¹ * ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖ ^ 2 := by field_simp [hL.ne']
  have hm2_int : Integrable (fun xh => ‖m xh‖ ^ 2) (volume.restrict splitDisk) := by
    refine (hf2c.integral_prod_left.const_mul Lz⁻¹).mono' (hm_meas.norm.pow 2) ?_
    filter_upwards [hm_cs] with xh hxh
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hxh
  have hprod_int : Integrable (fun p : Horizontal × ℝ => ‖m p.1‖ ^ 2)
      ((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))) :=
    hm2_int.comp_fst (volume.restrict (Ioo 0 Lz))
  have hm_sq_int : Integrable (fun x => ‖axialMeanR Lz f x‖ ^ 2) (pipeMeasure Lz) := by
    refine (hmp.integrable_comp (hm_comp_meas.norm.pow 2)).mp ?_
    exact hprod_int.congr (hm_ae.mono fun p hp => by dsimp only [Function.comp_apply, Pi.pow_apply]; rw [hp])
  have hmem : MemLp (axialMeanR Lz f) 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm hm_comp_meas).mpr hm_sq_int
  refine ⟨hmem, ?_⟩
  apply le_of_sq_le_sq _ (show 0 ≤ normL2Pipe Lz f from ENNReal.toReal_nonneg)
  rw [normL2Pipe_sq_eq_integral hmem, normL2Pipe_sq_eq_integral hf,
    ← hmp.integral_comp assemble.measurableEmbedding (fun x => ‖axialMeanR Lz f x‖ ^ 2),
    ← hmp.integral_comp assemble.measurableEmbedding (fun x => ‖f x‖ ^ 2)]
  change (∫ p, ‖axialMeanR Lz f (assemble p)‖ ^ 2 ∂_) ≤ ∫ p, ((fun x => ‖f x‖ ^ 2) ∘ assemble) p ∂_
  rw [integral_congr_ae (hm_ae.mono fun p hp => by rw [hp]), integral_prod _ hprod_int, integral_prod _ hf2c]
  dsimp only [Function.comp_apply]
  have hconst_z : ∀ xh : Horizontal, (∫ _z in Ioo 0 Lz, ‖m xh‖ ^ 2) = Lz * ‖m xh‖ ^ 2 := fun xh => by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
  simp_rw [hconst_z]
  rw [integral_const_mul]
  calc Lz * ∫ xh in splitDisk, ‖m xh‖ ^ 2
      ≤ Lz * ∫ xh in splitDisk, (Lz⁻¹ * ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_mono_ae hm2_int (hf2c.integral_prod_left.const_mul Lz⁻¹) hm_cs) hL.le
    _ = ∫ xh in splitDisk, ∫ z in Ioo 0 Lz, ‖f (assemble (xh, z))‖ ^ 2 := by
        rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

lemma nonZeroAxialR_memLp_and_norm_le {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    MemLp (nonZeroAxialR Lz f) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (nonZeroAxialR Lz f) ≤ normL2Pipe Lz f := by
  have hm := (axialMeanR_memLp_and_norm_le hL hf).1
  have hnz : MemLp (nonZeroAxialR Lz f) 2 (pipeMeasure Lz) := hf.sub hm
  refine ⟨hnz, ?_⟩
  let p := hf.toLp f
  let q := hnz.toLp (nonZeroAxialR Lz f)
  have horth : inner ℝ (p - q) q = 0 := by
    refine mean_orthogonal hL f p q ?_
    filter_upwards [hf.coeFn_toLp, hnz.coeFn_toLp] with x h1 h2 using ⟨h1, h2⟩
  have hpyth : ‖p‖ ^ 2 = ‖p - q‖ ^ 2 + ‖q‖ ^ 2 := by
    have h1 : p = (p - q) + q := by abel
    conv_lhs => rw [h1]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hle : ‖q‖ ≤ ‖p‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg p)
    linarith [sq_nonneg ‖p - q‖]
  rwa [Lp.norm_toLp _ hnz, Lp.norm_toLp _ hf] at hle

lemma nonZeroAxialR_sub {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    nonZeroAxialR Lz (fun x => f x - g x) =ᵐ[pipeMeasure Lz]
      fun x => nonZeroAxialR Lz f x - nonZeroAxialR Lz g x := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hmp := pipe_preserving Lz
  have hfi := (hmp.integrable_comp (hf.integrable one_le_two).aestronglyMeasurable).mpr (hf.integrable one_le_two)
  have hgi := (hmp.integrable_comp (hg.integrable one_le_two).aestronglyMeasurable).mpr (hg.integrable one_le_two)
  have hae : ∀ᵐ p ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))),
      IntegrableOn (fun z => f (assemble (p.1, z))) (Ioo 0 Lz) ∧
      IntegrableOn (fun z => g (assemble (p.1, z))) (Ioo 0 Lz) := by
    have hboth := hfi.prod_right_ae.and hgi.prod_right_ae
    exact Measure.quasiMeasurePreserving_fst.ae hboth
  have hback : ∀ᵐ p ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))),
      nonZeroAxialR Lz (fun x => f x - g x) (assemble p) =
        nonZeroAxialR Lz f (assemble p) - nonZeroAxialR Lz g (assemble p) := by
    filter_upwards [hae] with p hp
    rcases p with ⟨xh, z0⟩
    have heq : axialMeanR Lz (fun x => f x - g x) (assemble (xh, z0)) =
        axialMeanR Lz f (assemble (xh, z0)) - axialMeanR Lz g (assemble (xh, z0)) := by
      unfold axialMeanR
      have hpt (z : ℝ) : mkSpace3 (assemble (xh, z0) 0) (assemble (xh, z0) 1) z = assemble (xh, z) := by
        simp only [assemble_point]; rfl
      simp_rw [hpt]
      rw [integral_sub hp.1 hp.2, smul_sub]
    dsimp only [nonZeroAxialR]
    rw [heq]; abel
  have hsym := hmp.symm.quasiMeasurePreserving.ae hback
  filter_upwards [hsym] with x hx
  simpa using hx

lemma real_vector_classical {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : ContinuousOn f closedPipe) (hd : DifferentiableOn ℝ f PipeOpen)
    (hg : ContinuousOn g closedPipe) {i : Fin 3}
    (he : ∀ x ∈ PipeOpen, partial3 i f x = g x) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    HasWeakDerivPipe Lz i f g := by
  have hmem (h : Space3 → Space3) (hc : ContinuousOn h closedPipe) : MemLp h 2 (pipeMeasure Lz) := by
    have hmeas : AEStronglyMeasurable h (pipeMeasure Lz) :=
      (hc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hc.norm.pow 2))
  refine ⟨hmem f hf, hmem g hg, fun φ hφ => ?_⟩
  obtain ⟨⟨hc, hper⟩, r, hr, hw⟩ := hφ
  apply ext_inner_left ℝ
  intro v
  have h1 : Integrable (fun x => partial3 i φ x • f x) (pipeMeasure Lz) := by
    have hmeas : AEStronglyMeasurable (fun x => partial3 i φ x • f x) (pipeMeasure Lz) :=
      (((test_partial_continuous hc i).continuousOn.smul hf).mono
        (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    refine (continuous_pipe_integrable (((test_partial_continuous hc i).continuousOn.smul hf).norm)).mono' hmeas ?_
    exact ae_of_all _ fun _ => le_rfl
  have h2 : Integrable (fun x => φ x • g x) (pipeMeasure Lz) := by
    have hmeas : AEStronglyMeasurable (fun x => φ x • g x) (pipeMeasure Lz) :=
      ((hc.continuous.continuousOn.smul hg).mono
        (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    refine (continuous_pipe_integrable ((hc.continuous.continuousOn.smul hg).norm)).mono' hmeas ?_
    exact ae_of_all _ fun _ => le_rfl
  rw [inner_neg_right]
  change inner ℝ v (∫ x, partial3 i φ x • f x ∂pipeMeasure Lz) = -inner ℝ v (∫ x, φ x • g x ∂pipeMeasure Lz)
  rw [← integral_inner h1 v, ← integral_inner h2 v]
  let fv : Space3 → ℝ := fun x => inner ℝ v (f x)
  let gv : Space3 → ℝ := fun x => inner ℝ v (g x)
  have hfv_c : ContinuousOn fv closedPipe := continuousOn_const.inner hf
  have hgv_c : ContinuousOn gv closedPipe := continuousOn_const.inner hg
  have hfv_d : DifferentiableOn ℝ fv PipeOpen := fun x hx =>
    (differentiableWithinAt_const v).inner ℝ (hd x hx)
  have hder (x : Space3) (hx : x ∈ PipeOpen) :
      partial3 i (fun y => φ y * fv y) x = partial3 i φ x * fv x + φ x * gv x := by
    have hφd : DifferentiableAt ℝ φ x := hc.differentiable (by simp) x
    have hfxd : DifferentiableAt ℝ f x := hd.differentiableAt (pipeOpen_isOpen.mem_nhds hx)
    have hfvxd : DifferentiableAt ℝ fv x := (differentiableAt_const v).inner ℝ hfxd
    have hpv : partial3 i fv x = gv x := by
      unfold partial3 fv gv
      rw [fderiv_inner_apply ℝ (differentiableAt_const v) hfxd, fderiv_const_apply,
        zero_apply, inner_zero_left, add_zero]
      exact congrArg (inner ℝ v) (he x hx)
    rw [← hpv]
    unfold partial3
    rw [show fderiv ℝ (fun y => φ y * fv y) x = _ from (hφd.hasFDerivAt.mul hfvxd.hasFDerivAt).fderiv]
    simp; ring
  have hae : ∀ᵐ x ∂pipeMeasure Lz, partial3 i (fun y => φ y * fv y) x = partial3 i φ x * fv x + φ x * gv x := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hder x hx.1
  have hi1 : Integrable (fun x => partial3 i φ x * fv x) (pipeMeasure Lz) :=
    continuous_pipe_integrable ((test_partial_continuous hc i).continuousOn.mul hfv_c)
  have hi2 : Integrable (fun x => φ x * gv x) (pipeMeasure Lz) :=
    continuous_pipe_integrable (hc.continuous.continuousOn.mul hgv_c)
  have hz := pipe_derivative_zero hL (f := fun x => φ x * fv x)
    (fun x hx => by
      have hrad : rad3 x = 1 := by rw [rad3, hx, Real.sqrt_one]
      simp only [hw x (hrad ▸ hr.le), zero_mul])
    (fun x hx => by simp only [hper x, fv, hp x hx])
    (hc.continuous.continuousOn.mul hfv_c)
    (fun x hx => ((hc.differentiable (by simp) x).mul (hfv_d.differentiableAt (pipeOpen_isOpen.mem_nhds hx))).differentiableWithinAt)
    i ((hi1.add hi2).congr (hae.mono fun _ h => h.symm))
  rw [integral_congr_ae hae, integral_add hi1 hi2] at hz
  have e1 : (∫ x, inner ℝ v (partial3 i φ x • f x) ∂pipeMeasure Lz) = ∫ x, partial3 i φ x * fv x ∂pipeMeasure Lz :=
    integral_congr_ae (ae_of_all _ fun x => by simp [fv, inner_smul_right])
  have e2 : (∫ x, inner ℝ v (φ x • g x) ∂pipeMeasure Lz) = ∫ x, φ x * gv x ∂pipeMeasure Lz :=
    integral_congr_ae (ae_of_all _ fun x => by simp [gv, inner_smul_right])
  rw [e1, e2]
  linarith only [hz]

private lemma realToComplex_continuous : Continuous realToComplex := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hsub : realToComplex y - realToComplex x = realToComplex (y - x) := by
    ext i; fin_cases i <;> simp [realToComplex, mkSpace3C]
  rwa [hsub, realToComplex_norm]

private lemma hasWeakDerivPipe_congr_ae {Lz : ℝ} {i : Fin 3} {u₁ u₂ g₁ g₂ : Space3 → Space3}
    (h : HasWeakDerivPipe Lz i u₁ g₁) (hu : u₁ =ᵐ[pipeMeasure Lz] u₂) (hg : g₁ =ᵐ[pipeMeasure Lz] g₂) :
    HasWeakDerivPipe Lz i u₂ g₂ := by
  refine ⟨h.1.ae_eq hu, h.2.1.ae_eq hg, fun φ hφ => ?_⟩
  calc (∫ x in PipeFund Lz, partial3 i φ x • u₂ x)
      = ∫ x in PipeFund Lz, partial3 i φ x • u₁ x :=
        integral_congr_ae (hu.symm.mono fun x hx => by dsimp only; rw [hx])
    _ = -∫ x in PipeFund Lz, φ x • g₁ x := h.2.2 φ hφ
    _ = -∫ x in PipeFund Lz, φ x • g₂ x :=
        congrArg Neg.neg (integral_congr_ae (hg.mono fun x hx => by dsimp only; rw [hx]))

private lemma test_smul_integrable {Lz : ℝ} {f : Space3 → ℝ} {u : Space3 → Space3}
    (hf : Continuous f) (hu : MemLp u 2 (pipeMeasure Lz)) :
    Integrable (fun x => f x • u x) (pipeMeasure Lz) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hbd : MemLp (fun x => ‖f x‖) 2 (pipeMeasure Lz) := (pipe_continuous_l2 hf Lz).norm
  refine (hbd.integrable_mul hu.norm).mono' (hf.aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by rw [norm_smul]; rfl

private lemma real_hasWeakDeriv_toComplex {Lz : ℝ} {i : Fin 3} {u g : Space3 → Space3}
    (h : HasWeakDerivPipe Lz i u g) :
    HasWeakDerivPipe Lz i (fun x => realToComplex (u x)) (fun x => realToComplex (g x)) := by
  have huC : MemLp (fun x => realToComplex (u x)) 2 (pipeMeasure Lz) :=
    h.1.mono (realToComplex_continuous.comp_aestronglyMeasurable h.1.aestronglyMeasurable)
      (ae_of_all _ fun x => (realToComplex_norm _).le)
  have hgC : MemLp (fun x => realToComplex (g x)) 2 (pipeMeasure Lz) :=
    h.2.1.mono (realToComplex_continuous.comp_aestronglyMeasurable h.2.1.aestronglyMeasurable)
      (ae_of_all _ fun x => (realToComplex_norm _).le)
  refine ⟨huC, hgC, fun φ hφ => ?_⟩
  have h1 : Integrable (fun x => partial3 i φ x • u x) (pipeMeasure Lz) :=
    test_smul_integrable (test_partial_continuous hφ.1.1 i) h.1
  have h2 : Integrable (fun x => φ x • g x) (pipeMeasure Lz) :=
    test_smul_integrable hφ.1.1.continuous h.2.1
  let L : Space3 →L[ℝ] Space3C :=
    LinearMap.mkContinuous
      { toFun := realToComplex
        map_add' := fun a b => by ext c; fin_cases c <;> simp [realToComplex, mkSpace3C]
        map_smul' := fun r a => by ext c; fin_cases c <;> simp [realToComplex, mkSpace3C] }
      1 (fun a => by change ‖realToComplex a‖ ≤ 1 * ‖a‖; rw [one_mul, realToComplex_norm])
  have hL_apply (v : Space3) : L v = realToComplex v := rfl
  have heq : L (∫ x, partial3 i φ x • u x ∂pipeMeasure Lz) = L (-∫ x, φ x • g x ∂pipeMeasure Lz) :=
    congrArg L (h.2.2 φ hφ)
  rw [map_neg, ← L.integral_comp_comm h1, ← L.integral_comp_comm h2] at heq
  simp_rw [map_smul, hL_apply] at heq
  exact heq

lemma real_weak_unique {Lz : ℝ} (hL : 0 < Lz) {i : Fin 3} {u g₁ g₂ : Space3 → Space3}
    (h₁ : HasWeakDerivPipe Lz i u g₁) (h₂ : HasWeakDerivPipe Lz i u g₂) :
    g₁ =ᵐ[pipeMeasure Lz] g₂ := by
  have hc := weak_unique hL (real_hasWeakDeriv_toComplex h₁) (real_hasWeakDeriv_toComplex h₂)
  filter_upwards [hc] with x hx
  ext c
  have hcx := congrArg (fun v : Space3C => v c) hx
  fin_cases c <;> simpa [realToComplex, mkSpace3C] using hcx

lemma real_weakDerivPipe_eq_ae {Lz : ℝ} (hL : 0 < Lz) {i : Fin 3} {u g : Space3 → Space3}
    (h : HasWeakDerivPipe Lz i u g) :
    weakDerivPipe Lz i u =ᵐ[pipeMeasure Lz] g := by
  have hex : ∃ g', HasWeakDerivPipe Lz i u g' := ⟨g, h⟩
  have hch : HasWeakDerivPipe Lz i u (weakDerivPipe Lz i u) := by
    unfold weakDerivPipe; rw [dif_pos hex]; exact Classical.choose_spec hex
  exact real_weak_unique hL hch h

/-- For ANY `u ∈ InH1Pipe Lz`, `weakDerivPipe Lz 2 (nonZeroAxialR Lz u) =ᵐ weakDerivPipe Lz 2 u`. -/
lemma hasWeakDerivPipe_nonZeroAxialR_two {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3}
    (hu : InH1Pipe Lz u) :
    HasWeakDerivPipe Lz 2 (nonZeroAxialR Lz u) (weakDerivPipe Lz 2 u) := by
  have hwd : HasWeakDerivPipe Lz 2 u (weakDerivPipe Lz 2 u) := by
    obtain ⟨g, hg⟩ := hu.2 2
    unfold weakDerivPipe; rw [dif_pos ⟨g, hg⟩]; exact Classical.choose_spec ⟨g, hg⟩
  have hnz := (nonZeroAxialR_memLp_and_norm_le hL hu.1).1
  have hm := (axialMeanR_memLp_and_norm_le hL hu.1).1
  refine ⟨hnz, hwd.2.1, fun φ hφ => ?_⟩
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hmp := pipe_preserving Lz
  have hmean_zero : (∫ x in PipeFund Lz, partial3 2 φ x • axialMeanR Lz u x) = 0 := by
    have hint : Integrable (fun x => partial3 2 φ x • axialMeanR Lz u x) (pipeMeasure Lz) :=
      test_smul_integrable (test_partial_continuous hφ.1.1 2) hm
    have hcomp := (hmp.integrable_comp hint.aestronglyMeasurable).mpr hint
    change (∫ x, partial3 2 φ x • axialMeanR Lz u x ∂pipeMeasure Lz) = 0
    rw [← hmp.integral_comp assemble.measurableEmbedding (fun x => partial3 2 φ x • axialMeanR Lz u x)]
    change (∫ p, ((fun x => partial3 2 φ x • axialMeanR Lz u x) ∘ assemble) p ∂_) = 0
    rw [integral_prod _ hcomp]
    apply integral_eq_zero_of_ae
    filter_upwards with xh
    change (∫ z in Ioo 0 Lz, ((fun x => partial3 2 φ x • axialMeanR Lz u x) ∘ assemble) (xh, z)) = 0
    let m0 : Space3 := axialMeanR Lz u (assemble (xh, 0))
    have hm_const (z : ℝ) : axialMeanR Lz u (assemble (xh, z)) = m0 := by
      unfold m0 axialMeanR; simp only [assemble_point]; rfl
    simp_rw [Function.comp_apply, hm_const]
    rw [integral_smul_const]
    have hφz : (∫ z in Ioo 0 Lz, partial3 2 φ (assemble (xh, z))) = 0 := by
      have he : (fun z : ℝ => assemble (xh, z)) = fun z => mkSpace3 (xh 0) (xh 1) 0 + z • basis3 2 := by
        funext z; ext c; fin_cases c <;> simp [assemble_point, mkSpace3, basis3]
      have hcont : Continuous (fun z => partial3 2 φ (assemble (xh, z))) :=
        (test_partial_continuous hφ.1.1 2).comp (by rw [he]; fun_prop)
      have hder : ∀ z ∈ uIcc (0 : ℝ) Lz, HasDerivAt (fun s => φ (assemble (xh, s)))
          (partial3 2 φ (assemble (xh, z))) z := fun z _ => by
        have hs : HasDerivAt (fun s => assemble (xh, s)) (basis3 2) z := by
          rw [he]; simpa using ((hasDerivAt_id z).smul_const (basis3 2)).const_add (mkSpace3 (xh 0) (xh 1) 0)
        exact (hφ.1.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z hs
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 Lz)]
      have hsh : assemble (xh, Lz) = shiftZ Lz (assemble (xh, 0)) := by
        ext c; fin_cases c <;> simp [assemble_point, shiftZ, mkSpace3]
      rw [hsh, hφ.1.2, sub_self]
    rw [hφz, zero_smul]
  have hint_u : Integrable (fun x => partial3 2 φ x • u x) (pipeMeasure Lz) :=
    test_smul_integrable (test_partial_continuous hφ.1.1 2) hu.1
  have hint_m : Integrable (fun x => partial3 2 φ x • axialMeanR Lz u x) (pipeMeasure Lz) :=
    test_smul_integrable (test_partial_continuous hφ.1.1 2) hm
  have heq : (fun x => partial3 2 φ x • nonZeroAxialR Lz u x) =
      fun x => partial3 2 φ x • u x - partial3 2 φ x • axialMeanR Lz u x := by
    funext x; simp [nonZeroAxialR, smul_sub]
  change (∫ x, partial3 2 φ x • nonZeroAxialR Lz u x ∂pipeMeasure Lz) = _
  rw [heq, integral_sub hint_u hint_m]
  change (∫ x in PipeFund Lz, partial3 2 φ x • u x) - (∫ x in PipeFund Lz, partial3 2 φ x • axialMeanR Lz u x) = _
  rw [hmean_zero, sub_zero]
  exact hwd.2.2 φ hφ

lemma hasWeakDerivPipe_smul {Lz : ℝ} (c : ℝ) {i : Fin 3} {u g : Space3 → Space3}
    (h : HasWeakDerivPipe Lz i u g) :
    HasWeakDerivPipe Lz i (fun x => c • u x) (fun x => c • g x) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c, fun φ hφ => ?_⟩
  have h1 : (fun x => partial3 i φ x • (c • u x)) = fun x => c • (partial3 i φ x • u x) := by
    funext x; rw [smul_comm]
  have h2 : (fun x => φ x • (c • g x)) = fun x => c • (φ x • g x) := by
    funext x; rw [smul_comm]
  rw [h1, h2, integral_smul, integral_smul, h.2.2 φ hφ, smul_neg]

lemma normGradL2Pipe_eq_classical {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    normGradL2Pipe Lz f ^ 2 = ∫ x, ∑ i : Fin 3, ‖partial3 i f x‖ ^ 2 ∂pipeMeasure Lz := by
  have hpart (i : Fin 3) : HasWeakDerivPipe Lz i f (partial3 i f) := by
    let g : Space3 → Space3 := fun x => fderivWithin ℝ f closedPipe x (basis3 i)
    have hg_c : ContinuousOn g closedPipe :=
      ((hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hge : ∀ x ∈ PipeOpen, partial3 i f x = g x := fun x hx => by
      unfold g partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hcl := real_vector_classical hL hf.continuousOn ((hf.mono open_sub_closed).differentiableOn (by simp))
      hg_c (fun x hx => hge x hx) hp
    have hae : g =ᵐ[pipeMeasure Lz] partial3 i f := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm
    refine ⟨hcl.1, hcl.2.1.ae_eq hae, fun φ hφ => ?_⟩
    rw [hcl.2.2 φ hφ]
    congr 1
    exact integral_congr_ae (hae.mono fun x hx => by simp [hx])
  have hsq : normGradL2Pipe Lz f ^ 2 = ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i f) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hsq]
  have hterm (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i f) ^ 2 = ∫ x, ‖partial3 i f x‖ ^ 2 ∂pipeMeasure Lz := by
    rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (hpart i)), normL2Pipe_sq_eq_integral (hpart i).2.1]
  simp_rw [hterm]
  rw [← integral_finset_sum Finset.univ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hpart i).2.1.aestronglyMeasurable).mp (hpart i).2.1]

/-! ## 2. Level 1 (`dir = none`) `KineticData` construction (both `LowInputs` and `HighInputs`) -/

/-- Continuity of `t ↦ normL2Pipe Lz (fluctuation Lz μ t (u t))` on `Icc 0 T`. -/
lemma fluctuation_normL2_continuousOn {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normL2Pipe Lz (fluctuation Lz μ t (u t))) (Icc 0 T) := by
  have heq (t : ℝ) : normL2Pipe Lz (fluctuation Lz μ t (u t)) =
      Real.exp (μ * t) * normL2Pipe Lz (nonZeroAxialR Lz (u t)) := by
    unfold fluctuation
    rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
  simp_rw [heq]
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
  rw [Metric.continuousOn_iff]
  intro t0 ht0 ε hε
  obtain ⟨δ, hδ, hcont⟩ := hs.2.2.2.1 t0 ht0.1 (ht0.2.trans_lt hT) ε hε
  refine ⟨δ, hδ, fun t ht hdt => ?_⟩
  have h1 : MemLp (u t) 2 (pipeMeasure Lz) := (hs.2.1 t ht.1 (ht.2.trans_lt hT)).1.1.1
  have h2 : MemLp (u t0) 2 (pipeMeasure Lz) := (hs.2.1 t0 ht0.1 (ht0.2.trans_lt hT)).1.1.1
  have hnz1 := (nonZeroAxialR_memLp_and_norm_le hL h1).1
  have hnz2 := (nonZeroAxialR_memLp_and_norm_le hL h2).1
  rw [Real.dist_eq]
  calc |normL2Pipe Lz (nonZeroAxialR Lz (u t)) - normL2Pipe Lz (nonZeroAxialR Lz (u t0))|
      ≤ normL2Pipe Lz (fun x => nonZeroAxialR Lz (u t) x - nonZeroAxialR Lz (u t0) x) :=
        normL2Pipe_sub_le hnz1 hnz2
    _ = normL2Pipe Lz (nonZeroAxialR Lz (fun x => u t x - u t0 x)) :=
        normL2Pipe_congr_ae (nonZeroAxialR_sub hL h1 h2).symm
    _ ≤ normL2Pipe Lz (fun x => u t x - u t0 x) :=
        (nonZeroAxialR_memLp_and_norm_le hL (h1.sub h2)).2
    _ ≤ normH1Pipe Lz (fun x => u t x - u t0 x) := normL2Pipe_le_normH1Pipe _
    _ < ε := hcont t ht.1 (ht.2.trans_lt hT) (by rwa [Real.dist_eq] at hdt)

/-- Pointwise domination of `normGradL2Pipe Lz (fluctuation Lz μ t (u t))` by `e^{μt} normH2Pipe Lz (u t)`. -/
lemma fluctuation_grad_le_H2 {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    normGradL2Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t) := by
  have hu_c : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hw_c : ContDiffOn ℝ ∞ (fluctuation Lz μ t (u t)) closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hup := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have hwp : ∀ x ∈ PipeOpen, fluctuation Lz μ t (u t) (shiftZ Lz x) = fluctuation Lz μ t (u t) x := fun x _ => by
    unfold fluctuation nonZeroAxialR; rw [hup x]; rfl
  have hle_i (i : Fin 3) : normL2Pipe Lz (partial3 i (fluctuation Lz μ t (u t))) ≤
      Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (u t)) := by
    have h1 : ∀ᵐ x ∂pipeMeasure Lz, partial3 i (fluctuation Lz μ t (u t)) x =
        fluctuation Lz μ t (partial3 i (u t)) x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact fluctuation_partial hL (hu_c.mono open_sub_closed) hup hx.1 i
    have h2 : HasWeakDerivPipe Lz i (u t) (partial3 i (u t)) := by
      let g : Space3 → Space3 := fun x => fderivWithin ℝ (u t) closedPipe x (basis3 i)
      have hg_c : ContinuousOn g closedPipe :=
        ((hu_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have hge : ∀ x ∈ PipeOpen, partial3 i (u t) x = g x := fun x hx => by
        unfold g partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl := real_vector_classical hL hu_c.continuousOn ((hu_c.mono open_sub_closed).differentiableOn (by simp))
        hg_c (fun x hx => hge x hx) (fun x _ => hup x)
      have hae : g =ᵐ[pipeMeasure Lz] partial3 i (u t) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm
      refine ⟨hcl.1, hcl.2.1.ae_eq hae, fun φ hφ => ?_⟩
      rw [hcl.2.2 φ hφ]; congr 1; exact integral_congr_ae (hae.mono fun x hx => by simp [hx])
    rw [normL2Pipe_congr_ae h1, show fluctuation Lz μ t (partial3 i (u t)) =
      fun x => Real.exp (μ * t) • nonZeroAxialR Lz (partial3 i (u t)) x from rfl,
      normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      ((nonZeroAxialR_memLp_and_norm_le hL h2.2.1).2.trans_eq
        (normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL h2).symm)) (Real.exp_pos _).le
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  rw [normGradL2Pipe_eq_classical hL hw_c hwp]
  have hsum_le : (∫ x, ∑ i : Fin 3, ‖partial3 i (fluctuation Lz μ t (u t)) x‖ ^ 2 ∂pipeMeasure Lz) ≤
      ∑ i : Fin 3, (Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (u t))) ^ 2 := by
    have hmem_p (i : Fin 3) : MemLp (partial3 i (fluctuation Lz μ t (u t))) 2 (pipeMeasure Lz) := by
      let g : Space3 → Space3 := fun x => fderivWithin ℝ (fluctuation Lz μ t (u t)) closedPipe x (basis3 i)
      have hg_c : ContinuousOn g closedPipe :=
        ((hw_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have hge : g =ᵐ[pipeMeasure Lz] partial3 i (fluctuation Lz μ t (u t)) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        unfold g partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
      have hmeas : AEStronglyMeasurable g (pipeMeasure Lz) :=
        (hg_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
      exact ((memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hg_c.norm.pow 2))).ae_eq hge
    rw [integral_finset_sum Finset.univ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hmem_p i).aestronglyMeasurable).mp (hmem_p i)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← normL2Pipe_sq_eq_integral (hmem_p i)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hle_i i) 2
  refine hsum_le.trans ?_
  have hfactor : (∑ i : Fin 3, (Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (u t))) ^ 2) =
      Real.exp (μ * t) ^ 2 * normGradL2Pipe Lz (u t) ^ 2 := by
    unfold normGradL2Pipe
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfactor, mul_pow]
  have hg_le : normGradL2Pipe Lz (u t) ≤ normH2Pipe Lz (u t) :=
    (normGradL2Pipe_le_normH1Pipe _).trans (normH1Pipe_le_normH2Pipe _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_le 2) (sq_nonneg _)

private lemma shiftZ_mem_open {Lz : ℝ} {x : Space3} (hx : x ∈ PipeOpen) :
    shiftZ Lz x ∈ PipeOpen := hx

private lemma nonZeroAxialR_weightedConvection (Lz μ t : ℝ) (u : Space3 → Space3) (x : Space3) :
    nonZeroAxialR Lz (weightedConvection μ t u) x = fluctuation Lz μ t (advect3R u u) x := by
  unfold nonZeroAxialR weightedConvection fluctuation axialMeanR
  rw [integral_smul, smul_comm, ← smul_sub]
  rfl

set_option maxHeartbeats 600000 in
/-- Level 1 (`dir = none`) `KineticData` constructed directly from `IsStrongPertNSSolOn`. -/
theorem build_kinetic_data_none {Lz ν μ T Tmax K C a B H : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hTm : T ∈ Ioo (0 : ℝ) Tmax)
    (hK : 1 ≤ K) (hC : 32 * K ^ 2 ≤ C)
    (D : ℝ) (hDK : D ≤ K)
    (ha_u0 : normL2Pipe Lz u₀ ≤ K * a) (ha_nn : 0 ≤ a)
    {F_sig : TimeL2 (PipeSlice Lz)} (hH_norm : ‖F_sig‖ ≤ H)
    (hH_slices : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ∀ᵐ x ∂pipeMeasure Lz, F_sig t x = nonZeroAxialR Lz (weightedConvection μ t (u t)) x) :
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let v_LinfL2 := sSup ((fun t => normL2Pipe Lz (w t)) '' Icc 0 T)
    let gradv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let v_L2 := timeL2 T (fun t => normL2Pipe Lz (w t))
    KineticData (kineticSlabLaw Lz μ T u P none) (some D) C ν μ a v_L2 B H
      (2 * (v_LinfL2 ^ 2 + ν * gradv_L2 ^ 2)) := by
  intro w v_LinfL2 gradv_L2 v_L2
  have hcont_v : ContinuousOn (fun t => normL2Pipe Lz (w t)) (Icc 0 T) :=
    fluctuation_normL2_continuousOn hL hs hTm.2
  have hv_memLp : MemLp (fun t => normL2Pipe Lz (w t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [measure_Ioo_lt_top]⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_v
    refine MemLp.of_bound ((hcont_v.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) (max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0)
  -- `normGradL2Pipe Lz (w t)` is `L²` on `Ioo 0 T`
  have hgrad_cont : ContinuousOn (fun t => normGradL2Pipe Lz (w t)) (Ioo 0 T) := by
    -- Wait: on `Ioo 0 T`, `w` is `ContDiffOn` on `closedTube Tmax`, so `t ↦ ∫ x, ∑ i, ‖partial3 i (w t) x‖^2` is continuous!
    have hw_c := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
    have hreg := hs.2.2.2.2.2.1
    have heq : ∀ t ∈ Ioo (0 : ℝ) T, normGradL2Pipe Lz (w t) =
        Real.sqrt (∫ x, ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) (fun p => w p.1 p.2) (t, x)‖ ^ 2 ∂pipeMeasure Lz) := by
      intro t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
      have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
        hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hwp : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
        unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
      have hsq := normGradL2Pipe_eq_classical hL hwt_c hwp
      have hnn : 0 ≤ normGradL2Pipe Lz (w t) := Real.sqrt_nonneg _
      rw [← Real.sqrt_sq hnn, hsq]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩, ← axis_slice (hw_c.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨htm, hx.1⟩ i]
      rfl
    refine ContinuousOn.congr ?_ heq
    apply ContinuousOn.sqrt
    rw [continuousOn_iff_continuous_domRestrict]
    -- Use `continuous_parametric_integral_of_continuous`? No, pipeMeasure is finite, use dominated convergence!
    rw [continuous_iff_seqContinuous]
    intro tn t0 hlim
    have h0_mem : t0.1 ∈ Ioo (0 : ℝ) T := t0.2
    obtain ⟨a1, b1, ha1, hb1, ha1_lt, hb1_lt⟩ : ∃ a1 b1 : ℝ, 0 < a1 ∧ b1 < T ∧ a1 < t0.1 ∧ t0.1 < b1 :=
      ⟨t0.1 / 2, (t0.1 + T) / 2, half_pos h0_mem.1, by linarith [h0_mem.2], by linarith [h0_mem.1], by linarith [h0_mem.2]⟩
    have hsub : Icc a1 b1 ×ˢ closedPipe ⊆ closedTube Tmax :=
      Set.prod_mono (fun s hs' => ⟨ha1.trans_le hs'.1, hs'.2.trans_lt (hb1.trans hTm.2)⟩) Set.Subset.rfl
    let Fg : ℝ × Space3 → ℝ := fun p => ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) (fun q => w q.1 q.2) p‖ ^ 2
    have hFg_c : ContinuousOn Fg (Icc a1 b1 ×ˢ closedPipe) :=
      continuousOn_finsetSum _ fun i _ => ((alongWithin_smooth hw_c (axisDir i)).continuousOn.mono hsub).norm.pow 2
    obtain ⟨M, hM⟩ := (slabBox_compact a1 b1 Lz).exists_bound_of_continuousOn
      (hFg_c.mono (Set.prod_mono Set.Subset.rfl Set.inter_subset_left))
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hlim_val : Tendsto (fun n => (tn n).1) atTop (𝓝 t0.1) := continuous_subtype_val.continuousAt.tendsto.comp hlim
    have hev : ∀ᶠ n in atTop, (tn n).1 ∈ Icc a1 b1 :=
      (hlim_val.eventually (Ioo_mem_nhds ha1_lt hb1_lt)).mono fun _ h => Ioo_subset_Icc_self h
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hev] with n hn
      have hsc : ContinuousOn (fun x => Fg ((tn n).1, x)) closedPipe :=
        hFg_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hn, hx⟩)
      exact (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [hev] with n hn
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM ((tn n).1, x) ⟨hn, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hcont_t : ContinuousOn (fun s => Fg (s, x)) (Icc a1 b1) :=
        hFg_c.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs' => ⟨hs', open_sub_closed hx.1⟩)
      have hcat : ContinuousAt (fun s => Fg (s, x)) t0.1 :=
        hcont_t.continuousAt (Icc_mem_nhds ha1_lt hb1_lt)
      exact hcat.tendsto.comp hlim_val
  have hgrad_sq_int : IntegrableOn (fun t => normGradL2Pipe Lz (w t) ^ 2) (Ioo 0 T) := by
    have hH2_int : IntegrableOn (fun t => Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2) (Ioo 0 T) :=
      (hs.2.2.2.2.1 T hTm.1 hTm.2).const_mul _
    refine hH2_int.mono' ((hgrad_cont.pow 2).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have h1 := fluctuation_grad_le_H2 (μ := μ) hL hs htm
    have hexp : Real.exp (μ * t) ^ 2 ≤ Real.exp (2 * μ * T) := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith [ht.2, hμ]
    calc normGradL2Pipe Lz (w t) ^ 2
        ≤ (Real.exp (μ * t) * normH2Pipe Lz (u t)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      _ = Real.exp (μ * t) ^ 2 * normH2Pipe Lz (u t) ^ 2 := mul_pow _ _ _
      _ ≤ Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have hgrad_memLp : MemLp (fun t => normGradL2Pipe Lz (w t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (memLp_two_iff_integrable_sq_norm (hgrad_cont.aestronglyMeasurable measurableSet_Ioo)).mpr ?_
    exact hgrad_sq_int.congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
  -- Helper: any slab on `[b, c] ⊆ (0, T]` satisfies the `v`, `h`, `G` bounds!
  have hslab_bounds (b c : ℝ) (hb : 0 < b) (hbc : b ≤ c) (hcT : c ≤ T) :
      ∃ s : KineticSlab ν μ,
        kineticSlabLaw Lz μ T u P none s.initial s.final s.v s.dt s.lap s.adv s.lift s.gradP s.h s.G ∧
        s.initial = normL2Pipe Lz (w b) ∧
        s.final = normL2Pipe Lz (w c) ∧
        ‖s.v‖ ≤ v_L2 ∧ ‖s.h‖ ≤ H ∧
        ‖s.G‖ ^ 2 = ∫ t in Ioo b c, normGradL2Pipe Lz (w t) ^ 2 := by
    obtain ⟨s, hlaw, hi, hf, hv_sq, hG_sq, hh_sq, _⟩ :=
      build_kinetic_slab (ν := ν) (μ := μ) hL hs hb hbc hcT hTm.2 none (Or.inl rfl)
    refine ⟨s, hlaw, hi, hf, ?_, ?_, ?_⟩
    · apply le_of_sq_le_sq _ ENNReal.toReal_nonneg
      rw [hv_sq]
      refine (integral_congr_ae ?_).le.trans (integral_Ioo_le_timeL2_sq hb.le hcT hv_memLp)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hTm.2)⟩
      have hmem : MemLp (w t) 2 (pipeMeasure Lz) := by
        unfold w fluctuation
        exact ((nonZeroAxialR_memLp_and_norm_le hL (hs.2.1 t htm.1.le htm.2).1.1.1).1).const_smul (Real.exp (μ * t))
      exact (normL2Pipe_sq_eq_integral hmem).symm
    · apply le_of_sq_le_sq _ ((norm_nonneg F_sig).trans hH_norm)
      have hF_sq : ‖F_sig‖ ^ 2 = ∫ t : ℝ, ‖F_sig t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (x := F_sig), L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
      have hF_int : Integrable (fun t : ℝ => ‖F_sig t‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F_sig)).mp (Lp.memLp F_sig)
      rw [hh_sq]
      dsimp only [testedWithin]
      have hcongr : (∫ t in Ioo b c, ∫ x, ‖forcingWithin Lz μ Tmax u (t, x)‖ ^ 2 ∂pipeMeasure Lz) =
          ∫ t in Ioo b c, ‖F_sig t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hH_slices] with t ht hFt
        have ht0T : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans ht.1, ht.2.trans_le hcT⟩
        have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht0T.1, ht0T.2.trans hTm.2⟩
        rw [← real_inner_self_eq_norm_sq (x := F_sig t), L2.inner_def]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (fund_measurable Lz), hFt ht0T] with x hx hFx
        rw [real_inner_self_eq_norm_sq, hFx, nonZeroAxialR_weightedConvection,
          forcingWithin_eq hs.2.2.2.2.2.2.1.1 (p := (t, x)) ⟨htm, hx.1⟩, norm_neg]
      rw [hcongr]
      exact (setIntegral_le_integral hF_int (ae_of_all _ fun _ => sq_nonneg _)).trans
        (hF_sq.symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) hH_norm 2))
    · rw [hG_sq]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hTm.2)⟩
      have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
        (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
          (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hwp : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
        unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
      exact (normGradL2Pipe_eq_classical hL hwt_c hwp).symm
  -- Attained maximum `t_* ∈ Icc 0 T` of `normL2Pipe Lz (w t)`
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hTm.1.le⟩
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_v
  have hv_sup_eq : v_LinfL2 = normL2Pipe Lz (w t_star) :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨_, ⟨t_star, ht_star_mem, rfl⟩⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact ht_star_max ht)
      (fun y hy => ⟨normL2Pipe Lz (w t_star), ⟨t_star, ht_star_mem, rfl⟩, hy⟩)
  -- Initial value bound at `t = 0`: `normL2Pipe Lz (w 0) ^ 2 ≤ K ^ 2 * a ^ 2`
  have hw0_le : normL2Pipe Lz (w 0) ≤ K * a := by
    have hu0_eq : u 0 =ᵐ[pipeMeasure Lz] u₀ := hs.2.2.1
    have hu0_mem : MemLp (u 0) 2 (pipeMeasure Lz) := (hs.2.1 0 le_rfl (hTm.1.trans hTm.2)).1.1.1
    have hw0_eq : normL2Pipe Lz (w 0) = normL2Pipe Lz (nonZeroAxialR Lz (u 0)) := by
      unfold w fluctuation; simp_rw [mul_zero, Real.exp_zero, one_smul]
    rw [hw0_eq]
    exact ((nonZeroAxialR_memLp_and_norm_le hL hu0_mem).2.trans_eq (normL2Pipe_congr_ae hu0_eq)).trans ha_u0
  have hw0_sq_le : normL2Pipe Lz (w 0) ^ 2 ≤ K ^ 2 * a ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hw0_le 2
  -- Build sequence `s : ℕ → KineticSlab ν μ`
  let b_s : ℕ → ℝ := fun j => if t_star = 0 then T / ((j : ℝ) + 2) else t_star / ((j : ℝ) + 2)
  let c_s : ℕ → ℝ := fun j => if t_star = 0 then T / ((j : ℝ) + 2) else t_star
  have hb_s_pos (j : ℕ) : 0 < b_s j := by
    dsimp only [b_s]; split_ifs with h0
    · exact div_pos hTm.1 (by positivity)
    · exact div_pos (lt_of_le_of_ne ht_star_mem.1 (Ne.symm h0)) (by positivity)
  have hbc_s (j : ℕ) : b_s j ≤ c_s j := by
    dsimp only [b_s, c_s]; split_ifs with h0
    · exact le_rfl
    · exact div_le_self ht_star_mem.1 (by linarith)
  have hc_s_le (j : ℕ) : c_s j ≤ T := by
    dsimp only [c_s]; split_ifs with h0
    · exact div_le_self hTm.1.le (by linarith)
    · exact ht_star_mem.2
  have hbs_tend : Tendsto b_s atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    dsimp only [b_s]; split_ifs with h0
    · simpa [div_eq_mul_inv] using hinv.const_mul T
    · simpa [div_eq_mul_inv] using hinv.const_mul t_star
  choose s hs_law hs_i hs_f hs_v hs_h _ using fun j => hslab_bounds (b_s j) (c_s j) (hb_s_pos j) (hbc_s j) (hc_s_le j)
  -- Build sequence `t : ℕ → KineticSlab ν μ`
  let b_t : ℕ → ℝ := fun j => T / ((j : ℝ) + 2)
  have hb_t_pos (j : ℕ) : 0 < b_t j := div_pos hTm.1 (by positivity)
  have hb_t_le (j : ℕ) : b_t j ≤ T := div_le_self hTm.1.le (by linarith)
  have hbt_tend : Tendsto b_t atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b_t, div_eq_mul_inv] using hinv.const_mul T
  choose t ht_law ht_i _ ht_v ht_h ht_G using fun j => hslab_bounds (b_t j) T (hb_t_pos j) (hb_t_le j) le_rfl
  -- Limits at `t = 0` and `t = t_*` / `T`
  have hlim_zero {seq : ℕ → ℝ} (hpos : ∀ j, 0 < seq j) (hle : ∀ j, seq j ≤ T)
      (htend : Tendsto seq atTop (𝓝 0)) :
      Tendsto (fun j => normL2Pipe Lz (w (seq j)) ^ 2) atTop (𝓝 (normL2Pipe Lz (w 0) ^ 2)) := by
    have h1 : Tendsto seq atTop (𝓝[Icc 0 T] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall fun j => ⟨(hpos j).le, hle j⟩)
    exact ((hcont_v 0 ⟨le_rfl, hTm.1.le⟩).tendsto.comp h1).pow 2
  refine ⟨K, s, t, v_LinfL2 ^ 2, gradv_L2 ^ 2, hK, hC, fun _ hD => Option.some.inj hD ▸ hDK, ?_, ?_, le_rfl, ?_⟩
  · -- `(s j).final ^ 2 → v_LinfL2 ^ 2`
    simp_rw [hs_f, hv_sup_eq]
    dsimp only [c_s]
    split_ifs with h0
    · rw [h0]
      exact hlim_zero hb_t_pos hb_t_le hbt_tend
    · exact tendsto_const_nhds
  · -- `‖(t j).G‖ ^ 2 → gradv_L2 ^ 2`
    simp_rw [ht_G]
    rw [timeL2_sq_eq_integral hgrad_memLp]
    exact tendsto_setIntegral_Ioo_left hTm.1 hgrad_sq_int hb_t_pos hb_t_le hbt_tend
  · -- Both sequences `s` and `t`
    intro seq hseq
    rcases hseq with rfl | rfl
    · refine ⟨normL2Pipe Lz (w 0) ^ 2, hw0_sq_le, ?_, fun j => ⟨hs_law j, hs_v j, hs_h j, by simp⟩⟩
      simp_rw [hs_i]
      exact hlim_zero hb_s_pos (fun j => (hbc_s j).trans (hc_s_le j)) hbs_tend
    · refine ⟨normL2Pipe Lz (w 0) ^ 2, hw0_sq_le, ?_, fun j => ⟨ht_law j, ht_v j, ht_h j, by simp⟩⟩
      simp_rw [ht_i]
      exact hlim_zero hb_t_pos hb_t_le hbt_tend

/-! ## 3. Level 3 (`dir = some Zdirection`, `∂_z`) `KineticData` construction (`HighInputs`) -/

lemma axial_fluctuation_normL2_continuousOn {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (fluctuation Lz μ t (u t)))) (Icc 0 T) := by
  have heq : ∀ t ∈ Icc (0 : ℝ) T,
      normL2Pipe Lz (weakDerivPipe Lz 2 (fluctuation Lz μ t (u t))) =
        Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz 2 (u t)) := fun t ht => by
    have hu1 : InH1Pipe Lz (u t) := (hs.2.1 t ht.1 (ht.2.trans_lt hT)).1.1
    have hwd := hasWeakDerivPipe_smul (Real.exp (μ * t)) (hasWeakDerivPipe_nonZeroAxialR_two hL hu1)
    unfold fluctuation
    rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwd), normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
  refine ContinuousOn.congr ?_ heq
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
  rw [Metric.continuousOn_iff]
  intro t0 ht0 ε hε
  obtain ⟨δ, hδ, hcont⟩ := hH2_cont t0 ht0.1 (ht0.2.trans_lt hT) ε hε
  refine ⟨δ, hδ, fun t ht hdt => ?_⟩
  have hu1_t : InH1Pipe Lz (u t) := (hs.2.1 t ht.1 (ht.2.trans_lt hT)).1.1
  have hu1_0 : InH1Pipe Lz (u t0) := (hs.2.1 t0 ht0.1 (ht0.2.trans_lt hT)).1.1
  have hwd_t : HasWeakDerivPipe Lz 2 (u t) (weakDerivPipe Lz 2 (u t)) := by
    obtain ⟨g, hg⟩ := hu1_t.2 2; unfold weakDerivPipe; rw [dif_pos ⟨g, hg⟩]; exact Classical.choose_spec ⟨g, hg⟩
  have hwd_0 : HasWeakDerivPipe Lz 2 (u t0) (weakDerivPipe Lz 2 (u t0)) := by
    obtain ⟨g, hg⟩ := hu1_0.2 2; unfold weakDerivPipe; rw [dif_pos ⟨g, hg⟩]; exact Classical.choose_spec ⟨g, hg⟩
  have hwd_sub : HasWeakDerivPipe Lz 2 (fun x => u t x - u t0 x)
      (fun x => weakDerivPipe Lz 2 (u t) x - weakDerivPipe Lz 2 (u t0) x) := by
    refine ⟨hwd_t.1.sub hwd_0.1, hwd_t.2.1.sub hwd_0.2.1, fun φ hφ => ?_⟩
    have hi_u (f : Space3 → Space3) (hf : MemLp f 2 (pipeMeasure Lz)) :
        Integrable (fun x => partial3 2 φ x • f x) (pipeMeasure Lz) :=
      test_smul_integrable (test_partial_continuous hφ.1.1 2) hf
    have hi_g (f : Space3 → Space3) (hf : MemLp f 2 (pipeMeasure Lz)) :
        Integrable (fun x => φ x • f x) (pipeMeasure Lz) :=
      test_smul_integrable hφ.1.1.continuous hf
    have e1 : (fun x => partial3 2 φ x • (u t x - u t0 x)) =
        fun x => partial3 2 φ x • u t x - partial3 2 φ x • u t0 x := funext fun _ => smul_sub _ _ _
    have e2 : (fun x => φ x • (weakDerivPipe Lz 2 (u t) x - weakDerivPipe Lz 2 (u t0) x)) =
        fun x => φ x • weakDerivPipe Lz 2 (u t) x - φ x • weakDerivPipe Lz 2 (u t0) x := funext fun _ => smul_sub _ _ _
    change (∫ x, partial3 2 φ x • (u t x - u t0 x) ∂pipeMeasure Lz) =
      -∫ x, φ x • (weakDerivPipe Lz 2 (u t) x - weakDerivPipe Lz 2 (u t0) x) ∂pipeMeasure Lz
    rw [e1, e2, integral_sub (hi_u _ hwd_t.1) (hi_u _ hwd_0.1), integral_sub (hi_g _ hwd_t.2.1) (hi_g _ hwd_0.2.1)]
    change (∫ x in PipeFund Lz, partial3 2 φ x • u t x) - (∫ x in PipeFund Lz, partial3 2 φ x • u t0 x) =
      -((∫ x in PipeFund Lz, φ x • weakDerivPipe Lz 2 (u t) x) - (∫ x in PipeFund Lz, φ x • weakDerivPipe Lz 2 (u t0) x))
    rw [hwd_t.2.2 φ hφ, hwd_0.2.2 φ hφ]
    abel
  rw [Real.dist_eq]
  calc |normL2Pipe Lz (weakDerivPipe Lz 2 (u t)) - normL2Pipe Lz (weakDerivPipe Lz 2 (u t0))|
      ≤ normL2Pipe Lz (fun x => weakDerivPipe Lz 2 (u t) x - weakDerivPipe Lz 2 (u t0) x) :=
        normL2Pipe_sub_le hwd_t.2.1 hwd_0.2.1
    _ = normL2Pipe Lz (weakDerivPipe Lz 2 (fun x => u t x - u t0 x)) :=
        normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwd_sub).symm
    _ ≤ normGradL2Pipe Lz (fun x => u t x - u t0 x) :=
        Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i _) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))
    _ ≤ normH2Pipe Lz (fun x => u t x - u t0 x) :=
        (normGradL2Pipe_le_normH1Pipe _).trans (normH1Pipe_le_normH2Pipe _)
    _ < ε := hcont t ht.1 (ht.2.trans_lt hT) (by rwa [Real.dist_eq] at hdt)

/-- Pointwise domination of `normGradL2Pipe Lz (weakDerivPipe Lz 2 (fluctuation Lz μ t (u t)))` by `e^{μt} normH2Pipe Lz (u t)`. -/
lemma axial_fluctuation_grad_le_H2 {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    normGradL2Pipe Lz (weakDerivPipe Lz 2 (fluctuation Lz μ t (u t))) ≤
      Real.exp (μ * t) * normH2Pipe Lz (u t) := by
  have hu_c : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hw_c : ContDiffOn ℝ ∞ (fluctuation Lz μ t (u t)) closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hup := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have hwp : ∀ x ∈ PipeOpen, fluctuation Lz μ t (u t) (shiftZ Lz x) = fluctuation Lz μ t (u t) x := fun x _ => by
    unfold fluctuation nonZeroAxialR; rw [hup x]; rfl
  let dzw : Space3 → Space3 := fun x => fderivWithin ℝ (fluctuation Lz μ t (u t)) closedPipe x (basis3 2)
  have hdzw_c : ContDiffOn ℝ ∞ dzw closedPipe :=
    (hw_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hdzw_eq : ∀ x ∈ PipeOpen, dzw x = partial3 2 (fluctuation Lz μ t (u t)) x := fun x hx => by
    unfold dzw partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hdzw_ae : weakDerivPipe Lz 2 (fluctuation Lz μ t (u t)) =ᵐ[pipeMeasure Lz] dzw := by
    have hcl := real_vector_classical hL hw_c.continuousOn ((hw_c.mono open_sub_closed).differentiableOn (by simp))
      hdzw_c.continuousOn (fun x hx => (hdzw_eq x hx).symm) hwp
    exact real_weakDerivPipe_eq_ae hL hcl
  have hdzw_per : ∀ x ∈ PipeOpen, dzw (shiftZ Lz x) = dzw x := fun x hx => by
    rw [hdzw_eq (shiftZ Lz x) (shiftZ_mem_open hx), hdzw_eq x hx]
    have hl : (fun y => fluctuation Lz μ t (u t) (y + mkSpace3 0 0 Lz)) =ᶠ[𝓝 x] fluctuation Lz μ t (u t) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh]; exact hwp y hy
    have hf := hl.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at hf
    have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    rw [hsh] at hf
    exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 2)) hf
  -- `normGradL2Pipe` is invariant under a.e. equality
  have hgrad_congr : normGradL2Pipe Lz (weakDerivPipe Lz 2 (fluctuation Lz μ t (u t))) = normGradL2Pipe Lz dzw := by
    unfold normGradL2Pipe
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcl_i : HasWeakDerivPipe Lz i dzw (partial3 i dzw) := by
      let gi : Space3 → Space3 := fun x => fderivWithin ℝ dzw closedPipe x (basis3 i)
      have hgi_c : ContinuousOn gi closedPipe :=
        ((hdzw_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have hge : ∀ x ∈ PipeOpen, partial3 i dzw x = gi x := fun x hx => by
        unfold gi partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl := real_vector_classical hL hdzw_c.continuousOn ((hdzw_c.mono open_sub_closed).differentiableOn (by simp))
        hgi_c (fun x hx => hge x hx) hdzw_per
      have hae : gi =ᵐ[pipeMeasure Lz] partial3 i dzw := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm
      refine ⟨hcl.1, hcl.2.1.ae_eq hae, fun φ hφ => ?_⟩
      rw [hcl.2.2 φ hφ]; congr 1; exact integral_congr_ae (hae.mono fun x hx => by simp [hx])
    have hcl_i' : HasWeakDerivPipe Lz i (weakDerivPipe Lz 2 (fluctuation Lz μ t (u t))) (partial3 i dzw) := by
      refine ⟨hcl_i.1.ae_eq hdzw_ae.symm, hcl_i.2.1, fun φ hφ => ?_⟩
      rw [← hcl_i.2.2 φ hφ]
      exact integral_congr_ae (hdzw_ae.mono fun x hx => by simp [hx])
    rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_i'),
      normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_i)]
  rw [hgrad_congr]
  -- Compare each `partial3 i dzw` to `Real.exp (μ * t) • partial3 i (partial3 2 (u t))`
  let dzu : Space3 → Space3 := fun x => fderivWithin ℝ (u t) closedPipe x (basis3 2)
  have hdzu_c : ContDiffOn ℝ ∞ dzu closedPipe :=
    (hu_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hdzu_eq : ∀ x ∈ PipeOpen, dzu x = partial3 2 (u t) x := fun x hx => by
    unfold dzu partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hdzu_ae : weakDerivPipe Lz 2 (u t) =ᵐ[pipeMeasure Lz] dzu := by
    have hcl := real_vector_classical hL hu_c.continuousOn ((hu_c.mono open_sub_closed).differentiableOn (by simp))
      hdzu_c.continuousOn (fun x hx => (hdzu_eq x hx).symm) (fun x _ => hup x)
    exact real_weakDerivPipe_eq_ae hL hcl
  have hdzu_per : ∀ x ∈ PipeOpen, dzu (shiftZ Lz x) = dzu x := fun x hx => by
    rw [hdzu_eq (shiftZ Lz x) (shiftZ_mem_open hx), hdzu_eq x hx]
    exact partial3_periodic hup 2 x
  have hdz_eq_open : ∀ x ∈ PipeOpen, dzw x = Real.exp (μ * t) • dzu x := fun x hx => by
    rw [hdzw_eq x hx, hdzu_eq x hx, fluctuation_partial hL (hu_c.mono open_sub_closed) hup hx 2]
    unfold fluctuation nonZeroAxialR
    have hmean0 : axialMeanR Lz (partial3 2 (u t)) x = 0 := by
      unfold axialMeanR
      suffices h : (∫ z in Ioo 0 Lz, partial3 2 (u t) (mkSpace3 (x 0) (x 1) z)) = 0 by rw [h, smul_zero]
      have he : (fun z : ℝ => mkSpace3 (x 0) (x 1) z) = fun z => mkSpace3 (x 0) (x 1) 0 + z • basis3 2 := by
        funext z; ext c; fin_cases c <;> simp [mkSpace3, basis3]
      have hcont : Continuous (fun z => partial3 2 (u t) (mkSpace3 (x 0) (x 1) z)) :=
        (partial3_smooth (hu_c.mono open_sub_closed) 2).continuousOn.comp_continuous
          (by change Continuous (fun z => mkSpace3 (x 0) (x 1) z); rw [he]; fun_prop) (fun _ => hx)
      have hder : ∀ z ∈ uIcc (0 : ℝ) Lz, HasDerivAt (fun s => u t (mkSpace3 (x 0) (x 1) s))
          (partial3 2 (u t) (mkSpace3 (x 0) (x 1) z)) z := fun z _ => by
        have hs : HasDerivAt (fun s => mkSpace3 (x 0) (x 1) s) (basis3 2) z := by
          rw [he]; simpa using ((hasDerivAt_id z).smul_const (basis3 2)).const_add (mkSpace3 (x 0) (x 1) 0)
        have hxz : mkSpace3 (x 0) (x 1) z ∈ PipeOpen := hx
        exact (((hu_c.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hxz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z hs
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 Lz)]
      have hsh : mkSpace3 (x 0) (x 1) Lz = shiftZ Lz (mkSpace3 (x 0) (x 1) 0) := by
        ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh, hup, sub_self]
    rw [hmean0, sub_zero]
  have hle_i (i : Fin 3) : normL2Pipe Lz (partial3 i dzw) ≤
      Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz 2 (u t))) := by
    have h1 : ∀ᵐ x ∂pipeMeasure Lz, partial3 i dzw x = Real.exp (μ * t) • partial3 i dzu x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hev : dzw =ᶠ[𝓝 x] fun y => Real.exp (μ * t) • dzu y := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using hdz_eq_open y hy
      unfold partial3
      rw [hev.fderiv_eq (𝕜 := ℝ)]
      have hd := ((hdzu_c.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
      change (fderiv ℝ (Real.exp (μ * t) • dzu) x) (basis3 i) = _
      rw [fderiv_const_smul hd]
      rfl
    have hcl_u : HasWeakDerivPipe Lz i (weakDerivPipe Lz 2 (u t)) (partial3 i dzu) := by
      let gi : Space3 → Space3 := fun x => fderivWithin ℝ dzu closedPipe x (basis3 i)
      have hgi_c : ContinuousOn gi closedPipe :=
        ((hdzu_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      have hge : ∀ x ∈ PipeOpen, partial3 i dzu x = gi x := fun x hx => by
        unfold gi partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl := real_vector_classical hL hdzu_c.continuousOn ((hdzu_c.mono open_sub_closed).differentiableOn (by simp))
        hgi_c (fun x hx => hge x hx) hdzu_per
      have hae : gi =ᵐ[pipeMeasure Lz] partial3 i dzu := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hge x hx.1).symm
      exact hasWeakDerivPipe_congr_ae hcl hdzu_ae.symm hae
    rw [normL2Pipe_congr_ae h1, normL2Pipe_smul, abs_of_pos (Real.exp_pos _),
      normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_u).symm]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  rw [normGradL2Pipe_eq_classical hL hdzw_c hdzw_per]
  have hmem_p (i : Fin 3) : MemLp (partial3 i dzw) 2 (pipeMeasure Lz) := by
    let gi : Space3 → Space3 := fun x => fderivWithin ℝ dzw closedPipe x (basis3 i)
    have hgi_c : ContinuousOn gi closedPipe :=
      ((hdzw_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hge : gi =ᵐ[pipeMeasure Lz] partial3 i dzw := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      unfold gi partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx.1) open_sub_closed)]
    have hmeas : AEStronglyMeasurable gi (pipeMeasure Lz) :=
      (hgi_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    exact ((memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hgi_c.norm.pow 2))).ae_eq hge
  rw [integral_finset_sum Finset.univ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hmem_p i).aestronglyMeasurable).mp (hmem_p i)]
  have hsum_le : (∑ i : Fin 3, ∫ x, ‖partial3 i dzw x‖ ^ 2 ∂pipeMeasure Lz) ≤
      Real.exp (μ * t) ^ 2 * normHessL2Pipe Lz (u t) ^ 2 := by
    have h1 : (∑ i : Fin 3, ∫ x, ‖partial3 i dzw x‖ ^ 2 ∂pipeMeasure Lz) ≤
        ∑ i : Fin 3, (Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz 2 (u t)))) ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [← normL2Pipe_sq_eq_integral (hmem_p i)]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hle_i i) 2
    refine h1.trans ?_
    unfold normHessL2Pipe
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    have h2 : (∑ i : Fin 3, (Real.exp (μ * t) * normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz 2 (u t)))) ^ 2) =
        ∑ i : Fin 3, Real.exp (μ * t) ^ 2 * normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz 2 (u t))) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => mul_pow _ _ _
    rw [h2]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.single_le_sum (f := fun j => Real.exp (μ * t) ^ 2 * normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (u t))) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ 2)
  refine hsum_le.trans ?_
  rw [mul_pow]
  have hhess_le : normHessL2Pipe Lz (u t) ^ 2 ≤ normH2Pipe Lz (u t) ^ 2 := by
    rw [normH2Pipe, Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left hhess_le (sq_nonneg _)

set_option maxHeartbeats 600000 in
/-- Level 3 (`dir = some Zdirection`, `∂_z`) `KineticData` constructed directly from
`IsStrongPertNSSolOn` + `LocalTheory` `H²` continuity + `jetSlices`. -/
theorem build_kinetic_data_axial {Lz ν μ T Tmax C B : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hTm : T ∈ Ioo (0 : ℝ) Tmax) (hC : 32 ≤ C)
    {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (PipeSlice Lz)}
    (hjets : jetSlices Lz T (forcingField Lz μ u) F dF) :
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let dzv_LinfL2 := sSup ((fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (w t))) '' Icc 0 T)
    let grad_dzv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)))
    KineticData (kineticSlabLaw Lz μ T u P (some Zdirection)) (some 1) C ν μ (normH3Pipe Lz u₀)
      gradv_L2L2 B ‖F‖ (dzv_LinfL2 ^ 2 + ν * grad_dzv_L2 ^ 2) := by
  intro w gradv_L2L2 dzv_LinfL2 grad_dzv_L2
  have hw_c := fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hreg := hs.2.2.2.2.2.1
  have hcont_dz : ContinuousOn (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (w t))) (Icc 0 T) :=
    axial_fluctuation_normL2_continuousOn hL hs hH2_cont hTm.2
  -- Helper: `tested (some Zdirection) w (t, ·) =ᵐ weakDerivPipe Lz 2 (w t)` for ALL `t ∈ Ioo 0 Tmax`
  have hdz_ae (t : ℝ) (htm : t ∈ Ioo (0 : ℝ) Tmax) :
      (fun x => tested (some Zdirection) (fun p => w p.1 p.2) (t, x)) =ᵐ[pipeMeasure Lz]
        weakDerivPipe Lz 2 (w t) := by
    have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
      hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
    have hwp : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
      unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
    let dzw : Space3 → Space3 := fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)
    have hdzw_c : ContinuousOn dzw closedPipe :=
      ((hwt_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hdzw_eq : ∀ x ∈ PipeOpen, partial3 2 (w t) x = dzw x := fun x hx => by
      unfold dzw partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hcl := real_vector_classical hL hwt_c.continuousOn ((hwt_c.mono open_sub_closed).differentiableOn (by simp))
      hdzw_c hdzw_eq hwp
    filter_upwards [real_weakDerivPipe_eq_ae hL hcl, ae_restrict_mem (fund_measurable Lz)] with x hwx hx
    rw [hwx, ← hdzw_eq x hx.1]
    exact (tube_axial (hw_c.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨htm, hx.1⟩).symm
  -- Continuity and `L²` integrability of `grad_dzv` and `gradv` on `Ioo 0 T`
  have hgrad_dz_cont : ContinuousOn (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t))) (Ioo 0 T) := by
    have heq : ∀ t ∈ Ioo (0 : ℝ) T, normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)) =
        Real.sqrt (∫ x, ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) (alongWithin Tmax Zdirection (fun p => w p.1 p.2)) (t, x)‖ ^ 2 ∂pipeMeasure Lz) := by
      intro t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
      let fz : Space3 → Space3 := fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)
      have hfz_c : ContDiffOn ℝ ∞ fz closedPipe :=
        (alongWithin_smooth hw_c Zdirection).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hfz_ae : weakDerivPipe Lz 2 (w t) =ᵐ[pipeMeasure Lz] fz := by
        filter_upwards [(hdz_ae t htm).symm, ae_restrict_mem (fund_measurable Lz)] with x h1 hx
        rw [h1]
        exact (alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩).symm
      have hfz_per : ∀ x ∈ PipeOpen, fz (shiftZ Lz x) = fz x := fun x hx => by
        have h1 : fz x = tested (some Zdirection) (fun p => w p.1 p.2) (t, x) :=
          alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩
        have h2 : fz (shiftZ Lz x) = tested (some Zdirection) (fun p => w p.1 p.2) (t, shiftZ Lz x) :=
          alongWithin_eq_along (p := (t, shiftZ Lz x)) ⟨htm, shiftZ_mem_open hx⟩
        rw [h1, h2]
        exact tested_periodic (some Zdirection) (fun s hsm y => by
          dsimp only; unfold w fluctuation nonZeroAxialR; rw [(hreg s hsm.1 hsm.2).2.1 y]; rfl) htm x
      have hcongr : normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)) = normGradL2Pipe Lz fz := by
        unfold normGradL2Pipe; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        let gi : Space3 → Space3 := fun x => fderivWithin ℝ fz closedPipe x (basis3 i)
        have hgi_c : ContinuousOn gi closedPipe :=
          ((hfz_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have hge : ∀ x ∈ PipeOpen, partial3 i fz x = gi x := fun x hx => by
          unfold gi partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have hcl := real_vector_classical hL hfz_c.continuousOn ((hfz_c.mono open_sub_closed).differentiableOn (by simp))
          hgi_c (fun x hx => hge x hx) hfz_per
        have hcl' : HasWeakDerivPipe Lz i (weakDerivPipe Lz 2 (w t)) gi :=
          hasWeakDerivPipe_congr_ae hcl hfz_ae.symm Filter.EventuallyEq.rfl
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl'),
          normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl)]
      rw [hcongr]
      have hnn : 0 ≤ normGradL2Pipe Lz fz := Real.sqrt_nonneg _
      rw [← Real.sqrt_sq hnn, normGradL2Pipe_eq_classical hL hfz_c hfz_per]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩,
        ← axis_slice ((alongWithin_smooth hw_c Zdirection).mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨htm, hx.1⟩ i]
      rfl
    refine ContinuousOn.congr ?_ heq
    apply ContinuousOn.sqrt
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro tn t0 hlim
    have h0_mem : t0.1 ∈ Ioo (0 : ℝ) T := t0.2
    obtain ⟨a1, b1, ha1, hb1, ha1_lt, hb1_lt⟩ : ∃ a1 b1 : ℝ, 0 < a1 ∧ b1 < T ∧ a1 < t0.1 ∧ t0.1 < b1 :=
      ⟨t0.1 / 2, (t0.1 + T) / 2, half_pos h0_mem.1, by linarith [h0_mem.2], by linarith [h0_mem.1], by linarith [h0_mem.2]⟩
    have hsub : Icc a1 b1 ×ˢ closedPipe ⊆ closedTube Tmax :=
      Set.prod_mono (fun s hs' => ⟨ha1.trans_le hs'.1, hs'.2.trans_lt (hb1.trans hTm.2)⟩) Set.Subset.rfl
    let Fg : ℝ × Space3 → ℝ := fun p => ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) (alongWithin Tmax Zdirection (fun q => w q.1 q.2)) p‖ ^ 2
    have hFg_c : ContinuousOn Fg (Icc a1 b1 ×ˢ closedPipe) :=
      continuousOn_finsetSum _ fun i _ => ((alongWithin_smooth (alongWithin_smooth hw_c Zdirection) (axisDir i)).continuousOn.mono hsub).norm.pow 2
    obtain ⟨M, hM⟩ := (slabBox_compact a1 b1 Lz).exists_bound_of_continuousOn
      (hFg_c.mono (Set.prod_mono Set.Subset.rfl Set.inter_subset_left))
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hlim_val : Tendsto (fun n => (tn n).1) atTop (𝓝 t0.1) := continuous_subtype_val.continuousAt.tendsto.comp hlim
    have hev : ∀ᶠ n in atTop, (tn n).1 ∈ Icc a1 b1 :=
      (hlim_val.eventually (Ioo_mem_nhds ha1_lt hb1_lt)).mono fun _ h => Ioo_subset_Icc_self h
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hev] with n hn
      have hsc : ContinuousOn (fun x => Fg ((tn n).1, x)) closedPipe :=
        hFg_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hn, hx⟩)
      exact (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [hev] with n hn
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM ((tn n).1, x) ⟨hn, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hcont_t : ContinuousOn (fun s => Fg (s, x)) (Icc a1 b1) :=
        hFg_c.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs' => ⟨hs', open_sub_closed hx.1⟩)
      exact (hcont_t.continuousAt (Icc_mem_nhds ha1_lt hb1_lt)).tendsto.comp hlim_val
  have hgrad_dz_sq_int : IntegrableOn (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)) ^ 2) (Ioo 0 T) := by
    have hH2_int : IntegrableOn (fun t => Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2) (Ioo 0 T) :=
      (hs.2.2.2.2.1 T hTm.1 hTm.2).const_mul _
    refine hH2_int.mono' ((hgrad_dz_cont.pow 2).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have h1 := axial_fluctuation_grad_le_H2 (μ := μ) hL hs htm
    have hexp : Real.exp (μ * t) ^ 2 ≤ Real.exp (2 * μ * T) := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith [ht.2, hμ]
    calc normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)) ^ 2
        ≤ (Real.exp (μ * t) * normH2Pipe Lz (u t)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      _ = Real.exp (μ * t) ^ 2 * normH2Pipe Lz (u t) ^ 2 := mul_pow _ _ _
      _ ≤ Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have hgrad_dz_memLp : MemLp (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (memLp_two_iff_integrable_sq_norm (hgrad_dz_cont.aestronglyMeasurable measurableSet_Ioo)).mpr
      (hgrad_dz_sq_int.congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs]))
  have hgradv_memLp : MemLp (fun t => normGradL2Pipe Lz (w t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hgrad_c : ContinuousOn (fun t => normGradL2Pipe Lz (w t)) (Ioo 0 T) := by
      have heq : ∀ t ∈ Ioo (0 : ℝ) T, normGradL2Pipe Lz (w t) =
          Real.sqrt (∫ x, ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) (fun p => w p.1 p.2) (t, x)‖ ^ 2 ∂pipeMeasure Lz) := by
        intro t ht
        have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
        have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
          hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
        have hwp : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
          unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
        have hnn : 0 ≤ normGradL2Pipe Lz (w t) := Real.sqrt_nonneg _
        rw [← Real.sqrt_sq hnn, normGradL2Pipe_eq_classical hL hwt_c hwp]
        congr 1; apply integral_congr_ae
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩, ← axis_slice (hw_c.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨htm, hx.1⟩ i]; rfl
      refine ContinuousOn.congr ?_ heq
      apply ContinuousOn.sqrt
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
      intro tn t0 hlim
      have h0_mem : t0.1 ∈ Ioo (0 : ℝ) T := t0.2
      obtain ⟨a1, b1, ha1, hb1, ha1_lt, hb1_lt⟩ : ∃ a1 b1 : ℝ, 0 < a1 ∧ b1 < T ∧ a1 < t0.1 ∧ t0.1 < b1 :=
        ⟨t0.1 / 2, (t0.1 + T) / 2, half_pos h0_mem.1, by linarith [h0_mem.2], by linarith [h0_mem.1], by linarith [h0_mem.2]⟩
      have hsub : Icc a1 b1 ×ˢ closedPipe ⊆ closedTube Tmax :=
        Set.prod_mono (fun s hs' => ⟨ha1.trans_le hs'.1, hs'.2.trans_lt (hb1.trans hTm.2)⟩) Set.Subset.rfl
      let Fg : ℝ × Space3 → ℝ := fun p => ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) (fun q => w q.1 q.2) p‖ ^ 2
      have hFg_c : ContinuousOn Fg (Icc a1 b1 ×ˢ closedPipe) :=
        continuousOn_finsetSum _ fun i _ => ((alongWithin_smooth hw_c (axisDir i)).continuousOn.mono hsub).norm.pow 2
      obtain ⟨M, hM⟩ := (slabBox_compact a1 b1 Lz).exists_bound_of_continuousOn
        (hFg_c.mono (Set.prod_mono Set.Subset.rfl Set.inter_subset_left))
      have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
      have hlim_val : Tendsto (fun n => (tn n).1) atTop (𝓝 t0.1) := continuous_subtype_val.continuousAt.tendsto.comp hlim
      have hev : ∀ᶠ n in atTop, (tn n).1 ∈ Icc a1 b1 :=
        (hlim_val.eventually (Ioo_mem_nhds ha1_lt hb1_lt)).mono fun _ h => Ioo_subset_Icc_self h
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [hev] with n hn
        have hsc : ContinuousOn (fun x => Fg ((tn n).1, x)) closedPipe :=
          hFg_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hn, hx⟩)
        exact (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
      · filter_upwards [hev] with n hn
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact (hM ((tn n).1, x) ⟨hn, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans (le_max_left M 0)
      · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        have hcont_t : ContinuousOn (fun s => Fg (s, x)) (Icc a1 b1) :=
          hFg_c.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs' => ⟨hs', open_sub_closed hx.1⟩)
        exact (hcont_t.continuousAt (Icc_mem_nhds ha1_lt hb1_lt)).tendsto.comp hlim_val
    refine (memLp_two_iff_integrable_sq_norm (hgrad_c.aestronglyMeasurable measurableSet_Ioo)).mpr ?_
    have hH2_int : IntegrableOn (fun t => Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2) (Ioo 0 T) :=
      (hs.2.2.2.2.1 T hTm.1 hTm.2).const_mul _
    refine hH2_int.mono' ((hgrad_c.norm.pow 2).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have h1 := fluctuation_grad_le_H2 (μ := μ) hL hs htm
    have hexp : Real.exp (μ * t) ^ 2 ≤ Real.exp (2 * μ * T) := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith [ht.2, hμ]
    calc normGradL2Pipe Lz (w t) ^ 2
        ≤ (Real.exp (μ * t) * normH2Pipe Lz (u t)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      _ = Real.exp (μ * t) ^ 2 * normH2Pipe Lz (u t) ^ 2 := mul_pow _ _ _
      _ ≤ Real.exp (2 * μ * T) * normH2Pipe Lz (u t) ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  -- Slab builder helper for `dir = some Zdirection`
  have hslab_bounds (b c : ℝ) (hb : 0 < b) (hbc : b ≤ c) (hcT : c ≤ T) :
      ∃ s : KineticSlab ν μ,
        kineticSlabLaw Lz μ T u P (some Zdirection) s.initial s.final s.v s.dt s.lap s.adv s.lift s.gradP s.h s.G ∧
        s.initial = normL2Pipe Lz (weakDerivPipe Lz 2 (w b)) ∧
        s.final = normL2Pipe Lz (weakDerivPipe Lz 2 (w c)) ∧
        ‖s.v‖ ≤ gradv_L2L2 ∧ ‖s.h‖ ≤ ‖F‖ ∧
        ‖s.G‖ ^ 2 = ∫ t in Ioo b c, normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)) ^ 2 := by
    obtain ⟨s, hlaw, hi, hf, hv_sq, hG_sq, hh_sq, _⟩ :=
      build_kinetic_slab (ν := ν) (μ := μ) hL hs hb hbc hcT hTm.2 (some Zdirection) (Or.inr (Or.inl rfl))
    have hi' : s.initial = normL2Pipe Lz (weakDerivPipe Lz 2 (w b)) :=
      hi.trans (normL2Pipe_congr_ae (hdz_ae b ⟨hb, (hbc.trans hcT).trans_lt hTm.2⟩))
    have hf' : s.final = normL2Pipe Lz (weakDerivPipe Lz 2 (w c)) :=
      hf.trans (normL2Pipe_congr_ae (hdz_ae c ⟨hb.trans_le hbc, hcT.trans_lt hTm.2⟩))
    refine ⟨s, hlaw, hi', hf', ?_, ?_, ?_⟩
    · apply le_of_sq_le_sq _ ENNReal.toReal_nonneg
      rw [hv_sq]
      have hle_int : (∫ t in Ioo b c, ∫ x, ‖tested (some Zdirection) (fun p => w p.1 p.2) (t, x)‖ ^ 2 ∂pipeMeasure Lz) ≤
          ∫ t in Ioo b c, normGradL2Pipe Lz (w t) ^ 2 := by
        have hi1 : IntegrableOn (fun t => ∫ x, ‖tested (some Zdirection) (fun p => w p.1 p.2) (t, x)‖ ^ 2 ∂pipeMeasure Lz) (Ioo b c) := by
          have hsub_t : Icc b c ×ˢ closedPipe ⊆ closedTube Tmax :=
            Set.prod_mono (fun t ht => ⟨hb.trans_le ht.1, ht.2.trans_lt (hcT.trans_lt hTm.2)⟩) Set.Subset.rfl
          have hcont_t : ContinuousOn (fun p => testedWithin Tmax (some Zdirection) (fun q => w q.1 q.2) p) (Icc b c ×ˢ closedPipe) :=
            (testedWithin_smooth hw_c (some Zdirection)).continuousOn.mono hsub_t
          have hmem_s := (slab_memLp_of_continuousOn (b := b) (c := c) (Lz := Lz) hcont_t)
          have hsq_s : Integrable (fun p : ℝ × Space3 => ‖(Ioo b c ×ˢ PipeFund Lz).indicator
              (fun q => testedWithin Tmax (some Zdirection) (fun q' => w q'.1 q'.2) q) p‖ ^ 2) :=
            (memLp_two_iff_integrable_sq_norm hmem_s.aestronglyMeasurable).mp hmem_s
          have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
          have hfi : Integrable (fun p : ℝ × Space3 => ‖testedWithin Tmax (some Zdirection) (fun q' => w q'.1 q'.2) p‖ ^ 2)
              ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) := by
            unfold pipeMeasure; rw [Measure.prod_restrict]
            refine hsq_s.integrableOn.congr ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (fund_measurable Lz))] with p hp
            rw [indicator_of_mem hp]
          refine hfi.integral_prod_left.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          rw [testedWithin_eq_tested (p := (t, x)) ⟨⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hTm.2)⟩, hx.1⟩]
        have hi2_full : IntegrableOn (fun t => normGradL2Pipe Lz (w t) ^ 2) (Ioo 0 T) :=
          ((memLp_two_iff_integrable_sq_norm hgradv_memLp.aestronglyMeasurable).mp hgradv_memLp).congr
            (ae_of_all _ fun t => by simp [Real.norm_eq_abs, sq_abs])
        have hi2 : IntegrableOn (fun t => normGradL2Pipe Lz (w t) ^ 2) (Ioo b c) :=
          hi2_full.mono_set (Ioo_subset_Ioo hb.le hcT)
        apply integral_mono_ae hi1 hi2
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hTm.2)⟩
        have hwt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
          hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
        have hwp : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
          unfold w fluctuation nonZeroAxialR; rw [(hreg t htm.1 htm.2).2.1 x]; rfl
        have hdz_mem : MemLp (fun x => tested (some Zdirection) (fun p => w p.1 p.2) (t, x)) 2 (pipeMeasure Lz) := by
          have hsc : ContinuousOn (fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)) closedPipe :=
            (alongWithin_smooth hw_c Zdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩)
          have hmeas : AEStronglyMeasurable (fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)) (pipeMeasure Lz) :=
            (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
          refine ((memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hsc.norm.pow 2))).ae_eq ?_
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          exact alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩
        rw [← normL2Pipe_sq_eq_integral hdz_mem, normL2Pipe_congr_ae (hdz_ae t htm)]
        rw [normGradL2Pipe, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i (w t)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)
      exact hle_int.trans (integral_Ioo_le_timeL2_sq hb.le hcT hgradv_memLp)
    · apply le_of_sq_le_sq _ (norm_nonneg F)
      have hF_sq : ‖F‖ ^ 2 = ∫ t : ℝ, ‖F t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (x := F), L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
      have hF_int : Integrable (fun t : ℝ => ‖F t‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
      rw [hh_sq]
      have hle_F : (∫ t in Ioo b c, ∫ x, ‖testedWithin Tmax (some Zdirection) (forcingWithin Lz μ Tmax u) (t, x)‖ ^ 2 ∂pipeMeasure Lz) ≤
          ∫ t in Ioo b c, ‖F t‖ ^ 2 := by
        have hF_le : ∀ᵐ t ∂volume.restrict (Ioo b c),
            (∫ x, ‖testedWithin Tmax (some Zdirection) (forcingWithin Lz μ Tmax u) (t, x)‖ ^ 2 ∂pipeMeasure Lz) ≤ ‖F t‖ ^ 2 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hjets] with t ht hjt
          have ht0T : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans ht.1, ht.2.trans_le hcT⟩
          have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht0T.1, ht0T.2.trans hTm.2⟩
          simp only [ht0T, ↓reduceIte] at hjt
          have hcomp_sq : ‖F t (some (2, none))‖ ^ 2 ≤ ‖F t‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (F t) (some (2, none))) 2
          refine le_trans ?_ hcomp_sq
          rw [← real_inner_self_eq_norm_sq (x := F t (some (2, none))), L2.inner_def]
          apply le_of_eq
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (fund_measurable Lz), hjt.1 (some (2, none))] with x hx hFx
          rw [real_inner_self_eq_norm_sq, hFx]
          have hff_eq : forcingField Lz μ u t =ᶠ[𝓝 x] fun y => -forcingWithin Lz μ Tmax u (t, y) := by
            filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
            rw [forcingWithin_eq hs.2.2.2.2.2.2.1.1 (p := (t, y)) ⟨htm, hy⟩, neg_neg]
            exact nonZeroAxialR_weightedConvection Lz μ t (u t) y
          have hpart : jetField (forcingField Lz μ u t) (some (2, none)) x =
              -testedWithin Tmax (some Zdirection) (forcingWithin Lz μ Tmax u) (t, x) := by
            change partial3 2 (forcingField Lz μ u t) x = -alongWithin Tmax Zdirection (forcingWithin Lz μ Tmax u) (t, x)
            rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩,
              ← tube_axial ((forcingWithin_smooth (Lz := Lz) (μ := μ) hL.le hs.2.2.2.2.2.2.1.1).mono (tube_sub_closedTube Tmax))
                (p := (t, x)) ⟨htm, hx.1⟩]
            unfold partial3
            rw [hff_eq.fderiv_eq (𝕜 := ℝ)]
            have hd := (((forcingWithin_smooth (Lz := Lz) (μ := μ) hL.le hs.2.2.2.2.2.2.1.1).mono (tube_sub_closedTube Tmax)).comp
              (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨htm, hy⟩) |>.contDiffAt
              (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
            rw [fderiv_fun_neg]
            rfl
          rw [hpart, norm_neg]
        -- Integrability of LHS
        have hsub_t : Icc b c ×ˢ closedPipe ⊆ closedTube Tmax :=
          Set.prod_mono (fun t ht => ⟨hb.trans_le ht.1, ht.2.trans_lt (hcT.trans_lt hTm.2)⟩) Set.Subset.rfl
        have hfh_c : ContinuousOn (testedWithin Tmax (some Zdirection) (forcingWithin Lz μ Tmax u)) (Icc b c ×ˢ closedPipe) :=
          (testedWithin_smooth (forcingWithin_smooth hL.le hs.2.2.2.2.2.2.1.1) (some Zdirection)).continuousOn.mono hsub_t
        have hmem_s := slab_memLp_of_continuousOn (b := b) (c := c) (Lz := Lz) hfh_c
        have hsq_s : Integrable (fun p : ℝ × Space3 => ‖(Ioo b c ×ˢ PipeFund Lz).indicator
            (testedWithin Tmax (some Zdirection) (forcingWithin Lz μ Tmax u)) p‖ ^ 2) :=
          (memLp_two_iff_integrable_sq_norm hmem_s.aestronglyMeasurable).mp hmem_s
        have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
        have hfi : Integrable (fun p : ℝ × Space3 => ‖testedWithin Tmax (some Zdirection) (forcingWithin Lz μ Tmax u) p‖ ^ 2)
            ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) := by
          unfold pipeMeasure; rw [Measure.prod_restrict]
          refine hsq_s.integrableOn.congr ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (fund_measurable Lz))] with p hp
          rw [indicator_of_mem hp]
        exact integral_mono_ae hfi.integral_prod_left hF_int.integrableOn hF_le
      exact hle_F.trans ((setIntegral_le_integral hF_int (ae_of_all _ fun _ => sq_nonneg _)).trans hF_sq.symm.le)
    · rw [hG_sq]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hTm.2)⟩
      let fz : Space3 → Space3 := fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)
      have hfz_c : ContDiffOn ℝ ∞ fz closedPipe :=
        (alongWithin_smooth hw_c Zdirection).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hfz_ae : weakDerivPipe Lz 2 (w t) =ᵐ[pipeMeasure Lz] fz := by
        filter_upwards [(hdz_ae t htm).symm, ae_restrict_mem (fund_measurable Lz)] with x h1 hx
        rw [h1]; exact (alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩).symm
      have hfz_per : ∀ x ∈ PipeOpen, fz (shiftZ Lz x) = fz x := fun x hx => by
        dsimp only [fz]
        rw [alongWithin_eq_along (p := (t, shiftZ Lz x)) ⟨htm, shiftZ_mem_open hx⟩,
          alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩]
        exact tested_periodic (some Zdirection) (fun s hsm y => by
          dsimp only; unfold w fluctuation nonZeroAxialR; rw [(hreg s hsm.1 hsm.2).2.1 y]; rfl) htm x
      have hcongr : normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)) = normGradL2Pipe Lz fz := by
        unfold normGradL2Pipe; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        let gi : Space3 → Space3 := fun x => fderivWithin ℝ fz closedPipe x (basis3 i)
        have hgi_c : ContinuousOn gi closedPipe :=
          ((hfz_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have hge : ∀ x ∈ PipeOpen, partial3 i fz x = gi x := fun x hx => by
          unfold gi partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have hcl := real_vector_classical hL hfz_c.continuousOn ((hfz_c.mono open_sub_closed).differentiableOn (by simp))
          hgi_c (fun x hx => hge x hx) hfz_per
        have hcl' : HasWeakDerivPipe Lz i (weakDerivPipe Lz 2 (w t)) gi :=
          hasWeakDerivPipe_congr_ae hcl hfz_ae.symm Filter.EventuallyEq.rfl
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl'),
          normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl)]
      rw [hcongr, normGradL2Pipe_eq_classical hL hfz_c hfz_per]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev : timeSlice (tested (some Zdirection) (fun p => w p.1 p.2)) t =ᶠ[𝓝 x] fz := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
        exact (alongWithin_eq_along (p := (t, y)) ⟨htm, hy⟩).symm
      unfold partial3
      rw [hev.fderiv_eq (𝕜 := ℝ)]
  -- Attained maximum `t_* ∈ Icc 0 T` of `normL2Pipe Lz (weakDerivPipe Lz 2 (w t))`
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hTm.1.le⟩
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_dz
  have hdz_sup_eq : dzv_LinfL2 = normL2Pipe Lz (weakDerivPipe Lz 2 (w t_star)) :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨_, ⟨t_star, ht_star_mem, rfl⟩⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact ht_star_max ht)
      (fun y hy => ⟨normL2Pipe Lz (weakDerivPipe Lz 2 (w t_star)), ⟨t_star, ht_star_mem, rfl⟩, hy⟩)
  -- Initial bound at `t = 0`: `normL2Pipe Lz (weakDerivPipe Lz 2 (w 0)) ^ 2 ≤ 1 ^ 2 * normH3Pipe Lz u₀ ^ 2`
  have hdz0_le : normL2Pipe Lz (weakDerivPipe Lz 2 (w 0)) ≤ normH3Pipe Lz u₀ := by
    have hu0_h1 : InH1Pipe Lz (u 0) := (hs.2.1 0 le_rfl (hTm.1.trans hTm.2)).1.1
    have hwd0 := hasWeakDerivPipe_nonZeroAxialR_two hL hu0_h1
    have hw0_eq : w 0 = nonZeroAxialR Lz (u 0) := by
      funext x; unfold w fluctuation; rw [mul_zero, Real.exp_zero, one_smul]
    rw [hw0_eq, normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwd0)]
    have hu0_wd : HasWeakDerivPipe Lz 2 u₀ (weakDerivPipe Lz 2 (u 0)) := by
      have h1 : HasWeakDerivPipe Lz 2 (u 0) (weakDerivPipe Lz 2 (u 0)) := by
        obtain ⟨g, hg⟩ := hu0_h1.2 2; unfold weakDerivPipe; rw [dif_pos ⟨g, hg⟩]; exact Classical.choose_spec ⟨g, hg⟩
      exact hasWeakDerivPipe_congr_ae h1 hs.2.2.1 Filter.EventuallyEq.rfl
    rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hu0_wd).symm]
    have h1 : normL2Pipe Lz (weakDerivPipe Lz 2 u₀) ≤ normGradL2Pipe Lz u₀ :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i u₀) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))
    exact h1.trans ((normGradL2Pipe_le_normH1Pipe _).trans ((normH1Pipe_le_normH2Pipe _).trans (normH2Pipe_le_normH3Pipe _)))
  have hdz0_sq_le : normL2Pipe Lz (weakDerivPipe Lz 2 (w 0)) ^ 2 ≤ 1 ^ 2 * normH3Pipe Lz u₀ ^ 2 := by
    rw [one_pow, one_mul]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hdz0_le 2
  -- Build sequences `s` and `t`
  let b_s : ℕ → ℝ := fun j => if t_star = 0 then T / ((j : ℝ) + 2) else t_star / ((j : ℝ) + 2)
  let c_s : ℕ → ℝ := fun j => if t_star = 0 then T / ((j : ℝ) + 2) else t_star
  have hb_s_pos (j : ℕ) : 0 < b_s j := by
    dsimp only [b_s]; split_ifs with h0
    · exact div_pos hTm.1 (by positivity)
    · exact div_pos (lt_of_le_of_ne ht_star_mem.1 (Ne.symm h0)) (by positivity)
  have hbc_s (j : ℕ) : b_s j ≤ c_s j := by
    dsimp only [b_s, c_s]; split_ifs with h0
    · exact le_rfl
    · exact div_le_self ht_star_mem.1 (by linarith)
  have hc_s_le (j : ℕ) : c_s j ≤ T := by
    dsimp only [c_s]; split_ifs with h0
    · exact div_le_self hTm.1.le (by linarith)
    · exact ht_star_mem.2
  have hbs_tend : Tendsto b_s atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    dsimp only [b_s]; split_ifs with h0
    · simpa [div_eq_mul_inv] using hinv.const_mul T
    · simpa [div_eq_mul_inv] using hinv.const_mul t_star
  choose s hs_law hs_i hs_f hs_v hs_h _ using fun j => hslab_bounds (b_s j) (c_s j) (hb_s_pos j) (hbc_s j) (hc_s_le j)
  let b_t : ℕ → ℝ := fun j => T / ((j : ℝ) + 2)
  have hb_t_pos (j : ℕ) : 0 < b_t j := div_pos hTm.1 (by positivity)
  have hb_t_le (j : ℕ) : b_t j ≤ T := div_le_self hTm.1.le (by linarith)
  have hbt_tend : Tendsto b_t atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b_t, div_eq_mul_inv] using hinv.const_mul T
  choose t ht_law ht_i _ ht_v ht_h ht_G using fun j => hslab_bounds (b_t j) T (hb_t_pos j) (hb_t_le j) le_rfl
  have hlim_zero {seq : ℕ → ℝ} (hpos : ∀ j, 0 < seq j) (hle : ∀ j, seq j ≤ T)
      (htend : Tendsto seq atTop (𝓝 0)) :
      Tendsto (fun j => normL2Pipe Lz (weakDerivPipe Lz 2 (w (seq j))) ^ 2) atTop
        (𝓝 (normL2Pipe Lz (weakDerivPipe Lz 2 (w 0)) ^ 2)) := by
    have h1 : Tendsto seq atTop (𝓝[Icc 0 T] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall fun j => ⟨(hpos j).le, hle j⟩)
    exact ((hcont_dz 0 ⟨le_rfl, hTm.1.le⟩).tendsto.comp h1).pow 2
  have hY_le : dzv_LinfL2 ^ 2 + ν * grad_dzv_L2 ^ 2 ≤ 2 * (dzv_LinfL2 ^ 2 + ν * grad_dzv_L2 ^ 2) := by
    have : 0 ≤ dzv_LinfL2 ^ 2 + ν * grad_dzv_L2 ^ 2 := by positivity
    linarith
  refine ⟨1, s, t, dzv_LinfL2 ^ 2, grad_dzv_L2 ^ 2, le_rfl, by linarith, fun _ hD => Option.some.inj hD ▸ le_rfl,
    ?_, ?_, hY_le, ?_⟩
  · simp_rw [hs_f, hdz_sup_eq]
    dsimp only [c_s]
    split_ifs with h0
    · rw [h0]; exact hlim_zero hb_t_pos hb_t_le hbt_tend
    · exact tendsto_const_nhds
  · simp_rw [ht_G]
    rw [timeL2_sq_eq_integral hgrad_dz_memLp]
    exact tendsto_setIntegral_Ioo_left hTm.1 hgrad_dz_sq_int hb_t_pos hb_t_le hbt_tend
  · intro seq hseq
    rcases hseq with rfl | rfl
    · refine ⟨normL2Pipe Lz (weakDerivPipe Lz 2 (w 0)) ^ 2, hdz0_sq_le, ?_, fun j => ⟨hs_law j, hs_v j, hs_h j, by simp⟩⟩
      simp_rw [hs_i]
      exact hlim_zero hb_s_pos (fun j => (hbc_s j).trans (hc_s_le j)) hbs_tend
    · refine ⟨normL2Pipe Lz (weakDerivPipe Lz 2 (w 0)) ^ 2, hdz0_sq_le, ?_, fun j => ⟨ht_law j, ht_v j, ht_h j, by simp⟩⟩
      simp_rw [ht_i]
      exact hlim_zero hb_t_pos hb_t_le hbt_tend

/-! ## 4. Level 4 (`dir = some Tdirection`, `∂_t`) `KineticData` construction (`HighInputs`) -/

/-- Pointwise `L²` bound for `∂_t w(t)` using `⟨∂_t w, ∇p_t⟩ = 0` (`pressure_work_zero`) and the PDE. -/
lemma dt_fluctuation_normL2_le {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let dtW : Space3 → Space3 := fun x => deriv (fun s => w s x) t
    normL2Pipe Lz dtW ≤ 7 * Real.exp (μ * t) * normH2Pipe Lz (u t) +
      normL2Pipe Lz (forcingField Lz μ u t) := by
  intro w dtW
  have hu_c : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hreg := hs.2.2.2.2.2.1
  have hjoint := hs.2.2.2.2.2.2.1
  have hw_c : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hu_c
  have hw_o : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (Tube Tmax) :=
    hw_c.mono (tube_sub_closedTube Tmax)
  have hwall : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ x, radSq3 x = 1 → w s x = 0 := fun s hsm x hx => by
    have hu₀ := (hreg s hsm.1 hsm.2).2.2.2.2
    have he (r : ℝ) : u s (mkSpace3 (x 0) (x 1) r) = 0 := hu₀ _ hx
    simp [w, fluctuation, nonZeroAxialR, axialMeanR, hu₀ x hx, he]
  -- Use `z := timeSlice (tested (some Tdirection) w) t`, which is smooth on `closedPipe`, periodic, zero at wall, and div-free
  let z : Space3 → Space3 := fun x => tested (some Tdirection) (fun p => w p.1 p.2) (t, x)
  have hax_t : axialOrTemporal (some Tdirection) := by simp [axialOrTemporal, Tdirection]
  have hz_c : ContDiffOn ℝ ∞ z closedPipe :=
    ((testedWithin_smooth hw_c (some Tdirection)).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨ht, hx⟩)).congr fun x hx => tested_eq_testedWithin_closed hw_c hwall hax_t ht hx
  have hz_per : IsAxialPeriodic Lz z :=
    tested_periodic (some Tdirection) (fun s hsm y => by
      dsimp only; unfold w fluctuation nonZeroAxialR; rw [(hreg s hsm.1 hsm.2).2.1 y]; rfl) ht
  have hz_wall : ∀ x, radSq3 x = 1 → z x = 0 := fun _ hx => tested_wall hax_t hwall ht hx
  have hdiv_w (y : ℝ × Space3) (hy : y ∈ Tube Tmax) : div3R (timeSlice (fun p => w p.1 p.2) y.1) y.2 = 0 :=
    fluctuation_div hL ((hu_c.mono (tube_sub_closedTube Tmax)).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨hy.1, hx⟩)) (hreg _ hy.1.1 hy.1.2).2.1
      (fun _ hx => (hs.2.2.2.2.2.2.2 _ hy.1.1 hy.1.2 _ hx).2) μ y.1 hy.2
  have hz_div : ∀ x ∈ PipeOpen, div3R z x = 0 := fun x hx =>
    tested_div hw_o hdiv_w (some Tdirection) (p := (t, x)) ⟨ht, hx⟩
  have hdt_ae : dtW =ᵐ[pipeMeasure Lz] z := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact (tube_rate hw_o (p := (t, x)) ⟨ht, hx.1⟩).deriv
  -- Pressure potential `p_t` and `pressure_work_zero`
  obtain ⟨hp_sm, hp_per, hp_grad⟩ :=
    grad_fluctuation_scalar (μ := μ) (t := t) hL (hjoint.2 t ht).2.2 (hreg t ht.1 ht.2).2.2.2.1
  let p_t : Space3 → ℝ := fun x => Real.exp (μ * t) * (P t x - Lz⁻¹ * ∫ r in Ioo 0 Lz, P t (setAxial (x, r)))
  have hp_orth := pressure_work_zero hL hz_c hz_per hz_wall hz_div hp_sm hp_per
  -- Helper: `MemLp` from `ContinuousOn closedPipe`
  have hmem_c {f : Space3 → Space3} (hf : ContinuousOn f closedPipe) : MemLp f 2 (pipeMeasure Lz) := by
    have hmeas : AEStronglyMeasurable f (pipeMeasure Lz) :=
      (hf.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hf.norm.pow 2))
  have hz_mem : MemLp z 2 (pipeMeasure Lz) := hmem_c hz_c.continuousOn
  -- Build smooth closed-pipe representatives of the 5 RHS terms
  let wt_c : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  let t1 : Space3 → Space3 := fun x => μ • w t x
  let t2 : Space3 → Space3 := fun x => ν • lapWithin Tmax (fun p => w p.1 p.2) (t, x)
  let t3 : Space3 → Space3 := fun x => -(poiseuilleV x • alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x))
  let t4 : Space3 → Space3 := fun x => (2 : ℝ) • pipeLift x (w t x)
  let t5 : Space3 → Space3 := fun x => forcingWithin Lz μ Tmax u (t, x)
  have ht1_m : MemLp t1 2 (pipeMeasure Lz) := hmem_c (wt_c.continuousOn.const_smul μ)
  have ht2_m : MemLp t2 2 (pipeMeasure Lz) := hmem_c (((lapWithin_smooth hw_c).continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)).const_smul ν)
  have ht3_m : MemLp t3 2 (pipeMeasure Lz) := hmem_c (((poiseuilleV_closed_smooth Tmax).continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)).smul
    ((alongWithin_smooth hw_c Zdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht, hx⟩))).neg
  have ht4_m : MemLp t4 2 (pipeMeasure Lz) := hmem_c (((liftField_closed_smooth hw_c).continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)).const_smul (2 : ℝ))
  have ht5_m : MemLp t5 2 (pipeMeasure Lz) := hmem_c
    ((forcingWithin_smooth hL.le hu_c).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩))
  let rhs : Space3 → Space3 := fun x => t1 x + t2 x + t3 x + t4 x + t5 x
  have hrhs_m : MemLp rhs 2 (pipeMeasure Lz) := (((ht1_m.add ht2_m).add ht3_m).add ht4_m).add ht5_m
  -- Pointwise PDE: `z x + grad3R p_t x = rhs x` on `PipeOpen`
  have hpde_ae : ∀ᵐ x ∂pipeMeasure Lz, z x + grad3R p_t x = rhs x := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have heq := fluctuation_equation (μ := μ) hL hs ht hx.1
    dsimp only at heq
    have hz_x : z x = deriv (fun s => w s x) t := ((tube_rate hw_o (p := (t, x)) ⟨ht, hx.1⟩).deriv).symm
    have hq_x : grad3R p_t x = fluctuation Lz μ t (grad3R (P t)) x := (hp_grad x hx.1).symm
    have hl_x : lapWithin Tmax (fun p => w p.1 p.2) (t, x) = lap3R (w t) x := lapWithin_eq hw_c ⟨ht, hx.1⟩
    have ha_x : alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x) = partial3 2 (w t) x := by
      rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx.1⟩, ← tube_axial hw_o (p := (t, x)) ⟨ht, hx.1⟩]
    have hf_x : forcingWithin Lz μ Tmax u (t, x) = -fluctuation Lz μ t (advect3R (u t) (u t)) x :=
      forcingWithin_eq hu_c ⟨ht, hx.1⟩
    dsimp only [rhs, t1, t2, t3, t4, t5]
    rw [hz_x, hq_x, hl_x, ha_x, hf_x]
    have h1 := eq_sub_of_add_eq' heq
    -- Rearrange `heq`: `deriv + gradP = μ • w + ν • lap - V • ∂_z w + 2 • pipeLift - advect`
    have h2 : deriv (fun s => w s x) t + fluctuation Lz μ t (grad3R (P t)) x =
        μ • w t x + ν • lap3R (w t) x + -(poiseuilleV x • partial3 2 (w t) x) +
          (2 : ℝ) • pipeLift x (w t x) + -fluctuation Lz μ t (advect3R (u t) (u t)) x := by
      rw [h1]; module
    exact h2
  -- Orthogonality gives `‖z‖_{L²} ≤ ‖rhs‖_{L²}`
  have hz_le_rhs : normL2Pipe Lz z ≤ normL2Pipe Lz rhs := by
    let zp := hz_mem.toLp z
    let rp := hrhs_m.toLp rhs
    have hz_in : inner ℝ zp zp = inner ℝ zp rp := by
      rw [L2.inner_def, L2.inner_def]
      have hsub : (∫ x, inner ℝ (zp x) (rp x) - inner ℝ (zp x) (zp x) ∂pipeMeasure Lz) = 0 := by
        refine (integral_congr_ae ?_).trans hp_orth.2
        filter_upwards [hz_mem.coeFn_toLp, hrhs_m.coeFn_toLp, hpde_ae] with x h1 h2 h3
        rw [h1, h2, ← h3, inner_add_right, real_inner_comm (z x) (grad3R p_t x)]
        ring
      have hi1 := L2.integrable_inner (𝕜 := ℝ) zp rp
      have hi2 := L2.integrable_inner (𝕜 := ℝ) zp zp
      rw [integral_sub hi1 hi2] at hsub
      linarith only [hsub]
    have hnorm : ‖zp‖ ≤ ‖rp‖ := by
      rcases (norm_nonneg zp).eq_or_lt with h0 | hpos
      · rw [← h0]; exact norm_nonneg _
      · apply le_of_mul_le_mul_left _ hpos
        rw [← sq, ← real_inner_self_eq_norm_sq, hz_in]
        exact real_inner_le_norm zp rp
    rwa [Lp.norm_toLp _ hz_mem, Lp.norm_toLp _ hrhs_m] at hnorm
  -- Triangle inequality on the 5 terms
  have hrhs_le : normL2Pipe Lz rhs ≤
      normL2Pipe Lz t1 + normL2Pipe Lz t2 + normL2Pipe Lz t3 + normL2Pipe Lz t4 + normL2Pipe Lz t5 := by
    have hadd {f g : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
        normL2Pipe Lz (fun x => f x + g x) ≤ normL2Pipe Lz f + normL2Pipe Lz g := by
      have h1 := norm_add_le (hf.toLp f) (hg.toLp g)
      rw [Lp.norm_toLp _ hf, Lp.norm_toLp _ hg] at h1
      have h2 : ‖hf.toLp f + hg.toLp g‖ = normL2Pipe Lz (fun x => f x + g x) := by
        rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
        apply eLpNorm_congr_ae
        filter_upwards [Lp.coeFn_add (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with x a b c
        simp only [a, b, c, Pi.add_apply]
      rwa [h2] at h1
    calc normL2Pipe Lz rhs
        ≤ normL2Pipe Lz (fun x => t1 x + t2 x + t3 x + t4 x) + normL2Pipe Lz t5 :=
          hadd (((ht1_m.add ht2_m).add ht3_m).add ht4_m) ht5_m
      _ ≤ normL2Pipe Lz (fun x => t1 x + t2 x + t3 x) + normL2Pipe Lz t4 + normL2Pipe Lz t5 :=
          add_le_add (hadd ((ht1_m.add ht2_m).add ht3_m) ht4_m) le_rfl
      _ ≤ normL2Pipe Lz (fun x => t1 x + t2 x) + normL2Pipe Lz t3 + normL2Pipe Lz t4 + normL2Pipe Lz t5 :=
          add_le_add (add_le_add (hadd (ht1_m.add ht2_m) ht3_m) le_rfl) le_rfl
      _ ≤ normL2Pipe Lz t1 + normL2Pipe Lz t2 + normL2Pipe Lz t3 + normL2Pipe Lz t4 + normL2Pipe Lz t5 :=
          add_le_add (add_le_add (add_le_add (hadd ht1_m ht2_m) le_rfl) le_rfl) le_rfl
  -- Bound each of `t1..t5` by `e^{μt} normH2Pipe Lz (u t)` (and `t5 = normL2Pipe Lz (forcingField Lz μ u t)`)
  have hu_mem : MemLp (u t) 2 (pipeMeasure Lz) := (hs.2.1 t ht.1.le ht.2).1.1.1
  have hw_le_u : normL2Pipe Lz (w t) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t) := by
    unfold w fluctuation
    rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      ((nonZeroAxialR_memLp_and_norm_le hL hu_mem).2.trans
        ((normL2Pipe_le_normH1Pipe _).trans (normH1Pipe_le_normH2Pipe _))) (Real.exp_pos _).le
  have hb1 : normL2Pipe Lz t1 ≤ (1 / 2 : ℝ) * Real.exp (μ * t) * normH2Pipe Lz (u t) := by
    change normL2Pipe Lz (fun x => μ • w t x) ≤ _
    rw [normL2Pipe_smul, abs_of_nonneg hμ]
    calc μ * normL2Pipe Lz (w t)
        ≤ (1 / 2 : ℝ) * (Real.exp (μ * t) * normH2Pipe Lz (u t)) :=
          mul_le_mul hμ1 hw_le_u ENNReal.toReal_nonneg (by positivity)
      _ = _ := by ring
  have hb4 : normL2Pipe Lz t4 ≤ 2 * Real.exp (μ * t) * normH2Pipe Lz (u t) := by
    have hpt_le : ∀ᵐ x ∂pipeMeasure Lz, ‖t4 x‖ ≤ 2 * ‖w t x‖ := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      dsimp only [t4]
      change ‖(2 : ℝ) • mkSpace3 0 0 (x 0 * w t x 0 + x 1 * w t x 1)‖ ≤ 2 * ‖w t x‖
      have hrad : x 0 ^ 2 + x 1 ^ 2 < 1 := hx.1
      have h1 : ‖(2 : ℝ) • mkSpace3 0 0 (x 0 * w t x 0 + x 1 * w t x 1)‖ = 2 * |x 0 * w t x 0 + x 1 * w t x 1| := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        change Real.sqrt (‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖x 0 * w t x 0 + x 1 * w t x 1‖ ^ 2) = _
        simp [Real.sqrt_sq_eq_abs]
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hcs : (x 0 * w t x 0 + x 1 * w t x 1) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) * (w t x 0 ^ 2 + w t x 1 ^ 2) := by
        nlinarith [sq_nonneg (x 0 * w t x 1 - x 1 * w t x 0)]
      nlinarith [sq_nonneg (w t x 2), sq_nonneg (w t x 0), sq_nonneg (w t x 1)]
    have h2 : normL2Pipe Lz t4 ≤ 2 * normL2Pipe Lz (w t) := by
      have h3 := Lp.norm_le_mul_norm_of_ae_le_mul (c := 2) (f := ht4_m.toLp t4)
        (g := (hmem_c wt_c.continuousOn).toLp (w t)) (by
          filter_upwards [ht4_m.coeFn_toLp, (hmem_c wt_c.continuousOn).coeFn_toLp, hpt_le] with x a b c
          rwa [a, b])
      rwa [Lp.norm_toLp _ ht4_m, Lp.norm_toLp _ (hmem_c wt_c.continuousOn)] at h3
    calc normL2Pipe Lz t4 ≤ 2 * normL2Pipe Lz (w t) := h2
      _ ≤ 2 * (Real.exp (μ * t) * normH2Pipe Lz (u t)) := mul_le_mul_of_nonneg_left hw_le_u (by norm_num)
      _ = _ := by ring
  have hb3 : normL2Pipe Lz t3 ≤ Real.exp (μ * t) * normH2Pipe Lz (u t) := by
    have hdz_m : MemLp (fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)) 2 (pipeMeasure Lz) :=
      hmem_c ((alongWithin_smooth hw_c Zdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hx => ⟨ht, hx⟩))
    have hle1 : normL2Pipe Lz t3 ≤ normL2Pipe Lz (fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)) := by
      have h1 := Lp.norm_le_norm_of_ae_le (f := ht3_m.toLp t3) (g := hdz_m.toLp _) (by
        filter_upwards [ht3_m.coeFn_toLp, hdz_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
        rw [a, b]
        dsimp only [t3]
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
        have hV : |poiseuilleV x| ≤ 1 := by
          unfold poiseuilleV radSq3
          have h1 : x 0 ^ 2 + x 1 ^ 2 < 1 := hx.1
          have h2 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
          rw [abs_le]; constructor <;> linarith
        exact mul_le_of_le_one_left (norm_nonneg _) hV)
      rwa [Lp.norm_toLp _ ht3_m, Lp.norm_toLp _ hdz_m] at h1
    have hle2 : normL2Pipe Lz (fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x)) ≤
        normGradL2Pipe Lz (w t) := by
      have hwp : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
        unfold w fluctuation nonZeroAxialR; rw [(hreg t ht.1 ht.2).2.1 x]; rfl
      have hcl := real_vector_classical (g := fun x => alongWithin Tmax Zdirection (fun p => w p.1 p.2) (t, x))
        hL wt_c.continuousOn ((wt_c.mono open_sub_closed).differentiableOn (by simp))
        ((alongWithin_smooth hw_c Zdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ hx => ⟨ht, hx⟩))
        (fun x hx => (tube_axial hw_o (p := (t, x)) ⟨ht, hx⟩).trans (alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩).symm)
        hwp
      rw [← normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl)]
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i (w t)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))
    exact hle1.trans (hle2.trans (fluctuation_grad_le_H2 (μ := μ) hL hs ht))
  have hb2 : normL2Pipe Lz t2 ≤ 3 * Real.exp (μ * t) * normH2Pipe Lz (u t) := by
    have hu_t : ContDiffOn ℝ ∞ (u t) closedPipe :=
      hu_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
    have hup := (hreg t ht.1 ht.2).2.1
    have hlap_ae : t2 =ᵐ[pipeMeasure Lz] fun x => ν • fluctuation Lz μ t (lap3R (u t)) x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      dsimp only [t2]
      rw [lapWithin_eq hw_c (p := (t, x)) ⟨ht, hx.1⟩]
      change ν • lap3R (fluctuation Lz μ t (u t)) x = ν • fluctuation Lz μ t (lap3R (u t)) x
      rw [fluctuation_lap hL (hu_t.mono open_sub_closed) hup hx.1]
    have hduii_mem (i : Fin 3) :
        HasWeakDerivPipe Lz i (weakDerivPipe Lz i (u t)) (partial3 i (partial3 i (u t))) := by
      let dui : Space3 → Space3 := fun x => fderivWithin ℝ (u t) closedPipe x (basis3 i)
      have hdui_c : ContDiffOn ℝ ∞ dui closedPipe :=
        (hu_t.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hdui_eq : ∀ x ∈ PipeOpen, partial3 i (u t) x = dui x := fun x hx => by
        unfold dui partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hdui_ae : weakDerivPipe Lz i (u t) =ᵐ[pipeMeasure Lz] dui :=
        real_weakDerivPipe_eq_ae hL (real_vector_classical hL hu_t.continuousOn
          ((hu_t.mono open_sub_closed).differentiableOn (by simp)) hdui_c.continuousOn hdui_eq (fun x _ => hup x))
      have hdui_per : ∀ x ∈ PipeOpen, dui (shiftZ Lz x) = dui x := fun x hx => by
        rw [← hdui_eq (shiftZ Lz x) (shiftZ_mem_open hx), ← hdui_eq x hx]
        exact partial3_periodic hup i x
      let duii : Space3 → Space3 := fun x => fderivWithin ℝ dui closedPipe x (basis3 i)
      have hduii_c : ContDiffOn ℝ ∞ duii closedPipe :=
        (hdui_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hduii_eq : ∀ x ∈ PipeOpen, partial3 i dui x = duii x := fun x hx => by
        unfold duii partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
      have hcl2 := real_vector_classical hL hdui_c.continuousOn
        ((hdui_c.mono open_sub_closed).differentiableOn (by simp)) hduii_c.continuousOn hduii_eq hdui_per
      have hae_ii : duii =ᵐ[pipeMeasure Lz] partial3 i (partial3 i (u t)) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        rw [← hduii_eq x hx.1]
        have hev : dui =ᶠ[𝓝 x] partial3 i (u t) := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using (hdui_eq y hy).symm
        change fderiv ℝ dui x (basis3 i) = fderiv ℝ (partial3 i (u t)) x (basis3 i)
        rw [hev.fderiv_eq (𝕜 := ℝ)]
      exact hasWeakDerivPipe_congr_ae hcl2 hdui_ae.symm hae_ii
    have hlap_u_ae : lap3R (u t) =ᵐ[pipeMeasure Lz] fun x => ∑ i : Fin 3, partial3 i (partial3 i (u t)) x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact lap_vector ((hu_t.mono open_sub_closed).differentiableOn (by simp))
        (fun i => (partial3_smooth (hu_t.mono open_sub_closed) i).differentiableOn (by simp)) hx.1
    have hlap_u_m : MemLp (lap3R (u t)) 2 (pipeMeasure Lz) :=
      (memLp_finset_sum Finset.univ fun i _ => (hduii_mem i).2.1).ae_eq hlap_u_ae.symm
    have hlap_u_le : normL2Pipe Lz (lap3R (u t)) ≤ 3 * normH2Pipe Lz (u t) := by
      rw [normL2Pipe_congr_ae hlap_u_ae]
      have htri : normL2Pipe Lz (fun x => ∑ i : Fin 3, partial3 i (partial3 i (u t)) x) ≤
          ∑ i : Fin 3, normL2Pipe Lz (partial3 i (partial3 i (u t))) := by
        have h1 : ‖∑ i : Fin 3, (hduii_mem i).2.1.toLp (partial3 i (partial3 i (u t)))‖ ≤
            ∑ i : Fin 3, ‖(hduii_mem i).2.1.toLp (partial3 i (partial3 i (u t)))‖ := norm_sum_le _ _
        have h2 : ‖∑ i : Fin 3, (hduii_mem i).2.1.toLp (partial3 i (partial3 i (u t)))‖ =
            normL2Pipe Lz (fun x => ∑ i : Fin 3, partial3 i (partial3 i (u t)) x) := by
          rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
          apply eLpNorm_congr_ae
          have hfin : (∑ i : Fin 3, (hduii_mem i).2.1.toLp (partial3 i (partial3 i (u t)))) =ᵐ[pipeMeasure Lz]
              fun x => ∑ i : Fin 3, ((hduii_mem i).2.1.toLp (partial3 i (partial3 i (u t)))) x := by
            simp only [Fin.sum_univ_three]
            filter_upwards [Lp.coeFn_add (((hduii_mem 0).2.1.toLp _) + ((hduii_mem 1).2.1.toLp _)) ((hduii_mem 2).2.1.toLp _),
              Lp.coeFn_add ((hduii_mem 0).2.1.toLp _) ((hduii_mem 1).2.1.toLp _)] with x h1' h2'
            simp only [h1', h2', Pi.add_apply]
          filter_upwards [hfin, ae_all_iff.mpr fun i => (hduii_mem i).2.1.coeFn_toLp] with x h1' h2'
          rw [h1']; exact Finset.sum_congr rfl fun i _ => h2' i
        rw [h2] at h1
        exact h1.trans_eq (Finset.sum_congr rfl fun i _ => Lp.norm_toLp _ (hduii_mem i).2.1)
      refine htri.trans ?_
      have hterm (i : Fin 3) : normL2Pipe Lz (partial3 i (partial3 i (u t))) ≤ normH2Pipe Lz (u t) := by
        rw [← normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (hduii_mem i))]
        have h1 : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz i (u t))) ≤ normHessL2Pipe Lz (u t) := by
          apply Real.le_sqrt_of_sq_le
          refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b : Fin 3,
            normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (u t))) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          exact Finset.single_le_sum (f := fun b => normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz b (u t))) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact h1.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
      calc ∑ i : Fin 3, normL2Pipe Lz (partial3 i (partial3 i (u t)))
          ≤ ∑ _i : Fin 3, normH2Pipe Lz (u t) := Finset.sum_le_sum fun i _ => hterm i
        _ = 3 * normH2Pipe Lz (u t) := by simp
    rw [normL2Pipe_congr_ae hlap_ae, normL2Pipe_smul, abs_of_pos hν,
      show fluctuation Lz μ t (lap3R (u t)) = fun x => Real.exp (μ * t) • nonZeroAxialR Lz (lap3R (u t)) x from rfl,
      normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
    calc ν * (Real.exp (μ * t) * normL2Pipe Lz (nonZeroAxialR Lz (lap3R (u t))))
        ≤ 1 * (Real.exp (μ * t) * (3 * normH2Pipe Lz (u t))) :=
          mul_le_mul hν1 (mul_le_mul_of_nonneg_left
            ((nonZeroAxialR_memLp_and_norm_le hL hlap_u_m).2.trans hlap_u_le) (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) zero_le_one
      _ = 3 * Real.exp (μ * t) * normH2Pipe Lz (u t) := by ring
  have hb5 : normL2Pipe Lz t5 = normL2Pipe Lz (forcingField Lz μ u t) := by
    have h1 : t5 =ᵐ[pipeMeasure Lz] fun x => (-1 : ℝ) • forcingField Lz μ u t x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      dsimp only [t5]
      rw [forcingWithin_eq hu_c (p := (t, x)) ⟨ht, hx.1⟩, neg_one_smul]
      exact congrArg Neg.neg (nonZeroAxialR_weightedConvection Lz μ t (u t) x).symm
    rw [normL2Pipe_congr_ae h1, normL2Pipe_smul, abs_neg, abs_one, one_mul]
  rw [normL2Pipe_congr_ae hdt_ae]
  have hnn : 0 ≤ Real.exp (μ * t) * normH2Pipe Lz (u t) := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  linarith [hz_le_rhs, hrhs_le, hb1, hb2, hb3, hb4, hb5, hnn]

/-- Triangle inequality for `normH2Pipe Lz` on `InH2Pipe Lz` functions. -/
lemma normH2Pipe_le_add_sub {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : InH2Pipe Lz f) (hg : InH2Pipe Lz g) :
    normH2Pipe Lz f ≤ normH2Pipe Lz g + normH2Pipe Lz (fun x => f x - g x) := by
  have hwd_sub {i : Fin 3} {a b : Space3 → Space3} (ha : InH1Pipe Lz a) (hb : InH1Pipe Lz b) :
      HasWeakDerivPipe Lz i (fun x => a x - b x)
        (fun x => weakDerivPipe Lz i a x - weakDerivPipe Lz i b x) := by
    have ha' : HasWeakDerivPipe Lz i a (weakDerivPipe Lz i a) := by
      obtain ⟨d, hd⟩ := ha.2 i; unfold weakDerivPipe; rw [dif_pos ⟨d, hd⟩]; exact Classical.choose_spec ⟨d, hd⟩
    have hb' : HasWeakDerivPipe Lz i b (weakDerivPipe Lz i b) := by
      obtain ⟨d, hd⟩ := hb.2 i; unfold weakDerivPipe; rw [dif_pos ⟨d, hd⟩]; exact Classical.choose_spec ⟨d, hd⟩
    refine ⟨ha'.1.sub hb'.1, ha'.2.1.sub hb'.2.1, fun φ hφ => ?_⟩
    have hi1 (x' : Space3 → Space3) (hx' : MemLp x' 2 (pipeMeasure Lz)) :
        Integrable (fun x => partial3 i φ x • x' x) (pipeMeasure Lz) :=
      test_smul_integrable (test_partial_continuous hφ.1.1 i) hx'
    have hi2 (x' : Space3 → Space3) (hx' : MemLp x' 2 (pipeMeasure Lz)) :
        Integrable (fun x => φ x • x' x) (pipeMeasure Lz) :=
      test_smul_integrable hφ.1.1.continuous hx'
    have e1 : (fun x => partial3 i φ x • (a x - b x)) = fun x => partial3 i φ x • a x - partial3 i φ x • b x :=
      funext fun _ => smul_sub _ _ _
    have e2 : (fun x => φ x • (weakDerivPipe Lz i a x - weakDerivPipe Lz i b x)) =
        fun x => φ x • weakDerivPipe Lz i a x - φ x • weakDerivPipe Lz i b x := funext fun _ => smul_sub _ _ _
    change (∫ x, partial3 i φ x • (a x - b x) ∂pipeMeasure Lz) =
      -∫ x, φ x • (weakDerivPipe Lz i a x - weakDerivPipe Lz i b x) ∂pipeMeasure Lz
    rw [e1, e2, integral_sub (hi1 _ ha'.1) (hi1 _ hb'.1), integral_sub (hi2 _ ha'.2.1) (hi2 _ hb'.2.1)]
    change (∫ x in PipeFund Lz, partial3 i φ x • a x) - (∫ x in PipeFund Lz, partial3 i φ x • b x) =
      -((∫ x in PipeFund Lz, φ x • weakDerivPipe Lz i a x) - (∫ x in PipeFund Lz, φ x • weakDerivPipe Lz i b x))
    rw [ha'.2.2 φ hφ, hb'.2.2 φ hφ]
    abel
  -- Represent `H²` norm as `L²` norm in `PiLp 2` over `JetIndex`!
  have hmem2 (u : Space3 → Space3) (hu : InH2Pipe Lz u) (i j : Fin 3) :
      MemLp (weakDerivPipe Lz i (weakDerivPipe Lz j u)) 2 (pipeMeasure Lz) := by
    obtain ⟨d, hd⟩ := (hu.2 j).2 i
    exact hd.2.1.ae_eq (real_weakDerivPipe_eq_ae hL hd).symm
  let pack (u : Space3 → Space3) (hu : InH2Pipe Lz u) : PipeJet Lz :=
    WithLp.toLp 2 fun k : JetIndex => match k with
      | none => hu.1.1.toLp u
      | some (i, none) => (hu.2 i).1.toLp (weakDerivPipe Lz i u)
      | some (i, some j) => (hmem2 u hu i j).toLp (weakDerivPipe Lz i (weakDerivPipe Lz j u))
  have hnorm_pack (u : Space3 → Space3) (hu : InH2Pipe Lz u) : ‖pack u hu‖ = normH2Pipe Lz u := by
    have hsq_eq : ‖pack u hu‖ ^ 2 = normH2Pipe Lz u ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsq : normH2Pipe Lz u ^ 2 = normL2Pipe Lz u ^ 2 +
          (∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i u) ^ 2) +
          (∑ i : Fin 3, ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j u)) ^ 2) := by
        unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hsq, Fintype.sum_option, Fintype.sum_prod_type]
      have h0 : ‖pack u hu none‖ ^ 2 = normL2Pipe Lz u ^ 2 := by
        change ‖hu.1.1.toLp u‖ ^ 2 = _; rw [Lp.norm_toLp]; rfl
      have h1 (i : Fin 3) : (∑ o : Option (Fin 3), ‖pack u hu (some (i, o))‖ ^ 2) =
          normL2Pipe Lz (weakDerivPipe Lz i u) ^ 2 +
          ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j u)) ^ 2 := by
        rw [Fintype.sum_option]
        congr 1
        · change ‖(hu.2 i).1.toLp (weakDerivPipe Lz i u)‖ ^ 2 = _; rw [Lp.norm_toLp]; rfl
        · refine Finset.sum_congr rfl fun j _ => ?_
          change ‖(hmem2 u hu i j).toLp (weakDerivPipe Lz i (weakDerivPipe Lz j u))‖ ^ 2 = _
          rw [Lp.norm_toLp]; rfl
      simp_rw [h1, Finset.sum_add_distrib]
      rw [h0, ← add_assoc]
    exact le_antisymm (le_of_sq_le_sq hsq_eq.le (Real.sqrt_nonneg _)) (le_of_sq_le_sq hsq_eq.ge (norm_nonneg _))
  have hsub_h2 : InH2Pipe Lz (fun x => f x - g x) := by
    refine ⟨⟨hf.1.1.sub hg.1.1, fun i => ⟨_, hwd_sub hf.1 hg.1⟩⟩, fun i => ?_⟩
    have h1 := real_weakDerivPipe_eq_ae hL (hwd_sub (i := i) hf.1 hg.1)
    refine ⟨((hf.2 i).1.sub (hg.2 i).1).ae_eq h1.symm, fun j => ?_⟩
    have h2 := hwd_sub (i := j) (hf.2 i) (hg.2 i)
    exact ⟨_, hasWeakDerivPipe_congr_ae h2 h1.symm Filter.EventuallyEq.rfl⟩
  have hpack_sub : pack (fun x => f x - g x) hsub_h2 = pack f hf - pack g hg := by
    ext k : 1
    apply Lp.ext
    cases k with
    | none =>
      filter_upwards [hsub_h2.1.1.coeFn_toLp, Lp.coeFn_sub (hf.1.1.toLp f) (hg.1.1.toLp g),
        hf.1.1.coeFn_toLp, hg.1.1.coeFn_toLp] with x a b c d
      change (hsub_h2.1.1.toLp (fun x => f x - g x)) x = (hf.1.1.toLp f - hg.1.1.toLp g) x
      rw [a, b, Pi.sub_apply, c, d]
    | some p =>
      rcases p with ⟨i, o⟩
      cases o with
      | none =>
        have h1 := real_weakDerivPipe_eq_ae hL (hwd_sub (i := i) hf.1 hg.1)
        filter_upwards [(hsub_h2.2 i).1.coeFn_toLp, Lp.coeFn_sub ((hf.2 i).1.toLp _) ((hg.2 i).1.toLp _),
          (hf.2 i).1.coeFn_toLp, (hg.2 i).1.coeFn_toLp, h1] with x a b c d e
        change ((hsub_h2.2 i).1.toLp _) x = ((hf.2 i).1.toLp _ - (hg.2 i).1.toLp _) x
        rw [a, e, b, Pi.sub_apply, c, d]
      | some j =>
        have h1 := real_weakDerivPipe_eq_ae hL (hwd_sub (i := j) hf.1 hg.1)
        have h2 := hwd_sub (i := i) (hf.2 j) (hg.2 j)
        have h2' : HasWeakDerivPipe Lz i (weakDerivPipe Lz j (fun x => f x - g x))
            (fun x => weakDerivPipe Lz i (weakDerivPipe Lz j f) x - weakDerivPipe Lz i (weakDerivPipe Lz j g) x) :=
          hasWeakDerivPipe_congr_ae h2 h1.symm Filter.EventuallyEq.rfl
        have h3 := real_weakDerivPipe_eq_ae hL h2'
        filter_upwards [(hmem2 _ hsub_h2 i j).coeFn_toLp,
          Lp.coeFn_sub ((hmem2 f hf i j).toLp _) ((hmem2 g hg i j).toLp _),
          (hmem2 f hf i j).coeFn_toLp, (hmem2 g hg i j).coeFn_toLp, h3] with x a b c d e
        change ((hmem2 _ hsub_h2 i j).toLp _) x = ((hmem2 f hf i j).toLp _ - (hmem2 g hg i j).toLp _) x
        rw [a, e, b, Pi.sub_apply, c, d]
  rw [← hnorm_pack f hf, ← hnorm_pack g hg, ← hnorm_pack _ hsub_h2, hpack_sub]
  have h1 : pack f hf = pack g hg + (pack f hf - pack g hg) := by abel
  conv_lhs => rw [h1]
  exact norm_add_le _ _

private lemma slabRZNorm_nonneg (v : SlabVector) : 0 ≤ slabRZNorm v := ENNReal.toReal_nonneg

set_option maxHeartbeats 1200000 in
/-- Level 4 (`dir = some Tdirection`, `∂_t`) `KineticData` constructed directly from
`IsStrongPertNSSolOn` + `LocalTheory` `H²` continuity + `InitialConvection` + `jetSlices`. -/
theorem build_kinetic_data_time {Lz ν μ T Tmax C_pde C : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hCpde : 1 ≤ C_pde) (hC : 32 * (8 + 3 * C_pde) ^ 2 ≤ C)
    (hu3 : InH3Pipe Lz u₀) (hu_le_nu : normH3Pipe Lz u₀ ≤ ν)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hTm : T ∈ Ioo (0 : ℝ) Tmax)
    {h_LinfL2 : ℝ → ℝ} (h_Linf_cont : ContinuousOn h_LinfL2 (Ico 0 Tmax))
    (h_init : h_LinfL2 0 ≤ 3 * C_pde * normH3Pipe Lz u₀ ^ 2)
    (h_force_sup : ∀ T' ∈ Ioo (0 : ℝ) Tmax, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T'),
      normL2Pipe Lz (forcingField Lz μ u t) ≤ h_LinfL2 T')
    {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (PipeSlice Lz)}
    (hjets : jetSlices Lz T (forcingField Lz μ u) F dF) :
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let dtW : ℝ → Space3 → Space3 := fun t x => deriv (fun s => w s x) t
    let dtv_L2 := timeL2 T (fun t => normL2Pipe Lz (dtW t))
    let dtvrz_L2 := timeL2 T (fun t => normL2Pipe Lz (fun x => selectRZ x (dtW t x)))
    let dtv_LinfL2 := sSup ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T)
    let grad_dtv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (dtW t))
    BddAbove ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T) ∧
    MemLp (fun t => normGradL2Pipe Lz (dtW t)) 2 (volume.restrict (Ioo 0 T)) ∧
    KineticData (kineticSlabLaw Lz μ T u P (some Tdirection)) none C ν μ (normH3Pipe Lz u₀)
      dtv_L2 (dtvrz_L2 ^ 2) ‖dF‖ (dtv_LinfL2 ^ 2 + ν * grad_dtv_L2 ^ 2) := by
  intro w dtW dtv_L2 dtvrz_L2 dtv_LinfL2 grad_dtv_L2
  have hu_c : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hreg := hs.2.2.2.2.2.1
  have hw_c : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hu_c
  have hw_o : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (Tube Tmax) :=
    hw_c.mono (tube_sub_closedTube Tmax)
  have hdt_ae (t : ℝ) (htm : t ∈ Ioo (0 : ℝ) Tmax) :
      dtW t =ᵐ[pipeMeasure Lz] fun x => tested (some Tdirection) (fun p => w p.1 p.2) (t, x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact (tube_rate hw_o (p := (t, x)) ⟨htm, hx.1⟩).deriv
  have hcont_L2_of_closed {g : Field} (hg : ContDiffOn ℝ ∞ g (closedTube Tmax)) :
      ContinuousOn (fun t => normL2Pipe Lz (fun x => g (t, x))) (Ioo 0 Tmax) := by
    have heq : ∀ t ∈ Ioo (0 : ℝ) Tmax, normL2Pipe Lz (fun x => g (t, x)) =
        Real.sqrt (∫ x, ‖g (t, x)‖ ^ 2 ∂pipeMeasure Lz) := fun t ht => by
      have hsc : ContinuousOn (fun x => g (t, x)) closedPipe :=
        hg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)
      have hmeas : AEStronglyMeasurable (fun x => g (t, x)) (pipeMeasure Lz) :=
        (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
      have hmem : MemLp (fun x => g (t, x)) 2 (pipeMeasure Lz) :=
        (memLp_two_iff_integrable_sq_norm hmeas).mpr (continuous_pipe_integrable (hsc.norm.pow 2))
      have hnn : 0 ≤ normL2Pipe Lz (fun x => g (t, x)) := ENNReal.toReal_nonneg
      rw [← Real.sqrt_sq hnn, normL2Pipe_sq_eq_integral hmem]
    refine ContinuousOn.congr ?_ heq
    apply ContinuousOn.sqrt
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro tn t0 hlim
    obtain ⟨a1, b1, ha1, hb1, ha1_lt, hb1_lt⟩ : ∃ a1 b1 : ℝ, 0 < a1 ∧ b1 < Tmax ∧ a1 < t0.1 ∧ t0.1 < b1 :=
      ⟨t0.1 / 2, (t0.1 + Tmax) / 2, half_pos t0.2.1, by linarith [t0.2.2], by linarith [t0.2.1], by linarith [t0.2.2]⟩
    have hsub : Icc a1 b1 ×ˢ closedPipe ⊆ closedTube Tmax :=
      Set.prod_mono (fun s hs' => ⟨ha1.trans_le hs'.1, hs'.2.trans_lt hb1⟩) Set.Subset.rfl
    have hgc : ContinuousOn (fun p => ‖g p‖ ^ 2) (Icc a1 b1 ×ˢ closedPipe) :=
      (hg.continuousOn.mono hsub).norm.pow 2
    obtain ⟨M, hM⟩ := (slabBox_compact a1 b1 Lz).exists_bound_of_continuousOn
      (hgc.mono (Set.prod_mono Set.Subset.rfl Set.inter_subset_left))
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hlim_val : Tendsto (fun n => (tn n).1) atTop (𝓝 t0.1) := continuous_subtype_val.continuousAt.tendsto.comp hlim
    have hev : ∀ᶠ n in atTop, (tn n).1 ∈ Icc a1 b1 :=
      (hlim_val.eventually (Ioo_mem_nhds ha1_lt hb1_lt)).mono fun _ h => Ioo_subset_Icc_self h
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hev] with n hn
      have hsc := hgc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hn, hx⟩)
      exact (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [hev] with n hn
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM ((tn n).1, x) ⟨hn, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hcont_t := hgc.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs' => ⟨hs', open_sub_closed hx.1⟩)
      exact (hcont_t.continuousAt (Icc_mem_nhds ha1_lt hb1_lt)).tendsto.comp hlim_val
  have hdt_cont : ContinuousOn (fun t => normL2Pipe Lz (dtW t)) (Ioo 0 Tmax) :=
    (hcont_L2_of_closed (alongWithin_smooth hw_c Tdirection)).congr fun t ht => by
      refine normL2Pipe_congr_ae ?_
      filter_upwards [hdt_ae t ht, ae_restrict_mem (fund_measurable Lz)] with x h1 hx
      rw [h1]; exact (alongWithin_eq_along (p := (t, x)) ⟨ht, hx.1⟩).symm
  have hforce_cont : ContinuousOn (fun t => normL2Pipe Lz (forcingField Lz μ u t)) (Ioo 0 Tmax) :=
    (hcont_L2_of_closed (forcingWithin_smooth hL.le hu_c)).congr fun t ht => by
      have h1 : forcingField Lz μ u t =ᵐ[pipeMeasure Lz] fun x => (-1 : ℝ) • forcingWithin Lz μ Tmax u (t, x) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        rw [forcingWithin_eq hu_c (p := (t, x)) ⟨ht, hx.1⟩, neg_one_smul, neg_neg]
        exact nonZeroAxialR_weightedConvection Lz μ t (u t) x
      rw [normL2Pipe_congr_ae h1, normL2Pipe_smul, abs_neg, abs_one, one_mul]
  have hforce_pt : ∀ T' ∈ Ioo (0 : ℝ) Tmax, ∀ t ∈ Ioo (0 : ℝ) T',
      normL2Pipe Lz (forcingField Lz μ u t) ≤ h_LinfL2 T' := by
    intro T' hT' t ht
    by_contra hgt
    push Not at hgt
    have hc_at : ContinuousAt (fun s => normL2Pipe Lz (forcingField Lz μ u s)) t :=
      hforce_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans hT'.2⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc_at
      ((normL2Pipe Lz (forcingField Lz μ u t) - h_LinfL2 T') / 2) (by linarith)
    set a' := max 0 (t - δ / 2)
    set b' := min T' (t + δ / 2)
    have hab : a' < b' := by
      dsimp only [a', b']; simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨hT'.1, by linarith [ht.1, ht.2, hδ]⟩, ⟨by linarith [ht.1, ht.2, hδ], by linarith [ht.1, ht.2, hδ]⟩⟩
    have hsub : Ioo a' b' ⊆ Ioo 0 T' := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hpos_m : volume (Ioo a' b') ≠ 0 := by
      rw [Real.volume_Ioo]; exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    have hae_bad : ∀ᵐ s ∂volume.restrict (Ioo a' b'), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub (h_force_sup T' hT')] with s hs hle
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : t - δ / 2 < s := (le_max_right _ _).trans_lt hs.1
        have h2 : s < t + δ / 2 := hs.2.trans_le (min_le_right _ _)
        constructor <;> linarith
      have hdiff := hball hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith
    have hzero : volume (Ioo a' b') = 0 := by
      have h1 := ae_iff.mp hae_bad
      simpa [Measure.restrict_apply_univ] using h1
    exact hpos_m hzero
  have hdt_sq_int : IntegrableOn (fun t => normL2Pipe Lz (dtW t) ^ 2) (Ioo 0 T) := by
    have hH2_int : IntegrableOn (fun t => 2 * (7 * Real.exp (μ * T)) ^ 2 * normH2Pipe Lz (u t) ^ 2) (Ioo 0 T) :=
      (hs.2.2.2.2.1 T hTm.1 hTm.2).const_mul _
    have hF_int : IntegrableOn (fun t => 2 * ‖F t‖ ^ 2) (Ioo 0 T) :=
      (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)).const_mul 2).integrableOn
    refine (hH2_int.add hF_int).mono' (((hdt_cont.mono (Ioo_subset_Ioo le_rfl hTm.2.le)).pow 2).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hjets] with t ht hjt
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    simp only [ht, ↓reduceIte] at hjt
    have hbd := dt_fluctuation_normL2_le hL hν hν1 hμ hμ1 hs htm
    have hexp : Real.exp (μ * t) ≤ Real.exp (μ * T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hμ)
    have hF_eq : normL2Pipe Lz (forcingField Lz μ u t) ≤ ‖F t‖ := by
      have h1 : normL2Pipe Lz (forcingField Lz μ u t) = ‖F t none‖ := by
        rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
        exact eLpNorm_congr_ae ((hjt.1 none).mono fun _ h => h.symm)
      rw [h1]; exact PiLp.norm_apply_le (F t) none
    have hle1 : normL2Pipe Lz (dtW t) ≤ 7 * Real.exp (μ * T) * normH2Pipe Lz (u t) + ‖F t‖ :=
      hbd.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num))
        (Real.sqrt_nonneg _)) hF_eq)
    set A_dt := 7 * Real.exp (μ * T) * normH2Pipe Lz (u t)
    set B_dt := ‖F t‖
    have hsq : normL2Pipe Lz (dtW t) ^ 2 ≤ (A_dt + B_dt) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle1 2
    have h2ab : (A_dt + B_dt) ^ 2 ≤ 2 * A_dt ^ 2 + 2 * B_dt ^ 2 := by nlinarith [sq_nonneg (A_dt - B_dt)]
    have hmul : A_dt ^ 2 = (7 * Real.exp (μ * T)) ^ 2 * normH2Pipe Lz (u t) ^ 2 := mul_pow _ _ _
    rw [hmul, ← mul_assoc] at h2ab
    exact hsq.trans h2ab
  have hdt_memLp : MemLp (fun t => normL2Pipe Lz (dtW t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (memLp_two_iff_integrable_sq_norm ((hdt_cont.mono (Ioo_subset_Ioo le_rfl hTm.2.le)).aestronglyMeasurable measurableSet_Ioo)).mpr
      (hdt_sq_int.congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs, sq_abs]))
  have hsel_m : Measurable (fun q : Space3 × Space3 => selectRZ q.1 q.2) := by
    have he : (fun p : Space3 × Space3 => selectRZ p.1 p.2) =
        fun p => compR_R (fun _ => p.2) p.1 • basis3 0 + p.2 2 • basis3 2 := by
      funext p; ext i; fin_cases i <;> simp [selectRZ, mkSpace3, basis3]
    rw [he]
    have hrad : Measurable (fun p : Space3 × Space3 => rad3 p.1) := by unfold rad3 radSq3; fun_prop
    have hW : Measurable (fun p : Space3 × Space3 => WfieldR (fun _ => p.2) p.1) := by unfold WfieldR; fun_prop
    have hcompR : Measurable (fun p : Space3 × Space3 => compR_R (fun _ => p.2) p.1) := by
      unfold compR_R
      exact Measurable.ite (measurableSet_eq_fun hrad measurable_const) measurable_const (hW.div hrad)
    have hcompZ : Measurable (fun p : Space3 × Space3 => p.2 2) := by fun_prop
    exact (hcompR.smul measurable_const).add (hcompZ.smul measurable_const)
  have hrz_memLp : MemLp (fun t => normL2Pipe Lz (fun x => selectRZ x (dtW t x))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas_rz : AEStronglyMeasurable (fun t => normL2Pipe Lz (fun x => selectRZ x (dtW t x)))
        (volume.restrict (Ioo (0 : ℝ) T)) := by
      have hsub_t : Ioo (0 : ℝ) T ×ˢ PipeFund Lz ⊆ closedTube Tmax :=
        Set.prod_mono (Ioo_subset_Ioo le_rfl hTm.2.le) (fun _ hx => open_sub_closed hx.1)
      have hm_pair : AEStronglyMeasurable (fun p : ℝ × Space3 =>
          (p.2, alongWithin Tmax Tdirection (fun q => w q.1 q.2) p))
          ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × Space3 => p.2)
            ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) := measurable_snd.aestronglyMeasurable
        have h2 : ContinuousOn (alongWithin Tmax Tdirection (fun q => w q.1 q.2)) (Ioo (0 : ℝ) T ×ˢ PipeFund Lz) :=
          (alongWithin_smooth hw_c Tdirection).continuousOn.mono hsub_t
        have h2m : AEStronglyMeasurable (alongWithin Tmax Tdirection (fun q => w q.1 q.2))
            ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) := by
          unfold pipeMeasure; rw [Measure.prod_restrict]
          exact h2.aestronglyMeasurable (measurableSet_Ioo.prod (fund_measurable Lz))
        exact h1.prodMk h2m
      have hm_rz_prod : AEStronglyMeasurable (fun p : ℝ × Space3 =>
          ‖selectRZ p.2 (alongWithin Tmax Tdirection (fun q => w q.1 q.2) p)‖ ^ 2)
          ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) :=
        ((hsel_m.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable).norm.pow 2
      have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
      have hm_int : AEStronglyMeasurable (fun t => Real.sqrt (∫ x,
          ‖selectRZ x (alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x))‖ ^ 2 ∂pipeMeasure Lz))
          (volume.restrict (Ioo (0 : ℝ) T)) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable hm_rz_prod.integral_prod_right'
      refine hm_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
      have hsc : ContinuousOn (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) closedPipe :=
        (alongWithin_smooth hw_c Tdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hmeas_dt : AEStronglyMeasurable (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) (pipeMeasure Lz) :=
        (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
      have hmem_dt : MemLp (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) 2 (pipeMeasure Lz) :=
        (memLp_two_iff_integrable_sq_norm hmeas_dt).mpr (continuous_pipe_integrable (hsc.norm.pow 2))
      have hmem_rz : MemLp (fun x => selectRZ x (alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x))) 2 (pipeMeasure Lz) :=
        hmem_dt.mono ((hsel_m.comp_aemeasurable (measurable_id.aemeasurable.prodMk hmeas_dt.aemeasurable)).aestronglyMeasurable)
          (ae_of_all _ fun x => selectRZ_norm x _)
      have hnn_rz : 0 ≤ normL2Pipe Lz (fun x => selectRZ x (alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x))) :=
        ENNReal.toReal_nonneg
      rw [← normL2Pipe_sq_eq_integral hmem_rz, Real.sqrt_sq hnn_rz]
      apply normL2Pipe_congr_ae
      filter_upwards [hdt_ae t htm, ae_restrict_mem (fund_measurable Lz)] with x h1 hx
      rw [h1, alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩]; rfl
    refine hdt_memLp.mono hmeas_rz ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz _ from ENNReal.toReal_nonneg),
      Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz _ from ENNReal.toReal_nonneg)]
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hTm.2⟩
    have hsc : ContinuousOn (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) closedPipe :=
      (alongWithin_smooth hw_c Tdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩)
    have hmeas_dt : AEStronglyMeasurable (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) (pipeMeasure Lz) :=
      (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    have hmem_dt : MemLp (dtW t) 2 (pipeMeasure Lz) := by
      refine ((memLp_two_iff_integrable_sq_norm hmeas_dt).mpr (continuous_pipe_integrable (hsc.norm.pow 2))).ae_eq ?_
      filter_upwards [hdt_ae t htm, ae_restrict_mem (fund_measurable Lz)] with x h1 hx
      rw [h1, alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩]; rfl
    have hmem_rz : MemLp (fun x => selectRZ x (dtW t x)) 2 (pipeMeasure Lz) :=
      hmem_dt.mono ((hsel_m.comp_aemeasurable (measurable_id.aemeasurable.prodMk hmem_dt.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable)
        (ae_of_all _ fun x => selectRZ_norm x _)
    have hle_n := Lp.norm_le_norm_of_ae_le (f := hmem_rz.toLp _) (g := hmem_dt.toLp _) (by
      filter_upwards [hmem_rz.coeFn_toLp, hmem_dt.coeFn_toLp] with x a b
      rw [a, b]; exact selectRZ_norm x (dtW t x))
    rwa [Lp.norm_toLp _ hmem_rz, Lp.norm_toLp _ hmem_dt] at hle_n
  -- Slab builder helper for `dir = some Tdirection`
  have hslab_bounds (b c : ℝ) (hb : 0 < b) (hbc : b ≤ c) (hcT : c ≤ T) :
      ∃ s : KineticSlab ν μ,
        kineticSlabLaw Lz μ T u P (some Tdirection) s.initial s.final s.v s.dt s.lap s.adv s.lift s.gradP s.h s.G ∧
        s.initial = normL2Pipe Lz (dtW b) ∧
        s.final = normL2Pipe Lz (dtW c) ∧
        ‖s.v‖ ≤ dtv_L2 ∧ ‖s.h‖ ≤ ‖dF‖ ∧ slabRZNorm s.v ≤ dtvrz_L2 ∧
        ‖s.G‖ ^ 2 = ∫ t in Ioo b c, normGradL2Pipe Lz (dtW t) ^ 2 := by
    obtain ⟨s, hlaw, hi, hf, hv_sq, hG_sq, hh_sq, hrz_sq⟩ :=
      build_kinetic_slab (ν := ν) (μ := μ) hL hs hb hbc hcT hTm.2 (some Tdirection) (Or.inr (Or.inr rfl))
    have hi' : s.initial = normL2Pipe Lz (dtW b) :=
      hi.trans (normL2Pipe_congr_ae (hdt_ae b ⟨hb, (hbc.trans hcT).trans_lt hTm.2⟩).symm)
    have hf' : s.final = normL2Pipe Lz (dtW c) :=
      hf.trans (normL2Pipe_congr_ae (hdt_ae c ⟨hb.trans_le hbc, hcT.trans_lt hTm.2⟩).symm)
    refine ⟨s, hlaw, hi', hf', ?_, ?_, ?_, ?_⟩
    · apply le_of_sq_le_sq _ ENNReal.toReal_nonneg
      rw [hv_sq]
      refine (integral_congr_ae ?_).le.trans (integral_Ioo_le_timeL2_sq hb.le hcT hdt_memLp)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hTm.2)⟩
      have hsc : ContinuousOn (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) closedPipe :=
        (alongWithin_smooth hw_c Tdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hmeas_dt : AEStronglyMeasurable (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) (pipeMeasure Lz) :=
        (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
      have hmem_t : MemLp (fun x => tested (some Tdirection) (fun p => w p.1 p.2) (t, x)) 2 (pipeMeasure Lz) := by
        refine ((memLp_two_iff_integrable_sq_norm hmeas_dt).mpr (continuous_pipe_integrable (hsc.norm.pow 2))).ae_eq ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩
      rw [← normL2Pipe_sq_eq_integral hmem_t, normL2Pipe_congr_ae (hdt_ae t htm).symm]
    · apply le_of_sq_le_sq _ (norm_nonneg dF)
      have hdF_sq : ‖dF‖ ^ 2 = ∫ t : ℝ, ‖dF t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (x := dF), L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
      have hdF_int : Integrable (fun t : ℝ => ‖dF t‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable dF)).mp (Lp.memLp dF)
      rw [hh_sq]
      have hcongr : (∫ t in Ioo b c, ∫ x, ‖testedWithin Tmax (some Tdirection) (forcingWithin Lz μ Tmax u) (t, x)‖ ^ 2 ∂pipeMeasure Lz) =
          ∫ t in Ioo b c, ‖dF t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hjets] with t ht hjt
        have ht0T : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans ht.1, ht.2.trans_le hcT⟩
        have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht0T.1, ht0T.2.trans hTm.2⟩
        simp only [ht0T, ↓reduceIte] at hjt
        rw [← real_inner_self_eq_norm_sq (x := dF t), L2.inner_def]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (fund_measurable Lz), hjt.2] with x hx hdFx
        rw [real_inner_self_eq_norm_sq, hdFx]
        have hff_eq : (fun s => forcingField Lz μ u s x) =ᶠ[𝓝 t] fun s => -forcingWithin Lz μ Tmax u (s, x) := by
          filter_upwards [isOpen_Ioo.mem_nhds htm] with s hsm
          rw [forcingWithin_eq hu_c (p := (s, x)) ⟨hsm, hx.1⟩, neg_neg]
          exact nonZeroAxialR_weightedConvection Lz μ s (u s) x
        have hfw_o := (forcingWithin_smooth (Lz := Lz) (μ := μ) hL.le hu_c).mono (tube_sub_closedTube Tmax)
        have hder : deriv (fun s => forcingField Lz μ u s x) t =
            -testedWithin Tmax (some Tdirection) (forcingWithin Lz μ Tmax u) (t, x) := by
          rw [hff_eq.deriv_eq]
          change deriv (-fun s => forcingWithin Lz μ Tmax u (s, x)) t = _
          rw [((tube_rate hfw_o (p := (t, x)) ⟨htm, hx.1⟩).neg).deriv]
          change -(along Tdirection (forcingWithin Lz μ Tmax u) (t, x)) =
            -(alongWithin Tmax Tdirection (forcingWithin Lz μ Tmax u) (t, x))
          rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩]
        rw [hder, norm_neg]
      rw [hcongr]
      exact (setIntegral_le_integral hdF_int (ae_of_all _ fun _ => sq_nonneg _)).trans hdF_sq.symm.le
    · apply le_of_sq_le_sq _ ENNReal.toReal_nonneg
      rw [hrz_sq]
      refine (integral_congr_ae ?_).le.trans (integral_Ioo_le_timeL2_sq hb.le hcT hrz_memLp)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hTm.2)⟩
      have hsc : ContinuousOn (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) closedPipe :=
        (alongWithin_smooth hw_c Tdirection).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hmeas_dt : AEStronglyMeasurable (fun x => alongWithin Tmax Tdirection (fun q => w q.1 q.2) (t, x)) (pipeMeasure Lz) :=
        (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
      have hmem_dt : MemLp (dtW t) 2 (pipeMeasure Lz) := by
        refine ((memLp_two_iff_integrable_sq_norm hmeas_dt).mpr (continuous_pipe_integrable (hsc.norm.pow 2))).ae_eq ?_
        filter_upwards [hdt_ae t htm, ae_restrict_mem (fund_measurable Lz)] with x h1 hx
        rw [h1, alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩]; rfl
      have hmem_rz : MemLp (fun x => selectRZ x (dtW t x)) 2 (pipeMeasure Lz) :=
        hmem_dt.mono ((hsel_m.comp_aemeasurable (measurable_id.aemeasurable.prodMk hmem_dt.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable)
          (ae_of_all _ fun x => selectRZ_norm x _)
      rw [normL2Pipe_sq_eq_integral hmem_rz]
      apply integral_congr_ae
      filter_upwards [hdt_ae t htm] with x hx
      rw [hx]
    · rw [hG_sq]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hTm.2)⟩
      let ft : Space3 → Space3 := fun x => alongWithin Tmax Tdirection (fun p => w p.1 p.2) (t, x)
      have hft_c : ContDiffOn ℝ ∞ ft closedPipe :=
        (alongWithin_smooth hw_c Tdirection).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hft_ae : dtW t =ᵐ[pipeMeasure Lz] ft := by
        filter_upwards [hdt_ae t htm, ae_restrict_mem (fund_measurable Lz)] with x h1 hx
        rw [h1]; exact (alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩).symm
      have hft_per : ∀ x ∈ PipeOpen, ft (shiftZ Lz x) = ft x := fun x hx => by
        dsimp only [ft]
        rw [alongWithin_eq_along (p := (t, shiftZ Lz x)) ⟨htm, shiftZ_mem_open hx⟩,
          alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩]
        exact tested_periodic (some Tdirection) (fun s hsm y => by
          dsimp only; unfold w fluctuation nonZeroAxialR; rw [(hreg s hsm.1 hsm.2).2.1 y]; rfl) htm x
      have hcongr : normGradL2Pipe Lz (dtW t) = normGradL2Pipe Lz ft := by
        unfold normGradL2Pipe; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        let gi : Space3 → Space3 := fun x => fderivWithin ℝ ft closedPipe x (basis3 i)
        have hgi_c : ContinuousOn gi closedPipe :=
          ((hft_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have hge : ∀ x ∈ PipeOpen, partial3 i ft x = gi x := fun x hx => by
          unfold gi partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have hcl := real_vector_classical hL hft_c.continuousOn ((hft_c.mono open_sub_closed).differentiableOn (by simp))
          hgi_c (fun x hx => hge x hx) hft_per
        have hcl' : HasWeakDerivPipe Lz i (dtW t) gi :=
          hasWeakDerivPipe_congr_ae hcl hft_ae.symm Filter.EventuallyEq.rfl
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl'),
          normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl)]
      rw [hcongr, normGradL2Pipe_eq_classical hL hft_c hft_per]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev : timeSlice (tested (some Tdirection) (fun p => w p.1 p.2)) t =ᶠ[𝓝 x] ft := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
        exact (alongWithin_eq_along (p := (t, y)) ⟨htm, hy⟩).symm
      unfold partial3
      rw [hev.fderiv_eq (𝕜 := ℝ)]
  -- Initial bound near `t = 0`: `∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, normL2Pipe Lz (dtW t) ≤ (8 + 3 * C_pde) * normH3Pipe Lz u₀ + ε`
  have hinit_bd : h_LinfL2 0 ≤ 3 * C_pde * normH3Pipe Lz u₀ := by
    have hu1 : normH3Pipe Lz u₀ ≤ 1 := hu_le_nu.trans hν1
    have hu0 : 0 ≤ normH3Pipe Lz u₀ := Real.sqrt_nonneg _
    have hsq : normH3Pipe Lz u₀ ^ 2 ≤ normH3Pipe Lz u₀ := by nlinarith
    exact h_init.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hH2_u0_le : normH2Pipe Lz (u 0) ≤ normH3Pipe Lz u₀ := by
    have hu0_eq : u 0 =ᵐ[pipeMeasure Lz] u₀ := hs.2.2.1
    have hw_eq (i : Fin 3) : weakDerivPipe Lz i (u 0) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i u₀ := by
      have h1 : HasWeakDerivPipe Lz i u₀ (weakDerivPipe Lz i u₀) := by
        obtain ⟨g, hg⟩ := hu3.1.1.2 i; unfold weakDerivPipe; rw [dif_pos ⟨g, hg⟩]; exact Classical.choose_spec ⟨g, hg⟩
      have h2 : HasWeakDerivPipe Lz i (u 0) (weakDerivPipe Lz i u₀) :=
        hasWeakDerivPipe_congr_ae h1 hu0_eq.symm Filter.EventuallyEq.rfl
      exact real_weakDerivPipe_eq_ae hL h2
    have hw2_eq (i j : Fin 3) :
        weakDerivPipe Lz i (weakDerivPipe Lz j (u 0)) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i (weakDerivPipe Lz j u₀) := by
      have h1 : HasWeakDerivPipe Lz i (weakDerivPipe Lz j u₀) (weakDerivPipe Lz i (weakDerivPipe Lz j u₀)) := by
        obtain ⟨g, hg⟩ := (hu3.1.2 j).2 i
        exact hasWeakDerivPipe_congr_ae hg Filter.EventuallyEq.rfl (real_weakDerivPipe_eq_ae hL hg).symm
      have h2 : HasWeakDerivPipe Lz i (weakDerivPipe Lz j (u 0)) (weakDerivPipe Lz i (weakDerivPipe Lz j u₀)) :=
        hasWeakDerivPipe_congr_ae h1 (hw_eq j).symm Filter.EventuallyEq.rfl
      exact real_weakDerivPipe_eq_ae hL h2
    have heq : normH2Pipe Lz (u 0) = normH2Pipe Lz u₀ := by
      unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
      congr 1; refine congrArg₂ (· + ·) ?_ ?_
      · congr 1; congr 1; refine congrArg₂ (· + ·) ?_ ?_
        · rw [normL2Pipe_congr_ae hu0_eq]
        · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [normL2Pipe_congr_ae (hw_eq i)]
      · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [normL2Pipe_congr_ae (hw2_eq i j)]
    rw [heq]; exact normH2Pipe_le_normH3Pipe u₀
  have hdt_small : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, δ ≤ T / 2 ∧
      ∀ t ∈ Ioo (0 : ℝ) δ, normL2Pipe Lz (dtW t) ≤ (8 + 3 * C_pde) * normH3Pipe Lz u₀ + ε := by
    intro ε hε
    obtain ⟨δ1, hδ1, hH2_d⟩ := hH2_cont 0 le_rfl (hTm.1.trans hTm.2) (ε / 16) (by linarith)
    have hLinf_0 := Metric.continuousWithinAt_iff.mp (h_Linf_cont 0 ⟨le_rfl, hTm.1.trans hTm.2⟩) (ε / 2) (by linarith)
    obtain ⟨δ2, hδ2, hLinf_d⟩ := hLinf_0
    have hexp_0 := Metric.continuousAt_iff.mp
      ((by fun_prop : Continuous (fun s : ℝ => Real.exp (μ * s))).continuousAt (x := 0)) (1 / 7) (by norm_num)
    obtain ⟨δ3, hδ3, hexp_d⟩ := hexp_0
    set δ := min (T / 2) (min δ1 (min (δ2 / 2) δ3))
    have hδ : 0 < δ := lt_min (half_pos hTm.1) (lt_min hδ1 (lt_min (half_pos hδ2) hδ3))
    refine ⟨δ, hδ, min_le_left _ _, fun t ht => ?_⟩
    have ht_lt_T : t < T := ht.2.trans_le ((min_le_left _ _).trans (by linarith [hTm.1]))
    have ht_lt_Tm : t < Tmax := ht_lt_T.trans hTm.2
    have h2t_mem : 2 * t ∈ Ioo (0 : ℝ) Tmax := ⟨by linarith [ht.1], by linarith [ht.2.trans_le (min_le_left _ _), hTm.2]⟩
    have h1 := dt_fluctuation_normL2_le hL hν hν1 hμ hμ1 hs ⟨ht.1, ht_lt_Tm⟩
    have h2 : normL2Pipe Lz (forcingField Lz μ u t) ≤ h_LinfL2 (2 * t) :=
      hforce_pt (2 * t) h2t_mem t ⟨ht.1, by linarith [ht.1]⟩
    have h3 : h_LinfL2 (2 * t) ≤ h_LinfL2 0 + ε / 2 := by
      have hd : dist (2 * t) 0 < δ2 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [ht.1])]
        have := ht.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        linarith
      have hdiff := hLinf_d ⟨h2t_mem.1.le, h2t_mem.2⟩ hd
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith
    have h4 : normH2Pipe Lz (u t) ≤ normH3Pipe Lz u₀ + ε / 16 := by
      have hsub := normH2Pipe_le_add_sub hL (hH2_all t ht.1.le ht_lt_Tm) (hH2_all 0 le_rfl (hTm.1.trans hTm.2))
      have hd : |t - 0| < δ1 := by
        rw [sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hdiff := hH2_d t ht.1.le ht_lt_Tm hd
      linarith [hH2_u0_le]
    have h5 : Real.exp (μ * t) ≤ 8 / 7 := by
      have hd : dist t 0 < δ3 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hdiff := hexp_d hd
      simp only [Function.comp_apply, mul_zero, Real.exp_zero, Real.dist_eq, abs_lt] at hdiff
      linarith
    have h6 : 7 * Real.exp (μ * t) * normH2Pipe Lz (u t) ≤ 8 * normH3Pipe Lz u₀ + ε / 2 := by
      have h7e : 7 * Real.exp (μ * t) ≤ 8 := by linarith
      calc 7 * Real.exp (μ * t) * normH2Pipe Lz (u t)
          ≤ 8 * (normH3Pipe Lz u₀ + ε / 16) :=
            mul_le_mul h7e h4 (Real.sqrt_nonneg _) (by norm_num)
        _ = 8 * normH3Pipe Lz u₀ + ε / 2 := by ring
    linarith [h1, h2, h3, h6, hinit_bd]
  -- Construct strictly decreasing `b₀ : ℕ → ℝ` with `b₀ k → 0` and `normL2Pipe Lz (dtW (b₀ k)) ≤ K * a + 1 / (k + 1)`
  let K : ℝ := 8 + 3 * C_pde
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith
  have hδ_ex (k : ℕ) : ∃ δ > 0, δ ≤ T / 2 ∧ ∀ t ∈ Ioo (0 : ℝ) δ,
      normL2Pipe Lz (dtW t) ≤ K * normH3Pipe Lz u₀ + 1 / ((k : ℝ) + 1) :=
    hdt_small (1 / ((k : ℝ) + 1)) (by positivity)
  choose δ_seq hδ_pos hδ_le hδ_bd using hδ_ex
  let b₀ : ℕ → ℝ := Nat.rec (min (T / 2) (δ_seq 0 / 2))
    fun k prev => min (prev / 2) (min (T / ((k : ℝ) + 3)) (δ_seq (k + 1) / 2))
  have hb₀_pos : ∀ k, 0 < b₀ k := fun k => by
    induction k with
    | zero => exact lt_min (half_pos hTm.1) (half_pos (hδ_pos 0))
    | succ k ih => exact lt_min (half_pos ih) (lt_min (div_pos hTm.1 (by positivity)) (half_pos (hδ_pos (k + 1))))
  have hb₀_anti : StrictAnti b₀ := strictAnti_nat_of_succ_lt fun k => by
    have h1 : b₀ (k + 1) ≤ b₀ k / 2 := min_le_left _ _
    linarith [hb₀_pos k]
  have hb₀_lt_δ : ∀ k, b₀ k < δ_seq k := fun k => by
    cases k with
    | zero =>
      have h1 : b₀ 0 ≤ δ_seq 0 / 2 := min_le_right _ _
      linarith [hδ_pos 0]
    | succ k =>
      have h1 : b₀ (k + 1) ≤ δ_seq (k + 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hδ_pos (k + 1)]
  have hb₀_le_T : ∀ k, b₀ k ≤ T / ((k : ℝ) + 2) := fun k => by
    cases k with
    | zero => simpa [b₀] using min_le_left (T / 2) (δ_seq 0 / 2)
    | succ k =>
      have h1 : b₀ (k + 1) ≤ T / ((k : ℝ) + 3) := (min_le_right _ _).trans (min_le_left _ _)
      have heq : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      rwa [heq]
  have hb₀_tend : Tendsto b₀ atTop (𝓝 0) := by
    refine squeeze_zero (fun k => (hb₀_pos k).le) hb₀_le_T ?_
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using hinv.const_mul T
  -- Extract convergent subsequence `φ` of `normL2Pipe Lz (dtW (b₀ k)) ^ 2`
  let M_i : ℝ := (K * normH3Pipe Lz u₀ + 1) ^ 2
  have hb₀_mem : ∀ k, normL2Pipe Lz (dtW (b₀ k)) ^ 2 ∈ Icc (0 : ℝ) M_i := fun k => by
    have h1 := hδ_bd k (b₀ k) ⟨hb₀_pos k, hb₀_lt_δ k⟩
    have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact ⟨sq_nonneg _, pow_le_pow_left₀ ENNReal.toReal_nonneg (h1.trans (add_le_add le_rfl h2)) 2⟩
  obtain ⟨i_lim, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hb₀_mem
  have hi_le : i_lim ≤ K ^ 2 * normH3Pipe Lz u₀ ^ 2 := by
    have hlim_ub : Tendsto (fun j : ℕ => (K * normH3Pipe Lz u₀ + 1 / ((φ j : ℝ) + 1)) ^ 2) atTop
        (𝓝 ((K * normH3Pipe Lz u₀ + 0) ^ 2)) := by
      have hinv : Tendsto (fun j : ℕ => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      exact (tendsto_const_nhds.add hinv).pow 2
    rw [add_zero, mul_pow] at hlim_ub
    exact le_of_tendsto_of_tendsto' hφ_tend hlim_ub fun j =>
      pow_le_pow_left₀ ENNReal.toReal_nonneg (hδ_bd (φ j) (b₀ (φ j)) ⟨hb₀_pos _, hb₀_lt_δ _⟩) 2
  -- Energy inequality on ANY `[b, c] ⊆ (0, T]` using `kinetic_equation` + `time_lift`!
  let F_en : ℝ := 2 * μ * dtv_L2 ^ 2 + 2 * dtvrz_L2 ^ 2 + 2 * ‖dF‖ * dtv_L2
  have henergy_bc (b c : ℝ) (hb : 0 < b) (hbc : b ≤ c) (hcT : c ≤ T) :
      normL2Pipe Lz (dtW c) ^ 2 + 2 * ν * (∫ t in Ioo b c, normGradL2Pipe Lz (dtW t) ^ 2) ≤
        normL2Pipe Lz (dtW b) ^ 2 + F_en := by
    obtain ⟨s, hlaw, hi, hf, hv_le, hh_le, hrz_le, hG_eq⟩ := hslab_bounds b c hb hbc hcT
    obtain ⟨heq, htime, hskew, hlap, hgrad⟩ :=
      kinetic_equation (μ := μ) hL hs hTm.2 (some Tdirection) (by simp [axialOrTemporal, Tdirection]) hlaw
    have hid := kinetic_identity s heq htime hskew hlap hgrad
    have hlift : inner ℝ s.lift s.v ≤ (1 / 2 : ℝ) * dtvrz_L2 ^ 2 :=
      (time_lift s.initial s.final s.v s.dt s.lap s.adv s.lift s.gradP s.h s.G hlaw).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hrz_le 2) (by norm_num))
    have hh' : inner ℝ s.h s.v ≤ ‖dF‖ * dtv_L2 :=
      (real_inner_le_norm s.h s.v).trans (mul_le_mul hh_le hv_le (norm_nonneg _) (norm_nonneg _))
    have hv2 : μ * ‖s.v‖ ^ 2 ≤ μ * dtv_L2 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_le 2) hμ
    rw [hi, hf, hG_eq] at hid
    dsimp only [F_en]
    linarith only [hid, hlift, hh', hv2]
  -- Deduce `(fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T` is bounded above!
  have hbdd_dt : BddAbove ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T) := by
    refine ⟨Real.sqrt (M_i + F_en), ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨j, hj⟩ := (hb₀_tend.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds hc.1) |>.exists
    have he := henergy_bc (b₀ (φ j)) c (hb₀_pos _) hj.le hc.2.le
    have hG_nn : 0 ≤ 2 * ν * ∫ t in Ioo (b₀ (φ j)) c, normGradL2Pipe Lz (dtW t) ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    have hbi := (hb₀_mem (φ j)).2
    exact Real.le_sqrt_of_sq_le (by linarith)
  -- Deduce `normGradL2Pipe Lz (dtW ·)` is `MemLp 2` on `Ioo 0 T` by monotone convergence!
  have hgrad_dt_cont : ContinuousOn (fun t => normGradL2Pipe Lz (dtW t)) (Ioo 0 Tmax) := by
    have heq : ∀ t ∈ Ioo (0 : ℝ) Tmax, normGradL2Pipe Lz (dtW t) =
        Real.sqrt (∫ x, ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) (alongWithin Tmax Tdirection (fun p => w p.1 p.2)) (t, x)‖ ^ 2 ∂pipeMeasure Lz) := by
      intro t htm
      let ft : Space3 → Space3 := fun x => alongWithin Tmax Tdirection (fun p => w p.1 p.2) (t, x)
      have hft_c : ContDiffOn ℝ ∞ ft closedPipe :=
        (alongWithin_smooth hw_c Tdirection).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htm, hx⟩)
      have hft_ae : dtW t =ᵐ[pipeMeasure Lz] ft := by
        filter_upwards [hdt_ae t htm, ae_restrict_mem (fund_measurable Lz)] with x h1 hx
        rw [h1]; exact (alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩).symm
      have hft_per : ∀ x ∈ PipeOpen, ft (shiftZ Lz x) = ft x := fun x hx => by
        dsimp only [ft]
        rw [alongWithin_eq_along (p := (t, shiftZ Lz x)) ⟨htm, shiftZ_mem_open hx⟩,
          alongWithin_eq_along (p := (t, x)) ⟨htm, hx⟩]
        exact tested_periodic (some Tdirection) (fun s hsm y => by
          dsimp only; unfold w fluctuation nonZeroAxialR; rw [(hreg s hsm.1 hsm.2).2.1 y]; rfl) htm x
      have hcongr : normGradL2Pipe Lz (dtW t) = normGradL2Pipe Lz ft := by
        unfold normGradL2Pipe; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        let gi : Space3 → Space3 := fun x => fderivWithin ℝ ft closedPipe x (basis3 i)
        have hgi_c : ContinuousOn gi closedPipe :=
          ((hft_c.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
        have hge : ∀ x ∈ PipeOpen, partial3 i ft x = gi x := fun x hx => by
          unfold gi partial3
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
        have hcl := real_vector_classical hL hft_c.continuousOn ((hft_c.mono open_sub_closed).differentiableOn (by simp))
          hgi_c (fun x hx => hge x hx) hft_per
        have hcl' : HasWeakDerivPipe Lz i (dtW t) gi :=
          hasWeakDerivPipe_congr_ae hcl hft_ae.symm Filter.EventuallyEq.rfl
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl'),
          normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl)]
      rw [hcongr]
      have hnn : 0 ≤ normGradL2Pipe Lz ft := Real.sqrt_nonneg _
      rw [← Real.sqrt_sq hnn, normGradL2Pipe_eq_classical hL hft_c hft_per]
      congr 1; apply integral_congr_ae
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩,
        ← axis_slice ((alongWithin_smooth hw_c Tdirection).mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨htm, hx.1⟩ i]
      rfl
    refine ContinuousOn.congr ?_ heq
    apply ContinuousOn.sqrt
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro tn t0 hlim
    obtain ⟨a1, b1, ha1, hb1, ha1_lt, hb1_lt⟩ : ∃ a1 b1 : ℝ, 0 < a1 ∧ b1 < Tmax ∧ a1 < t0.1 ∧ t0.1 < b1 :=
      ⟨t0.1 / 2, (t0.1 + Tmax) / 2, half_pos t0.2.1, by linarith [t0.2.2], by linarith [t0.2.1], by linarith [t0.2.2]⟩
    have hsub : Icc a1 b1 ×ˢ closedPipe ⊆ closedTube Tmax :=
      Set.prod_mono (fun s hs' => ⟨ha1.trans_le hs'.1, hs'.2.trans_lt hb1⟩) Set.Subset.rfl
    let Fg : ℝ × Space3 → ℝ := fun p => ∑ i : Fin 3, ‖alongWithin Tmax (axisDir i) (alongWithin Tmax Tdirection (fun q => w q.1 q.2)) p‖ ^ 2
    have hFg_c : ContinuousOn Fg (Icc a1 b1 ×ˢ closedPipe) :=
      continuousOn_finsetSum _ fun i _ => ((alongWithin_smooth (alongWithin_smooth hw_c Tdirection) (axisDir i)).continuousOn.mono hsub).norm.pow 2
    obtain ⟨M, hM⟩ := (slabBox_compact a1 b1 Lz).exists_bound_of_continuousOn
      (hFg_c.mono (Set.prod_mono Set.Subset.rfl Set.inter_subset_left))
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hlim_val : Tendsto (fun n => (tn n).1) atTop (𝓝 t0.1) := continuous_subtype_val.continuousAt.tendsto.comp hlim
    have hev : ∀ᶠ n in atTop, (tn n).1 ∈ Icc a1 b1 :=
      (hlim_val.eventually (Ioo_mem_nhds ha1_lt hb1_lt)).mono fun _ h => Ioo_subset_Icc_self h
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hev] with n hn
      have hsc := hFg_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hn, hx⟩)
      exact (hsc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [hev] with n hn
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM ((tn n).1, x) ⟨hn, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hcont_t := hFg_c.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs' => ⟨hs', open_sub_closed hx.1⟩)
      exact (hcont_t.continuousAt (Icc_mem_nhds ha1_lt hb1_lt)).tendsto.comp hlim_val
  have hgrad_dt_sq_int : IntegrableOn (fun t => normGradL2Pipe Lz (dtW t) ^ 2) (Ioo 0 T) := by
    have hmeas : AEStronglyMeasurable (fun t => normGradL2Pipe Lz (dtW t) ^ 2) (volume.restrict (Ioo 0 T)) :=
      ((hgrad_dt_cont.mono (Ioo_subset_Ioo le_rfl hTm.2.le)).pow 2).aestronglyMeasurable measurableSet_Ioo
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    -- Write `Ioo 0 T` as increasing union of `Ioo (b₀ (φ j)) T`
    let g_e (j : ℕ) (t : ℝ) : ℝ≥0∞ := (Ioo (b₀ (φ j)) T).indicator (fun s => ENNReal.ofReal (normGradL2Pipe Lz (dtW s) ^ 2)) t
    have hmono_g : Monotone g_e := fun j1 j2 hj t => by
      dsimp only [g_e]
      by_cases h1 : t ∈ Ioo (b₀ (φ j1)) T
      · have h2 : t ∈ Ioo (b₀ (φ j2)) T := ⟨(hb₀_anti.antitone (hφ_mono.monotone hj)).trans_lt h1.1, h1.2⟩
        rw [indicator_of_mem h1, indicator_of_mem h2]
      · rw [indicator_of_notMem h1]; exact bot_le
    have hsup_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ENNReal.ofReal (normGradL2Pipe Lz (dtW t) ^ 2) = ⨆ j, g_e j t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply le_antisymm
      · obtain ⟨j, hj⟩ := (hb₀_tend.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds ht.1) |>.exists
        have hmem : t ∈ Ioo (b₀ (φ j)) T := ⟨hj, ht.2⟩
        have heq_g : ENNReal.ofReal (normGradL2Pipe Lz (dtW t) ^ 2) = g_e j t := by
          dsimp only [g_e]
          exact (indicator_of_mem hmem (fun s => ENNReal.ofReal (normGradL2Pipe Lz (dtW s) ^ 2))).symm
        exact heq_g.le.trans (le_iSup (fun k => g_e k t) j)
      · exact iSup_le fun j => indicator_le_self _ _ _
    have hl_eq : (∫⁻ t in Ioo 0 T, ENNReal.ofReal (normGradL2Pipe Lz (dtW t) ^ 2)) =
        ⨆ j, ∫⁻ t in Ioo 0 T, g_e j t := by
      rw [lintegral_congr_ae hsup_eq,
        lintegral_iSup' (fun j => hmeas.aemeasurable.ennreal_ofReal.indicator measurableSet_Ioo)
          (ae_of_all _ fun t _ _ hj => hmono_g hj t)]
    rw [hl_eq]
    have hbound_j (j : ℕ) : (∫⁻ t in Ioo 0 T, g_e j t) ≤ ENNReal.ofReal ((M_i + F_en) / (2 * ν)) := by
      have hb_leT : b₀ (φ j) ≤ T := (hb₀_le_T (φ j)).trans (div_le_self hTm.1.le (by linarith))
      have hge_int : IntegrableOn (fun t => normGradL2Pipe Lz (dtW t) ^ 2) (Ioo (b₀ (φ j)) T) := by
        have hcont_g : ContinuousOn (fun t => normGradL2Pipe Lz (dtW t) ^ 2) (Icc (b₀ (φ j)) T) :=
          (hgrad_dt_cont.pow 2).mono (Icc_subset_Ioo (hb₀_pos _) hTm.2)
        exact hcont_g.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have he1 : (∫⁻ t in Ioo 0 T, g_e j t) = ENNReal.ofReal (∫ t in Ioo (b₀ (φ j)) T, normGradL2Pipe Lz (dtW t) ^ 2) := by
        rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo (hb₀_pos _).le le_rfl),
          ← ofReal_integral_eq_lintegral_ofReal hge_int (ae_of_all _ fun _ => sq_nonneg _)]
      rw [he1]
      apply ENNReal.ofReal_le_ofReal
      have he := henergy_bc (b₀ (φ j)) T (hb₀_pos _) hb_leT le_rfl
      have hbi := (hb₀_mem (φ j)).2
      rw [le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (normL2Pipe Lz (dtW T))]
    exact (iSup_le hbound_j).trans_lt ENNReal.ofReal_lt_top
  have hgrad_dt_memLp : MemLp (fun t => normGradL2Pipe Lz (dtW t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (memLp_two_iff_integrable_sq_norm ((hgrad_dt_cont.mono (Ioo_subset_Ioo le_rfl hTm.2.le)).aestronglyMeasurable measurableSet_Ioo)).mpr
      (hgrad_dt_sq_int.congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs, sq_abs]))
  -- Build sequence `t : ℕ → KineticSlab ν μ` on `[b₀ (φ j), T]`
  have hb_t_le (j : ℕ) : b₀ (φ j) ≤ T := (hb₀_le_T (φ j)).trans (div_le_self hTm.1.le (by linarith))
  choose t ht_law ht_i _ ht_v ht_h ht_rz ht_G using fun j => hslab_bounds (b₀ (φ j)) T (hb₀_pos (φ j)) (hb_t_le j) le_rfl
  -- Build sequence `s : ℕ → KineticSlab ν μ` approaching `dtv_LinfL2`
  have hne_dt : ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T).Nonempty :=
    ⟨normL2Pipe Lz (dtW (T / 2)), T / 2, ⟨half_pos hTm.1, half_lt_self hTm.1⟩, rfl⟩
  have hc_ex (j : ℕ) : ∃ c ∈ Ioo (0 : ℝ) T, dtv_LinfL2 - 1 / ((j : ℝ) + 1) < normL2Pipe Lz (dtW c) := by
    have hlt : dtv_LinfL2 - 1 / ((j : ℝ) + 1) < dtv_LinfL2 := by linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨c, hc, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne_dt hlt
    exact ⟨c, hc, hgt⟩
  choose c_s hc_s_mem hc_s_gt using hc_ex
  have hm_ex (j : ℕ) : ∃ m : ℕ, j ≤ m ∧ b₀ (φ m) ≤ c_s j := by
    have hev := (hb₀_tend.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds (hc_s_mem j).1)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨max j N, le_max_left j N, (hN (max j N) (le_max_right j N)).le⟩
  choose m_s hm_ge hm_le using hm_ex
  choose s hs_law hs_i hs_f hs_v hs_h hs_rz _ using fun j =>
    hslab_bounds (b₀ (φ (m_s j))) (c_s j) (hb₀_pos _) (hm_le j) (hc_s_mem j).2.le
  have hY_le : dtv_LinfL2 ^ 2 + ν * grad_dtv_L2 ^ 2 ≤ 2 * (dtv_LinfL2 ^ 2 + ν * grad_dtv_L2 ^ 2) := by
    have : 0 ≤ dtv_LinfL2 ^ 2 + ν * grad_dtv_L2 ^ 2 := by positivity
    linarith
  refine ⟨hbdd_dt, hgrad_dt_memLp, K, s, t, dtv_LinfL2 ^ 2, grad_dtv_L2 ^ 2, hK1, hC, by simp, ?_, ?_, hY_le, ?_⟩
  · -- `(s j).final ^ 2 → dtv_LinfL2 ^ 2`
    simp_rw [hs_f]
    have hlim : Tendsto (fun j => normL2Pipe Lz (dtW (c_s j))) atTop (𝓝 dtv_LinfL2) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by
          have hinv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
            simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub hinv)
        tendsto_const_nhds
        (fun j => (hc_s_gt j).le)
        (fun j => le_csSup hbdd_dt ⟨c_s j, hc_s_mem j, rfl⟩)
    exact hlim.pow 2
  · -- `‖(t j).G‖ ^ 2 → grad_dtv_L2 ^ 2`
    simp_rw [ht_G]
    rw [timeL2_sq_eq_integral hgrad_dt_memLp]
    exact tendsto_setIntegral_Ioo_left hTm.1 hgrad_dt_sq_int (fun j => hb₀_pos _) hb_t_le
      (hb₀_tend.comp hφ_mono.tendsto_atTop)
  · intro seq hseq
    rcases hseq with rfl | rfl
    · refine ⟨i_lim, hi_le, ?_, fun j => ⟨hs_law j, hs_v j, hs_h j, fun _ => ?_⟩⟩
      · simp_rw [hs_i]
        have hm_tend : Tendsto m_s atTop atTop := tendsto_atTop_mono hm_ge tendsto_id
        exact hφ_tend.comp hm_tend
      · have h1 := pow_le_pow_left₀ (slabRZNorm_nonneg _) (hs_rz j) 2
        linarith [sq_nonneg dtvrz_L2]
    · refine ⟨i_lim, hi_le, ?_, fun j => ⟨ht_law j, ht_v j, ht_h j, fun _ => ?_⟩⟩
      · simp_rw [ht_i]; exact hφ_tend
      · have h1 := pow_le_pow_left₀ (slabRZNorm_nonneg _) (ht_rz j) 2
        linarith [sq_nonneg dtvrz_L2]

end PipePoiseuille
