-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LowSobolev

/-!
# Elementary 3D Agmon Inequality on the Periodic Pipe (`H¹₀ ∩ H² ↪ L^∞`)

Proves `normLinfPipe Lz w ^ 2 ≤ agmonConst Lz * (normGradL2Pipe Lz w * normH2Pipe Lz w)`
for smooth `Lz`-periodic vector fields `w` on `closedPipe` with `w|_{∂D} = 0` and zero axial
mean, by scaling the 2nd-order Taylor inscribed box `Q_δ = (1 - δ) x + δ Q` with
`δ = ‖∇w‖_{L²} / ‖w‖_{H²} ∈ (0, 1]` and applying `pipe_L6_of_H1_zero` to the 0th-order term.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-- Explicit constant for the 3D Agmon inequality on `PipeFund Lz`. -/
def agmonConst (Lz : ℝ) : ℝ :=
  let R := max (3 / 2 : ℝ) (Lz / 2)
  let A := Lz ^ (-(1 / 6 : ℝ)) * (4 + Lz⁻¹) * (1 + Lz) + 3 * R * Lz ^ (-(1 / 2 : ℝ))
  let B := 18 * R ^ 2 * Lz ^ (-(1 / 2 : ℝ))
  (A + B) ^ 2

private lemma coord3_cont' (i : Fin 3) : Continuous (fun y : Space3 => y i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

private lemma open_box_vol' {a0 b0 a1 b1 a2 b2 : ℝ} (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    volume { q : Space3 | q 0 ∈ Ioo a0 b0 ∧ q 1 ∈ Ioo a1 b1 ∧ q 2 ∈ Ioo a2 b2 } =
      ENNReal.ofReal ((b0 - a0) * (b1 - a1) * (b2 - a2)) := by
  let e : Space3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpre : e ⁻¹' (Set.univ.pi ![Ioo a0 b0, Ioo a1 b1, Ioo a2 b2]) =
      { q : Space3 | q 0 ∈ Ioo a0 b0 ∧ q 1 ∈ Ioo a1 b1 ∧ q 2 ∈ Ioo a2 b2 } := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> simpa using ‹_›
  rw [← hpre, hmp.measure_preimage_emb e.measurableEmbedding, MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.volume_Ioo]
  rw [ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)),
    ENNReal.ofReal_mul (sub_nonneg.mpr h0)]

private lemma pipeOpen_conv' : Convex ℝ PipeOpen := by
  have hball : PipeOpen = (fun y : Space3 => mkSpace2 (y 0) (y 1)) ⁻¹' Metric.ball (0 : Space2) 1 := by
    ext y
    simp only [PipeOpen, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, mkSpace2, WithLp.equiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    constructor
    · intro h; exact (Real.sqrt_lt_sqrt (by positivity) h).trans_eq Real.sqrt_one
    · intro h
      have h1 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide)
      rwa [Real.sq_sqrt (by positivity), one_pow] at h1
  rw [hball]
  let L : Space3 →ₗ[ℝ] Space2 :=
    { toFun := fun y => mkSpace2 (y 0) (y 1)
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mkSpace2]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mkSpace2] }
  exact (convex_ball (0 : Space2) 1).linear_preimage L

private lemma periodic_shift_eq {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → ℝ}
    (hf : ContinuousOn f closedPipe) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) (a : ℝ) :
    ∫ x in {y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz)}, f x =
      ∫ x in PipeFund Lz, f x := by
  let S_a : Set Space3 := {y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz)}
  let D : Set Horizontal := {xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 < 1}
  have hasm_c : Continuous assemble := by
    have he : (assemble : Horizontal × ℝ → Space3) = fun q => mkSpace3 (q.1 0) (q.1 1) q.2 :=
      funext fun q => assemble_point q.1 q.2
    rw [he]
    have he2 : (fun q : Horizontal × ℝ => mkSpace3 (q.1 0) (q.1 1) q.2) =
        fun q => q.1 0 • basis3 0 + q.1 1 • basis3 1 + q.2 • basis3 2 := by
      funext q; ext i; fin_cases i <;> simp [mkSpace3, basis3]
    rw [he2]; fun_prop
  have hpre_a : assemble ⁻¹' S_a = D ×ˢ Ioo a (a + Lz) := by
    ext ⟨xh, z⟩; simp [S_a, D, PipeOpen, assemble_point, mkSpace3]
  have hpre_0 : assemble ⁻¹' PipeFund Lz = D ×ˢ Ioo 0 Lz := by
    ext ⟨xh, z⟩; simp [PipeFund, D, assemble_point, mkSpace3]
  have hconv (T : Set Space3) (U : Set (Horizontal × ℝ)) (hpre : assemble ⁻¹' T = U) :
      ∫ x in T, f x = ∫ q in U, f (assemble q) := by
    have hmp : MeasurePreserving assemble (volume.restrict U) (volume.restrict T) := by
      rw [← hpre]; exact assemble_preserving.restrict_preimage_emb assemble.measurableEmbedding T
    rw [← hmp.integral_comp' (g := f)]
  rw [hconv S_a (D ×ˢ Ioo a (a + Lz)) hpre_a, hconv (PipeFund Lz) (D ×ˢ Ioo 0 Lz) hpre_0]
  have hD_comp : IsCompact {xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 ≤ 1} := by
    refine (isCompact_closedBall (0 : Horizontal) 1).of_isClosed_subset
      (isClosed_le (by fun_prop : Continuous fun xh : Horizontal => xh 0 ^ 2 + xh 1 ^ 2) continuous_const) ?_
    intro xh hxh
    change xh 0 ^ 2 + xh 1 ^ 2 ≤ 1 at hxh
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i
    · change ‖xh 0‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hxh, sq_nonneg (xh 1)]
    · change ‖xh 1‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hxh, sq_nonneg (xh 0)]
  have hbox_int (c : ℝ) : IntegrableOn (fun q : Horizontal × ℝ => f (assemble q)) (D ×ˢ Ioo c (c + Lz)) := by
    let K := {xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 ≤ 1} ×ˢ Icc c (c + Lz)
    have hcont : ContinuousOn (fun q : Horizontal × ℝ => f (assemble q)) K :=
      hf.comp hasm_c.continuousOn fun ⟨xh, z⟩ hq => by
        change (assemble (xh, z)) 0 ^ 2 + (assemble (xh, z)) 1 ^ 2 ≤ 1
        simpa [assemble_point, mkSpace3] using hq.1
    exact (hcont.integrableOn_compact (hD_comp.prod isCompact_Icc)).mono_set
      (Set.prod_mono (fun _ (h : _ < 1) => le_of_lt h) Ioo_subset_Icc_self)
  have hint_a := hbox_int a
  have hint_0 : IntegrableOn (fun q : Horizontal × ℝ => f (assemble q)) (D ×ˢ Ioo 0 Lz) := by
    simpa [zero_add] using hbox_int 0
  have hprod (c : ℝ) : volume.restrict (D ×ˢ Ioo c (c + Lz)) =
      (volume.restrict D).prod (volume.restrict (Ioo c (c + Lz))) := by
    rw [Measure.prod_restrict]; rfl
  rw [IntegrableOn, hprod a] at hint_a
  have hprod0 : volume.restrict (D ×ˢ Ioo 0 Lz) =
      (volume.restrict D).prod (volume.restrict (Ioo 0 Lz)) := by
    rw [Measure.prod_restrict]; rfl
  rw [IntegrableOn, hprod0] at hint_0
  change ∫ q, f (assemble q) ∂volume.restrict (D ×ˢ Ioo a (a + Lz)) =
    ∫ q, f (assemble q) ∂volume.restrict (D ×ˢ Ioo 0 Lz)
  rw [hprod a, hprod0, integral_prod _ hint_a, integral_prod _ hint_0]
  have hD_meas : MeasurableSet D :=
    (isOpen_lt (by fun_prop : Continuous fun xh : Horizontal => xh 0 ^ 2 + xh 1 ^ 2) continuous_const).measurableSet
  refine setIntegral_congr_fun hD_meas fun xh hxh => ?_
  have hper_z : Function.Periodic (fun z => f (assemble (xh, z))) Lz := fun z => by
    dsimp only
    have hsh : assemble (xh, z + Lz) = shiftZ Lz (assemble (xh, z)) := by
      ext i; fin_cases i <;> simp [assemble_point, shiftZ, mkSpace3]
    rw [hsh]; exact hp (assemble (xh, z)) (by change (assemble (xh, z)) 0 ^ 2 + (assemble (xh, z)) 1 ^ 2 < 1; simpa [assemble_point, mkSpace3] using (show xh 0 ^ 2 + xh 1 ^ 2 < 1 from hxh))
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + Lz),
    ← intervalIntegral.integral_of_le hL.le]
  simpa [zero_add] using hper_z.intervalIntegral_add_eq a 0

/-- Elementary Hölder `L¹ ≤ (vol)^{5/6} L⁶` on a finite-measure subset `S` using `eLpNorm` comparison. -/
private lemma setIntegral_norm_le_vol_rpow_mul_L6 {Lz a : ℝ} (hL : 0 < Lz) {S : Set Space3}
    (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ { y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz) })
    {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hfp : ∀ y ∈ PipeOpen, f (shiftZ Lz y) = f y) :
    ∫ y in S, ‖f y‖ ≤ (volume.real S) ^ (5 / 6 : ℝ) * normLpPipe Lz 6 f := by
  let S_a : Set Space3 := { y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz) }
  have hS_fin : volume S ≠ ⊤ := by
    have hsub_box : S ⊆ { y : Space3 | y 0 ∈ Ioo (-1) 1 ∧ y 1 ∈ Ioo (-1) 1 ∧ y 2 ∈ Ioo a (a + Lz) } :=
      fun y hy => by
        have h' := hS_sub hy
        have hopen : y 0 ^ 2 + y 1 ^ 2 < 1 := h'.1
        exact ⟨⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 1)]⟩,
          ⟨by nlinarith [sq_nonneg (y 0)], by nlinarith [sq_nonneg (y 0)]⟩, h'.2⟩
    have hvol := open_box_vol' (a0 := (-1 : ℝ)) (b0 := 1) (a1 := (-1 : ℝ)) (b1 := 1)
      (a2 := a) (b2 := a + Lz) (by norm_num) (by norm_num) (by linarith)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub_box).trans hvol.le)
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin.lt_top⟩
  have hf_meas : AEStronglyMeasurable f (volume.restrict S) :=
    (hf.continuousOn.mono fun y hy => open_sub_closed (hS_sub hy).1).aestronglyMeasurable hS_meas
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞)) (q := 6)
    (by norm_num) hf_meas (μ := volume.restrict S)
  -- Convert `eLpNorm f 1` to `∫ y in S, ‖f y‖`, `volume.restrict S univ` to `volume.real S`, and `eLpNorm f 6` to `normLpPipe Lz 6 f`
  have hSa_c : ContinuousOn (fun y => ‖f y‖ ^ 6) closedPipe := hf.continuousOn.norm.pow 6
  have hK_a : IsCompact (closedPipe ∩ { y : Space3 | y 2 ∈ Icc a (a + Lz) }) := by
    refine (isCompact_closedBall (0 : Space3) (Real.sqrt (1 + (max |a| |a + Lz|) ^ 2))).of_isClosed_subset
      ((isClosed_le (by unfold radSq3; fun_prop : Continuous radSq3) continuous_const).inter
        (isClosed_Icc.preimage (coord3_cont' 2))) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h2 : |y 2| ≤ max |a| |a + Lz| := by
      rcases le_total 0 (y 2) with hnn | hnp
      · rw [abs_of_nonneg hnn]; exact (hy.2.2.trans (le_abs_self _)).trans (le_max_right _ _)
      · rw [abs_of_nonpos hnp]
        have : -y 2 ≤ |a| := by linarith [hy.2.1, neg_le_abs a]
        exact this.trans (le_max_left _ _)
    have h2sq : y 2 ^ 2 ≤ (max |a| |a + Lz|) ^ 2 := by nlinarith [abs_nonneg (y 2), sq_abs (y 2)]
    have hy1 : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := hy.1
    linarith
  have hSa_int6 : IntegrableOn (fun y => ‖f y‖ ^ 6) S_a :=
    ((hSa_c.mono Set.inter_subset_left).integrableOn_compact hK_a).mono_set
      (fun y hy => ⟨open_sub_closed hy.1, Ioo_subset_Icc_self hy.2⟩)
  have hSa_int1 : IntegrableOn (fun y => ‖f y‖) S_a :=
    ((hf.continuousOn.norm.mono Set.inter_subset_left).integrableOn_compact hK_a).mono_set
      (fun y hy => ⟨open_sub_closed hy.1, Ioo_subset_Icc_self hy.2⟩)
  have hS_int6 : IntegrableOn (fun y => ‖f y‖ ^ 6) S := hSa_int6.mono_set hS_sub
  have hS_int1 : IntegrableOn (fun y => ‖f y‖) S := hSa_int1.mono_set hS_sub
  have he1 : (eLpNorm f 1 (volume.restrict S)).toReal = ∫ y in S, ‖f y‖ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hlin := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => norm_nonneg (f y)) hS_int1.aestronglyMeasurable
    rw [hlin]; congr 1
    · apply lintegral_congr_ae; filter_upwards with y
      rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal]; simp [coe_nnnorm]
    · exact hf_meas
  have he6 : (eLpNorm f 6 (volume.restrict S)).toReal ≤ normLpPipe Lz 6 f := by
    have h60 : (6 : ℝ≥0∞) ≠ 0 := by norm_num
    have h6t : (6 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hpow_S : (eLpNorm f 6 (volume.restrict S)).toReal ^ 6 = ∫ y in S, ‖f y‖ ^ 6 := by
      rw [eLpNorm_eq_eLpNorm' h60 h6t]; unfold eLpNorm'
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 6, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
      have hlin := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => pow_nonneg (norm_nonneg (f y)) 6)
        hS_int6.aestronglyMeasurable
      rw [hlin]; congr 1
      · apply lintegral_congr_ae; filter_upwards with y
        rw [enorm_eq_nnnorm, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]; simp [coe_nnnorm]
      · exact hf_meas
    have hmono : ∫ y in S, ‖f y‖ ^ 6 ≤ ∫ y in S_a, ‖f y‖ ^ 6 :=
      setIntegral_mono_set hSa_int6 (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hS_sub)
    have hshift : ∫ y in S_a, ‖f y‖ ^ 6 = ∫ y in PipeFund Lz, ‖f y‖ ^ 6 :=
      periodic_shift_eq hL hSa_c (fun y hy => by change ‖f (shiftZ Lz y)‖ ^ 6 = ‖f y‖ ^ 6; rw [hfp y hy]) a
    have hpipe6 : ∫ y in PipeFund Lz, ‖f y‖ ^ 6 = normLpPipe Lz 6 f ^ 6 :=
      pipe_normLp_pow_eq_integral (p := 6) (by decide) hf.continuousOn
    have hle6 : (eLpNorm f 6 (volume.restrict S)).toReal ^ 6 ≤ normLpPipe Lz 6 f ^ 6 := by
      linarith [hpow_S, hmono, hshift, hpipe6]
    have h16 := Real.rpow_le_rpow (pow_nonneg ENNReal.toReal_nonneg 6) hle6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_natCast (normLpPipe Lz 6 f) 6,
      ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul (show 0 ≤ normLpPipe Lz 6 f from ENNReal.toReal_nonneg)] at h16
    norm_num at h16; exact h16
  have hne_top : eLpNorm f 6 (volume.restrict S) * (volume.restrict S univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · have h60 : (6 : ℝ≥0∞) ≠ 0 := by norm_num
      have h6t : (6 : ℝ≥0∞) ≠ ⊤ := by norm_num
      rw [eLpNorm_eq_eLpNorm' h60 h6t]; unfold eLpNorm'
      · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
        have hlt := hS_int6.2
        rw [hasFiniteIntegral_iff_enorm] at hlt
        refine ne_of_lt (hlt.trans_eq' ?_)
        apply lintegral_congr_ae; filter_upwards with y
        rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.toReal_ofNat, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ← ENNReal.coe_pow]
        congr 1; apply Subtype.ext; simp [coe_nnnorm]
      · exact hf_meas
    · rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS_fin
  rw [← he1]
  have htr := ENNReal.toReal_mono hne_top hcomp
  rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow] at htr
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat] at htr
  norm_num at htr
  refine htr.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left he6 (Real.rpow_nonneg ENNReal.toReal_nonneg _)

set_option maxHeartbeats 800000 in
/-- Scaled 3D Agmon inequality for smooth `Lz`-periodic zero-BC zero-axial-mean fields on `closedPipe`. -/
theorem pipe_Linf_sq_le_grad_H2 {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hp : IsAxialPeriodic Lz w)
    (hwall : ∀ x, radSq3 x = 1 → w x = 0)
    (hzero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w (mkSpace3 (x 0) (x 1) z) = 0) :
    MemLp w ∞ (pipeMeasure Lz) ∧
    normLinfPipe Lz w ^ 2 ≤ agmonConst Lz * (normGradL2Pipe Lz w * normH2Pipe Lz w) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hw_minf : MemLp w ∞ (pipeMeasure Lz) := by
    have hmeas : AEStronglyMeasurable w (pipeMeasure Lz) :=
      (hw.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    obtain ⟨M, hM⟩ := (compactPipe_isCompact Lz).bddAbove_image ((hw.continuousOn.mono fun _ h => h.1).norm)
    refine MemLp.of_bound hmeas (max M 0) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact (hM (mem_image_of_mem _ (pipeFund_subset_compactPipe Lz hx))).trans (le_max_left _ _)
  refine ⟨hw_minf, ?_⟩
  let R : ℝ := max (3 / 2 : ℝ) (Lz / 2)
  let A : ℝ := Lz ^ (-(1 / 6 : ℝ)) * (4 + Lz⁻¹) * (1 + Lz) + 3 * R * Lz ^ (-(1 / 2 : ℝ))
  let B : ℝ := 18 * R ^ 2 * Lz ^ (-(1 / 2 : ℝ))
  have hA_nn : 0 ≤ A := by dsimp only [A, R]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B, R]; positivity
  -- First prove pointwise bound `‖w x‖ ≤ (A + B) * √(‖∇w‖ * ‖w‖_{H²})` for every `x ∈ PipeFund Lz`!
  have hpt_all : ∀ x ∈ PipeFund Lz, ‖w x‖ ≤ (A + B) * Real.sqrt (normGradL2Pipe Lz w * normH2Pipe Lz w) := by
    intro x hx
    have hG_nn : 0 ≤ normGradL2Pipe Lz w := Real.sqrt_nonneg _
    have hH2_nn : 0 ≤ normH2Pipe Lz w := normH2Pipe_nonneg _ _
    rcases hG_nn.eq_or_lt with hG0 | hG_pos
    · -- If `normGradL2Pipe Lz w = 0`, then `normL2Pipe Lz w = 0` by axial Poincaré, so `w x = 0` by continuity!
      have hL2_0 : normL2Pipe Lz w = 0 := by
        apply le_antisymm _ ENNReal.toReal_nonneg
        have hpoin := pipe_axial_poincare_vec hL hw hp hzero
        rw [← hG0, mul_zero] at hpoin; exact hpoin
      have hw_m2 : MemLp w 2 (pipeMeasure Lz) :=
        (memLp_two_iff_integrable_sq_norm
          ((hw.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
          (continuous_pipe_integrable (hw.continuousOn.norm.pow 2))
      have hint0 : (∫ y in PipeFund Lz, ‖w y‖ ^ 2) = 0 := by
        change (∫ y, ‖w y‖ ^ 2 ∂pipeMeasure Lz) = 0
        rw [← normL2Pipe_sq_eq_integral hw_m2, hL2_0, zero_pow (by decide : 2 ≠ 0)]
      have hae0 : (fun y => ‖w y‖ ^ 2) =ᵐ[pipeMeasure Lz] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
          ((memLp_two_iff_integrable_sq_norm hw_m2.aestronglyMeasurable).mp hw_m2)).mp hint0
      have hwx0 : ‖w x‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖w x‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
        have hcont_x : ContinuousAt (fun y => ‖w y‖ ^ 2) x :=
          ((hw.mono open_sub_closed).continuousOn.norm.pow 2).continuousAt (pipeOpen_isOpen.mem_nhds hx.1)
        have hopen_pos : IsOpen ({y : Space3 | y ∈ PipeFund Lz ∧ 0 < ‖w y‖ ^ 2}) := by
          have h1 : IsOpen (PipeFund Lz) := pipeFund_open Lz
          have h2 : ContinuousOn (fun y => ‖w y‖ ^ 2) (PipeFund Lz) :=
            (hw.continuousOn.norm.pow 2).mono fun _ hy => open_sub_closed hy.1
          exact isOpen_iff_mem_nhds.mpr fun y hy =>
            Filter.inter_mem (h1.mem_nhds hy.1)
              (((hw.mono open_sub_closed).continuousOn.norm.pow 2).continuousAt
                (pipeOpen_isOpen.mem_nhds hy.1.1) (Ioi_mem_nhds hy.2))
        have hvol_pos : 0 < pipeMeasure Lz {y : Space3 | y ∈ PipeFund Lz ∧ 0 < ‖w y‖ ^ 2} := by
          unfold pipeMeasure
          rw [Measure.restrict_apply hopen_pos.measurableSet,
            inter_eq_left.mpr fun _ h => h.1]
          exact hopen_pos.measure_pos volume ⟨x, hx, hpos⟩
        have hvol_zero : pipeMeasure Lz {y : Space3 | y ∈ PipeFund Lz ∧ 0 < ‖w y‖ ^ 2} = 0 := by
          refine measure_mono_null (fun y hy => ?_) hae0
          change ‖w y‖ ^ 2 ≠ 0; exact hy.2.ne'
        exact hvol_pos.ne' hvol_zero
      rw [hwx0]; positivity
    · -- `0 < normGradL2Pipe Lz w ≤ normH2Pipe Lz w`, so `δ := ‖∇w‖ / ‖w‖_{H²} ∈ (0, 1]`!
      have hG_le_H2 : normGradL2Pipe Lz w ≤ normH2Pipe Lz w :=
        (normGradL2Pipe_le_normH1Pipe w).trans (normH1Pipe_le_normH2Pipe w)
      have hH2_pos : 0 < normH2Pipe Lz w := hG_pos.trans_le hG_le_H2
      set δ : ℝ := normGradL2Pipe Lz w / normH2Pipe Lz w
      have hδ_pos : 0 < δ := div_pos hG_pos hH2_pos
      have hδ_le1 : δ ≤ 1 := (div_le_one hH2_pos).mpr hG_le_H2
      -- Prove the scaled box bound `‖w x‖ ≤ A * δ^(-1/2) * ‖∇w‖ + B * δ^(1/2) * ‖w‖_{H²}`!
      let a : ℝ := x 2 - Lz / 2
      let S_a : Set Space3 := { y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz) }
      let Q_δ : Set Space3 :=
        { y : Space3 |
            y 0 ∈ Ioo ((1 - δ) * x 0 - δ / 2) ((1 - δ) * x 0 + δ / 2) ∧
            y 1 ∈ Ioo ((1 - δ) * x 1 - δ / 2) ((1 - δ) * x 1 + δ / 2) ∧
            y 2 ∈ Ioo ((1 - δ) * x 2 + δ * a) ((1 - δ) * x 2 + δ * (a + Lz)) }
      have hQ_meas : MeasurableSet Q_δ :=
        (measurableSet_Ioo.preimage (coord3_cont' 0).measurable).inter
          ((measurableSet_Ioo.preimage (coord3_cont' 1).measurable).inter
            (measurableSet_Ioo.preimage (coord3_cont' 2).measurable))
      have hQ_vol : volume Q_δ = ENNReal.ofReal (δ ^ 3 * Lz) := by
        have h1 := open_box_vol'
          (a0 := (1 - δ) * x 0 - δ / 2) (b0 := (1 - δ) * x 0 + δ / 2)
          (a1 := (1 - δ) * x 1 - δ / 2) (b1 := (1 - δ) * x 1 + δ / 2)
          (a2 := (1 - δ) * x 2 + δ * a) (b2 := (1 - δ) * x 2 + δ * (a + Lz))
          (by linarith) (by linarith) (by nlinarith)
        have h2 : (((1 - δ) * x 0 + δ / 2) - ((1 - δ) * x 0 - δ / 2)) *
            (((1 - δ) * x 1 + δ / 2) - ((1 - δ) * x 1 - δ / 2)) *
            (((1 - δ) * x 2 + δ * (a + Lz)) - ((1 - δ) * x 2 + δ * a)) = δ ^ 3 * Lz := by ring
        rwa [h2] at h1
      have hQ_vol_real : volume.real Q_δ = δ ^ 3 * Lz := by
        rw [Measure.real, hQ_vol, ENNReal.toReal_ofReal (by positivity)]
      have hQ_sub_Sa : Q_δ ⊆ S_a := fun y hy => by
        let q : Space3 := δ⁻¹ • (y - (1 - δ) • x)
        have hq0 : q 0 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
          change δ⁻¹ * (y 0 - (1 - δ) * x 0) ∈ Ioo _ _
          have h1 := hy.1
          constructor
          · rw [← mul_lt_mul_iff_right₀ hδ_pos]; field_simp [hδ_pos.ne']; linarith [h1.1]
          · rw [← mul_lt_mul_iff_right₀ hδ_pos]; field_simp [hδ_pos.ne']; linarith [h1.2]
        have hq1 : q 1 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
          change δ⁻¹ * (y 1 - (1 - δ) * x 1) ∈ Ioo _ _
          have h1 := hy.2.1
          constructor
          · rw [← mul_lt_mul_iff_right₀ hδ_pos]; field_simp [hδ_pos.ne']; linarith [h1.1]
          · rw [← mul_lt_mul_iff_right₀ hδ_pos]; field_simp [hδ_pos.ne']; linarith [h1.2]
        have hq_open : q ∈ PipeOpen := by
          change q 0 ^ 2 + q 1 ^ 2 < 1
          have h0 : q 0 ^ 2 < 1 / 4 := by nlinarith [hq0.1, hq0.2]
          have h1 : q 1 ^ 2 < 1 / 4 := by nlinarith [hq1.1, hq1.2]
          linarith
        have hy_conv : y = (1 - δ) • x + δ • q := by
          dsimp only [q]; rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul, add_sub_cancel]
        refine ⟨by rw [hy_conv]; exact pipeOpen_conv' hx.1 hq_open (by linarith) hδ_pos.le (by ring), ?_⟩
        have hy2 := hy.2.2
        have hx2a : a < x 2 := by dsimp only [a]; linarith
        have hx2b : x 2 < a + Lz := by dsimp only [a]; linarith
        constructor <;> nlinarith [hy2.1, hy2.2, hδ_pos, hδ_le1]
      have hQ_diff : ∀ y ∈ Q_δ, ∀ i : Fin 3, |y i - x i| ≤ δ * R := fun y hy i => by
        have hx0 : |x 0| < 1 := by
          have : x 0 ^ 2 < 1 := by linarith [hx.1, sq_nonneg (x 1)]
          exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        have hx1 : |x 1| < 1 := by
          have : x 1 ^ 2 < 1 := by linarith [hx.1, sq_nonneg (x 0)]
          exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        fin_cases i
        · have h1 := hy.1
          have hle : |y 0 - x 0| ≤ δ * (3 / 2 : ℝ) := by
            rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, (abs_lt.mp hx0).1, (abs_lt.mp hx0).2, hδ_pos]
          exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ_pos.le)
        · have h1 := hy.2.1
          have hle : |y 1 - x 1| ≤ δ * (3 / 2 : ℝ) := by
            rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, (abs_lt.mp hx1).1, (abs_lt.mp hx1).2, hδ_pos]
          exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ_pos.le)
        · have h1 := hy.2.2; dsimp only [a] at h1
          have hle : |y 2 - x 2| ≤ δ * (Lz / 2) := by
            rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, hδ_pos]
          exact hle.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ_pos.le)
      -- Setup classical 1st and 2nd derivatives continuous on `closedPipe`
      let d1 (i : Fin 3) : Space3 → Space3 := fun y => fderivWithin ℝ w closedPipe y (basis3 i)
      have hd1_sm (i : Fin 3) : ContDiffOn ℝ ∞ (d1 i) closedPipe :=
        (hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hd1_eq (i : Fin 3) : ∀ y ∈ PipeOpen, partial3 i w y = d1 i y := fun y hy => by
        unfold d1 partial3
        exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)).symm
      have hd1_per (i : Fin 3) : ∀ y ∈ PipeOpen, d1 i (shiftZ Lz y) = d1 i y := fun y hy => by
        have hy' : shiftZ Lz y ∈ PipeOpen := hy
        rw [← hd1_eq i _ hy', ← hd1_eq i _ hy]
        exact partial3_periodic hp i y
      let d2 (i j : Fin 3) : Space3 → Space3 := fun y => fderivWithin ℝ (d1 j) closedPipe y (basis3 i)
      have hd2_sm (i j : Fin 3) : ContDiffOn ℝ ∞ (d2 i j) closedPipe :=
        ((hd1_sm j).fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hd2_eq (i j : Fin 3) : ∀ y ∈ PipeOpen, partial3 i (partial3 j w) y = d2 i j y := fun y hy => by
        have hev : partial3 j w =ᶠ[𝓝 y] d1 j := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz using hd1_eq j z hz
        change fderiv ℝ (partial3 j w) y (basis3 i) = fderivWithin ℝ (d1 j) closedPipe y (basis3 i)
        rw [hev.fderiv_eq (𝕜 := ℝ)]
        exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)).symm
      have hd2_per (i j : Fin 3) : ∀ y ∈ PipeOpen, d2 i j (shiftZ Lz y) = d2 i j y := fun y hy => by
        have hy' : shiftZ Lz y ∈ PipeOpen := hy
        rw [← hd2_eq i j _ hy', ← hd2_eq i j _ hy]
        exact partial3_periodic (partial3_periodic hp j) i y
      -- Second-order Taylor bound on each `y ∈ Q_δ`
      have hpoint (y : Space3) (hy : y ∈ Q_δ) :
          ‖w x‖ ≤ ‖w y‖ + (δ * R) * (∑ i : Fin 3, ‖d1 i y‖) +
            (δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖ := by
        let v : Space3 := y - x
        let γ : ℝ → Space3 := fun t => x + t • v
        have hγ_open : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ PipeOpen := fun t ht => by
          have heq : γ t = (1 - t) • x + t • y := by dsimp only [γ, v]; module
          rw [heq]; exact pipeOpen_conv' hx.1 (hQ_sub_Sa hy).1 (by linarith [ht.2]) ht.1 (by ring)
        have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
        have hγ_deriv (t : ℝ) : HasDerivAt γ v t := by
          simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
        let h : ℝ → Space3 := fun t => w (γ t)
        let h1 : ℝ → Space3 := fun t => ∑ i : Fin 3, v i • partial3 i w (γ t)
        let h2 : ℝ → Space3 := fun t => ∑ i : Fin 3, ∑ j : Fin 3, (v i * v j) • partial3 i (partial3 j w) (γ t)
        have hv_decomp : v = ∑ i : Fin 3, v i • basis3 i := by
          ext k; fin_cases k <;> simp [Fin.sum_univ_three, basis3]
        have hh_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt h (h1 t) t := by
          have hfd := ((hw.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds (hγ_open t ht))).differentiableAt (by simp)
          refine (hfd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).congr_deriv ?_
          conv_lhs => rw [hv_decomp]
          simp only [map_sum, map_smul, partial3, h1]
        have hpart_sm (j : Fin 3) : ContDiffOn ℝ ∞ (partial3 j w) PipeOpen := partial3_smooth (hw.mono open_sub_closed) j
        have hh1_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt h1 (h2 t) t := by
          have hterm (j : Fin 3) : HasDerivAt (fun s => v j • partial3 j w (γ s))
              (∑ i : Fin 3, (v i * v j) • partial3 i (partial3 j w) (γ t)) t := by
            have hfd := ((hpart_sm j).contDiffAt (pipeOpen_isOpen.mem_nhds (hγ_open t ht))).differentiableAt (by simp)
            refine ((hfd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).const_smul (v j)).congr_deriv ?_
            conv_lhs => rw [hv_decomp]
            simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, partial3]
            exact Finset.sum_congr rfl fun i _ => by rw [← hv_decomp, mul_comm (v j) (v i)]
          exact (HasDerivAt.fun_sum fun j _ => hterm j).congr_deriv Finset.sum_comm
        let F : ℝ → Space3 := fun t => t • h1 t - h t
        have hF_deriv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt F (t • h2 t) t := by
          rw [uIcc_of_le zero_le_one] at ht
          refine (((hasDerivAt_id t).smul (hh1_deriv t ht)).sub (hh_deriv t ht)).congr_deriv ?_
          simp only [id_eq, one_smul, add_sub_cancel_right]
        have hpart2_cont (i j : Fin 3) : ContinuousOn (partial3 i (partial3 j w)) PipeOpen :=
          (partial3_smooth (hpart_sm j) i).continuousOn
        have hh2_cont : ContinuousOn (fun t => t • h2 t) (Icc 0 1) := by
          refine continuousOn_id.smul (continuousOn_finsetSum _ fun i _ =>
            continuousOn_finsetSum _ fun j _ => ?_)
          exact ((hpart2_cont i j).comp hγ_cont.continuousOn hγ_open).const_smul (v i * v j)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
          (hh2_cont.intervalIntegrable_of_Icc zero_le_one)
        have hgx_eq : w x = w y - h1 1 + ∫ t in (0 : ℝ)..1, t • h2 t := by
          have hγ0 : γ 0 = x := by simp [γ]
          have hγ1 : γ 1 = y := by simp [γ, v]
          have hF1 : F 1 = h1 1 - w y := by simp [F, h, hγ1]
          have hF0 : F 0 = -w x := by simp [F, h, hγ0]
          rw [hF1, hF0] at hftc
          have : w x = w y - h1 1 + (h1 1 - w y - -w x) := by abel
          rw [← hftc] at this; exact this
        have hnorm_h1 : ‖h1 1‖ ≤ (δ * R) * ∑ i : Fin 3, ‖d1 i y‖ := by
          have hγ1 : γ 1 = y := by simp [γ, v]
          dsimp only [h1]; rw [hγ1]
          calc ‖∑ i : Fin 3, v i • partial3 i w y‖
              ≤ ∑ i : Fin 3, ‖v i • partial3 i w y‖ := norm_sum_le _ _
            _ ≤ ∑ i : Fin 3, (δ * R) * ‖d1 i y‖ := Finset.sum_le_sum fun i _ => by
                rw [hd1_eq i y (hQ_sub_Sa hy).1, norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hQ_diff y hy i) (norm_nonneg _)
            _ = (δ * R) * ∑ i : Fin 3, ‖d1 i y‖ := (Finset.mul_sum _ _ _).symm
        have hnorm_int : ‖∫ t in (0 : ℝ)..1, t • h2 t‖ ≤
            (δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (γ t)‖ := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
          have hint_ij (i j : Fin 3) : IntegrableOn (fun t : ℝ => t * ‖d2 i j (γ t)‖) (Ioo 0 1) :=
            ((continuousOn_id.mul (((hd2_sm i j).continuousOn.comp hγ_cont.continuousOn
              fun t ht => open_sub_closed (hγ_open t ht)).norm)).integrableOn_compact isCompact_Icc).mono_set
              Ioo_subset_Icc_self
          have hrhs_int : IntegrableOn (fun t : ℝ => ∑ i : Fin 3, ∑ j : Fin 3, t * ‖d2 i j (γ t)‖) (Ioo 0 1) :=
            integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j
          have hmono := (norm_integral_le_integral_norm _).trans
            (integral_mono_ae ((hh2_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).norm
              (hrhs_int.const_mul ((δ * R) ^ 2)) (by
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                rw [norm_smul, Real.norm_of_nonneg ht.1.le]
                have hh2_le : ‖h2 t‖ ≤ (δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ‖d2 i j (γ t)‖ := by
                  dsimp only [h2]
                  calc ‖∑ i : Fin 3, ∑ j : Fin 3, (v i * v j) • partial3 i (partial3 j w) (γ t)‖
                      ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖(v i * v j) • partial3 i (partial3 j w) (γ t)‖ :=
                        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
                    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (δ * R) ^ 2 * ‖d2 i j (γ t)‖ :=
                        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                          rw [hd2_eq i j _ (hγ_open t (Ioo_subset_Icc_self ht)), norm_smul, Real.norm_eq_abs, abs_mul, sq]
                          exact mul_le_mul_of_nonneg_right
                            (mul_le_mul (hQ_diff y hy i) (hQ_diff y hy j) (abs_nonneg _) (by dsimp only [R]; positivity))
                            (norm_nonneg _)
                    _ = (δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ‖d2 i j (γ t)‖ := by simp_rw [← Finset.mul_sum]
                have hmul := mul_le_mul_of_nonneg_left hh2_le ht.1.le
                have hrew : (δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, t * ‖d2 i j (γ t)‖ =
                    t * ((δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ‖d2 i j (γ t)‖) := by
                  simp_rw [← Finset.mul_sum]; ring
                linarith only [hmul, hrew]))
          rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j] at hmono
          simpa only [integral_finsetSum _ fun j _ => hint_ij _ j] using hmono
        calc ‖w x‖ = ‖(w y - h1 1) + ∫ t in (0 : ℝ)..1, t • h2 t‖ := by rw [hgx_eq]
          _ ≤ ‖w y - h1 1‖ + ‖∫ t in (0 : ℝ)..1, t • h2 t‖ := norm_add_le _ _
          _ ≤ (‖w y‖ + ‖h1 1‖) + ‖∫ t in (0 : ℝ)..1, t • h2 t‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ‖w y‖ + (δ * R) * (∑ i : Fin 3, ‖d1 i y‖) +
              (δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖ := by
              linarith only [hnorm_h1, hnorm_int]
      -- Helper: Cauchy–Schwarz on `S ⊆ S_a` against `normL2Pipe Lz f`
      have hL2_on (S : Set Space3) (hS_sub : S ⊆ S_a) (hS_fin : volume S ≠ ⊤)
          (f : Space3 → Space3) (hf_sm : ContDiffOn ℝ ∞ f closedPipe)
          (hf_per : ∀ y ∈ PipeOpen, f (shiftZ Lz y) = f y) :
          ∫ y in S, ‖f y‖ ≤ Real.sqrt (volume.real S) * normL2Pipe Lz f := by
        have hK_a : IsCompact (closedPipe ∩ { y : Space3 | y 2 ∈ Icc a (a + Lz) }) := by
          refine (isCompact_closedBall (0 : Space3) (Real.sqrt (1 + (max |a| |a + Lz|) ^ 2))).of_isClosed_subset
            ((isClosed_le (by unfold radSq3; fun_prop : Continuous radSq3) continuous_const).inter
              (isClosed_Icc.preimage (coord3_cont' 2))) ?_
          intro y hy
          rw [Metric.mem_closedBall, dist_zero_right]
          apply Real.le_sqrt_of_sq_le
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          have h2 : |y 2| ≤ max |a| |a + Lz| := by
            rcases le_total 0 (y 2) with hnn | hnp
            · rw [abs_of_nonneg hnn]; exact (hy.2.2.trans (le_abs_self _)).trans (le_max_right _ _)
            · rw [abs_of_nonpos hnp]; exact (show -y 2 ≤ |a| by linarith [hy.2.1, neg_le_abs a]).trans (le_max_left _ _)
          have h2sq : y 2 ^ 2 ≤ (max |a| |a + Lz|) ^ 2 := by nlinarith [abs_nonneg (y 2), sq_abs (y 2)]
          have hy1 : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := hy.1
          linarith
        have hSa_int2 : IntegrableOn (fun y => ‖f y‖ ^ 2) S_a :=
          ((hf_sm.continuousOn.norm.pow 2).mono Set.inter_subset_left |>.integrableOn_compact hK_a).mono_set
            (fun y hy => ⟨open_sub_closed hy.1, Ioo_subset_Icc_self hy.2⟩)
        have hS_int2 : IntegrableOn (fun y => ‖f y‖ ^ 2) S := hSa_int2.mono_set hS_sub
        have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin.lt_top⟩
        have hcs := integral_sqrt_mul_le (μ := volume.restrict S) (integrable_const (1 : ℝ)) hS_int2
          (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => sq_nonneg _)
        have hlhs : ∫ y in S, ‖f y‖ = ∫ y, Real.sqrt (1 : ℝ) * Real.sqrt (‖f y‖ ^ 2) ∂volume.restrict S :=
          integral_congr_ae (ae_of_all _ fun y => by
            change ‖f y‖ = Real.sqrt (1 : ℝ) * Real.sqrt (‖f y‖ ^ 2)
            rw [Real.sqrt_one, one_mul, Real.sqrt_sq (norm_nonneg _)])
        rw [hlhs]
        refine hcs.trans ?_
        rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have hmono : ∫ y in S, ‖f y‖ ^ 2 ≤ ∫ y in S_a, ‖f y‖ ^ 2 :=
          setIntegral_mono_set hSa_int2 (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hS_sub)
        have hshift : ∫ y in S_a, ‖f y‖ ^ 2 = ∫ y in PipeFund Lz, ‖f y‖ ^ 2 :=
          periodic_shift_eq hL (hf_sm.continuousOn.norm.pow 2)
            (fun y hy => by change ‖f (shiftZ Lz y)‖ ^ 2 = ‖f y‖ ^ 2; rw [hf_per y hy]) a
        have hmem : MemLp f 2 (pipeMeasure Lz) :=
          (memLp_two_iff_integrable_sq_norm
            ((hf_sm.continuousOn.mono fun _ hy => open_sub_closed hy.1).aestronglyMeasurable (fund_measurable Lz))).mpr
            (continuous_pipe_integrable (hf_sm.continuousOn.norm.pow 2))
        have hsq_eq : ∫ y in PipeFund Lz, ‖f y‖ ^ 2 = normL2Pipe Lz f ^ 2 :=
          (normL2Pipe_sq_eq_integral hmem).symm
        rw [hshift, hsq_eq] at hmono
        exact (Real.sqrt_le_sqrt hmono).trans_eq (Real.sqrt_sq (show 0 ≤ normL2Pipe Lz f from ENNReal.toReal_nonneg))
      -- Helper: remainder Fubini + scaling bound on `Q_δ`
      have hrem (i j : Fin 3) :
          IntegrableOn (fun y => ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖) Q_δ ∧
          ∫ y in Q_δ, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖ ≤
            2 * Real.sqrt (δ ^ 3 * Lz) * normL2Pipe Lz (d2 i j) := by
        have hQ_cl_comp : IsCompact (closure Q_δ) := by
          let Kbox := { y : Space3 |
            y 0 ∈ Icc ((1 - δ) * x 0 - δ / 2) ((1 - δ) * x 0 + δ / 2) ∧
            y 1 ∈ Icc ((1 - δ) * x 1 - δ / 2) ((1 - δ) * x 1 + δ / 2) ∧
            y 2 ∈ Icc ((1 - δ) * x 2 + δ * a) ((1 - δ) * x 2 + δ * (a + Lz)) }
          have hKbox_c : IsCompact Kbox := by
            let e : (Fin 3 → ℝ) ≃L[ℝ] Space3 := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
            have him : e '' (Set.univ.pi ![Icc ((1 - δ) * x 0 - δ / 2) ((1 - δ) * x 0 + δ / 2),
                Icc ((1 - δ) * x 1 - δ / 2) ((1 - δ) * x 1 + δ / 2),
                Icc ((1 - δ) * x 2 + δ * a) ((1 - δ) * x 2 + δ * (a + Lz))]) = Kbox := by
              ext q; constructor
              · rintro ⟨f, hf, rfl⟩; exact ⟨by simpa [e] using hf 0, by simpa [e] using hf 1, by simpa [e] using hf 2⟩
              · intro hq; refine ⟨fun c => q c, fun c => by fin_cases c <;> simp [hq.1, hq.2.1, hq.2.2], by ext c; rfl⟩
            rw [← him]
            exact (isCompact_univ_pi fun c => by fin_cases c <;> exact isCompact_Icc).image e.continuous
          exact hKbox_c.of_isClosed_subset isClosed_closure
            (closure_minimal (fun y hy => ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2.1, Ioo_subset_Icc_self hy.2.2⟩)
              hKbox_c.isClosed)
        let F : ℝ × Space3 → ℝ := fun p => p.1 * ‖d2 i j (x + p.1 • (p.2 - x))‖
        have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closure Q_δ) := by
          have hcl_pipe : IsClosed closedPipe :=
            isClosed_le (((coord3_cont' 0).pow 2).add ((coord3_cont' 1).pow 2)) continuous_const
          have hmap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closure Q_δ, x + p.1 • (p.2 - x) ∈ closedPipe := fun p hp => by
            have hy_cl : p.2 ∈ closedPipe :=
              closure_minimal (fun y hy => open_sub_closed (hQ_sub_Sa hy).1) hcl_pipe hp.2
            have heq : x + p.1 • (p.2 - x) = (1 - p.1) • x + p.1 • p.2 := by module
            rw [heq]; exact closedPipe_convex (open_sub_closed hx.1) hy_cl (by linarith [hp.1.2]) hp.1.1 (by ring)
          exact continuousOn_fst.mul (((hd2_sm i j).continuousOn.comp
            (by fun_prop : Continuous fun p : ℝ × Space3 => x + p.1 • (p.2 - x)).continuousOn hmap).norm)
        have hF_int : Integrable F ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Q_δ)) := by
          rw [Measure.prod_restrict]
          exact (hF_cont.integrableOn_compact (isCompact_Icc.prod hQ_cl_comp)).mono_set
            (Set.prod_mono Ioo_subset_Icc_self subset_closure)
        refine ⟨hF_int.integral_prod_right, ?_⟩
        have hfub : ∫ y in Q_δ, ∫ t in Ioo (0 : ℝ) 1, F (t, y) = ∫ t in Ioo (0 : ℝ) 1, ∫ y in Q_δ, F (t, y) :=
          (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)
        change ∫ y in Q_δ, ∫ t in Ioo (0 : ℝ) 1, F (t, y) ≤ _
        rw [hfub]
        have hslice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
            ∫ y in Q_δ, F (t, y) ≤ t ^ (-(1 / 2 : ℝ)) * Real.sqrt (δ ^ 3 * Lz) * normL2Pipe Lz (d2 i j) := by
          dsimp only [F]; rw [integral_const_mul]
          let φ : Space3 → Space3 := fun y => (1 - t) • x + t • y
          let S_t : Set Space3 := φ '' Q_δ
          have hφ_eq (y : Space3) : x + t • (y - x) = φ y := by dsimp only [φ]; module
          simp_rw [hφ_eq]
          have hSt_meas : MeasurableSet S_t := by
            have h1 : S_t = (fun z => (1 - t) • x + z) '' ((fun y => t • y) '' Q_δ) := by
              ext z; constructor
              · rintro ⟨y, hy, rfl⟩; exact ⟨t • y, ⟨y, hy, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
            rw [h1]
            exact (Homeomorph.addLeft ((1 - t) • x)).measurableEmbedding.measurableSet_image.mpr
              ((Homeomorph.smulOfNeZero t ht.1.ne').measurableEmbedding.measurableSet_image.mpr hQ_meas)
          have hSt_sub : S_t ⊆ S_a := by
            rintro _ ⟨y, hy, rfl⟩
            refine ⟨pipeOpen_conv' hx.1 (hQ_sub_Sa hy).1 (by linarith [ht.2]) ht.1.le (by ring), ?_⟩
            have hz : (φ y) 2 = (1 - t) * x 2 + t * y 2 := by simp [φ]
            have hy2 := (hQ_sub_Sa hy).2
            have hx2a : a < x 2 := by dsimp only [a]; linarith
            have hx2b : x 2 < a + Lz := by dsimp only [a]; linarith
            rw [hz]; constructor <;> nlinarith [hy2.1, hy2.2, ht.1, ht.2]
          have hcov_fn (g : Space3 → ℝ) : ∫ y in Q_δ, g (φ y) = (t ^ 3)⁻¹ * ∫ z in S_t, g z := by
            rw [← integral_indicator hQ_meas, ← integral_indicator hSt_meas]
            have hind : ∀ y : Space3, Q_δ.indicator (fun y => g (φ y)) y =
                S_t.indicator g ((1 - t) • x + t • y) := fun y => by
              by_cases hy : y ∈ Q_δ
              · rw [indicator_of_mem hy, indicator_of_mem (show (1 - t) • x + t • y ∈ S_t from ⟨y, hy, rfl⟩)]
              · rw [indicator_of_notMem hy, indicator_of_notMem]
                rintro ⟨y', hy', heq⟩
                exact hy ((smul_right_injective Space3 ht.1.ne' (add_left_cancel heq)) ▸ hy')
            simp_rw [hind]
            have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
              (f := fun z => S_t.indicator g ((1 - t) • x + z)) t (hR := ht.1.le)
            rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsc
            rw [hsc, integral_add_left_eq_self]
          have hSt_fin : volume S_t ≠ ⊤ := by
            have hsub_box : S_t ⊆ { y : Space3 | y 0 ∈ Ioo (-1) 1 ∧ y 1 ∈ Ioo (-1) 1 ∧ y 2 ∈ Ioo a (a + Lz) } :=
              fun y hy => by
                have h' := hSt_sub hy
                have ho : y 0 ^ 2 + y 1 ^ 2 < 1 := h'.1
                exact ⟨⟨by nlinarith [ho, sq_nonneg (y 1)], by nlinarith [ho, sq_nonneg (y 1)]⟩,
                  ⟨by nlinarith [ho, sq_nonneg (y 0)], by nlinarith [ho, sq_nonneg (y 0)]⟩, h'.2⟩
            have hvol := open_box_vol' (a0 := (-1 : ℝ)) (b0 := 1) (a1 := (-1 : ℝ)) (b1 := 1)
              (a2 := a) (b2 := a + Lz) (by norm_num) (by norm_num) (by linarith)
            exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub_box).trans hvol.le)
          have hSt_vol_real : volume.real S_t = t ^ 3 * (δ ^ 3 * Lz) := by
            have h1 := hcov_fn (fun _ => (1 : ℝ))
            simp only [setIntegral_const, smul_eq_mul, mul_one, hQ_vol_real] at h1
            have ht3 : (t ^ 3 : ℝ) ≠ 0 := pow_ne_zero 3 ht.1.ne'
            have h2 := congrArg (fun u => t ^ 3 * u) h1
            rw [← mul_assoc (t ^ 3) (t ^ 3)⁻¹, mul_inv_cancel₀ ht3, one_mul] at h2
            exact h2.symm
          rw [hcov_fn (fun z => ‖d2 i j z‖)]
          have hcs := hL2_on S_t hSt_sub hSt_fin (d2 i j) (hd2_sm i j) (hd2_per i j)
          rw [hSt_vol_real, Real.sqrt_mul (pow_nonneg ht.1.le 3), Real.sqrt_eq_rpow,
            ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.1.le] at hcs
          norm_num at hcs
          calc t * ((t ^ 3)⁻¹ * ∫ z in S_t, ‖d2 i j z‖)
              ≤ t * ((t ^ 3)⁻¹ * (t ^ (3 / 2 : ℝ) * Real.sqrt (δ ^ 3 * Lz) * normL2Pipe Lz (d2 i j))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (pow_nonneg ht.1.le 3))) ht.1.le
            _ = (t * (t ^ 3)⁻¹ * t ^ (3 / 2 : ℝ)) * Real.sqrt (δ ^ 3 * Lz) * normL2Pipe Lz (d2 i j) := by ring
            _ = t ^ (-(1 / 2 : ℝ)) * Real.sqrt (δ ^ 3 * Lz) * normL2Pipe Lz (d2 i j) := by
                congr 2
                have ht1 : t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
                have ht3 : (t ^ 3)⁻¹ = t ^ (-(3 : ℝ)) := by rw [← Real.rpow_natCast t 3, ← Real.rpow_neg ht.1.le]; rfl
                calc t * (t ^ 3)⁻¹ * t ^ (3 / 2 : ℝ)
                    = t ^ (1 : ℝ) * t ^ (-(3 : ℝ)) * t ^ (3 / 2 : ℝ) := by rw [← ht1, ht3]
                  _ = t ^ ((1 : ℝ) + -(3 : ℝ) + 3 / 2) := by rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
                  _ = t ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
        have hint_rpow : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ)) (by norm_num))
        have hval_rpow : ∫ t in Ioo (0 : ℝ) 1, t ^ (-(1 / 2 : ℝ)) = 2 := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
          norm_num
        have hle := integral_mono_ae hF_int.integral_prod_left
          ((hint_rpow.mul_const (Real.sqrt (δ ^ 3 * Lz))).mul_const (normL2Pipe Lz (d2 i j)))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hslice t ht)
        rw [integral_mul_const, integral_mul_const, hval_rpow] at hle
        exact hle
      -- Integrate `hpoint` over `Q_δ` and divide by `volume.real Q_δ = δ^3 * Lz`!
      have hQ_fin : volume Q_δ ≠ ⊤ := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top
      have hK_a : IsCompact (closedPipe ∩ { y : Space3 | y 2 ∈ Icc a (a + Lz) }) := by
        refine (isCompact_closedBall (0 : Space3) (Real.sqrt (1 + (max |a| |a + Lz|) ^ 2))).of_isClosed_subset
          ((isClosed_le (by unfold radSq3; fun_prop : Continuous radSq3) continuous_const).inter
            (isClosed_Icc.preimage (coord3_cont' 2))) ?_
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right]
        apply Real.le_sqrt_of_sq_le
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have h2 : |y 2| ≤ max |a| |a + Lz| := by
          rcases le_total 0 (y 2) with hnn | hnp
          · rw [abs_of_nonneg hnn]; exact (hy.2.2.trans (le_abs_self _)).trans (le_max_right _ _)
          · rw [abs_of_nonpos hnp]; exact (show -y 2 ≤ |a| by linarith [hy.2.1, neg_le_abs a]).trans (le_max_left _ _)
        have h2sq : y 2 ^ 2 ≤ (max |a| |a + Lz|) ^ 2 := by nlinarith [abs_nonneg (y 2), sq_abs (y 2)]
        have hy1 : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := hy.1
        linarith
      have hint_w : IntegrableOn (fun y => ‖w y‖) Q_δ :=
        ((hw.continuousOn.norm.mono Set.inter_subset_left).integrableOn_compact hK_a).mono_set
          (fun y hy => ⟨open_sub_closed (hQ_sub_Sa hy).1, Ioo_subset_Icc_self (hQ_sub_Sa hy).2⟩)
      have hint_d1 (i : Fin 3) : IntegrableOn (fun y => ‖d1 i y‖) Q_δ :=
        (((hd1_sm i).continuousOn.norm.mono Set.inter_subset_left).integrableOn_compact hK_a).mono_set
          (fun y hy => ⟨open_sub_closed (hQ_sub_Sa hy).1, Ioo_subset_Icc_self (hQ_sub_Sa hy).2⟩)
      have hint_d1_sum : IntegrableOn (fun y => (δ * R) * ∑ i : Fin 3, ‖d1 i y‖) Q_δ :=
        (integrable_finsetSum _ fun i _ => hint_d1 i).const_mul _
      have hint_d2_sum : IntegrableOn (fun y => (δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖) Q_δ :=
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hrem i j).1).const_mul _
      have hint_w1 : IntegrableOn (fun y => ‖w y‖ + (δ * R) * ∑ i : Fin 3, ‖d1 i y‖) Q_δ :=
        hint_w.add hint_d1_sum
      have hint_rhs : IntegrableOn (fun y => ‖w y‖ + (δ * R) * (∑ i : Fin 3, ‖d1 i y‖) +
          (δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖) Q_δ :=
        hint_w1.add hint_d2_sum
      have hint_const : IntegrableOn (fun _ : Space3 => ‖w x‖) Q_δ := integrableOn_const (by simp [hQ_fin])
      have havg := integral_mono_ae hint_const hint_rhs
        (by filter_upwards [ae_restrict_mem hQ_meas] with y hy using hpoint y hy)
      rw [setIntegral_const, smul_eq_mul, hQ_vol_real] at havg
      have havg_split : (∫ y in Q_δ, ‖w y‖ + (δ * R) * (∑ i : Fin 3, ‖d1 i y‖) +
          (δ * R) ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖) =
          (∫ y in Q_δ, ‖w y‖) + (δ * R) * (∑ i : Fin 3, ∫ y in Q_δ, ‖d1 i y‖) +
          (δ * R) ^ 2 * ∑ i : Fin 3, ∫ y in Q_δ, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖ := by
        rw [integral_add hint_w1 hint_d2_sum, integral_add hint_w hint_d1_sum,
          integral_const_mul, integral_const_mul]
        congr 1
        · congr 2; exact integral_finsetSum _ fun i _ => hint_d1 i
        · congr 1; exact integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hrem i j).1
      rw [havg_split] at havg
      -- Bound Term 0 via `setIntegral_norm_le_vol_rpow_mul_L6` + `pipe_L6_of_H1_zero` + `pipe_axial_poincare_vec`
      have ht0 : ∫ y in Q_δ, ‖w y‖ ≤ (δ ^ 3 * Lz) ^ (5 / 6 : ℝ) * ((4 + Lz⁻¹) * (1 + Lz) * normGradL2Pipe Lz w) := by
        have h1 := setIntegral_norm_le_vol_rpow_mul_L6 hL hQ_meas hQ_sub_Sa hw (fun y _ => hp y)
        rw [hQ_vol_real] at h1
        have hL6 := (pipe_L6_of_H1_zero hL hw (fun y _ => hp y) hwall).2
        have hH1_le : normH1Pipe Lz w ≤ (1 + Lz) * normGradL2Pipe Lz w := by
          have hpoin := pipe_axial_poincare_vec hL hw hp hzero
          apply le_of_sq_le_sq _ (by positivity)
          unfold normH1Pipe; rw [Real.sq_sqrt (by positivity), mul_pow]
          have hsq : normL2Pipe Lz w ^ 2 ≤ Lz ^ 2 * normGradL2Pipe Lz w ^ 2 := by
            have := pow_le_pow_left₀ ENNReal.toReal_nonneg hpoin 2; rwa [mul_pow] at this
          nlinarith [sq_nonneg (normGradL2Pipe Lz w), hL]
        refine h1.trans (mul_le_mul_of_nonneg_left (hL6.trans ?_) (by positivity))
        calc (4 + Lz⁻¹) * normH1Pipe Lz w ≤ (4 + Lz⁻¹) * ((1 + Lz) * normGradL2Pipe Lz w) :=
              mul_le_mul_of_nonneg_left hH1_le (by positivity)
          _ = (4 + Lz⁻¹) * (1 + Lz) * normGradL2Pipe Lz w := by ring
      -- Bound Term 1 via `hL2_on` and `pipe_classical_partial_le_grad`
      have ht1 : ∑ i : Fin 3, ∫ y in Q_δ, ‖d1 i y‖ ≤ 3 * Real.sqrt (δ ^ 3 * Lz) * normGradL2Pipe Lz w := by
        calc ∑ i : Fin 3, ∫ y in Q_δ, ‖d1 i y‖
            ≤ ∑ i : Fin 3, Real.sqrt (δ ^ 3 * Lz) * normGradL2Pipe Lz w := Finset.sum_le_sum fun i _ => by
              have h1 := hL2_on Q_δ hQ_sub_Sa hQ_fin (d1 i) (hd1_sm i) (hd1_per i)
              rw [hQ_vol_real] at h1
              have h2 : normL2Pipe Lz (d1 i) ≤ normGradL2Pipe Lz w := by
                have hae : d1 i =ᵐ[pipeMeasure Lz] partial3 i w := by
                  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with y hy using (hd1_eq i y hy.1).symm
                rw [normL2Pipe_congr_ae hae]
                exact (pipe_classical_partial_le_grad hL hw (fun y _ => hp y) i).2
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
          _ = 3 * Real.sqrt (δ ^ 3 * Lz) * normGradL2Pipe Lz w := by simp [Finset.sum_const]; ring
      -- Bound Term 2 via `hrem` and `normL2Pipe Lz (d2 i j) ≤ normH2Pipe Lz w`
      have ht2 : ∑ i : Fin 3, ∫ y in Q_δ, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖ ≤
          18 * Real.sqrt (δ ^ 3 * Lz) * normH2Pipe Lz w := by
        have hd2_le (i j : Fin 3) : normL2Pipe Lz (d2 i j) ≤ normH2Pipe Lz w := by
          have hwk1 := (pipe_classical_partial_le_grad hL hw (fun y _ => hp y) j).1
          have hwk2 := (pipe_classical_partial_le_grad hL (hd1_sm j) (hd1_per j) i).1
          have hae1 : d1 j =ᵐ[pipeMeasure Lz] weakDerivPipe Lz j w := by
            have hspec : HasWeakDerivPipe Lz j w (weakDerivPipe Lz j w) := by
              rw [weakDerivPipe, dite_eq_left ⟨_, hwk1⟩]
              exact (⟨_, hwk1⟩ : ∃ g, HasWeakDerivPipe Lz j w g).choose_spec
            filter_upwards [weak_unique hL hspec hwk1, ae_restrict_mem (fund_measurable Lz)] with y h1 hy
            rw [h1, hd1_eq j y hy.1]
          have hwk2' : HasWeakDerivPipe Lz i (weakDerivPipe Lz j w) (d2 i j) := by
            have hae2 : partial3 i (d1 j) =ᵐ[pipeMeasure Lz] d2 i j := by
              filter_upwards [ae_restrict_mem (fund_measurable Lz)] with y hy
              unfold d2 partial3
              exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i))
                (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy.1) open_sub_closed)).symm
            exact weak_congr hwk2 hae1 hae2
          have hwd2 : weakDerivPipe Lz i (weakDerivPipe Lz j w) =ᵐ[pipeMeasure Lz] d2 i j := by
            have hex : ∃ g, HasWeakDerivPipe Lz i (weakDerivPipe Lz j w) g := ⟨_, hwk2'⟩
            have hspec : HasWeakDerivPipe Lz i (weakDerivPipe Lz j w) (weakDerivPipe Lz i (weakDerivPipe Lz j w)) := by
              change HasWeakDerivPipe Lz i (weakDerivPipe Lz j w)
                (if h : ∃ g, HasWeakDerivPipe Lz i (weakDerivPipe Lz j w) g then Classical.choose h else 0)
              rw [dite_eq_left hex]; exact Classical.choose_spec hex
            exact weak_unique hL hspec hwk2'
          rw [← normL2Pipe_congr_ae hwd2]
          have h1 : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j w)) ≤ normHessL2Pipe Lz w := by
            refine Real.le_sqrt_of_sq_le ?_
            have hs1 := Finset.single_le_sum (f := fun k => normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz k w)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            have hs2 := Finset.single_le_sum (f := fun m => ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz m (weakDerivPipe Lz k w)) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
            exact hs1.trans hs2
          exact h1.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
        calc ∑ i : Fin 3, ∫ y in Q_δ, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖
            = ∑ i : Fin 3, ∑ j : Fin 3, ∫ y in Q_δ, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (y - x))‖ :=
              Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hrem i j).1
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, 2 * Real.sqrt (δ ^ 3 * Lz) * normH2Pipe Lz w :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                (hrem i j).2.trans (mul_le_mul_of_nonneg_left (hd2_le i j) (by positivity))
          _ = 18 * Real.sqrt (δ ^ 3 * Lz) * normH2Pipe Lz w := by simp [Finset.sum_const]; ring
      -- Divide `havg` by `δ ^ 3 * Lz > 0` and simplify powers of `δ = ‖∇w‖ / ‖w‖_{H²}`!
      have hvol_pos : 0 < δ ^ 3 * Lz := by positivity
      have hdiv := (le_div_iff₀' hvol_pos).mpr (havg.trans (add_le_add (add_le_add ht0
        (mul_le_mul_of_nonneg_left ht1 (by dsimp only [R]; positivity)))
        (mul_le_mul_of_nonneg_left ht2 (sq_nonneg _))))
      have hp0 : (δ ^ 3 * Lz) ^ (5 / 6 : ℝ) / (δ ^ 3 * Lz) = δ ^ (-(1 / 2 : ℝ)) * Lz ^ (-(1 / 6 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hvol_pos]
        norm_num
        rw [Real.mul_rpow (pow_nonneg hδ_pos.le 3) hL.le, ← Real.rpow_natCast δ 3, ← Real.rpow_mul hδ_pos.le]
        norm_num
      have hp1 : Real.sqrt (δ ^ 3 * Lz) / (δ ^ 3 * Lz) = δ ^ (-(3 / 2 : ℝ)) * Lz ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hvol_pos]
        norm_num
        rw [Real.mul_rpow (pow_nonneg hδ_pos.le 3) hL.le, ← Real.rpow_natCast δ 3, ← Real.rpow_mul hδ_pos.le]
        norm_num
      have hδ1 : δ * δ ^ (-(3 / 2 : ℝ)) = δ ^ (-(1 / 2 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ_pos]; norm_num
      have hδ2 : δ ^ 2 * δ ^ (-(3 / 2 : ℝ)) = δ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ_pos]; norm_num
      have hδ_neg : δ ^ (-(1 / 2 : ℝ)) * normGradL2Pipe Lz w = Real.sqrt (normGradL2Pipe Lz w * normH2Pipe Lz w) := by
        dsimp only [δ]
        rw [Real.div_rpow hG_pos.le hH2_pos.le, Real.rpow_neg hG_pos.le, Real.rpow_neg hH2_pos.le,
          div_eq_mul_inv, inv_inv, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hG_pos.le]
        have hg_sq : normGradL2Pipe Lz w = Real.sqrt (normGradL2Pipe Lz w) * Real.sqrt (normGradL2Pipe Lz w) :=
          (Real.mul_self_sqrt hG_pos.le).symm
        have hg_ne : Real.sqrt (normGradL2Pipe Lz w) ≠ 0 := (Real.sqrt_pos.mpr hG_pos).ne'
        conv_lhs => arg 2; rw [hg_sq]
        field_simp [hg_ne]
      have hδ_pos_eq : δ ^ (1 / 2 : ℝ) * normH2Pipe Lz w = Real.sqrt (normGradL2Pipe Lz w * normH2Pipe Lz w) := by
        dsimp only [δ]
        rw [Real.div_rpow hG_pos.le hH2_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hG_pos.le]
        have hh_sq : normH2Pipe Lz w = Real.sqrt (normH2Pipe Lz w) * Real.sqrt (normH2Pipe Lz w) :=
          (Real.mul_self_sqrt hH2_pos.le).symm
        have hh_ne : Real.sqrt (normH2Pipe Lz w) ≠ 0 := (Real.sqrt_pos.mpr hH2_pos).ne'
        conv_lhs => arg 2; rw [hh_sq]
        field_simp [hh_ne]
      refine hdiv.trans_eq ?_
      rw [add_div, add_div,
        show (δ * R) * (3 * Real.sqrt (δ ^ 3 * Lz) * normGradL2Pipe Lz w) / (δ ^ 3 * Lz) =
          3 * R * (δ * (Real.sqrt (δ ^ 3 * Lz) / (δ ^ 3 * Lz))) * normGradL2Pipe Lz w by ring,
        show (δ * R) ^ 2 * (18 * Real.sqrt (δ ^ 3 * Lz) * normH2Pipe Lz w) / (δ ^ 3 * Lz) =
          18 * R ^ 2 * (δ ^ 2 * (Real.sqrt (δ ^ 3 * Lz) / (δ ^ 3 * Lz))) * normH2Pipe Lz w by ring,
        show (δ ^ 3 * Lz) ^ (5 / 6 : ℝ) * ((4 + Lz⁻¹) * (1 + Lz) * normGradL2Pipe Lz w) / (δ ^ 3 * Lz) =
          ((δ ^ 3 * Lz) ^ (5 / 6 : ℝ) / (δ ^ 3 * Lz)) * ((4 + Lz⁻¹) * (1 + Lz)) * normGradL2Pipe Lz w by ring]
      rw [hp0, hp1]
      have hrew1 : δ * (δ ^ (-(3 / 2 : ℝ)) * Lz ^ (-(1 / 2 : ℝ))) = δ ^ (-(1 / 2 : ℝ)) * Lz ^ (-(1 / 2 : ℝ)) := by
        rw [← mul_assoc, hδ1]
      have hrew2 : δ ^ 2 * (δ ^ (-(3 / 2 : ℝ)) * Lz ^ (-(1 / 2 : ℝ))) = δ ^ (1 / 2 : ℝ) * Lz ^ (-(1 / 2 : ℝ)) := by
        rw [← mul_assoc, hδ2]
      rw [hrew1, hrew2]
      calc δ ^ (-(1 / 2 : ℝ)) * Lz ^ (-(1 / 6 : ℝ)) * ((4 + Lz⁻¹) * (1 + Lz)) * normGradL2Pipe Lz w +
            3 * R * (δ ^ (-(1 / 2 : ℝ)) * Lz ^ (-(1 / 2 : ℝ))) * normGradL2Pipe Lz w +
            18 * R ^ 2 * (δ ^ (1 / 2 : ℝ) * Lz ^ (-(1 / 2 : ℝ))) * normH2Pipe Lz w
          = A * (δ ^ (-(1 / 2 : ℝ)) * normGradL2Pipe Lz w) + B * (δ ^ (1 / 2 : ℝ) * normH2Pipe Lz w) := by
            dsimp only [A, B]; ring
        _ = (A + B) * Real.sqrt (normGradL2Pipe Lz w * normH2Pipe Lz w) := by
            rw [hδ_neg, hδ_pos_eq]; ring
  -- Deduce `normLinfPipe Lz w ^ 2 ≤ agmonConst Lz * (normGradL2Pipe Lz w * normH2Pipe Lz w)`
  have hlinf : normLinfPipe Lz w ≤ (A + B) * Real.sqrt (normGradL2Pipe Lz w * normH2Pipe Lz w) := by
    unfold normLinfPipe normLpPipe
    have hle : eLpNorm w ∞ (pipeMeasure Lz) ≤
        ENNReal.ofReal ((A + B) * Real.sqrt (normGradL2Pipe Lz w * normH2Pipe Lz w)) := by
      rw [eLpNorm_exponent_top]
      · refine eLpNormEssSup_le_of_ae_bound ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact hpt_all x hx
      · exact hw_minf.aestronglyMeasurable
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hsq := pow_le_pow_left₀ (show 0 ≤ normLinfPipe Lz w from ENNReal.toReal_nonneg) hlinf 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (show 0 ≤ normGradL2Pipe Lz w from Real.sqrt_nonneg _)
    (normH2Pipe_nonneg _ _))] at hsq
  exact hsq

end PipePoiseuille
