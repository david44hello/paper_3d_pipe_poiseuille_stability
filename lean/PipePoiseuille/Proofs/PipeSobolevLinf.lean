-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.KineticDataBuild
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Elementary 3D `H²(Ω_L) ↪ L^∞(Ω_L)` Sobolev Embedding and Initial Forcing Trace

Proves `‖g x‖ ≤ sobolevLinfConst Lz * normH2Pipe Lz g` for smooth `Lz`-periodic fields on
`closedPipe` via the second-order integral Taylor identity averaged over the inscribed box
`(-1/2, 1/2)² × (x₂ - Lz/2, x₂ + Lz/2)`, and uses `LocalTheory` `H²` continuity at `t = 0`
to derive `h_LinfL2 0 ≤ 3 * sobolevLinfConst Lz * normH3Pipe Lz u₀ ^ 2` without `InitialConvection`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-- Explicit `H²(Ω_L) ↪ L^∞(Ω_L)` Sobolev constant on `PipeFund Lz`. -/
def sobolevLinfConst (Lz : ℝ) : ℝ :=
  let R := max (3 / 2 : ℝ) (Lz / 2)
  max 1 (Lz ^ (-(1 / 2 : ℝ)) * (1 + 3 * R + 18 * R ^ 2))

lemma sobolevLinfConst_ge_one (Lz : ℝ) : 1 ≤ sobolevLinfConst Lz := le_max_left _ _

lemma sobolevLinfConst_pos (Lz : ℝ) : 0 < sobolevLinfConst Lz :=
  zero_lt_one.trans_le (sobolevLinfConst_ge_one Lz)

private lemma coord3_continuous (i : Fin 3) : Continuous (fun y : Space3 => y i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

private lemma assemble_continuous : Continuous assemble := by
  have he : (assemble : Horizontal × ℝ → Space3) = fun q => mkSpace3 (q.1 0) (q.1 1) q.2 :=
    funext fun q => assemble_point q.1 q.2
  rw [he]
  apply Continuous.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

private lemma closedHorizDisk_compact : IsCompact {xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 ≤ 1} := by
  refine (isCompact_closedBall (0 : Horizontal) 1).of_isClosed_subset
    (isClosed_le (by fun_prop : Continuous fun xh : Horizontal => xh 0 ^ 2 + xh 1 ^ 2) continuous_const) ?_
  intro xh hxh
  change xh 0 ^ 2 + xh 1 ^ 2 ≤ 1 at hxh
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i
  · change ‖xh 0‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]
    have h0 : xh 0 ^ 2 ≤ 1 := by linarith [hxh, sq_nonneg (xh 1)]
    exact ⟨by nlinarith, by nlinarith⟩
  · change ‖xh 1‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]
    have h1 : xh 1 ^ 2 ≤ 1 := by linarith [hxh, sq_nonneg (xh 0)]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma pipeOpen_convex : Convex ℝ PipeOpen := by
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

private lemma closedPipe_isClosed : IsClosed closedPipe :=
  isClosed_le (((coord3_continuous 0).pow 2).add ((coord3_continuous 1).pow 2)) continuous_const

/-- Integral of a nonnegative `Lz`-periodic continuous function over a shifted axial period
`PipeOpen ∩ {x₂ ∈ (a, a + Lz)}` equals its integral over `PipeFund Lz`. -/
private lemma periodic_pipe_integral_shift {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → ℝ}
    (hf : ContinuousOn f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) (a : ℝ) :
    ∫ x in {y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz)}, f x =
      ∫ x in PipeFund Lz, f x := by
  let S_a : Set Space3 := {y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz)}
  let D : Set Horizontal := {xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 < 1}
  have hpre_a : assemble ⁻¹' S_a = D ×ˢ Ioo a (a + Lz) := by
    ext ⟨xh, z⟩
    simp [S_a, D, PipeOpen, assemble_point, mkSpace3]
  have hpre_0 : assemble ⁻¹' PipeFund Lz = D ×ˢ Ioo 0 Lz := by
    ext ⟨xh, z⟩
    simp [PipeFund, D, assemble_point, mkSpace3]
  have hmeas_a : MeasurableSet S_a :=
    pipeOpen_isOpen.measurableSet.inter (measurableSet_Ioo.preimage (coord3_continuous 2).measurable)
  have hconv (T : Set Space3) (U : Set (Horizontal × ℝ))
      (hpre : assemble ⁻¹' T = U) :
      ∫ x in T, f x = ∫ q in U, f (assemble q) := by
    have hmp : MeasurePreserving assemble (volume.restrict U) (volume.restrict T) := by
      rw [← hpre]
      exact assemble_preserving.restrict_preimage_emb assemble.measurableEmbedding T
    rw [← hmp.integral_comp' (g := f)]
  rw [hconv S_a (D ×ˢ Ioo a (a + Lz)) hpre_a, hconv (PipeFund Lz) (D ×ˢ Ioo 0 Lz) hpre_0]
  have hbox_int (c : ℝ) : IntegrableOn (fun q : Horizontal × ℝ => f (assemble q)) (D ×ˢ Ioo c (c + Lz)) := by
    let K : Set (Horizontal × ℝ) := {xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 ≤ 1} ×ˢ Icc c (c + Lz)
    have hKc : IsCompact K := closedHorizDisk_compact.prod isCompact_Icc
    have hsub : D ×ˢ Ioo c (c + Lz) ⊆ K :=
      Set.prod_mono (fun xh (hxh : xh 0 ^ 2 + xh 1 ^ 2 < 1) => le_of_lt hxh) Ioo_subset_Icc_self
    have hcont_K : ContinuousOn (fun q : Horizontal × ℝ => f (assemble q)) K :=
      hf.comp assemble_continuous.continuousOn fun ⟨xh, z⟩ hq => by
        change (assemble (xh, z)) 0 ^ 2 + (assemble (xh, z)) 1 ^ 2 ≤ 1
        simpa [assemble_point, mkSpace3] using hq.1
    exact (hcont_K.integrableOn_compact hKc).mono_set hsub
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
  refine setIntegral_congr_fun hD_meas ?_
  intro xh hxh
  change xh 0 ^ 2 + xh 1 ^ 2 < 1 at hxh
  have hper_z : Function.Periodic (fun z => f (assemble (xh, z))) Lz := fun z => by
    dsimp only
    have hsh : assemble (xh, z + Lz) = shiftZ Lz (assemble (xh, z)) := by
      ext i; fin_cases i <;> simp [assemble_point, shiftZ, mkSpace3]
    rw [hsh]
    exact hp (assemble (xh, z)) (by simpa [PipeOpen, assemble_point, mkSpace3] using hxh)
  dsimp only
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + Lz),
    ← intervalIntegral.integral_of_le hL.le]
  simpa [zero_add] using hper_z.intervalIntegral_add_eq a 0

/-- For a smooth `Lz`-periodic function on `closedPipe`, its classical `L²` norms up to order 2
are each bounded by `normH2Pipe Lz g`. -/
private lemma smooth_closed_partial_norms_le_H2 {Lz : ℝ} (hL : 0 < Lz) {g : Space3 → Space3}
    (hg : ContDiffOn ℝ ∞ g closedPipe) (hp : ∀ x ∈ PipeOpen, g (shiftZ Lz x) = g x) :
    normL2Pipe Lz g ≤ normH2Pipe Lz g ∧
    (∀ i : Fin 3, normL2Pipe Lz (partial3 i g) ≤ normH2Pipe Lz g) ∧
    (∀ i j : Fin 3, normL2Pipe Lz (partial3 i (partial3 j g)) ≤ normH2Pipe Lz g) := by
  have hpart1 (j : Fin 3) : HasWeakDerivPipe Lz j g (partial3 j g) := by
    let dj : Space3 → Space3 := fun x => fderivWithin ℝ g closedPipe x (basis3 j)
    have hdj_c : ContinuousOn dj closedPipe :=
      ((hg.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hdj_eq : ∀ x ∈ PipeOpen, partial3 j g x = dj x := fun x hx => by
      unfold dj partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hcl := real_vector_classical hL hg.continuousOn ((hg.mono open_sub_closed).differentiableOn (by simp))
      hdj_c hdj_eq hp
    have hae : dj =ᵐ[pipeMeasure Lz] partial3 j g := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hdj_eq x hx.1).symm
    refine ⟨hcl.1, hcl.2.1.ae_eq hae, fun φ hφ => ?_⟩
    rw [hcl.2.2 φ hφ]; congr 1
    exact integral_congr_ae (hae.mono fun x hx => by simp [hx])
  have hdj_smooth (j : Fin 3) :
      ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ g closedPipe x (basis3 j)) closedPipe :=
    (hg.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hdj_per (j : Fin 3) : ∀ x ∈ PipeOpen,
      fderivWithin ℝ g closedPipe (shiftZ Lz x) (basis3 j) = fderivWithin ℝ g closedPipe x (basis3 j) := by
    intro x hx
    have hx' : shiftZ Lz x ∈ PipeOpen := by
      change (shiftZ Lz x) 0 ^ 2 + (shiftZ Lz x) 1 ^ 2 < 1
      exact hx
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx') open_sub_closed),
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hev : (fun y => g (y + mkSpace3 0 0 Lz)) =ᶠ[𝓝 x] g := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh]; exact hp y hy
    have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    have hfd := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right, hsh] at hfd
    exact congrArg (fun L => L (basis3 j)) hfd
  have hpart2 (i j : Fin 3) : HasWeakDerivPipe Lz i (weakDerivPipe Lz j g) (partial3 i (partial3 j g)) := by
    let dj : Space3 → Space3 := fun x => fderivWithin ℝ g closedPipe x (basis3 j)
    let dij : Space3 → Space3 := fun x => fderivWithin ℝ dj closedPipe x (basis3 i)
    have hdij_c : ContinuousOn dij closedPipe :=
      (((hdj_smooth j).fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hdj_eq : ∀ x ∈ PipeOpen, partial3 j g x = dj x := fun x hx => by
      unfold dj partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hdij_eq : ∀ x ∈ PipeOpen, partial3 i dj x = dij x := fun x hx => by
      unfold dij partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hdij_eq2 : ∀ x ∈ PipeOpen, partial3 i (partial3 j g) x = dij x := fun x hx => by
      rw [← hdij_eq x hx]; unfold partial3
      have hev : partial3 j g =ᶠ[𝓝 x] dj := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hdj_eq y hy
      exact congrArg (fun L => L (basis3 i)) (hev.fderiv_eq (𝕜 := ℝ))
    have hcl := real_vector_classical hL (hdj_smooth j).continuousOn
      (((hdj_smooth j).mono open_sub_closed).differentiableOn (by simp)) hdij_c hdij_eq (hdj_per j)
    have hae_j : weakDerivPipe Lz j g =ᵐ[pipeMeasure Lz] dj := by
      filter_upwards [real_weakDerivPipe_eq_ae hL (hpart1 j), ae_restrict_mem (fund_measurable Lz)] with x h1 hx
      rw [h1, hdj_eq x hx.1]
    have hae_ij : dij =ᵐ[pipeMeasure Lz] partial3 i (partial3 j g) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hdij_eq2 x hx.1).symm
    refine ⟨hcl.1.ae_eq hae_j.symm, hcl.2.1.ae_eq hae_ij, fun φ hφ => ?_⟩
    change (∫ x, partial3 i φ x • weakDerivPipe Lz j g x ∂pipeMeasure Lz) =
      -(∫ x, φ x • partial3 i (partial3 j g) x ∂pipeMeasure Lz)
    rw [integral_congr_ae (hae_j.mono fun x hx => by rw [hx])]
    have h2 := hcl.2.2 φ hφ
    change (∫ x, partial3 i φ x • dj x ∂pipeMeasure Lz) = -(∫ x, φ x • dij x ∂pipeMeasure Lz) at h2
    rw [h2]; congr 1
    exact integral_congr_ae (hae_ij.mono fun x hx => by dsimp only; rw [hx])
  refine ⟨(normL2Pipe_le_normH1Pipe g).trans (normH1Pipe_le_normH2Pipe g), ?_, ?_⟩
  · intro i
    rw [← normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (hpart1 i))]
    have h1 : normL2Pipe Lz (weakDerivPipe Lz i g) ≤ normGradL2Pipe Lz g :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => normL2Pipe Lz (weakDerivPipe Lz k g) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 : normGradL2Pipe Lz g ≤ normH1Pipe Lz g :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    exact h1.trans (h2.trans (normH1Pipe_le_normH2Pipe g))
  · intro i j
    rw [← normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (hpart2 i j))]
    have h1 : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j g)) ≤ normHessL2Pipe Lz g := by
      refine Real.le_sqrt_of_sq_le ?_
      have hs1 : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j g)) ^ 2 ≤
          ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz k g)) ^ 2 :=
        Finset.single_le_sum (f := fun k => normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz k g)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hs2 : ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz k g)) ^ 2 ≤
          ∑ m : Fin 3, ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz m (weakDerivPipe Lz k g)) ^ 2 :=
        Finset.single_le_sum (f := fun m => ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz m (weakDerivPipe Lz k g)) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact hs1.trans hs2
    have h2 : normHessL2Pipe Lz g ≤ normH2Pipe Lz g :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    exact h1.trans h2

/-- Second-order integral Taylor identity along a line segment inside `PipeOpen`. -/
private lemma taylor2_segment_bound {g : Space3 → Space3} (hg : ContDiffOn ℝ ∞ g PipeOpen)
    {x q : Space3} (hx : x ∈ PipeOpen) (hq : q ∈ PipeOpen) {R : ℝ} (hR : 0 ≤ R)
    (hdiff : ∀ i : Fin 3, |q i - x i| ≤ R) :
    ‖g x‖ ≤ ‖g q‖ + R * (∑ i : Fin 3, ‖partial3 i g q‖) +
      R ^ 2 * ∫ t in Ioo (0 : ℝ) 1, t * ∑ i : Fin 3, ∑ j : Fin 3,
        ‖partial3 i (partial3 j g) (x + t • (q - x))‖ := by
  let v : Space3 := q - x
  let γ : ℝ → Space3 := fun t => x + t • v
  have hγ_open : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ PipeOpen := fun t ht => by
    have heq : γ t = (1 - t) • x + t • q := by dsimp only [γ, v]; module
    rw [heq]; exact pipeOpen_convex hx hq (by linarith [ht.2]) ht.1 (by ring)
  have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
  have hγ_deriv (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  let h : ℝ → Space3 := fun t => g (γ t)
  let h1 : ℝ → Space3 := fun t => ∑ i : Fin 3, v i • partial3 i g (γ t)
  let h2 : ℝ → Space3 := fun t => ∑ i : Fin 3, ∑ j : Fin 3, (v i * v j) • partial3 i (partial3 j g) (γ t)
  have hv_decomp : v = ∑ i : Fin 3, v i • basis3 i := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three, basis3]
  have hh_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt h (h1 t) t := by
    have hfd : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) :=
      ((hg.differentiableOn (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds (hγ_open t ht))).hasFDerivAt
    have hc := hfd.comp_hasDerivAt t (hγ_deriv t)
    refine hc.congr_deriv ?_
    conv_lhs => rw [hv_decomp]
    simp only [map_sum, map_smul, partial3, h1]
  have hpart_sm (j : Fin 3) : ContDiffOn ℝ ∞ (partial3 j g) PipeOpen := by
    have h1' : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ g PipeOpen y (basis3 j)) PipeOpen :=
      (hg.fderivWithin pipeOpen_isOpen.uniqueDiffOn (m := ∞) (by simp)).clm_apply contDiffOn_const
    exact h1'.congr fun y hy => by unfold partial3; rw [fderivWithin_of_isOpen pipeOpen_isOpen hy]
  have hh1_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt h1 (h2 t) t := by
    have hterm (j : Fin 3) : HasDerivAt (fun s => v j • partial3 j g (γ s))
        (∑ i : Fin 3, (v i * v j) • partial3 i (partial3 j g) (γ t)) t := by
      have hfd : HasFDerivAt (partial3 j g) (fderiv ℝ (partial3 j g) (γ t)) (γ t) :=
        (((hpart_sm j).differentiableOn (by simp)).differentiableAt
          (pipeOpen_isOpen.mem_nhds (hγ_open t ht))).hasFDerivAt
      have hc := (hfd.comp_hasDerivAt t (hγ_deriv t)).const_smul (v j)
      refine hc.congr_deriv ?_
      conv_lhs => rw [hv_decomp]
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, partial3]
      exact Finset.sum_congr rfl fun i _ => by rw [← hv_decomp, mul_comm (v j) (v i)]
    have hsum : HasDerivAt h1 (∑ j : Fin 3, ∑ i : Fin 3, (v i * v j) • partial3 i (partial3 j g) (γ t)) t :=
      HasDerivAt.fun_sum fun j _ => hterm j
    exact hsum.congr_deriv Finset.sum_comm
  let F : ℝ → Space3 := fun t => t • h1 t - h t
  have hF_deriv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt F (t • h2 t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    refine (((hasDerivAt_id t).smul (hh1_deriv t ht)).sub (hh_deriv t ht)).congr_deriv ?_
    simp only [id_eq, one_smul, add_sub_cancel_right]
  have hpart2_cont (i j : Fin 3) : ContinuousOn (partial3 i (partial3 j g)) PipeOpen := by
    have hc : ContinuousOn (fun y => fderivWithin ℝ (partial3 j g) PipeOpen y (basis3 i)) PipeOpen :=
      (((hpart_sm j).fderivWithin pipeOpen_isOpen.uniqueDiffOn (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    exact hc.congr fun y hy => by dsimp only; unfold partial3; rw [fderivWithin_of_isOpen pipeOpen_isOpen hy]
  have hh2_cont : ContinuousOn (fun t => t • h2 t) (Icc 0 1) := by
    refine continuousOn_id.smul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ?_)
    exact ((hpart2_cont i j).comp hγ_cont.continuousOn hγ_open).const_smul (v i * v j)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hh2_cont.intervalIntegrable_of_Icc zero_le_one)
  have hgx_eq : g x = g q - h1 1 + ∫ t in (0 : ℝ)..1, t • h2 t := by
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = q := by simp [γ, v]
    have hF1 : F 1 = h1 1 - g q := by simp [F, h, hγ1]
    have hF0 : F 0 = -g x := by simp [F, h, hγ0]
    rw [hF1, hF0] at hftc
    have : g x = g q - h1 1 + (h1 1 - g q - -g x) := by abel
    rw [← hftc] at this; exact this
  have hnorm_h1 : ‖h1 1‖ ≤ R * ∑ i : Fin 3, ‖partial3 i g q‖ := by
    have hγ1 : γ 1 = q := by simp [γ, v]
    dsimp only [h1]; rw [hγ1]
    calc ‖∑ i : Fin 3, v i • partial3 i g q‖
        ≤ ∑ i : Fin 3, ‖v i • partial3 i g q‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 3, R * ‖partial3 i g q‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hdiff i) (norm_nonneg _)
      _ = R * ∑ i : Fin 3, ‖partial3 i g q‖ := (Finset.mul_sum _ _ _).symm
  have hnorm_int : ‖∫ t in (0 : ℝ)..1, t • h2 t‖ ≤
      R ^ 2 * ∫ t in Ioo (0 : ℝ) 1, t * ∑ i : Fin 3, ∑ j : Fin 3,
        ‖partial3 i (partial3 j g) (γ t)‖ := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hrhs_cont : ContinuousOn (fun t : ℝ => t * ∑ i : Fin 3, ∑ j : Fin 3,
        ‖partial3 i (partial3 j g) (γ t)‖) (Icc 0 1) :=
      continuousOn_id.mul (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => ((hpart2_cont i j).comp hγ_cont.continuousOn hγ_open).norm)
    have hrhs_int : IntegrableOn (fun t : ℝ => t * ∑ i : Fin 3, ∑ j : Fin 3,
        ‖partial3 i (partial3 j g) (γ t)‖) (Ioo 0 1) :=
      (hrhs_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae ((hh2_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).norm
      (hrhs_int.const_mul (R ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    have hh2_le : ‖h2 t‖ ≤ R ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ‖partial3 i (partial3 j g) (γ t)‖ := by
      dsimp only [h2]
      calc ‖∑ i : Fin 3, ∑ j : Fin 3, (v i * v j) • partial3 i (partial3 j g) (γ t)‖
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖(v i * v j) • partial3 i (partial3 j g) (γ t)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, R ^ 2 * ‖partial3 i (partial3 j g) (γ t)‖ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hdiff i) (hdiff j) (abs_nonneg _) hR) (norm_nonneg _)
        _ = R ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ‖partial3 i (partial3 j g) (γ t)‖ := by
            simp_rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hh2_le ht.1.le
    linarith only [hmul]
  calc ‖g x‖ = ‖(g q - h1 1) + ∫ t in (0 : ℝ)..1, t • h2 t‖ := by rw [hgx_eq]
    _ ≤ ‖g q - h1 1‖ + ‖∫ t in (0 : ℝ)..1, t • h2 t‖ := norm_add_le _ _
    _ ≤ (‖g q‖ + ‖h1 1‖) + ‖∫ t in (0 : ℝ)..1, t • h2 t‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖g q‖ + R * (∑ i : Fin 3, ‖partial3 i g q‖) +
        R ^ 2 * ∫ t in Ioo (0 : ℝ) 1, t * ∑ i : Fin 3, ∑ j : Fin 3,
          ‖partial3 i (partial3 j g) (γ t)‖ := by linarith only [hnorm_h1, hnorm_int]

/-- Elementary Cauchy–Schwarz bound on a measurable subset `S` of finite measure. -/
private lemma setIntegral_norm_le_sqrt_mul_L2 {S : Set Space3}
    (hS_fin : volume S ≠ ⊤) {f : Space3 → Space3}
    (hf : IntegrableOn (fun y => ‖f y‖ ^ 2) S) (hf1 : IntegrableOn (fun y => ‖f y‖) S) :
    ∫ y in S, ‖f y‖ ≤ Real.sqrt (volume.real S) * Real.sqrt (∫ y in S, ‖f y‖ ^ 2) := by
  have hmem1 : MemLp (fun _ : Space3 => (1 : ℝ)) 2 (volume.restrict S) := by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin.lt_top⟩
    exact memLp_const (1 : ℝ)
  have hmem2 : MemLp (fun y => ‖f y‖) 2 (volume.restrict S) :=
    (memLp_two_iff_integrable_sq_norm hf1.aestronglyMeasurable).mpr
      (hf.congr (ae_of_all _ fun y => by simp [Real.norm_eq_abs, sq_abs]))
  have hcs := abs_real_inner_le_norm (hmem1.toLp _) (hmem2.toLp _)
  have hinner : inner ℝ (hmem1.toLp (fun _ => (1 : ℝ))) (hmem2.toLp (fun y => ‖f y‖)) =
      ∫ y in S, ‖f y‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem1.coeFn_toLp, hmem2.coeFn_toLp] with y h1 h2
    rw [h1, h2, Real.inner_apply, one_mul]
  have hn1 : ‖hmem1.toLp (fun _ => (1 : ℝ))‖ = Real.sqrt (volume.real S) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine (integral_congr_ae (hmem1.coeFn_toLp.mono fun y hy => by
      change inner ℝ ((hmem1.toLp (fun _ => (1 : ℝ))) y) ((hmem1.toLp (fun _ => (1 : ℝ))) y) = (1 : ℝ)
      rw [hy, Real.inner_apply, mul_one])).trans ?_
    simp [Measure.real]
  have hn2 : ‖hmem2.toLp (fun y => ‖f y‖)‖ = Real.sqrt (∫ y in S, ‖f y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    exact integral_congr_ae (hmem2.coeFn_toLp.mono fun y hy => by
      change inner ℝ ((hmem2.toLp (fun y => ‖f y‖)) y) ((hmem2.toLp (fun y => ‖f y‖)) y) = ‖f y‖ ^ 2
      rw [hy, Real.inner_apply, sq])
  rw [hinner, hn1, hn2] at hcs
  exact (le_abs_self _).trans hcs

/-- Volume of an axis-aligned open box in `Space3`. -/
private lemma open_box_volume {a0 b0 a1 b1 a2 b2 : ℝ} (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    volume { q : Space3 | q 0 ∈ Ioo a0 b0 ∧ q 1 ∈ Ioo a1 b1 ∧ q 2 ∈ Ioo a2 b2 } =
      ENNReal.ofReal ((b0 - a0) * (b1 - a1) * (b2 - a2)) := by
  let e : Space3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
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

private lemma closed_box_compact (a0 b0 a1 b1 a2 b2 : ℝ) :
    IsCompact { q : Space3 | q 0 ∈ Icc a0 b0 ∧ q 1 ∈ Icc a1 b1 ∧ q 2 ∈ Icc a2 b2 } := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] Space3 := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have him : e '' (Set.univ.pi ![Icc a0 b0, Icc a1 b1, Icc a2 b2]) =
      { q : Space3 | q 0 ∈ Icc a0 b0 ∧ q 1 ∈ Icc a1 b1 ∧ q 2 ∈ Icc a2 b2 } := by
    ext q; constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨by simpa [e] using hf 0, by simpa [e] using hf 1, by simpa [e] using hf 2⟩
    · intro hq
      refine ⟨fun c => q c, ?_, by ext c; rfl⟩
      intro c; fin_cases c <;> simp [hq.1, hq.2.1, hq.2.2]
  rw [← him]
  exact (isCompact_univ_pi fun c => by fin_cases c <;> exact isCompact_Icc).image e.continuous

/-- Cauchy–Schwarz on any subset `S ⊆ PipeOpen ∩ {y 2 ∈ (a, a + Lz)}` for smooth `Lz`-periodic `f`. -/
private lemma setIntegral_norm_le_sqrt_mul_pipeL2 {Lz a : ℝ} (hL : 0 < Lz) {S : Set Space3}
    (hS_sub : S ⊆ { y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz) })
    {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hfp : ∀ y ∈ PipeOpen, f (shiftZ Lz y) = f y) :
    ∫ y in S, ‖f y‖ ≤ Real.sqrt (volume.real S) * normL2Pipe Lz f := by
  let S_a : Set Space3 := { y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz) }
  let K : Set Space3 := closedPipe ∩ { y : Space3 | y 2 ∈ Icc a (a + Lz) }
  have hKc : IsCompact K := by
    have hbox : K = assemble '' ({xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 ≤ 1} ×ˢ Icc a (a + Lz)) := by
      ext y; constructor
      · intro hy
        refine ⟨(![y 0, y 1], y 2), ⟨?_, hy.2⟩, ?_⟩
        · exact hy.1
        · ext c; fin_cases c <;> simp [assemble_point, mkSpace3]
      · rintro ⟨⟨xh, z⟩, ⟨hxh, hz⟩, rfl⟩
        exact ⟨by simpa [closedPipe, radSq3, assemble_point, mkSpace3] using hxh,
          by simpa [assemble_point, mkSpace3] using hz⟩
    rw [hbox]
    exact (closedHorizDisk_compact.prod isCompact_Icc).image assemble_continuous
  have hSa_sub_K : S_a ⊆ K := fun y hy => ⟨open_sub_closed hy.1, Ioo_subset_Icc_self hy.2⟩
  have hSa_int2 : IntegrableOn (fun y => ‖f y‖ ^ 2) S_a :=
    ((hf.continuousOn.norm.pow 2).mono Set.inter_subset_left |>.integrableOn_compact hKc).mono_set hSa_sub_K
  have hSa_int1 : IntegrableOn (fun y => ‖f y‖) S_a :=
    ((hf.continuousOn.norm).mono Set.inter_subset_left |>.integrableOn_compact hKc).mono_set hSa_sub_K
  have hS_fin : volume S ≠ ⊤ := by
    have hsub_box : S ⊆ { y : Space3 | y 0 ∈ Ioo (-1) 1 ∧ y 1 ∈ Ioo (-1) 1 ∧ y 2 ∈ Ioo a (a + Lz) } :=
      fun y hy => by
        have h' := hS_sub hy
        have hopen : y 0 ^ 2 + y 1 ^ 2 < 1 := h'.1
        have h0 : y 0 ^ 2 < 1 := by linarith [hopen, sq_nonneg (y 1)]
        have h1 : y 1 ^ 2 < 1 := by linarith [hopen, sq_nonneg (y 0)]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, h'.2⟩
    have hvol := open_box_volume (a0 := (-1 : ℝ)) (b0 := 1) (a1 := (-1 : ℝ)) (b1 := 1)
      (a2 := a) (b2 := a + Lz) (by norm_num) (by norm_num) (by linarith)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub_box).trans hvol.le)
  have hcs := setIntegral_norm_le_sqrt_mul_L2 hS_fin (hSa_int2.mono_set hS_sub) (hSa_int1.mono_set hS_sub)
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hmono : ∫ y in S, ‖f y‖ ^ 2 ≤ ∫ y in S_a, ‖f y‖ ^ 2 :=
    setIntegral_mono_set hSa_int2 (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hS_sub)
  have hshift : ∫ y in S_a, ‖f y‖ ^ 2 = ∫ y in PipeFund Lz, ‖f y‖ ^ 2 :=
    periodic_pipe_integral_shift hL (hf.continuousOn.norm.pow 2)
      (fun y hy => by dsimp only [Pi.pow_apply]; rw [hfp y hy]) a
  have hmem : MemLp f 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hf.continuousOn.mono (fun y hy => open_sub_closed hy.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.continuousOn.norm.pow 2))
  have hsq_eq : ∫ y in PipeFund Lz, ‖f y‖ ^ 2 = normL2Pipe Lz f ^ 2 :=
    (normL2Pipe_sq_eq_integral hmem).symm
  rw [hshift, hsq_eq] at hmono
  exact (Real.sqrt_le_sqrt hmono).trans_eq (Real.sqrt_sq ENNReal.toReal_nonneg)

/-- Affine scaling + Fubini bound for the 2nd-order remainder term over the inscribed box `Q`. -/
private lemma remainder_box_bound {Lz : ℝ} (hL : 0 < Lz) {x : Space3} (hx : x ∈ PipeFund Lz)
    {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hfp : ∀ y ∈ PipeOpen, f (shiftZ Lz y) = f y) :
    let a : ℝ := x 2 - Lz / 2
    let Q : Set Space3 := { q : Space3 | q 0 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
      q 1 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧ q 2 ∈ Ioo a (a + Lz) }
    IntegrableOn (fun q => ∫ t in Ioo (0 : ℝ) 1, t * ‖f (x + t • (q - x))‖) Q ∧
    ∫ q in Q, ∫ t in Ioo (0 : ℝ) 1, t * ‖f (x + t • (q - x))‖ ≤
      2 * Real.sqrt Lz * normL2Pipe Lz f := by
  intro a Q
  let S_a : Set Space3 := { y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz) }
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_Ioo.preimage (coord3_continuous 0).measurable).inter
      ((measurableSet_Ioo.preimage (coord3_continuous 1).measurable).inter
        (measurableSet_Ioo.preimage (coord3_continuous 2).measurable))
  have hQ_vol : volume Q = ENNReal.ofReal Lz := by
    have h1 := open_box_volume (a0 := -(1 / 2 : ℝ)) (b0 := 1 / 2) (a1 := -(1 / 2 : ℝ)) (b1 := 1 / 2)
      (a2 := a) (b2 := a + Lz) (by norm_num) (by norm_num) (by linarith)
    have h2 : ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) * ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) * (a + Lz - a) = Lz := by ring
    rwa [h2] at h1
  have hQ_sub_Sa : Q ⊆ S_a := fun q hq => by
    refine ⟨?_, hq.2.2⟩
    change q 0 ^ 2 + q 1 ^ 2 < 1
    have h0 : q 0 ^ 2 < 1 / 4 := by nlinarith [hq.1.1, hq.1.2]
    have h1 : q 1 ^ 2 < 1 / 4 := by nlinarith [hq.2.1.1, hq.2.1.2]
    linarith
  have hQ_cl_comp : IsCompact (closure Q) := by
    have hsub : Q ⊆ { q : Space3 | q 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        q 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ q 2 ∈ Icc a (a + Lz) } :=
      fun q hq => ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2.1, Ioo_subset_Icc_self hq.2.2⟩
    have hK := closed_box_compact (-(1 / 2 : ℝ)) (1 / 2) (-(1 / 2 : ℝ)) (1 / 2) a (a + Lz)
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  let F : ℝ × Space3 → ℝ := fun p => p.1 * ‖f (x + p.1 • (p.2 - x))‖
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closure Q) := by
    have hmap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closure Q, x + p.1 • (p.2 - x) ∈ closedPipe := fun p hp => by
      have hq_cl : p.2 ∈ closedPipe :=
        closure_minimal (fun q hq => open_sub_closed (hQ_sub_Sa hq).1) closedPipe_isClosed hp.2
      have heq : x + p.1 • (p.2 - x) = (1 - p.1) • x + p.1 • p.2 := by module
      rw [heq]; exact closedPipe_convex (open_sub_closed hx.1) hq_cl (by linarith [hp.1.2]) hp.1.1 (by ring)
    exact continuousOn_fst.mul ((hf.continuousOn.comp
      (by fun_prop : Continuous fun p : ℝ × Space3 => x + p.1 • (p.2 - x)).continuousOn hmap).norm)
  have hF_int : Integrable F ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Q)) := by
    rw [Measure.prod_restrict]
    exact (hF_cont.integrableOn_compact (isCompact_Icc.prod hQ_cl_comp)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self subset_closure)
  refine ⟨hF_int.integral_prod_right, ?_⟩
  have hfub : ∫ q in Q, ∫ t in Ioo (0 : ℝ) 1, F (t, q) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ q in Q, F (t, q) :=
    (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)
  change ∫ q in Q, ∫ t in Ioo (0 : ℝ) 1, F (t, q) ≤ _
  rw [hfub]
  have hslice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∫ q in Q, F (t, q) ≤ t ^ (-(1 / 2 : ℝ)) * Real.sqrt Lz * normL2Pipe Lz f := by
    dsimp only [F]
    rw [integral_const_mul]
    let φ : Space3 → Space3 := fun q => (1 - t) • x + t • q
    let S_t : Set Space3 := φ '' Q
    have hφ_eq (q : Space3) : x + t • (q - x) = φ q := by dsimp only [φ]; module
    simp_rw [hφ_eq]
    have hSt_meas : MeasurableSet S_t := by
      have h1 : S_t = (fun y => (1 - t) • x + y) '' ((fun q => t • q) '' Q) := by
        ext y; constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨t • q, ⟨q, hq, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
      rw [h1]
      have he1 : MeasurableEmbedding (fun q : Space3 => t • q) :=
        (Homeomorph.smulOfNeZero t ht.1.ne').measurableEmbedding
      have he2 : MeasurableEmbedding (fun y : Space3 => (1 - t) • x + y) :=
        (Homeomorph.addLeft ((1 - t) • x)).measurableEmbedding
      exact he2.measurableSet_image.mpr (he1.measurableSet_image.mpr hQ_meas)
    have hSt_sub : S_t ⊆ S_a := by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨pipeOpen_convex hx.1 (hQ_sub_Sa hq).1 (by linarith [ht.2]) ht.1.le (by ring), ?_⟩
      have hz : (φ q) 2 = (1 - t) * x 2 + t * q 2 := by simp [φ]
      have hq2 := hq.2.2
      dsimp only [a] at hq2 ⊢
      rw [hz]
      constructor <;> nlinarith [hq2.1, hq2.2, ht.1, ht.2, hL]
    -- Change of variables for any `g : Space3 → ℝ`: `∫ q in Q, g (φ q) = t⁻³ * ∫ y in S_t, g y`
    have hcov_fn (g : Space3 → ℝ) : ∫ q in Q, g (φ q) = (t ^ 3)⁻¹ * ∫ y in S_t, g y := by
      rw [← integral_indicator hQ_meas, ← integral_indicator hSt_meas]
      have hind : ∀ q : Space3, Q.indicator (fun q => g (φ q)) q =
          S_t.indicator g ((1 - t) • x + t • q) := fun q => by
        by_cases hq : q ∈ Q
        · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show (1 - t) • x + t • q ∈ S_t from ⟨q, hq, rfl⟩)]
        · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem]
          rintro ⟨q', hq', heq⟩
          have : q' = q := smul_right_injective Space3 ht.1.ne' (add_left_cancel heq)
          exact hq (this ▸ hq')
      simp_rw [hind]
      have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
        (f := fun z => S_t.indicator g ((1 - t) • x + z)) t (hR := ht.1.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsc
      rw [hsc, integral_add_left_eq_self]
    have hSt_vol_real : volume.real S_t = t ^ 3 * Lz := by
      have h1 := hcov_fn (fun _ => (1 : ℝ))
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hQ_vol,
        ENNReal.toReal_ofReal hL.le] at h1
      have ht3 : (t ^ 3 : ℝ) ≠ 0 := pow_ne_zero 3 ht.1.ne'
      have h2 := congrArg (fun u => t ^ 3 * u) h1
      rw [← mul_assoc, mul_inv_cancel₀ ht3, one_mul] at h2
      exact h2.symm
    rw [hcov_fn (fun y => ‖f y‖)]
    have hcs := setIntegral_norm_le_sqrt_mul_pipeL2 hL hSt_sub hf hfp
    rw [hSt_vol_real] at hcs
    have hsqrt : Real.sqrt (t ^ 3 * Lz) = t ^ (3 / 2 : ℝ) * Real.sqrt Lz := by
      rw [Real.sqrt_mul (pow_nonneg ht.1.le 3), Real.sqrt_eq_rpow, ← Real.rpow_natCast t 3,
        ← Real.rpow_mul ht.1.le]
      norm_num
    rw [hsqrt] at hcs
    calc t * ((t ^ 3)⁻¹ * ∫ y in S_t, ‖f y‖)
        ≤ t * ((t ^ 3)⁻¹ * (t ^ (3 / 2 : ℝ) * Real.sqrt Lz * normL2Pipe Lz f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (pow_nonneg ht.1.le 3))) ht.1.le
      _ = (t * (t ^ 3)⁻¹ * t ^ (3 / 2 : ℝ)) * Real.sqrt Lz * normL2Pipe Lz f := by ring
      _ = t ^ (-(1 / 2 : ℝ)) * Real.sqrt Lz * normL2Pipe Lz f := by
          congr 2
          have ht1 : t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
          have ht3 : (t ^ 3)⁻¹ = t ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_natCast t 3, ← Real.rpow_neg ht.1.le]; rfl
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
    ((hint_rpow.mul_const (Real.sqrt Lz)).mul_const (normL2Pipe Lz f))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hslice t ht)
  rw [integral_mul_const, integral_mul_const, hval_rpow] at hle
  exact hle

/-- Elementary 3D Sobolev embedding `H²(Ω_L) ↪ L^∞(Ω_L)` on `PipeFund Lz` for smooth
`Lz`-periodic fields on `closedPipe`. -/
theorem sobolev_Linf_of_H2_closed {Lz : ℝ} (hL : 0 < Lz) {g : Space3 → Space3}
    (hg : ContDiffOn ℝ ∞ g closedPipe) (hp : ∀ x ∈ PipeOpen, g (shiftZ Lz x) = g x)
    {x : Space3} (hx : x ∈ PipeFund Lz) :
    ‖g x‖ ≤ sobolevLinfConst Lz * normH2Pipe Lz g := by
  let a : ℝ := x 2 - Lz / 2
  let Q : Set Space3 := { q : Space3 | q 0 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
    q 1 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧ q 2 ∈ Ioo a (a + Lz) }
  let S_a : Set Space3 := { y : Space3 | y ∈ PipeOpen ∧ y 2 ∈ Ioo a (a + Lz) }
  let R : ℝ := max (3 / 2 : ℝ) (Lz / 2)
  have hR : 0 ≤ R := le_trans (by norm_num) (le_max_left _ _)
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_Ioo.preimage (coord3_continuous 0).measurable).inter
      ((measurableSet_Ioo.preimage (coord3_continuous 1).measurable).inter
        (measurableSet_Ioo.preimage (coord3_continuous 2).measurable))
  have hQ_vol : volume Q = ENNReal.ofReal Lz := by
    have h1 := open_box_volume (a0 := -(1 / 2 : ℝ)) (b0 := 1 / 2) (a1 := -(1 / 2 : ℝ)) (b1 := 1 / 2)
      (a2 := a) (b2 := a + Lz) (by norm_num) (by norm_num) (by linarith)
    have h2 : ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) * ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) * (a + Lz - a) = Lz := by ring
    rwa [h2] at h1
  have hQ_vol_real : volume.real Q = Lz := by rw [Measure.real, hQ_vol, ENNReal.toReal_ofReal hL.le]
  have hQ_fin : volume Q ≠ ⊤ := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top
  have hQ_sub_Sa : Q ⊆ S_a := fun q hq => by
    refine ⟨?_, hq.2.2⟩
    change q 0 ^ 2 + q 1 ^ 2 < 1
    have h0 : q 0 ^ 2 < 1 / 4 := by nlinarith [hq.1.1, hq.1.2]
    have h1 : q 1 ^ 2 < 1 / 4 := by nlinarith [hq.2.1.1, hq.2.1.2]
    linarith
  have hQ_diff : ∀ q ∈ Q, ∀ i : Fin 3, |q i - x i| ≤ R := fun q hq i => by
    have hx0 : |x 0| < 1 := by
      have : x 0 ^ 2 < 1 := by linarith [hx.1, sq_nonneg (x 1)]
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hx1 : |x 1| < 1 := by
      have : x 1 ^ 2 < 1 := by linarith [hx.1, sq_nonneg (x 0)]
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    fin_cases i
    · have : |q 0 - x 0| ≤ 3 / 2 := by
        rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2, (abs_lt.mp hx0).1, (abs_lt.mp hx0).2]
      exact this.trans (le_max_left _ _)
    · have : |q 1 - x 1| ≤ 3 / 2 := by
        rw [abs_le]; constructor <;> linarith [hq.2.1.1, hq.2.1.2, (abs_lt.mp hx1).1, (abs_lt.mp hx1).2]
      exact this.trans (le_max_left _ _)
    · have : |q 2 - x 2| ≤ Lz / 2 := by
        have hq2 := hq.2.2; dsimp only [a] at hq2
        rw [abs_le]; constructor <;> linarith [hq2.1, hq2.2]
      exact this.trans (le_max_right _ _)
  let d1 (i : Fin 3) : Space3 → Space3 := fun y => fderivWithin ℝ g closedPipe y (basis3 i)
  have hd1_sm (i : Fin 3) : ContDiffOn ℝ ∞ (d1 i) closedPipe :=
    (hg.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd1_eq (i : Fin 3) : ∀ y ∈ PipeOpen, partial3 i g y = d1 i y := fun y hy => by
    unfold d1 partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
  have hd1_per (i : Fin 3) : ∀ y ∈ PipeOpen, d1 i (shiftZ Lz y) = d1 i y := fun y hy => by
    have hy' : shiftZ Lz y ∈ PipeOpen := hy
    rw [← hd1_eq i _ hy', ← hd1_eq i _ hy]
    unfold partial3
    have hev : (fun z => g (z + mkSpace3 0 0 Lz)) =ᶠ[𝓝 y] g := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz
      have hsh : z + mkSpace3 0 0 Lz = shiftZ Lz z := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh]; exact hp z hz
    have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    have hfd := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right, hsh] at hfd
    exact congrArg (fun L => L (basis3 i)) hfd
  let d2 (i j : Fin 3) : Space3 → Space3 := fun y => fderivWithin ℝ (d1 j) closedPipe y (basis3 i)
  have hd2_sm (i j : Fin 3) : ContDiffOn ℝ ∞ (d2 i j) closedPipe :=
    ((hd1_sm j).fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd2_eq (i j : Fin 3) : ∀ y ∈ PipeOpen, partial3 i (partial3 j g) y = d2 i j y := fun y hy => by
    have hev : partial3 j g =ᶠ[𝓝 y] d1 j := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz using hd1_eq j z hz
    change fderiv ℝ (partial3 j g) y (basis3 i) = fderivWithin ℝ (d1 j) closedPipe y (basis3 i)
    rw [hev.fderiv_eq (𝕜 := ℝ),
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
  have hd2_per (i j : Fin 3) : ∀ y ∈ PipeOpen, d2 i j (shiftZ Lz y) = d2 i j y := fun y hy => by
    have hy' : shiftZ Lz y ∈ PipeOpen := hy
    have h1 : d2 i j (shiftZ Lz y) = partial3 i (d1 j) (shiftZ Lz y) := by
      unfold d2 partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy') open_sub_closed)]
    have h2 : d2 i j y = partial3 i (d1 j) y := by
      unfold d2 partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
    rw [h1, h2]; unfold partial3
    have hev : (fun z => d1 j (z + mkSpace3 0 0 Lz)) =ᶠ[𝓝 y] d1 j := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz
      have hsh : z + mkSpace3 0 0 Lz = shiftZ Lz z := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh]; exact hd1_per j z hz
    have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    have hfd := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right, hsh] at hfd
    exact congrArg (fun L => L (basis3 i)) hfd
  have hpoint (q : Space3) (hq : q ∈ Q) :
      ‖g x‖ ≤ ‖g q‖ + R * (∑ i : Fin 3, ‖d1 i q‖) +
        R ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (q - x))‖ := by
    have htb := taylor2_segment_bound (hg.mono open_sub_closed) hx.1 (hQ_sub_Sa hq).1 hR (hQ_diff q hq)
    have h1 : ∑ i : Fin 3, ‖partial3 i g q‖ = ∑ i : Fin 3, ‖d1 i q‖ :=
      Finset.sum_congr rfl fun i _ => by rw [hd1_eq i q (hQ_sub_Sa hq).1]
    have h2 : ∫ t in Ioo (0 : ℝ) 1, t * ∑ i : Fin 3, ∑ j : Fin 3, ‖partial3 i (partial3 j g) (x + t • (q - x))‖ =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (q - x))‖ := by
      have hint_ij (i j : Fin 3) : IntegrableOn (fun t : ℝ => t * ‖d2 i j (x + t • (q - x))‖) (Ioo 0 1) := by
        have hmap : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (q - x) ∈ PipeOpen := fun t ht => by
          have heq : x + t • (q - x) = (1 - t) • x + t • q := by module
          rw [heq]; exact pipeOpen_convex hx.1 (hQ_sub_Sa hq).1 (by linarith [ht.2]) ht.1 (by ring)
        have hc : ContinuousOn (fun t : ℝ => t * ‖d2 i j (x + t • (q - x))‖) (Icc 0 1) :=
          continuousOn_id.mul (((hd2_sm i j).continuousOn.comp
            (by fun_prop : Continuous fun t : ℝ => x + t • (q - x)).continuousOn
            (fun t ht => open_sub_closed (hmap t ht))).norm)
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
          t * ∑ i : Fin 3, ∑ j : Fin 3, ‖partial3 i (partial3 j g) (x + t • (q - x))‖ =
          ∑ i : Fin 3, ∑ j : Fin 3, t * ‖d2 i j (x + t • (q - x))‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hpt : x + t • (q - x) ∈ PipeOpen := by
          have heq : x + t • (q - x) = (1 - t) • x + t • q := by module
          rw [heq]; exact pipeOpen_convex hx.1 (hQ_sub_Sa hq).1 (by linarith [ht.2.le]) ht.1.le (by ring)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hd2_eq i j _ hpt]
      rw [integral_congr_ae hae, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint_ij i j]
      exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => hint_ij i j
    rwa [h1, h2] at htb
  have hQ_cl_comp : IsCompact (closure Q) := by
    have hsub : Q ⊆ { q : Space3 | q 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        q 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ q 2 ∈ Icc a (a + Lz) } :=
      fun q hq => ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2.1, Ioo_subset_Icc_self hq.2.2⟩
    have hK := closed_box_compact (-(1 / 2 : ℝ)) (1 / 2) (-(1 / 2 : ℝ)) (1 / 2) a (a + Lz)
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  have hint_Q_cont {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe) :
      IntegrableOn (fun q => ‖f q‖) Q := by
    have hsub_cl : closure Q ⊆ closedPipe :=
      closure_minimal (fun q hq => open_sub_closed (hQ_sub_Sa hq).1) closedPipe_isClosed
    exact ((hf.continuousOn.norm.mono hsub_cl).integrableOn_compact hQ_cl_comp).mono_set subset_closure
  have hrem (i j : Fin 3) := remainder_box_bound hL hx (hd2_sm i j) (hd2_per i j)
  have hint_lhs : IntegrableOn (fun _ : Space3 => ‖g x‖) Q := integrableOn_const hQ_fin
  have hint_rhs1 := hint_Q_cont hg
  have hint_rhs2 : IntegrableOn (fun q => R * ∑ i : Fin 3, ‖d1 i q‖) Q :=
    (integrable_finset_sum _ fun i _ => hint_Q_cont (hd1_sm i)).const_mul R
  have hint_rhs3 : IntegrableOn (fun q => R ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (q - x))‖) Q :=
    (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hrem i j).1).const_mul (R ^ 2)
  have hint_bound := integral_mono_ae hint_lhs ((hint_rhs1.add hint_rhs2).add hint_rhs3)
    (by filter_upwards [ae_restrict_mem hQ_meas] with q hq using hpoint q hq)
  rw [setIntegral_const, hQ_vol_real, smul_eq_mul] at hint_bound
  erw [integral_add (hint_rhs1.add hint_rhs2) hint_rhs3, integral_add hint_rhs1 hint_rhs2] at hint_bound
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => hint_Q_cont (hd1_sm i),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hrem i j).1] at hint_bound
  have hsum_t3 : ∑ i : Fin 3, ∫ q in Q, ∑ j : Fin 3, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (q - x))‖ =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ q in Q, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (q - x))‖ :=
    Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => (hrem i j).1
  rw [hsum_t3] at hint_bound
  obtain ⟨hH2_0, hH2_1, hH2_2⟩ := smooth_closed_partial_norms_le_H2 hL hg hp
  have hd1_norm (i : Fin 3) : normL2Pipe Lz (d1 i) ≤ normH2Pipe Lz g := by
    rw [normL2Pipe_congr_ae (by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with y hy using (hd1_eq i y hy.1).symm)]
    exact hH2_1 i
  have hd2_norm (i j : Fin 3) : normL2Pipe Lz (d2 i j) ≤ normH2Pipe Lz g := by
    rw [normL2Pipe_congr_ae (by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with y hy using (hd2_eq i j y hy.1).symm)]
    exact hH2_2 i j
  have hB1 : ∫ q in Q, ‖g q‖ ≤ Real.sqrt Lz * normH2Pipe Lz g := by
    have h1 := setIntegral_norm_le_sqrt_mul_pipeL2 hL hQ_sub_Sa hg hp
    rw [hQ_vol_real] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hH2_0 (Real.sqrt_nonneg _))
  have hB2 : ∑ i : Fin 3, ∫ q in Q, ‖d1 i q‖ ≤ 3 * Real.sqrt Lz * normH2Pipe Lz g := by
    calc ∑ i : Fin 3, ∫ q in Q, ‖d1 i q‖
        ≤ ∑ _i : Fin 3, Real.sqrt Lz * normH2Pipe Lz g := Finset.sum_le_sum fun i _ => by
          have h1 := setIntegral_norm_le_sqrt_mul_pipeL2 hL hQ_sub_Sa (hd1_sm i) (hd1_per i)
          rw [hQ_vol_real] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (hd1_norm i) (Real.sqrt_nonneg _))
      _ = 3 * Real.sqrt Lz * normH2Pipe Lz g := by simp [Fin.sum_univ_three]; ring
  have hB3 : ∑ i : Fin 3, ∑ j : Fin 3, ∫ q in Q, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (q - x))‖ ≤
      18 * Real.sqrt Lz * normH2Pipe Lz g := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ∫ q in Q, ∫ t in Ioo (0 : ℝ) 1, t * ‖d2 i j (x + t • (q - x))‖
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 2 * Real.sqrt Lz * normH2Pipe Lz g :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (hrem i j).2.trans (mul_le_mul_of_nonneg_left (hd2_norm i j) (by positivity))
      _ = 18 * Real.sqrt Lz * normH2Pipe Lz g := by simp [Fin.sum_univ_three]; ring
  have hLz_mul : Lz * ‖g x‖ ≤ Real.sqrt Lz * (1 + 3 * R + 18 * R ^ 2) * normH2Pipe Lz g := by
    have h2' := mul_le_mul_of_nonneg_left hB2 hR
    have h3' := mul_le_mul_of_nonneg_left hB3 (sq_nonneg R)
    linarith only [hint_bound, hB1, h2', h3']
  have hdiv : ‖g x‖ ≤ (Real.sqrt Lz / Lz) * (1 + 3 * R + 18 * R ^ 2) * normH2Pipe Lz g := by
    have h1 : ‖g x‖ ≤ Real.sqrt Lz * (1 + 3 * R + 18 * R ^ 2) * normH2Pipe Lz g / Lz :=
      (le_div_iff₀ hL).mpr (by linarith only [hLz_mul])
    exact h1.trans_eq (by ring)
  have hsqrt_div : Real.sqrt Lz / Lz = Lz ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one Lz, ← Real.rpow_add hL]
    norm_num
  rw [hsqrt_div] at hdiv
  exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- Pointwise `L²` bound on `forcingField Lz μ u t` for any `t ∈ (0, Tmax)`. -/
lemma forcingField_normL2_le_H2_sq {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    normL2Pipe Lz (forcingField Lz μ u t) ≤
      3 * Real.exp (μ * t) * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := by
  have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hu_per : ∀ x ∈ PipeOpen, u t (shiftZ Lz x) = u t x := fun x _ =>
    (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x
  have hlinf : ∀ x ∈ PipeFund Lz, ‖u t x‖ ≤ sobolevLinfConst Lz * normH2Pipe Lz (u t) :=
    fun x hx => sobolev_Linf_of_H2_closed hL hu_sm hu_per hx
  obtain ⟨_, hH2_1, _⟩ := smooth_closed_partial_norms_le_H2 hL hu_sm hu_per
  have hpart_mem (i : Fin 3) : MemLp (partial3 i (u t)) 2 (pipeMeasure Lz) := by
    let di : Space3 → Space3 := fun x => fderivWithin ℝ (u t) closedPipe x (basis3 i)
    have hdi_c : ContinuousOn di closedPipe :=
      ((hu_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hdi_eq : ∀ x ∈ PipeOpen, partial3 i (u t) x = di x := fun x hx => by
      unfold di partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hmem_di : MemLp di 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hdi_c.mono (fun x hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hdi_c.norm.pow 2))
    exact hmem_di.ae_eq (by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hdi_eq x hx.1).symm)
  have hterm_mem (i : Fin 3) : MemLp (fun x => u t x i • partial3 i (u t) x) 2 (pipeMeasure Lz) := by
    have hm_u : AEStronglyMeasurable (fun x => u t x i) (pipeMeasure Lz) :=
      (((coord3_continuous i).comp_continuousOn (hu_sm.continuousOn.mono
        (fun x hx => open_sub_closed hx.1))).aestronglyMeasurable (fund_measurable Lz))
    refine ((hpart_mem i).const_smul (sobolevLinfConst Lz * normH2Pipe Lz (u t))).mono
      (hm_u.smul (hpart_mem i).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (sobolevLinfConst_pos Lz).le (show 0 ≤ normH2Pipe Lz (u t) from Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (u t x) i).trans (hlinf x hx)) (norm_nonneg _)
  have hterm_bd (i : Fin 3) : normL2Pipe Lz (fun x => u t x i • partial3 i (u t) x) ≤
      sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := by
    have hle := Lp.norm_le_mul_norm_of_ae_le_mul (f := (hterm_mem i).toLp _)
      (g := (hpart_mem i).toLp _) (c := sobolevLinfConst Lz * normH2Pipe Lz (u t)) (by
        filter_upwards [(hterm_mem i).coeFn_toLp, (hpart_mem i).coeFn_toLp,
          ae_restrict_mem (fund_measurable Lz)] with x h1 h2 hx
        rw [h1, h2, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (u t x) i).trans (hlinf x hx)) (norm_nonneg _))
    rw [Lp.norm_toLp _ (hterm_mem i), Lp.norm_toLp _ (hpart_mem i)] at hle
    exact (hle.trans (mul_le_mul_of_nonneg_left (hH2_1 i)
      (mul_nonneg (sobolevLinfConst_pos Lz).le (Real.sqrt_nonneg _)))).trans_eq (by ring)
  have hadv_mem : MemLp (advect3R (u t) (u t)) 2 (pipeMeasure Lz) := by
    unfold advect3R
    exact memLp_finsetSum Finset.univ fun i _ => hterm_mem i
  have hadv_bd : normL2Pipe Lz (advect3R (u t) (u t)) ≤ 3 * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 := by
    have heq : hadv_mem.toLp (advect3R (u t) (u t)) =
        (hterm_mem 0).toLp _ + (hterm_mem 1).toLp _ + (hterm_mem 2).toLp _ := by
      rw [Lp.ext_iff]
      filter_upwards [hadv_mem.coeFn_toLp,
        Lp.coeFn_add ((hterm_mem 0).toLp _ + (hterm_mem 1).toLp _) ((hterm_mem 2).toLp _),
        Lp.coeFn_add ((hterm_mem 0).toLp _) ((hterm_mem 1).toLp _),
        (hterm_mem 0).coeFn_toLp, (hterm_mem 1).coeFn_toLp, (hterm_mem 2).coeFn_toLp]
        with x h1 hadd1 hadd2 h0 h1' h2'
      rw [h1, hadd1, Pi.add_apply, hadd2, Pi.add_apply, h0, h1', h2']
      simp [advect3R, Fin.sum_univ_three]
    have hnorm : normL2Pipe Lz (advect3R (u t) (u t)) = ‖hadv_mem.toLp (advect3R (u t) (u t))‖ :=
      (Lp.norm_toLp _ hadv_mem).symm
    rw [hnorm, heq]
    have htri : ‖(hterm_mem 0).toLp _ + (hterm_mem 1).toLp _ + (hterm_mem 2).toLp _‖ ≤
        ‖(hterm_mem 0).toLp _‖ + ‖(hterm_mem 1).toLp _‖ + ‖(hterm_mem 2).toLp _‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [Lp.norm_toLp _ (hterm_mem 0), Lp.norm_toLp _ (hterm_mem 1), Lp.norm_toLp _ (hterm_mem 2)] at htri
    change ‖(hterm_mem 0).toLp _ + (hterm_mem 1).toLp _ + (hterm_mem 2).toLp _‖ ≤
      normL2Pipe Lz (fun x => u t x 0 • partial3 0 (u t) x) +
      normL2Pipe Lz (fun x => u t x 1 • partial3 1 (u t) x) +
      normL2Pipe Lz (fun x => u t x 2 • partial3 2 (u t) x) at htri
    linarith [htri, hterm_bd 0, hterm_bd 1, hterm_bd 2]
  have hwt_mem : MemLp (weightedConvection μ t (u t)) 2 (pipeMeasure Lz) :=
    hadv_mem.const_smul (Real.exp (μ * t))
  have hnz := (nonZeroAxialR_memLp_and_norm_le hL hwt_mem).2
  have hwt_norm : normL2Pipe Lz (weightedConvection μ t (u t)) =
      Real.exp (μ * t) * normL2Pipe Lz (advect3R (u t) (u t)) := by
    unfold weightedConvection
    rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
  change normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ t (u t))) ≤ _
  rw [hwt_norm] at hnz
  exact (hnz.trans (mul_le_mul_of_nonneg_left hadv_bd (Real.exp_pos _).le)).trans_eq (by ring)

private lemma hasWeakDerivPipe_congr_ae' {Lz : ℝ} {i : Fin 3} {u₁ u₂ g₁ g₂ : Space3 → Space3}
    (h : HasWeakDerivPipe Lz i u₁ g₁) (hu : u₁ =ᵐ[pipeMeasure Lz] u₂) (hg : g₁ =ᵐ[pipeMeasure Lz] g₂) :
    HasWeakDerivPipe Lz i u₂ g₂ := by
  refine ⟨h.1.ae_eq hu, h.2.1.ae_eq hg, fun φ hφ => ?_⟩
  have h1 : (∫ x, partial3 i φ x • u₂ x ∂pipeMeasure Lz) = ∫ x, partial3 i φ x • u₁ x ∂pipeMeasure Lz :=
    integral_congr_ae (hu.symm.mono fun x hx => by dsimp only; rw [hx])
  have h2 : (∫ x, φ x • g₂ x ∂pipeMeasure Lz) = ∫ x, φ x • g₁ x ∂pipeMeasure Lz :=
    integral_congr_ae (hg.symm.mono fun x hx => by dsimp only; rw [hx])
  change (∫ x, partial3 i φ x • u₂ x ∂pipeMeasure Lz) = -(∫ x, φ x • g₂ x ∂pipeMeasure Lz)
  rw [h1, h2]
  exact h.2.2 φ hφ

private lemma test_smul_integrable' {Lz : ℝ} {φ : Space3 → ℝ} {u : Space3 → Space3}
    (hφ : Continuous φ) (hu : MemLp u 2 (pipeMeasure Lz)) :
    Integrable (fun x => φ x • u x) (pipeMeasure Lz) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  let K : Set Space3 := closedPipe ∩ {y : Space3 | y 2 ∈ Icc (0 : ℝ) Lz}
  have hKc : IsCompact K := by
    have hbox : K = assemble '' ({xh : Horizontal | xh 0 ^ 2 + xh 1 ^ 2 ≤ 1} ×ˢ Icc (0 : ℝ) Lz) := by
      ext y; constructor
      · intro hy
        refine ⟨(![y 0, y 1], y 2), ⟨hy.1, hy.2⟩, ?_⟩
        ext c; fin_cases c <;> simp [assemble_point, mkSpace3]
      · rintro ⟨⟨xh, z⟩, ⟨hxh, hz⟩, rfl⟩
        exact ⟨by simpa [closedPipe, radSq3, assemble_point, mkSpace3] using hxh,
          by simpa [assemble_point, mkSpace3] using hz⟩
    rw [hbox]
    exact (closedHorizDisk_compact.prod isCompact_Icc).image assemble_continuous
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hφ.continuousOn
  refine ((hu.integrable one_le_two).norm.const_mul (max M 0)).mono'
    (hφ.aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  rw [norm_smul]
  have hxK : x ∈ K := ⟨open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩
  exact mul_le_mul_of_nonneg_right ((hM x hxK).trans (le_max_left M 0)) (norm_nonneg _)

/-- Eliminates `InitialConvection` completely: derives `h_LinfL2 0 ≤ 3 * sobolevLinfConst Lz * normH3Pipe Lz u₀ ^ 2`
directly from `IsStrongPertNSSolOn`, `LocalTheory` `H²` continuity at `t = 0`, `ContinuousOn h_LinfL2`,
and the `eLpNormEssSup` definition of `h_LinfL2 T'`. -/
theorem initial_forcing_bound {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hu3 : InH3Pipe Lz u₀)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    {h_LinfL2 : ℝ → ℝ} (h_cont : ContinuousOn h_LinfL2 (Ico 0 Tmax))
    (h_eq : ∀ T' ∈ Ioo (0 : ℝ) Tmax, ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Ioo (0 : ℝ) T', normL2Pipe Lz (forcingField Lz μ u t) ≤ M) → h_LinfL2 T' ≤ M) :
    h_LinfL2 0 ≤ 3 * sobolevLinfConst Lz * normH3Pipe Lz u₀ ^ 2 := by
  have hTmax : 0 < Tmax := hs.1
  have hC_pos : 0 < sobolevLinfConst Lz := sobolevLinfConst_pos Lz
  have hH2_u0_le : normH2Pipe Lz (u 0) ≤ normH3Pipe Lz u₀ := by
    have hu0_eq : u 0 =ᵐ[pipeMeasure Lz] u₀ := hs.2.2.1
    have hw_eq (i : Fin 3) : weakDerivPipe Lz i (u 0) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i u₀ := by
      have h1 : HasWeakDerivPipe Lz i u₀ (weakDerivPipe Lz i u₀) := by
        obtain ⟨g, hg⟩ := hu3.1.1.2 i
        exact hasWeakDerivPipe_congr_ae' hg Filter.EventuallyEq.rfl (real_weakDerivPipe_eq_ae hL hg).symm
      exact real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_congr_ae' h1 hu0_eq.symm Filter.EventuallyEq.rfl)
    have hw2_eq (i j : Fin 3) :
        weakDerivPipe Lz i (weakDerivPipe Lz j (u 0)) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i (weakDerivPipe Lz j u₀) := by
      have h1 : HasWeakDerivPipe Lz i (weakDerivPipe Lz j u₀) (weakDerivPipe Lz i (weakDerivPipe Lz j u₀)) := by
        obtain ⟨g, hg⟩ := (hu3.1.2 j).2 i
        exact hasWeakDerivPipe_congr_ae' hg Filter.EventuallyEq.rfl (real_weakDerivPipe_eq_ae hL hg).symm
      exact real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_congr_ae' h1 (hw_eq j).symm Filter.EventuallyEq.rfl)
    have heq : normH2Pipe Lz (u 0) = normH2Pipe Lz u₀ := by
      unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
      congr 1; refine congrArg₂ (· + ·) ?_ ?_
      · congr 1; congr 1; refine congrArg₂ (· + ·) ?_ ?_
        · rw [normL2Pipe_congr_ae hu0_eq]
        · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [normL2Pipe_congr_ae (hw_eq i)]
      · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [normL2Pipe_congr_ae (hw2_eq i j)]
    rw [heq]; exact normH2Pipe_le_normH3Pipe u₀
  have hH2_lim : Tendsto (fun t => normH2Pipe Lz (u t)) (𝓝[>] 0) (𝓝 (normH2Pipe Lz (u 0))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hH2_cont 0 le_rfl hTmax ε hε
    refine ⟨min δ Tmax, lt_min hδ hTmax, fun t ht hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht] at hdist
    have ht_lt : t < Tmax := hdist.trans_le (min_le_right _ _)
    have ht_d : |t - 0| < δ := by rw [sub_zero, abs_of_pos ht]; exact hdist.trans_le (min_le_left _ _)
    have hdiff := hball t ht.le ht_lt ht_d
    rw [Real.dist_eq]
    have htri1 := normH2Pipe_le_add_sub hL (hH2_all t ht.le ht_lt) (hH2_all 0 le_rfl hTmax)
    have htri2 := normH2Pipe_le_add_sub hL (hH2_all 0 le_rfl hTmax) (hH2_all t ht.le ht_lt)
    have hsym : normH2Pipe Lz (fun x => u 0 x - u t x) = normH2Pipe Lz (fun x => u t x - u 0 x) := by
      have hsub_eq (a b : Space3 → Space3) : (fun x => a x - b x) = fun x => (-1 : ℝ) • (b x - a x) := by
        funext x; simp [neg_sub]
      have hneg_wd (i : Fin 3) (f : Space3 → Space3) (hf : InH1Pipe Lz f) :
          weakDerivPipe Lz i (fun x => (-1 : ℝ) • f x) =ᵐ[pipeMeasure Lz] fun x => (-1 : ℝ) • weakDerivPipe Lz i f x := by
        have h1 : HasWeakDerivPipe Lz i f (weakDerivPipe Lz i f) := by
          obtain ⟨g, hg⟩ := hf.2 i
          exact hasWeakDerivPipe_congr_ae' hg Filter.EventuallyEq.rfl (real_weakDerivPipe_eq_ae hL hg).symm
        exact real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_smul (-1) h1)
      have hsub_h2 : InH2Pipe Lz (fun x => u t x - u 0 x) := by
        have ht2 := hH2_all t ht.le ht_lt
        have h02 := hH2_all 0 le_rfl hTmax
        have hwd_sub {i : Fin 3} {a b : Space3 → Space3} (ha : InH1Pipe Lz a) (hb : InH1Pipe Lz b) :
            HasWeakDerivPipe Lz i (fun x => a x - b x) (fun x => weakDerivPipe Lz i a x - weakDerivPipe Lz i b x) := by
          have ha' : HasWeakDerivPipe Lz i a (weakDerivPipe Lz i a) := by
            obtain ⟨d, hd⟩ := ha.2 i
            exact hasWeakDerivPipe_congr_ae' hd Filter.EventuallyEq.rfl (real_weakDerivPipe_eq_ae hL hd).symm
          have hb' : HasWeakDerivPipe Lz i b (weakDerivPipe Lz i b) := by
            obtain ⟨d, hd⟩ := hb.2 i
            exact hasWeakDerivPipe_congr_ae' hd Filter.EventuallyEq.rfl (real_weakDerivPipe_eq_ae hL hd).symm
          refine ⟨ha'.1.sub hb'.1, ha'.2.1.sub hb'.2.1, fun φ hφ => ?_⟩
          have h1 : (fun x => partial3 i φ x • (a x - b x)) = fun x => partial3 i φ x • a x - partial3 i φ x • b x := by
            funext x; exact smul_sub _ _ _
          have h2 : (fun x => φ x • (weakDerivPipe Lz i a x - weakDerivPipe Lz i b x)) =
              fun x => φ x • weakDerivPipe Lz i a x - φ x • weakDerivPipe Lz i b x := by
            funext x; exact smul_sub _ _ _
          have hp_cont : Continuous (partial3 i φ) :=
            ((hφ.1.1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := basis3 i))).continuous
          change (∫ x, partial3 i φ x • (a x - b x) ∂pipeMeasure Lz) =
            -(∫ x, φ x • (weakDerivPipe Lz i a x - weakDerivPipe Lz i b x) ∂pipeMeasure Lz)
          rw [h1, h2, integral_sub (test_smul_integrable' hp_cont ha'.1)
            (test_smul_integrable' hp_cont hb'.1),
            integral_sub (test_smul_integrable' hφ.1.1.continuous ha'.2.1)
            (test_smul_integrable' hφ.1.1.continuous hb'.2.1)]
          have ea := ha'.2.2 φ hφ; have eb := hb'.2.2 φ hφ
          change (∫ x, partial3 i φ x • a x ∂pipeMeasure Lz) = -(∫ x, φ x • weakDerivPipe Lz i a x ∂pipeMeasure Lz) at ea
          change (∫ x, partial3 i φ x • b x ∂pipeMeasure Lz) = -(∫ x, φ x • weakDerivPipe Lz i b x ∂pipeMeasure Lz) at eb
          rw [ea, eb]; abel
        refine ⟨⟨ht2.1.1.sub h02.1.1, fun i => ⟨_, hwd_sub ht2.1 h02.1⟩⟩, fun j => ?_⟩
        have hwj : weakDerivPipe Lz j (fun x => u t x - u 0 x) =ᵐ[pipeMeasure Lz]
            fun x => weakDerivPipe Lz j (u t) x - weakDerivPipe Lz j (u 0) x :=
          real_weakDerivPipe_eq_ae hL (hwd_sub ht2.1 h02.1)
        refine ⟨((ht2.2 j).1.sub (h02.2 j).1).ae_eq hwj.symm, fun i => ?_⟩
        exact ⟨_, hasWeakDerivPipe_congr_ae' (hwd_sub (ht2.2 j) (h02.2 j)) hwj.symm Filter.EventuallyEq.rfl⟩
      rw [hsub_eq (u 0) (u t)]
      have hsm_norm (f : Space3 → Space3) : normL2Pipe Lz (fun x => (-1 : ℝ) • f x) = normL2Pipe Lz f := by
        rw [normL2Pipe_smul, abs_neg, abs_one, one_mul]
      unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
      congr 1; refine congrArg₂ (· + ·) ?_ ?_
      · congr 1; congr 1; refine congrArg₂ (· + ·) ?_ ?_
        · rw [hsm_norm]
        · congr 1; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [normL2Pipe_congr_ae (hneg_wd i _ hsub_h2.1), hsm_norm]
      · congr 1; congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hj1 : weakDerivPipe Lz j (fun x => (-1 : ℝ) • (u t x - u 0 x)) =ᵐ[pipeMeasure Lz]
            fun x => (-1 : ℝ) • weakDerivPipe Lz j (fun x => u t x - u 0 x) x := hneg_wd j _ hsub_h2.1
        have hwd_j : HasWeakDerivPipe Lz i (fun x => (-1 : ℝ) • weakDerivPipe Lz j (fun x => u t x - u 0 x) x)
            (fun x => (-1 : ℝ) • weakDerivPipe Lz i (weakDerivPipe Lz j (fun x => u t x - u 0 x)) x) := by
          have h1 : HasWeakDerivPipe Lz i (weakDerivPipe Lz j (fun x => u t x - u 0 x))
              (weakDerivPipe Lz i (weakDerivPipe Lz j (fun x => u t x - u 0 x))) := by
            obtain ⟨g, hg⟩ := (hsub_h2.2 j).2 i
            exact hasWeakDerivPipe_congr_ae' hg Filter.EventuallyEq.rfl (real_weakDerivPipe_eq_ae hL hg).symm
          exact hasWeakDerivPipe_smul (-1) h1
        have hij := real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_congr_ae' hwd_j hj1.symm Filter.EventuallyEq.rfl)
        rw [normL2Pipe_congr_ae hij, hsm_norm]
    rw [abs_lt]; constructor <;> linarith only [htri1, htri2, hsym, hdiff]
  have hbound_lim : Tendsto (fun t => 3 * Real.exp (μ * t) * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2)
      (𝓝[>] 0) (𝓝 (3 * Real.exp (μ * 0) * sobolevLinfConst Lz * normH2Pipe Lz (u 0) ^ 2)) := by
    have hexp : Tendsto (fun t => Real.exp (μ * t)) (𝓝[>] 0) (𝓝 (Real.exp (μ * 0))) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact (((tendsto_const_nhds.mul hexp).mul tendsto_const_nhds).mul (hH2_lim.pow 2))
  simp only [mul_zero, Real.exp_zero, mul_one] at hbound_lim
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have htarget_le : 3 * sobolevLinfConst Lz * normH2Pipe Lz (u 0) ^ 2 ≤
      3 * sobolevLinfConst Lz * normH3Pipe Lz u₀ ^ 2 := by
    have hnn0 : 0 ≤ normH2Pipe Lz (u 0) := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn0 hH2_u0_le 2) (by positivity)
  have hev_bd : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      3 * Real.exp (μ * t) * sobolevLinfConst Lz * normH2Pipe Lz (u t) ^ 2 ≤
        3 * sobolevLinfConst Lz * normH3Pipe Lz u₀ ^ 2 + ε / 2 := by
    filter_upwards [hbound_lim.eventually (gt_mem_nhds (by linarith :
      3 * sobolevLinfConst Lz * normH2Pipe Lz (u 0) ^ 2 <
        3 * sobolevLinfConst Lz * normH3Pipe Lz u₀ ^ 2 + ε / 2))] with t ht
    exact ht.le
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_bd
  obtain ⟨δ1, hδ1, hbd1⟩ := hev_bd
  have hcont_at0 : Tendsto h_LinfL2 (𝓝[Ioo (0 : ℝ) Tmax] 0) (𝓝 (h_LinfL2 0)) :=
    (h_cont 0 ⟨le_rfl, hTmax⟩).tendsto.mono_left (nhdsWithin_mono 0 fun _ ht => ⟨ht.1.le, ht.2⟩)
  have hev_c : ∀ᶠ T' in 𝓝[Ioo (0 : ℝ) Tmax] 0, |h_LinfL2 T' - h_LinfL2 0| < ε / 2 := by
    have := Metric.tendsto_nhds.mp hcont_at0 (ε / 2) (half_pos hε)
    filter_upwards [this] with T' hT'
    simpa [Real.dist_eq] using hT'
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_c
  obtain ⟨δ2, hδ2, hbd2⟩ := hev_c
  let T' : ℝ := min (min δ1 δ2) Tmax / 2
  have hT'_pos : 0 < T' := by dsimp only [T']; positivity
  have hT'_lt_Tmax : T' < Tmax := by
    have h1 : min (min δ1 δ2) Tmax ≤ Tmax := min_le_right _ _
    dsimp only [T']; linarith
  have hT'_lt_d1 : T' < δ1 := by
    have h1 : min (min δ1 δ2) Tmax ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [T']; linarith
  have hT'_lt_d2 : T' < δ2 := by
    have h1 : min (min δ1 δ2) Tmax ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [T']; linarith
  have hM_nn : 0 ≤ 3 * sobolevLinfConst Lz * normH3Pipe Lz u₀ ^ 2 + ε / 2 := by positivity
  have hT'_le := h_eq T' ⟨hT'_pos, hT'_lt_Tmax⟩
    (3 * sobolevLinfConst Lz * normH3Pipe Lz u₀ ^ 2 + ε / 2) hM_nn fun t ht => by
      have hdist : dist t 0 < δ1 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans hT'_lt_d1
      exact (forcingField_normL2_le_H2_sq hL hs ⟨ht.1, ht.2.trans hT'_lt_Tmax⟩).trans (hbd1 hdist ht.1)
  have hclose := hbd2 (by rw [Real.dist_eq, sub_zero, abs_of_pos hT'_pos]; exact hT'_lt_d2) ⟨hT'_pos, hT'_lt_Tmax⟩
  linarith [(abs_lt.mp hclose).1, hT'_le]

end PipePoiseuille
