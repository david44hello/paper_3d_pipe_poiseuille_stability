-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StokesDataBuild

/-!
# General stationary 3D pipe Stokes `H²` regularity and axial/rotational derivatives

Establishes the general stationary 3D pipe Stokes `H²` estimate (`pipe_stokes_H2_general`)
for any smooth `Lz`-periodic zero-axial-mean solenoidal field `w` vanishing on the wall
`radSq3 x = 1` with `-ν Δw + ∇π = S`, together with the closed-pipe axial (`pipeD 2`)
and rotational (`rotVec3`, `angDeriv3`) derivative applications (`pipe_stokes_dz_and_rot_H2`).
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace Pointwise

/-! ## 1. Closed-pipe smooth derivatives, periodicity, and `L²`/`H¹` bounds -/

/-- Closed-pipe directional derivative along coordinate `i : Fin 3`. -/
def pipeD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : Space3 → F) (x : Space3) : F :=
  fderivWithin ℝ f closedPipe x (basis3 i)

/-- Closed-pipe angular derivative `L f = x₀ ∂₁ f - x₁ ∂₀ f`. -/
def angDeriv3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space3 → F) (x : Space3) : F :=
  x 0 • pipeD 1 f x - x 1 • pipeD 0 f x

/-- Infinitesimal horizontal rotation generator on 3D vector fields:
`(rotVec3 w) x = (x₀ ∂₁ w - x₁ ∂₀ w) - (-w₁, w₀, 0)`. -/
def rotVec3 (w : Space3 → Space3) (x : Space3) : Space3 :=
  angDeriv3 w x - mkSpace3 (-w x 1) (w x 0) 0

private lemma mkSpace3_0 (a b c : ℝ) : mkSpace3 a b c 0 = a := rfl
private lemma mkSpace3_1 (a b c : ℝ) : mkSpace3 a b c 1 = b := rfl
private lemma mkSpace3_2 (a b c : ℝ) : mkSpace3 a b c 2 = c := rfl

private lemma partial3_congr_nhds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space3 → F} {x : Space3} (i : Fin 3) (h : f =ᶠ[𝓝 x] g) :
    partial3 i f x = partial3 i g x := by
  unfold partial3; rw [h.fderiv_eq]

private lemma partial3_finset_sum {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → Space3 → F} {x : Space3} (j : Fin 3)
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partial3 j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, partial3 j (f i) x := by
  unfold partial3
  rw [fderiv_fun_sum hd, sum_apply]

private lemma partial3_neg_smul_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space3 → F} {x : Space3} (ν : ℝ) (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => -(ν • f y) + g y) x = -(ν • partial3 i f x) + partial3 i g x := by
  have h1 : DifferentiableAt ℝ (fun y => -(ν • f y)) x := (hf.const_smul ν).neg
  unfold partial3
  rw [fderiv_fun_add h1 hg, add_apply, fderiv_fun_neg, neg_apply,
    fderiv_fun_const_smul hf ν, smul_apply]

private lemma partial3_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space3 → F} {x : Space3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => f y + g y) x = partial3 i f x + partial3 i g x := by
  unfold partial3; rw [fderiv_fun_add hf hg, add_apply]

private lemma partial3_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space3 → F} {x : Space3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => f y - g y) x = partial3 i f x - partial3 i g x := by
  unfold partial3; rw [fderiv_fun_sub hf hg, sub_apply]

private lemma partial3_mul {f g : Space3 → ℝ} {x : Space3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => f y * g y) x = f x * partial3 i g x + g x * partial3 i f x := by
  unfold partial3
  rw [fderiv_fun_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- Constant horizontal rotation matrix `J_h(v) = (-v₁, v₀, 0)` as a CLM on `Space3`. -/
private def horizJ : Space3 →L[ℝ] Space3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => -(PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ)
      | ⟨1, _⟩ => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ)
      | ⟨2, _⟩ => 0)

private lemma horizJ_apply (v : Space3) : horizJ v = mkSpace3 (-v 1) (v 0) 0 := by
  ext i; fin_cases i <;> rfl

private lemma horizJ_norm_le (v : Space3) : ‖horizJ v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [horizJ_apply, mkSpace3_0, mkSpace3_1, mkSpace3_2, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 2)]

lemma pipeD_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe) (i : Fin 3) :
    ContDiffOn ℝ ∞ (pipeD i f) closedPipe :=
  (hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma pipeD_eq_partial3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space3 → F) (i : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
    pipeD i f x = partial3 i f x := by
  unfold pipeD partial3
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]

private lemma shiftZ_eq_add (Lz : ℝ) (x : Space3) : shiftZ Lz x = x + mkSpace3 0 0 Lz := by
  ext i; fin_cases i <;> simp [shiftZ, mkSpace3_0, mkSpace3_1, mkSpace3_2]

private lemma fderivWithin_closedPipe_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Lz : ℝ} {f : Space3 → F} (hf : IsAxialPeriodic Lz f) (x : Space3) :
    fderivWithin ℝ f closedPipe (shiftZ Lz x) = fderivWithin ℝ f closedPipe x := by
  let v : Space3 := mkSpace3 0 0 Lz
  have hv_set : v +ᵥ closedPipe = closedPipe := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : radSq3 (v + z) = radSq3 z := by simp [radSq3, v, mkSpace3_0, mkSpace3_1]
      change radSq3 (v + z) ≤ 1; rw [h1]; exact hz
    · intro hy
      refine ⟨y - v, ?_, add_sub_cancel v y⟩
      have h1 : radSq3 (y - v) = radSq3 y := by simp [radSq3, v, mkSpace3_0, mkSpace3_1]
      change radSq3 (y - v) ≤ 1; rw [h1]; exact hy
  have hf_eq : (fun y => f (y + v)) = f := funext fun y => by rw [← shiftZ_eq_add Lz y]; exact hf y
  have h := fderivWithin_comp_add_right (𝕜 := ℝ) (f := f) (s := closedPipe) (x := x) v
  rw [hf_eq, hv_set, ← shiftZ_eq_add Lz x] at h
  exact h.symm

lemma pipeD_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Lz : ℝ} {f : Space3 → F} (hf : IsAxialPeriodic Lz f) (i : Fin 3) :
    IsAxialPeriodic Lz (pipeD i f) := fun x => by
  unfold pipeD
  rw [fderivWithin_closedPipe_periodic hf x]

lemma angDeriv3_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe) :
    ContDiffOn ℝ ∞ (angDeriv3 f) closedPipe :=
  (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.contDiffOn).smul (pipeD_smooth hf 1)).sub
    (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.contDiffOn).smul (pipeD_smooth hf 0))

lemma angDeriv3_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Lz : ℝ} {f : Space3 → F} (hf : IsAxialPeriodic Lz f) :
    IsAxialPeriodic Lz (angDeriv3 f) := fun x => by
  unfold angDeriv3
  have h0 : shiftZ Lz x 0 = x 0 := rfl
  have h1 : shiftZ Lz x 1 = x 1 := rfl
  rw [h0, h1, pipeD_periodic hf 1 x, pipeD_periodic hf 0 x]

lemma rotVec3_smooth {w : Space3 → Space3} (hw : ContDiffOn ℝ ∞ w closedPipe) :
    ContDiffOn ℝ ∞ (rotVec3 w) closedPipe := by
  have he : rotVec3 w = fun x => angDeriv3 w x - horizJ (w x) := funext fun x => by
    unfold rotVec3; rw [horizJ_apply]
  rw [he]
  exact (angDeriv3_smooth hw).sub (horizJ.contDiff.comp_contDiffOn hw)

lemma rotVec3_periodic {Lz : ℝ} {w : Space3 → Space3} (hw : IsAxialPeriodic Lz w) :
    IsAxialPeriodic Lz (rotVec3 w) := fun x => by
  unfold rotVec3
  rw [angDeriv3_periodic hw x, hw x]

/-- Symmetry of mixed partial derivatives on `PipeOpen` for arbitrary normed codomain `F`. -/
lemma commute_partial_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f PipeOpen) {x : Space3} (hx : x ∈ PipeOpen) (i j : Fin 3) :
    partial3 i (partial3 j f) x = partial3 j (partial3 i f) x := by
  have hw := hf.contDiffAt (pipeOpen_isOpen.mem_nhds hx)
  have hd := (hw.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs := hw.isSymmSndFDerivAt (by simp)
  unfold partial3
  rw [fderiv_clm_apply hd (differentiableAt_const (basis3 j)),
    fderiv_clm_apply hd (differentiableAt_const (basis3 i))]
  simpa using hs (basis3 i) (basis3 j)

private lemma memLp_of_continuousOn_closedPipe {Lz : ℝ} {F : Type*} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : ContinuousOn f closedPipe) :
    MemLp f 2 (pipeMeasure Lz) :=
  (memLp_two_iff_integrable_sq_norm
    ((hf.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
    (continuous_pipe_integrable (hf.norm.pow 2))

private lemma normL2Pipe_le_of_ae_norm_le {Lz : ℝ}
    {f g : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz))
    (hle : ∀ᵐ x ∂pipeMeasure Lz, ‖f x‖ ≤ ‖g x‖) :
    normL2Pipe Lz f ≤ normL2Pipe Lz g := by
  have hnn : 0 ≤ normL2Pipe Lz g := ENNReal.toReal_nonneg
  refine le_of_sq_le_sq ?_ hnn
  rw [normL2Pipe_sq_eq_integral hf, normL2Pipe_sq_eq_integral hg]
  refine integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg) ?_
  filter_upwards [hle] with x hx
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

lemma normL2Pipe_pipeD_le_normH1Pipe {Lz : ℝ} (hL : 0 < Lz) {S : Space3 → Space3}
    (hS : ContDiffOn ℝ ∞ S closedPipe) (hS_per : IsAxialPeriodic Lz S) (i : Fin 3) :
    normL2Pipe Lz (pipeD i S) ≤ normH1Pipe Lz S := by
  have hcl := real_vector_classical hL hS.continuousOn
    ((hS.mono open_sub_closed).differentiableOn (by simp))
    (pipeD_smooth hS i).continuousOn (fun x hx => (pipeD_eq_partial3 S i hx).symm)
    (fun x _ => hS_per x)
  have hwd := real_weakDerivPipe_eq_ae hL hcl
  have hle_grad : normL2Pipe Lz (pipeD i S) ≤ normGradL2Pipe Lz S := by
    rw [← normL2Pipe_congr_ae hwd]
    unfold normGradL2Pipe
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j : Fin 3 => normL2Pipe Lz (weakDerivPipe Lz j S) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact hle_grad.trans (normGradL2Pipe_le_normH1Pipe S)

lemma normL2Pipe_rotVec3_le_normH1Pipe {Lz : ℝ} (hL : 0 < Lz) {S : Space3 → Space3}
    (hS : ContDiffOn ℝ ∞ S closedPipe) (hS_per : IsAxialPeriodic Lz S) :
    normL2Pipe Lz (rotVec3 S) ≤ 4 * normH1Pipe Lz S := by
  let f1 : Space3 → Space3 := fun x => x 0 • pipeD 1 S x
  let f2 : Space3 → Space3 := fun x => x 1 • pipeD 0 S x
  let f3 : Space3 → Space3 := fun x => horizJ (S x)
  have hmS : MemLp S 2 (pipeMeasure Lz) := memLp_of_continuousOn_closedPipe hS.continuousOn
  have hmD0 : MemLp (pipeD 0 S) 2 (pipeMeasure Lz) := memLp_of_continuousOn_closedPipe (pipeD_smooth hS 0).continuousOn
  have hmD1 : MemLp (pipeD 1 S) 2 (pipeMeasure Lz) := memLp_of_continuousOn_closedPipe (pipeD_smooth hS 1).continuousOn
  have hm1 : MemLp f1 2 (pipeMeasure Lz) :=
    memLp_of_continuousOn_closedPipe
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn.smul (pipeD_smooth hS 1).continuousOn)
  have hm2 : MemLp f2 2 (pipeMeasure Lz) :=
    memLp_of_continuousOn_closedPipe
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn.smul (pipeD_smooth hS 0).continuousOn)
  have hm3 : MemLp f3 2 (pipeMeasure Lz) :=
    memLp_of_continuousOn_closedPipe (horizJ.continuous.comp_continuousOn hS.continuousOn)
  have hrot_eq : rotVec3 S = fun x => f1 x - f2 x - f3 x := funext fun x => by
    unfold rotVec3 angDeriv3 f1 f2 f3; rw [horizJ_apply]
  have h1_le : normL2Pipe Lz f1 ≤ normL2Pipe Lz (pipeD 1 S) := by
    refine normL2Pipe_le_of_ae_norm_le hm1 hmD1 ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    change ‖x 0 • pipeD 1 S x‖ ≤ ‖pipeD 1 S x‖
    rw [norm_smul, Real.norm_eq_abs]
    have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [hx.1, sq_nonneg (x 1)], by nlinarith [hx.1, sq_nonneg (x 1)]⟩
    exact (mul_le_mul_of_nonneg_right hx0 (norm_nonneg _)).trans_eq (one_mul _)
  have h2_le : normL2Pipe Lz f2 ≤ normL2Pipe Lz (pipeD 0 S) := by
    refine normL2Pipe_le_of_ae_norm_le hm2 hmD0 ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    change ‖x 1 • pipeD 0 S x‖ ≤ ‖pipeD 0 S x‖
    rw [norm_smul, Real.norm_eq_abs]
    have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [hx.1, sq_nonneg (x 0)], by nlinarith [hx.1, sq_nonneg (x 0)]⟩
    exact (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)).trans_eq (one_mul _)
  have h3_le : normL2Pipe Lz f3 ≤ normL2Pipe Lz S :=
    normL2Pipe_le_of_ae_norm_le hm3 hmS (ae_of_all _ fun x => horizJ_norm_le (S x))
  have htri : normL2Pipe Lz (rotVec3 S) ≤ normL2Pipe Lz f1 + normL2Pipe Lz f2 + normL2Pipe Lz f3 := by
    have hlp : ‖hm1.toLp f1 - hm2.toLp f2 - hm3.toLp f3‖ = normL2Pipe Lz (rotVec3 S) := by
      rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hm1.toLp f1 - hm2.toLp f2) (hm3.toLp f3),
        Lp.coeFn_sub (hm1.toLp f1) (hm2.toLp f2), hm1.coeFn_toLp, hm2.coeFn_toLp, hm3.coeFn_toLp]
        with x a b c d e
      rw [a, Pi.sub_apply, b, Pi.sub_apply, c, d, e, hrot_eq]
    rw [← hlp]
    calc ‖hm1.toLp f1 - hm2.toLp f2 - hm3.toLp f3‖
        ≤ ‖hm1.toLp f1 - hm2.toLp f2‖ + ‖hm3.toLp f3‖ := norm_sub_le _ _
      _ ≤ ‖hm1.toLp f1‖ + ‖hm2.toLp f2‖ + ‖hm3.toLp f3‖ := by linarith [norm_sub_le (hm1.toLp f1) (hm2.toLp f2)]
      _ = normL2Pipe Lz f1 + normL2Pipe Lz f2 + normL2Pipe Lz f3 := by
        rw [Lp.norm_toLp _ hm1, Lp.norm_toLp _ hm2, Lp.norm_toLp _ hm3]; rfl
  have hd1 := normL2Pipe_pipeD_le_normH1Pipe hL hS hS_per 1
  have hd0 := normL2Pipe_pipeD_le_normH1Pipe hL hS hS_per 0
  have hS0 := normL2Pipe_le_normH1Pipe (Lz := Lz) S
  have hnn : 0 ≤ normH1Pipe Lz S := Real.sqrt_nonneg _
  linarith

/-! ## 2. General stationary 3D pipe Stokes `H²` regularity -/

private lemma periodic_shift_int {F : Type*} {Lz : ℝ} {f : Space3 → F}
    (hf : IsAxialPeriodic Lz f) (x : Space3) (k : ℤ) :
    f (mkSpace3 (x 0) (x 1) (x 2 + (k : ℝ) * Lz)) = f x := by
  induction k using Int.induction_on with
  | zero =>
    have he : mkSpace3 (x 0) (x 1) (x 2 + ((0 : ℤ) : ℝ) * Lz) = x := by
      ext i; fin_cases i <;> simp [mkSpace3_0, mkSpace3_1, mkSpace3_2]
    rw [he]
  | succ n ih =>
    have he : mkSpace3 (x 0) (x 1) (x 2 + (((n : ℤ) + 1 : ℤ) : ℝ) * Lz) =
        shiftZ Lz (mkSpace3 (x 0) (x 1) (x 2 + ((n : ℤ) : ℝ) * Lz)) := by
      ext i; fin_cases i <;> simp [shiftZ, mkSpace3_0, mkSpace3_1, mkSpace3_2]; ring
    rw [he, hf, ih]
  | pred n ih =>
    have he : shiftZ Lz (mkSpace3 (x 0) (x 1) (x 2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Lz)) =
        mkSpace3 (x 0) (x 1) (x 2 + ((-(n : ℤ) : ℤ) : ℝ) * Lz) := by
      ext i; fin_cases i <;> simp [shiftZ, mkSpace3_0, mkSpace3_1, mkSpace3_2]; ring
    rw [← hf, he, ih]

private lemma closedPipe_slab_compact' {Lz : ℝ} (hL : 0 < Lz) :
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

set_option maxHeartbeats 1200000 in
/-- Any smooth `Lz`-periodic real vector field on `closedPipe` vanishing on `radSq3 x = 1`
lifts to `InH10Pipe Lz (realToComplex ∘ w)` via radial cutoff approximation. -/
private lemma smooth_vanish_wall_inH10Pipe {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hw_per : IsAxialPeriodic Lz w)
    (hw_wall : ∀ x, radSq3 x = 1 → w x = 0) :
    InH10Pipe Lz (fun x => realToComplex (w x)) := by
  let vc : Space3 → Space3C := fun x => realToComplex (w x)
  have hwd_r (i : Fin 3) : HasWeakDerivPipe Lz i w (pipeD i w) :=
    real_vector_classical hL hw.continuousOn ((hw.mono open_sub_closed).differentiableOn (by simp))
      (pipeD_smooth hw i).continuousOn (fun x hx => (pipeD_eq_partial3 w i hx).symm)
      (fun x _ => hw_per x)
  have hwd_c (i : Fin 3) : HasWeakDerivPipe Lz i vc (fun x => realToComplex (pipeD i w x)) :=
    real_to_complex_weak (hwd_r i)
  have hvc_H1 : InH1Pipe Lz vc := ⟨(hwd_c 0).1, fun i => ⟨_, hwd_c i⟩⟩
  refine ⟨hvc_H1, fun ε hε => ?_⟩
  let B0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let η : ℝ → ℝ := fun t => 1 - B0 t
  have hη_sm : ContDiff ℝ ∞ η := contDiff_const.sub B0.contDiff
  have hη_zero : ∀ t : ℝ, |t| ≤ 1 / 2 → η t = 0 := fun t ht => by
    dsimp only [η]
    have hm : t ∈ Metric.closedBall (0 : ℝ) B0.rIn := by
      change dist t 0 ≤ (1 / 2 : ℝ); rwa [Real.dist_eq, sub_zero]
    rw [B0.one_of_mem_closedBall hm, sub_self]
  have hη_one : ∀ t : ℝ, 1 ≤ |t| → η t = 1 := fun t ht => by
    dsimp only [η]
    have hnot : t ∉ Metric.ball (0 : ℝ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]; exact ht
    have h0 : B0 t = 0 := by by_contra hne; exact hnot (B0.support_eq ▸ Function.mem_support.mpr hne)
    rw [h0, sub_zero]
  obtain ⟨M_B, hM_B⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv B0 t| ≤ M := by
    have hB : ContDiff ℝ ∞ B0 := B0.contDiff
    obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)).bddAbove_image
      (f := fun t : ℝ => |deriv B0 t|) ((hB.continuous_deriv (by simp)).abs.continuousOn)
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ Icc (-2 : ℝ) 2
    · exact (hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)
    · have hnot : t ∉ Metric.closedBall (0 : ℝ) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : B0 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnot] with s hs
        by_contra hne
        have hmem : s ∈ Metric.ball (0 : ℝ) 1 := B0.support_eq ▸ Function.mem_support.mpr hne
        exact hs (Metric.ball_subset_closedBall hmem)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  -- Global bounds on `closedPipe` via compactness of the slab + `Lz`-periodicity
  let K : Set Space3 := {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz}
  have hK_comp : IsCompact K := closedPipe_slab_compact' hL
  have hK_sub : K ⊆ closedPipe := fun _ hx => hx.1
  obtain ⟨M1, hM1⟩ := hK_comp.bddAbove_image (hw.continuousOn.norm.mono hK_sub)
  obtain ⟨M2, hM2⟩ := hK_comp.bddAbove_image
    ((hw.fderivWithin closedPipe_unique (m := ∞) (by simp)).continuousOn.norm.mono hK_sub)
  have hshift_in_K (x : Space3) (hx : x ∈ closedPipe) :
      ∃ k : ℤ, mkSpace3 (x 0) (x 1) (x 2 + (k : ℝ) * Lz) ∈ K := by
    refine ⟨-⌊x 2 / Lz⌋, ?_, ?_, ?_⟩
    · exact hx
    · rw [mkSpace3_2, Int.cast_neg, neg_mul]
      have hfl : (⌊x 2 / Lz⌋ : ℝ) ≤ x 2 / Lz := Int.floor_le _
      have := (le_div_iff₀ hL).mp hfl
      linarith
    · rw [mkSpace3_2, Int.cast_neg, neg_mul]
      have hfl : x 2 / Lz < (⌊x 2 / Lz⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ hL).mp hfl
      linarith
  have hM1_all : ∀ x ∈ closedPipe, ‖w x‖ ≤ max M1 0 := fun x hx => by
    obtain ⟨k, hk⟩ := hshift_in_K x hx
    rw [← periodic_shift_int hw_per x k]
    exact (hM1 (mem_image_of_mem _ hk)).trans (le_max_left _ _)
  have hM2_all : ∀ x ∈ closedPipe, ‖fderivWithin ℝ w closedPipe x‖ ≤ max M2 0 := fun x hx => by
    obtain ⟨k, hk⟩ := hshift_in_K x hx
    have hfp : IsAxialPeriodic Lz (fderivWithin ℝ w closedPipe) := fderivWithin_closedPipe_periodic hw_per
    rw [← periodic_shift_int hfp x k]
    exact (hM2 (mem_image_of_mem _ hk)).trans (le_max_left _ _)
  let M_w : ℝ := max 1 (2 * max M1 0 + 2 * max M2 0)
  have hM_w_nn : 0 ≤ M_w := le_trans zero_le_one (le_max_left _ _)
  have hM_w_val : ∀ x ∈ closedPipe, ‖w x‖ ≤ M_w * (1 - radSq3 x) := by
    intro x hx
    by_cases hx0 : radSq3 x ≤ 1 / 4
    · have h1 : (3 / 4 : ℝ) ≤ 1 - radSq3 x := by linarith
      have h2 : max M1 0 ≤ M_w * (3 / 4) := by
        have : 2 * max M1 0 ≤ M_w := le_trans (le_add_of_nonneg_right (by positivity)) (le_max_right _ _)
        nlinarith [le_max_right M1 0]
      exact (hM1_all x hx).trans (h2.trans (mul_le_mul_of_nonneg_left h1 hM_w_nn))
    · push Not at hx0
      let r : ℝ := Real.sqrt (radSq3 x)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr hx
      let dir : Space3 := mkSpace3 (x 0 / r) (x 1 / r) (x 2)
      have hdir_wall : radSq3 dir = 1 := by
        unfold radSq3 dir
        rw [mkSpace3_0, mkSpace3_1]
        have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by linarith)
        rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr_pos.ne')]
      have hdir_mem : dir ∈ closedPipe := hdir_wall.le
      have hdist : ‖x - dir‖ = 1 - r := by
        have hsq : ‖x - dir‖ ^ 2 = (1 - r) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, dir, mkSpace3_0, mkSpace3_1, mkSpace3_2]
          have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by linarith)
          have hrne : r ≠ 0 := hr_pos.ne'
          have hcalc : (x 0 - x 0 / r) ^ 2 + (x 1 - x 1 / r) ^ 2 + (x 2 - x 2) ^ 2 =
              ((r - 1) / r) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
            field_simp; ring
          rw [hcalc, ← hr2]; field_simp; ring
        exact le_antisymm
          (le_of_sq_le_sq hsq.le (sub_nonneg.mpr hr_le))
          (le_of_sq_le_sq hsq.ge (norm_nonneg _))
      have hmvt := closedPipe_convex.norm_image_sub_le_of_norm_fderivWithin_le
        (hw.differentiableOn (by simp)) hM2_all hdir_mem hx
      rw [hw_wall dir hdir_wall, sub_zero, hdist] at hmvt
      have h1mr : 1 - r ≤ 1 - radSq3 x := by
        have hr2 : r ^ 2 = radSq3 x := Real.sq_sqrt (by linarith)
        nlinarith [hr_pos, hr_le, hr2]
      have hM2_le : max M2 0 ≤ M_w :=
        le_trans (by linarith [le_max_right M1 0, le_max_right M2 0]) (le_max_right _ _)
      exact hmvt.trans (mul_le_mul hM2_le h1mr (sub_nonneg.mpr hr_le) hM_w_nn)
  have hM_w_grad : ∀ x ∈ PipeOpen, ‖w x‖ ≤ M_w ∧ ∀ i : Fin 3, ‖partial3 i w x‖ ≤ M_w := fun x hx => by
    refine ⟨(hM1_all x (open_sub_closed hx)).trans
      (le_trans (by linarith [le_max_right M1 0, le_max_right M2 0]) (le_max_right _ _)), fun i => ?_⟩
    rw [← pipeD_eq_partial3 w i hx]; unfold pipeD
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [show ‖basis3 i‖ = 1 by simp [basis3], mul_one]
    exact (hM2_all x (open_sub_closed hx)).trans
      (le_trans (by linarith [le_max_right M1 0, le_max_right M2 0]) (le_max_right _ _))
  have radSq3_contDiff : ContDiff ℝ ∞ radSq3 :=
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.pow 2).add
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.pow 2)
  -- Real radial cutoff `φR n`, complexified to `φ n`
  let φR : ℕ → Space3 → Space3 := fun n x =>
    if radSq3 x < 1 then η ((1 - radSq3 x) * ((n : ℝ) + 2)) • w x else 0
  let φ : ℕ → Space3 → Space3C := fun n x => realToComplex (φR n x)
  have hφR_test (n : ℕ) : IsSmoothPeriodicPipeTest Lz (φR n) := by
    have hc : ContDiff ℝ ∞ (φR n) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : radSq3 x < 1
      · have hev : φR n =ᶠ[𝓝 x] fun y => η ((1 - radSq3 y) * ((n : ℝ) + 2)) • w y := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
          dsimp only [φR]; rw [ite_eq_left (show radSq3 y < 1 from hy)]
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        have h1 : ContDiffAt ℝ ∞ (fun y : Space3 => η ((1 - radSq3 y) * ((n : ℝ) + 2))) x :=
          (hη_sm.comp ((contDiff_const.sub radSq3_contDiff).mul contDiff_const)).contDiffAt
        have h2 : ContDiffAt ℝ ∞ w x := (hw.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)
        exact h1.smul h2
      · push Not at hx
        have hopen : IsOpen {y : Space3 | 1 - 1 / (2 * ((n : ℝ) + 2)) < radSq3 y} :=
          isOpen_lt continuous_const radSq3_contDiff.continuous
        have hmem : 1 - 1 / (2 * ((n : ℝ) + 2)) < radSq3 x := by
          have : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
          linarith
        have hev : φR n =ᶠ[𝓝 x] fun _ => (0 : Space3) := by
          filter_upwards [hopen.mem_nhds hmem] with y hy
          dsimp only [φR]
          by_cases hyl : radSq3 y < 1
          · rw [ite_eq_left hyl]
            have hle : |(1 - radSq3 y) * ((n : ℝ) + 2)| ≤ 1 / 2 := by
              rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hyl.le) (by positivity))]
              have h1 : 1 - radSq3 y < 1 / (2 * ((n : ℝ) + 2)) := by linarith [hy]
              calc (1 - radSq3 y) * ((n : ℝ) + 2) ≤ (1 / (2 * ((n : ℝ) + 2))) * ((n : ℝ) + 2) :=
                    mul_le_mul_of_nonneg_right h1.le (by positivity)
                _ = 1 / 2 := by field_simp
            rw [hη_zero _ hle, zero_smul]
          · rw [ite_eq_right hyl]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hper : IsAxialPeriodic Lz (φR n) := fun x => by
      have hr : radSq3 (shiftZ Lz x) = radSq3 x := by simp [radSq3, shiftZ, mkSpace3_0, mkSpace3_1]
      dsimp only [φR]; rw [hr, hw_per x]
    let r0 : ℝ := Real.sqrt (1 - 1 / (2 * ((n : ℝ) + 2)))
    have hr0_lt : r0 < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact sub_lt_self _ (by positivity)
    refine ⟨⟨hc, hper⟩, r0, hr0_lt, fun x hx => ?_⟩
    have hge : 1 - 1 / (2 * ((n : ℝ) + 2)) ≤ radSq3 x := by
      have h1 : r0 ^ 2 ≤ rad3 x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
      have hnn : 0 ≤ 1 - 1 / (2 * ((n : ℝ) + 2)) := by
        have : 1 / (2 * ((n : ℝ) + 2)) ≤ (1 / 4 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      dsimp only [r0] at h1
      rw [Real.sq_sqrt hnn, rad3, Real.sq_sqrt (by unfold radSq3; positivity)] at h1
      exact h1
    dsimp only [φR]
    by_cases hxl : radSq3 x < 1
    · rw [ite_eq_left hxl]
      have hle : |(1 - radSq3 x) * ((n : ℝ) + 2)| ≤ 1 / 2 := by
        rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hxl.le) (by positivity))]
        have h1 : 1 - radSq3 x ≤ 1 / (2 * ((n : ℝ) + 2)) := by linarith
        calc (1 - radSq3 x) * ((n : ℝ) + 2) ≤ (1 / (2 * ((n : ℝ) + 2))) * ((n : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 1 / 2 := by field_simp
      rw [hη_zero _ hle, zero_smul]
    · rw [ite_eq_right hxl]
  have hφ_test (n : ℕ) : IsSmoothPeriodicPipeTest Lz (φ n) := by
    obtain ⟨⟨hc, hp⟩, r0, hr0, hvan⟩ := hφR_test n
    exact ⟨⟨realToComplexCLM.contDiff.comp hc, fun x => congrArg realToComplex (hp x)⟩,
      r0, hr0, fun x hx => by dsimp only [φ]; rw [hvan x hx]; exact realToComplexCLM.map_zero⟩
  -- DCT for L² convergence of `w - φR n` (hence `vc - φ n`)
  have hψ_L2 : Tendsto (fun n => normL2Pipe Lz (fun x => vc x - φ n x) ^ 2) atTop (𝓝 0) := by
    have hsq (n : ℕ) : normL2Pipe Lz (fun x => vc x - φ n x) ^ 2 = ∫ x in PipeFund Lz, ‖w x - φR n x‖ ^ 2 := by
      have hsm : ContDiffOn ℝ ∞ (fun x => w x - φR n x) closedPipe := hw.sub (hφR_test n).1.1.contDiffOn
      have hm : MemLp (fun x => w x - φR n x) 2 (pipeMeasure Lz) := memLp_of_continuousOn_closedPipe hsm.continuousOn
      have heq : (fun x => vc x - φ n x) = fun x => realToComplex (w x - φR n x) := funext fun x =>
        (realToComplexCLM.map_sub (w x) (φR n x)).symm
      rw [heq, real_to_complex_normL2 hm, normL2Pipe_sq_eq_integral hm]; rfl
    simp_rw [hsq]
    have h0 : (0 : ℝ) = ∫ _ in PipeFund Lz, (0 : ℝ) := by simp
    rw [h0]
    have : IsFiniteMeasure (volume.restrict (PipeFund Lz)) := pipe_finite Lz
    refine tendsto_integral_of_dominated_convergence (fun _ => M_w ^ 2) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact (((hw.sub (hφR_test n).1.1.contDiffOn).continuousOn.mono fun _ h => open_sub_closed h.1).norm.pow 2).aestronglyMeasurable
        (fund_measurable Lz)
    · intro n; filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hxl : radSq3 x < 1 := hx.1
      have hsub : w x - φR n x = B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) • w x := by
        dsimp only [φR]; rw [ite_eq_left hxl]; dsimp only [η]; rw [sub_smul, one_smul]; abel
      rw [hsub, Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg B0.nonneg]
      have hle : B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) * ‖w x‖ ≤ M_w :=
        (mul_le_mul B0.le_one (hM_w_grad x hx.1).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact pow_le_pow_left₀ (mul_nonneg B0.nonneg (norm_nonneg _)) hle 2
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have h1mx : 0 < 1 - radSq3 x := sub_pos.mpr hx.1
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 - radSq3 x)⁻¹
      filter_upwards [eventually_ge_atTop N] with n hn
      have hxl : radSq3 x < 1 := hx.1
      dsimp only [φR]; rw [ite_eq_left hxl]
      have hge1 : 1 ≤ |(1 - radSq3 x) * ((n : ℝ) + 2)| := by
        rw [abs_of_nonneg (mul_nonneg h1mx.le (by positivity))]
        have hlt : (1 - radSq3 x)⁻¹ < (n : ℝ) + 2 := by linarith [hN, (Nat.cast_le (α := ℝ)).mpr hn]
        have hmul := mul_le_mul_of_nonneg_left hlt.le h1mx.le
        rwa [mul_inv_cancel₀ h1mx.ne'] at hmul
      rw [hη_one _ hge1, one_smul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  -- DCT for gradient convergence
  have hψ_Grad (i : Fin 3) :
      Tendsto (fun n => normL2Pipe Lz (weakDerivPipe Lz i (fun x => vc x - φ n x)) ^ 2) atTop (𝓝 0) := by
    have hsq (n : ℕ) : normL2Pipe Lz (weakDerivPipe Lz i (fun x => vc x - φ n x)) ^ 2 =
        ∫ x in PipeFund Lz, ‖partial3 i (fun y => w y - φR n y) x‖ ^ 2 := by
      have hsm : ContDiffOn ℝ ∞ (fun x => w x - φR n x) closedPipe := hw.sub (hφR_test n).1.1.contDiffOn
      have hper : ∀ x ∈ PipeOpen, (w (shiftZ Lz x) - φR n (shiftZ Lz x)) = w x - φR n x := fun x _ => by
        rw [hw_per x, (hφR_test n).1.2 x]
      have hwk_r := real_vector_classical hL hsm.continuousOn
        ((hsm.mono open_sub_closed).differentiableOn (by simp))
        (pipeD_smooth hsm i).continuousOn (fun x hx => (pipeD_eq_partial3 _ i hx).symm) hper
      have hwk_c : HasWeakDerivPipe Lz i (fun x => vc x - φ n x)
          (fun x => realToComplex (pipeD i (fun y => w y - φR n y) x)) := by
        refine weak_congr (real_to_complex_weak hwk_r) ?_ (ae_of_all _ fun _ => rfl)
        exact ae_of_all _ fun x => realToComplexCLM.map_sub (w x) (φR n x)
      have hex : ∃ g, HasWeakDerivPipe Lz i (fun x => vc x - φ n x) g := ⟨_, hwk_c⟩
      have hspec : HasWeakDerivPipe Lz i (fun x => vc x - φ n x) (weakDerivPipe Lz i (fun x => vc x - φ n x)) := by
        unfold weakDerivPipe; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      have hae := weak_unique hL hspec hwk_c
      have hm_p : MemLp (partial3 i (fun y => w y - φR n y)) 2 (pipeMeasure Lz) :=
        hwk_r.2.1.ae_eq (by
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          exact pipeD_eq_partial3 _ i hx.1)
      rw [normL2Pipe_congr_ae hae, real_to_complex_normL2 hwk_r.2.1]
      have hae2 : pipeD i (fun y => w y - φR n y) =ᵐ[pipeMeasure Lz] partial3 i (fun y => w y - φR n y) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact pipeD_eq_partial3 _ i hx.1
      rw [normL2Pipe_congr_ae hae2, normL2Pipe_sq_eq_integral hm_p]; rfl
    simp_rw [hsq]
    have h0 : (0 : ℝ) = ∫ _ in PipeFund Lz, (0 : ℝ) := by simp
    rw [h0]
    have : IsFiniteMeasure (volume.restrict (PipeFund Lz)) := pipe_finite Lz
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * M_B * M_w + M_w) ^ 2) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hsm : ContDiffOn ℝ ∞ (fun x => w x - φR n x) closedPipe := hw.sub (hφR_test n).1.1.contDiffOn
      have hcl_c : ContinuousOn (fun y => ‖pipeD i (fun z => w z - φR n z) y‖ ^ 2) closedPipe :=
        (pipeD_smooth hsm i).continuousOn.norm.pow 2
      refine ((hcl_c.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz)).congr ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [pipeD_eq_partial3 _ i hx.1]
    · intro n; filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hxl : radSq3 x < 1 := hx.1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hev : (fun y => w y - φR n y) =ᶠ[𝓝 x] fun y => B0 ((1 - radSq3 y) * ((n : ℝ) + 2)) • w y := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
        dsimp only [φR]; rw [ite_eq_left (show radSq3 y < 1 from hy)]; dsimp only [η]; rw [sub_smul, one_smul]; abel
      have hd_sub : HasFDerivAt (fun y : Space3 => 1 - radSq3 y)
          (-((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) +
             (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ))) x := by
        have h0' : HasFDerivAt (fun y : Space3 => y 0 ^ 2)
            ((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ)) x := by
          simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).hasFDerivAt.pow 2
        have h1' : HasFDerivAt (fun y : Space3 => y 1 ^ 2)
            ((2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ)) x := by
          simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).hasFDerivAt.pow 2
        exact ((hasFDerivAt_const (1 : ℝ) x).sub (h0'.add h1')).congr_fderiv (by ext v; simp [smul_eq_mul])
      have hd_B : HasFDerivAt (fun y : Space3 => B0 ((1 - radSq3 y) * ((n : ℝ) + 2)))
          (deriv B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) •
            (((n : ℝ) + 2) • (-((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) +
              (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ))))) x := by
        have hd_arg := hd_sub.mul_const ((n : ℝ) + 2)
        exact ((show ContDiff ℝ ∞ B0 from B0.contDiff).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hd_arg
      have hdw := ((hw.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
      have hder_val : partial3 i (fun y => w y - φR n y) x =
          (deriv B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) * ((n : ℝ) + 2) *
            (if i = 2 then (0 : ℝ) else -(2 * x i))) • w x +
          B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) • partial3 i w x := by
        unfold partial3
        rw [hev.fderiv_eq, (hd_B.fun_smul hdw.hasFDerivAt).fderiv,
          add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, add_comm]
        congr 2
        fin_cases i <;> simp [basis3, smul_eq_mul] <;> ring
      rw [hder_val]
      have ht1 : ‖(deriv B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) * ((n : ℝ) + 2) *
          (if i = 2 then (0 : ℝ) else -(2 * x i))) • w x‖ ≤ 2 * M_B * M_w := by
        by_cases hbig : 1 < (1 - radSq3 x) * ((n : ℝ) + 2)
        · have hev0 : B0 =ᶠ[𝓝 ((1 - radSq3 x) * ((n : ℝ) + 2))] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hbig] with s hs
            by_contra hne
            have hmem : s ∈ Metric.ball (0 : ℝ) 1 := B0.support_eq ▸ Function.mem_support.mpr hne
            simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
            change 1 < s at hs
            exact (not_lt_of_ge (hs.le.trans (le_abs_self s))) hmem
          rw [hev0.deriv_eq, deriv_const, zero_mul, zero_mul, zero_smul, norm_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) hM_B.1) hM_w_nn
        · push Not at hbig
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
          have hcoef : |if i = 2 then (0 : ℝ) else -(2 * x i)| ≤ 2 := by
            change x 0 ^ 2 + x 1 ^ 2 < 1 at hxl
            have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 1)]⟩
            have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 0)]⟩
            fin_cases i
            · simp [abs_neg, abs_mul]; linarith
            · simp [abs_neg, abs_mul]; linarith
            · simp
          calc |deriv B0 _| * ((n : ℝ) + 2) * |if i = 2 then (0 : ℝ) else -(2 * x i)| * ‖w x‖
              ≤ M_B * ((n : ℝ) + 2) * 2 * (M_w * (1 - radSq3 x)) :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hM_B.2 _) (by positivity)) hcoef (abs_nonneg _)
                  (mul_nonneg hM_B.1 (by positivity))) (hM_w_val x (open_sub_closed hx.1)) (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hM_B.1 (by positivity)) (by norm_num))
            _ = 2 * M_B * M_w * ((1 - radSq3 x) * ((n : ℝ) + 2)) := by ring
            _ ≤ 2 * M_B * M_w * 1 := mul_le_mul_of_nonneg_left hbig (mul_nonneg (mul_nonneg (by norm_num) hM_B.1) hM_w_nn)
            _ = 2 * M_B * M_w := mul_one _
      have ht2 : ‖B0 ((1 - radSq3 x) * ((n : ℝ) + 2)) • partial3 i w x‖ ≤ M_w := by
        rw [norm_smul, Real.norm_of_nonneg B0.nonneg]
        exact (mul_le_mul B0.le_one ((hM_w_grad x hx.1).2 i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ht1 ht2)) 2
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have h1mx : 0 < 1 - radSq3 x := sub_pos.mpr hx.1
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (1 - radSq3 x)⁻¹)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hgt1 : 1 < (1 - radSq3 x) * ((n : ℝ) + 2) := by
        have hlt : 2 * (1 - radSq3 x)⁻¹ < (n : ℝ) + 2 := by linarith [hN, (Nat.cast_le (α := ℝ)).mpr hn]
        have := mul_lt_mul_of_pos_left hlt h1mx
        rw [← mul_assoc, mul_comm (1 - radSq3 x) 2, mul_assoc, mul_inv_cancel₀ h1mx.ne', mul_one] at this
        linarith
      have hev : (fun y => w y - φR n y) =ᶠ[𝓝 x] fun _ => (0 : Space3) := by
        have hopen_nbhd : IsOpen {y : Space3 | radSq3 y < 1 ∧ 1 < (1 - radSq3 y) * ((n : ℝ) + 2)} :=
          pipeOpen_isOpen.inter (isOpen_lt continuous_const ((continuous_const.sub radSq3_contDiff.continuous).mul continuous_const))
        filter_upwards [hopen_nbhd.mem_nhds ⟨hx.1, hgt1⟩] with y hy
        dsimp only [φR]; rw [ite_eq_left hy.1]
        have hge : 1 ≤ |(1 - radSq3 y) * ((n : ℝ) + 2)| := by
          rw [abs_of_nonneg (by linarith [hy.2])]; exact hy.2.le
        rw [hη_one _ hge, one_smul, sub_self]
      unfold partial3; rw [hev.fderiv_eq]; simp
  have hH1_lim : Tendsto (fun n => normH1Pipe Lz (fun x => vc x - φ n x)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => normL2Pipe Lz (fun x => vc x - φ n x) ^ 2 +
        ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (fun x => vc x - φ n x)) ^ 2) atTop (𝓝 0) := by
      simpa using hψ_L2.add (tendsto_finsetSum Finset.univ fun i _ => hψ_Grad i)
    have hsqrt := hsum.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    unfold normH1Pipe normGradL2Pipe
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hH1_lim) ε hε
  refine ⟨φ N, hφ_test N, ?_⟩
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at h1
  unfold normH1Pipe at h1 ⊢
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h1
  exact h1

/-- If `w` is smooth, `Lz`-periodic, and has zero axial mean on `PipeOpen`, then
`partial3 i w` also has zero axial mean on `PipeOpen`. -/
private lemma smooth_zero_axial_partial3 {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w PipeOpen) (hw_per : IsAxialPeriodic Lz w)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    (i : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
    ∫ z in Ioo (0 : ℝ) Lz, partial3 i w (mkSpace3 (x 0) (x 1) z) = 0 := by
  have hmp := mean_partial hL hw hw_per hx i
  have hzero_d : partial3 i (axialMeanR Lz w) x = 0 := by
    have he : axialMeanR Lz w =ᶠ[𝓝 x] fun _ => (0 : Space3) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      unfold axialMeanR; rw [hw_zero y hy, smul_zero]
    rw [partial3_congr_nhds i he]; unfold partial3; simp
  rw [hzero_d] at hmp
  unfold axialMeanR at hmp
  have h1 := congrArg (fun v : Space3 => Lz • v) hmp.symm
  simpa [smul_smul, mul_inv_cancel₀ hL.ne'] using h1

/-- If `w` is smooth, `Lz`-periodic, and has zero axial mean on `PipeOpen`, then
`lap3R w` also has zero axial mean on `PipeOpen`. -/
private lemma smooth_zero_axial_lap3R {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w PipeOpen) (hw_per : IsAxialPeriodic Lz w)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    {x : Space3} (hx : x ∈ PipeOpen) :
    ∫ z in Ioo (0 : ℝ) Lz, lap3R w (mkSpace3 (x 0) (x 1) z) = 0 := by
  have hlap_eq (z : ℝ) : lap3R w (mkSpace3 (x 0) (x 1) z) =
      ∑ i : Fin 3, partial3 i (partial3 i w) (mkSpace3 (x 0) (x 1) z) :=
    lap_vector (hw.differentiableOn (by simp))
      (fun i => (partial3_smooth hw i).differentiableOn (by simp))
      (show mkSpace3 (x 0) (x 1) z ∈ PipeOpen from hx)
  simp_rw [hlap_eq]
  have hint (i : Fin 3) : IntegrableOn (fun z => partial3 i (partial3 i w) (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    axial_integrable Lz hx (partial3_smooth (partial3_smooth hw i) i).continuousOn
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact smooth_zero_axial_partial3 hL (partial3_smooth hw i) (partial3_periodic hw_per i)
    (fun y hy => smooth_zero_axial_partial3 hL hw hw_per hw_zero i hy) i hx

set_option maxHeartbeats 1600000 in
/-- General smooth Stokes elliptic `H²` bound in terms of the Helmholtz-projected Laplacian
`A_E = -lap_E + starProjection_{closedZeroAxialGradSubmodule Lz} lap_E`. -/
private lemma smooth_stokes_elliptic_H2 {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hw_per : IsAxialPeriodic Lz w)
    (hw_wall : ∀ x, radSq3 x = 1 → w x = 0)
    (hw_div : ∀ x ∈ PipeOpen, div3R w x = 0)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    (hlap_m : MemLp (lap3R w) 2 (pipeMeasure Lz)) :
    let lap_E : PipeSlice Lz := hlap_m.toLp (lap3R w)
    let dq_E : PipeSlice Lz :=
      haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
        (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
      (closedZeroAxialGradSubmodule Lz).starProjection lap_E
    let A_E : PipeSlice Lz := -lap_E + dq_E
    normH2Pipe Lz w ≤ stokesKe Lz hL HL * ‖A_E‖ ∧
    (∀ g ∈ closedZeroAxialGradSubmodule Lz, inner ℝ A_E g = 0) ∧
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz A_E x = 0) := by
  intro lap_E dq_E A_E
  have : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  let vc : Space3 → Space3C := fun x => realToComplex (w x)
  have hw_m : MemLp w 2 (pipeMeasure Lz) := memLp_of_continuousOn_closedPipe hw.continuousOn
  -- Weak derivatives and `InDomainLnu Lz vc`, `InHPipeC Lz vc`
  have hwd_r (i : Fin 3) : HasWeakDerivPipe Lz i w (pipeD i w) :=
    real_vector_classical hL hw.continuousOn ((hw.mono open_sub_closed).differentiableOn (by simp))
      (pipeD_smooth hw i).continuousOn (fun x hx => (pipeD_eq_partial3 w i hx).symm) (fun x _ => hw_per x)
  have hwd_c (i : Fin 3) : HasWeakDerivPipe Lz i vc (fun x => realToComplex (pipeD i w x)) :=
    real_to_complex_weak (hwd_r i)
  have hvc_H1 : InH1Pipe Lz vc := ⟨(hwd_c 0).1, fun i => ⟨_, hwd_c i⟩⟩
  have hvc_wd1 (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i vc x = realToComplex (partial3 i w x) := by
    filter_upwards [weak_unique hL (hvc_H1.weak i) (hwd_c i), ae_restrict_mem (fund_measurable Lz)] with x hx hmem
    rw [hx, pipeD_eq_partial3 w i hmem.1]
  have hwd2_r (i j : Fin 3) : HasWeakDerivPipe Lz i (pipeD j w) (pipeD i (pipeD j w)) :=
    real_vector_classical hL (pipeD_smooth hw j).continuousOn
      (((pipeD_smooth hw j).mono open_sub_closed).differentiableOn (by simp))
      (pipeD_smooth (pipeD_smooth hw j) i).continuousOn
      (fun x hx => (pipeD_eq_partial3 _ i hx).symm) (fun x _ => pipeD_periodic hw_per j x)
  have hwd2_c (i j : Fin 3) : HasWeakDerivPipe Lz i (weakDerivPipe Lz j vc)
      (fun x => realToComplex (pipeD i (pipeD j w) x)) :=
    weak_congr (real_to_complex_weak (hwd2_r i j))
      ((weak_unique hL (hvc_H1.weak j) (hwd_c j)).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl)
  have hvc_H2 : InH2Pipe Lz vc := ⟨hvc_H1, fun j => ⟨(hvc_H1.weak j).2.1, fun i => ⟨_, hwd2_c i j⟩⟩⟩
  have hvc_H10 : InH10Pipe Lz vc := smooth_vanish_wall_inH10Pipe hL hw hw_per hw_wall
  have hvc_sol : IsSolenoidalPipeC Lz vc := by
    refine ⟨hvc_H1.1, fun φ hφ => ?_⟩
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
    have hinner_split (x : Space3) : inner ℂ (vc x) (grad3C φ x) =
        (inner ℝ (grad3R φr x) (w x) : ℂ) + Complex.I * (inner ℝ (grad3R φi x) (w x) : ℂ) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      have hr_c (v : Space3) (j : Fin 3) : realToComplex v j = (v j : ℂ) := by fin_cases j <;> rfl
      have hgC (j : Fin 3) : grad3C φ x j = partial3 j φ x := rfl
      have hgR (ψ : Space3 → ℝ) (j : Fin 3) : grad3R ψ x j = partial3 j ψ x := rfl
      simp only [vc, hgC, hgR, hr_c, hpart, RCLike.inner_apply, Complex.conj_ofReal]
      change _ = (((w x 0 * partial3 0 φr x + w x 1 * partial3 1 φr x + w x 2 * partial3 2 φr x : ℝ) : ℂ)) +
        Complex.I * (((w x 0 * partial3 0 φi x + w x 1 * partial3 1 φi x + w x 2 * partial3 2 φi x : ℝ) : ℂ))
      push_cast; ring
    have hpr := pressure_work_zero hL hw hw_per hw_wall hw_div hφr.1.contDiffOn (fun x _ => hφr.2 x)
    have hpi := pressure_work_zero hL hw hw_per hw_wall hw_div hφi.1.contDiffOn (fun x _ => hφi.2 x)
    have hirC : Integrable (fun x => (inner ℝ (grad3R φr x) (w x) : ℂ)) (pipeMeasure Lz) :=
      Complex.ofRealCLM.integrable_comp hpr.1
    have hiiC : Integrable (fun x => Complex.I * (inner ℝ (grad3R φi x) (w x) : ℂ)) (pipeMeasure Lz) :=
      (Complex.ofRealCLM.integrable_comp hpi.1).const_mul Complex.I
    change ∫ x, inner ℂ (vc x) (grad3C φ x) ∂pipeMeasure Lz = 0
    simp_rw [hinner_split]
    rw [integral_add hirC hiiC, integral_const_mul]
    have h0r : (∫ x, (inner ℝ (grad3R φr x) (w x) : ℂ) ∂pipeMeasure Lz) = 0 := by
      change (∫ x, Complex.ofRealCLM (inner ℝ (grad3R φr x) (w x)) ∂pipeMeasure Lz) = 0
      rw [Complex.ofRealCLM.integral_comp_comm hpr.1, hpr.2, map_zero]
    have h0i : (∫ x, (inner ℝ (grad3R φi x) (w x) : ℂ) ∂pipeMeasure Lz) = 0 := by
      change (∫ x, Complex.ofRealCLM (inner ℝ (grad3R φi x) (w x)) ∂pipeMeasure Lz) = 0
      rw [Complex.ofRealCLM.integral_comp_comm hpi.1, hpi.2, map_zero]
    rw [h0r, h0i, mul_zero, add_zero]
  have hvc_dom : InDomainLnu Lz vc := ⟨hvc_H2, hvc_H10, hvc_sol⟩
  have hvc_H : InHPipeC Lz vc := by
    refine ⟨hvc_sol, ?_⟩
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    unfold axialMeanC vc
    have hi : IntegrableOn (fun z => w (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
      axial_integrable Lz hx.1 (hw.mono open_sub_closed).continuousOn
    change Lz⁻¹ • ∫ z in Ioo 0 Lz, realToComplexCLM (w (mkSpace3 (x 0) (x 1) z)) = 0
    rw [realToComplexCLM.integral_comp_comm hi, hw_zero x hx.1, map_zero, smul_zero]
  have hvc_lap : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz vc x = realToComplex (lap3R w x) := by
    have he2 (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
        weakDerivPipe Lz i (weakDerivPipe Lz i vc) x = realToComplex (partial3 i (partial3 i w) x) := by
      filter_upwards [weak_unique hL ((hvc_H2.2 i).weak i) (hwd2_c i i),
        ae_restrict_mem (fund_measurable Lz)] with x hx hmem
      rw [hx, pipeD_eq_partial3 _ i hmem.1]
      have hev : pipeD i w =ᶠ[𝓝 x] partial3 i w := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hmem.1] with y hy using pipeD_eq_partial3 w i hy
      rw [partial3_congr_nhds i hev]
    filter_upwards [ae_all_iff.mpr he2, ae_restrict_mem (fund_measurable Lz)] with x hx hmem
    unfold weakLapPipe
    rw [lap_vector ((hw.mono open_sub_closed).differentiableOn (by simp))
      (fun i => (partial3_smooth (hw.mono open_sub_closed) i).differentiableOn (by simp)) hmem.1,
      ← realToComplexCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => hx i
  -- 1. `A_E` has zero axial mean and is orthogonal to `closedZeroAxialGradSubmodule Lz`
  have hA_orth : ∀ g ∈ closedZeroAxialGradSubmodule Lz, inner ℝ A_E g = 0 := fun g hg => by
    have hor := Submodule.starProjection_inner_eq_zero lap_E g hg
    have hA_eq : A_E = -(lap_E - dq_E) := by dsimp only [A_E]; abel
    rw [hA_eq, inner_neg_left, hor, neg_zero]
  have hlap_zero : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz lap_E x = 0 := by
    have hdiff_zero : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz (fun y => lap_E y - lap3R w y) x = 0 := by
      have hsub_m : MemLp (fun y => lap_E y - lap3R w y) 2 (pipeMeasure Lz) := (Lp.memLp lap_E).sub hlap_m
      have hm := (axialMeanR_memLp_and_norm_le hL hsub_m).1
      have hn : normL2Pipe Lz (axialMeanR Lz (fun y => lap_E y - lap3R w y)) = 0 := by
        apply le_antisymm _ ENNReal.toReal_nonneg
        calc _ ≤ normL2Pipe Lz (fun y => lap_E y - lap3R w y) := (axialMeanR_memLp_and_norm_le hL hsub_m).2
          _ = normL2Pipe Lz (fun _ : Space3 => (0 : Space3)) :=
              normL2Pipe_congr_ae (hlap_m.coeFn_toLp.mono fun y hy => sub_eq_zero.mpr hy)
          _ = 0 := by unfold normL2Pipe normLpPipe; simp
      have hlp : hm.toLp _ = 0 := by apply norm_eq_zero.mp; rw [Lp.norm_toLp _ hm]; exact hn
      filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x h1 h2
      rw [← h1, hlp, h2]; rfl
    filter_upwards [hdiff_zero, pipe_slice_ae_real (Lp.memLp lap_E), pipe_slice_ae_real hlap_m,
      ae_restrict_mem (fund_measurable Lz)] with x hdz h1 h2 hmem
    have hsub : axialMeanR Lz (fun y => lap_E y - lap3R w y) x =
        axialMeanR Lz lap_E x - axialMeanR Lz (lap3R w) x := by
      unfold axialMeanR; dsimp only; rw [integral_sub h1 h2, smul_sub]
    have hl0 : axialMeanR Lz (lap3R w) x = 0 := by
      unfold axialMeanR
      rw [smooth_zero_axial_lap3R hL (hw.mono open_sub_closed) hw_per hw_zero hmem.1, smul_zero]
    rw [hsub, hl0, sub_zero] at hdz; exact hdz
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
    · have hAC_mem : MemLp (fun x => realToComplex (A_E x)) 2 (pipeMeasure Lz) :=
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
    · filter_upwards [hvc_H.2, hA_zero, pipe_slice_ae_real hw_m, pipe_slice_ae_real (Lp.memLp A_E)] with x h1 h2 h3 h4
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
  have hspec_all := HL.stokes_spectrum.choose_spec
  obtain ⟨w', hw'_ss, hw'_exp⟩ := hspec_all.2.2 1 1 gC one_pos (by norm_num) hgC_inH
  have hw'_H2 : normH2Pipe Lz w' ≤ stokesKSpec hL HL * normL2Pipe Lz gC := by
    have h := (shifted_stokes_estimates (by norm_num : (1 : ℝ) ≤ (1 : ℂ).re) one_pos hspec_all.1
      (show 0 ≤ normL2Pipe Lz gC from ENNReal.toReal_nonneg) hw'_exp).2.2
    rw [Real.one_rpow, mul_one] at h; exact h
  -- 3. Uniqueness: `w' =ᵐ vc`
  obtain ⟨_, p_seq, _, hgp_m, hp_prop, _, hgrad_tend, _⟩ :=
    stokes_pressure_interpolation hL hw hw_per hw_zero hlap_m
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
      filter_upwards [hm, h1] with x hmx h1x; rw [← h1x, hmx]; module
    filter_upwards [hw'_pde, hlap_d, hvc_lap, hlap_m.coeFn_toLp,
      Lp.coeFn_add (-lap_E) dq_E, Lp.coeFn_neg lap_E] with x hwp hld hvl hl_to hadd hneg
    have hA_x : A_E x = -(lap3R w x) + dq_E x := by
      change (-lap_E + dq_E) x = _; rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hl_to]
    have hg_x : gC x = vc x - realToComplex (lap3R w x) + realToComplex (dq_E x) := by
      change realToComplexCLM (w x + A_E x) = _
      rw [hA_x, map_add, map_add, map_neg]
      change vc x + (-realToComplex (lap3R w x) + realToComplex (dq_E x)) = _; abel
    simp only [one_smul, Complex.ofReal_one] at hwp
    rw [hg_x] at hwp; rw [hld, hvl]
    change (w' x - vc x) - (weakLapPipe Lz w' x - realToComplex (lap3R w x)) + weakGradPipeC Lz p' x = _
    have h2 : w' x - weakLapPipe Lz w' x + weakGradPipeC Lz p' x =
        vc x - realToComplex (lap3R w x) + realToComplex (dq_E x) := hwp
    rw [← sub_eq_zero] at h2 ⊢; rw [← h2]; abel
  have hd_dq_zero : (∫ x, inner ℂ (d x) (realToComplex (dq_E x)) ∂pipeMeasure Lz) = 0 := by
    let d_lp : PipeVelocity Lz := hd_dom.1.1.1.toLp d
    let dq_lp : PipeVelocity Lz := (realToComplexCLM.comp_memLp' (Lp.memLp dq_E)).toLp (fun x => realToComplex (dq_E x))
    let gp_lp (m : ℕ) : PipeVelocity Lz := (realToComplexCLM.comp_memLp' (hgp_m m)).toLp (fun x => realToComplex (grad3R (p_seq m) x))
    have htend_C : Tendsto (fun m => inner ℂ d_lp (gp_lp m)) atTop (𝓝 (inner ℂ d_lp dq_lp)) := by
      refine tendsto_const_nhds.inner ?_
      rw [Metric.tendsto_atTop] at hgrad_tend ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hgrad_tend ε hε
      refine ⟨N, fun m hm => ?_⟩
      have hdist_eq : dist (gp_lp m) dq_lp = dist ((hgp_m m).toLp (grad3R (p_seq m))) dq_E := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : ‖gp_lp m - dq_lp‖ = normL2Pipe Lz (fun x => realToComplex (grad3R (p_seq m) x - dq_E x)) := by
          rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (gp_lp m) dq_lp, (realToComplexCLM.comp_memLp' (hgp_m m)).coeFn_toLp,
            (realToComplexCLM.comp_memLp' (Lp.memLp dq_E)).coeFn_toLp] with x a b c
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
        have hsc := scalar_classical hL (hp_prop m).1.continuousOn
          (((hp_prop m).1.mono open_sub_closed).differentiableOn (by simp))
          (pipeD_smooth (hp_prop m).1 i).continuousOn (fun x hx => (pipeD_eq_partial3 _ i hx).symm) (hp_prop m).2.1
        refine weak_congr hsc (ae_of_all _ fun _ => rfl) ?_
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx; rw [pipeD_eq_partial3 _ i hx.1]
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
        rw [a, c]; exact congrArg (inner ℂ (d x)) b
      rw [heq]; exact weak_pressure_complex hL hd_dom.2 hqm_H1
    have hlim0 : inner ℂ d_lp dq_lp = 0 :=
      tendsto_nhds_unique htend_C (tendsto_const_nhds.congr fun m => (hzero_m m).symm)
    rw [L2.inner_def] at hlim0
    refine (integral_congr_ae ?_).symm.trans hlim0
    filter_upwards [hd_dom.1.1.1.coeFn_toLp, (realToComplexCLM.comp_memLp' (Lp.memLp dq_E)).coeFn_toLp] with x a b
    change inner ℂ (d_lp x) (dq_lp x) = inner ℂ (d x) (realToComplex (dq_E x))
    rw [a]; exact congrArg (inner ℂ (d x)) b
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
  -- 4. Compare `normH2Pipe Lz w = normH2Pipe Lz vc = normH2Pipe Lz w'`
  have hH2_eq : normH2Pipe Lz w = normH2Pipe Lz vc := by
    have hL2 : normL2Pipe Lz w = normL2Pipe Lz vc := (real_to_complex_normL2 hw_m).symm
    have hGrad : normGradL2Pipe Lz w = normGradL2Pipe Lz vc := by
      unfold normGradL2Pipe; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := real_weakDerivPipe_eq_ae hL (hwd_r i)
      have h2 := weak_unique hL (hvc_H1.weak i) (hwd_c i)
      rw [normL2Pipe_congr_ae h1, normL2Pipe_congr_ae h2, real_to_complex_normL2 (hwd_r i).2.1]
    have hHess : normHessL2Pipe Lz w = normHessL2Pipe Lz vc := by
      unfold normHessL2Pipe; congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hcl_r : HasWeakDerivPipe Lz i (weakDerivPipe Lz j w) (pipeD i (pipeD j w)) :=
        weak_congr (hwd2_r i j) (real_weakDerivPipe_eq_ae hL (hwd_r j)).symm (ae_of_all _ fun _ => rfl)
      rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hcl_r),
        normL2Pipe_congr_ae (weak_unique hL ((hvc_dom.1.2 j).weak i) (hwd2_c i j)),
        real_to_complex_normL2 (hwd2_r i j).2.1]
    unfold normH2Pipe normH1Pipe; rw [hL2, hGrad, hHess]
  -- 5. Bound `normL2Pipe Lz w ≤ Lz ^ 2 * ‖A_E‖`
  have hw_poin : normL2Pipe Lz w ≤ Lz * normGradL2Pipe Lz w :=
    pipe_axial_poincare_vec hL hw hw_per hw_zero
  have hwork_v : inner ℝ (hw_m.toLp w) A_E = normGradL2Pipe Lz w ^ 2 := by
    have h_dq0 : inner ℝ (hw_m.toLp w) dq_E = 0 := by
      have ht := (hgrad_tend.inner tendsto_const_nhds :
        Tendsto (fun m => inner ℝ ((hgp_m m).toLp (grad3R (p_seq m))) (hw_m.toLp w)) atTop (𝓝 (inner ℝ dq_E (hw_m.toLp w))))
      have hz (m : ℕ) : inner ℝ ((hgp_m m).toLp (grad3R (p_seq m))) (hw_m.toLp w) = 0 := by
        rw [L2.inner_def]
        refine (integral_congr_ae ?_).trans (pressure_work_zero hL hw hw_per hw_wall hw_div (hp_prop m).1 (hp_prop m).2.1).2
        filter_upwards [(hgp_m m).coeFn_toLp, hw_m.coeFn_toLp] with x a b; rw [a, b]
      rw [real_inner_comm]
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m => (hz m).symm)
    have h_lap : inner ℝ (hw_m.toLp w) (-lap_E) = normGradL2Pipe Lz w ^ 2 := by
      rw [inner_neg_right, real_inner_comm, L2.inner_def, normGradL2Pipe_eq_classical hL hw (fun x _ => hw_per x)]
      have hlz := lap_work_zero hL hw hw_per hw_wall
      have hL_i : Integrable (fun x => inner ℝ (lap3R w x) (w x)) (pipeMeasure Lz) :=
        real_inner_integrable hlap_m hw_m
      have hG_i : Integrable (fun x => ‖gradArray w x‖ ^ 2) (pipeMeasure Lz) :=
        (hlz.1.sub hL_i).congr (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring)
      have hsum0 := hlz.2; erw [integral_add hG_i hL_i] at hsum0
      have hc1 : (∫ x, inner ℝ (lap_E x) ((hw_m.toLp w) x) ∂pipeMeasure Lz) =
          ∫ x, inner ℝ (lap3R w x) (w x) ∂pipeMeasure Lz :=
        integral_congr_ae (by filter_upwards [hlap_m.coeFn_toLp, hw_m.coeFn_toLp] with x a b; rw [a, b])
      have hc2 : (∫ x, ‖gradArray w x‖ ^ 2 ∂pipeMeasure Lz) =
          ∫ x, ∑ i : Fin 3, ‖partial3 i w x‖ ^ 2 ∂pipeMeasure Lz :=
        integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [PiLp.norm_sq_eq_of_L2]; rfl)
      rw [hc1, ← hc2]; linarith
    dsimp only [A_E]; rw [inner_add_right, h_lap, h_dq0, add_zero]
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
  refine ⟨?_, hA_orth, hA_zero⟩
  calc normH2Pipe Lz w = normH2Pipe Lz vc := hH2_eq
    _ = normH2Pipe Lz w' := (normH2_congr hw'_eq_vc).symm
    _ ≤ stokesKSpec hL HL * normL2Pipe Lz gC := hw'_H2
    _ ≤ stokesKSpec hL HL * ((1 + Lz ^ 2) * ‖A_E‖) :=
        mul_le_mul_of_nonneg_left hgC_norm (stokesKSpec_nonneg hL HL)
    _ ≤ (stokesKSpec hL HL + 1) * (1 + Lz ^ 2) * ‖A_E‖ := by
        nlinarith [norm_nonneg A_E, sq_nonneg Lz]

/-- General stationary 3D pipe Stokes `H²` regularity:
for smooth `Lz`-periodic `(w, π, S)` on `closedPipe` with `w = 0` on `∂D`, `div w = 0`,
zero axial mean `∫₀^{Lz} w = 0`, and `-ν Δw + ∇π = S` on `PipeOpen`,
we obtain `ν ‖w‖_{H²} ≤ stokesKe * ‖S‖_{L²}` and `‖∇π‖_{L²} ≤ (1 + 3 * stokesKe) * ‖S‖_{L²}`. -/
theorem pipe_stokes_H2_general {Lz ν : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν)
    {w S : Space3 → Space3} {π : Space3 → ℝ}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hπ : ContDiffOn ℝ ∞ π closedPipe) (hS : ContDiffOn ℝ ∞ S closedPipe)
    (hw_per : IsAxialPeriodic Lz w) (hπ_per : IsAxialPeriodic Lz π)
    (hw_wall : ∀ x, radSq3 x = 1 → w x = 0)
    (hw_div : ∀ x ∈ PipeOpen, div3R w x = 0)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    (heq : ∀ x ∈ PipeOpen, -(ν • lap3R w x) + grad3R π x = S x) :
    ν * normH2Pipe Lz w ≤ stokesKe Lz hL HL * normL2Pipe Lz S ∧
    normL2Pipe Lz (grad3R π) ≤ (1 + 3 * stokesKe Lz hL HL) * normL2Pipe Lz S := by
  have : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  have hlap_ae : ∀ᵐ x ∂pipeMeasure Lz, lap3R w x = ∑ i : Fin 3, pipeD i (pipeD i w) x := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [lap_vector ((hw.mono open_sub_closed).differentiableOn (by simp))
      (fun i => (partial3_smooth (hw.mono open_sub_closed) i).differentiableOn (by simp)) hx.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pipeD_eq_partial3 _ i hx.1]
    have hev : partial3 i w =ᶠ[𝓝 x] pipeD i w := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using (pipeD_eq_partial3 w i hy).symm
    exact partial3_congr_nhds i hev
  have hsum_m : MemLp (fun x => ∑ i : Fin 3, pipeD i (pipeD i w) x) 2 (pipeMeasure Lz) :=
    memLp_of_continuousOn_closedPipe
      (continuousOn_finsetSum Finset.univ fun i _ => (pipeD_smooth (pipeD_smooth hw i) i).continuousOn)
  have hlap_m : MemLp (lap3R w) 2 (pipeMeasure Lz) := hsum_m.ae_eq (hlap_ae.mono fun _ h => h.symm)
  have hS_m : MemLp S 2 (pipeMeasure Lz) := memLp_of_continuousOn_closedPipe hS.continuousOn
  have hgradπ_m : MemLp (grad3R π) 2 (pipeMeasure Lz) := grad3R_memLp_closed hπ
  let lap_E : PipeSlice Lz := hlap_m.toLp (lap3R w)
  let dq_E : PipeSlice Lz := (closedZeroAxialGradSubmodule Lz).starProjection lap_E
  let A_E : PipeSlice Lz := -lap_E + dq_E
  let S_E : PipeSlice Lz := hS_m.toLp S
  let gradπ_E : PipeSlice Lz := hgradπ_m.toLp (grad3R π)
  obtain ⟨hH2_le, hA_orth, hA_zero⟩ :=
    smooth_stokes_elliptic_H2 hL HL hw hw_per hw_wall hw_div hw_zero hlap_m
  -- Equation in `PipeSlice Lz`: `ν • A_E + (gradπ_E - ν • dq_E) = S_E`
  have hmom : ν • A_E + (gradπ_E - ν • dq_E) = S_E := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (ν • A_E) (gradπ_E - ν • dq_E),
      Lp.coeFn_smul ν A_E, Lp.coeFn_add (-lap_E) dq_E, Lp.coeFn_neg lap_E,
      Lp.coeFn_sub gradπ_E (ν • dq_E), Lp.coeFn_smul ν dq_E,
      hlap_m.coeFn_toLp, hgradπ_m.coeFn_toLp, hS_m.coeFn_toLp,
      ae_restrict_mem (fund_measurable Lz)] with x e1 e2 e3 e4 e5 e6 fl fg fs hx
    simp only [e1, e2, e5, e6, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    have hA_x : A_E x = -(lap3R w x) + dq_E x := by
      change (-lap_E + dq_E) x = _; rw [e3, Pi.add_apply, e4, Pi.neg_apply, fl]
    rw [hA_x, fg, fs, smul_add, smul_neg]
    have hx' := heq x hx.1
    rw [← sub_eq_zero] at hx' ⊢; rw [← hx']; abel
  -- Orthogonality: `inner ℝ A_E (gradπ_E - ν • dq_E) = 0`
  have hA_gradπ : inner ℝ A_E gradπ_E = 0 := by
    rw [L2.inner_def]
    have he : (∫ x, inner ℝ (A_E x) (gradπ_E x) ∂pipeMeasure Lz) =
        ∫ x in PipeFund Lz, inner ℝ (A_E x) (grad3R π x) := by
      refine integral_congr_ae ?_
      filter_upwards [hgradπ_m.coeFn_toLp] with x hx; rw [hx]
    rw [he]
    exact orth_grad3R_of_orth_zeroAxial hL hA_orth (orth_z_indep_of_axialMeanR_zero hL hA_zero)
      hπ (fun x _ => hπ_per x)
  have hA_dq : inner ℝ A_E dq_E = 0 :=
    hA_orth dq_E ((closedZeroAxialGradSubmodule Lz).starProjection_apply_mem lap_E)
  have hνA_le_S : ν * ‖A_E‖ ≤ normL2Pipe Lz S := by
    have hpair : inner ℝ (ν • A_E) (ν • A_E) = inner ℝ (ν • A_E) S_E := by
      rw [← hmom]
      simp only [inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hA_gradπ, hA_dq, mul_zero, sub_self, add_zero]
    have hsq : (ν * ‖A_E‖) ^ 2 ≤ (ν * ‖A_E‖) * normL2Pipe Lz S := by
      have h1 : ‖ν • A_E‖ ^ 2 ≤ ‖ν • A_E‖ * ‖S_E‖ := by
        rw [← real_inner_self_eq_norm_sq, hpair]
        exact real_inner_le_norm _ _
      rw [norm_smul, Real.norm_of_nonneg hν.le, Lp.norm_toLp _ hS_m] at h1
      exact h1
    have hnn : 0 ≤ ν * ‖A_E‖ := mul_nonneg hν.le (norm_nonneg _)
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0]; exact ENNReal.toReal_nonneg
    · nlinarith
  have hH2_main : ν * normH2Pipe Lz w ≤ stokesKe Lz hL HL * normL2Pipe Lz S := by
    calc ν * normH2Pipe Lz w ≤ ν * (stokesKe Lz hL HL * ‖A_E‖) := mul_le_mul_of_nonneg_left hH2_le hν.le
      _ = stokesKe Lz hL HL * (ν * ‖A_E‖) := by ring
      _ ≤ stokesKe Lz hL HL * normL2Pipe Lz S :=
        mul_le_mul_of_nonneg_left hνA_le_S (by linarith [stokesKe_ge_one Lz hL HL])
  -- Pressure gradient bound: `grad3R π = S + ν • lap3R w` and `‖lap3R w‖₂ ≤ 3 * normH2Pipe Lz w`
  have hlap_le_H2 : normL2Pipe Lz (lap3R w) ≤ 3 * normH2Pipe Lz w := by
    have hwd_r (i : Fin 3) : HasWeakDerivPipe Lz i w (pipeD i w) :=
      real_vector_classical hL hw.continuousOn ((hw.mono open_sub_closed).differentiableOn (by simp))
        (pipeD_smooth hw i).continuousOn (fun x hx => (pipeD_eq_partial3 w i hx).symm) (fun x _ => hw_per x)
    have hwd2_r (i : Fin 3) : HasWeakDerivPipe Lz i (weakDerivPipe Lz i w) (pipeD i (pipeD i w)) :=
      weak_congr
        (real_vector_classical hL (pipeD_smooth hw i).continuousOn
          (((pipeD_smooth hw i).mono open_sub_closed).differentiableOn (by simp))
          (pipeD_smooth (pipeD_smooth hw i) i).continuousOn
          (fun x hx => (pipeD_eq_partial3 _ i hx).symm) (fun x _ => pipeD_periodic hw_per i x))
        (real_weakDerivPipe_eq_ae hL (hwd_r i)).symm (ae_of_all _ fun _ => rfl)
    have hdi_m (i : Fin 3) : MemLp (pipeD i (pipeD i w)) 2 (pipeMeasure Lz) :=
      memLp_of_continuousOn_closedPipe (pipeD_smooth (pipeD_smooth hw i) i).continuousOn
    have hdi_le (i : Fin 3) : normL2Pipe Lz (pipeD i (pipeD i w)) ≤ normH2Pipe Lz w := by
      have h1 : normL2Pipe Lz (pipeD i (pipeD i w)) = normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz i w)) :=
        (normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (hwd2_r i))).symm
      rw [h1]
      have h2 : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz i w)) ≤ normHessL2Pipe Lz w := by
        unfold normHessL2Pipe
        refine Real.le_sqrt_of_sq_le ?_
        calc normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz i w)) ^ 2
            ≤ ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j w)) ^ 2 :=
              Finset.single_le_sum (f := fun j : Fin 3 => normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j w)) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          _ ≤ ∑ k : Fin 3, ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz j w)) ^ 2 :=
              Finset.single_le_sum (f := fun k : Fin 3 => ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz j w)) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h3 : normHessL2Pipe Lz w ≤ normH2Pipe Lz w := by
        unfold normH2Pipe
        exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      exact h2.trans h3
    have hlap_eq_sum : lap_E = ∑ i : Fin 3, (hdi_m i).toLp (pipeD i (pipeD i w)) := by
      apply Lp.ext
      have hsum_coe : ∀ᵐ x ∂pipeMeasure Lz, (∑ i : Fin 3, (hdi_m i).toLp (pipeD i (pipeD i w))) x =
          ∑ i : Fin 3, ((hdi_m i).toLp (pipeD i (pipeD i w))) x := by
        rw [Fin.sum_univ_three]
        filter_upwards [Lp.coeFn_add ((hdi_m 0).toLp _ + (hdi_m 1).toLp _) ((hdi_m 2).toLp _),
          Lp.coeFn_add ((hdi_m 0).toLp _) ((hdi_m 1).toLp _)] with x a b
        rw [a, Pi.add_apply, b, Pi.add_apply, Fin.sum_univ_three]
      filter_upwards [hlap_m.coeFn_toLp, hlap_ae, hsum_coe,
        ae_all_iff.mpr fun i => (hdi_m i).coeFn_toLp] with x a b c d
      rw [a, b, c]
      exact Finset.sum_congr rfl fun i _ => (d i).symm
    have hnorm_sum : ‖lap_E‖ ≤ ∑ i : Fin 3, normL2Pipe Lz (pipeD i (pipeD i w)) := by
      rw [hlap_eq_sum]
      refine (norm_sum_le Finset.univ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Lp.norm_toLp _ (hdi_m i)]; rfl
    rw [show normL2Pipe Lz (lap3R w) = ‖lap_E‖ from (Lp.norm_toLp _ hlap_m).symm]
    calc ‖lap_E‖ ≤ ∑ i : Fin 3, normL2Pipe Lz (pipeD i (pipeD i w)) := hnorm_sum
      _ ≤ ∑ _ : Fin 3, normH2Pipe Lz w := Finset.sum_le_sum fun i _ => hdi_le i
      _ = 3 * normH2Pipe Lz w := by simp
  have hgradπ_eq : gradπ_E = S_E + ν • lap_E := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add S_E (ν • lap_E), Lp.coeFn_smul ν lap_E,
      hgradπ_m.coeFn_toLp, hS_m.coeFn_toLp, hlap_m.coeFn_toLp,
      ae_restrict_mem (fund_measurable Lz)] with x a b fg fs fl hx
    rw [a, Pi.add_apply, b, Pi.smul_apply, fg, fs, fl]
    have hx' := heq x hx.1
    rw [← sub_eq_zero] at hx' ⊢; rw [← hx']; abel
  have hgradπ_le : normL2Pipe Lz (grad3R π) ≤ (1 + 3 * stokesKe Lz hL HL) * normL2Pipe Lz S := by
    have htri : normL2Pipe Lz (grad3R π) ≤ normL2Pipe Lz S + ν * normL2Pipe Lz (lap3R w) := by
      have h1 : ‖gradπ_E‖ ≤ ‖S_E‖ + ‖ν • lap_E‖ := by rw [hgradπ_eq]; exact norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg hν.le, Lp.norm_toLp _ hgradπ_m,
        Lp.norm_toLp _ hS_m, Lp.norm_toLp _ hlap_m] at h1
      exact h1
    calc normL2Pipe Lz (grad3R π)
        ≤ normL2Pipe Lz S + ν * normL2Pipe Lz (lap3R w) := htri
      _ ≤ normL2Pipe Lz S + ν * (3 * normH2Pipe Lz w) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlap_le_H2 hν.le)
      _ = normL2Pipe Lz S + 3 * (ν * normH2Pipe Lz w) := by ring
      _ ≤ normL2Pipe Lz S + 3 * (stokesKe Lz hL HL * normL2Pipe Lz S) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hH2_main (by norm_num : (0 : ℝ) ≤ 3))
      _ = (1 + 3 * stokesKe Lz hL HL) * normL2Pipe Lz S := by ring
  exact ⟨hH2_main, hgradπ_le⟩

/-! ## 3. Axial (`pipeD 2`) and rotational (`rotVec3`, `angDeriv3`) symmetries -/

lemma pipeD2_wall {w : Space3 → Space3} (hw : ContDiffOn ℝ ∞ w closedPipe)
    (hw_wall : ∀ x, radSq3 x = 1 → w x = 0) {x : Space3} (hx : radSq3 x = 1) :
    pipeD 2 w x = 0 := by
  let γ : ℝ → Space3 := fun t => x + t • basis3 2
  have hγ_wall (t : ℝ) : radSq3 (γ t) = 1 := by
    unfold radSq3 γ
    simpa [basis3] using show x 0 ^ 2 + x 1 ^ 2 = 1 from hx
  have hγ_maps : MapsTo γ univ closedPipe := fun t _ => (hγ_wall t).le
  have hγ_deriv : HasDerivAt γ (basis3 2) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (basis3 2)).const_add x
  have hw_fd : HasFDerivWithinAt w (fderivWithin ℝ w closedPipe x) closedPipe (γ 0) := by
    have hx0 : γ 0 = x := by simp [γ]
    rw [hx0]
    exact (hw.differentiableOn (by simp) x hx.le).hasFDerivWithinAt
  have hcomp : HasDerivAt (w ∘ γ) (pipeD 2 w x) 0 := by
    have h1 := hw_fd.comp_hasDerivWithinAt 0 hγ_deriv.hasDerivWithinAt hγ_maps
    rwa [hasDerivWithinAt_univ] at h1
  have hzero : w ∘ γ = fun _ => (0 : Space3) := funext fun t => hw_wall (γ t) (hγ_wall t)
  rw [hzero] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : Space3))

lemma pipeD2_div {w : Space3 → Space3} (hw : ContDiffOn ℝ ∞ w closedPipe)
    (hw_div : ∀ x ∈ PipeOpen, div3R w x = 0) {x : Space3} (hx : x ∈ PipeOpen) :
    div3R (pipeD 2 w) x = 0 := by
  have hwo : ContDiffOn ℝ ∞ w PipeOpen := hw.mono open_sub_closed
  have hstep (i : Fin 3) : partial3 i (fun y => pipeD 2 w y i) x =
      partial3 2 (fun y => partial3 i (fun z => w z i) y) x := by
    have hev : (fun y => pipeD 2 w y i) =ᶠ[𝓝 x] partial3 2 (fun z => w z i) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      rw [pipeD_eq_partial3 w 2 hy,
        component_partial ((hwo.contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp)) 2 i]
    rw [partial3_congr_nhds i hev]
    have hci : ContDiffOn ℝ ∞ (fun z => w z i) PipeOpen :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hwo
    exact commute_partial_gen hci hx i 2
  unfold div3R
  simp_rw [hstep]
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun y => partial3 i (fun z => w z i) y) x := by
    have hci : ContDiffOn ℝ ∞ (fun z => w z i) PipeOpen :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hwo
    exact ((partial3_smooth hci i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [← partial3_finset_sum Finset.univ 2 (fun i _ => hd i)]
  have hev0 : (fun y => ∑ i : Fin 3, partial3 i (fun z => w z i) y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hw_div y hy
  rw [partial3_congr_nhds 2 hev0]; unfold partial3; simp

lemma pipeD2_zero_axial {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hw_per : IsAxialPeriodic Lz w)
    {x : Space3} (hx : x ∈ PipeOpen) :
    ∫ z in Ioo (0 : ℝ) Lz, pipeD 2 w (mkSpace3 (x 0) (x 1) z) = 0 := by
  have hwo : ContDiffOn ℝ ∞ w PipeOpen := hw.mono open_sub_closed
  have hderiv (z : ℝ) : HasDerivAt (fun s => w (mkSpace3 (x 0) (x 1) s)) (pipeD 2 w (mkSpace3 (x 0) (x 1) z)) z := by
    have hz_open : mkSpace3 (x 0) (x 1) z ∈ PipeOpen := hx
    rw [pipeD_eq_partial3 w 2 hz_open]
    have hline : HasDerivAt (fun s : ℝ => mkSpace3 (x 0) (x 1) s) (basis3 2) z := by
      have he : (fun s : ℝ => mkSpace3 (x 0) (x 1) s) = fun s => mkSpace3 (x 0) (x 1) 0 + s • basis3 2 := by
        ext s i; fin_cases i <;> simp [mkSpace3_0, mkSpace3_1, mkSpace3_2, basis3]
      rw [he]
      simpa using ((hasDerivAt_id z).smul_const (basis3 2)).const_add (mkSpace3 (x 0) (x 1) 0)
    have hdw := ((hwo.contDiffAt (pipeOpen_isOpen.mem_nhds hz_open)).differentiableAt (by simp)).hasFDerivAt
    exact hdw.comp_hasDerivAt z hline
  have hline_cont : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
    have he : (fun z : ℝ => mkSpace3 (x 0) (x 1) z) = fun z => mkSpace3 (x 0) (x 1) 0 + z • basis3 2 := by
      ext z i; fin_cases i <;> simp [mkSpace3_0, mkSpace3_1, mkSpace3_2, basis3]
    rw [he]; fun_prop
  have hint : IntervalIntegrable (fun z => pipeD 2 w (mkSpace3 (x 0) (x 1) z)) volume 0 Lz :=
    ((pipeD_smooth hw 2).continuousOn.comp hline_cont.continuousOn
      (fun _ _ => open_sub_closed hx)).intervalIntegrable
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hderiv z) hint]
  have hsh : mkSpace3 (x 0) (x 1) Lz = shiftZ Lz (mkSpace3 (x 0) (x 1) 0) := by
    ext i; fin_cases i <;> simp [shiftZ, mkSpace3_0, mkSpace3_1, mkSpace3_2]
  rw [hsh, hw_per, sub_self]

lemma pipeD2_stokes_eq {ν : ℝ} {w S : Space3 → Space3} {π : Space3 → ℝ}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hπ : ContDiffOn ℝ ∞ π closedPipe)
    (heq : ∀ x ∈ PipeOpen, -(ν • lap3R w x) + grad3R π x = S x)
    {x : Space3} (hx : x ∈ PipeOpen) :
    -(ν • lap3R (pipeD 2 w) x) + grad3R (pipeD 2 π) x = pipeD 2 S x := by
  have hwo := hw.mono open_sub_closed
  have hπo := hπ.mono open_sub_closed
  have hlap_comm : lap3R (pipeD 2 w) x = partial3 2 (lap3R w) x := by
    have hl1 : lap3R (pipeD 2 w) x = ∑ i : Fin 3, partial3 i (partial3 i (pipeD 2 w)) x :=
      lap_vector (((pipeD_smooth hw 2).mono open_sub_closed).differentiableOn (by simp))
        (fun i => (partial3_smooth ((pipeD_smooth hw 2).mono open_sub_closed) i).differentiableOn (by simp)) hx
    have hl2 : lap3R w =ᶠ[𝓝 x] fun y => ∑ i : Fin 3, partial3 i (partial3 i w) y := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      exact lap_vector (hwo.differentiableOn (by simp))
        (fun i => (partial3_smooth hwo i).differentiableOn (by simp)) hy
    rw [hl1, partial3_congr_nhds 2 hl2, partial3_finset_sum Finset.univ 2 (fun i _ =>
      ((partial3_smooth (partial3_smooth hwo i) i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev1 : partial3 i (pipeD 2 w) =ᶠ[𝓝 x] partial3 i (partial3 2 w) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      have hev0 : pipeD 2 w =ᶠ[𝓝 y] partial3 2 w := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz using pipeD_eq_partial3 w 2 hz
      exact partial3_congr_nhds i hev0
    have hev2 : partial3 i (partial3 2 w) =ᶠ[𝓝 x] partial3 2 (partial3 i w) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using commute_partial_gen hwo hy i 2
    rw [partial3_congr_nhds i hev1, partial3_congr_nhds i hev2]
    exact commute_partial_gen (partial3_smooth hwo i) hx i 2
  have hgrad_comm : grad3R (pipeD 2 π) x = partial3 2 (grad3R π) x := by
    have hgd : DifferentiableAt ℝ (grad3R π) x := by
      have hsm : ContDiffOn ℝ ∞ (grad3R π) PipeOpen := by
        have he : grad3R π = fun y => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
            (fun j => partial3 j π y) := rfl
        rw [he]
        exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
          (contDiffOn_pi.mpr fun j => partial3_smooth hπo j)
      exact (hsm.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    ext j
    rw [← component_partial hgd 2 j]
    change partial3 j (pipeD 2 π) x = partial3 2 (partial3 j π) x
    have hev : pipeD 2 π =ᶠ[𝓝 x] partial3 2 π := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using pipeD_eq_partial3 π 2 hy
    rw [partial3_congr_nhds j hev]
    exact commute_partial_gen hπo hx j 2
  have hlap_diff : DifferentiableAt ℝ (lap3R w) x := by
    have hev : lap3R w =ᶠ[𝓝 x] fun y => ∑ i : Fin 3, partial3 i (partial3 i w) y := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      exact lap_vector (hwo.differentiableOn (by simp))
        (fun i => (partial3_smooth hwo i).differentiableOn (by simp)) hy
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact DifferentiableAt.fun_sum fun i _ =>
      ((partial3_smooth (partial3_smooth hwo i) i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hgrad_diff : DifferentiableAt ℝ (grad3R π) x := by
    have hsm : ContDiffOn ℝ ∞ (grad3R π) PipeOpen := by
      have he : grad3R π = fun y => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
          (fun j => partial3 j π y) := rfl
      rw [he]
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun j => partial3_smooth hπo j)
    exact (hsm.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hev_eq : (fun y => -(ν • lap3R w y) + grad3R π y) =ᶠ[𝓝 x] S := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using heq y hy
  rw [pipeD_eq_partial3 S 2 hx, hlap_comm, hgrad_comm, ← partial3_congr_nhds 2 hev_eq,
    partial3_neg_smul_add ν 2 hlap_diff hgrad_diff]

/-- Horizontal rotation by angle `θ` around the pipe axis. -/
private def rotPt (θ : ℝ) (x : Space3) : Space3 :=
  mkSpace3 (Real.cos θ * x 0 - Real.sin θ * x 1) (Real.sin θ * x 0 + Real.cos θ * x 1) (x 2)

private lemma rotPt_radSq3 (θ : ℝ) (x : Space3) : radSq3 (rotPt θ x) = radSq3 x := by
  unfold radSq3 rotPt
  rw [mkSpace3_0, mkSpace3_1]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma rotPt_hasDerivAt (x : Space3) :
    HasDerivAt (fun θ => rotPt θ x) (x 0 • basis3 1 - x 1 • basis3 0) 0 := by
  have he : (fun θ => rotPt θ x) = fun θ =>
      (Real.cos θ * x 0 - Real.sin θ * x 1) • basis3 0 +
      (Real.sin θ * x 0 + Real.cos θ * x 1) • basis3 1 +
      x 2 • basis3 2 := by
    ext θ i; fin_cases i <;> simp [rotPt, mkSpace3_0, mkSpace3_1, mkSpace3_2, basis3]
  rw [he]
  have h0 : HasDerivAt (fun θ => Real.cos θ * x 0 - Real.sin θ * x 1) (-x 1) 0 := by
    simpa using ((Real.hasDerivAt_cos 0).mul_const (x 0)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (x 1))
  have h1 : HasDerivAt (fun θ => Real.sin θ * x 0 + Real.cos θ * x 1) (x 0) 0 := by
    simpa using ((Real.hasDerivAt_sin 0).mul_const (x 0)).fun_add ((Real.hasDerivAt_cos 0).mul_const (x 1))
  have hsum := ((h0.smul_const (basis3 0)).fun_add (h1.smul_const (basis3 1))).fun_add
    (hasDerivAt_const 0 (x 2 • basis3 2))
  have hval : (-x 1) • basis3 0 + x 0 • basis3 1 + 0 = x 0 • basis3 1 - x 1 • basis3 0 := by
    simp [sub_eq_add_neg, add_comm]
  rwa [hval] at hsum

lemma rotVec3_wall {w : Space3 → Space3} (hw : ContDiffOn ℝ ∞ w closedPipe)
    (hw_wall : ∀ x, radSq3 x = 1 → w x = 0) {x : Space3} (hx : radSq3 x = 1) :
    rotVec3 w x = 0 := by
  have hmaps : MapsTo (fun θ => rotPt θ x) univ closedPipe := fun θ _ => by
    change radSq3 (rotPt θ x) ≤ 1; rw [rotPt_radSq3, hx]
  have hrot0 : rotPt 0 x = x := by
    ext i; fin_cases i <;> simp [rotPt, mkSpace3_0, mkSpace3_1, mkSpace3_2]
  have hw_fd : HasFDerivWithinAt w (fderivWithin ℝ w closedPipe x) closedPipe (rotPt 0 x) := by
    rw [hrot0]; exact (hw.differentiableOn (by simp) x hx.le).hasFDerivWithinAt
  have hcomp : HasDerivAt (fun θ => w (rotPt θ x)) (angDeriv3 w x) 0 := by
    have h1 := hw_fd.comp_hasDerivWithinAt 0 (rotPt_hasDerivAt x).hasDerivWithinAt hmaps
    rw [hasDerivWithinAt_univ] at h1
    have hval : (fderivWithin ℝ w closedPipe x) (x 0 • basis3 1 - x 1 • basis3 0) = angDeriv3 w x := by
      unfold angDeriv3 pipeD; rw [map_sub, map_smul, map_smul]
    rwa [hval] at h1
  have hzero : (fun θ => w (rotPt θ x)) = fun _ => (0 : Space3) := funext fun θ =>
    hw_wall (rotPt θ x) (by rw [rotPt_radSq3, hx])
  rw [hzero] at hcomp
  have hang0 : angDeriv3 w x = 0 := hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : Space3))
  unfold rotVec3
  rw [hang0, hw_wall x hx]
  ext i; fin_cases i <;> simp [mkSpace3_0, mkSpace3_1, mkSpace3_2]

lemma rotVec3_zero_axial {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hw_per : IsAxialPeriodic Lz w)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    {x : Space3} (hx : x ∈ PipeOpen) :
    ∫ z in Ioo (0 : ℝ) Lz, rotVec3 w (mkSpace3 (x 0) (x 1) z) = 0 := by
  have hwo := hw.mono open_sub_closed
  have hpt (z : ℝ) : rotVec3 w (mkSpace3 (x 0) (x 1) z) =
      x 0 • partial3 1 w (mkSpace3 (x 0) (x 1) z) -
      x 1 • partial3 0 w (mkSpace3 (x 0) (x 1) z) -
      horizJ (w (mkSpace3 (x 0) (x 1) z)) := by
    have hz : mkSpace3 (x 0) (x 1) z ∈ PipeOpen := hx
    unfold rotVec3 angDeriv3
    rw [pipeD_eq_partial3 w 1 hz, pipeD_eq_partial3 w 0 hz, horizJ_apply]
    rfl
  simp_rw [hpt]
  have hi0 : IntegrableOn (fun z => partial3 0 w (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    axial_integrable Lz hx (partial3_smooth hwo 0).continuousOn
  have hi1 : IntegrableOn (fun z => partial3 1 w (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    axial_integrable Lz hx (partial3_smooth hwo 1).continuousOn
  have hiw : IntegrableOn (fun z => w (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    axial_integrable Lz hx hwo.continuousOn
  have hs1 : IntegrableOn (fun z => x 0 • partial3 1 w (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    hi1.smul (x 0)
  have hs0 : IntegrableOn (fun z => x 1 • partial3 0 w (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    hi0.smul (x 1)
  have hs10 : IntegrableOn (fun z => x 0 • partial3 1 w (mkSpace3 (x 0) (x 1) z) -
      x 1 • partial3 0 w (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) := hs1.sub hs0
  have hJ : IntegrableOn (fun z => horizJ (w (mkSpace3 (x 0) (x 1) z))) (Ioo (0 : ℝ) Lz) :=
    horizJ.integrable_comp hiw
  rw [integral_sub hs10 hJ, integral_sub hs1 hs0,
    integral_smul, integral_smul, horizJ.integral_comp_comm hiw,
    smooth_zero_axial_partial3 hL hwo hw_per hw_zero 1 hx,
    smooth_zero_axial_partial3 hL hwo hw_per hw_zero 0 hx,
    hw_zero x hx, smul_zero, smul_zero, map_zero, sub_self, sub_self]

/-- Product-rule formula for `partial3 j (angDeriv3 f) x` on `PipeOpen` for any scalar `f`. -/
private lemma partial3_angDeriv3_scalar {f : Space3 → ℝ} (hf : ContDiffOn ℝ ∞ f closedPipe)
    {x : Space3} (hx : x ∈ PipeOpen) (j : Fin 3) :
    partial3 j (angDeriv3 f) x =
      x 0 * partial3 j (partial3 1 f) x - x 1 * partial3 j (partial3 0 f) x +
      (if j = 0 then partial3 1 f x else if j = 1 then -partial3 0 f x else 0) := by
  have hfo := hf.mono open_sub_closed
  have hev : angDeriv3 f =ᶠ[𝓝 x] fun y => y 0 * partial3 1 f y - y 1 * partial3 0 f y := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
    unfold angDeriv3; rw [pipeD_eq_partial3 f 1 hy, pipeD_eq_partial3 f 0 hy]; rfl
  have hd0 : DifferentiableAt ℝ (partial3 0 f) x :=
    ((partial3_smooth hfo 0).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (partial3 1 f) x :=
    ((partial3_smooth hfo 1).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hx0 : DifferentiableAt ℝ (fun y : Space3 => y 0) x :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).differentiableAt
  have hx1 : DifferentiableAt ℝ (fun y : Space3 => y 1) x :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).differentiableAt
  have hm0 : DifferentiableAt ℝ (fun y : Space3 => y 0 * partial3 1 f y) x := hx0.mul hd1
  have hm1 : DifferentiableAt ℝ (fun y : Space3 => y 1 * partial3 0 f y) x := hx1.mul hd0
  have hp0 : partial3 j (fun y : Space3 => y 0) x = if j = 0 then 1 else 0 := by
    unfold partial3
    change fderiv ℝ (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) x (basis3 j) = _
    rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [basis3]
  have hp1 : partial3 j (fun y : Space3 => y 1) x = if j = 1 then 1 else 0 := by
    unfold partial3
    change fderiv ℝ (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ) x (basis3 j) = _
    rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [basis3]
  rw [partial3_congr_nhds j hev, partial3_sub j hm0 hm1,
    partial3_mul j hx0 hd1, partial3_mul j hx1 hd0, hp0, hp1]
  fin_cases j <;> simp <;> ring

lemma rotVec3_div {w : Space3 → Space3} (hw : ContDiffOn ℝ ∞ w closedPipe)
    (hw_div : ∀ x ∈ PipeOpen, div3R w x = 0) {x : Space3} (hx : x ∈ PipeOpen) :
    div3R (rotVec3 w) x = 0 := by
  have hwo := hw.mono open_sub_closed
  have hcomp (k : Fin 3) : ContDiffOn ℝ ∞ (fun y => w y k) closedPipe :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
  have hcomp_o (k : Fin 3) : ContDiffOn ℝ ∞ (fun y => w y k) PipeOpen := (hcomp k).mono open_sub_closed
  have hang_comp (k : Fin 3) : (fun y => angDeriv3 w y k) =ᶠ[𝓝 x] angDeriv3 (fun y => w y k) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
    unfold angDeriv3
    rw [pipeD_eq_partial3 w 1 hy, pipeD_eq_partial3 w 0 hy,
      pipeD_eq_partial3 (fun z => w z k) 1 hy, pipeD_eq_partial3 (fun z => w z k) 0 hy]
    have hdw := (hwo.contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, component_partial hdw 1 k, component_partial hdw 0 k]
  have hd_term (k : Fin 3) : partial3 k (fun y => rotVec3 w y k) x =
      x 0 * partial3 1 (partial3 k (fun y => w y k)) x -
      x 1 * partial3 0 (partial3 k (fun y => w y k)) x +
      (if k = 0 then partial3 1 (fun y => w y 0) x + partial3 0 (fun y => w y 1) x
       else if k = 1 then -(partial3 0 (fun y => w y 1) x + partial3 1 (fun y => w y 0) x)
       else 0) := by
    have hd_ang (k : Fin 3) : DifferentiableAt ℝ (angDeriv3 (fun z => w z k)) x :=
      (((angDeriv3_smooth (hcomp k)).mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hev : (fun y => rotVec3 w y 0) =ᶠ[𝓝 x] fun y => angDeriv3 (fun z => w z 0) y - (-w y 1) := by
        filter_upwards [hang_comp 0] with y hy
        unfold rotVec3; rw [PiLp.sub_apply, hy, mkSpace3_0]
      have hneg_d : DifferentiableAt ℝ (fun y => -w y 1) x :=
        (((hcomp_o 1).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)).neg
      have hneg : partial3 0 (fun y => -w y 1) x = -partial3 0 (fun y => w y 1) x := by
        unfold partial3; rw [fderiv_fun_neg]; rfl
      rw [partial3_congr_nhds 0 hev, partial3_sub 0 (hd_ang 0) hneg_d, hneg,
        partial3_angDeriv3_scalar (hcomp 0) hx 0,
        commute_partial_gen (hcomp_o 0) hx 0 1, commute_partial_gen (hcomp_o 0) hx 0 0]
      simp; ring
    · have hev : (fun y => rotVec3 w y 1) =ᶠ[𝓝 x] fun y => angDeriv3 (fun z => w z 1) y - w y 0 := by
        filter_upwards [hang_comp 1] with y hy
        unfold rotVec3; rw [PiLp.sub_apply, hy, mkSpace3_1]
      have hd0 : DifferentiableAt ℝ (fun y => w y 0) x :=
        ((hcomp_o 0).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
      rw [partial3_congr_nhds 1 hev, partial3_sub 1 (hd_ang 1) hd0,
        partial3_angDeriv3_scalar (hcomp 1) hx 1,
        commute_partial_gen (hcomp_o 1) hx 1 1, commute_partial_gen (hcomp_o 1) hx 1 0]
      simp; ring
    · have hev : (fun y => rotVec3 w y 2) =ᶠ[𝓝 x] angDeriv3 (fun z => w z 2) := by
        filter_upwards [hang_comp 2] with y hy
        unfold rotVec3; rw [PiLp.sub_apply, hy, mkSpace3_2, sub_zero]
      rw [partial3_congr_nhds 2 hev, partial3_angDeriv3_scalar (hcomp 2) hx 2,
        commute_partial_gen (hcomp_o 2) hx 2 1, commute_partial_gen (hcomp_o 2) hx 2 0]
      simp
  unfold div3R
  rw [Fin.sum_univ_three, hd_term 0, hd_term 1, hd_term 2]
  have hsum_d (j : Fin 3) :
      partial3 j (partial3 0 (fun y => w y 0)) x +
      partial3 j (partial3 1 (fun y => w y 1)) x +
      partial3 j (partial3 2 (fun y => w y 2)) x = 0 := by
    have hd (i : Fin 3) : DifferentiableAt ℝ (partial3 i (fun y => w y i)) x :=
      ((partial3_smooth (hcomp_o i) i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hs : partial3 j (div3R w) x =
        partial3 j (partial3 0 (fun y => w y 0)) x +
        partial3 j (partial3 1 (fun y => w y 1)) x +
        partial3 j (partial3 2 (fun y => w y 2)) x := by
      unfold div3R
      rw [partial3_finset_sum Finset.univ j (fun i _ => hd i), Fin.sum_univ_three]
    have hev0 : div3R w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hw_div y hy
    have hz : partial3 j (div3R w) x = 0 := by rw [partial3_congr_nhds j hev0]; unfold partial3; simp
    linarith
  have h1 := hsum_d 1
  have h0 := hsum_d 0
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  linear_combination x 0 * h1 - x 1 * h0

/-- Commutation `grad3R (angDeriv3 π) x = rotVec3 (grad3R π) x` on `PipeOpen`. -/
lemma grad3R_angDeriv3 {π : Space3 → ℝ} (hπ : ContDiffOn ℝ ∞ π closedPipe)
    {x : Space3} (hx : x ∈ PipeOpen) :
    grad3R (angDeriv3 π) x = rotVec3 (grad3R π) x := by
  have hπo := hπ.mono open_sub_closed
  have hgrad_sm : ContDiffOn ℝ ∞ (grad3R π) PipeOpen := by
    have he : grad3R π = fun y => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
        (fun j => partial3 j π y) := rfl
    rw [he]
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun j => partial3_smooth hπo j)
  have hgd := (hgrad_sm.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  ext j
  change partial3 j (angDeriv3 π) x =
    (x 0 • pipeD 1 (grad3R π) x - x 1 • pipeD 0 (grad3R π) x - mkSpace3 (-(grad3R π x 1)) (grad3R π x 0) 0) j
  rw [partial3_angDeriv3_scalar hπ hx j, pipeD_eq_partial3 (grad3R π) 1 hx, pipeD_eq_partial3 (grad3R π) 0 hx]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    ← component_partial hgd 1 j, ← component_partial hgd 0 j]
  change x 0 * partial3 j (partial3 1 π) x - x 1 * partial3 j (partial3 0 π) x +
      (if j = 0 then partial3 1 π x else if j = 1 then -partial3 0 π x else 0) =
    x 0 * partial3 1 (partial3 j π) x - x 1 * partial3 0 (partial3 j π) x -
      mkSpace3 (-partial3 1 π x) (partial3 0 π x) 0 j
  rw [commute_partial_gen hπo hx j 1, commute_partial_gen hπo hx j 0]
  fin_cases j
  · simp [mkSpace3_0]
  · simp [mkSpace3_1]; ring
  · simp [mkSpace3_2]

/-- Scalar Laplacian commutes with `angDeriv3`: `Δ(L f) = L(Δ f)` on `PipeOpen`. -/
private lemma lapScalar_angDeriv3 {f : Space3 → ℝ} (hf : ContDiffOn ℝ ∞ f closedPipe)
    {x : Space3} (hx : x ∈ PipeOpen) :
    ∑ i : Fin 3, partial3 i (partial3 i (angDeriv3 f)) x =
      x 0 * partial3 1 (fun y => ∑ i : Fin 3, partial3 i (partial3 i f) y) x -
      x 1 * partial3 0 (fun y => ∑ i : Fin 3, partial3 i (partial3 i f) y) x := by
  have hfo := hf.mono open_sub_closed
  have h2 (i : Fin 3) : partial3 i (partial3 i (angDeriv3 f)) x =
      x 0 * partial3 i (partial3 i (partial3 1 f)) x -
      x 1 * partial3 i (partial3 i (partial3 0 f)) x +
      (if i = 0 then 2 * partial3 0 (partial3 1 f) x
       else if i = 1 then -2 * partial3 1 (partial3 0 f) x else 0) := by
    have hev : partial3 i (angDeriv3 f) =ᶠ[𝓝 x] fun y =>
        (y 0 * partial3 i (partial3 1 f) y - y 1 * partial3 i (partial3 0 f) y) +
        (if i = 0 then partial3 1 f y else if i = 1 then -partial3 0 f y else 0) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      exact partial3_angDeriv3_scalar hf hy i
    have hd_i1 : DifferentiableAt ℝ (partial3 i (partial3 1 f)) x :=
      ((partial3_smooth (partial3_smooth hfo 1) i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hd_i0 : DifferentiableAt ℝ (partial3 i (partial3 0 f)) x :=
      ((partial3_smooth (partial3_smooth hfo 0) i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hd_1 : DifferentiableAt ℝ (partial3 1 f) x :=
      ((partial3_smooth hfo 1).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hd_0 : DifferentiableAt ℝ (partial3 0 f) x :=
      ((partial3_smooth hfo 0).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hx0 : DifferentiableAt ℝ (fun y : Space3 => y 0) x :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).differentiableAt
    have hx1 : DifferentiableAt ℝ (fun y : Space3 => y 1) x :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).differentiableAt
    have hm1 : DifferentiableAt ℝ (fun y : Space3 => y 0 * partial3 i (partial3 1 f) y) x := hx0.mul hd_i1
    have hm0 : DifferentiableAt ℝ (fun y : Space3 => y 1 * partial3 i (partial3 0 f) y) x := hx1.mul hd_i0
    have hsub : DifferentiableAt ℝ (fun y : Space3 =>
        y 0 * partial3 i (partial3 1 f) y - y 1 * partial3 i (partial3 0 f) y) x := hm1.sub hm0
    have hp0 : partial3 i (fun y : Space3 => y 0) x = if i = 0 then 1 else 0 := by
      unfold partial3
      change fderiv ℝ (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) x (basis3 i) = _
      rw [ContinuousLinearMap.fderiv]; fin_cases i <;> simp [basis3]
    have hp1 : partial3 i (fun y : Space3 => y 1) x = if i = 1 then 1 else 0 := by
      unfold partial3
      change fderiv ℝ (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ) x (basis3 i) = _
      rw [ContinuousLinearMap.fderiv]; fin_cases i <;> simp [basis3]
    have hd_rem : DifferentiableAt ℝ (fun y => if i = 0 then partial3 1 f y else if i = 1 then -partial3 0 f y else 0) x := by
      fin_cases i
      · exact hd_1
      · exact hd_0.neg
      · exact differentiableAt_const 0
    rw [partial3_congr_nhds i hev, partial3_add i hsub hd_rem, partial3_sub i hm1 hm0,
      partial3_mul i hx0 hd_i1, partial3_mul i hx1 hd_i0, hp0, hp1]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero]; ring
    · simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one]
      have hneg : partial3 1 (fun y => -partial3 0 f y) x = -partial3 1 (partial3 0 f) x := by
        unfold partial3; rw [fderiv_fun_neg]; rfl
      rw [hneg]; ring
    · simp only [Fin.reduceEq, ↓reduceIte, mul_zero]
      have hz0 : partial3 2 (fun _ : Space3 => (0 : ℝ)) x = 0 := by unfold partial3; simp
      rw [hz0]; ring
  have hcomm3 (i k : Fin 3) :
      partial3 i (partial3 i (partial3 k f)) x = partial3 k (partial3 i (partial3 i f)) x := by
    have hev : partial3 i (partial3 k f) =ᶠ[𝓝 x] partial3 k (partial3 i f) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using commute_partial_gen hfo hy i k
    rw [partial3_congr_nhds i hev]
    exact commute_partial_gen (partial3_smooth hfo i) hx i k
  have hsum_d (k : Fin 3) :
      partial3 k (fun y => ∑ i : Fin 3, partial3 i (partial3 i f) y) x =
      ∑ i : Fin 3, partial3 k (partial3 i (partial3 i f)) x :=
    partial3_finset_sum Finset.univ k fun i _ =>
      ((partial3_smooth (partial3_smooth hfo i) i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [hsum_d 1, hsum_d 0, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    h2 0, h2 1, h2 2, hcomm3 0 1, hcomm3 1 1, hcomm3 2 1, hcomm3 0 0, hcomm3 1 0, hcomm3 2 0,
    commute_partial_gen hfo hx 0 1]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- Commutation `lap3R (rotVec3 w) x = rotVec3 (lap3R w) x` on `PipeOpen`. -/
lemma lap3R_rotVec3 {w : Space3 → Space3} (hw : ContDiffOn ℝ ∞ w closedPipe)
    {x : Space3} (hx : x ∈ PipeOpen) :
    lap3R (rotVec3 w) x = rotVec3 (lap3R w) x := by
  have hwo := hw.mono open_sub_closed
  have hcomp (k : Fin 3) : ContDiffOn ℝ ∞ (fun y => w y k) closedPipe :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
  have hcomp_o (k : Fin 3) : ContDiffOn ℝ ∞ (fun y => w y k) PipeOpen := (hcomp k).mono open_sub_closed
  have hlap_sm : ContDiffOn ℝ ∞ (lap3R w) PipeOpen := by
    have he : lap3R w = fun y => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
        (fun k => ∑ i : Fin 3, partial3 i (partial3 i (fun z => w z k)) y) := rfl
    rw [he]
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k => ContDiffOn.sum fun i _ => partial3_smooth (partial3_smooth (hcomp_o k) i) i)
  have hld := (hlap_sm.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hang_comp (k : Fin 3) : (fun y => angDeriv3 w y k) =ᶠ[𝓝 x] angDeriv3 (fun y => w y k) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
    unfold angDeriv3
    rw [pipeD_eq_partial3 w 1 hy, pipeD_eq_partial3 w 0 hy,
      pipeD_eq_partial3 (fun z => w z k) 1 hy, pipeD_eq_partial3 (fun z => w z k) 0 hy]
    have hdw := (hwo.contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, component_partial hdw 1 k, component_partial hdw 0 k]
  have h2_lin {g h : Space3 → ℝ} (hg : ContDiffOn ℝ ∞ g PipeOpen) (hh : ContDiffOn ℝ ∞ h PipeOpen) (i : Fin 3) :
      partial3 i (partial3 i (fun y => g y - h y)) x = partial3 i (partial3 i g) x - partial3 i (partial3 i h) x := by
    have hev : partial3 i (fun y => g y - h y) =ᶠ[𝓝 x] fun y => partial3 i g y - partial3 i h y := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      unfold partial3
      rw [fderiv_fun_sub ((hg.contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp))
        ((hh.contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp))]
      rfl
    rw [partial3_congr_nhds i hev, partial3_sub i
      (((partial3_smooth hg i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp))
      (((partial3_smooth hh i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp))]
  ext k
  change (∑ i : Fin 3, partial3 i (partial3 i (fun y => rotVec3 w y k)) x) =
    (x 0 • pipeD 1 (lap3R w) x - x 1 • pipeD 0 (lap3R w) x - mkSpace3 (-(lap3R w x 1)) (lap3R w x 0) 0) k
  rw [pipeD_eq_partial3 (lap3R w) 1 hx, pipeD_eq_partial3 (lap3R w) 0 hx]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    ← component_partial hld 1 k, ← component_partial hld 0 k]
  let rem : Space3 → ℝ := fun y => if k = 0 then -(w y 1) else if k = 1 then w y 0 else 0
  have hrem_sm : ContDiffOn ℝ ∞ rem PipeOpen := by
    fin_cases k
    · exact (hcomp_o 1).neg
    · exact hcomp_o 0
    · exact contDiffOn_const
  have hev_k : (fun y => rotVec3 w y k) =ᶠ[𝓝 x] fun y => angDeriv3 (fun z => w z k) y - rem y := by
    filter_upwards [hang_comp k] with y hy
    unfold rotVec3 rem; rw [PiLp.sub_apply, hy]
    fin_cases k
    · simp [mkSpace3_0]
    · simp [mkSpace3_1]
    · simp [mkSpace3_2]
  have hsum_split : ∑ i : Fin 3, partial3 i (partial3 i (fun y => rotVec3 w y k)) x =
      (∑ i : Fin 3, partial3 i (partial3 i (angDeriv3 (fun z => w z k))) x) -
      (∑ i : Fin 3, partial3 i (partial3 i rem) x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev_i : partial3 i (fun y => rotVec3 w y k) =ᶠ[𝓝 x]
        partial3 i (fun y => angDeriv3 (fun z => w z k) y - rem y) := by
      filter_upwards [hev_k.eventually_nhds] with y hy
      exact partial3_congr_nhds i hy
    rw [partial3_congr_nhds i hev_i, h2_lin ((angDeriv3_smooth (hcomp k)).mono open_sub_closed) hrem_sm i]
  rw [hsum_split, lapScalar_angDeriv3 (hcomp k) hx]
  have hrem_lap : ∑ i : Fin 3, partial3 i (partial3 i rem) x =
      mkSpace3 (-(lap3R w x 1)) (lap3R w x 0) 0 k := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hrem0 : rem = fun y => -(w y 1) := by funext y; simp [rem]
      rw [hrem0, mkSpace3_0]
      change ∑ i : Fin 3, partial3 i (partial3 i (fun y => -w y 1)) x =
        -(∑ i : Fin 3, partial3 i (partial3 i (fun y => w y 1)) x)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev : partial3 i (fun y => -w y 1) =ᶠ[𝓝 x] fun y => -partial3 i (fun z => w z 1) y :=
        Eventually.of_forall fun y => by unfold partial3; rw [fderiv_fun_neg]; rfl
      rw [partial3_congr_nhds i hev]
      unfold partial3; rw [fderiv_fun_neg]; rfl
    · have hrem1 : rem = fun y => w y 0 := by funext y; simp [rem]
      rw [hrem1, mkSpace3_1]; rfl
    · have hrem2 : rem = fun _ => (0 : ℝ) := by funext y; simp [rem]
      rw [hrem2, mkSpace3_2]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hev : partial3 i (fun _ : Space3 => (0 : ℝ)) = fun _ => (0 : ℝ) := funext fun _ => by unfold partial3; simp
      rw [hev]; unfold partial3; simp
  rw [hrem_lap]
  rfl

lemma rotVec3_stokes_eq {ν : ℝ} {w S : Space3 → Space3} {π : Space3 → ℝ}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hπ : ContDiffOn ℝ ∞ π closedPipe)
    (heq : ∀ x ∈ PipeOpen, -(ν • lap3R w x) + grad3R π x = S x)
    {x : Space3} (hx : x ∈ PipeOpen) :
    -(ν • lap3R (rotVec3 w) x) + grad3R (angDeriv3 π) x = rotVec3 S x := by
  have hwo := hw.mono open_sub_closed
  have hπo := hπ.mono open_sub_closed
  have hlap_diff : DifferentiableAt ℝ (lap3R w) x := by
    have hev : lap3R w =ᶠ[𝓝 x] fun y => ∑ i : Fin 3, partial3 i (partial3 i w) y := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      exact lap_vector (hwo.differentiableOn (by simp))
        (fun i => (partial3_smooth hwo i).differentiableOn (by simp)) hy
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact DifferentiableAt.fun_sum fun i _ =>
      ((partial3_smooth (partial3_smooth hwo i) i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hgrad_diff : DifferentiableAt ℝ (grad3R π) x := by
    have hsm : ContDiffOn ℝ ∞ (grad3R π) PipeOpen := by
      have he : grad3R π = fun y => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
          (fun j => partial3 j π y) := rfl
      rw [he]
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun j => partial3_smooth hπo j)
    exact (hsm.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hev : (fun y => -(ν • lap3R w y) + grad3R π y) =ᶠ[𝓝 x] S := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using heq y hy
  have hpart_eq (i : Fin 3) : pipeD i S x = -(ν • pipeD i (lap3R w) x) + pipeD i (grad3R π) x := by
    rw [pipeD_eq_partial3 S i hx, pipeD_eq_partial3 (lap3R w) i hx, pipeD_eq_partial3 (grad3R π) i hx,
      ← partial3_congr_nhds i hev, partial3_neg_smul_add ν i hlap_diff hgrad_diff]
  rw [lap3R_rotVec3 hw hx, grad3R_angDeriv3 hπ hx]
  have hlin : rotVec3 S x = -(ν • rotVec3 (lap3R w) x) + rotVec3 (grad3R π) x := by
    unfold rotVec3 angDeriv3
    rw [hpart_eq 1, hpart_eq 0, ← horizJ_apply (S x), ← horizJ_apply (lap3R w x),
      ← horizJ_apply (grad3R π x), ← heq x hx, map_add, map_neg, map_smul]
    module
  exact hlin.symm

/-- Axial (`pipeD 2`) and rotational (`rotVec3`, `angDeriv3`) `H²` regularity for stationary
3D pipe Stokes solutions, together with `H¹` bounds on the differentiated forcing. -/
theorem pipe_stokes_dz_and_rot_H2 {Lz ν : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν)
    {w S : Space3 → Space3} {π : Space3 → ℝ}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hπ : ContDiffOn ℝ ∞ π closedPipe) (hS : ContDiffOn ℝ ∞ S closedPipe)
    (hw_per : IsAxialPeriodic Lz w) (hπ_per : IsAxialPeriodic Lz π) (hS_per : IsAxialPeriodic Lz S)
    (hw_wall : ∀ x, radSq3 x = 1 → w x = 0)
    (hw_div : ∀ x ∈ PipeOpen, div3R w x = 0)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    (heq : ∀ x ∈ PipeOpen, -(ν • lap3R w x) + grad3R π x = S x) :
    (ν * normH2Pipe Lz (pipeD 2 w) ≤ stokesKe Lz hL HL * normL2Pipe Lz (pipeD 2 S) ∧
     normL2Pipe Lz (grad3R (pipeD 2 π)) ≤ (1 + 3 * stokesKe Lz hL HL) * normL2Pipe Lz (pipeD 2 S)) ∧
    (ν * normH2Pipe Lz (rotVec3 w) ≤ stokesKe Lz hL HL * normL2Pipe Lz (rotVec3 S) ∧
     normL2Pipe Lz (grad3R (angDeriv3 π)) ≤ (1 + 3 * stokesKe Lz hL HL) * normL2Pipe Lz (rotVec3 S)) ∧
    normL2Pipe Lz (pipeD 2 S) ≤ normH1Pipe Lz S ∧
    normL2Pipe Lz (rotVec3 S) ≤ 4 * normH1Pipe Lz S :=
  ⟨pipe_stokes_H2_general hL HL hν
    (pipeD_smooth hw 2) (pipeD_smooth hπ 2) (pipeD_smooth hS 2)
    (pipeD_periodic hw_per 2) (pipeD_periodic hπ_per 2)
    (fun _ hx => pipeD2_wall hw hw_wall hx)
    (fun _ hx => pipeD2_div hw hw_div hx)
    (fun _ hx => pipeD2_zero_axial hL hw hw_per hx)
    (fun _ hx => pipeD2_stokes_eq hw hπ heq hx),
   pipe_stokes_H2_general hL HL hν
    (rotVec3_smooth hw) (angDeriv3_smooth hπ) (rotVec3_smooth hS)
    (rotVec3_periodic hw_per) (angDeriv3_periodic hπ_per)
    (fun _ hx => rotVec3_wall hw hw_wall hx)
    (fun _ hx => rotVec3_div hw hw_div hx)
    (fun _ hx => rotVec3_zero_axial hL hw hw_per hw_zero hx)
    (fun _ hx => rotVec3_stokes_eq hw hπ heq hx),
   normL2Pipe_pipeD_le_normH1Pipe hL hS hS_per 2,
   normL2Pipe_rotVec3_le_normH1Pipe hL hS hS_per⟩

end PipePoiseuille
