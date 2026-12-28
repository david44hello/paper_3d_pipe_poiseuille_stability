-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighDiskH3
public import PipePoiseuille.Proofs.HighPipeInterp
public import PipePoiseuille.Proofs.HighDiskSup
public import PipePoiseuille.Proofs.HighH3Signals
public import PipePoiseuille.Proofs.DiskMeanSlices
public import PipePoiseuille.Proofs.DiskTimeParts
public import PipePoiseuille.Proofs.DiskGrisvardL4
public import PipePoiseuille.Proofs.StreakWall
public import PipePoiseuille.Proofs.HighAgmonSup
public import PipePoiseuille.Proofs.DiskDivCommute
public import PipePoiseuille.Proofs.DiskSource
public import PipePoiseuille.Proofs.DiskWeighted
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Higher-order `DiskTests` builders for `.rollTime` and `.streakGradient`

Constructs the `DiskTests` witnesses for the time-differentiated roll equation
(`diskLaw .rollTime`) and the gradient-tested streak equation (`diskLaw .streakGradient`),
together with the corresponding `U₀`, `E0h_dt`, and `E0z2` energy bounds.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## Section 1: Constants and General `DiskVector` / Time-Integration Helpers -/

/-- Explicit constant for both higher-order `DiskTests` builders, depending only on `Lz, hL, HL`. -/
def highDiskTestsK (Lz : ℝ) (_hL : 0 < Lz) (_HL : LinearInputs Lz _hL) : ℝ :=
  max 600 (max (6 * Lz ^ (-(1 / 2 : ℝ)))
    (max (6 * Lz ^ (-(1 / 2 : ℝ)) * pipeAgmonNoWallConst Lz)
         (6 * Lz ^ (-(1 / 2 : ℝ)) * pipeL4Const Lz ^ 2)))

lemma highDiskTestsK_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ highDiskTestsK Lz hL HL :=
  le_trans (by norm_num : (1 : ℝ) ≤ 600) (le_max_left _ _)

/-- Monotonicity of `DiskTests` in the forcing bound `F`. -/
lemma DiskTests.mono_F {law : DiskLaw} {K ν c a F F' R E : ℝ}
    (hK : 0 ≤ K) (hFF' : F ≤ F') (h : DiskTests law K ν c a F R E) :
    DiskTests law K ν c a F' R E := by
  obtain ⟨s, t, A, Z, hs, ht, hE, hst⟩ := h
  refine ⟨s, t, A, Z, hs, ht, hE, fun w hw => ?_⟩
  obtain ⟨i, hi, hinit, hj⟩ := hst w hw
  refine ⟨i, hi, hinit, fun j => ?_⟩
  obtain ⟨hlaw, h1, h2, h3, h4, h5⟩ := hj j
  exact ⟨hlaw, h1, h2.trans (mul_le_mul_of_nonneg_left hFF' hK), h3, h4, h5⟩

/-- Almost-everywhere pointwise norm bound from `normLinfPipe`. -/
private lemma ae_norm_le_normLinfPipe {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : MemLp f ∞ (pipeMeasure Lz)) :
    ∀ᵐ x ∂pipeMeasure Lz, ‖f x‖ ≤ normLinfPipe Lz f := by
  have htop : eLpNormEssSup f (pipeMeasure Lz) ≠ ⊤ := by
    have := hf.eLpNorm_lt_top.ne
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable] at this
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := pipeMeasure Lz)] with x hx
  have h1 := ENNReal.toReal_mono htop hx
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
  unfold normLinfPipe normLpPipe
  rwa [eLpNorm_exponent_top hf.aestronglyMeasurable]

/-- Any `ContinuousOn` function on `closedPipe` is in `L∞(pipeMeasure Lz)`. -/
private lemma continuousOn_closedPipe_memLp_top {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : ContinuousOn f closedPipe) :
    MemLp f ∞ (pipeMeasure Lz) := by
  obtain ⟨M, hM⟩ := (compactPipe_isCompact Lz).exists_bound_of_continuousOn
    (hf.mono fun _ hx => hx.1)
  refine memLp_top_of_bound
    ((hf.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))
    (max M 0) ?_
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  exact (hM x (pipeFund_subset_compactPipe Lz hx)).trans (le_max_left M 0)

/-- Any `ContinuousOn` function on `closedPipe` is in `L²(pipeMeasure Lz)`. -/
private lemma continuousOn_closedPipe_memLp_two {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : ContinuousOn f closedPipe) :
    MemLp f 2 (pipeMeasure Lz) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  exact (continuousOn_closedPipe_memLp_top hf).mono_exponent (by simp)

/-- `L∞ × L² → L²` scalar multiplication bound on `pipeMeasure Lz`. -/
private lemma pipe_Linf_L2_smul_le {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → ℝ} {g : Space3 → F}
    (hf : MemLp f ∞ (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    MemLp (fun x => f x • g x) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (fun x => f x • g x) ≤ normLinfPipe Lz f * normL2Pipe Lz g := by
  have hM : 0 ≤ normLinfPipe Lz f := ENNReal.toReal_nonneg
  have hmeas : AEStronglyMeasurable (fun x => f x • g x) (pipeMeasure Lz) :=
    hf.aestronglyMeasurable.smul hg.aestronglyMeasurable
  have hm : MemLp (fun x => f x • g x) 2 (pipeMeasure Lz) := by
    refine (hg.const_smul (normLinfPipe Lz f)).mono hmeas ?_
    filter_upwards [ae_norm_le_normLinfPipe hf] with x hx
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ⟨hm, ?_⟩
  have hle := Lp.norm_le_mul_norm_of_ae_le_mul (f := hm.toLp _) (g := hg.toLp g)
    (c := normLinfPipe Lz f) (by
      filter_upwards [hm.coeFn_toLp, hg.coeFn_toLp, ae_norm_le_normLinfPipe hf] with x h1 h2 hx
      rw [h1, h2, norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [Lp.norm_toLp _ hm, Lp.norm_toLp _ hg] at hle
  exact hle

/-- `L² × L∞ → L²` scalar multiplication bound on `pipeMeasure Lz`. -/
private lemma pipe_L2_Linf_smul_le {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → ℝ} {g : Space3 → F}
    (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g ∞ (pipeMeasure Lz)) :
    MemLp (fun x => f x • g x) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (fun x => f x • g x) ≤ normL2Pipe Lz f * normLinfPipe Lz g := by
  have hM : 0 ≤ normLinfPipe Lz g := ENNReal.toReal_nonneg
  have hmeas : AEStronglyMeasurable (fun x => f x • g x) (pipeMeasure Lz) :=
    hf.aestronglyMeasurable.smul hg.aestronglyMeasurable
  have hm : MemLp (fun x => f x • g x) 2 (pipeMeasure Lz) := by
    refine (hf.const_smul (normLinfPipe Lz g)).mono hmeas ?_
    filter_upwards [ae_norm_le_normLinfPipe hg] with x hx
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hM, mul_comm (‖f x‖)]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))
  refine ⟨hm, ?_⟩
  have hle := Lp.norm_le_mul_norm_of_ae_le_mul (f := hm.toLp _) (g := hf.toLp f)
    (c := normLinfPipe Lz g) (by
      filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, ae_norm_le_normLinfPipe hg] with x h1 h2 hx
      rw [h1, h2, norm_smul, mul_comm (‖f x‖)]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg (f x)))
  rw [Lp.norm_toLp _ hm, Lp.norm_toLp _ hf, mul_comm] at hle
  exact hle

/-- Component coordinate bound in `L∞(pipeMeasure Lz)`. -/
private lemma pipe_coord_memLp_top {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f ∞ (pipeMeasure Lz)) (i : Fin 3) :
    MemLp (fun x => f x i) ∞ (pipeMeasure Lz) ∧
    normLinfPipe Lz (fun x => f x i) ≤ normLinfPipe Lz f := by
  have hm : MemLp (fun x => f x i) ∞ (pipeMeasure Lz) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).comp_memLp' hf
  refine ⟨hm, ENNReal.toReal_mono hf.eLpNorm_lt_top.ne ?_⟩
  exact eLpNorm_mono_ae hm.aestronglyMeasurable (ae_of_all _ fun x => PiLp.norm_apply_le (f x) i)

/-- Component coordinate bound in `L²(pipeMeasure Lz)`. -/
private lemma pipe_coord_memLp_two {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) (i : Fin 3) :
    MemLp (fun x => f x i) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (fun x => f x i) ≤ normL2Pipe Lz f := by
  have hm : MemLp (fun x => f x i) 2 (pipeMeasure Lz) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).comp_memLp' hf
  refine ⟨hm, ENNReal.toReal_mono hf.eLpNorm_lt_top.ne ?_⟩
  exact eLpNorm_mono_ae hm.aestronglyMeasurable (ae_of_all _ fun x => PiLp.norm_apply_le (f x) i)

/-- Component coordinate bound in `L⁴(pipeMeasure Lz)`. -/
private lemma pipe_coord_memLp_four {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 4 (pipeMeasure Lz)) (i : Fin 3) :
    MemLp (fun x => f x i) 4 (pipeMeasure Lz) ∧
    normLpPipe Lz 4 (fun x => f x i) ≤ normLpPipe Lz 4 f := by
  have hm : MemLp (fun x => f x i) 4 (pipeMeasure Lz) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).comp_memLp' hf
  refine ⟨hm, ENNReal.toReal_mono hf.eLpNorm_lt_top.ne ?_⟩
  exact eLpNorm_mono_ae hm.aestronglyMeasurable (ae_of_all _ fun x => PiLp.norm_apply_le (f x) i)

/-- Triangle inequality for `timeL2 T`. -/
private lemma timeL2_add_le {T : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    timeL2 T (fun t => f t + g t) ≤ timeL2 T f + timeL2 T g := by
  have h1 := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add hf hg, Lp.norm_toLp _ (hf.add hg), Lp.norm_toLp _ hf, Lp.norm_toLp _ hg] at h1
  exact h1

/-- Constant-factor scaling for `timeL2 T`. -/
private lemma timeL2_const_mul {T c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
    timeL2 T (fun t => c * f t) = c * timeL2 T f := by
  unfold timeL2 timeLp
  have h1 : (fun t => c * f t) = c • f := rfl
  rw [h1, eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg hc]

/-- Triangle inequality for `normL2Pipe Lz` on two functions. -/
private lemma normL2Pipe_add_le' {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f g : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (fun x => f x + g x) ≤ normL2Pipe Lz f + normL2Pipe Lz g := by
  have h := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add hf hg, Lp.norm_toLp _ (hf.add hg), Lp.norm_toLp _ hf, Lp.norm_toLp _ hg] at h
  exact h

/-- Triangle inequality for `normL2Pipe Lz` on a `Fin 3` sum. -/
private lemma normL2Pipe_sum_fin3_le {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f : Fin 3 → Space3 → F} (hf : ∀ i, MemLp (f i) 2 (pipeMeasure Lz)) :
    MemLp (fun x => ∑ i : Fin 3, f i x) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (fun x => ∑ i : Fin 3, f i x) ≤ ∑ i : Fin 3, normL2Pipe Lz (f i) := by
  have hm : MemLp (fun x => ∑ i : Fin 3, f i x) 2 (pipeMeasure Lz) := by
    have h1 := ((hf 0).add (hf 1)).add (hf 2)
    refine h1.ae_eq (ae_of_all _ fun x => ?_)
    simp [Fin.sum_univ_three]
  refine ⟨hm, ?_⟩
  have htri : ‖(hf 0).toLp (f 0) + (hf 1).toLp (f 1) + (hf 2).toLp (f 2)‖ ≤
      ‖(hf 0).toLp (f 0)‖ + ‖(hf 1).toLp (f 1)‖ + ‖(hf 2).toLp (f 2)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [← MemLp.toLp_add (hf 0) (hf 1), ← MemLp.toLp_add ((hf 0).add (hf 1)) (hf 2),
    Lp.norm_toLp _ (((hf 0).add (hf 1)).add (hf 2)), Lp.norm_toLp _ (hf 0),
    Lp.norm_toLp _ (hf 1), Lp.norm_toLp _ (hf 2)] at htri
  have heq : (fun x => ∑ i : Fin 3, f i x) = fun x => f 0 x + f 1 x + f 2 x := by
    funext x; simp [Fin.sum_univ_three]
  rw [heq, Fin.sum_univ_three]
  exact htri

/-- Triangle inequality for `normL2Disk` on two functions. -/
private lemma normL2Disk_add_le' {F : Type} [NormedAddCommGroup F]
    {f g : Space2 → F} (hf : MemLp f 2 diskMeasure) (hg : MemLp g 2 diskMeasure) :
    normL2Disk (fun y => f y + g y) ≤ normL2Disk f + normL2Disk g := by
  have h := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add hf hg, Lp.norm_toLp _ (hf.add hg), Lp.norm_toLp _ hf, Lp.norm_toLp _ hg] at h
  exact h

/-- Helper: extract `HasWeakDerivDisk` specification for `weakDerivDisk`. -/
private lemma weakDerivDisk_spec {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F] {i : Fin 2} {u v : Space2 → F}
    (h : HasWeakDerivDisk i u v) : HasWeakDerivDisk i u (weakDerivDisk i u) := by
  rw [weakDerivDisk, dite_eq_left ⟨v, h⟩]
  exact (⟨v, h⟩ : ∃ w, HasWeakDerivDisk i u w).choose_spec

/-- Helper: subtraction of weak derivatives on the pipe. -/
private lemma hasWeakDerivPipe_sub {Lz : ℝ} {i : Fin 3} {u v du dv : Space3 → Space3}
    (hu : HasWeakDerivPipe Lz i u du) (hv : HasWeakDerivPipe Lz i v dv) :
    HasWeakDerivPipe Lz i (fun x => u x - v x) (fun x => du x - dv x) := by
  refine ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, fun φ hφ => ?_⟩
  have h1 : Integrable (fun x => partial3 i φ x • u x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz).smul hu.1)
  have h2 : Integrable (fun x => partial3 i φ x • v x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz).smul hv.1)
  have h3 : Integrable (fun x => φ x • du x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ.1.1.continuous Lz).smul hu.2.1)
  have h4 : Integrable (fun x => φ x • dv x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ.1.1.continuous Lz).smul hv.2.1)
  simp only [smul_sub]
  change (∫ x, (partial3 i φ x • u x - partial3 i φ x • v x) ∂pipeMeasure Lz) =
    -(∫ x, (φ x • du x - φ x • dv x) ∂pipeMeasure Lz)
  rw [integral_sub h1 h2, integral_sub h3 h4]
  change (∫ x in PipeFund Lz, partial3 i φ x • u x) - (∫ x in PipeFund Lz, partial3 i φ x • v x) =
    -((∫ x in PipeFund Lz, φ x • du x) - (∫ x in PipeFund Lz, φ x • dv x))
  rw [hu.2.2 φ hφ, hv.2.2 φ hφ]; abel

/-- Radial interior approximation sequence for any point in `ClosedDisk`. -/
private lemma closedDisk_radial_seq (x : Space2) (hx : x ∈ ClosedDisk) :
    Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n : ℝ) + 2)) • x) atTop (𝓝 x) ∧
    ∀ n : ℕ, (1 - (1 : ℝ) / ((n : ℝ) + 2)) • x ∈ Disk := by
  constructor
  · have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    rw [sub_zero] at h1
    simpa using h1.smul_const x
  · intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn]; linarith
    have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    set c : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hc0 : 0 < c := by linarith
    have hc1 : c < 1 := by linarith
    have hcsq : c ^ 2 < 1 := by nlinarith
    have hx' : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
    change (c * x 0) ^ 2 + (c * x 1) ^ 2 < 1
    have hfac : (c * x 0) ^ 2 + (c * x 1) ^ 2 = c ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
    rw [hfac]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `L²(Disk)` norm of a `Space2`-valued function bounded by sum of its two coordinate `L²` norms. -/
private lemma normL2Disk_mkSpace2_le {f g : Space2 → ℝ}
    (hf : MemLp f 2 diskMeasure) (hg : MemLp g 2 diskMeasure) :
    normL2Disk (fun y => mkSpace2 (f y) (g y)) ≤ normL2Disk f + normL2Disk g := by
  have hi_f : Integrable (fun y => ‖f y‖ ^ 2) diskMeasure :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hi_g : Integrable (fun y => ‖g y‖ ^ 2) diskMeasure :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hmeas : AEStronglyMeasurable (fun y => mkSpace2 (f y) (g y)) diskMeasure := by
    have he : (fun y => mkSpace2 (f y) (g y)) = fun y => f y • basis2 0 + g y • basis2 1 := by
      funext y; ext i; fin_cases i <;> simp [mkSpace2, basis2]
    rw [he]
    exact (hf.aestronglyMeasurable.smul aestronglyMeasurable_const).add
      (hg.aestronglyMeasurable.smul aestronglyMeasurable_const)
  have hm : MemLp (fun y => mkSpace2 (f y) (g y)) 2 diskMeasure := by
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine (hi_f.add hi_g).congr (ae_of_all _ fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [mkSpace2]
  have hsq : normL2Disk (fun y => mkSpace2 (f y) (g y)) ^ 2 ≤ (normL2Disk f + normL2Disk g) ^ 2 := by
    rw [normL2Disk_sq_eq_integral hm]
    have heq : (∫ y in Disk, ‖mkSpace2 (f y) (g y)‖ ^ 2) =
        (∫ y in Disk, ‖f y‖ ^ 2) + ∫ y in Disk, ‖g y‖ ^ 2 := by
      change ∫ y, ‖mkSpace2 (f y) (g y)‖ ^ 2 ∂diskMeasure =
        (∫ y, ‖f y‖ ^ 2 ∂diskMeasure) + ∫ y, ‖g y‖ ^ 2 ∂diskMeasure
      rw [← integral_add hi_f hi_g]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [mkSpace2]
    rw [heq, ← normL2Disk_sq_eq_integral hf, ← normL2Disk_sq_eq_integral hg]
    nlinarith [show 0 ≤ normL2Disk f from ENNReal.toReal_nonneg,
      show 0 ≤ normL2Disk g from ENNReal.toReal_nonneg]
  exact le_of_sq_le_sq hsq (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Build a `DiskVector` by restricting a continuous function on `Icc b c ×ˢ ClosedDisk`
to `Ioo b c ×ˢ Disk`. -/
private lemma diskVec_memLp {b c : ℝ} {g : ℝ × Space2 → Space2}
    (hg : ContinuousOn g (Icc b c ×ˢ ClosedDisk)) :
    MemLp ((Ioo b c ×ˢ Disk).indicator g) 2 volume := by
  have hS : MeasurableSet (Ioo b c ×ˢ Disk) := measurableSet_Ioo.prod disk_isOpen.measurableSet
  rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo b c ×ˢ Disk)) :=
    (hg.mono (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)).aestronglyMeasurable hS
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  exact ((hg.norm.pow 2).integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)

private def mkDiskVec {b c : ℝ} {g : ℝ × Space2 → Space2}
    (hg : ContinuousOn g (Icc b c ×ˢ ClosedDisk)) : DiskVector :=
  (diskVec_memLp hg).toLp ((Ioo b c ×ˢ Disk).indicator g)

private lemma mkDiskVec_coeFn {b c : ℝ} {g : ℝ × Space2 → Space2}
    (hg : ContinuousOn g (Icc b c ×ˢ ClosedDisk)) :
    ∀ᵐ p : ℝ × Space2, mkDiskVec hg p = if p.1 ∈ Ioo b c ∧ p.2 ∈ Disk then g p else 0 := by
  filter_upwards [(diskVec_memLp hg).coeFn_toLp] with p hp
  unfold mkDiskVec
  rw [hp]
  by_cases h : p.1 ∈ Ioo b c ∧ p.2 ∈ Disk
  · rw [indicator_of_mem (show p ∈ Ioo b c ×ˢ Disk from h), ite_eq_left h]
  · rw [indicator_of_notMem (show p ∉ Ioo b c ×ˢ Disk from h), ite_eq_right h]

private lemma mkDiskVec_inner {b c : ℝ} {f g : ℝ × Space2 → Space2}
    (hf : ContinuousOn f (Icc b c ×ˢ ClosedDisk))
    (hg : ContinuousOn g (Icc b c ×ˢ ClosedDisk)) :
    inner ℝ (mkDiskVec hf) (mkDiskVec hg) =
      ∫ t in Ioo b c, ∫ y in Disk, inner ℝ (f (t, y)) (g (t, y)) := by
  have hS : MeasurableSet (Ioo b c ×ˢ Disk) := measurableSet_Ioo.prod disk_isOpen.measurableSet
  have hint_prod : Integrable (fun p : ℝ × Space2 => inner ℝ (f p) (g p))
      ((volume.restrict (Ioo b c)).prod (volume.restrict Disk)) := by
    rw [Measure.prod_restrict]
    exact ((hf.inner hg).integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)
  rw [L2.inner_def]
  have hcongr : (∫ p : ℝ × Space2, inner ℝ (mkDiskVec hf p) (mkDiskVec hg p)) =
      ∫ p : ℝ × Space2, (Ioo b c ×ˢ Disk).indicator (fun q => inner ℝ (f q) (g q)) p := by
    refine integral_congr_ae ?_
    filter_upwards [mkDiskVec_coeFn hf, mkDiskVec_coeFn hg] with p hfp hgp
    rw [hfp, hgp]
    by_cases hp : p.1 ∈ Ioo b c ∧ p.2 ∈ Disk
    · rw [ite_eq_left hp, ite_eq_left hp, indicator_of_mem (show p ∈ Ioo b c ×ˢ Disk from hp)]
    · rw [ite_eq_right hp, ite_eq_right hp, inner_zero_left,
        indicator_of_notMem (show p ∉ Ioo b c ×ˢ Disk from hp)]
  rw [hcongr, integral_indicator hS, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod _ hint_prod

private lemma mkDiskVec_norm_sq {b c : ℝ} {f : ℝ × Space2 → Space2}
    (hf : ContinuousOn f (Icc b c ×ˢ ClosedDisk)) :
    ‖mkDiskVec hf‖ ^ 2 = ∫ t in Ioo b c, normL2Disk (fun y => f (t, y)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mkDiskVec_inner hf hf]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hft : ContinuousOn (fun y => f (t, y)) ClosedDisk :=
    hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨Ioo_subset_Icc_self ht, hy⟩
  rw [normL2Disk_sq_eq_integral (disk_memLp_two hft)]
  refine setIntegral_congr_fun disk_isOpen.measurableSet fun y _ => real_inner_self_eq_norm_sq _

private lemma mkDiskVec_norm_le_of_slice {b c T : ℝ} {f : ℝ × Space2 → Space2} {M : ℝ → ℝ}
    (hf : ContinuousOn f (Icc b c ×ˢ ClosedDisk))
    (hb : 0 ≤ b) (hc : c ≤ T)
    (hM : MemLp M 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hle : ∀ t ∈ Ioo b c, normL2Disk (fun y => f (t, y)) ≤ M t) :
    ‖mkDiskVec hf‖ ≤ timeL2 T M := by
  apply le_of_sq_le_sq _ (show 0 ≤ timeL2 T M from ENNReal.toReal_nonneg)
  rw [mkDiskVec_norm_sq hf, timeL2_sq_eq_integral hM]
  have hint_M2 : IntegrableOn (fun t => M t ^ 2) (Ioo 0 T) := by
    have h1 := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mp hM
    exact h1.congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
  have hint_f : IntegrableOn (fun t => normL2Disk (fun y => f (t, y)) ^ 2) (Ioo b c) := by
    have hprod : Integrable (fun p : ℝ × Space2 => ‖f p‖ ^ 2)
        ((volume.restrict (Ioo b c)).prod (volume.restrict Disk)) := by
      rw [Measure.prod_restrict]
      exact ((hf.norm.pow 2).integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)
    refine IntegrableOn.congr_fun hprod.integral_prod_left (fun t ht => ?_) measurableSet_Ioo
    have hft : ContinuousOn (fun y => f (t, y)) ClosedDisk :=
      hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨Ioo_subset_Icc_self ht, hy⟩
    exact (normL2Disk_sq_eq_integral (disk_memLp_two hft)).symm
  calc ∫ t in Ioo b c, normL2Disk (fun y => f (t, y)) ^ 2
      ≤ ∫ t in Ioo b c, M t ^ 2 := by
        refine setIntegral_mono_on hint_f (hint_M2.mono_set (Ioo_subset_Ioo hb hc))
          measurableSet_Ioo fun t ht => ?_
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hle t ht) 2
    _ ≤ ∫ t in Ioo 0 T, M t ^ 2 :=
        setIntegral_mono_set hint_M2 (ae_of_all _ fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioo_subset_Ioo hb hc))

/-- Compactness subsequence extraction for an initial trace bounded in `limsup` as `t → 0+`. -/
private lemma initial_subseq_of_lim_bound {T A : ℝ} {φ : ℝ → ℝ}
    (hT : 0 < T)
    (hφ0 : ∀ t ∈ Ioo 0 T, 0 ≤ φ t)
    (hφ_bdd : BddAbove (φ '' Ioo 0 T))
    (hφ_init : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 (min δ T), φ t ≤ A + ε)
    {b : ℕ → ℝ} (hb_mem : ∀ j, b j ∈ Ioo 0 T) (hb_lim : Tendsto b atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (i : ℝ), StrictMono σ ∧ i ≤ A ^ 2 ∧
      Tendsto (fun j => φ (b (σ j)) ^ 2) atTop (𝓝 i) := by
  obtain ⟨M, hM⟩ := hφ_bdd
  have hmem : ∀ j, φ (b j) ^ 2 ∈ Icc (0 : ℝ) (max M 0 ^ 2) := fun j =>
    ⟨sq_nonneg _, pow_le_pow_left₀ (hφ0 _ (hb_mem j))
      ((hM (mem_image_of_mem _ (hb_mem j))).trans (le_max_left M 0)) 2⟩
  obtain ⟨i, _, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨σ, i, hσ, ?_, hlim⟩
  have hle_eps : ∀ ε > 0, i ≤ (A + ε) ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := hφ_init ε hε
    have hb_sub : Tendsto (b ∘ σ) atTop (𝓝 0) := hb_lim.comp hσ.tendsto_atTop
    have hev : ∀ᶠ j in atTop, φ (b (σ j)) ^ 2 ≤ (A + ε) ^ 2 := by
      have hlt := hb_sub.eventually (gt_mem_nhds (lt_min hδ hT))
      filter_upwards [hlt] with j hj
      exact pow_le_pow_left₀ (hφ0 _ (hb_mem (σ j)))
        (hclose (b (σ j)) ⟨(hb_mem (σ j)).1, hj⟩) 2
    exact le_of_tendsto hlim hev
  by_contra hlt
  push Not at hlt
  have hcont : Continuous (fun ε : ℝ => (A + ε) ^ 2) := by fun_prop
  have h0 : (A + 0) ^ 2 < i := by simpa using hlt
  have hnhds := (hcont.continuousAt (x := 0)).eventually (gt_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  have h1 : (A + r / 2) ^ 2 < i := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  linarith [hle_eps (r / 2) (half_pos hr)]

/-- Left-endpoint convergence of `∫_{b_j}^T g` to `∫_0^T g` for integrable `g` on `Ioo 0 T`. -/
private lemma tendsto_integral_Ioo_left {T : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 T))
    {b : ℕ → ℝ} (hb_mem : ∀ j, b j ∈ Ioo 0 T) (hb_lim : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t in Ioo (b j) T, g t) atTop (𝓝 (∫ t in Ioo 0 T, g t)) := by
  have heq (j : ℕ) : (∫ t in Ioo (b j) T, g t) =
      ∫ t in Ioo 0 T, (Ioo (b j) T).indicator g t := by
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo (hb_mem j).1.le le_rfl)]
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖) ?_ hg.norm ?_ ?_
  · intro j
    exact hg.aestronglyMeasurable.indicator measurableSet_Ioo
  · intro j
    filter_upwards with t
    by_cases ht : t ∈ Ioo (b j) T
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hev : ∀ᶠ j in atTop, g t = (Ioo (b j) T).indicator g t := by
      filter_upwards [hb_lim.eventually (gt_mem_nhds ht.1)] with j hj
      exact (indicator_of_mem (show t ∈ Ioo (b j) T from ⟨hj, ht.2⟩) g).symm
    exact tendsto_const_nhds.congr' hev

/-! ## Section 2: Joint Smoothness and `diskObserve` Helpers -/

private def horizCLM : Space3 →L[ℝ] Space2 :=
  ({ toFun := fun v => mkSpace2 (v 0) (v 1)
     map_add' := fun a b => by ext i; fin_cases i <;> simp [mkSpace2]
     map_smul' := fun r a => by ext i; fin_cases i <;> simp [mkSpace2] } :
    Space3 →ₗ[ℝ] Space2).toContinuousLinearMap

private def axialCLM : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2

/-- Time derivative of a jointly smooth function on `Ioo 0 Tmax ×ˢ ClosedDisk`. -/
private def diskTimeD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Tmax : ℝ) (f : ℝ × Space2 → F) (p : ℝ × Space2) : F :=
  fderivWithin ℝ f (Ioo 0 Tmax ×ˢ ClosedDisk) p (1, 0)

/-- Spatial partial derivative of a jointly smooth function on `Ioo 0 Tmax ×ˢ ClosedDisk`. -/
private def diskSpaceD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Tmax : ℝ) (i : Fin 2) (f : ℝ × Space2 → F) (p : ℝ × Space2) : F :=
  fderivWithin ℝ f (Ioo 0 Tmax ×ˢ ClosedDisk) p (0, basis2 i)

private lemma diskTube_unique (Tmax : ℝ) : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk) :=
  isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique

private lemma diskTimeD_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Tmax : ℝ} {f : ℝ × Space2 → F}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 Tmax ×ˢ ClosedDisk)) :
    ContDiffOn ℝ ∞ (diskTimeD Tmax f) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
  (hf.fderivWithin (diskTube_unique Tmax) (m := ∞) (by simp)).clm_apply contDiffOn_const

private lemma diskSpaceD_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Tmax : ℝ} {f : ℝ × Space2 → F}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 Tmax ×ˢ ClosedDisk)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (diskSpaceD Tmax i f) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
  (hf.fderivWithin (diskTube_unique Tmax) (m := ∞) (by simp)).clm_apply contDiffOn_const

private lemma diskTimeD_hasDerivAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Tmax t : ℝ} {f : ℝ × Space2 → F}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 Tmax ×ˢ ClosedDisk))
    (ht : t ∈ Ioo 0 Tmax) {y : Space2} (hy : y ∈ ClosedDisk) :
    HasDerivAt (fun s => f (s, y)) (diskTimeD Tmax f (t, y)) t := by
  have hd := (hf.differentiableOn (by simp) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt
  have hp : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt
  have hmem : ∀ᶠ s in 𝓝 t, (s, y) ∈ Ioo 0 Tmax ×ˢ ClosedDisk := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ⟨hs, hy⟩
  exact hd.comp_hasDerivAt (f := fun s : ℝ => (s, y)) t hp hmem

private lemma diskSpaceD_eq_partial2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Tmax t : ℝ} {f : ℝ × Space2 → F}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 Tmax ×ˢ ClosedDisk))
    (ht : t ∈ Ioo 0 Tmax) {y : Space2} (hy : y ∈ Disk) (i : Fin 2) :
    diskSpaceD Tmax i f (t, y) = partial2 i (fun z => f (t, z)) y := by
  have hd := (hf.differentiableOn (by simp) (t, y) ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
  have hp := (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id y)
  have hcomp := hd.comp_hasFDerivAt y hp
    ((disk_isOpen.eventually_mem hy).mono fun z hz => ⟨ht, disk_sub_closed hz⟩)
  exact (congrArg (fun L : Space2 →L[ℝ] F => L (basis2 i)) hcomp.fderiv).symm

private lemma diskSpaceD_eq_diskD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Tmax t : ℝ} {f : ℝ × Space2 → F}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 Tmax ×ˢ ClosedDisk))
    (ht : t ∈ Ioo 0 Tmax) {y : Space2} (hy : y ∈ ClosedDisk) (i : Fin 2) :
    diskSpaceD Tmax i f (t, y) = diskD i (fun z => f (t, z)) y := by
  have hd := (hf.differentiableOn (by simp) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt
  have hp := ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id y)).hasFDerivWithinAt
    (s := ClosedDisk)
  have hmap : MapsTo (fun z : Space2 => (t, z)) ClosedDisk (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    fun _ hz => ⟨ht, hz⟩
  have hcomp := hd.comp y hp hmap
  have heq := hcomp.fderivWithin (closedDisk_unique y hy)
  change fderivWithin ℝ f (Ioo 0 Tmax ×ˢ ClosedDisk) (t, y) (0, basis2 i) =
    fderivWithin ℝ (f ∘ Prod.mk t) ClosedDisk y (basis2 i)
  rw [heq]; rfl

private lemma diskTimeD_space_comm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Tmax t : ℝ} {f : ℝ × Space2 → F}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 Tmax ×ˢ ClosedDisk))
    (ht : t ∈ Ioo 0 Tmax) {y : Space2} (hy : y ∈ Disk) (i : Fin 2) :
    diskTimeD Tmax (diskSpaceD Tmax i f) (t, y) = diskSpaceD Tmax i (diskTimeD Tmax f) (t, y) := by
  let S := Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk
  have hp : (t, y) ∈ S := ⟨ht, disk_sub_closed hy⟩
  have htu := diskTube_unique Tmax
  have hint : (t, y) ∈ interior S := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((isOpen_Ioo.prod disk_isOpen).mem_nhds ⟨ht, hy⟩)
      (Set.prod_mono Subset.rfl disk_sub_closed))
  have hsym := (hf (t, y) hp).isSymmSndFDerivWithinAt (by simp) htu (subset_closure hint) hp
  have hdd := ((hf.fderivWithin htu (m := ∞) (by simp)).differentiableOn
    (by simp) (t, y) hp).hasFDerivWithinAt
  have happ (v w : ℝ × Space2) :
      fderivWithin ℝ (fun p => fderivWithin ℝ f S p w) S (t, y) v =
        fderivWithin ℝ (fderivWithin ℝ f S) S (t, y) v w := by
    have hclm := (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp_hasFDerivWithinAt (t, y) hdd
    exact congrArg (fun L : (ℝ × Space2) →L[ℝ] F => L v) (hclm.fderivWithin (htu _ hp))
  change fderivWithin ℝ (fun p => fderivWithin ℝ f S p (0, basis2 i)) S (t, y) (1, 0) =
    fderivWithin ℝ (fun p => fderivWithin ℝ f S p (1, 0)) S (t, y) (0, basis2 i)
  rw [happ (1, 0) (0, basis2 i), happ (0, basis2 i) (1, 0)]
  exact hsym.eq _ _

/-- Closed-tube smooth extension of `advect3R (nonZeroAxialR u) (nonZeroAxialR u)`. -/
private def advNonZeroCl (Lz Tmax : ℝ) (u : RealFlow) : Field :=
  let n_cl : Field := fun p => u p.1 p.2 - axialMeanR Lz (u p.1) p.2
  fun p => ∑ i : Fin 3, (n_cl p i) • alongWithin Tmax (axisDir i) n_cl p

private lemma advNonZeroCl_smooth {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContDiffOn ℝ ∞ (advNonZeroCl Lz Tmax u) (closedTube Tmax) := by
  have hu_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) :=
    hs.2.2.2.2.2.2.1.1
  have hn_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2 - axialMeanR Lz (u p.1) p.2)
      (closedTube Tmax) :=
    hu_cl.sub (mean_closed_smooth hL.le hu_cl)
  exact ContDiffOn.sum fun i _ =>
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hn_cl).smul
      (alongWithin_smooth hn_cl (axisDir i))

private lemma advNonZeroCl_eq {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    {p : ℝ × Space3} (hp : p ∈ Tube Tmax) :
    advect3R (nonZeroAxialR Lz (u p.1)) (nonZeroAxialR Lz (u p.1)) p.2 =
      advNonZeroCl Lz Tmax u p := by
  have hu_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) :=
    hs.2.2.2.2.2.2.1.1
  have hn_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2 - axialMeanR Lz (u p.1) p.2)
      (closedTube Tmax) :=
    hu_cl.sub (mean_closed_smooth hL.le hu_cl)
  unfold advect3R advNonZeroCl
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [alongWithin_eq_along hp]
  exact axis_slice (hn_cl.mono (tube_sub_closedTube Tmax)) hp i

/-- Closed-tube smooth extension of `lap3R u`. -/
private def lapUCl (Tmax : ℝ) (u : RealFlow) : Field :=
  fun p => ∑ i : Fin 3,
    alongWithin Tmax (axisDir i) (alongWithin Tmax (axisDir i) (fun q => u q.1 q.2)) p

private lemma lapUCl_smooth {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContDiffOn ℝ ∞ (lapUCl Tmax u) (closedTube Tmax) :=
  ContDiffOn.sum fun i _ =>
    alongWithin_smooth (alongWithin_smooth hs.2.2.2.2.2.2.1.1 (axisDir i)) (axisDir i)

private lemma lapUCl_eq {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    {p : ℝ × Space3} (hp : p ∈ Tube Tmax) :
    lap3R (u p.1) p.2 = lapUCl Tmax u p := by
  have hu_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) :=
    hs.2.2.2.2.2.2.1.1
  have hu_t : ContDiffOn ℝ ∞ (u p.1) PipeOpen := (hs.2.2.2.2.2.1 p.1 hp.1.1 hp.1.2).1
  rw [lap_vector (hu_t.differentiableOn (by simp))
    (fun i => (partial3_smooth hu_t i).differentiableOn (by simp)) hp.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd1 : ∀ q ∈ Tube Tmax,
      partial3 i (u q.1) q.2 = alongWithin Tmax (axisDir i) (fun r => u r.1 r.2) q :=
    fun q hq => by
      rw [alongWithin_eq_along hq]
      exact axis_slice (hu_cl.mono (tube_sub_closedTube Tmax)) hq i
  have hev : partial3 i (u p.1) =ᶠ[𝓝 p.2]
      fun x => alongWithin Tmax (axisDir i) (fun r => u r.1 r.2) (p.1, x) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hp.2] with x hx using hd1 (p.1, x) ⟨hp.1, hx⟩
  rw [alongWithin_eq_along hp,
    ← axis_slice ((alongWithin_smooth hu_cl (axisDir i)).mono (tube_sub_closedTube Tmax)) hp i]
  exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) (hev.fderiv_eq (𝕜 := ℝ))

private lemma meanWeighted_smooth_tube {Lz ν α Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContDiffOn ℝ ∞ (meanWeighted Lz α u) (closedTube Tmax) := by
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × Space3 => Real.exp (α * p.1)) := by fun_prop
  exact hexp.contDiffOn.smul (mean_closed_smooth hL.le hs.2.2.2.2.2.2.1.1)

private lemma meanRate_smooth_tube {Lz ν α Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContDiffOn ℝ ∞ (meanRate Lz α u) (Tube Tmax) := by
  have hW_cl := meanWeighted_smooth_tube (α := α) hL hs
  have hW_tube := hW_cl.mono (tube_sub_closedTube Tmax)
  have hrate_cl := alongWithin_smooth hW_cl (1, 0)
  refine (hrate_cl.mono (tube_sub_closedTube Tmax)).congr fun p hp => ?_
  rw [alongWithin_eq_along hp]
  unfold meanRate along
  have hd := ((hW_tube.contDiffAt (tube_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2).hasDerivAt
  exact (hd.comp_hasDerivAt p.1 hline).deriv

private lemma meanDiffusion_smooth_tube {Lz ν α Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContDiffOn ℝ ∞ (meanDiffusion Lz α u) (Tube Tmax) := by
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × Space3 => Real.exp (α * p.1)) := by fun_prop
  have hmean := mean_closed_smooth (u := fun s x => lapUCl Tmax u (s, x)) hL.le (lapUCl_smooth hs)
  have hdiff_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 =>
      -(Real.exp (α * p.1) • axialMeanR Lz (fun x => lapUCl Tmax u (p.1, x)) p.2)) (closedTube Tmax) :=
    (hexp.contDiffOn.smul hmean).neg
  refine (hdiff_cl.mono (tube_sub_closedTube Tmax)).congr fun p hp => ?_
  unfold meanDiffusion meanWeighted axialMeanR
  refine congrArg (fun v : Space3 => -(Real.exp (α * p.1) • (Lz⁻¹ • v))) ?_
  refine setIntegral_congr_fun (measurableSet_Ioo (a := (0 : ℝ)) (b := Lz)) fun z _ => ?_
  exact lapUCl_eq hs (p := (p.1, setAxial (p.2, z))) ⟨hp.1, hp.2⟩

private lemma partial2_axialMean_coord {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f PipeOpen) (hper : IsAxialPeriodic Lz f)
    {y : Space2} (hy : y ∈ Disk) (k : Fin 2) (c : Fin 3) :
    partial2 k (fun z => axialMeanR Lz f (embedDisk z) c) y =
      axialMeanR Lz (partial3 k.castSucc f) (embedDisk y) c := by
  have hx : embedDisk y ∈ PipeOpen := hy
  have hd := (mean_derivative Lz hf hx).differentiableAt.hasFDerivAt
  have he := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).hasFDerivAt.comp _ hd).comp
    y embedDisk.hasFDerivAt
  have hf_eq : (fun z => axialMeanR Lz f (embedDisk z) c) =
      (⇑(PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ) ∘ axialMeanR Lz f) ∘ ⇑embedDisk := rfl
  unfold partial2
  rw [hf_eq, he.fderiv]
  simp only [ContinuousLinearMap.comp_apply, embedDisk_basis]
  exact congrArg (fun v : Space3 => v c) (mean_partial hL hf hper hx k.castSucc)

private lemma partial2_const_mul_axialMean_coord {Lz : ℝ} (hL : 0 < Lz) (a : ℝ)
    {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f PipeOpen) (hper : IsAxialPeriodic Lz f)
    {y : Space2} (hy : y ∈ Disk) (k : Fin 2) (c : Fin 3) :
    partial2 k (fun z => a * axialMeanR Lz f (embedDisk z) c) y =
      a * axialMeanR Lz (partial3 k.castSucc f) (embedDisk y) c := by
  have hx : embedDisk y ∈ PipeOpen := hy
  have hd := (mean_derivative Lz hf hx).differentiableAt.hasFDerivAt
  have he := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).hasFDerivAt.comp _ hd).comp
    y embedDisk.hasFDerivAt
  have hmul : HasFDerivAt (fun z => a * axialMeanR Lz f (embedDisk z) c) (a • _) y :=
    he.const_mul a
  unfold partial2
  rw [hmul.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, embedDisk_basis, smul_eq_mul]
  exact congrArg (fun v : Space3 => a * v c) (mean_partial hL hf hper hx k.castSucc)

private lemma meanSource_smooth_tube {Lz ν α Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContDiffOn ℝ ∞ (meanSource Lz α u) (Tube Tmax) := by
  have hW_cl := meanWeighted_smooth_tube (α := α) hL hs
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × Space3 => Real.exp (α * p.1)) := by fun_prop
  let lift_cl : Field := fun p =>
    (2 * (p.2 0 * meanWeighted Lz α u p 0 + p.2 1 * meanWeighted Lz α u p 1)) • basis3 2
  have hlift_cl : ContDiffOn ℝ ∞ lift_cl (closedTube Tmax) := by
    have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => p.2 0) (closedTube Tmax) :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => p.2 1) (closedTube Tmax) :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
    have hw0 : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => meanWeighted Lz α u p 0) (closedTube Tmax) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW_cl
    have hw1 : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => meanWeighted Lz α u p 1) (closedTube Tmax) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW_cl
    exact (contDiffOn_const.mul ((h0.mul hw0).add (h1.mul hw1))).smul contDiffOn_const
  have hmean := mean_closed_smooth (u := fun s x => advNonZeroCl Lz Tmax u (s, x)) hL.le
    (advNonZeroCl_smooth hL hs)
  let src_cl : Field := fun p =>
    lift_cl p - Real.exp (α * p.1) • axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) p.2
  have hsrc_cl : ContDiffOn ℝ ∞ src_cl (closedTube Tmax) :=
    hlift_cl.sub (hexp.contDiffOn.smul hmean)
  refine (hsrc_cl.mono (tube_sub_closedTube Tmax)).congr fun p hp => ?_
  unfold meanSource src_cl lift_cl WfieldR
  refine congrArg₂ (· - ·) ?_ ?_
  · ext i; fin_cases i <;> simp [mkSpace3, basis3]
  · refine congrArg (fun v : Space3 => Real.exp (α * p.1) • v) ?_
    unfold axialMeanR
    refine congrArg (fun v : Space3 => Lz⁻¹ • v) ?_
    refine setIntegral_congr_fun (measurableSet_Ioo (a := (0 : ℝ)) (b := Lz)) fun z _ => ?_
    exact advNonZeroCl_eq hL hs (p := (p.1, setAxial (p.2, z))) ⟨hp.1, hp.2⟩

/-- Joint smoothness of all five `mean*` fields on `Tube Tmax`, needed for `diskObserve`. -/
private lemma meanFields_smooth_tube {Lz ν α Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContDiffOn ℝ ∞ (meanWeighted Lz α u) (Tube Tmax) ∧
    ContDiffOn ℝ ∞ (meanRate Lz α u) (Tube Tmax) ∧
    ContDiffOn ℝ ∞ (meanDiffusion Lz α u) (Tube Tmax) ∧
    ContDiffOn ℝ ∞ (meanSource Lz α u) (Tube Tmax) ∧
    ContDiffOn ℝ ∞ (fun y => -meanAdvection Lz α u y -
      meanWeighted Lz α (fun s => grad3R (P s)) y) (Tube Tmax) := by
  have hW_tube := (meanWeighted_smooth_tube (α := α) hL hs).mono (tube_sub_closedTube Tmax)
  have hrate_tube := meanRate_smooth_tube (α := α) hL hs
  have hdiff_tube := meanDiffusion_smooth_tube (α := α) hL hs
  have hsrc_tube := meanSource_smooth_tube (α := α) hL hs
  have hrem_tube : ContDiffOn ℝ ∞ (fun y => -meanAdvection Lz α u y -
      meanWeighted Lz α (fun s => grad3R (P s)) y) (Tube Tmax) := by
    refine (((hrate_tube.add (hdiff_tube.const_smul ν)).sub (hW_tube.const_smul α)).sub hsrc_tube).congr ?_
    intro p hp
    have hme := mean_equation (α := α) hL hs hp.1 hp.2
    rw [hme]; abel
  exact ⟨hW_tube, hrate_tube, hdiff_tube, hsrc_tube, hrem_tube⟩

/-- `diskObserve .rollTime` follows from joint smoothness of `F` on `Tube Tmax` plus the
horizontal slice time derivative matching `a`. -/
private lemma diskObserve_rollTime_of_smooth {Tmax : ℝ} {F : Field}
    (hF : ContDiffOn ℝ ∞ F (Tube Tmax)) {p : ℝ × Space2}
    (hp : p.1 ∈ Ioo 0 Tmax ∧ p.2 ∈ Disk) {a : Space2}
    (ha : HasDerivAt (fun s => horizCLM (F (s, embedDisk p.2))) a p.1) :
    diskObserve .rollTime p F a := by
  have hq : (p.1, embedDisk p.2) ∈ Tube Tmax := ⟨hp.1, hp.2⟩
  have hd := ((hF.contDiffAt (tube_open.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => (p.1, embedDisk p.2) + r • ((1 : ℝ), (0 : Space3)))
      ((1 : ℝ), (0 : Space3)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : Space3))).const_add (p.1, embedDisk p.2)
  have hd0 : HasFDerivAt F (fderiv ℝ F (p.1, embedDisk p.2))
      ((p.1, embedDisk p.2) + (0 : ℝ) • ((1 : ℝ), (0 : Space3))) := by
    simpa using hd
  have hobs : HasDerivAt (fun r : ℝ => F ((p.1, embedDisk p.2) + r • ((1 : ℝ), (0 : Space3))))
      (fderiv ℝ F (p.1, embedDisk p.2) (1, 0)) 0 :=
    hd0.comp_hasDerivAt 0 hline
  have hhoriz : HasDerivAt (fun s => horizCLM (F (s, embedDisk p.2)))
      (horizCLM (fderiv ℝ F (p.1, embedDisk p.2) (1, 0))) p.1 := by
    have hline2 : HasDerivAt (fun s : ℝ => (s, embedDisk p.2)) (1, 0) p.1 :=
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 (embedDisk p.2)).hasDerivAt
    exact horizCLM.hasFDerivAt.comp_hasDerivAt p.1 (hd.comp_hasDerivAt p.1 hline2)
  have heq : horizCLM (fderiv ℝ F (p.1, embedDisk p.2) (1, 0)) = a := hhoriz.unique ha
  intro i
  refine ⟨fderiv ℝ F (p.1, embedDisk p.2) (1, 0), hobs, ?_⟩
  have h1 := congrArg (fun v : Space2 => v i) heq
  fin_cases i <;> simpa [diskAxis, horizCLM, mkSpace2] using h1

/-- `diskObserve .streakGradient` follows from joint smoothness of `F` on `Tube Tmax` plus
the axial slice spatial gradient matching `a`. -/
private lemma diskObserve_streakGradient_of_smooth {Tmax : ℝ} {F : Field}
    (hF : ContDiffOn ℝ ∞ F (Tube Tmax)) {p : ℝ × Space2}
    (hp : p.1 ∈ Ioo 0 Tmax ∧ p.2 ∈ Disk) {a : Space2}
    (ha : grad2R (fun y => F (p.1, embedDisk y) 2) p.2 = a) :
    diskObserve .streakGradient p F a := by
  have hq : (p.1, embedDisk p.2) ∈ Tube Tmax := ⟨hp.1, hp.2⟩
  have hd := ((hF.contDiffAt (tube_open.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  intro i
  have hline : HasDerivAt (fun r : ℝ => (p.1, embedDisk p.2) + r • ((0 : ℝ), basis3 i.castSucc))
      ((0 : ℝ), basis3 i.castSucc) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), basis3 i.castSucc)).const_add
      (p.1, embedDisk p.2)
  have hd0 : HasFDerivAt F (fderiv ℝ F (p.1, embedDisk p.2))
      ((p.1, embedDisk p.2) + (0 : ℝ) • ((0 : ℝ), basis3 i.castSucc)) := by
    simpa using hd
  have hobs : HasDerivAt (fun r : ℝ => F ((p.1, embedDisk p.2) + r • ((0 : ℝ), basis3 i.castSucc)))
      (fderiv ℝ F (p.1, embedDisk p.2) (0, basis3 i.castSucc)) 0 :=
    hd0.comp_hasDerivAt 0 hline
  refine ⟨fderiv ℝ F (p.1, embedDisk p.2) (0, basis3 i.castSucc), hobs, ?_⟩
  have hpair := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk embedDisk.hasFDerivAt
  have h2 := axialCLM.hasFDerivAt.comp p.2 (hd.comp p.2 hpair)
  have hpart : partial2 i (fun y => F (p.1, embedDisk y) 2) p.2 =
      fderiv ℝ F (p.1, embedDisk p.2) (0, basis3 i.castSucc) 2 := by
    unfold partial2
    rw [show (fun y => F (p.1, embedDisk y) 2) = ⇑axialCLM ∘ F ∘ (fun y => (p.1, embedDisk y)) from rfl,
      h2.fderiv]
    simp [axialCLM, embedDisk_basis]
  rw [← ha]
  fin_cases i <;> simpa [diskAxis, grad2R, mkSpace2] using hpart.symm

/-! ## Section 3: `.rollTime` `DiskTests` Builder -/

/-- Horizontal slice of `meanDiffusion` equals `-lap2RVec (W s)`. -/
private lemma horiz_meanDiffusion_eq {Lz ν α Tmax s : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hs' : s ∈ Ioo (0 : ℝ) Tmax) {y : Space2} (hy : y ∈ Disk) :
    horizCLM (meanDiffusion Lz α u (s, embedDisk y)) =
      -lap2RVec (fun z => Real.exp (α * s) • zeroModeHoriz Lz (u s) z) y := by
  obtain ⟨hu, hper, _, _, _⟩ := hs.2.2.2.2.2.1 s hs'.1 hs'.2
  unfold meanDiffusion meanWeighted
  rw [map_neg, map_smul]; congr 1
  have hsum : axialMeanR Lz (lap3R (u s)) (embedDisk y) =
      ∑ i : Fin 3, axialMeanR Lz (partial3 i (partial3 i (u s))) (embedDisk y) := by
    have hlap_pt (z : ℝ) : lap3R (u s) (setAxial (embedDisk y, z)) =
        ∑ i : Fin 3, partial3 i (partial3 i (u s)) (setAxial (embedDisk y, z)) :=
      lap_vector (hu.differentiableOn (by simp))
        (fun i => (partial3_smooth hu i).differentiableOn (by simp)) hy
    change Lz⁻¹ • (∫ z in Ioo 0 Lz, lap3R (u s) (setAxial (embedDisk y, z))) = _
    simp_rw [hlap_pt]
    rw [integral_finsetSum _ (fun i _ => axial_integrable Lz hy
      (partial3_smooth (partial3_smooth hu i) i).continuousOn), Finset.smul_sum]; rfl
  have hz2 : axialMeanR Lz (partial3 2 (partial3 2 (u s))) (embedDisk y) = 0 := by
    have h1 := (axial_periodic_derivative hy (partial3_smooth hu 2) (partial3_periodic hper 2)).2
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at h1
    exact (congrArg (fun v : Space3 => Lz⁻¹ • v) h1).trans (smul_zero _)
  have hD (i : Fin 2) (j : Fin 2) :
      partial2 i (partial2 i (fun z => Real.exp (α * s) * zeroModeHoriz Lz (u s) z j)) y =
      Real.exp (α * s) * axialMeanR Lz (partial3 i.castSucc (partial3 i.castSucc (u s))) (embedDisk y) j.castSucc := by
    have hsp (k : Fin 2) (f : Space3 → Space3) (hf : ContDiffOn ℝ ∞ f PipeOpen)
        (hfp : IsAxialPeriodic Lz f) (z : Space2) (hz : z ∈ Disk) :
        partial2 k (fun w => Real.exp (α * s) * axialMeanR Lz f (embedDisk w) j.castSucc) z =
        Real.exp (α * s) * axialMeanR Lz (partial3 k.castSucc f) (embedDisk z) j.castSucc :=
      partial2_const_mul_axialMean_coord hL (Real.exp (α * s)) hf hfp hz k j.castSucc
    have hev : partial2 i (fun z => Real.exp (α * s) * zeroModeHoriz Lz (u s) z j) =ᶠ[𝓝 y]
        fun z => Real.exp (α * s) * axialMeanR Lz (partial3 i.castSucc (u s)) (embedDisk z) j.castSucc := by
      filter_upwards [disk_isOpen.mem_nhds hy] with z hz
      have hfun : (fun w => Real.exp (α * s) * zeroModeHoriz Lz (u s) w j) =
          fun w => Real.exp (α * s) * axialMeanR Lz (u s) (embedDisk w) j.castSucc := by
        funext w; fin_cases j <;> rfl
      rw [hfun]; exact hsp i (u s) hu hper z hz
    exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hev.fderiv_eq).trans
      (hsp i (partial3 i.castSucc (u s)) (partial3_smooth hu _) (partial3_periodic hper _) y hy)
  ext j; fin_cases j <;> (
    rw [hsum, Fin.sum_univ_three, hz2, add_zero]
    simp [horizCLM, lap2RVec, lap2R, mkSpace2, Fin.sum_univ_two, mul_add]
    rw [hD 0, hD 1]; rfl)

/-- Skew-symmetry of 2D advection by a smooth divergence-free zero-BC vector field. -/
private lemma disk_advect_skew {W q : Space2 → Space2}
    (hW : ContDiffOn ℝ ∞ W ClosedDisk) (hW_div : ∀ y ∈ Disk, div2R W y = 0)
    (hW_wall : ∀ y : Space2, radSq2 y = 1 → W y = 0)
    (hq : ContDiffOn ℝ ∞ q ClosedDisk) :
    ∫ y in Disk, inner ℝ (∑ i : Fin 2, W y i • partial2 i q y) (q y) = 0 := by
  let V : Space2 → Space2 := fun y => ((1 / 2 : ℝ) * inner ℝ (q y) (q y)) • W y
  have hV : ContDiffOn ℝ ∞ V ClosedDisk :=
    (contDiffOn_const.mul (hq.inner ℝ hq)).smul hW
  have hdivV : ∀ y ∈ Disk,
      div2R V y = inner ℝ (∑ i : Fin 2, W y i • partial2 i q y) (q y) := by
    intro y hy
    have hnb := disk_isOpen.mem_nhds hy
    have hq_d := ((hq.mono disk_sub_closed).contDiffAt hnb).differentiableAt (by simp)
    have hW_d (i : Fin 2) : DifferentiableAt ℝ (fun z => W z i) y :=
      (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hW.mono disk_sub_closed)).contDiffAt hnb).differentiableAt (by simp)
    have hsq_d : DifferentiableAt ℝ (fun z => (1 / 2 : ℝ) * inner ℝ (q z) (q z)) y :=
      (hq_d.inner ℝ hq_d).const_mul (1 / 2)
    have hsq_p (i : Fin 2) :
        partial2 i (fun z => (1 / 2 : ℝ) * inner ℝ (q z) (q z)) y = inner ℝ (partial2 i q y) (q y) := by
      unfold partial2
      have h1 := congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        ((hq_d.hasFDerivAt.inner ℝ hq_d.hasFDerivAt).const_mul (1 / 2 : ℝ)).fderiv
      simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, smul_eq_mul] at h1
      rw [real_inner_comm (q y)] at h1 ⊢
      linarith
    have hterm (i : Fin 2) : partial2 i (fun z => V z i) y =
        inner ℝ (partial2 i q y) (q y) * W y i +
          ((1 / 2 : ℝ) * inner ℝ (q y) (q y)) * partial2 i (fun z => W z i) y := by
      have he : (fun z => V z i) = fun z => ((1 / 2 : ℝ) * inner ℝ (q z) (q z)) * W z i := by
        funext z; simp [V]
      rw [he]
      have hfd : partial2 i (fun z => ((1 / 2 : ℝ) * inner ℝ (q z) (q z)) * W z i) y =
          ((1 / 2 : ℝ) * inner ℝ (q y) (q y)) * partial2 i (fun z => W z i) y +
          W y i * partial2 i (fun z => (1 / 2 : ℝ) * inner ℝ (q z) (q z)) y := by
        unfold partial2
        rw [fderiv_fun_mul hsq_d (hW_d i)]
        simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hfd, hsq_p i]; ring
    unfold div2R
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hW0 : ∑ i : Fin 2, partial2 i (fun z => W z i) y = 0 := hW_div y hy
    rw [hW0, mul_zero, add_zero, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, mul_comm]
  rw [← setIntegral_congr_fun disk_isOpen.measurableSet hdivV, disk_div_theorem hV]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro θ _
  have hw1 : W (diskPt 1 θ) = 0 := hW_wall _ (by
    change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1
    nlinarith [Real.sin_sq_add_cos_sq θ])
  simp [V, hw1]

/-- Feedback pairing bound for `.rollTime`:
`∫_D ⟨-q·∇m, q⟩ ≤ 2 * normGradL2Disk m * normGradL2Disk q ^ 2` for zero-BC `q`. -/
private lemma disk_rollTime_feedback_slice {m q : Space2 → Space2}
    (hm : ContDiffOn ℝ ∞ m ClosedDisk)
    (hq : ContDiffOn ℝ ∞ q ClosedDisk) (hq_wall : ∀ y : Space2, radSq2 y = 1 → q y = 0)
    (hlam : 1 ≤ lambda1Disk) :
    ∫ y in Disk, inner ℝ (-(∑ i : Fin 2, q y i • partial2 i m y)) (q y) ≤
      2 * normGradL2Disk m * normGradL2Disk q ^ 2 := by
  let dm (i : Fin 2) : Space2 → Space2 := diskD i m
  have hdm_sm (i : Fin 2) : ContDiffOn ℝ ∞ (dm i) ClosedDisk := diskD_contDiffOn hm i
  have hdm_eq (i : Fin 2) {y : Space2} (hy : y ∈ Disk) : dm i y = partial2 i m y :=
    diskD_eq_partial2 hy i
  have hpt : ∀ y ∈ Disk,
      inner ℝ (-(∑ i : Fin 2, q y i • partial2 i m y)) (q y) ≤
        ‖q y‖ ^ 2 * Real.sqrt (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2) := by
    intro y hy
    rw [inner_neg_left]
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    have hsum : ‖∑ i : Fin 2, q y i • partial2 i m y‖ ≤
        ‖q y‖ * Real.sqrt (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2) := by
      rw [Fin.sum_univ_two, ← hdm_eq 0 hy, ← hdm_eq 1 hy]
      have h1 : ‖q y 0 • dm 0 y + q y 1 • dm 1 y‖ ≤ |q y 0| * ‖dm 0 y‖ + |q y 1| * ‖dm 1 y‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
      refine h1.trans (le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
      rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (|q y 0| * ‖dm 1 y‖ - |q y 1| * ‖dm 0 y‖), sq_abs (q y 0), sq_abs (q y 1)]
    calc ‖∑ i : Fin 2, q y i • partial2 i m y‖ * ‖q y‖
        ≤ (‖q y‖ * Real.sqrt (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2)) * ‖q y‖ :=
          mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
      _ = ‖q y‖ ^ 2 * Real.sqrt (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2) := by ring
  have hi_lhs : Integrable (fun y => inner ℝ (-(∑ i : Fin 2, q y i • dm i y)) (q y)) diskMeasure := by
    have hc : ContinuousOn (fun y => -(∑ i : Fin 2, q y i • dm i y)) ClosedDisk :=
      (continuousOn_finsetSum _ fun i _ =>
        ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hq.continuousOn).smul
          (hdm_sm i).continuousOn).neg
    exact continuous_disk_integrable (hc.inner hq.continuousOn)
  have hi_q4 : Integrable (fun y => ‖q y‖ ^ 4) diskMeasure :=
    continuous_disk_integrable (hq.continuousOn.norm.pow 4)
  have hi_dm2 : Integrable (fun y => ‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2) diskMeasure :=
    continuous_disk_integrable (((hdm_sm 0).continuousOn.norm.pow 2).add
      ((hdm_sm 1).continuousOn.norm.pow 2))
  have hi_rhs : Integrable (fun y => ‖q y‖ ^ 2 * Real.sqrt (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2)) diskMeasure :=
    continuous_disk_integrable ((hq.continuousOn.norm.pow 2).mul
      ((((hdm_sm 0).continuousOn.norm.pow 2).add ((hdm_sm 1).continuousOn.norm.pow 2)).sqrt))
  have hmono : (∫ y in Disk, inner ℝ (-(∑ i : Fin 2, q y i • partial2 i m y)) (q y)) ≤
      ∫ y in Disk, ‖q y‖ ^ 2 * Real.sqrt (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2) := by
    have hcongr : (∫ y in Disk, inner ℝ (-(∑ i : Fin 2, q y i • partial2 i m y)) (q y)) =
        ∫ y in Disk, inner ℝ (-(∑ i : Fin 2, q y i • dm i y)) (q y) :=
      setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => by
        simp_rw [← hdm_eq _ hy]
    rw [hcongr]
    refine integral_mono_ae hi_lhs hi_rhs ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    simpa only [← hdm_eq _ hy] using hpt y hy
  have hcs := integral_sqrt_mul_le hi_q4 hi_dm2
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ => by positivity)
  have hcs_lhs : (∫ y in Disk, ‖q y‖ ^ 2 * Real.sqrt (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2)) =
      ∫ y, Real.sqrt (‖q y‖ ^ 4) * Real.sqrt (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2) ∂diskMeasure :=
    integral_congr_ae (ae_of_all _ fun y => by
      dsimp only
      rw [show ‖q y‖ ^ 4 = (‖q y‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)])
  have hdm_grad : ∫ y in Disk, (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2) = normGradL2Disk m ^ 2 := by
    rw [normGradL2Disk_sq_eq_classical hm]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
    rw [Fin.sum_univ_two, hdm_eq 0 hy, hdm_eq 1 hy]
  have hq4 : Real.sqrt (∫ y in Disk, ‖q y‖ ^ 4) ≤ 2 * normGradL2Disk q ^ 2 := by
    have h1 := disk_L4_zero hq hq_wall
    have hpoin := disk_poincare_vec hq hq_wall
    have h2 : normL2Disk q ^ 2 ≤ normGradL2Disk q ^ 2 :=
      (le_mul_of_one_le_left (sq_nonneg _) hlam).trans hpoin
    have h3 : 4 * normL2Disk q ^ 2 * normGradL2Disk q ^ 2 ≤ (2 * normGradL2Disk q ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (normGradL2Disk q)]
    exact (Real.sqrt_le_sqrt (h1.trans h3)).trans_eq (Real.sqrt_sq (by positivity))
  calc (∫ y in Disk, inner ℝ (-(∑ i : Fin 2, q y i • partial2 i m y)) (q y))
      ≤ Real.sqrt (∫ y in Disk, ‖q y‖ ^ 4) * Real.sqrt (∫ y in Disk, (‖dm 0 y‖ ^ 2 + ‖dm 1 y‖ ^ 2)) :=
        hmono.trans (hcs_lhs.le.trans hcs)
    _ = Real.sqrt (∫ y in Disk, ‖q y‖ ^ 4) * normGradL2Disk m := by
        rw [hdm_grad, Real.sqrt_sq (show 0 ≤ normGradL2Disk m from Real.sqrt_nonneg _)]
    _ ≤ (2 * normGradL2Disk q ^ 2) * normGradL2Disk m :=
        mul_le_mul_of_nonneg_right hq4 (Real.sqrt_nonneg _)
    _ = 2 * normGradL2Disk m * normGradL2Disk q ^ 2 := by ring

/-- Differentiating `s ↦ ∫_D ⟨GP(s, y), q(y)⟩ = 0` gives `∫_D ⟨∂_t GP(t, y), q(y)⟩ = 0`. -/
private lemma disk_inner_timeDeriv_eq_zero {Tmax t : ℝ}
    {GP : ℝ × Space2 → Space2} {q : Space2 → Space2}
    (hGP : ContDiffOn ℝ ∞ GP (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hq : ContinuousOn q ClosedDisk)
    (ht : t ∈ Ioo 0 Tmax)
    (hzero : ∀ s ∈ Ioo 0 Tmax, ∫ y in Disk, inner ℝ (GP (s, y)) (q y) = 0) :
    ∫ y in Disk, inner ℝ (diskTimeD Tmax GP (t, y)) (q y) = 0 := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb : Metric.closedBall t ε ⊆ Ioo 0 Tmax :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hsub
  have hGPt : ContDiffOn ℝ ∞ (diskTimeD Tmax GP) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    diskTimeD_smooth hGP
  let F : ℝ → Space2 → ℝ := fun s y => inner ℝ (GP (s, y)) (q y)
  let F' : ℝ → Space2 → ℝ := fun s y => inner ℝ (diskTimeD Tmax GP (s, y)) (q y)
  have hF'_cont : ContinuousOn (fun p : ℝ × Space2 => F' p.1 p.2) (Metric.closedBall t ε ×ˢ ClosedDisk) :=
    ((hGPt.continuousOn.mono (Set.prod_mono hcb Subset.rfl)).inner
      (hq.comp continuousOn_snd fun _ hp => hp.2))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t ε).prod closedDisk_compact).exists_bound_of_continuousOn hF'_cont
  have : IsFiniteMeasure (volume.restrict Disk) := disk_finite
  have hderiv : HasDerivAt (fun s => ∫ y in Disk, F s y) (∫ y in Disk, F' t y) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hε)
      ?_ ?_ ?_ ?_ (integrable_const (max M 0)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      have hsm := hcb (Metric.ball_subset_closedBall hs)
      have hc : ContinuousOn (F s) ClosedDisk :=
        (hGP.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨hsm, hy⟩).inner hq
      exact (hc.mono disk_sub_closed).aestronglyMeasurable disk_isOpen.measurableSet
    · have hc : ContinuousOn (F t) ClosedDisk :=
        (hGP.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩).inner hq
      exact continuous_disk_integrable hc
    · have hc : ContinuousOn (F' t) ClosedDisk :=
        (hGPt.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩).inner hq
      exact (hc.mono disk_sub_closed).aestronglyMeasurable disk_isOpen.measurableSet
    · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy s hs
      exact (hM (s, y) ⟨Metric.ball_subset_closedBall hs, disk_sub_closed hy⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy s hs
      have hsm := hcb (Metric.ball_subset_closedBall hs)
      exact (diskTimeD_hasDerivAt hGP hsm (disk_sub_closed hy)).inner ℝ (hasDerivAt_const s (q y))
        |>.congr_deriv (by simp [F'])
  have hconst : HasDerivAt (fun s => ∫ y in Disk, F s y) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ht).mono fun s hs => hzero s hs)
  exact hderiv.unique hconst

/-- Time derivative of `e^{(α - 2μ) s} advect3R (w s) (w s)` on `Tube Tmax`. -/
private lemma rollTime_fluct_dt_eq {Lz ν μ α Tmax t : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (htm : t ∈ Ioo (0 : ℝ) Tmax) :
    let fh_cl : ℝ × Space2 → Space2 := fun p =>
      -(Real.exp (α * p.1) • horizCLM (axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) (embedDisk p.2)))
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let dtW : ℝ → Space3 → Space3 := fun s x => deriv (fun τ => w τ x) s
    let β := α - 2 * μ
    let dtG : Space3 → Space3 := fun x =>
      (β * Real.exp (β * t)) • advect3R (w t) (w t) x +
      Real.exp (β * t) • advect3R (dtW t) (w t) x +
      Real.exp (β * t) • advect3R (w t) (dtW t) x
    ∀ y ∈ Disk, diskTimeD Tmax fh_cl (t, y) = -zeroModeHoriz Lz dtG y := by
  intro fh_cl w dtW β dtG y hy
  have hu_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) :=
    hs.2.2.2.2.2.2.1.1
  have hw_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hu_cl
  let G : Field := fun p => Real.exp (β * p.1) •
    ∑ i : Fin 3, (w p.1 p.2 i) • alongWithin Tmax (axisDir i) (fun q => w q.1 q.2) p
  have hG_cl : ContDiffOn ℝ ∞ G (closedTube Tmax) := by
    have hexp : ContDiff ℝ ∞ (fun p : ℝ × Space3 => Real.exp (β * p.1)) := by fun_prop
    refine hexp.contDiffOn.smul (ContDiffOn.sum fun i _ => ?_)
    exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_cl).smul
      (alongWithin_smooth hw_cl (axisDir i))
  have hG_eq : ∀ p ∈ Tube Tmax, Real.exp (α * p.1) • advNonZeroCl Lz Tmax u p = G p := by
    intro p hp
    rw [← advNonZeroCl_eq hL hs hp]
    have hnt : ContDiffOn ℝ ∞ (nonZeroAxialR Lz (u p.1)) PipeOpen := by
      have hn := (hu_cl.sub (mean_closed_smooth hL.le hu_cl)).mono (tube_sub_closedTube Tmax)
      exact hn.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hp.1, hx⟩
    unfold advect3R G
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [alongWithin_eq_along hp, ← axis_slice (hw_cl.mono (tube_sub_closedTube Tmax)) hp i]
    have hdw : partial3 i (timeSlice (fun q : ℝ × Space3 => w q.1 q.2) p.1) p.2 =
        Real.exp (μ * p.1) • partial3 i (nonZeroAxialR Lz (u p.1)) p.2 := by
      have hd := (hnt.contDiffAt (pipeOpen_isOpen.mem_nhds hp.2)).differentiableAt (by simp)
      unfold timeSlice partial3 w fluctuation
      erw [fderiv_fun_const_smul hd (Real.exp (μ * p.1))]
      rfl
    have hw_i : w p.1 p.2 i = Real.exp (μ * p.1) * nonZeroAxialR Lz (u p.1) p.2 i := rfl
    rw [hdw, hw_i, smul_smul, smul_smul, smul_smul]
    congr 1
    have h1 : Real.exp (β * p.1) * Real.exp (μ * p.1) * Real.exp (μ * p.1) = Real.exp (α * p.1) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold β; ring
    calc Real.exp (α * p.1) * nonZeroAxialR Lz (u p.1) p.2 i
        = (Real.exp (β * p.1) * Real.exp (μ * p.1) * Real.exp (μ * p.1)) * nonZeroAxialR Lz (u p.1) p.2 i := by
          rw [h1]
      _ = Real.exp (β * p.1) * (Real.exp (μ * p.1) * nonZeroAxialR Lz (u p.1) p.2 i) * Real.exp (μ * p.1) := by
          ring
  have hdtG_eq : ∀ x ∈ PipeOpen, HasDerivAt (fun s => G (s, x)) (dtG x) t := by
    intro x hx
    have hp : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
    have hw_at (s : ℝ) (hs' : s ∈ Ioo 0 Tmax) : ContDiffAt ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (s, x) :=
      (hw_cl.mono (tube_sub_closedTube Tmax)).contDiffAt (tube_open.mem_nhds ⟨hs', hx⟩)
    have hdtW_val (z : Space3) (hz : z ∈ PipeOpen) :
        alongWithin Tmax (1, 0) (fun q => w q.1 q.2) (t, z) = dtW t z := by
      have htz : (t, z) ∈ Tube Tmax := ⟨htm, hz⟩
      rw [alongWithin_eq_along htz]
      unfold along dtW
      have hd := ((hw_cl.mono (tube_sub_closedTube Tmax)).contDiffAt
        (tube_open.mem_nhds htz)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp_hasDerivAt t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z).hasDerivAt).deriv.symm
    have hterm_d (i : Fin 3) : HasDerivAt
        (fun s => (w s x i) • alongWithin Tmax (axisDir i) (fun q => w q.1 q.2) (s, x))
        ((dtW t x i) • partial3 i (w t) x + (w t x i) • partial3 i (dtW t) x) t := by
      have hd_w : HasDerivAt (fun s => w s x) (dtW t x) t := by
        have hd := ((hw_at t htm).differentiableAt (by simp)).hasFDerivAt
        have h1 := hd.comp_hasDerivAt t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt
        exact h1.congr_deriv h1.deriv.symm
      have hd_wi : HasDerivAt (fun s => w s x i) (dtW t x i) t :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd_w
      have hd_dw : HasDerivAt (fun s => alongWithin Tmax (axisDir i) (fun q => w q.1 q.2) (s, x))
          (partial3 i (dtW t) x) t := by
        have hdw_sm := (alongWithin_smooth hw_cl (axisDir i)).mono (tube_sub_closedTube Tmax)
        have hd1 := ((hdw_sm.contDiffAt (tube_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
        have hline := hd1.comp_hasDerivAt t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt
        refine hline.congr_deriv ?_
        have hc := hw_at t htm
        have hdd := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
        have happ (v1 v2 : ℝ × Space3) :
            fderiv ℝ (fun q => fderiv ℝ (fun r : ℝ × Space3 => w r.1 r.2) q v2) (t, x) v1 =
              fderiv ℝ (fderiv ℝ (fun r : ℝ × Space3 => w r.1 r.2)) (t, x) v1 v2 := by
          have hclm := (ContinuousLinearMap.apply ℝ Space3 v2).hasFDerivAt.comp (t, x) hdd.hasFDerivAt
          exact congrArg (fun L : (ℝ × Space3) →L[ℝ] Space3 => L v1) hclm.fderiv
        have hev1 : alongWithin Tmax (axisDir i) (fun q => w q.1 q.2) =ᶠ[𝓝 (t, x)]
            fun q => fderiv ℝ (fun r : ℝ × Space3 => w r.1 r.2) q (axisDir i) := by
          filter_upwards [tube_open.mem_nhds hp] with q hq
          rw [alongWithin_eq_along hq]; rfl
        have hL1 : fderiv ℝ (alongWithin Tmax (axisDir i) (fun q => w q.1 q.2)) (t, x) (1, 0) =
            fderiv ℝ (fderiv ℝ (fun r : ℝ × Space3 => w r.1 r.2)) (t, x) (1, 0) (axisDir i) := by
          rw [hev1.fderiv_eq]; exact happ (1, 0) (axisDir i)
        have hev2 : (fun z => dtW t z) =ᶠ[𝓝 x]
            fun z => fderiv ℝ (fun r : ℝ × Space3 => w r.1 r.2) (t, z) (1, 0) := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx] with z hz
          have htz : (t, z) ∈ Tube Tmax := ⟨htm, hz⟩
          rw [← hdtW_val z hz, alongWithin_eq_along htz]; rfl
        have hL2 : partial3 i (dtW t) x =
            fderiv ℝ (fderiv ℝ (fun r : ℝ × Space3 => w r.1 r.2)) (t, x) (axisDir i) (1, 0) := by
          unfold partial3
          rw [hev2.fderiv_eq]
          have hcomp := ((ContinuousLinearMap.apply ℝ Space3 (1, 0)).hasFDerivAt.comp (t, x)
            hdd.hasFDerivAt).comp x ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
          erw [hcomp.fderiv]; rfl
        change fderiv ℝ (alongWithin Tmax (axisDir i) (fun q => w q.1 q.2)) (t, x) (1, 0) = partial3 i (dtW t) x
        rw [hL1, hL2, (hc.isSymmSndFDerivAt (by simp)).eq (1, 0) (axisDir i)]
      have hval : alongWithin Tmax (axisDir i) (fun q => w q.1 q.2) (t, x) = partial3 i (w t) x := by
        rw [alongWithin_eq_along hp]
        exact (axis_slice (hw_cl.mono (tube_sub_closedTube Tmax)) hp i).symm
      refine (hd_wi.smul hd_dw).congr_deriv ?_
      rw [hval, add_comm]
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm_d i
    have hexp_d : HasDerivAt (fun s => Real.exp (β * s)) (β * Real.exp (β * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul β).exp
    have hval_sum : (∑ i : Fin 3, (w t x i) • alongWithin Tmax (axisDir i) (fun q => w q.1 q.2) (t, x)) =
        advect3R (w t) (w t) x := by
      unfold advect3R
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [alongWithin_eq_along hp, ← axis_slice (hw_cl.mono (tube_sub_closedTube Tmax)) hp i]; rfl
    refine (hexp_d.smul hsum_d).congr_deriv ?_
    dsimp only [dtG]
    rw [hval_sum, Finset.sum_add_distrib, smul_add]
    unfold advect3R; abel
  have hfh_sm : ContDiffOn ℝ ∞ fh_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := by
    have hexp : ContDiff ℝ ∞ (fun p : ℝ × Space2 => Real.exp (α * p.1)) := by fun_prop
    have hemb : ContDiff ℝ ∞ (fun p : ℝ × Space2 => (p.1, embedDisk p.2)) :=
      contDiff_fst.prodMk (embedDisk.contDiff.comp contDiff_snd)
    have hmap : MapsTo (fun p : ℝ × Space2 => (p.1, embedDisk p.2))
        (Ioo 0 Tmax ×ˢ ClosedDisk) (closedTube Tmax) := fun _ hp => ⟨hp.1, hp.2⟩
    have hmean := mean_closed_smooth (u := fun s x => advNonZeroCl Lz Tmax u (s, x)) hL.le
      (advNonZeroCl_smooth hL hs)
    exact (hexp.contDiffOn.smul (horizCLM.contDiff.comp_contDiffOn (hmean.comp hemb.contDiffOn hmap))).neg
  have h1 := diskTimeD_hasDerivAt hfh_sm htm (disk_sub_closed hy)
  have hG_o : JointSmooth Tmax (fun s x => G (s, x)) := hG_cl.mono (tube_sub_closedTube Tmax)
  have hmean_d := (mean_time_vector (Lz := Lz) (u := fun s x => G (s, x)) hG_o htm hy).2
  have hmean_d' : HasDerivAt (fun s => axialMeanR Lz (fun x => G (s, x)) (embedDisk y))
      (axialMeanR Lz dtG (embedDisk y)) t := by
    refine hmean_d.congr_deriv ?_
    unfold axialMeanR; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
    exact (hdtG_eq (mkSpace3 (y 0) (y 1) z) hy).deriv
  have h2 : HasDerivAt (fun s => fh_cl (s, y)) (-zeroModeHoriz Lz dtG y) t := by
    have h3 := (horizCLM.hasFDerivAt.comp_hasDerivAt t hmean_d').neg
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs'
    dsimp only [fh_cl, Function.comp_apply, Pi.neg_apply]
    rw [← map_smul, ← map_neg, ← map_neg]
    refine congrArg (fun v : Space3 => horizCLM (-v)) ?_
    unfold axialMeanR
    rw [smul_comm (Real.exp (α * s)) Lz⁻¹]
    refine congrArg (fun v : Space3 => Lz⁻¹ • v) ?_
    rw [← integral_smul]
    refine setIntegral_congr_fun (measurableSet_Ioo (a := (0 : ℝ)) (b := Lz)) fun z _ => ?_
    exact hG_eq (s, setAxial (embedDisk y, z)) ⟨hs', hy⟩
  exact h1.unique h2

/-- Slicewise `L²(Disk)` bound on `∂_t (e^{αt} zeroModeHoriz (advect3R n n))` in terms of
`w = fluctuation Lz μ t (u t)` and `dtW = ∂_t w`. -/
private lemma rollTime_source_fluct_slice {Lz ν μ α Tmax T t : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hμ : 0 < μ) (hα : 0 ≤ α) (hαμ : α ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) (ht : t ∈ Ioo (0 : ℝ) T)
    (hdtW_bdd : BddAbove ((fun s => normL2Pipe Lz (fun x => deriv (fun τ => fluctuation Lz μ τ (u τ) x) s)) '' Ioo 0 T))
    (hfl_inf : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤
      sSup ((fun s => normLinfPipe Lz (fluctuation Lz μ s (u s))) '' Ioo 0 T)) :
    let fh_cl : ℝ × Space2 → Space2 := fun p =>
      -(Real.exp (α * p.1) • horizCLM (axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) (embedDisk p.2)))
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let dtW : ℝ → Space3 → Space3 := fun s x => deriv (fun τ => w τ x) s
    let v_LinfLinf := sSup ((fun s => normLinfPipe Lz (w s)) '' Ioo 0 T)
    let dtv_LinfL2 := sSup ((fun s => normL2Pipe Lz (dtW s)) '' Ioo 0 T)
    normL2Disk (fun y => diskTimeD Tmax fh_cl (t, y)) ≤
      6 * Lz ^ (-(1 / 2 : ℝ)) * μ * v_LinfLinf * normGradL2Pipe Lz (w t) +
      3 * Lz ^ (-(1 / 2 : ℝ)) * pipeAgmonNoWallConst Lz * dtv_LinfL2 *
        geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s)) t +
      3 * Lz ^ (-(1 / 2 : ℝ)) * v_LinfLinf * normGradL2Pipe Lz (dtW t) := by
  intro fh_cl w dtW v_LinfLinf dtv_LinfL2
  have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  have hu_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) :=
    hs.2.2.2.2.2.2.1.1
  have hw_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hu_cl
  have hWdt_cl : ContDiffOn ℝ ∞ (alongWithin Tmax (1, 0) (fun p => w p.1 p.2)) (closedTube Tmax) :=
    alongWithin_smooth hw_cl (1, 0)
  let β := α - 2 * μ
  have hβ_abs : |β| ≤ 2 * μ := by rw [abs_le]; constructor <;> linarith
  have hβ_exp : Real.exp (β * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le)
  let dtG : Space3 → Space3 := fun x =>
    (β * Real.exp (β * t)) • advect3R (w t) (w t) x +
    Real.exp (β * t) • advect3R (dtW t) (w t) x +
    Real.exp (β * t) • advect3R (w t) (dtW t) x
  have hfh_eq := rollTime_fluct_dt_eq (μ := μ) (α := α) hL hs htm
  have hwt_cl : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_cl.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have hwt_per : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
    unfold w fluctuation nonZeroAxialR
    rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
  have hdtW_cl : ContDiffOn ℝ ∞ (fun x => alongWithin Tmax (1, 0) (fun p => w p.1 p.2) (t, x)) closedPipe :=
    hWdt_cl.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have hdtW_ae : dtW t =ᵐ[pipeMeasure Lz]
      fun x => alongWithin Tmax (1, 0) (fun p => w p.1 p.2) (t, x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx.1⟩
    rw [alongWithin_eq_along htx]
    unfold along dtW
    have hd := ((hw_cl.mono (tube_sub_closedTube Tmax)).contDiffAt
      (tube_open.mem_nhds htx)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt).deriv
  have hdtW_m2 : MemLp (dtW t) 2 (pipeMeasure Lz) :=
    (continuousOn_closedPipe_memLp_two hdtW_cl.continuousOn).ae_eq hdtW_ae.symm
  have hwt_inf : MemLp (w t) ∞ (pipeMeasure Lz) :=
    continuousOn_closedPipe_memLp_top hwt_cl.continuousOn
  have hdtW_per : ∀ x ∈ PipeOpen, dtW t (shiftZ Lz x) = dtW t x := fun x _ => by
    have hev : (fun s => w s (shiftZ Lz x)) =ᶠ[𝓝 t] fun s => w s x := by
      filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs'
      unfold w fluctuation nonZeroAxialR
      rw [(hs.2.2.2.2.2.1 s hs'.1 hs'.2).2.1 x]; rfl
    exact hev.deriv_eq
  have hdtW_grad_m2 (i : Fin 3) :
      MemLp (partial3 i (dtW t)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 i (dtW t)) ≤ normGradL2Pipe Lz (dtW t) := by
    have hcl_i : ContDiffOn ℝ ∞ (fun x => alongWithin Tmax (axisDir i)
        (alongWithin Tmax (1, 0) (fun p => w p.1 p.2)) (t, x)) closedPipe :=
      (alongWithin_smooth hWdt_cl (axisDir i)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hx => ⟨htm, hx⟩
    have hi_eq : ∀ x ∈ PipeOpen,
        partial3 i (fun y => alongWithin Tmax (1, 0) (fun p => w p.1 p.2) (t, y)) x =
        alongWithin Tmax (axisDir i) (alongWithin Tmax (1, 0) (fun p => w p.1 p.2)) (t, x) :=
      fun x hx => by
        have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
        rw [alongWithin_eq_along htx]
        exact axis_slice (hWdt_cl.mono (tube_sub_closedTube Tmax)) htx i
    have hper_cl : ∀ x ∈ PipeOpen,
        alongWithin Tmax (1, 0) (fun p => w p.1 p.2) (t, shiftZ Lz x) =
        alongWithin Tmax (1, 0) (fun p => w p.1 p.2) (t, x) := by
      intro x hx
      have h1 (y : Space3) (hy : y ∈ PipeOpen) :
          alongWithin Tmax (1, 0) (fun p => w p.1 p.2) (t, y) = dtW t y := by
        have hty : (t, y) ∈ Tube Tmax := ⟨htm, hy⟩
        rw [alongWithin_eq_along hty]
        unfold along dtW
        have hd := ((hw_cl.mono (tube_sub_closedTube Tmax)).contDiffAt
          (tube_open.mem_nhds hty)).differentiableAt (by simp)
        exact (hd.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt).deriv.symm
      rw [h1 _ hx, h1 _ (show shiftZ Lz x ∈ PipeOpen from hx), hdtW_per x hx]
    have hwk := real_vector_classical hL hdtW_cl.continuousOn
      ((hdtW_cl.mono open_sub_closed).differentiableOn (by simp)) hcl_i.continuousOn hi_eq hper_cl
    have hwk2 : weakDerivPipe Lz i (dtW t) =ᵐ[pipeMeasure Lz]
        fun x => alongWithin Tmax (axisDir i) (alongWithin Tmax (1, 0) (fun p => w p.1 p.2)) (t, x) :=
      real_weakDerivPipe_eq_ae hL (weak_congr hwk hdtW_ae.symm EventuallyEq.rfl)
    have hp_ae : partial3 i (dtW t) =ᵐ[pipeMeasure Lz]
        fun x => alongWithin Tmax (axisDir i) (alongWithin Tmax (1, 0) (fun p => w p.1 p.2)) (t, x) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hev : dtW t =ᶠ[𝓝 x] fun y => alongWithin Tmax (1, 0) (fun p => w p.1 p.2) (t, y) := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
        have hty : (t, y) ∈ Tube Tmax := ⟨htm, hy⟩
        rw [alongWithin_eq_along hty]
        unfold along dtW
        have hd := ((hw_cl.mono (tube_sub_closedTube Tmax)).contDiffAt
          (tube_open.mem_nhds hty)).differentiableAt (by simp)
        exact (hd.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt).deriv
      rw [← hi_eq x hx.1]
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) (hev.fderiv_eq (𝕜 := ℝ))
    have hm : MemLp (partial3 i (dtW t)) 2 (pipeMeasure Lz) :=
      (continuousOn_closedPipe_memLp_two hcl_i.continuousOn).ae_eq hp_ae.symm
    refine ⟨hm, ?_⟩
    rw [normL2Pipe_congr_ae (hp_ae.trans hwk2.symm)]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun k => normL2Pipe Lz (weakDerivPipe Lz k (dtW t)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hwt_grad_m2 (i : Fin 3) :
      MemLp (partial3 i (w t)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 i (w t)) ≤ normGradL2Pipe Lz (w t) := by
    have hcl_i : ContDiffOn ℝ ∞ (fun x => alongWithin Tmax (axisDir i) (fun p => w p.1 p.2) (t, x)) closedPipe :=
      (alongWithin_smooth hw_cl (axisDir i)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hx => ⟨htm, hx⟩
    have hi_eq : ∀ x ∈ PipeOpen,
        partial3 i (w t) x = alongWithin Tmax (axisDir i) (fun p => w p.1 p.2) (t, x) :=
      fun x hx => by
        have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
        rw [alongWithin_eq_along htx]
        exact axis_slice (hw_cl.mono (tube_sub_closedTube Tmax)) htx i
    have hwk := real_weakDerivPipe_eq_ae hL
      (real_vector_classical hL hwt_cl.continuousOn ((hwt_cl.mono open_sub_closed).differentiableOn (by simp))
        hcl_i.continuousOn hi_eq hwt_per)
    have hp_ae : partial3 i (w t) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i (w t) := by
      filter_upwards [hwk, ae_restrict_mem (fund_measurable Lz)] with x hx hxm
      rw [hx, hi_eq x hxm.1]
    have hm : MemLp (partial3 i (w t)) 2 (pipeMeasure Lz) :=
      (continuousOn_closedPipe_memLp_two hcl_i.continuousOn).ae_eq
        (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hi_eq x hx.1).symm)
    refine ⟨hm, ?_⟩
    rw [normL2Pipe_congr_ae hp_ae]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun k => normL2Pipe Lz (weakDerivPipe Lz k (w t)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have ht1_i (i : Fin 3) := pipe_Linf_L2_smul_le (pipe_coord_memLp_top hwt_inf i).1 (hwt_grad_m2 i).1
  obtain ⟨ht1_m, ht1_s⟩ := normL2Pipe_sum_fin3_le (fun i => (ht1_i i).1)
  have ht1_bd : normL2Pipe Lz (advect3R (w t) (w t)) ≤ 3 * v_LinfLinf * normGradL2Pipe Lz (w t) := by
    have h1 : ∀ i : Fin 3, normL2Pipe Lz (fun x => w t x i • partial3 i (w t) x) ≤
        v_LinfLinf * normGradL2Pipe Lz (w t) := fun i =>
      (ht1_i i).2.trans (mul_le_mul ((pipe_coord_memLp_top hwt_inf i).2.trans hfl_inf)
        (hwt_grad_m2 i).2 ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hfl_inf))
    calc normL2Pipe Lz (advect3R (w t) (w t))
        ≤ ∑ i : Fin 3, normL2Pipe Lz (fun x => w t x i • partial3 i (w t) x) := ht1_s
      _ ≤ ∑ _i : Fin 3, (v_LinfLinf * normGradL2Pipe Lz (w t)) := Finset.sum_le_sum fun i _ => h1 i
      _ = 3 * v_LinfLinf * normGradL2Pipe Lz (w t) := by simp; ring
  have ht2_i (i : Fin 3) := pipe_L2_Linf_smul_le (pipe_coord_memLp_two hdtW_m2 i).1
    (pipe_partial_Linf_le hL hwt_cl hwt_per i).1
  obtain ⟨ht2_m, ht2_s⟩ := normL2Pipe_sum_fin3_le (fun i => (ht2_i i).1)
  have hdtW_le : normL2Pipe Lz (dtW t) ≤ dtv_LinfL2 :=
    le_csSup hdtW_bdd (mem_image_of_mem _ ht)
  have hgeom_eq : normH2Pipe Lz (w t) ^ (1 / 2 : ℝ) * normH3Pipe Lz (w t) ^ (1 / 2 : ℝ) =
      geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s)) t := by
    unfold geomTime
    rw [Real.sqrt_mul (show 0 ≤ normH2Pipe Lz (w t) from Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have ht2_bd : normL2Pipe Lz (advect3R (dtW t) (w t)) ≤
      3 * pipeAgmonNoWallConst Lz * dtv_LinfL2 *
        geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s)) t := by
    have h1 : ∀ i : Fin 3, normL2Pipe Lz (fun x => dtW t x i • partial3 i (w t) x) ≤
        pipeAgmonNoWallConst Lz * dtv_LinfL2 *
          geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s)) t := fun i => by
      have hinf := (pipe_partial_Linf_le hL hwt_cl hwt_per i).2
      rw [mul_assoc, hgeom_eq] at hinf
      exact ((ht2_i i).2.trans (mul_le_mul ((pipe_coord_memLp_two hdtW_m2 i).2.trans hdtW_le)
        hinf ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hdtW_le))).trans_eq (by ring)
    calc normL2Pipe Lz (advect3R (dtW t) (w t))
        ≤ ∑ i : Fin 3, normL2Pipe Lz (fun x => dtW t x i • partial3 i (w t) x) := ht2_s
      _ ≤ ∑ _i : Fin 3, (pipeAgmonNoWallConst Lz * dtv_LinfL2 *
            geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s)) t) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = _ := by simp; ring
  have ht3_i (i : Fin 3) := pipe_Linf_L2_smul_le (pipe_coord_memLp_top hwt_inf i).1 (hdtW_grad_m2 i).1
  obtain ⟨ht3_m, ht3_s⟩ := normL2Pipe_sum_fin3_le (fun i => (ht3_i i).1)
  have ht3_bd : normL2Pipe Lz (advect3R (w t) (dtW t)) ≤ 3 * v_LinfLinf * normGradL2Pipe Lz (dtW t) := by
    have h1 : ∀ i : Fin 3, normL2Pipe Lz (fun x => w t x i • partial3 i (dtW t) x) ≤
        v_LinfLinf * normGradL2Pipe Lz (dtW t) := fun i =>
      (ht3_i i).2.trans (mul_le_mul ((pipe_coord_memLp_top hwt_inf i).2.trans hfl_inf)
        (hdtW_grad_m2 i).2 ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hfl_inf))
    calc normL2Pipe Lz (advect3R (w t) (dtW t))
        ≤ ∑ i : Fin 3, normL2Pipe Lz (fun x => w t x i • partial3 i (dtW t) x) := ht3_s
      _ ≤ ∑ _i : Fin 3, (v_LinfLinf * normGradL2Pipe Lz (dtW t)) := Finset.sum_le_sum fun i _ => h1 i
      _ = 3 * v_LinfLinf * normGradL2Pipe Lz (dtW t) := by simp; ring
  have hdtG_m : MemLp dtG 2 (pipeMeasure Lz) :=
    ((ht1_m.const_smul (β * Real.exp (β * t))).add (ht2_m.const_smul (Real.exp (β * t)))).add
      (ht3_m.const_smul (Real.exp (β * t)))
  have hdtG_norm : normL2Pipe Lz dtG ≤
      6 * μ * v_LinfLinf * normGradL2Pipe Lz (w t) +
      3 * pipeAgmonNoWallConst Lz * dtv_LinfL2 *
        geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s)) t +
      3 * v_LinfLinf * normGradL2Pipe Lz (dtW t) := by
    have htri : normL2Pipe Lz dtG ≤
        normL2Pipe Lz (fun x => (β * Real.exp (β * t)) • advect3R (w t) (w t) x) +
        normL2Pipe Lz (fun x => Real.exp (β * t) • advect3R (dtW t) (w t) x) +
        normL2Pipe Lz (fun x => Real.exp (β * t) • advect3R (w t) (dtW t) x) :=
      (normL2Pipe_add_le'
        ((ht1_m.const_smul (β * Real.exp (β * t))).add (ht2_m.const_smul (Real.exp (β * t))))
        (ht3_m.const_smul (Real.exp (β * t)))).trans
        (add_le_add (normL2Pipe_add_le' (ht1_m.const_smul _) (ht2_m.const_smul _)) le_rfl)
    rw [normL2Pipe_smul, normL2Pipe_smul, normL2Pipe_smul,
      abs_mul, abs_of_pos (Real.exp_pos _)] at htri
    have hb1 : |β| * Real.exp (β * t) * normL2Pipe Lz (advect3R (w t) (w t)) ≤
        6 * μ * v_LinfLinf * normGradL2Pipe Lz (w t) := by
      have hcoef : |β| * Real.exp (β * t) ≤ 2 * μ :=
        (mul_le_mul_of_nonneg_left hβ_exp (abs_nonneg _)).trans (by linarith)
      exact (mul_le_mul hcoef ht1_bd ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring)
    have hb2 : Real.exp (β * t) * normL2Pipe Lz (advect3R (dtW t) (w t)) ≤
        3 * pipeAgmonNoWallConst Lz * dtv_LinfL2 *
          geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s)) t :=
      (mul_le_mul hβ_exp ht2_bd ENNReal.toReal_nonneg zero_le_one).trans_eq (one_mul _)
    have hb3 : Real.exp (β * t) * normL2Pipe Lz (advect3R (w t) (dtW t)) ≤
        3 * v_LinfLinf * normGradL2Pipe Lz (dtW t) :=
      (mul_le_mul hβ_exp ht3_bd ENNReal.toReal_nonneg zero_le_one).trans_eq (one_mul _)
    linarith only [htri, hb1, hb2, hb3]
  have hae_fh : (fun y => diskTimeD Tmax fh_cl (t, y)) =ᵐ[diskMeasure]
      fun y => -zeroModeHoriz Lz dtG y := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hfh_eq y hy
  rw [normL2Disk_congr_ae hae_fh]
  change (eLpNorm (-(zeroModeHoriz Lz dtG)) 2 diskMeasure).toReal ≤ _
  rw [eLpNorm_neg]
  have hzm := (disk_norm_axialMeanR_le hL hdtG_m).1
  refine hzm.trans ((mul_le_mul_of_nonneg_left hdtG_norm (Real.rpow_nonneg hL.le _)).trans_eq ?_)
  ring

set_option maxHeartbeats 800000 in
/-- Build the `.rollTime` `DiskTests` witness and associated `U₀`, `E0h_dt` bounds. -/
theorem build_rollTime_diskTests {Lz ν μ c0 Tmax T K K_init : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν) (_hν1 : ν ≤ 1)
    (hμ : 0 < μ) (_hμ1 : μ ≤ 1 / 2)
    (hc0 : 0 < c0) (_hc0' : c0 ≤ (1 / 4 : ℝ) * min lambda1Disk 1) (hc0μ : c0 * ν ≤ μ)
    (hK : highDiskTestsK Lz hL HL ≤ K) (hK_init : K_init ≤ K)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo (0 : ℝ) T))
    (hq_bdd : BddAbove ((fun t => normL2Disk (fun y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t)) '' Ioo 0 T))
    (hq_grad_mem : MemLp (fun t => normGradL2Disk (fun y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t)) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hq_init : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 (min δ T),
      normL2Disk (fun y => deriv (fun s => Real.exp (c0 * ν * s) • zeroModeHoriz Lz (u s) y) t) ≤
        K_init * (ν * normH3Pipe Lz u_in + normH3Pipe Lz u_in ^ 2) + ε)
    (hdtW_bdd : BddAbove ((fun t => normL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) '' Ioo 0 T))
    (hgrad_dtW_mem : MemLp (fun t => normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    let α := c0 * ν
    let W : ℝ → Space2 → Space2 := fun t y => Real.exp (α * t) • zeroModeHoriz Lz (u t) y
    let q : ℝ → Space2 → Space2 := fun t y => deriv (fun s => W s y) t
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let dtW : ℝ → Space3 → Space3 := fun t x => deriv (fun s => w s x) t
    let E0h := zeroRollEnergy Lz ν c0 u T
    let U₀ := Real.sqrt (sSup ((fun t => normL2Disk (q t) ^ 2) '' Ioo 0 T) +
      ν * timeL2 T (fun t => normGradL2Disk (q t)) ^ 2)
    let E0h_dt := U₀ + c0 * ν * E0h
    let v_LinfLinf := sSup ((fun t => normLinfPipe Lz (w t)) '' Ioo 0 T)
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let dv_L2Linf := v_L2H2 ^ (1 / 2 : ℝ) * timeL2 T (fun t => normH3Pipe Lz (w t)) ^ (1 / 2 : ℝ)
    let dtv_LinfL2 := sSup ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T)
    let grad_dtv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (dtW t))
    0 ≤ U₀ ∧ U₀ ≤ E0h_dt ∧ E0h_dt ≤ U₀ + c0 * ν * E0h ∧
    (∀ t ∈ Ioo 0 T, normL2Disk (q t) ≤ U₀) ∧
    timeL2 T (fun t => normGradL2Disk (q t)) ≤ ν ^ (-(1 / 2 : ℝ)) * U₀ ∧
    DiskTests (diskLaw .rollTime Lz (c0 * ν) T u P) K ν c0
      (ν * normH3Pipe Lz u_in + normH3Pipe Lz u_in ^ 2)
      (μ * (v_LinfLinf * gradv_L2L2) + (dtv_LinfL2 * dv_L2Linf + v_LinfLinf * grad_dtv_L2) +
        c0 * ν ^ (1 / 2 : ℝ) * E0h ^ 2) E0h U₀ := by
  intro α W q w dtW E0h U₀ E0h_dt v_LinfLinf gradv_L2L2 v_L2H2 dv_L2Linf dtv_LinfL2 grad_dtv_L2
  have hα : 0 ≤ α := mul_nonneg hc0.le hν.le
  have hlam : 1 ≤ lambda1Disk := by linarith only [HL.lambda1_disk_gt]
  have hK1 : 1 ≤ K := (highDiskTestsK_ge_one Lz hL HL).trans hK
  have hK600 : 600 ≤ K := (le_max_left _ _).trans hK
  have hK_Lz : 6 * Lz ^ (-(1 / 2 : ℝ)) ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hK_agm : 6 * Lz ^ (-(1 / 2 : ℝ)) * pipeAgmonNoWallConst Lz ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hK))
  set A_q := sSup ((fun t => normL2Disk (q t) ^ 2) '' Ioo 0 T)
  set Z_q := timeL2 T (fun t => normGradL2Disk (q t)) ^ 2
  have hq_sq_bdd : BddAbove ((fun t => normL2Disk (q t) ^ 2) '' Ioo 0 T) := by
    obtain ⟨M, hM⟩ := hq_bdd
    refine ⟨max M 0 ^ 2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((hM (mem_image_of_mem _ ht)).trans (le_max_left M 0)) 2
  have hAq_nn : 0 ≤ A_q := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _)
  have hU0_nn : 0 ≤ U₀ := Real.sqrt_nonneg _
  have hE0h_nn : 0 ≤ E0h := zeroRollEnergy_nonneg _ _ _ _ _
  have hq_le_U0 : ∀ t ∈ Ioo 0 T, normL2Disk (q t) ≤ U₀ := fun t ht => by
    apply Real.le_sqrt_of_sq_le
    exact (le_csSup hq_sq_bdd (mem_image_of_mem _ ht)).trans
      (le_add_of_nonneg_right (mul_nonneg hν.le (sq_nonneg _)))
  have hgrad_le_U0 : timeL2 T (fun t => normGradL2Disk (q t)) ≤ ν ^ (-(1 / 2 : ℝ)) * U₀ := by
    have hsq : ν * timeL2 T (fun t => normGradL2Disk (q t)) ^ 2 ≤ U₀ ^ 2 := by
      dsimp only [U₀]; rw [Real.sq_sqrt (add_nonneg hAq_nn (mul_nonneg hν.le (sq_nonneg _)))]
      exact le_add_of_nonneg_left hAq_nn
    apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hν.le _) hU0_nn)
    rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν.le,
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    exact (le_inv_mul_iff₀ hν).mpr hsq
  refine ⟨hU0_nn, le_add_of_nonneg_right (by positivity), le_rfl, hq_le_U0, hgrad_le_U0, ?_⟩
  obtain ⟨hm_sm, _, hwall⟩ := disk_mean_smooth hL hs
  have hexp_d : ContDiff ℝ ∞ (fun p : ℝ × Space2 => Real.exp (α * p.1)) := by fun_prop
  have hexp_neg : ContDiff ℝ ∞ (fun p : ℝ × Space2 => Real.exp (-(α * p.1))) := by fun_prop
  let W_cl : ℝ × Space2 → Space2 := fun p => W p.1 p.2
  have hW_sm : ContDiffOn ℝ ∞ W_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := hexp_d.contDiffOn.smul hm_sm
  let Q_cl : ℝ × Space2 → Space2 := diskTimeD Tmax W_cl
  let Qt_cl : ℝ × Space2 → Space2 := diskTimeD Tmax Q_cl
  let DW_cl (i : Fin 2) : ℝ × Space2 → Space2 := diskSpaceD Tmax i W_cl
  let DQ_cl (i : Fin 2) : ℝ × Space2 → Space2 := diskSpaceD Tmax i Q_cl
  let D2W_cl (i : Fin 2) : ℝ × Space2 → Space2 := diskSpaceD Tmax i (DW_cl i)
  let D2Q_cl (i : Fin 2) : ℝ × Space2 → Space2 := diskSpaceD Tmax i (DQ_cl i)
  let negLapW_cl : ℝ × Space2 → Space2 := fun p => -(D2W_cl 0 p + D2W_cl 1 p)
  let negLapQ_cl : ℝ × Space2 → Space2 := fun p => -(D2Q_cl 0 p + D2Q_cl 1 p)
  let fh_cl : ℝ × Space2 → Space2 := fun p =>
    -(Real.exp (α * p.1) • horizCLM (axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) (embedDisk p.2)))
  let fh_t_cl : ℝ × Space2 → Space2 := diskTimeD Tmax fh_cl
  let Bh_cl : ℝ × Space2 → Space2 := fun p =>
    Real.exp (-(α * p.1)) • ∑ i : Fin 2, W_cl p i • DW_cl i p
  let GP_cl : ℝ × Space2 → Space2 := fun p =>
    -(Q_cl p + ν • negLapW_cl p - α • W_cl p - fh_cl p + Bh_cl p)
  let GP_t_cl : ℝ × Space2 → Space2 := diskTimeD Tmax GP_cl
  let source_cl : ℝ × Space2 → Space2 := fun p => fh_t_cl p + α • Bh_cl p
  let skew_cl : ℝ × Space2 → Space2 := fun p =>
    -(Real.exp (-(α * p.1)) • ∑ i : Fin 2, W_cl p i • DQ_cl i p) - GP_t_cl p
  let feedback_cl : ℝ × Space2 → Space2 := fun p =>
    -(Real.exp (-(α * p.1)) • ∑ i : Fin 2, Q_cl p i • DW_cl i p)
  have hQ_sm : ContDiffOn ℝ ∞ Q_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := diskTimeD_smooth hW_sm
  have hQt_sm : ContDiffOn ℝ ∞ Qt_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := diskTimeD_smooth hQ_sm
  have hDW_sm (i : Fin 2) : ContDiffOn ℝ ∞ (DW_cl i) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    diskSpaceD_smooth hW_sm i
  have hDQ_sm (i : Fin 2) : ContDiffOn ℝ ∞ (DQ_cl i) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    diskSpaceD_smooth hQ_sm i
  have hD2W_sm (i : Fin 2) : ContDiffOn ℝ ∞ (D2W_cl i) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    diskSpaceD_smooth (hDW_sm i) i
  have hD2Q_sm (i : Fin 2) : ContDiffOn ℝ ∞ (D2Q_cl i) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    diskSpaceD_smooth (hDQ_sm i) i
  have hnegLapW_sm : ContDiffOn ℝ ∞ negLapW_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    ((hD2W_sm 0).add (hD2W_sm 1)).neg
  have hnegLapQ_sm : ContDiffOn ℝ ∞ negLapQ_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    ((hD2Q_sm 0).add (hD2Q_sm 1)).neg
  have hfh_sm : ContDiffOn ℝ ∞ fh_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := by
    have hemb : ContDiff ℝ ∞ (fun p : ℝ × Space2 => (p.1, embedDisk p.2)) :=
      contDiff_fst.prodMk (embedDisk.contDiff.comp contDiff_snd)
    have hmap : MapsTo (fun p : ℝ × Space2 => (p.1, embedDisk p.2))
        (Ioo 0 Tmax ×ˢ ClosedDisk) (closedTube Tmax) := fun _ hp => ⟨hp.1, hp.2⟩
    have hmean := mean_closed_smooth (u := fun s x => advNonZeroCl Lz Tmax u (s, x)) hL.le
      (advNonZeroCl_smooth hL hs)
    exact (hexp_d.contDiffOn.smul (horizCLM.contDiff.comp_contDiffOn (hmean.comp hemb.contDiffOn hmap))).neg
  have hfht_sm : ContDiffOn ℝ ∞ fh_t_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := diskTimeD_smooth hfh_sm
  have hBh_sm : ContDiffOn ℝ ∞ Bh_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    hexp_neg.contDiffOn.smul (ContDiffOn.sum fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW_sm).smul
        (hDW_sm i))
  have hGP_sm : ContDiffOn ℝ ∞ GP_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    ((((hQ_sm.add (hnegLapW_sm.const_smul ν)).sub (hW_sm.const_smul α)).sub hfh_sm).add hBh_sm).neg
  have hGPt_sm : ContDiffOn ℝ ∞ GP_t_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := diskTimeD_smooth hGP_sm
  have hsource_sm : ContDiffOn ℝ ∞ source_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    hfht_sm.add (hBh_sm.const_smul α)
  have hskew_sm : ContDiffOn ℝ ∞ skew_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hexp_neg.contDiffOn.smul (ContDiffOn.sum fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW_sm).smul
        (hDQ_sm i))).neg.sub hGPt_sm
  have hfb_sm : ContDiffOn ℝ ∞ feedback_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hexp_neg.contDiffOn.smul (ContDiffOn.sum fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hQ_sm).smul
        (hDW_sm i))).neg
  have hW_wall : ∀ t ∈ Ioo 0 Tmax, ∀ y : Space2, radSq2 y = 1 → W t y = 0 := fun t ht y hy => by
    dsimp only [W]; rw [(hwall t ht y hy).1, smul_zero]
  have hW_div : ∀ t ∈ Ioo 0 Tmax, ∀ y ∈ Disk, div2R (W t) y = 0 := fun t ht =>
    (mean_disk_slices (α := α) hL hs ht).1
  have hQ_eq (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      Q_cl (t, y) = q t y :=
    (diskTimeD_hasDerivAt hW_sm ht (disk_sub_closed hy)).deriv.symm
  have hQ_slice_sm (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ContDiffOn ℝ ∞ (fun y => Q_cl (t, y)) ClosedDisk :=
    hQ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hW_slice_sm (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ContDiffOn ℝ ∞ (W t) ClosedDisk :=
    hW_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hQ_div_wall (t : ℝ) (ht : t ∈ Ioo 0 Tmax) :
      (∀ y ∈ Disk, div2R (fun z => Q_cl (t, z)) y = 0) ∧
      (∀ y : Space2, radSq2 y = 1 → Q_cl (t, y) = 0) := by
    obtain ⟨v, hv_sm, hv_eq, hv_div, hv_wall⟩ := disk_div_time (h := W) hW_sm hW_div hW_wall ht
    have hQv : ∀ y ∈ ClosedDisk, Q_cl (t, y) = v y := by
      have hQv_open : ∀ y ∈ Disk, Q_cl (t, y) = v y := fun y hy => by
        rw [hQ_eq t ht y hy, hv_eq y hy]
      intro y hy
      by_cases hyo : y ∈ Disk
      · exact hQv_open y hyo
      · obtain ⟨hseq, hmem_d⟩ := closedDisk_radial_seq y hy
        have hL1 := ((hQ_slice_sm t ht).continuousOn y hy).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Eventually.of_forall fun n => disk_sub_closed (hmem_d n)))
        have hL2 := (hv_sm.continuousOn y hy).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Eventually.of_forall fun n => disk_sub_closed (hmem_d n)))
        exact tendsto_nhds_unique hL1 (hL2.congr fun n => (hQv_open _ (hmem_d n)).symm)
    exact ⟨fun y hy => by
      have hev : (fun z => Q_cl (t, z)) =ᶠ[𝓝 y] v := by
        filter_upwards [disk_isOpen.mem_nhds hy] with z hz using hQv z (disk_sub_closed hz)
      have hdiv_eq : div2R (fun z => Q_cl (t, z)) y = div2R v y := by
        unfold div2R; refine Finset.sum_congr rfl fun i _ => ?_
        have hevi : (fun z => Q_cl (t, z) i) =ᶠ[𝓝 y] fun z => v z i :=
          hev.mono fun z hz => congrArg (fun u => u i) hz
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hevi.fderiv_eq
      rw [hdiv_eq, hv_div y hy], fun y hy => (hQv y hy.le).trans (hv_wall y hy)⟩
  have hnegLapW_eq (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      negLapW_cl (t, y) = -lap2RVec (W t) y := by
    have hD2 (i : Fin 2) (j : Fin 2) : D2W_cl i (t, y) j = partial2 i (partial2 i (fun z => W t z j)) y := by
      dsimp only [D2W_cl]
      rw [diskSpaceD_eq_partial2 (hDW_sm i) ht hy i]
      have h1 : partial2 i (fun z => DW_cl i (t, z)) y j = partial2 i (fun z => DW_cl i (t, z) j) y := by
        have hd := (((hDW_sm i).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨ht, hz⟩).mono
          disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hy) |>.differentiableAt (by simp)
        unfold partial2
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv.symm
      rw [h1]
      have hev : (fun z => DW_cl i (t, z) j) =ᶠ[𝓝 y] partial2 i (fun z => W t z j) := by
        filter_upwards [disk_isOpen.mem_nhds hy] with z hz
        dsimp only [DW_cl]
        rw [diskSpaceD_eq_partial2 hW_sm ht hz i]
        have hdw := ((hW_slice_sm t ht).mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hz)
          |>.differentiableAt (by simp)
        unfold partial2
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp z hdw.hasFDerivAt).fderiv.symm
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) (hev.fderiv_eq (𝕜 := ℝ))
    ext j; fin_cases j <;> simp [negLapW_cl, lap2RVec, lap2R, mkSpace2, Fin.sum_univ_two, hD2]
  have hnegLapQ_eq (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      negLapQ_cl (t, y) = -lap2RVec (fun z => Q_cl (t, z)) y := by
    have hD2 (i : Fin 2) (j : Fin 2) :
        D2Q_cl i (t, y) j = partial2 i (partial2 i (fun z => Q_cl (t, z) j)) y := by
      dsimp only [D2Q_cl]
      rw [diskSpaceD_eq_partial2 (hDQ_sm i) ht hy i]
      have h1 : partial2 i (fun z => DQ_cl i (t, z)) y j = partial2 i (fun z => DQ_cl i (t, z) j) y := by
        have hd := (((hDQ_sm i).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨ht, hz⟩).mono
          disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hy) |>.differentiableAt (by simp)
        unfold partial2
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv.symm
      rw [h1]
      have hev : (fun z => DQ_cl i (t, z) j) =ᶠ[𝓝 y] partial2 i (fun z => Q_cl (t, z) j) := by
        filter_upwards [disk_isOpen.mem_nhds hy] with z hz
        dsimp only [DQ_cl]
        rw [diskSpaceD_eq_partial2 hQ_sm ht hz i]
        have hdq := ((hQ_slice_sm t ht).mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hz)
          |>.differentiableAt (by simp)
        unfold partial2
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp z hdq.hasFDerivAt).fderiv.symm
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) (hev.fderiv_eq (𝕜 := ℝ))
    ext j; fin_cases j <;> simp [negLapQ_cl, lap2RVec, lap2R, mkSpace2, Fin.sum_univ_two, hD2]
  have hBh_eq (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      Bh_cl (t, y) = ∑ i : Fin 2, zeroModeHoriz Lz (u t) y i • partial2 i (W t) y := by
    dsimp only [Bh_cl]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [DW_cl]
    rw [diskSpaceD_eq_partial2 hW_sm ht hy i, smul_smul]
    congr 1
    dsimp only [W_cl, W]
    change Real.exp (-(α * t)) * (Real.exp (α * t) * zeroModeHoriz Lz (u t) y i) = _
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hBh_meanAdv (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      Bh_cl (t, y) = horizCLM (meanAdvection Lz α u (t, embedDisk y)) := by
    rw [hBh_eq t ht y hy]
    obtain ⟨hu, hper, _, _, _⟩ := hs.2.2.2.2.2.1 t ht.1 ht.2
    unfold meanAdvection advect3R
    rw [map_smul, Fin.sum_univ_three, Fin.sum_univ_two, map_add, map_add, map_smul, map_smul, map_smul]
    have hx : embedDisk y ∈ PipeOpen := hy
    have hz : axialMeanR Lz (partial3 2 (u t)) (embedDisk y) = 0 := by
      have h1 := (axial_periodic_derivative hy hu hper).2
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at h1
      exact (congrArg (fun v : Space3 => Lz⁻¹ • v) h1).trans (smul_zero _)
    have hp_m (i : Fin 3) : partial3 i (axialMeanR Lz (u t)) (embedDisk y) =
        axialMeanR Lz (partial3 i (u t)) (embedDisk y) :=
      mean_partial hL hu hper hx i
    have hmean_p (i : Fin 2) :
        Real.exp (α * t) • horizCLM (axialMeanR Lz (partial3 i.castSucc (u t)) (embedDisk y)) =
        partial2 i (W t) y := by
      have hd := (mean_derivative Lz hu hx).differentiableAt.hasFDerivAt
      have he := ((horizCLM.hasFDerivAt.comp _ hd).comp y embedDisk.hasFDerivAt).const_smul (Real.exp (α * t))
      have hfun : (fun z => Real.exp (α * t) • horizCLM (axialMeanR Lz (u t) (embedDisk z))) = W t := by
        funext z; ext j; fin_cases j <;> rfl
      rw [← hfun]; unfold partial2; erw [he.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, embedDisk_basis]
      exact congrArg (fun v : Space3 => Real.exp (α * t) • horizCLM v)
        (mean_partial hL hu hper hx i.castSucc).symm
    have hm0 : Real.exp (α * t) • horizCLM (axialMeanR Lz (partial3 0 (u t)) (embedDisk y)) =
        partial2 0 (W t) y := hmean_p 0
    have hm1 : Real.exp (α * t) • horizCLM (axialMeanR Lz (partial3 1 (u t)) (embedDisk y)) =
        partial2 1 (W t) y := hmean_p 1
    dsimp only
    rw [hp_m 0, hp_m 1, hp_m 2, hz, map_zero, smul_zero, add_zero, smul_add,
      smul_comm (Real.exp (α * t)), smul_comm (Real.exp (α * t)), hm0, hm1]
    rfl
  have hfh_eq_src (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ Disk) :
      fh_cl (t, y) = -(Real.exp (α * t) • zeroModeHoriz Lz
        (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) y) := by
    dsimp only [fh_cl]
    congr 2; ext j
    have ha : axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (t, x)) (embedDisk y) =
        axialMeanR Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t))) (embedDisk y) := by
      unfold axialMeanR; congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
      exact (advNonZeroCl_eq hL hs (p := (t, mkSpace3 (y 0) (y 1) z)) ⟨ht, hy⟩).symm
    rw [ha]; fin_cases j <;> rfl
  have hGP_eq_gradP (t : ℝ) (ht : t ∈ Ioo 0 Tmax) :
      ∃ p : Space2 → ℝ, ContDiffOn ℝ ∞ p ClosedDisk ∧ ∀ y ∈ Disk, GP_cl (t, y) = grad2R p y := by
    obtain ⟨p, hp_sm, heq⟩ := (mean_disk_slices (α := α) hL hs ht).2
    refine ⟨p, hp_sm, fun y hy => ?_⟩
    dsimp only [GP_cl]
    rw [hQ_eq t ht y hy, hnegLapW_eq t ht y hy, hfh_eq_src t ht y hy, hBh_eq t ht y hy]
    have h1 := (heq y hy).1
    dsimp only [W_cl, W] at h1 ⊢
    rw [h1]; abel
  obtain ⟨hfl_inf_all, _, _⟩ := high_agmon_sup (μ := μ) hL hs hT hH2_all hH2_cont
  obtain ⟨hw_G_mem, hw_H2_mem, hw_H3_mem⟩ := high_time_signals_memLp hL hμ.le hs hT hH3_int
  obtain ⟨hgeom_mem, hgeom_bd⟩ := geomTime_bound hw_H2_mem hw_H3_mem
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  have hBh_mem : MemLp (fun s => Real.exp (α * s) * normH2Disk (zeroModeHoriz Lz (u s))) 2
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    disk_B_mem hT (zeroMode_H2_continuousOn hL hs).1 (zeroMode_H2_sq_integrable hL hc0.le hν hs hT).1
  have hBh_timeL2 : timeL2 T (fun s => Real.exp (α * s) * normH2Disk (zeroModeHoriz Lz (u s))) ≤
      ν ^ (-(1 / 2 : ℝ)) * E0h := by
    have hsq : ν * timeL2 T (fun s => Real.exp (α * s) * normH2Disk (zeroModeHoriz Lz (u s))) ^ 2 ≤ E0h ^ 2 := by
      dsimp only [E0h, zeroRollEnergy]
      rw [Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hν.le _) hE0h_nn)
    rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν.le,
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    exact (le_inv_mul_iff₀ hν).mpr hsq
  have hmeanFields := meanFields_smooth_tube (α := α) hL hs
  have mkSample (b c : ℝ) (hb : 0 < b) (hbc : b < c) (hc : c ≤ T) :
      ∃ S : DiskSample ν c0,
        S.initial = normL2Disk (q b) ∧
        S.final = normL2Disk (q c) ∧
        S.D ^ 2 = ∫ t in Ioo b c, normGradL2Disk (q t) ^ 2 ∧
        diskLaw .rollTime Lz (c0 * ν) T u P S.dt S.diffusion S.base S.source
          (S.nonlinear + S.skew + S.feedback) ∧
        S.inputs K (μ * (v_LinfLinf * gradv_L2L2) + (dtv_LinfL2 * dv_L2Linf + v_LinfLinf * grad_dtv_L2) +
          c0 * ν ^ (1 / 2 : ℝ) * E0h ^ 2) E0h U₀ := by
    have hsub : Icc b c ×ˢ ClosedDisk ⊆ Ioo 0 Tmax ×ˢ ClosedDisk :=
      Set.prod_mono (fun s hs' => ⟨hb.trans_le hs'.1, hs'.2.trans_lt (hc.trans_lt hT.2)⟩) Subset.rfl
    have hc_tm : c < Tmax := hc.trans_lt hT.2
    have hQt_c : ContinuousOn Qt_cl (Icc b c ×ˢ ClosedDisk) := hQt_sm.continuousOn.mono hsub
    have hnl_c : ContinuousOn negLapQ_cl (Icc b c ×ˢ ClosedDisk) := hnegLapQ_sm.continuousOn.mono hsub
    have hQ_c : ContinuousOn Q_cl (Icc b c ×ˢ ClosedDisk) := hQ_sm.continuousOn.mono hsub
    have hsrc_c : ContinuousOn source_cl (Icc b c ×ˢ ClosedDisk) := hsource_sm.continuousOn.mono hsub
    have hsk_c : ContinuousOn skew_cl (Icc b c ×ˢ ClosedDisk) := hskew_sm.continuousOn.mono hsub
    have hfb_c : ContinuousOn feedback_cl (Icc b c ×ˢ ClosedDisk) := hfb_sm.continuousOn.mono hsub
    let dtV := mkDiskVec hQt_c
    let diffV := mkDiskVec hnl_c
    let baseV := mkDiskVec hQ_c
    let srcV := mkDiskVec hsrc_c
    let skewV := mkDiskVec hsk_c
    let fbV := mkDiskVec hfb_c
    let Dval := Real.sqrt (∫ t in Ioo b c, normGradL2Disk (q t) ^ 2)
    have hD_nn : 0 ≤ Dval := Real.sqrt_nonneg _
    have hD_sq : Dval ^ 2 = ∫ t in Ioo b c, normGradL2Disk (q t) ^ 2 :=
      Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _)
    have htime_parts : inner ℝ dtV baseV = (normL2Disk (q c) ^ 2 - normL2Disk (q b) ^ 2) / 2 := by
      rw [mkDiskVec_inner hQt_c hQ_c]
      have hint_prod : Integrable (fun p : ℝ × Space2 => inner ℝ (Qt_cl p) (Q_cl p))
          ((volume.restrict (Ioo b c)).prod (volume.restrict Disk)) := by
        rw [Measure.prod_restrict]
        exact ((hQt_c.inner hQ_c).integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)
      rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
      have hftc_y (y : Space2) (hy : y ∈ Disk) :
          (∫ t in Ioo b c, inner ℝ (Qt_cl (t, y)) (Q_cl (t, y))) =
            (‖Q_cl (c, y)‖ ^ 2 - ‖Q_cl (b, y)‖ ^ 2) / 2 := by
        have hder (t : ℝ) (ht : t ∈ Ioo b c) :
            HasDerivAt (fun s => ‖Q_cl (s, y)‖ ^ 2 / 2) (inner ℝ (Qt_cl (t, y)) (Q_cl (t, y))) t := by
          have ht_tm : t ∈ Ioo 0 Tmax := ⟨hb.trans ht.1, ht.2.trans hc_tm⟩
          have hd := diskTimeD_hasDerivAt hQ_sm ht_tm (disk_sub_closed hy)
          have he : (fun s => ‖Q_cl (s, y)‖ ^ 2 / 2) = fun s => inner ℝ (Q_cl (s, y)) (Q_cl (s, y)) / 2 :=
            funext fun s => by rw [real_inner_self_eq_norm_sq]
          rw [he]
          refine ((hd.inner ℝ hd).div_const 2).congr_deriv ?_
          rw [real_inner_comm (Q_cl (t, y))]; ring
        have hc_fn : ContinuousOn (fun s => ‖Q_cl (s, y)‖ ^ 2 / 2) (Icc b c) :=
          ((hQ_c.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs' => ⟨hs', disk_sub_closed hy⟩).norm.pow 2).div_const 2
        have hint_t : IntervalIntegrable (fun s => inner ℝ (Qt_cl (s, y)) (Q_cl (s, y))) volume b c :=
          ((hQt_c.inner hQ_c).comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs' => ⟨hs', disk_sub_closed hy⟩).intervalIntegrable_of_Icc hbc.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc.le hc_fn hder hint_t
        rw [intervalIntegral.integral_of_le hbc.le, integral_Ioc_eq_integral_Ioo] at hftc
        rw [hftc, sub_div]
      rw [setIntegral_congr_fun disk_isOpen.measurableSet hftc_y]
      have hL2_at (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : (∫ y in Disk, ‖Q_cl (t, y)‖ ^ 2) = normL2Disk (q t) ^ 2 := by
        have hae : q t =ᵐ[diskMeasure] fun y => Q_cl (t, y) := by
          filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (hQ_eq t ht y hy).symm
        rw [normL2Disk_congr_ae hae, normL2Disk_sq_eq_integral (disk_memLp_two (hQ_slice_sm t ht).continuousOn)]
      have hi_c : Integrable (fun y => ‖Q_cl (c, y)‖ ^ 2) diskMeasure :=
        continuous_disk_integrable ((hQ_slice_sm c ⟨hb.trans hbc, hc_tm⟩).continuousOn.norm.pow 2)
      have hi_b : Integrable (fun y => ‖Q_cl (b, y)‖ ^ 2) diskMeasure :=
        continuous_disk_integrable ((hQ_slice_sm b ⟨hb, hbc.trans hc_tm⟩).continuousOn.norm.pow 2)
      unfold diskMeasure at hi_c hi_b
      rw [integral_div, integral_sub hi_c hi_b, hL2_at c ⟨hb.trans hbc, hc_tm⟩, hL2_at b ⟨hb, hbc.trans hc_tm⟩]
    have hspace_parts : inner ℝ diffV baseV = Dval ^ 2 := by
      rw [mkDiskVec_inner hnl_c hQ_c, hD_sq]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have htm : t ∈ Ioo 0 Tmax := ⟨hb.trans ht.1, ht.2.trans hc_tm⟩
      have hQ_sm_t := hQ_slice_sm t htm
      have hQ_w := (hQ_div_wall t htm).2
      have hQ_ae : q t =ᵐ[diskMeasure] fun y => Q_cl (t, y) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (hQ_eq t htm y hy).symm
      rw [normGradL2Disk_congr_ae hQ_ae, disk_grad_split hQ_sm_t]
      have hcomp (j : Fin 2) : (∫ y in Disk, (-lap2R (fun z => Q_cl (t, z) j) y) * Q_cl (t, y) j) =
          normGradL2Disk (fun z => Q_cl (t, z) j) ^ 2 := by
        have hcj : ContDiffOn ℝ ∞ (fun z => Q_cl (t, z) j) ClosedDisk :=
          (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hQ_sm_t
        have hlw := disk_lap_work_zero_scalar hcj (fun y hy => by rw [hQ_w y hy]; rfl)
        simp_rw [neg_mul, integral_neg, hlw, neg_neg]
      have hsplit : (∫ y in Disk, inner ℝ (negLapQ_cl (t, y)) (Q_cl (t, y))) =
          (∫ y in Disk, (-lap2R (fun z => Q_cl (t, z) 0) y) * Q_cl (t, y) 0) +
          (∫ y in Disk, (-lap2R (fun z => Q_cl (t, z) 1) y) * Q_cl (t, y) 1) := by
        have hi (j : Fin 2) : Integrable (fun y => (-lap2R (fun z => Q_cl (t, z) j) y) * Q_cl (t, y) j) diskMeasure := by
          have hcj : ContDiffOn ℝ ∞ (fun z => Q_cl (t, z) j) ClosedDisk :=
            (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hQ_sm_t
          exact memLp_one_iff_integrable.mp ((disk_lap_mem hcj).neg.mul (disk_memLp_two hcj.continuousOn))
        unfold diskMeasure at hi
        rw [← integral_add (hi 0) (hi 1)]
        refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
        rw [hnegLapQ_eq t htm y hy, PiLp.inner_apply, Fin.sum_univ_two]
        simp [lap2RVec, mkSpace2, mul_comm]
      rw [hsplit, hcomp 0, hcomp 1]
    have hpoin : lambda1Disk * inner ℝ baseV baseV ≤ Dval ^ 2 := by
      rw [mkDiskVec_inner hQ_c hQ_c, hD_sq, ← integral_const_mul]
      have hint_l : IntegrableOn (fun t => lambda1Disk * ∫ y in Disk, inner ℝ (Q_cl (t, y)) (Q_cl (t, y))) (Ioo b c) := by
        have hp : Integrable (fun p : ℝ × Space2 => inner ℝ (Q_cl p) (Q_cl p))
            ((volume.restrict (Ioo b c)).prod (volume.restrict Disk)) := by
          rw [Measure.prod_restrict]
          exact ((hQ_c.inner hQ_c).integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
            (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)
        exact hp.integral_prod_left.const_mul lambda1Disk
      have hint_r : IntegrableOn (fun t => normGradL2Disk (q t) ^ 2) (Ioo b c) := by
        have hm := (memLp_two_iff_integrable_sq_norm hq_grad_mem.aestronglyMeasurable).mp hq_grad_mem
        exact (IntegrableOn.mono_set hm (Ioo_subset_Ioo hb.le hc)).congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs]; rfl)
      refine setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun t ht => ?_
      have htm : t ∈ Ioo 0 Tmax := ⟨hb.trans ht.1, ht.2.trans hc_tm⟩
      have hQ_ae : q t =ᵐ[diskMeasure] fun y => Q_cl (t, y) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (hQ_eq t htm y hy).symm
      rw [normGradL2Disk_congr_ae hQ_ae]
      have heq_l : (∫ y in Disk, inner ℝ (Q_cl (t, y)) (Q_cl (t, y))) = normL2Disk (fun y => Q_cl (t, y)) ^ 2 := by
        rw [normL2Disk_sq_eq_integral (disk_memLp_two (hQ_slice_sm t htm).continuousOn)]
        exact setIntegral_congr_fun disk_isOpen.measurableSet fun y _ => real_inner_self_eq_norm_sq _
      rw [heq_l]
      exact disk_poincare_vec (hQ_slice_sm t htm) (hQ_div_wall t htm).2
    have hcancel : inner ℝ skewV baseV = 0 := by
      rw [mkDiskVec_inner hsk_c hQ_c]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have htm : t ∈ Ioo 0 Tmax := ⟨hb.trans ht.1, ht.2.trans hc_tm⟩
      have h1_sm : ContinuousOn (fun y => -(Real.exp (-(α * t)) • ∑ i : Fin 2, W_cl (t, y) i • DQ_cl i (t, y))) ClosedDisk := by
        have hW_c : ContinuousOn (fun y => W_cl (t, y)) ClosedDisk :=
          hW_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨htm, hy⟩
        have hDQ_c (i : Fin 2) : ContinuousOn (fun y => DQ_cl i (t, y)) ClosedDisk :=
          (hDQ_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨htm, hy⟩
        exact ((continuousOn_finsetSum Finset.univ fun i _ =>
          ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hW_c).smul
            (hDQ_c i)).const_smul (Real.exp (-(α * t)))).neg
      have h2_sm : ContinuousOn (fun y => GP_t_cl (t, y)) ClosedDisk :=
        hGPt_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨htm, hy⟩
      have hi1 := continuous_disk_integrable (ContinuousOn.inner (𝕜 := ℝ) h1_sm (hQ_slice_sm t htm).continuousOn)
      have hi2 := continuous_disk_integrable (ContinuousOn.inner (𝕜 := ℝ) h2_sm (hQ_slice_sm t htm).continuousOn)
      have hsplit : (∫ y in Disk, inner ℝ (skew_cl (t, y)) (Q_cl (t, y))) =
          (∫ y in Disk, inner ℝ (-(Real.exp (-(α * t)) • ∑ i : Fin 2, W_cl (t, y) i • DQ_cl i (t, y))) (Q_cl (t, y))) -
          (∫ y in Disk, inner ℝ (GP_t_cl (t, y)) (Q_cl (t, y))) := by
        unfold diskMeasure at hi1 hi2
        rw [← integral_sub hi1 hi2]
        refine setIntegral_congr_fun disk_isOpen.measurableSet fun y _ => ?_
        dsimp only [skew_cl]; rw [inner_sub_left]
      rw [hsplit]
      have hadv0 : (∫ y in Disk, inner ℝ (-(Real.exp (-(α * t)) • ∑ i : Fin 2, W_cl (t, y) i • DQ_cl i (t, y))) (Q_cl (t, y))) = 0 := by
        have heq : (∫ y in Disk, inner ℝ (-(Real.exp (-(α * t)) • ∑ i : Fin 2, W_cl (t, y) i • DQ_cl i (t, y))) (Q_cl (t, y))) =
            -(Real.exp (-(α * t)) * ∫ y in Disk, inner ℝ (∑ i : Fin 2, W t y i • partial2 i (fun z => Q_cl (t, z)) y) (Q_cl (t, y))) := by
          rw [← integral_const_mul, ← integral_neg]
          refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
          rw [inner_neg_left, real_inner_smul_left]
          have hsum : (∑ i : Fin 2, W_cl (t, y) i • DQ_cl i (t, y)) =
              ∑ i : Fin 2, W t y i • partial2 i (fun z => Q_cl (t, z)) y := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [W_cl, DQ_cl]
            rw [diskSpaceD_eq_partial2 hQ_sm htm hy i]
          rw [hsum]
        rw [heq, disk_advect_skew (hW_slice_sm t htm) (hW_div t htm) (hW_wall t htm) (hQ_slice_sm t htm),
          mul_zero, neg_zero]
      have hgp0 : (∫ y in Disk, inner ℝ (GP_t_cl (t, y)) (Q_cl (t, y))) = 0 := by
        refine disk_inner_timeDeriv_eq_zero hGP_sm (hQ_slice_sm t htm).continuousOn htm fun s hs' => ?_
        obtain ⟨p, hp_sm, hgp_eq⟩ := hGP_eq_gradP s hs'
        rw [setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => by rw [hgp_eq y hy, real_inner_comm]]
        rw [disk_inner_divFree_grad (hQ_slice_sm t htm) (hQ_div_wall t htm).1 hp_sm]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro θ _
        have hw1 : Q_cl (t, diskPt 1 θ) = 0 := (hQ_div_wall t htm).2 _ (by
          change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1
          nlinarith [Real.sin_sq_add_cos_sq θ])
        simp [hw1]
      rw [hadv0, hgp0, sub_self]
    let S : DiskSample ν c0 :=
      { dt := dtV
        diffusion := diffV
        base := baseV
        test := baseV
        source := srcV
        nonlinear := 0
        skew := skewV
        feedback := fbV
        initial := normL2Disk (q b)
        final := normL2Disk (q c)
        D := Dval
        T₄ := Dval
        time_parts := htime_parts
        space_parts := hspace_parts
        poincare := hpoin
        cancellation := hcancel
        nonneg := ⟨hD_nn, hD_nn⟩ }
    refine ⟨S, rfl, rfl, hD_sq, ?_, ?_⟩
    · refine ⟨b, c, hb.le, hbc.le, hc, ?_⟩
      filter_upwards [mkDiskVec_coeFn hQt_c, mkDiskVec_coeFn hnl_c, mkDiskVec_coeFn hQ_c,
        mkDiskVec_coeFn hsrc_c, mkDiskVec_coeFn hsk_c, mkDiskVec_coeFn hfb_c,
        Lp.coeFn_add ((0 : DiskVector) + skewV) fbV, Lp.coeFn_add (0 : DiskVector) skewV,
        Lp.coeFn_zero Space2 2 volume] with p hdt hl hv hsrc hsk hfb hadd1 hadd2 hzero
      have htot : ((0 : DiskVector) + skewV + fbV) p = skewV p + fbV p := by
        rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hzero, Pi.zero_apply, zero_add]
      change if p.1 ∈ Ioo b c ∧ p.2 ∈ Disk then _ else _
      split
      next hp =>
        have htm : p.1 ∈ Ioo 0 Tmax := ⟨hb.trans hp.1.1, hp.1.2.trans hc_tm⟩
        have hhp : p.1 ∈ Ioo 0 Tmax ∧ p.2 ∈ Disk := ⟨htm, hp.2⟩
        have he_eq : α • mkSpace2 (meanAdvection Lz α u (p.1, mkSpace3 (p.2 0) (p.2 1) 0) 0)
            (meanAdvection Lz α u (p.1, mkSpace3 (p.2 0) (p.2 1) 0) 1) = α • Bh_cl p := by
          rw [hBh_meanAdv p.1 htm p.2 hp.2]; rfl
        have hrate_s (s : ℝ) (hs' : s ∈ Ioo 0 Tmax) :
            horizCLM (meanRate Lz α u (s, embedDisk p.2)) = Q_cl (s, p.2) := by
          rw [hQ_eq s hs' p.2 hp.2]
          have h1 := (mean_time_vector (Lz := Lz)
            (hs.2.2.2.2.2.2.1.1.mono (tube_sub_closedTube Tmax)) hs' hp.2).2
          have h2 := ((hasDerivAt_id' s).const_mul α).exp.smul h1
          have he : (fun τ => W τ p.2) = fun τ => horizCLM (meanWeighted Lz α u (τ, embedDisk p.2)) := by
            funext τ; ext j; fin_cases j <;> rfl
          dsimp only [q]; rw [he]; unfold meanRate
          exact (horizCLM.hasFDerivAt.comp_hasDerivAt s h2).deriv.symm ▸ congrArg horizCLM h2.deriv
        have hdiff_s (s : ℝ) (hs' : s ∈ Ioo 0 Tmax) :
            horizCLM (meanDiffusion Lz α u (s, embedDisk p.2)) = negLapW_cl (s, p.2) := by
          rw [hnegLapW_eq s hs' p.2 hp.2]
          exact horiz_meanDiffusion_eq (α := α) hL hs hs' hp.2
        have hsrc_s (s : ℝ) (hs' : s ∈ Ioo 0 Tmax) :
            horizCLM (meanSource Lz α u (s, embedDisk p.2)) = fh_cl (s, p.2) := by
          rw [hfh_eq_src s hs' p.2 hp.2]
          unfold meanSource; rw [map_sub, map_smul]
          have h0 : horizCLM (mkSpace3 0 0 (2 * WfieldR (fun x => meanWeighted Lz α u (s, x)) (embedDisk p.2))) = 0 := by
            ext j; fin_cases j <;> rfl
          rw [h0, zero_sub]; rfl
        rw [hdt, hl, hv, hsrc, htot, hsk, hfb, ite_eq_left hp, ite_eq_left hp, ite_eq_left hp,
          ite_eq_left hp, ite_eq_left hp, ite_eq_left hp]
        simp only [↓reduceIte]
        change diskObserve .rollTime p (meanRate Lz α u) (Qt_cl p) ∧
          diskObserve .rollTime p (meanDiffusion Lz α u) (negLapQ_cl p) ∧
          diskObserve .rollTime p (meanWeighted Lz α u) (Q_cl p) ∧
          diskObserve .rollTime p (meanSource Lz α u) (source_cl p -
            α • mkSpace2 (meanAdvection Lz α u (p.1, mkSpace3 (p.2 0) (p.2 1) 0) 0)
              (meanAdvection Lz α u (p.1, mkSpace3 (p.2 0) (p.2 1) 0) 1)) ∧
          diskObserve .rollTime p (fun y => -meanAdvection Lz α u y - meanWeighted Lz α (fun s => grad3R (P s)) y)
            (skew_cl p + feedback_cl p +
              α • mkSpace2 (meanAdvection Lz α u (p.1, mkSpace3 (p.2 0) (p.2 1) 0) 0)
                (meanAdvection Lz α u (p.1, mkSpace3 (p.2 0) (p.2 1) 0) 1))
        rw [he_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine diskObserve_rollTime_of_smooth hmeanFields.2.1 hhp ?_
          refine (diskTimeD_hasDerivAt hQ_sm htm (disk_sub_closed hp.2)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs' using hrate_s s hs'
        · refine diskObserve_rollTime_of_smooth hmeanFields.2.2.1 hhp ?_
          have hcomm : diskTimeD Tmax negLapW_cl p = negLapQ_cl p := by
            have hstep (i : Fin 2) : diskTimeD Tmax (D2W_cl i) p = D2Q_cl i p := by
              dsimp only [D2W_cl, D2Q_cl]
              rw [diskTimeD_space_comm (hDW_sm i) htm hp.2 i,
                diskSpaceD_eq_partial2 (diskTimeD_smooth (hDW_sm i)) htm hp.2 i,
                diskSpaceD_eq_partial2 (hDQ_sm i) htm hp.2 i]
              have hev : (fun z => diskTimeD Tmax (DW_cl i) (p.1, z)) =ᶠ[𝓝 p.2]
                  fun z => DQ_cl i (p.1, z) := by
                filter_upwards [disk_isOpen.mem_nhds hp.2] with z hz using
                  diskTimeD_space_comm hW_sm htm hz i
              exact congrArg (fun L : Space2 →L[ℝ] Space2 => L (basis2 i)) hev.fderiv_eq
            have h1 := ((diskTimeD_hasDerivAt (hD2W_sm 0) htm (disk_sub_closed hp.2)).add
              (diskTimeD_hasDerivAt (hD2W_sm 1) htm (disk_sub_closed hp.2))).neg
            have h2 := diskTimeD_hasDerivAt hnegLapW_sm htm (disk_sub_closed hp.2)
            rw [h2.unique h1, hstep 0, hstep 1]
          rw [← hcomm]
          refine (diskTimeD_hasDerivAt hnegLapW_sm htm (disk_sub_closed hp.2)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs' using hdiff_s s hs'
        · refine diskObserve_rollTime_of_smooth hmeanFields.1 hhp ?_
          exact (diskTimeD_hasDerivAt hW_sm htm (disk_sub_closed hp.2)).congr_of_eventuallyEq
            (Eventually.of_forall fun s => by ext j; fin_cases j <;> rfl)
        · have hsub_eq : source_cl p - α • Bh_cl p = fh_t_cl p := by dsimp only [source_cl]; abel
          rw [hsub_eq]
          refine diskObserve_rollTime_of_smooth hmeanFields.2.2.2.1 hhp ?_
          refine (diskTimeD_hasDerivAt hfh_sm htm (disk_sub_closed hp.2)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs' using hsrc_s s hs'
        · refine diskObserve_rollTime_of_smooth hmeanFields.2.2.2.2 hhp ?_
          have hBh_d : HasDerivAt (fun s => Bh_cl (s, p.2))
              (-(α • Bh_cl p) + Real.exp (-(α * p.1)) • ∑ i : Fin 2,
                (Q_cl p i • DW_cl i p + W_cl p i • DQ_cl i p)) p.1 := by
            have hexp_d : HasDerivAt (fun s => Real.exp (-(α * s))) (-α * Real.exp (-(α * p.1))) p.1 := by
              simpa [mul_comm] using (((hasDerivAt_id' p.1).const_mul α).neg).exp
            have hsum_d : HasDerivAt (fun s => ∑ i : Fin 2, W_cl (s, p.2) i • DW_cl i (s, p.2))
                (∑ i : Fin 2, (Q_cl p i • DW_cl i p + W_cl p i • DQ_cl i p)) p.1 := by
              refine HasDerivAt.fun_sum fun i _ => ?_
              have hd1 : HasDerivAt (fun s => W_cl (s, p.2) i) (Q_cl p i) p.1 :=
                (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt p.1
                  (diskTimeD_hasDerivAt hW_sm htm (disk_sub_closed hp.2))
              have hd2 : HasDerivAt (fun s => DW_cl i (s, p.2)) (DQ_cl i p) p.1 := by
                dsimp only [DW_cl, DQ_cl]
                rw [← diskTimeD_space_comm hW_sm htm hp.2 i]
                exact diskTimeD_hasDerivAt (hDW_sm i) htm (disk_sub_closed hp.2)
              exact (hd1.smul hd2).congr_deriv (add_comm _ _)
            refine (hexp_d.smul hsum_d).congr_deriv ?_
            dsimp only [Bh_cl]; rw [neg_mul, neg_smul, mul_smul, add_comm]
          have hcomb : HasDerivAt (fun s => -Bh_cl (s, p.2) - GP_cl (s, p.2))
              (skew_cl p + feedback_cl p + α • Bh_cl p) p.1 :=
            (hBh_d.neg.sub (diskTimeD_hasDerivAt hGP_sm htm (disk_sub_closed hp.2))).congr_deriv (by
              dsimp only [skew_cl, feedback_cl, GP_t_cl]
              rw [Finset.sum_add_distrib, smul_add]; abel)
          refine hcomb.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs'
          rw [map_sub, map_neg, ← hBh_meanAdv s hs' p.2 hp.2]
          have hme := congrArg horizCLM (mean_equation (α := α) hL hs hs' (show embedDisk p.2 ∈ PipeOpen from hp.2))
          have hW_s : horizCLM (meanWeighted Lz α u (s, embedDisk p.2)) = W_cl (s, p.2) := by
            ext j; fin_cases j <;> rfl
          simp only [map_add, map_sub, map_smul, map_neg, hrate_s s hs', hdiff_s s hs', hW_s,
            hsrc_s s hs', ← hBh_meanAdv s hs' p.2 hp.2] at hme
          dsimp only [GP_cl]
          rw [hme]; abel
      next hp =>
        rw [hdt, hl, hv, hsrc, htot, hsk, hfb, ite_eq_right hp, ite_eq_right hp, ite_eq_right hp,
          ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, add_zero]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h1 : ‖baseV‖ ^ 2 ≤ Dval ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          exact (le_mul_of_one_le_left (real_inner_self_nonneg) hlam).trans hpoin
        exact (le_of_sq_le_sq h1 hD_nn).trans (le_mul_of_one_le_left hD_nn hK1)
      · let M1 : ℝ → ℝ := fun t => 6 * Lz ^ (-(1 / 2 : ℝ)) * μ * v_LinfLinf * normGradL2Pipe Lz (w t)
        let M2 : ℝ → ℝ := fun t => 3 * Lz ^ (-(1 / 2 : ℝ)) * pipeAgmonNoWallConst Lz * dtv_LinfL2 *
          geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s)) t
        let M3 : ℝ → ℝ := fun t => 3 * Lz ^ (-(1 / 2 : ℝ)) * v_LinfLinf * normGradL2Pipe Lz (dtW t)
        let M4 : ℝ → ℝ := fun t => 13 * c0 * ν * E0h *
          (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t)))
        have hM1 : MemLp M1 2 (volume.restrict (Ioo (0 : ℝ) T)) := hw_G_mem.const_mul _
        have hM2 : MemLp M2 2 (volume.restrict (Ioo (0 : ℝ) T)) := hgeom_mem.const_mul _
        have hM3 : MemLp M3 2 (volume.restrict (Ioo (0 : ℝ) T)) := hgrad_dtW_mem.const_mul _
        have hM4 : MemLp M4 2 (volume.restrict (Ioo (0 : ℝ) T)) := hBh_mem.const_mul _
        have hslice_src : ∀ t ∈ Ioo b c,
            normL2Disk (fun y => source_cl (t, y)) ≤ M1 t + M2 t + M3 t + M4 t := by
          intro t ht
          have htT : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans ht.1, ht.2.trans_le hc⟩
          have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨htT.1, htT.2.trans hT.2⟩
          have hfh_m : MemLp (fun y => fh_t_cl (t, y)) 2 diskMeasure :=
            disk_memLp_two (hfht_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨htm, hy⟩)
          have hBh_m : MemLp (fun y => α • Bh_cl (t, y)) 2 diskMeasure :=
            (disk_memLp_two (hBh_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨htm, hy⟩)).const_smul α
          have htri := normL2Disk_add_le' hfh_m hBh_m
          have hfh_bd := rollTime_source_fluct_slice hL hμ hα hc0μ hs hT htT hdtW_bdd (hfl_inf_all t htT)
          have hBh_bd : normL2Disk (fun y => α • Bh_cl (t, y)) ≤ M4 t := by
            rw [disk_norm_smul hα]
            have hae : (fun y => Bh_cl (t, y)) =ᵐ[diskMeasure]
                fun y => ∑ i : Fin 2, zeroModeHoriz Lz (u t) y i • partial2 i (W t) y := by
              filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hBh_eq t htm y hy
            rw [normL2Disk_congr_ae hae]
            have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
              hm_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
            have hadv := disk_advect_L2_le hm_t (fun y hy => (hwall t htm y hy).1) (hW_slice_sm t htm)
            have hm_H1 : normH1Disk (zeroModeHoriz Lz (u t)) ≤ E0h :=
              (le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_exp (mul_nonneg hα htT.1.le))).trans
                ((zeroRollEnergy_properties hL hν hc0.le hs).2.2.1 T hT t (Ioo_subset_Icc_self htT))
            have hW_H2 : normH2Disk (W t) = Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t)) :=
              (disk_weight_norms hm_t (Real.exp_pos _).le).2.2
            rw [hW_H2] at hadv
            have h1 := hadv.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_H1 (by norm_num))
              (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)))
            exact (mul_le_mul_of_nonneg_left h1 hα).trans_eq (by dsimp only [M4, α]; ring)
          exact htri.trans (add_le_add hfh_bd hBh_bd)
        have hsrc_le := mkDiskVec_norm_le_of_slice hsrc_c hb.le hc (((hM1.add hM2).add hM3).add hM4) hslice_src
        have htri_t := (timeL2_add_le ((hM1.add hM2).add hM3) hM4).trans
          (add_le_add ((timeL2_add_le (hM1.add hM2) hM3).trans
            (add_le_add (timeL2_add_le hM1 hM2) le_rfl)) le_rfl)
        have hv_nn : 0 ≤ v_LinfLinf := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
        have hdt_nn : 0 ≤ dtv_LinfL2 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
        have hLz_nn : 0 ≤ Lz ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL.le _
        have hdv_nn : 0 ≤ dv_L2Linf := mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        have hM1_bd : timeL2 T M1 ≤ K * (μ * (v_LinfLinf * gradv_L2L2)) := by
          dsimp only [M1]
          rw [timeL2_const_mul (by positivity)]
          calc 6 * Lz ^ (-(1 / 2 : ℝ)) * μ * v_LinfLinf * gradv_L2L2
              = (6 * Lz ^ (-(1 / 2 : ℝ))) * (μ * (v_LinfLinf * gradv_L2L2)) := by ring
            _ ≤ K * (μ * (v_LinfLinf * gradv_L2L2)) :=
                mul_le_mul_of_nonneg_right hK_Lz (mul_nonneg hμ.le (mul_nonneg hv_nn ENNReal.toReal_nonneg))
        have hM2_bd : timeL2 T M2 ≤ K * (dtv_LinfL2 * dv_L2Linf) := by
          dsimp only [M2]
          rw [timeL2_const_mul (by have := pipeAgmonNoWallConst_pos hL; positivity)]
          have hgb : timeL2 T (geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s))) ≤ dv_L2Linf := by
            refine hgeom_bd.trans_eq ?_
            dsimp only [dv_L2Linf, v_L2H2]
            rw [Real.sqrt_mul (show 0 ≤ timeL2 T (fun s => normH2Pipe Lz (w s)) from ENNReal.toReal_nonneg),
              Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
          have hcoef : 3 * Lz ^ (-(1 / 2 : ℝ)) * pipeAgmonNoWallConst Lz ≤ K := by
            have := pipeAgmonNoWallConst_pos hL; linarith [mul_nonneg hLz_nn this.le]
          calc 3 * Lz ^ (-(1 / 2 : ℝ)) * pipeAgmonNoWallConst Lz * dtv_LinfL2 *
                timeL2 T (geomTime (fun s => normH2Pipe Lz (w s)) (fun s => normH3Pipe Lz (w s)))
              ≤ (3 * Lz ^ (-(1 / 2 : ℝ)) * pipeAgmonNoWallConst Lz) * (dtv_LinfL2 * dv_L2Linf) := by
                rw [mul_assoc (3 * Lz ^ (-(1 / 2 : ℝ)) * pipeAgmonNoWallConst Lz)]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgb hdt_nn)
                  (by have := pipeAgmonNoWallConst_pos hL; positivity)
            _ ≤ K * (dtv_LinfL2 * dv_L2Linf) :=
                mul_le_mul_of_nonneg_right hcoef (mul_nonneg hdt_nn hdv_nn)
        have hM3_bd : timeL2 T M3 ≤ K * (v_LinfLinf * grad_dtv_L2) := by
          dsimp only [M3]
          rw [timeL2_const_mul (by positivity)]
          have hcoef : 3 * Lz ^ (-(1 / 2 : ℝ)) ≤ K := by linarith
          calc 3 * Lz ^ (-(1 / 2 : ℝ)) * v_LinfLinf * grad_dtv_L2
              = (3 * Lz ^ (-(1 / 2 : ℝ))) * (v_LinfLinf * grad_dtv_L2) := by ring
            _ ≤ K * (v_LinfLinf * grad_dtv_L2) :=
                mul_le_mul_of_nonneg_right hcoef (mul_nonneg hv_nn ENNReal.toReal_nonneg)
        have hM4_bd : timeL2 T M4 ≤ K * (c0 * ν ^ (1 / 2 : ℝ) * E0h ^ 2) := by
          dsimp only [M4]
          rw [timeL2_const_mul (by positivity)]
          have hν_pow : ν * ν ^ (-(1 / 2 : ℝ)) = ν ^ (1 / 2 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one ν]
            rw [← Real.rpow_add hν]; norm_num
          calc 13 * c0 * ν * E0h * timeL2 T (fun s => Real.exp (α * s) * normH2Disk (zeroModeHoriz Lz (u s)))
              ≤ 13 * c0 * ν * E0h * (ν ^ (-(1 / 2 : ℝ)) * E0h) :=
                mul_le_mul_of_nonneg_left hBh_timeL2 (by positivity)
            _ = 13 * (c0 * (ν * ν ^ (-(1 / 2 : ℝ))) * E0h ^ 2) := by ring
            _ = 13 * (c0 * ν ^ (1 / 2 : ℝ) * E0h ^ 2) := by rw [hν_pow]
            _ ≤ K * (c0 * ν ^ (1 / 2 : ℝ) * E0h ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hcomb := hsrc_le.trans (htri_t.trans (add_le_add (add_le_add (add_le_add hM1_bd hM2_bd) hM3_bd) hM4_bd))
        exact hcomb.trans_eq (by ring)
      · rw [norm_zero]; positivity
      · rw [mkDiskVec_inner hfb_c hQ_c, hD_sq]
        have hint_l : IntegrableOn (fun t => ∫ y in Disk, inner ℝ (feedback_cl (t, y)) (Q_cl (t, y))) (Ioo b c) := by
          have hp : Integrable (fun p : ℝ × Space2 => inner ℝ (feedback_cl p) (Q_cl p))
              ((volume.restrict (Ioo b c)).prod (volume.restrict Disk)) := by
            rw [Measure.prod_restrict]
            exact ((hfb_c.inner hQ_c).integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
              (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)
          exact hp.integral_prod_left
        have hint_r : IntegrableOn (fun t => K * E0h * normGradL2Disk (q t) ^ 2) (Ioo b c) := by
          have hm := (memLp_two_iff_integrable_sq_norm hq_grad_mem.aestronglyMeasurable).mp hq_grad_mem
          exact ((IntegrableOn.mono_set hm (Ioo_subset_Ioo hb.le hc)).congr
            (ae_of_all _ fun t => by simp [Real.norm_eq_abs]; rfl)).const_mul (K * E0h)
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun t ht => ?_
        have htT : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans ht.1, ht.2.trans_le hc⟩
        have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨htT.1, htT.2.trans hT.2⟩
        have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
          hm_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
        have hrew : (∫ y in Disk, inner ℝ (feedback_cl (t, y)) (Q_cl (t, y))) =
            ∫ y in Disk, inner ℝ (-(∑ i : Fin 2, Q_cl (t, y) i • partial2 i (zeroModeHoriz Lz (u t)) y)) (Q_cl (t, y)) := by
          refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
          congr 1; dsimp only [feedback_cl]; rw [Finset.smul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [DW_cl]
          rw [diskSpaceD_eq_partial2 hW_sm htm hy i]
          have hdm : partial2 i (W t) y = Real.exp (α * t) • partial2 i (zeroModeHoriz Lz (u t)) y := by
            have hd := ((hm_t.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hy)).differentiableAt (by simp)
            unfold partial2 W
            erw [fderiv_fun_const_smul hd (Real.exp (α * t))]; rfl
          rw [hdm, smul_comm (Real.exp (-(α * t))) (Q_cl (t, y) i), smul_smul, smul_smul,
            mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rw [hrew]
        have hfb_t := disk_rollTime_feedback_slice hm_t (hQ_slice_sm t htm) (hQ_div_wall t htm).2 hlam
        have hQ_ae : q t =ᵐ[diskMeasure] fun y => Q_cl (t, y) := by
          filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (hQ_eq t htm y hy).symm
        rw [← normGradL2Disk_congr_ae hQ_ae] at hfb_t
        have hm_g : normGradL2Disk (zeroModeHoriz Lz (u t)) ≤ E0h :=
          (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans
            ((le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_exp (mul_nonneg hα htT.1.le))).trans
              ((zeroRollEnergy_properties hL hν hc0.le hs).2.2.1 T hT t (Ioo_subset_Icc_self htT)))
        refine hfb_t.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        have h2K : (2 : ℝ) ≤ K := by linarith
        exact mul_le_mul h2K hm_g (Real.sqrt_nonneg _) (by linarith)
      · exact le_mul_of_one_le_left hD_nn hK1
  let a0 := ν * normH3Pipe Lz u_in + normH3Pipe Lz u_in ^ 2
  have ha0_nn : 0 ≤ a0 := add_nonneg (mul_nonneg hν.le (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hq_init_K : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 (min δ T), normL2Disk (q t) ≤ K * a0 + ε := by
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := hq_init ε hε
    exact ⟨δ, hδ, fun t ht => (hclose t ht).trans
      (add_le_add (mul_le_mul_of_nonneg_right hK_init ha0_nn) le_rfl)⟩
  let b_t_raw : ℕ → ℝ := fun j => T / (j + 2 : ℝ)
  have hb_t_mem : ∀ j, b_t_raw j ∈ Ioo 0 T := fun j =>
    ⟨div_pos hT.1 (by positivity), (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hT.1])⟩
  have hb_t_lim : Tendsto b_t_raw atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => T * ((j : ℝ) + 2)⁻¹) atTop (𝓝 (T * 0)) :=
      tendsto_const_nhds.mul ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    simpa [b_t_raw, div_eq_mul_inv] using h1
  obtain ⟨σ_t, i_t, hσ_t, hi_t_le, hi_t_lim⟩ := initial_subseq_of_lim_bound hT.1
    (fun _ _ => ENNReal.toReal_nonneg) hq_bdd hq_init_K hb_t_mem hb_t_lim
  have ht_choice (j : ℕ) := mkSample (b_t_raw (σ_t j)) T (hb_t_mem (σ_t j)).1 (hb_t_mem (σ_t j)).2 le_rfl
  let t_seq : ℕ → DiskSample ν c0 := fun j => (ht_choice j).choose
  have hc_s_ex (j : ℕ) : ∃ c ∈ Ioo 0 T, A_q - 1 / (j + 1 : ℝ) < normL2Disk (q c) ^ 2 := by
    have hne : ((fun t => normL2Disk (q t) ^ 2) '' Ioo 0 T).Nonempty :=
      (nonempty_Ioo.mpr hT.1).image _
    obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show A_q - 1 / (j + 1 : ℝ) < A_q by
      have : (0 : ℝ) < 1 / (j + 1 : ℝ) := by positivity
      linarith)
    exact ⟨c, hc, hlt⟩
  let c_s_raw : ℕ → ℝ := fun j => (hc_s_ex j).choose
  have hc_s_mem : ∀ j, c_s_raw j ∈ Ioo 0 T := fun j => (hc_s_ex j).choose_spec.1
  have hc_s_lim : Tendsto (fun j => normL2Disk (q (c_s_raw j)) ^ 2) atTop (𝓝 A_q) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j : ℕ => A_q - 1 / (j + 1 : ℝ))
      (h := fun _ => A_q) ?_ tendsto_const_nhds (fun j => (hc_s_ex j).choose_spec.2.le)
      (fun j => le_csSup hq_sq_bdd (mem_image_of_mem _ (hc_s_mem j)))
    have h0 : Tendsto (fun j : ℕ => A_q - 1 / ((j : ℝ) + 1)) atTop (𝓝 (A_q - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [sub_zero] at h0
  let b_s_raw : ℕ → ℝ := fun j => min (c_s_raw j / 2) (b_t_raw j)
  have hb_s_mem : ∀ j, b_s_raw j ∈ Ioo 0 T := fun j =>
    ⟨lt_min (half_pos (hc_s_mem j).1) (hb_t_mem j).1, (min_le_right _ _).trans_lt (hb_t_mem j).2⟩
  have hb_s_lt : ∀ j, b_s_raw j < c_s_raw j := fun j =>
    (min_le_left _ _).trans_lt (half_lt_self (hc_s_mem j).1)
  have hb_s_lim : Tendsto b_s_raw atTop (𝓝 0) :=
    squeeze_zero (fun j => (hb_s_mem j).1.le) (fun j => min_le_right _ _) hb_t_lim
  obtain ⟨σ_s, i_s, hσ_s, hi_s_le, hi_s_lim⟩ := initial_subseq_of_lim_bound hT.1
    (fun _ _ => ENNReal.toReal_nonneg) hq_bdd hq_init_K hb_s_mem hb_s_lim
  have hs_choice (j : ℕ) := mkSample (b_s_raw (σ_s j)) (c_s_raw (σ_s j))
    (hb_s_mem (σ_s j)).1 (hb_s_lt (σ_s j)) (hc_s_mem (σ_s j)).2.le
  let s_seq : ℕ → DiskSample ν c0 := fun j => (hs_choice j).choose
  refine ⟨s_seq, t_seq, A_q, Z_q, ?_, ?_, ?_, ?_⟩
  · have heq : (fun j => (s_seq j).final ^ 2) = fun j => normL2Disk (q (c_s_raw (σ_s j))) ^ 2 :=
      funext fun j => by rw [(hs_choice j).choose_spec.2.1]
    rw [heq]
    exact hc_s_lim.comp hσ_s.tendsto_atTop
  · have heq : (fun j => (t_seq j).D ^ 2) =
        fun j => ∫ τ in Ioo (b_t_raw (σ_t j)) T, normGradL2Disk (q τ) ^ 2 :=
      funext fun j => (ht_choice j).choose_spec.2.2.1
    rw [heq]
    have hZ_eq : Z_q = ∫ τ in Ioo 0 T, normGradL2Disk (q τ) ^ 2 := timeL2_sq_eq_integral hq_grad_mem
    rw [hZ_eq]
    have hint_g : IntegrableOn (fun τ => normGradL2Disk (q τ) ^ 2) (Ioo 0 T) :=
      ((memLp_two_iff_integrable_sq_norm hq_grad_mem.aestronglyMeasurable).mp hq_grad_mem).congr
        (ae_of_all _ fun τ => by simp [Real.norm_eq_abs]; rfl)
    exact tendsto_integral_Ioo_left hint_g (fun j => hb_t_mem (σ_t j))
      (hb_t_lim.comp hσ_t.tendsto_atTop)
  · dsimp only [U₀]
    rw [Real.sq_sqrt (add_nonneg hAq_nn (mul_nonneg hν.le (sq_nonneg _)))]
    have h1 : (1 : ℝ) ≤ 2 * K ^ 2 := by nlinarith [hK1]
    exact le_mul_of_one_le_left (add_nonneg hAq_nn (mul_nonneg hν.le (sq_nonneg _))) h1
  · intro w_seq hw_seq
    rcases hw_seq with rfl | rfl
    · refine ⟨i_s, hi_s_le, ?_, fun j => (hs_choice j).choose_spec.2.2.2⟩
      have heq : (fun j => (s_seq j).initial ^ 2) = fun j => normL2Disk (q (b_s_raw (σ_s j))) ^ 2 :=
        funext fun j => by rw [(hs_choice j).choose_spec.1]
      rw [heq]; exact hi_s_lim
    · refine ⟨i_t, hi_t_le, ?_, fun j => (ht_choice j).choose_spec.2.2.2⟩
      have heq : (fun j => (t_seq j).initial ^ 2) = fun j => normL2Disk (q (b_t_raw (σ_t j))) ^ 2 :=
        funext fun j => by rw [(ht_choice j).choose_spec.1]
      rw [heq]; exact hi_t_lim

/-! ## Section 4: `.streakGradient` `DiskTests` Builder -/

/-- `ZeroStreakTrace` implies `lap2RClosed (zeroModeAxial Lz (u t)) = 0` on `∂D`. -/
private lemma zeroStreakTrace_lap2RClosed_wall {Lz ν Tmax : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (htrace : ZeroStreakTrace Lz Tmax u)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) {x : Space2} (hx : radSq2 x = 1) :
    lap2RClosed (zeroModeAxial Lz (u t)) x = 0 := by
  obtain ⟨_, hz_sm, _⟩ := disk_mean_smooth hL hs
  have hzt : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
    hz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hlap_sm : ContDiffOn ℝ ∞ (lap2RClosed (zeroModeAxial Lz (u t))) ClosedDisk :=
    lap2RClosed_contDiffOn hzt
  obtain ⟨hseq, hmem_d⟩ := closedDisk_radial_seq x hx.le
  have hL1 : Tendsto (fun n : ℕ => lap2RClosed (zeroModeAxial Lz (u t)) ((1 - (1 : ℝ) / ((n : ℝ) + 2)) • x))
      atTop (𝓝 (lap2RClosed (zeroModeAxial Lz (u t)) x)) :=
    (hlap_sm.continuousOn x hx.le).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
        (Eventually.of_forall fun n => disk_sub_closed (hmem_d n)))
  have hL2 : Tendsto (fun n : ℕ => lap2R (zeroModeAxial Lz (u t)) ((1 - (1 : ℝ) / ((n : ℝ) + 2)) • x))
      atTop (𝓝 0) :=
    (htrace t ht x hx).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
        (Eventually.of_forall hmem_d))
  exact tendsto_nhds_unique hL1 (hL2.congr fun n => (lap2RClosed_eq (hmem_d n)).symm)

/-- Green's identity on the disk: if `ψ = 0` on `∂D`, then
`∫_D ⟨∇φ, -∇ψ⟩ = ∫_D (Δφ) * ψ`. -/
private lemma disk_grad_neg_grad_eq_lap {φ ψ : Space2 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    (hψ : ContDiffOn ℝ ∞ ψ ClosedDisk) (hψw : ∀ y : Space2, radSq2 y = 1 → ψ y = 0) :
    ∫ y in Disk, inner ℝ (grad2R φ y) (-grad2R ψ y) = ∫ y in Disk, lap2R φ y * ψ y := by
  let V : Space2 → Space2 := fun y => ψ y • grad2RClosed φ y
  have hV : ContDiffOn ℝ ∞ V ClosedDisk := hψ.smul (grad2RClosed_contDiffOn hφ)
  have hdiv0 : ∫ y in Disk, div2R V y = 0 := by
    rw [disk_div_theorem hV]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro θ _
    have hw1 : ψ (diskPt 1 θ) = 0 := hψw _ (by
      change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1
      nlinarith [Real.sin_sq_add_cos_sq θ])
    simp [V, hw1]
  have hdiv_eq : ∀ y ∈ Disk, div2R V y = inner ℝ (grad2R φ y) (grad2R ψ y) + lap2R φ y * ψ y := by
    intro y hy
    have hnb := disk_isOpen.mem_nhds hy
    have hψ_d := ((hψ.mono disk_sub_closed).contDiffAt hnb).differentiableAt (by simp)
    have hφ1_d (i : Fin 2) : DifferentiableAt ℝ (diskD i φ) y :=
      (((diskD_contDiffOn hφ i).mono disk_sub_closed).contDiffAt hnb).differentiableAt (by simp)
    have hterm (i : Fin 2) : partial2 i (fun z => V z i) y =
        partial2 i ψ y * partial2 i φ y + ψ y * partial2 i (partial2 i φ) y := by
      have he : (fun z => V z i) = fun z => ψ z * diskD i φ z := by
        funext z; fin_cases i <;> simp [V, grad2RClosed, mkSpace2]
      have hev : diskD i φ =ᶠ[𝓝 y] partial2 i φ := by
        filter_upwards [hnb] with z hz using diskD_eq_partial2 hz i
      rw [he]
      have hfd : partial2 i (fun z => ψ z * diskD i φ z) y =
          ψ y * partial2 i (diskD i φ) y + diskD i φ y * partial2 i ψ y := by
        unfold partial2
        rw [fderiv_fun_mul hψ_d (hφ1_d i)]
        simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hfd, diskD_eq_partial2 hy i]
      have h2 : partial2 i (diskD i φ) y = partial2 i (partial2 i φ) y :=
        congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hev.fderiv_eq
      rw [h2]; ring
    unfold div2R lap2R
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hterm 0, hterm 1, PiLp.inner_apply, Fin.sum_univ_two]
    simp [grad2R, mkSpace2]; ring
  have hi1 : Integrable (fun y => inner ℝ (grad2RClosed φ y) (grad2RClosed ψ y)) diskMeasure :=
    continuous_disk_integrable ((grad2RClosed_contDiffOn hφ).continuousOn.inner
      (grad2RClosed_contDiffOn hψ).continuousOn)
  have hi2 : Integrable (fun y => lap2RClosed φ y * ψ y) diskMeasure :=
    continuous_disk_integrable ((lap2RClosed_contDiffOn hφ).continuousOn.mul hψ.continuousOn)
  have hsum : (∫ y in Disk, (inner ℝ (grad2RClosed φ y) (grad2RClosed ψ y) + lap2RClosed φ y * ψ y)) = 0 := by
    refine (setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_).trans hdiv0
    rw [grad2RClosed_eq hy, grad2RClosed_eq hy, lap2RClosed_eq hy, ← hdiv_eq y hy]
  change (∫ y, (inner ℝ (grad2RClosed φ y) (grad2RClosed ψ y) + lap2RClosed φ y * ψ y) ∂diskMeasure) = 0 at hsum
  rw [integral_add hi1 hi2] at hsum
  have hlhs : (∫ y in Disk, inner ℝ (grad2R φ y) (-grad2R ψ y)) =
      -(∫ y in Disk, inner ℝ (grad2RClosed φ y) (grad2RClosed ψ y)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
    rw [grad2RClosed_eq hy, grad2RClosed_eq hy, inner_neg_right]
  have hrhs : (∫ y in Disk, lap2R φ y * ψ y) = ∫ y in Disk, lap2RClosed φ y * ψ y :=
    setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => by rw [lap2RClosed_eq hy]
  rw [hlhs, hrhs]
  change (∫ y in Disk, inner ℝ (grad2RClosed φ y) (grad2RClosed ψ y)) +
    (∫ y in Disk, lap2RClosed φ y * ψ y) = 0 at hsum
  linarith only [hsum]

/-- Positive-scalar scaling of `normH3Disk` on smooth scalar functions. -/
private lemma normH3Disk_smul_scalar {c : ℝ} (hc : 0 < c) {f : Space2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normH3Disk (fun y => c * f y) = c * normH3Disk f := by
  have hcf : ContDiffOn ℝ ∞ (fun y => c * f y) ClosedDisk := contDiffOn_const.mul hf
  have hwd1 (k : Fin 2) : weakDerivDisk k (fun y => c * f y) =ᵐ[diskMeasure]
      fun y => c * diskD k f y := by
    have h1 := disk_weakDeriv_eq_ae hcf k
    filter_upwards [h1, ae_restrict_mem disk_isOpen.measurableSet] with y hy hyd
    rw [hy, ← diskD_eq_partial2 hyd k]
    exact diskD_const_smul c hyd k
  have hwd1_f (k : Fin 2) : weakDerivDisk k f =ᵐ[diskMeasure] diskD k f := by
    filter_upwards [disk_weakDeriv_eq_ae hf k, ae_restrict_mem disk_isOpen.measurableSet] with y hy hyd
    rw [hy, ← diskD_eq_partial2 hyd k]
  have hstep {g h : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g ClosedDisk) (he : h =ᵐ[diskMeasure] g)
      (i : Fin 2) : weakDerivDisk i h =ᵐ[diskMeasure] diskD i g := by
    have hcl := disk_classical_weakDeriv hg i
    have hwk : HasWeakDerivDisk i h (partial2 i g) :=
      ⟨hcl.1.ae_eq he.symm, hcl.2.1, fun φ hφ =>
        (integral_congr_ae (he.mono fun y hy => congrArg (partial2 i φ y • ·) hy)).trans
          (hcl.2.2 φ hφ)⟩
    refine (disk_weak_unique (weakDerivDisk_spec hwk) hwk).trans ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (diskD_eq_partial2 hy i).symm
  have hwd3 (i j k : Fin 2) :
      normL2Disk (weakDerivDisk i (weakDerivDisk j (weakDerivDisk k (fun y => c * f y)))) ^ 2 =
      c ^ 2 * normL2Disk (weakDerivDisk i (weakDerivDisk j (weakDerivDisk k f))) ^ 2 := by
    have h1_c := hstep (contDiffOn_const.mul (diskD_contDiffOn hf k)) (hwd1 k) j
    have h2_c := hstep (diskD_contDiffOn (contDiffOn_const.mul (diskD_contDiffOn hf k)) j) h1_c i
    have h1_f := hstep (diskD_contDiffOn hf k) (hwd1_f k) j
    have h2_f := hstep (diskD_contDiffOn (diskD_contDiffOn hf k) j) h1_f i
    have heq : diskD i (diskD j (fun y => c * diskD k f y)) =ᵐ[diskMeasure]
        fun y => c * diskD i (diskD j (diskD k f)) y := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      have hj_ev : diskD j (fun z => c * diskD k f z) =ᶠ[𝓝 y] fun z => c * diskD j (diskD k f) z := by
        filter_upwards [disk_isOpen.mem_nhds hy] with z hz
        exact diskD_const_smul c hz j
      rw [diskD_eq_partial2 hy i]
      have h3 : partial2 i (diskD j (fun z => c * diskD k f z)) y =
          partial2 i (fun z => c * diskD j (diskD k f) z) y :=
        congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hj_ev.fderiv_eq
      rw [h3, ← diskD_eq_partial2 hy i]
      exact diskD_const_smul c hy i
    rw [normL2Disk_congr_ae (h2_c.trans heq), normL2Disk_congr_ae h2_f]
    have hs : normL2Disk (fun y => c * diskD i (diskD j (diskD k f)) y) =
        c * normL2Disk (diskD i (diskD j (diskD k f))) := disk_norm_smul hc.le _
    rw [hs, mul_pow]
  have hD3 : normD3L2Disk (fun y => c * f y) ^ 2 = c ^ 2 * normD3L2Disk f ^ 2 := by
    unfold normD3L2Disk
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => hwd3 i j k
  have hH2 : normH2Disk (fun y => c * f y) = c * normH2Disk f :=
    (disk_weight_norms hf hc.le).2.2
  unfold normH3Disk
  rw [hH2, hD3, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- `normH2Pipe Lz (u 0) ≤ normH3Pipe Lz u_in` from `u 0 =ᵐ u_in` and `InH2Pipe Lz (u 0)`. -/
private lemma normH2Pipe_u0_le_H3 {Lz ν Tmax : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hu0 : InH2Pipe Lz (u 0)) :
    normH2Pipe Lz (u 0) ≤ normH3Pipe Lz u_in := by
  have hu0_eq : u 0 =ᵐ[pipeMeasure Lz] u_in := hs.2.2.1
  have hw1 (i : Fin 3) : weakDerivPipe Lz i u_in =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i (u 0) :=
    real_weakDerivPipe_eq_ae hL (weak_congr (real_weak hu0.1 i) hu0_eq EventuallyEq.rfl)
  have hw2 (i j : Fin 3) :
      weakDerivPipe Lz i (weakDerivPipe Lz j u_in) =ᵐ[pipeMeasure Lz]
        weakDerivPipe Lz i (weakDerivPipe Lz j (u 0)) :=
    real_weakDerivPipe_eq_ae hL (weak_congr (real_weak (hu0.2 j) i) (hw1 j).symm EventuallyEq.rfl)
  have heq : normH2Pipe Lz (u 0) = normH2Pipe Lz u_in := by
    unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
    congr 1; refine congrArg₂ (· + ·) ?_ ?_
    · congr 1; congr 1; refine congrArg₂ (· + ·) ?_ ?_
      · rw [normL2Pipe_congr_ae hu0_eq]
      · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [normL2Pipe_congr_ae (hw1 i)]
    · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [normL2Pipe_congr_ae (hw2 i j)]
  rw [heq]; exact normH2Pipe_le_normH3Pipe u_in

/-- Continuity of `t ↦ normH2Disk (zeroModeAxial Lz (u t))` on `Ico 0 Tmax` from `hH2_all` and `hH2_cont`. -/
private lemma zeroModeAxial_H2_continuousOn_Ico {Lz ν Tmax : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (_hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε) :
    ContinuousOn (fun t => normH2Disk (zeroModeAxial Lz (u t))) (Ico 0 Tmax) := by
  -- Package `(f, ∂₀f, ∂₁f, ∂₀∂₀f, ∂₀∂₁f, ∂₁∂₀f, ∂₁∂₁f)` as a `PiLp 2` vector of `Lp ℝ 2 diskMeasure`.
  let zJet (v : Space3 → Space3) (hv : InH2Pipe Lz v) :
      PiLp 2 (fun _ : Fin 7 => Lp ℝ 2 diskMeasure) :=
    let a := zeroModeAxial Lz v
    have h0 : MemLp a 2 diskMeasure := (zeroMode_H1_identities hL hv.1).2.1.1
    have hwk1 (j : Fin 2) := (pipe_weakDeriv_to_disk hL j (axialMeanR_hasWeakDerivPipe hL hv.1 j.castSucc)).2
    have h1 (j : Fin 2) : MemLp (weakDerivDisk j a) 2 diskMeasure :=
      (weakDerivDisk_spec (hwk1 j)).2.1
    have hwk2 (i j : Fin 2) : HasWeakDerivDisk i (weakDerivDisk j a)
        (zeroModeAxial Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc v))) := by
      have he1 := disk_weak_unique (weakDerivDisk_spec (hwk1 j)) (hwk1 j)
      have h2 := (pipe_weakDeriv_to_disk hL i (axialMeanR_hasWeakDerivPipe hL (hv.2 j.castSucc) i.castSucc)).2
      exact ⟨h2.1.ae_eq he1.symm, h2.2.1, fun φ hφ =>
        (integral_congr_ae (he1.mono fun y hy => congrArg (partial2 i φ y • ·) hy)).trans (h2.2.2 φ hφ)⟩
    have h2 (i j : Fin 2) : MemLp (weakDerivDisk i (weakDerivDisk j a)) 2 diskMeasure :=
      (weakDerivDisk_spec (hwk2 i j)).2.1
    WithLp.toLp 2 (fun k : Fin 7 => match k with
      | 0 => h0.toLp _
      | 1 => (h1 0).toLp _
      | 2 => (h1 1).toLp _
      | 3 => (h2 0 0).toLp _
      | 4 => (h2 0 1).toLp _
      | 5 => (h2 1 0).toLp _
      | 6 => (h2 1 1).toLp _)
  have hzJet_norm (v : Space3 → Space3) (hv : InH2Pipe Lz v) :
      ‖zJet v hv‖ = normH2Disk (zeroModeAxial Lz v) := by
    have hsq : ‖zJet v hv‖ ^ 2 = normH2Disk (zeroModeAxial Lz v) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      unfold normH2Disk normH1Disk normGradL2Disk normHessL2Disk
      simp (disch := positivity) only [Real.sq_sqrt, Fin.sum_univ_two, Fin.sum_univ_seven,
        zJet, Lp.norm_toLp]
      change normL2Disk _ ^ 2 + normL2Disk _ ^ 2 + normL2Disk _ ^ 2 + normL2Disk _ ^ 2 +
        normL2Disk _ ^ 2 + normL2Disk _ ^ 2 + normL2Disk _ ^ 2 = _
      ring
    exact le_antisymm
      (le_of_sq_le_sq hsq.le (Real.sqrt_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  -- Continuity at any `t0 ∈ Ico 0 Tmax` via `hH2_cont`.
  intro t0 ht0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hpos : 0 < Lz ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL _
  obtain ⟨δ, hδ, hclose⟩ := hH2_cont t0 ht0.1 ht0.2 (ε / Lz ^ (-(1 / 2 : ℝ))) (div_pos hε hpos)
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hu_t := hH2_all t ht.1 ht.2
  have hu_0 := hH2_all t0 ht0.1 ht0.2
  have hsub_H2 : InH2Pipe Lz (fun x => u t x - u t0 x) := by
    have hd1 (i : Fin 3) : HasWeakDerivPipe Lz i (fun x => u t x - u t0 x)
        (fun x => weakDerivPipe Lz i (u t) x - weakDerivPipe Lz i (u t0) x) :=
      hasWeakDerivPipe_sub (real_weak hu_t.1 i) (real_weak hu_0.1 i)
    refine ⟨⟨hu_t.1.1.sub hu_0.1.1, fun i => ⟨_, hd1 i⟩⟩, fun j => ?_⟩
    have hej := real_weakDerivPipe_eq_ae hL (hd1 j)
    refine ⟨((real_weak hu_t.1 j).2.1.sub (real_weak hu_0.1 j).2.1).ae_eq hej.symm, fun i => ?_⟩
    exact ⟨_, weak_congr (hasWeakDerivPipe_sub (real_weak (hu_t.2 j) i) (real_weak (hu_0.2 j) i))
      hej.symm EventuallyEq.rfl⟩
  have hsub_jet : zJet (u t) hu_t - zJet (u t0) hu_0 = zJet (fun x => u t x - u t0 x) hsub_H2 := by
    have hmean_sub (f g : Space3 → Space3) (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
        (fun y => zeroModeAxial Lz f y - zeroModeAxial Lz g y) =ᵐ[diskMeasure]
          zeroModeAxial Lz (fun x => f x - g x) := by
      have hmp := pipe_preserving Lz
      let eD : Horizontal ≃ᵐ Space2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
      have hmpD : MeasurePreserving eD (volume.restrict splitDisk) diskMeasure := by
        have h1 : MeasurePreserving eD volume volume :=
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _
        have hpre : eD ⁻¹' Disk = splitDisk := by ext xh; rfl
        rw [← hpre]; exact h1.restrict_preimage_emb eD.measurableEmbedding Disk
      have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
      have hline {v : Space3 → Space3} (hv : MemLp v 2 (pipeMeasure Lz)) :
          ∀ᵐ y ∂diskMeasure, IntegrableOn (fun z => v (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz) := by
        have hi := hv.integrable one_le_two
        have hprod := (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
        filter_upwards [hmpD.symm.quasiMeasurePreserving.ae hprod.prod_right_ae] with y hy
        exact hy.congr (ae_of_all _ fun z => by simp [Function.comp_apply, assemble_point, mkSpace3, eD])
      filter_upwards [hline hf, hline hg] with y hfy hgy
      change (Lz⁻¹ • ∫ z in Ioo 0 Lz, f (mkSpace3 (y 0) (y 1) z)) 2 -
        (Lz⁻¹ • ∫ z in Ioo 0 Lz, g (mkSpace3 (y 0) (y 1) z)) 2 =
        (Lz⁻¹ • ∫ z in Ioo 0 Lz, (f (mkSpace3 (y 0) (y 1) z) - g (mkSpace3 (y 0) (y 1) z))) 2
      rw [integral_sub hfy hgy, smul_sub]; rfl
    have hwd1_eq (v : Space3 → Space3) (hv : InH2Pipe Lz v) (j : Fin 2) :
        weakDerivDisk j (zeroModeAxial Lz v) =ᵐ[diskMeasure]
          zeroModeAxial Lz (weakDerivPipe Lz j.castSucc v) := by
      have hwk := (pipe_weakDeriv_to_disk hL j (axialMeanR_hasWeakDerivPipe hL hv.1 j.castSucc)).2
      exact disk_weak_unique (weakDerivDisk_spec hwk) hwk
    have hwd2_eq (v : Space3 → Space3) (hv : InH2Pipe Lz v) (i j : Fin 2) :
        weakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz v)) =ᵐ[diskMeasure]
          zeroModeAxial Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc v)) := by
      have h1 := hwd1_eq v hv j
      have h2 := (pipe_weakDeriv_to_disk hL i (axialMeanR_hasWeakDerivPipe hL (hv.2 j.castSucc) i.castSucc)).2
      have hwk : HasWeakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz v))
          (zeroModeAxial Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc v))) :=
        ⟨h2.1.ae_eq h1.symm, h2.2.1, fun φ hφ =>
          (integral_congr_ae (h1.mono fun y hy => congrArg (partial2 i φ y • ·) hy)).trans (h2.2.2 φ hφ)⟩
      exact disk_weak_unique (weakDerivDisk_spec hwk) hwk
    have hpipe_d1 (j : Fin 3) :
        weakDerivPipe Lz j (fun x => u t x - u t0 x) =ᵐ[pipeMeasure Lz]
          fun x => weakDerivPipe Lz j (u t) x - weakDerivPipe Lz j (u t0) x :=
      real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_sub (real_weak hu_t.1 j) (real_weak hu_0.1 j))
    have hpipe_d2 (i j : Fin 3) :
        weakDerivPipe Lz i (weakDerivPipe Lz j (fun x => u t x - u t0 x)) =ᵐ[pipeMeasure Lz]
          fun x => weakDerivPipe Lz i (weakDerivPipe Lz j (u t)) x -
            weakDerivPipe Lz i (weakDerivPipe Lz j (u t0)) x :=
      real_weakDerivPipe_eq_ae hL (weak_congr
        (hasWeakDerivPipe_sub (real_weak (hu_t.2 j) i) (real_weak (hu_0.2 j) i))
        (hpipe_d1 j).symm EventuallyEq.rfl)
    have hmean_congr {f g : Space3 → Space3} (hf : MemLp f 2 (pipeMeasure Lz))
        (hg : MemLp g 2 (pipeMeasure Lz)) (he : f =ᵐ[pipeMeasure Lz] g) :
        zeroModeAxial Lz f =ᵐ[diskMeasure] zeroModeAxial Lz g := by
      have hf_z : MemLp (zeroModeAxial Lz f) 2 diskMeasure :=
        (pipe_disk_fubini_memLp hL (g := zeroModeAxial Lz f)
          ((axialCLM.comp_memLp' (axialMeanR_memLp_and_norm_le hL hf).1).ae_eq
            (ae_of_all _ fun _ => rfl))).1
      have hg_z : MemLp (zeroModeAxial Lz g) 2 diskMeasure :=
        (pipe_disk_fubini_memLp hL (g := zeroModeAxial Lz g)
          ((axialCLM.comp_memLp' (axialMeanR_memLp_and_norm_le hL hg).1).ae_eq
            (ae_of_all _ fun _ => rfl))).1
      have hsub_m : MemLp (fun y => zeroModeAxial Lz f y - zeroModeAxial Lz g y) 2 diskMeasure :=
        hf_z.sub hg_z
      have h0 : normL2Pipe Lz (fun x => f x - g x) = 0 := by
        rw [normL2Pipe_congr_ae (he.mono fun x hx => show f x - g x = (0 : Space3) from sub_eq_zero.mpr hx)]
        unfold normL2Pipe normLpPipe; simp
      have h1 : normL2Disk (zeroModeAxial Lz (fun x => f x - g x)) ≤
          Lz ^ (-(1 / 2 : ℝ)) * normL2Pipe Lz (fun x => f x - g x) :=
        (disk_norm_axialMeanR_le hL (hf.sub hg)).2
      rw [h0, mul_zero] at h1
      have h2 : normL2Disk (fun y => zeroModeAxial Lz f y - zeroModeAxial Lz g y) = 0 :=
        le_antisymm ((normL2Disk_congr_ae (hmean_sub f g hf hg)).le.trans h1) ENNReal.toReal_nonneg
      have hlp0 : hsub_m.toLp (fun y => zeroModeAxial Lz f y - zeroModeAxial Lz g y) = 0 :=
        norm_eq_zero.mp ((Lp.norm_toLp _ hsub_m).trans h2)
      filter_upwards [hsub_m.coeFn_toLp, Lp.coeFn_zero ℝ 2 diskMeasure] with y hy1 hy0
      rw [hlp0] at hy1
      exact sub_eq_zero.mp (hy1.symm.trans hy0)
    have hcomp_eq {a b c : Space2 → ℝ} {ha : MemLp a 2 diskMeasure} {hb : MemLp b 2 diskMeasure}
        {hc : MemLp c 2 diskMeasure} (he : (fun y => a y - b y) =ᵐ[diskMeasure] c) :
        ha.toLp a - hb.toLp b = hc.toLp c := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (ha.toLp a) (hb.toLp b), ha.coeFn_toLp, hb.coeFn_toLp,
        hc.coeFn_toLp, he] with y hsub' ha' hb' hc' he'
      rw [hsub', Pi.sub_apply, ha', hb', hc', he']
    have hd1_sub (j : Fin 2) :
        (fun y => weakDerivDisk j (zeroModeAxial Lz (u t)) y -
          weakDerivDisk j (zeroModeAxial Lz (u t0)) y) =ᵐ[diskMeasure]
        weakDerivDisk j (zeroModeAxial Lz (fun x => u t x - u t0 x)) := by
      have hA := (hwd1_eq (u t) hu_t j).sub (hwd1_eq (u t0) hu_0 j)
      have hB := hmean_sub (weakDerivPipe Lz j.castSucc (u t)) (weakDerivPipe Lz j.castSucc (u t0))
        (real_weak hu_t.1 j.castSucc).2.1 (real_weak hu_0.1 j.castSucc).2.1
      have hC := hmean_congr ((real_weak hu_t.1 j.castSucc).2.1.sub (real_weak hu_0.1 j.castSucc).2.1)
        (real_weak hsub_H2.1 j.castSucc).2.1 (hpipe_d1 j.castSucc).symm
      exact (hA.trans hB).trans (hC.trans (hwd1_eq _ hsub_H2 j).symm)
    have hd2_sub (i j : Fin 2) :
        (fun y => weakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz (u t))) y -
          weakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz (u t0))) y) =ᵐ[diskMeasure]
        weakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz (fun x => u t x - u t0 x))) := by
      have hA := (hwd2_eq (u t) hu_t i j).sub (hwd2_eq (u t0) hu_0 i j)
      have hB := hmean_sub
        (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc (u t)))
        (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc (u t0)))
        (real_weak (hu_t.2 j.castSucc) i.castSucc).2.1 (real_weak (hu_0.2 j.castSucc) i.castSucc).2.1
      have hC := hmean_congr
        ((real_weak (hu_t.2 j.castSucc) i.castSucc).2.1.sub (real_weak (hu_0.2 j.castSucc) i.castSucc).2.1)
        (real_weak (hsub_H2.2 j.castSucc) i.castSucc).2.1 (hpipe_d2 i.castSucc j.castSucc).symm
      exact (hA.trans hB).trans (hC.trans (hwd2_eq _ hsub_H2 i j).symm)
    apply PiLp.ext
    intro k
    fin_cases k <;> dsimp only [zJet, PiLp.sub_apply]
    · exact hcomp_eq (hmean_sub (u t) (u t0) hu_t.1.1 hu_0.1.1)
    · exact hcomp_eq (hd1_sub 0)
    · exact hcomp_eq (hd1_sub 1)
    · exact hcomp_eq (hd2_sub 0 0)
    · exact hcomp_eq (hd2_sub 0 1)
    · exact hcomp_eq (hd2_sub 1 0)
    · exact hcomp_eq (hd2_sub 1 1)
  rw [← hzJet_norm (u t) hu_t, ← hzJet_norm (u t0) hu_0]
  have hrev := abs_norm_sub_norm_le (zJet (u t) hu_t) (zJet (u t0) hu_0)
  rw [hsub_jet, hzJet_norm (fun x => u t x - u t0 x) hsub_H2] at hrev
  exact (hrev.trans (zeroMode_H2_le_pipe hL hsub_H2).2).trans_lt
    ((lt_div_iff₀' hpos).mp (hclose t ht.1 ht.2 hdist))

/-- Second classical partial derivative of a jointly smooth axially periodic flow is in `L²`
and bounded by `normH2Pipe`. -/
private lemma pipe_partial2_le_H2 {Lz Tmax t : ℝ} {f : RealFlow}
    (hL : 0 < Lz) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => f p.1 p.2) (closedTube Tmax))
    (htm : t ∈ Ioo (0 : ℝ) Tmax) (hper : IsAxialPeriodic Lz (f t)) (j i : Fin 3) :
    MemLp (partial3 j (partial3 i (f t))) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (partial3 j (partial3 i (f t))) ≤ normH2Pipe Lz (f t) := by
  have hft : ContDiffOn ℝ ∞ (f t) closedPipe :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  let d1 : Field := alongWithin Tmax (axisDir i) (fun p => f p.1 p.2)
  let d2 : Field := alongWithin Tmax (axisDir j) d1
  have hd1_sm : ContDiffOn ℝ ∞ d1 (closedTube Tmax) := alongWithin_smooth hf (axisDir i)
  have hd2_sm : ContDiffOn ℝ ∞ d2 (closedTube Tmax) := alongWithin_smooth hd1_sm (axisDir j)
  have hd1_t : ContDiffOn ℝ ∞ (fun x => d1 (t, x)) closedPipe :=
    hd1_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have hd2_t : ContDiffOn ℝ ∞ (fun x => d2 (t, x)) closedPipe :=
    hd2_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have he1 (x : Space3) (hx : x ∈ PipeOpen) : partial3 i (f t) x = d1 (t, x) := by
    have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
    dsimp only [d1]; rw [alongWithin_eq_along htx]
    exact axis_slice (hf.mono (tube_sub_closedTube Tmax)) htx i
  have he2 (x : Space3) (hx : x ∈ PipeOpen) : partial3 j (partial3 i (f t)) x = d2 (t, x) := by
    have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
    have hev : partial3 i (f t) =ᶠ[𝓝 x] fun y => d1 (t, y) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using he1 y hy
    dsimp only [d2]; rw [alongWithin_eq_along htx, ← axis_slice (hd1_sm.mono (tube_sub_closedTube Tmax)) htx j]
    exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 j)) hev.fderiv_eq
  have hwk1 : weakDerivPipe Lz i (f t) =ᵐ[pipeMeasure Lz] fun x => d1 (t, x) :=
    real_weakDerivPipe_eq_ae hL (real_vector_classical hL hft.continuousOn
      ((hft.mono open_sub_closed).differentiableOn (by simp)) hd1_t.continuousOn he1 (fun x _ => hper x))
  have hwk2 : weakDerivPipe Lz j (weakDerivPipe Lz i (f t)) =ᵐ[pipeMeasure Lz] fun x => d2 (t, x) :=
    real_weakDerivPipe_eq_ae hL (weak_congr
      (real_vector_classical hL hd1_t.continuousOn ((hd1_t.mono open_sub_closed).differentiableOn (by simp))
        hd2_t.continuousOn
        (fun x hx => by
          have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
          dsimp only [d2]; rw [alongWithin_eq_along htx]
          exact axis_slice (hd1_sm.mono (tube_sub_closedTube Tmax)) htx j)
        (fun x hx => by
          rw [← he1 _ hx, ← he1 _ (show shiftZ Lz x ∈ PipeOpen from hx), partial3_periodic hper i x]))
      hwk1.symm EventuallyEq.rfl)
  have hae2 : partial3 j (partial3 i (f t)) =ᵐ[pipeMeasure Lz] fun x => d2 (t, x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using he2 x hx.1
  refine ⟨(continuousOn_closedPipe_memLp_two hd2_t.continuousOn).ae_eq hae2.symm, ?_⟩
  rw [normL2Pipe_congr_ae (hae2.trans hwk2.symm)]
  have h1 : normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz i (f t))) ≤ normHessL2Pipe Lz (f t) := by
    apply Real.le_sqrt_of_sq_le
    calc normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz i (f t))) ^ 2
        ≤ ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz k (f t))) ^ 2 :=
          Finset.single_le_sum (f := fun k => normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz k (f t))) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ l : Fin 3, ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz l (weakDerivPipe Lz k (f t))) ^ 2 :=
          Finset.single_le_sum (f := fun l => ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz l (weakDerivPipe Lz k (f t))) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact h1.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

/-- Third classical partial derivative of a jointly smooth axially periodic flow is in `L²`
and bounded by `normH3Pipe`. -/
private lemma pipe_partial3_le_H3 {Lz Tmax t : ℝ} {f : RealFlow}
    (hL : 0 < Lz) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => f p.1 p.2) (closedTube Tmax))
    (htm : t ∈ Ioo (0 : ℝ) Tmax) (hper : IsAxialPeriodic Lz (f t)) (k j i : Fin 3) :
    MemLp (partial3 k (partial3 j (partial3 i (f t)))) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (partial3 k (partial3 j (partial3 i (f t)))) ≤ normH3Pipe Lz (f t) := by
  have hft : ContDiffOn ℝ ∞ (f t) closedPipe :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  let d1 : Field := alongWithin Tmax (axisDir i) (fun p => f p.1 p.2)
  let d2 : Field := alongWithin Tmax (axisDir j) d1
  let d3 : Field := alongWithin Tmax (axisDir k) d2
  have hd1_sm : ContDiffOn ℝ ∞ d1 (closedTube Tmax) := alongWithin_smooth hf (axisDir i)
  have hd2_sm : ContDiffOn ℝ ∞ d2 (closedTube Tmax) := alongWithin_smooth hd1_sm (axisDir j)
  have hd3_sm : ContDiffOn ℝ ∞ d3 (closedTube Tmax) := alongWithin_smooth hd2_sm (axisDir k)
  have hd1_t : ContDiffOn ℝ ∞ (fun x => d1 (t, x)) closedPipe :=
    hd1_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have hd2_t : ContDiffOn ℝ ∞ (fun x => d2 (t, x)) closedPipe :=
    hd2_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have hd3_t : ContDiffOn ℝ ∞ (fun x => d3 (t, x)) closedPipe :=
    hd3_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have he1 (x : Space3) (hx : x ∈ PipeOpen) : partial3 i (f t) x = d1 (t, x) := by
    have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
    dsimp only [d1]; rw [alongWithin_eq_along htx]
    exact axis_slice (hf.mono (tube_sub_closedTube Tmax)) htx i
  have he2 (x : Space3) (hx : x ∈ PipeOpen) : partial3 j (partial3 i (f t)) x = d2 (t, x) := by
    have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
    have hev : partial3 i (f t) =ᶠ[𝓝 x] fun y => d1 (t, y) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using he1 y hy
    dsimp only [d2]; rw [alongWithin_eq_along htx, ← axis_slice (hd1_sm.mono (tube_sub_closedTube Tmax)) htx j]
    exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 j)) hev.fderiv_eq
  have he3 (x : Space3) (hx : x ∈ PipeOpen) : partial3 k (partial3 j (partial3 i (f t))) x = d3 (t, x) := by
    have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
    have hev : partial3 j (partial3 i (f t)) =ᶠ[𝓝 x] fun y => d2 (t, y) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using he2 y hy
    dsimp only [d3]; rw [alongWithin_eq_along htx, ← axis_slice (hd2_sm.mono (tube_sub_closedTube Tmax)) htx k]
    exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 k)) hev.fderiv_eq
  have hwk1 : weakDerivPipe Lz i (f t) =ᵐ[pipeMeasure Lz] fun x => d1 (t, x) :=
    real_weakDerivPipe_eq_ae hL (real_vector_classical hL hft.continuousOn
      ((hft.mono open_sub_closed).differentiableOn (by simp)) hd1_t.continuousOn he1 (fun x _ => hper x))
  have hwk2 : weakDerivPipe Lz j (weakDerivPipe Lz i (f t)) =ᵐ[pipeMeasure Lz] fun x => d2 (t, x) :=
    real_weakDerivPipe_eq_ae hL (weak_congr
      (real_vector_classical hL hd1_t.continuousOn ((hd1_t.mono open_sub_closed).differentiableOn (by simp))
        hd2_t.continuousOn
        (fun x hx => by
          have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
          dsimp only [d2]; rw [alongWithin_eq_along htx]
          exact axis_slice (hd1_sm.mono (tube_sub_closedTube Tmax)) htx j)
        (fun x hx => by
          rw [← he1 _ hx, ← he1 _ (show shiftZ Lz x ∈ PipeOpen from hx), partial3_periodic hper i x]))
      hwk1.symm EventuallyEq.rfl)
  have hwk3 : weakDerivPipe Lz k (weakDerivPipe Lz j (weakDerivPipe Lz i (f t))) =ᵐ[pipeMeasure Lz]
      fun x => d3 (t, x) :=
    real_weakDerivPipe_eq_ae hL (weak_congr
      (real_vector_classical hL hd2_t.continuousOn ((hd2_t.mono open_sub_closed).differentiableOn (by simp))
        hd3_t.continuousOn
        (fun x hx => by
          have htx : (t, x) ∈ Tube Tmax := ⟨htm, hx⟩
          dsimp only [d3]; rw [alongWithin_eq_along htx]
          exact axis_slice (hd2_sm.mono (tube_sub_closedTube Tmax)) htx k)
        (fun x hx => by
          rw [← he2 _ hx, ← he2 _ (show shiftZ Lz x ∈ PipeOpen from hx),
            partial3_periodic (partial3_periodic hper i) j x]))
      hwk2.symm EventuallyEq.rfl)
  have hae3 : partial3 k (partial3 j (partial3 i (f t))) =ᵐ[pipeMeasure Lz] fun x => d3 (t, x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using he3 x hx.1
  refine ⟨(continuousOn_closedPipe_memLp_two hd3_t.continuousOn).ae_eq hae3.symm, ?_⟩
  rw [normL2Pipe_congr_ae (hae3.trans hwk3.symm)]
  have hD3 : normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz j (weakDerivPipe Lz i (f t)))) ≤
      normD3L2Pipe Lz (f t) := by
    apply Real.le_sqrt_of_sq_le
    calc normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz j (weakDerivPipe Lz i (f t)))) ^ 2
        ≤ ∑ c : Fin 3, normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz j (weakDerivPipe Lz c (f t)))) ^ 2 :=
          Finset.single_le_sum (f := fun c => normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz j (weakDerivPipe Lz c (f t)))) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ b : Fin 3, ∑ c : Fin 3, normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz b (weakDerivPipe Lz c (f t)))) ^ 2 :=
          Finset.single_le_sum (f := fun b => ∑ c : Fin 3, normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz b (weakDerivPipe Lz c (f t)))) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (weakDerivPipe Lz c (f t)))) ^ 2 :=
          Finset.single_le_sum (f := fun a => ∑ b : Fin 3, ∑ c : Fin 3, normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (weakDerivPipe Lz c (f t)))) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  exact hD3.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

/-- Product rule for horizontal partial derivative of `advect3R f f` on `PipeOpen`. -/
private lemma pipe_partial3_advect_eq {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f PipeOpen)
    (j : Fin 2) {x : Space3} (hx : x ∈ PipeOpen) :
    partial3 j.castSucc (advect3R f f) x =
    (∑ i : Fin 3, (partial3 j.castSucc f x i) • partial3 i f x) +
    (∑ i : Fin 3, (f x i) • partial3 j.castSucc (partial3 i f) x) := by
  have hnb := pipeOpen_isOpen.mem_nhds hx
  have hdf (i : Fin 3) : DifferentiableAt ℝ (partial3 i f) x :=
    ((partial3_smooth hf i).contDiffAt hnb).differentiableAt (by simp)
  have hf_d : DifferentiableAt ℝ f x := (hf.contDiffAt hnb).differentiableAt (by simp)
  have hfi_d (i : Fin 3) : DifferentiableAt ℝ (fun z => f z i) x :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).differentiableAt.comp x hf_d
  have hterm (i : Fin 3) :
      fderiv ℝ ((fun z => f z i) • partial3 i f) x (basis3 j.castSucc) =
      (partial3 j.castSucc f x i) • partial3 i f x +
      (f x i) • partial3 j.castSucc (partial3 i f) x := by
    have hfd := ((hfi_d i).hasFDerivAt.smul (hdf i).hasFDerivAt).fderiv
    have hcoord : fderiv ℝ (fun z => f z i) x (basis3 j.castSucc) = partial3 j.castSucc f x i := by
      have := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x hf_d.hasFDerivAt).fderiv
      exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 j.castSucc)) this
    rw [hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hcoord]
    change (f x i) • partial3 j.castSucc (partial3 i f) x +
      (partial3 j.castSucc f x i) • partial3 i f x = _
    abel
  have hsum_eq : advect3R f f = ∑ i : Fin 3, ((fun z => f z i) • partial3 i f) := by
    funext z; simp [advect3R]
  have hsum_fd := (HasFDerivAt.sum (u := Finset.univ) fun i _ =>
    ((hfi_d i).smul (hdf i)).hasFDerivAt).fderiv
  change fderiv ℝ (advect3R f f) x (basis3 j.castSucc) = _
  rw [hsum_eq, hsum_fd, sum_apply]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Pointwise identity relating the spatial derivative of the axial fluctuation advection source
to the axial zero mode of `∂_j (advect3R (w t) (w t))`. -/
private lemma streakGradient_fz_part_eq {Lz ν μ α Tmax T t : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) (ht : t ∈ Ioo (0 : ℝ) T) (j : Fin 2) {y : Space2} (hy : y ∈ Disk) :
    let fz_cl : ℝ × Space2 → ℝ := fun p =>
      -(Real.exp (α * p.1) * axialCLM (axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) (embedDisk p.2)))
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    diskSpaceD Tmax j fz_cl (t, y) =
      -(Real.exp ((α - 2 * μ) * t) * zeroModeAxial Lz (partial3 j.castSucc (advect3R (w t) (w t))) y) := by
  intro fz_cl w
  have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  have hu_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) :=
    hs.2.2.2.2.2.2.1.1
  have hw_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hu_cl
  have hwt_o : ContDiffOn ℝ ∞ (w t) PipeOpen :=
    (hw_cl.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩).mono open_sub_closed
  have hwt_per_all : IsAxialPeriodic Lz (w t) := fun x => by
    unfold w fluctuation nonZeroAxialR
    rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
  let β := α - 2 * μ
  have hfz_sm : ContDiffOn ℝ ∞ fz_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := by
    have hexp : ContDiff ℝ ∞ (fun p : ℝ × Space2 => Real.exp (α * p.1)) := by fun_prop
    have hemb : ContDiff ℝ ∞ (fun p : ℝ × Space2 => (p.1, embedDisk p.2)) :=
      contDiff_fst.prodMk (embedDisk.contDiff.comp contDiff_snd)
    have hmap : MapsTo (fun p : ℝ × Space2 => (p.1, embedDisk p.2))
        (Ioo 0 Tmax ×ˢ ClosedDisk) (closedTube Tmax) := fun _ hp => ⟨hp.1, hp.2⟩
    have hmean := mean_closed_smooth (u := fun s x => advNonZeroCl Lz Tmax u (s, x)) hL.le
      (advNonZeroCl_smooth hL hs)
    exact (hexp.contDiffOn.mul (axialCLM.contDiff.comp_contDiffOn (hmean.comp hemb.contDiffOn hmap))).neg
  have hfz_eq (y' : Space2) (hy' : y' ∈ Disk) :
      fz_cl (t, y') = -(Real.exp (β * t) * zeroModeAxial Lz (advect3R (w t) (w t)) y') := by
    dsimp only [fz_cl]
    congr 1
    have hnt : ContDiffOn ℝ ∞ (nonZeroAxialR Lz (u t)) PipeOpen := by
      have hn := (hu_cl.sub (mean_closed_smooth hL.le hu_cl)).mono (tube_sub_closedTube Tmax)
      exact hn.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hpt (z : ℝ) :
        Real.exp (α * t) • advNonZeroCl Lz Tmax u (t, mkSpace3 (y' 0) (y' 1) z) =
        Real.exp (β * t) • advect3R (w t) (w t) (mkSpace3 (y' 0) (y' 1) z) := by
      have hx : mkSpace3 (y' 0) (y' 1) z ∈ PipeOpen := hy'
      rw [← advNonZeroCl_eq hL hs (p := (t, mkSpace3 (y' 0) (y' 1) z)) ⟨htm, hx⟩]
      unfold advect3R; rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdw : partial3 i (w t) (mkSpace3 (y' 0) (y' 1) z) =
          Real.exp (μ * t) • partial3 i (nonZeroAxialR Lz (u t)) (mkSpace3 (y' 0) (y' 1) z) := by
        have hd := (hnt.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
        unfold partial3 w fluctuation; erw [fderiv_fun_const_smul hd (Real.exp (μ * t))]; rfl
      have hwi : w t (mkSpace3 (y' 0) (y' 1) z) i = Real.exp (μ * t) * nonZeroAxialR Lz (u t) (mkSpace3 (y' 0) (y' 1) z) i := rfl
      rw [hdw, hwi, smul_smul, smul_smul, smul_smul]
      congr 1
      have h1 : Real.exp (β * t) * Real.exp (μ * t) * Real.exp (μ * t) = Real.exp (α * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold β; ring
      dsimp only
      calc Real.exp (α * t) * nonZeroAxialR Lz (u t) (mkSpace3 (y' 0) (y' 1) z) i
          = (Real.exp (β * t) * Real.exp (μ * t) * Real.exp (μ * t)) *
              nonZeroAxialR Lz (u t) (mkSpace3 (y' 0) (y' 1) z) i := by rw [h1]
        _ = Real.exp (β * t) * (Real.exp (μ * t) * nonZeroAxialR Lz (u t) (mkSpace3 (y' 0) (y' 1) z) i) *
              Real.exp (μ * t) := by ring
    change Real.exp (α * t) * (axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (t, x)) (embedDisk y') 2) =
      Real.exp (β * t) * (axialMeanR Lz (advect3R (w t) (w t)) (embedDisk y') 2)
    have hvec : Real.exp (α * t) • axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (t, x)) (embedDisk y') =
        Real.exp (β * t) • axialMeanR Lz (advect3R (w t) (w t)) (embedDisk y') := by
      unfold axialMeanR
      rw [smul_comm (Real.exp (α * t)) Lz⁻¹, smul_comm (Real.exp (β * t)) Lz⁻¹]
      congr 1; rw [← integral_smul, ← integral_smul]
      refine setIntegral_congr_fun (measurableSet_Ioo (a := (0 : ℝ)) (b := Lz)) fun z _ => ?_
      exact hpt z
    exact congrArg (fun v : Space3 => v 2) hvec
  have hadv_sm : ContDiffOn ℝ ∞ (advect3R (w t) (w t)) PipeOpen := by
    unfold advect3R
    exact ContDiffOn.sum fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hwt_o).smul
        (partial3_smooth hwt_o i)
  have hadv_per : IsAxialPeriodic Lz (advect3R (w t) (w t)) := fun x => by
    unfold advect3R
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwt_per_all x, partial3_periodic hwt_per_all i x]
  rw [diskSpaceD_eq_partial2 hfz_sm htm hy j]
  have hev : (fun z => fz_cl (t, z)) =ᶠ[𝓝 y]
      fun z => -(Real.exp (β * t) * axialMeanR Lz (advect3R (w t) (w t)) (embedDisk z) 2) := by
    filter_upwards [disk_isOpen.mem_nhds hy] with z hz using hfz_eq z hz
  have hp : partial2 j (fun z => fz_cl (t, z)) y =
      -partial2 j (fun z => Real.exp (β * t) * axialMeanR Lz (advect3R (w t) (w t)) (embedDisk z) 2) y := by
    unfold partial2
    rw [hev.fderiv_eq, fderiv_fun_neg]; rfl
  rw [hp, partial2_const_mul_axialMean_coord hL (Real.exp (β * t)) hadv_sm hadv_per hy j 2]; rfl

/-- Single-component `L²(Disk)` bound for `∂_j (e^{αt} zeroModeAxial Lz (advect3R n n))`. -/
private lemma streakGradient_source_fluct_comp {Lz ν μ α Tmax T t v_LinfLinf dv_LinfL4 qt : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (_hμ : 0 < μ) (hα : 0 ≤ α) (hαμ : α ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) (ht : t ∈ Ioo (0 : ℝ) T)
    (hfl_inf : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ v_LinfLinf)
    (hq_unif : normGradL2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
      normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) ≤ dv_LinfL4)
    (hqt_eq : normGradL2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
      normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) = qt)
    (j : Fin 2) :
    let fz_cl : ℝ × Space2 → ℝ := fun p =>
      -(Real.exp (α * p.1) * axialCLM (axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) (embedDisk p.2)))
    normL2Disk (fun y => diskSpaceD Tmax j fz_cl (t, y)) ≤
      3 * Lz ^ (-(1 / 2 : ℝ)) * v_LinfLinf * normH2Pipe Lz (fluctuation Lz μ t (u t)) +
      3 * Lz ^ (-(1 / 2 : ℝ)) * pipeL4Const Lz ^ 2 * dv_LinfL4 * qt := by
  intro fz_cl
  let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
  have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  have hu_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) :=
    hs.2.2.2.2.2.2.1.1
  have hw_cl : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hu_cl
  have hwt_cl : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_cl.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  have hwt_o : ContDiffOn ℝ ∞ (w t) PipeOpen := hwt_cl.mono open_sub_closed
  have hwt_per : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
    unfold w fluctuation nonZeroAxialR
    rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
  have hwt_per_all : IsAxialPeriodic Lz (w t) := fun x => by
    unfold w fluctuation nonZeroAxialR
    rw [(hs.2.2.2.2.2.1 t htm.1 htm.2).2.1 x]; rfl
  let β := α - 2 * μ
  have hβ_exp : Real.exp (β * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by dsimp only [β]; linarith only [hα, hαμ]) ht.1.le)
  have hwt_inf : MemLp (w t) ∞ (pipeMeasure Lz) := continuousOn_closedPipe_memLp_top hwt_cl.continuousOn
  have hdv_nn : 0 ≤ dv_LinfL4 :=
    (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)).trans hq_unif
  let termA (i : Fin 3) : Space3 → Space3 := fun x =>
    (partial3 j.castSucc (w t) x i) • partial3 i (w t) x
  let termB (i : Fin 3) : Space3 → Space3 := fun x =>
    (w t x i) • partial3 j.castSucc (partial3 i (w t)) x
  have htermA_bd (i : Fin 3) :
      MemLp (termA i) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (termA i) ≤ pipeL4Const Lz ^ 2 * dv_LinfL4 * qt := by
    have hj4 := pipe_partial_L4_le hL hwt_cl hwt_per j.castSucc
    have hi4 := pipe_partial_L4_le hL hwt_cl hwt_per i
    have hprod := pipe_L4_prod_le (pipe_coord_memLp_four hj4.1 i).1 hi4.1
    refine ⟨hprod.1, hprod.2.trans ?_⟩
    have h1 : normLpPipe Lz 4 (fun x => partial3 j.castSucc (w t) x i) ≤ pipeL4Const Lz * dv_LinfL4 := by
      refine (pipe_coord_memLp_four hj4.1 i).2.trans (hj4.2.trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hq_unif (pipeL4Const_pos hL).le
    have h2 : normLpPipe Lz 4 (partial3 i (w t)) ≤ pipeL4Const Lz * qt := by
      refine hi4.2.trans_eq ?_
      rw [mul_assoc, hqt_eq]
    exact (mul_le_mul h1 h2 ENNReal.toReal_nonneg (mul_nonneg (pipeL4Const_pos hL).le hdv_nn)).trans_eq (by ring)
  have htermB_bd (i : Fin 3) :
      MemLp (termB i) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (termB i) ≤ v_LinfLinf * normH2Pipe Lz (w t) := by
    have hD2 := pipe_partial2_le_H2 hL hw_cl htm hwt_per_all j.castSucc i
    have hp := pipe_Linf_L2_smul_le (pipe_coord_memLp_top hwt_inf i).1 hD2.1
    refine ⟨hp.1, hp.2.trans (mul_le_mul ((pipe_coord_memLp_top hwt_inf i).2.trans hfl_inf)
      hD2.2 ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hfl_inf))⟩
  obtain ⟨hAm, hAs⟩ := normL2Pipe_sum_fin3_le (fun i => (htermA_bd i).1)
  obtain ⟨hBm, hBs⟩ := normL2Pipe_sum_fin3_le (fun i => (htermB_bd i).1)
  have hp_ae : partial3 j.castSucc (advect3R (w t) (w t)) =ᵐ[pipeMeasure Lz]
      fun x => (∑ i : Fin 3, termA i x) + (∑ i : Fin 3, termB i x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using pipe_partial3_advect_eq hwt_o j hx.1
  have hp_m : MemLp (partial3 j.castSucc (advect3R (w t) (w t))) 2 (pipeMeasure Lz) :=
    (hAm.add hBm).ae_eq hp_ae.symm
  have hp_norm : normL2Pipe Lz (partial3 j.castSucc (advect3R (w t) (w t))) ≤
      3 * v_LinfLinf * normH2Pipe Lz (w t) + 3 * pipeL4Const Lz ^ 2 * dv_LinfL4 * qt := by
    rw [normL2Pipe_congr_ae hp_ae]
    have htri := normL2Pipe_add_le' hAm hBm
    have hA_le : normL2Pipe Lz (fun x => ∑ i : Fin 3, termA i x) ≤ 3 * pipeL4Const Lz ^ 2 * dv_LinfL4 * qt := by
      calc normL2Pipe Lz (fun x => ∑ i : Fin 3, termA i x)
          ≤ ∑ i : Fin 3, normL2Pipe Lz (termA i) := hAs
        _ ≤ ∑ _i : Fin 3, (pipeL4Const Lz ^ 2 * dv_LinfL4 * qt) := Finset.sum_le_sum fun i _ => (htermA_bd i).2
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
    have hB_le : normL2Pipe Lz (fun x => ∑ i : Fin 3, termB i x) ≤ 3 * v_LinfLinf * normH2Pipe Lz (w t) := by
      calc normL2Pipe Lz (fun x => ∑ i : Fin 3, termB i x)
          ≤ ∑ i : Fin 3, normL2Pipe Lz (termB i) := hBs
        _ ≤ ∑ _i : Fin 3, (v_LinfLinf * normH2Pipe Lz (w t)) := Finset.sum_le_sum fun i _ => (htermB_bd i).2
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
    linarith only [htri, hA_le, hB_le]
  have hae_j : (fun y => diskSpaceD Tmax j fz_cl (t, y)) =ᵐ[diskMeasure]
      fun y => -(Real.exp (β * t) * zeroModeAxial Lz (partial3 j.castSucc (advect3R (w t) (w t))) y) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using
      streakGradient_fz_part_eq hL hs hT ht j hy
  rw [normL2Disk_congr_ae hae_j]
  have hneg_norm : normL2Disk (fun y => -(Real.exp (β * t) *
      zeroModeAxial Lz (partial3 j.castSucc (advect3R (w t) (w t))) y)) =
      normL2Disk (fun y => Real.exp (β * t) *
      zeroModeAxial Lz (partial3 j.castSucc (advect3R (w t) (w t))) y) := by
    unfold normL2Disk normLpDisk
    exact congrArg ENNReal.toReal (eLpNorm_neg (fun y => Real.exp (β * t) *
      zeroModeAxial Lz (partial3 j.castSucc (advect3R (w t) (w t))) y) 2 diskMeasure)
  have hsm : normL2Disk (fun y => Real.exp (β * t) *
      zeroModeAxial Lz (partial3 j.castSucc (advect3R (w t) (w t))) y) =
      Real.exp (β * t) * normL2Disk (zeroModeAxial Lz (partial3 j.castSucc (advect3R (w t) (w t)))) :=
    disk_norm_smul (Real.exp_pos _).le _
  rw [hneg_norm, hsm]
  have hzm := (disk_norm_axialMeanR_le hL hp_m).2
  have h1 := (mul_le_mul hβ_exp (hzm.trans (mul_le_mul_of_nonneg_left hp_norm (Real.rpow_nonneg hL.le _)))
    ENNReal.toReal_nonneg zero_le_one).trans_eq (one_mul _)
  exact h1.trans_eq (by ring)

/-- Slicewise `L²(Disk)` bound on the gradient of the axial fluctuation advection
`∇(e^{αt} zeroModeAxial Lz (advect3R n n))`. -/
private lemma streakGradient_source_fluct_slice {Lz ν μ α Tmax T t v_LinfLinf dv_LinfL4 qt : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hμ : 0 < μ) (hα : 0 ≤ α) (hαμ : α ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) (ht : t ∈ Ioo (0 : ℝ) T)
    (hfz_sm : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 =>
      -(Real.exp (α * p.1) * axialCLM (axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) (embedDisk p.2))))
      (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hfl_inf : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ v_LinfLinf)
    (hq_unif : normGradL2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
      normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) ≤ dv_LinfL4)
    (hqt_eq : normGradL2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
      normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) = qt) :
    let fz_cl : ℝ × Space2 → ℝ := fun p =>
      -(Real.exp (α * p.1) * axialCLM (axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) (embedDisk p.2)))
    normL2Disk (fun y => mkSpace2 (diskSpaceD Tmax 0 fz_cl (t, y)) (diskSpaceD Tmax 1 fz_cl (t, y))) ≤
      6 * Lz ^ (-(1 / 2 : ℝ)) * v_LinfLinf * normH2Pipe Lz (fluctuation Lz μ t (u t)) +
      6 * Lz ^ (-(1 / 2 : ℝ)) * pipeL4Const Lz ^ 2 * dv_LinfL4 * qt := by
  intro fz_cl
  have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT.2⟩
  have hm_j (j : Fin 2) : MemLp (fun y => diskSpaceD Tmax j fz_cl (t, y)) 2 diskMeasure :=
    disk_memLp_two ((diskSpaceD_smooth hfz_sm j).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨htm, hy⟩)
  have h0 := streakGradient_source_fluct_comp hL hμ hα hαμ hs hT ht hfl_inf hq_unif hqt_eq 0
  have h1 := streakGradient_source_fluct_comp hL hμ hα hαμ hs hT ht hfl_inf hq_unif hqt_eq 1
  linarith only [normL2Disk_mkSpace2_le (hm_j 0) (hm_j 1), h0, h1]

/-- Slicewise `L²(Disk)` bound on the gradient of the 2D streak advection
`-∇(m · ∇Z)` via `disk_L4_sq_le_L2_H1` and `high_disk_sup`. -/
private lemma streakGradient_nonlinear_slice {m : Space2 → Space2} {Z : Space2 → ℝ}
    (hm : ContDiffOn ℝ ∞ m ClosedDisk) (hZ : ContDiffOn ℝ ∞ Z ClosedDisk) :
    normL2Disk (fun y => -grad2RClosed (fun z => ∑ i : Fin 2, m z i * diskD i Z z) y) ≤
      560 * normH2Disk m * normH2Disk Z := by
  let f : Space2 → ℝ := fun z => ∑ i : Fin 2, m z i * diskD i Z z
  have hf_sm : ContDiffOn ℝ ∞ f ClosedDisk :=
    ContDiffOn.sum fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm).mul
        (diskD_contDiffOn hZ i)
  have hmi_sm (i : Fin 2) : ContDiffOn ℝ ∞ (fun z => m z i) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm
  have hmi_H2 (i : Fin 2) : normH2Disk (fun z => m z i) ≤ normH2Disk m := by
    have hL2 (k : Fin 2) : normL2Disk (diskD k (fun z => m z i)) ≤ normL2Disk (diskD k m) := by
      have hm1 := disk_memLp_two (diskD_contDiffOn (hmi_sm i) k).continuousOn
      have hm2 := disk_memLp_two (diskD_contDiffOn hm k).continuousOn
      apply ENNReal.toReal_mono hm2.eLpNorm_lt_top.ne
      refine eLpNorm_mono_ae hm1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      rw [← diskD_comp_vec hm hy k i]
      exact PiLp.norm_apply_le (diskD k m y) i
    have hwd_step {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [CompleteSpace F] [FiniteDimensional ℝ F]
        {g : Space2 → F} (hg : ContDiffOn ℝ ∞ g ClosedDisk) (k : Fin 2) :
        weakDerivDisk k g =ᵐ[diskMeasure] diskD k g := by
      filter_upwards [disk_weakDeriv_eq_ae hg k, ae_restrict_mem disk_isOpen.measurableSet] with y h1 hy
      rw [h1, diskD_eq_partial2 hy k]
    have hwd2_step {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [CompleteSpace F] [FiniteDimensional ℝ F]
        {g : Space2 → F} (hg : ContDiffOn ℝ ∞ g ClosedDisk) (l k : Fin 2) :
        weakDerivDisk l (weakDerivDisk k g) =ᵐ[diskMeasure] diskD l (diskD k g) := by
      have h1 := hwd_step hg k
      have hcl := disk_classical_weakDeriv (diskD_contDiffOn hg k) l
      have hwk : HasWeakDerivDisk l (weakDerivDisk k g) (partial2 l (diskD k g)) :=
        ⟨hcl.1.ae_eq h1.symm, hcl.2.1, fun φ hφ =>
          (integral_congr_ae (h1.mono fun y hy => congrArg (partial2 l φ y • ·) hy)).trans (hcl.2.2 φ hφ)⟩
      refine (disk_weak_unique (weakDerivDisk_spec hwk) hwk).trans ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (diskD_eq_partial2 hy l).symm
    have h0 : normL2Disk (fun z => m z i) ≤ normL2Disk m := by
      apply ENNReal.toReal_mono (disk_memLp_two hm.continuousOn).eLpNorm_lt_top.ne
      exact eLpNorm_mono_ae (disk_memLp_two (hmi_sm i).continuousOn).aestronglyMeasurable
        (ae_of_all _ fun y => PiLp.norm_apply_le (m y) i)
    have h1 (k : Fin 2) : normL2Disk (weakDerivDisk k (fun z => m z i)) ≤ normL2Disk (weakDerivDisk k m) := by
      rw [normL2Disk_congr_ae (hwd_step (hmi_sm i) k), normL2Disk_congr_ae (hwd_step hm k)]
      exact hL2 k
    have h2 (l k : Fin 2) :
        normL2Disk (weakDerivDisk l (weakDerivDisk k (fun z => m z i))) ≤
        normL2Disk (weakDerivDisk l (weakDerivDisk k m)) := by
      rw [normL2Disk_congr_ae (hwd2_step (hmi_sm i) l k), normL2Disk_congr_ae (hwd2_step hm l k)]
      have hm1 := disk_memLp_two (diskD_contDiffOn (diskD_contDiffOn (hmi_sm i) k) l).continuousOn
      have hm2 := disk_memLp_two (diskD_contDiffOn (diskD_contDiffOn hm k) l).continuousOn
      apply ENNReal.toReal_mono hm2.eLpNorm_lt_top.ne
      refine eLpNorm_mono_ae hm1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      have hev : diskD k (fun z => m z i) =ᶠ[𝓝 y] fun z => diskD k m z i := by
        filter_upwards [disk_isOpen.mem_nhds hy] with z hz using (diskD_comp_vec hm hz k i).symm
      rw [diskD_eq_partial2 hy l]
      have h3 : partial2 l (diskD k (fun z => m z i)) y = partial2 l (fun z => diskD k m z i) y :=
        congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 l)) hev.fderiv_eq
      rw [h3, ← diskD_eq_partial2 hy l, ← diskD_comp_vec (diskD_contDiffOn hm k) hy l i]
      exact PiLp.norm_apply_le (diskD l (diskD k m) y) i
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    change normH2Disk (fun z => m z i) ^ 2 ≤ normH2Disk m ^ 2
    unfold normH2Disk normH1Disk normGradL2Disk normHessL2Disk
    simp (disch := positivity) only [Real.sq_sqrt]
    refine add_le_add (add_le_add (pow_le_pow_left₀ ENNReal.toReal_nonneg h0 2)
      (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ ENNReal.toReal_nonneg (h1 k) 2))
      (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ ENNReal.toReal_nonneg (h2 l k) 2)
  have hD1_H1_le_H2 {g : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g ClosedDisk) (k : Fin 2) :
      normL2Disk (diskD k g) ≤ normH2Disk g ∧ normH1Disk (diskD k g) ≤ normH2Disk g := by
    have hwd1 : weakDerivDisk k g =ᵐ[diskMeasure] diskD k g := by
      filter_upwards [disk_weakDeriv_eq_ae hg k, ae_restrict_mem disk_isOpen.measurableSet] with y h1 hy
      rw [h1, diskD_eq_partial2 hy k]
    have hwd2 (l : Fin 2) : weakDerivDisk l (diskD k g) =ᵐ[diskMeasure] weakDerivDisk l (weakDerivDisk k g) := by
      have hcl := disk_classical_weakDeriv (diskD_contDiffOn hg k) l
      have hwk : HasWeakDerivDisk l (weakDerivDisk k g) (partial2 l (diskD k g)) :=
        ⟨hcl.1.ae_eq hwd1.symm, hcl.2.1, fun φ hφ =>
          (integral_congr_ae (hwd1.mono fun y hy => congrArg (partial2 l φ y • ·) hy)).trans (hcl.2.2 φ hφ)⟩
      exact (disk_weak_unique (weakDerivDisk_spec hcl) hcl).trans
        (disk_weak_unique (weakDerivDisk_spec hwk) hwk).symm
    have h0 : normL2Disk (diskD k g) ^ 2 ≤ normH1Disk g ^ 2 := by
      rw [← normL2Disk_congr_ae hwd1]
      unfold normH1Disk normGradL2Disk
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact (Finset.single_le_sum (f := fun i => normL2Disk (weakDerivDisk i g) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans (le_add_of_nonneg_left (sq_nonneg _))
    have hg1 : normGradL2Disk (diskD k g) ^ 2 ≤ normHessL2Disk g ^ 2 := by
      unfold normGradL2Disk normHessL2Disk
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [normL2Disk_congr_ae (hwd2 l)]
      exact Finset.single_le_sum (f := fun i => normL2Disk (weakDerivDisk l (weakDerivDisk i g)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    refine ⟨Real.le_sqrt_of_sq_le (h0.trans (le_add_of_nonneg_right (sq_nonneg _))), ?_⟩
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    change normH1Disk (diskD k g) ^ 2 ≤ normH2Disk g ^ 2
    unfold normH2Disk normH1Disk
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact add_le_add h0 hg1
  have hD2_L2_le_H2 (j i : Fin 2) : normL2Disk (diskD j (diskD i Z)) ≤ normH2Disk Z := by
    have h1 := (hD1_H1_le_H2 hZ i).2
    have h2 : normL2Disk (diskD j (diskD i Z)) ≤ normGradL2Disk (diskD i Z) := by
      have hae : weakDerivDisk j (diskD i Z) =ᵐ[diskMeasure] diskD j (diskD i Z) := by
        filter_upwards [disk_weakDeriv_eq_ae (diskD_contDiffOn hZ i) j,
          ae_restrict_mem disk_isOpen.measurableSet] with y h1' hy
        rw [h1', diskD_eq_partial2 hy j]
      rw [← normL2Disk_congr_ae hae]
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun k => normL2Disk (weakDerivDisk k (diskD i Z)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    exact h2.trans ((normGradL2Disk_le_normH1Disk _).trans h1)
  -- Bound each `diskD j f`.
  have hcomp_j (j : Fin 2) : normL2Disk (diskD j f) ≤ 280 * normH2Disk m * normH2Disk Z := by
    have hae_j : diskD j f =ᵐ[diskMeasure]
        fun y => ((diskD j (fun z => m z 0) y * diskD 0 Z y + m y 0 * diskD j (diskD 0 Z) y) +
                  (diskD j (fun z => m z 1) y * diskD 1 Z y + m y 1 * diskD j (diskD 1 Z) y)) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      have hf_eq : f = fun z => m z 0 * diskD 0 Z z + m z 1 * diskD 1 Z z := by
        funext z; simp [f, Fin.sum_univ_two]
      rw [hf_eq, diskD_add ((hmi_sm 0).mul (diskD_contDiffOn hZ 0)) ((hmi_sm 1).mul (diskD_contDiffOn hZ 1)) hy j,
        diskD_mul (hmi_sm 0) (diskD_contDiffOn hZ 0) hy j,
        diskD_mul (hmi_sm 1) (diskD_contDiffOn hZ 1) hy j]
    rw [normL2Disk_congr_ae hae_j]
    have hprod1 (i : Fin 2) :
        MemLp (fun y => diskD j (fun z => m z i) y * diskD i Z y) 2 diskMeasure ∧
        normL2Disk (fun y => diskD j (fun z => m z i) y * diskD i Z y) ≤ 40 * normH2Disk m * normH2Disk Z := by
      let a := diskD j (fun z => m z i)
      let b := diskD i Z
      have ha_sm : ContDiffOn ℝ ∞ a ClosedDisk := diskD_contDiffOn (hmi_sm i) j
      have hb_sm : ContDiffOn ℝ ∞ b ClosedDisk := diskD_contDiffOn hZ i
      have hm_ab : MemLp (fun y => a y * b y) 2 diskMeasure :=
        disk_memLp_two (ha_sm.continuousOn.mul hb_sm.continuousOn)
      refine ⟨hm_ab, ?_⟩
      apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      rw [normL2Disk_sq_eq_integral hm_ab]
      have hi_a4 : Integrable (fun y => ‖a y‖ ^ 4) diskMeasure :=
        continuous_disk_integrable (ha_sm.continuousOn.norm.pow 4)
      have hi_b4 : Integrable (fun y => ‖b y‖ ^ 4) diskMeasure :=
        continuous_disk_integrable (hb_sm.continuousOn.norm.pow 4)
      have hcs := integral_sqrt_mul_le hi_a4 hi_b4
        (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ => by positivity)
      have heq : (∫ y in Disk, ‖a y * b y‖ ^ 2) =
          ∫ y, Real.sqrt (‖a y‖ ^ 4) * Real.sqrt (‖b y‖ ^ 4) ∂diskMeasure :=
        integral_congr_ae (ae_of_all _ fun y => by
          dsimp only
          rw [norm_mul, mul_pow, show ‖a y‖ ^ 4 = (‖a y‖ ^ 2) ^ 2 by ring,
            show ‖b y‖ ^ 4 = (‖b y‖ ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)])
      have ha4 : Real.sqrt (∫ y in Disk, ‖a y‖ ^ 4) ≤ 40 * normH2Disk m ^ 2 := by
        have h1 := disk_L4_sq_le_L2_H1 ha_sm
        have h2 : normL2Disk a ≤ normH2Disk m := (hD1_H1_le_H2 (hmi_sm i) j).1.trans (hmi_H2 i)
        have h3 : normH1Disk a ≤ normH2Disk m := (hD1_H1_le_H2 (hmi_sm i) j).2.trans (hmi_H2 i)
        have h4 : 1600 * normL2Disk a ^ 2 * normH1Disk a ^ 2 ≤ (40 * normH2Disk m ^ 2) ^ 2 := by
          have ha_sq : normL2Disk a ^ 2 ≤ normH2Disk m ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
          have hb_sq : normH1Disk a ^ 2 ≤ normH2Disk m ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
          have hmul := mul_le_mul ha_sq hb_sq (sq_nonneg _) (sq_nonneg _)
          nlinarith [hmul]
        exact (Real.sqrt_le_sqrt (h1.trans h4)).trans_eq (Real.sqrt_sq (by positivity))
      have hb4 : Real.sqrt (∫ y in Disk, ‖b y‖ ^ 4) ≤ 40 * normH2Disk Z ^ 2 := by
        have h1 := disk_L4_sq_le_L2_H1 hb_sm
        have h2 : normL2Disk b ≤ normH2Disk Z := (hD1_H1_le_H2 hZ i).1
        have h3 : normH1Disk b ≤ normH2Disk Z := (hD1_H1_le_H2 hZ i).2
        have h4 : 1600 * normL2Disk b ^ 2 * normH1Disk b ^ 2 ≤ (40 * normH2Disk Z ^ 2) ^ 2 := by
          have ha_sq : normL2Disk b ^ 2 ≤ normH2Disk Z ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
          have hb_sq : normH1Disk b ^ 2 ≤ normH2Disk Z ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
          have hmul := mul_le_mul ha_sq hb_sq (sq_nonneg _) (sq_nonneg _)
          nlinarith [hmul]
        exact (Real.sqrt_le_sqrt (h1.trans h4)).trans_eq (Real.sqrt_sq (by positivity))
      calc ∫ y in Disk, ‖a y * b y‖ ^ 2
          ≤ Real.sqrt (∫ y in Disk, ‖a y‖ ^ 4) * Real.sqrt (∫ y in Disk, ‖b y‖ ^ 4) := heq.le.trans hcs
        _ ≤ (40 * normH2Disk m ^ 2) * (40 * normH2Disk Z ^ 2) :=
            mul_le_mul ha4 hb4 (Real.sqrt_nonneg _) (by positivity)
        _ = (40 * normH2Disk m * normH2Disk Z) ^ 2 := by ring
    have hprod2 (i : Fin 2) :
        MemLp (fun y => m y i * diskD j (diskD i Z) y) 2 diskMeasure ∧
        normL2Disk (fun y => m y i * diskD j (diskD i Z) y) ≤ 100 * normH2Disk m * normH2Disk Z := by
      have hm_d2 : MemLp (diskD j (diskD i Z)) 2 diskMeasure :=
        disk_memLp_two (diskD_contDiffOn (diskD_contDiffOn hZ i) j).continuousOn
      have hm_ab : MemLp (fun y => m y i * diskD j (diskD i Z) y) 2 diskMeasure :=
        disk_memLp_two ((hmi_sm i).continuousOn.mul (diskD_contDiffOn (diskD_contDiffOn hZ i) j).continuousOn)
      refine ⟨hm_ab, ?_⟩
      have hle := Lp.norm_le_mul_norm_of_ae_le_mul (f := hm_ab.toLp _) (g := hm_d2.toLp _)
        (c := 100 * normH2Disk m) (by
          filter_upwards [hm_ab.coeFn_toLp, hm_d2.coeFn_toLp,
            ae_restrict_mem disk_isOpen.measurableSet] with y h1 h2 hy
          rw [h1, h2, norm_mul]
          exact mul_le_mul_of_nonneg_right
            ((PiLp.norm_apply_le (m y) i).trans (high_disk_sup hm hy)) (norm_nonneg _))
      rw [Lp.norm_toLp _ hm_ab, Lp.norm_toLp _ hm_d2] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (hD2_L2_le_H2 j i)
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    have htri := (normL2Disk_add_le' ((hprod1 0).1.add (hprod2 0).1) ((hprod1 1).1.add (hprod2 1).1)).trans
      (add_le_add (normL2Disk_add_le' (hprod1 0).1 (hprod2 0).1)
        (normL2Disk_add_le' (hprod1 1).1 (hprod2 1).1))
    dsimp only [Pi.add_apply] at htri
    linarith [htri, (hprod1 0).2, (hprod2 0).2, (hprod1 1).2, (hprod2 1).2]
  change (eLpNorm (-(grad2RClosed f)) 2 diskMeasure).toReal ≤ _
  rw [eLpNorm_neg]
  change normL2Disk (fun y => mkSpace2 (diskD 0 f y) (diskD 1 f y)) ≤ _
  have hm_j (j : Fin 2) : MemLp (diskD j f) 2 diskMeasure :=
    disk_memLp_two (diskD_contDiffOn hf_sm j).continuousOn
  have h1 := normL2Disk_mkSpace2_le (hm_j 0) (hm_j 1)
  linarith [h1, hcomp_j 0, hcomp_j 1]

/-- `diskD` depends only on values in `ClosedDisk`. -/
private lemma diskD_congr_closed {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space2 → F} (h : EqOn f g ClosedDisk) {y : Space2} (hy : y ∈ ClosedDisk) (i : Fin 2) :
    diskD i f y = diskD i g y := by
  unfold diskD
  rw [fderivWithin_congr h (h hy)]

/-- Continuity of `t ↦ ∫ y in Disk, g (t, y)` for `ContinuousOn g (Ioo 0 Tmax ×ˢ ClosedDisk)`. -/
private lemma disk_integral_contOn {Tmax : ℝ} {g : ℝ × Space2 → ℝ}
    (hg : ContinuousOn g (Ioo 0 Tmax ×ˢ ClosedDisk)) :
    ContinuousOn (fun t => ∫ y in Disk, g (t, y)) (Ioo 0 Tmax) := by
  have : IsFiniteMeasure diskMeasure := disk_finite
  intro t0 ht0
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb : Metric.closedBall t0 ε ⊆ Ioo (0 : ℝ) Tmax :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hsub
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t0 ε).prod closedDisk_compact).exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono hcb Subset.rfl))
  have hca : ContinuousAt (fun t => ∫ y, g (t, y) ∂diskMeasure) t0 := by
    refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
      have hsm := hcb (Metric.ball_subset_closedBall hs_b)
      exact (hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨hsm, hy⟩).mono
        disk_sub_closed |>.aestronglyMeasurable disk_isOpen.measurableSet
    · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      exact (hM (s, y) ⟨Metric.ball_subset_closedBall hs_b, disk_sub_closed hy⟩).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      exact (hg.comp (continuousOn_id.prodMk continuousOn_const) fun s hs_m =>
        ⟨hs_m, disk_sub_closed hy⟩).continuousAt (isOpen_Ioo.mem_nhds ht0)
  exact hca.continuousWithinAt

/-- Slicewise `L²(Disk)` bound on the lift gradient `∇(2 * (y 0 * W 0 + y 1 * W 1))`. -/
private lemma streakGradient_lift_slice {W : Space2 → Space2}
    (hW : ContDiffOn ℝ ∞ W ClosedDisk) :
    normL2Disk (grad2RClosed (fun y => 2 * (y 0 * W y 0 + y 1 * W y 1))) ≤ 4 * normH2Disk W := by
  let g : Space2 → ℝ := fun y => 2 * (y 0 * W y 0 + y 1 * W y 1)
  have hg_sm : ContDiffOn ℝ ∞ g ClosedDisk := by
    have h0 : ContDiffOn ℝ ∞ (fun y : Space2 => y 0) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun y : Space2 => y 1) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
    have hw0 : ContDiffOn ℝ ∞ (fun y : Space2 => W y 0) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
    have hw1 : ContDiffOn ℝ ∞ (fun y : Space2 => W y 1) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
    exact contDiffOn_const.mul ((h0.mul hw0).add (h1.mul hw1))
  have hpt : ∀ y ∈ Disk, ‖grad2RClosed g y‖ ^ 2 ≤
      16 * (‖W y‖ ^ 2 + (‖diskD 0 W y‖ ^ 2 + ‖diskD 1 W y‖ ^ 2)) := by
    intro y hy
    have hy1 : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := disk_sub_closed hy
    have hcoord (i : Fin 2) :
        |diskD i g y| ≤ 2 * (‖W y‖ + ‖diskD i W y‖) := by
      have hw0 : ContDiffOn ℝ ∞ (fun z : Space2 => W z 0) ClosedDisk :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
      have hw1 : ContDiffOn ℝ ∞ (fun z : Space2 => W z 1) ClosedDisk :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
      have h0 : ContDiffOn ℝ ∞ (fun z : Space2 => z 0) ClosedDisk :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
      have h1 : ContDiffOn ℝ ∞ (fun z : Space2 => z 1) ClosedDisk :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
      have hd : diskD i g y = 2 * ((if i = 0 then (1 : ℝ) else 0) * W y 0 + y 0 * diskD i W y 0 +
          ((if i = 1 then (1 : ℝ) else 0) * W y 1 + y 1 * diskD i W y 1)) := by
        dsimp only [g]
        have hsm := diskD_const_smul (f := fun z => z 0 * W z 0 + z 1 * W z 1) (2 : ℝ) hy i
        simp only [smul_eq_mul] at hsm
        rw [hsm, diskD_add (h0.mul hw0) (h1.mul hw1) hy i,
          diskD_mul h0 hw0 hy i, diskD_mul h1 hw1 hy i,
          diskD_coord hy i 0, diskD_coord hy i 1,
          ← diskD_comp_vec hW hy i 0, ← diskD_comp_vec hW hy i 1]
      have hcs : |y 0 * diskD i W y 0 + y 1 * diskD i W y 1| ≤ ‖diskD i W y‖ := by
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have h1' : (y 0 * diskD i W y 0 + y 1 * diskD i W y 1) ^ 2 ≤
            (y 0 ^ 2 + y 1 ^ 2) * (diskD i W y 0 ^ 2 + diskD i W y 1 ^ 2) := by
          nlinarith [sq_nonneg (y 0 * diskD i W y 1 - y 1 * diskD i W y 0)]
        nlinarith [sq_nonneg (diskD i W y 0), sq_nonneg (diskD i W y 1)]
      have hWi : |W y i| ≤ ‖W y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W y) i
      rw [hd, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      fin_cases i
      · simp only [↓reduceIte, one_mul, Fin.zero_eta, Fin.isValue, Fin.reduceEq, zero_mul, zero_add] at hWi hcs ⊢
        have htri := abs_add_le (W y 0) (y 0 * diskD 0 W y 0 + y 1 * diskD 0 W y 1)
        have hrew : W y 0 + y 0 * diskD 0 W y 0 + y 1 * diskD 0 W y 1 =
            W y 0 + (y 0 * diskD 0 W y 0 + y 1 * diskD 0 W y 1) := by ring
        rw [hrew]; linarith [htri, hWi, hcs]
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add, one_mul] at hWi hcs ⊢
        have htri := abs_add_le (W y 1) (y 0 * diskD 1 W y 0 + y 1 * diskD 1 W y 1)
        have hrew : y 0 * diskD 1 W y 0 + (W y 1 + y 1 * diskD 1 W y 1) =
            W y 1 + (y 0 * diskD 1 W y 0 + y 1 * diskD 1 W y 1) := by ring
        rw [hrew]; linarith [htri, hWi, hcs]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [grad2RClosed, mkSpace2, Real.norm_eq_abs, WithLp.equiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
    nlinarith [sq_nonneg (‖W y‖ - ‖diskD 0 W y‖), sq_nonneg (‖W y‖ - ‖diskD 1 W y‖)]
  have hsq : normL2Disk (grad2RClosed g) ^ 2 ≤ (4 * normH2Disk W) ^ 2 := by
    rw [normL2Disk_sq_eq_integral (disk_memLp_two (grad2RClosed_contDiffOn hg_sm).continuousOn)]
    have hi_l : Integrable (fun y => ‖grad2RClosed g y‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((grad2RClosed_contDiffOn hg_sm).continuousOn.norm.pow 2)
    have hi_W : Integrable (fun y => ‖W y‖ ^ 2) diskMeasure :=
      continuous_disk_integrable (hW.continuousOn.norm.pow 2)
    have hi_D0 : Integrable (fun y => ‖diskD 0 W y‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((diskD_contDiffOn hW 0).continuousOn.norm.pow 2)
    have hi_D1 : Integrable (fun y => ‖diskD 1 W y‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((diskD_contDiffOn hW 1).continuousOn.norm.pow 2)
    have hi_D01 : Integrable (fun y => ‖diskD 0 W y‖ ^ 2 + ‖diskD 1 W y‖ ^ 2) diskMeasure :=
      hi_D0.add hi_D1
    have hmono : (∫ y in Disk, ‖grad2RClosed g y‖ ^ 2) ≤
        16 * ((∫ y in Disk, ‖W y‖ ^ 2) + ((∫ y in Disk, ‖diskD 0 W y‖ ^ 2) + (∫ y in Disk, ‖diskD 1 W y‖ ^ 2))) := by
      have h1 := integral_mono_ae hi_l ((hi_W.add hi_D01).const_mul 16)
        (by filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hpt y hy)
      change (∫ y in Disk, ‖grad2RClosed g y‖ ^ 2) ≤
        ∫ y, 16 * (‖W y‖ ^ 2 + (‖diskD 0 W y‖ ^ 2 + ‖diskD 1 W y‖ ^ 2)) ∂diskMeasure at h1
      rw [integral_const_mul, integral_add hi_W hi_D01, integral_add hi_D0 hi_D1] at h1
      exact h1
    have hL2_W : ∫ y in Disk, ‖W y‖ ^ 2 = normL2Disk W ^ 2 :=
      (normL2Disk_sq_eq_integral (disk_memLp_two hW.continuousOn)).symm
    have hGrad_W : (∫ y in Disk, ‖diskD 0 W y‖ ^ 2) + (∫ y in Disk, ‖diskD 1 W y‖ ^ 2) = normGradL2Disk W ^ 2 := by
      rw [normGradL2Disk_sq_eq_classical hW]
      change (∫ y, ‖diskD 0 W y‖ ^ 2 ∂diskMeasure) + (∫ y, ‖diskD 1 W y‖ ^ 2 ∂diskMeasure) = _
      rw [← integral_add hi_D0 hi_D1]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
      rw [Fin.sum_univ_two, diskD_eq_partial2 hy 0, diskD_eq_partial2 hy 1]
    rw [hL2_W, hGrad_W] at hmono
    have hH1_le : normL2Disk W ^ 2 + normGradL2Disk W ^ 2 ≤ normH2Disk W ^ 2 := by
      unfold normH2Disk normH1Disk
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith
  exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Third-order axial zero mode `L²` bound by `normH3Pipe Lz (u t)`, giving `MemLp 2` of
`t ↦ normGradL2Disk (lap2R (Z_w t))` and `t ↦ e^{α t} normH3Disk (z t)`. -/
private lemma zeroModeAxial_gradLap_le_H3 {Lz ν α Tmax t : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (htm : t ∈ Ioo (0 : ℝ) Tmax) :
    normGradL2Disk (lap2R (fun y => Real.exp (α * t) * zeroModeAxial Lz (u t) y)) ≤
      4 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t) := by
  obtain ⟨hu, hper, _, _, _⟩ := hs.2.2.2.2.2.1 t htm.1 htm.2
  have hu_cl : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
  obtain ⟨_, hz_sm, _⟩ := disk_mean_smooth hL hs
  have hzt : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
    hz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
  let Z := fun y => Real.exp (α * t) * zeroModeAxial Lz (u t) y
  have hZ_sm : ContDiffOn ℝ ∞ Z ClosedDisk := contDiffOn_const.mul hzt
  have hlap_ae : lap2R Z =ᵐ[diskMeasure] lap2RClosed Z := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (lap2RClosed_eq hy).symm
  rw [normGradL2Disk_congr_ae hlap_ae]
  have hlap_sm := lap2RClosed_contDiffOn hZ_sm
  have hpartial_z (k : Fin 2) (f : Space3 → Space3) (hf : ContDiffOn ℝ ∞ f PipeOpen)
      (hfp : IsAxialPeriodic Lz f) (y : Space2) (hy : y ∈ Disk) :
      partial2 k (zeroModeAxial Lz f) y = zeroModeAxial Lz (partial3 k.castSucc f) y :=
    partial2_axialMean_coord hL hf hfp hy k 2
  have hD3_eq (k j : Fin 2) (y : Space2) (hy : y ∈ Disk) :
      diskD k (diskD j (diskD j Z)) y =
      Real.exp (α * t) * zeroModeAxial Lz
        (partial3 k.castSucc (partial3 j.castSucc (partial3 j.castSucc (u t)))) y := by
    have h1 (z : Space2) (hz : z ∈ Disk) :
        diskD j Z z = Real.exp (α * t) * zeroModeAxial Lz (partial3 j.castSucc (u t)) z := by
      have hsm := diskD_const_smul (f := zeroModeAxial Lz (u t)) (Real.exp (α * t)) hz j
      simp only [smul_eq_mul] at hsm
      rw [show Z = fun w => Real.exp (α * t) * zeroModeAxial Lz (u t) w from rfl, hsm,
        diskD_eq_partial2 hz j, hpartial_z j (u t) hu hper z hz]
    have h2 (z : Space2) (hz : z ∈ Disk) :
        diskD j (diskD j Z) z =
        Real.exp (α * t) * zeroModeAxial Lz (partial3 j.castSucc (partial3 j.castSucc (u t))) z := by
      have hev : diskD j Z =ᶠ[𝓝 z] fun w => Real.exp (α * t) * axialMeanR Lz (partial3 j.castSucc (u t)) (embedDisk w) 2 := by
        filter_upwards [disk_isOpen.mem_nhds hz] with w hw using h1 w hw
      rw [diskD_eq_partial2 hz j]
      have hd1 : partial2 j (diskD j Z) z =
          partial2 j (fun w => Real.exp (α * t) * axialMeanR Lz (partial3 j.castSucc (u t)) (embedDisk w) 2) z :=
        congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 j)) hev.fderiv_eq
      rw [hd1]
      exact partial2_const_mul_axialMean_coord hL (Real.exp (α * t))
        (partial3_smooth hu j.castSucc) (partial3_periodic hper j.castSucc) hz j 2
    have hev2 : diskD j (diskD j Z) =ᶠ[𝓝 y]
        fun w => Real.exp (α * t) * axialMeanR Lz (partial3 j.castSucc (partial3 j.castSucc (u t))) (embedDisk w) 2 := by
      filter_upwards [disk_isOpen.mem_nhds hy] with w hw using h2 w hw
    rw [diskD_eq_partial2 hy k]
    have hd1 : partial2 k (diskD j (diskD j Z)) y =
        partial2 k (fun w => Real.exp (α * t) * axialMeanR Lz (partial3 j.castSucc (partial3 j.castSucc (u t))) (embedDisk w) 2) y :=
      congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 k)) hev2.fderiv_eq
    rw [hd1]
    exact partial2_const_mul_axialMean_coord hL (Real.exp (α * t))
      (partial3_smooth (partial3_smooth hu j.castSucc) j.castSucc)
      (partial3_periodic (partial3_periodic hper j.castSucc) j.castSucc) hy k 2
  have hpipe_D3 (k j : Fin 2) :
      MemLp (partial3 k.castSucc (partial3 j.castSucc (partial3 j.castSucc (u t)))) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k.castSucc (partial3 j.castSucc (partial3 j.castSucc (u t)))) ≤
        normH3Pipe Lz (u t) :=
    pipe_partial3_le_H3 hL hs.2.2.2.2.2.2.1.1 htm hper k.castSucc j.castSucc j.castSucc
  have hcomp (k : Fin 2) :
      normL2Disk (weakDerivDisk k (lap2RClosed Z)) ≤
      2 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t) := by
    have hae : weakDerivDisk k (lap2RClosed Z) =ᵐ[diskMeasure]
        fun y => diskD k (diskD 0 (diskD 0 Z)) y + diskD k (diskD 1 (diskD 1 Z)) y := by
      filter_upwards [disk_weakDeriv_eq_ae hlap_sm k, ae_restrict_mem disk_isOpen.measurableSet] with y h1 hy
      rw [h1, ← diskD_eq_partial2 hy k]
      exact diskD_add (diskD_contDiffOn (diskD_contDiffOn hZ_sm 0) 0)
        (diskD_contDiffOn (diskD_contDiffOn hZ_sm 1) 1) hy k
    rw [normL2Disk_congr_ae hae]
    have hterm (j : Fin 2) :
        MemLp (diskD k (diskD j (diskD j Z))) 2 diskMeasure ∧
        normL2Disk (diskD k (diskD j (diskD j Z))) ≤
          Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t) := by
      have hm := disk_memLp_two (diskD_contDiffOn (diskD_contDiffOn (diskD_contDiffOn hZ_sm j) j) k).continuousOn
      refine ⟨hm, ?_⟩
      have hae_j : diskD k (diskD j (diskD j Z)) =ᵐ[diskMeasure]
          fun y => Real.exp (α * t) * zeroModeAxial Lz
            (partial3 k.castSucc (partial3 j.castSucc (partial3 j.castSucc (u t)))) y := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hD3_eq k j y hy
      rw [normL2Disk_congr_ae hae_j]
      change normL2Disk (fun y => Real.exp (α * t) • zeroModeAxial Lz
        (partial3 k.castSucc (partial3 j.castSucc (partial3 j.castSucc (u t)))) y) ≤ _
      rw [disk_norm_smul (Real.exp_pos _).le]
      have h1 := (disk_norm_axialMeanR_le hL (hpipe_D3 k j).1).2.trans
        (mul_le_mul_of_nonneg_left (hpipe_D3 k j).2 (Real.rpow_nonneg hL.le _))
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
    linarith [normL2Disk_add_le' (hterm 0).1 (hterm 1).1, (hterm 0).2, (hterm 1).2]
  have hH3_nn : 0 ≤ normH3Pipe Lz (u t) := Real.sqrt_nonneg _
  have hsq : normGradL2Disk (lap2RClosed Z) ^ 2 ≤
      (4 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t)) ^ 2 := by
    unfold normGradL2Disk
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
    have h0 : normL2Disk (weakDerivDisk 0 (lap2RClosed Z)) ^ 2 ≤
        (2 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t)) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (hcomp 0) 2
    have h1 : normL2Disk (weakDerivDisk 1 (lap2RClosed Z)) ^ 2 ≤
        (2 * Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t)) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (hcomp 1) 2
    nlinarith [sq_nonneg (Real.exp (α * t) * Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t))]
  exact le_of_sq_le_sq hsq (by have := Real.rpow_nonneg hL.le (-(1 / 2 : ℝ)); positivity)

set_option maxHeartbeats 800000 in
/-- Build the `.streakGradient` `DiskTests` witness and associated `E0z2` bounds. -/
theorem build_streakGradient_diskTests {Lz ν μ c0 Tmax T K : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν) (hμ : 0 < μ)
    (hc0 : 0 < c0) (_hc0' : c0 ≤ (1 / 4 : ℝ) * min lambda1Disk 1) (hc0μ : c0 * ν ≤ μ)
    (hK : highDiskTestsK Lz hL HL ≤ K)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo (0 : ℝ) T)) :
    let α := c0 * ν
    let Z_w : ℝ → Space2 → ℝ := fun t y => Real.exp (α * t) * zeroModeAxial Lz (u t) y
    let A_lap := sSup ((fun t => normL2Disk (lap2R (Z_w t)) ^ 2) '' Ioo 0 T)
    let Z_lap := timeL2 T (fun t => normGradL2Disk (lap2R (Z_w t))) ^ 2
    let E0z2 := 60 * Real.sqrt (A_lap + ν * Z_lap)
    let E0h := zeroRollEnergy Lz ν c0 u T
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfH2 := sSup ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfLinf := sSup ((fun t => normLinfPipe Lz (w t)) '' Ioo 0 T)
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let dv_LinfL4 := v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ)
    let dv_L2L4 := gradv_L2L2 ^ (1 / 4 : ℝ) * v_L2H2 ^ (3 / 4 : ℝ)
    0 ≤ E0z2 ∧
    (∀ t ∈ Icc (0 : ℝ) T, Real.exp (c0 * ν * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2) ∧
    timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) ≤
      ν ^ (-(1 / 2 : ℝ)) * E0z2 ∧
    (ZeroStreakTrace Lz Tmax u →
      DiskTests (diskLaw .streakGradient Lz (c0 * ν) T u P) K ν c0 (normH3Pipe Lz u_in)
        (ν ^ (-(1 / 2 : ℝ)) * E0h + (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4)) E0h E0z2) := by
  intro α Z_w A_lap Z_lap E0z2 E0h w v_LinfH1 v_LinfH2 v_LinfLinf gradv_L2L2 v_L2H2 dv_LinfL4 dv_L2L4
  have hα : 0 ≤ α := mul_nonneg hc0.le hν.le
  have hlam : 1 ≤ lambda1Disk := by linarith only [HL.lambda1_disk_gt]
  have hK1 : 1 ≤ K := (highDiskTestsK_ge_one Lz hL HL).trans hK
  have hK600 : 600 ≤ K := (le_max_left _ _).trans hK
  have hK_Lz : 6 * Lz ^ (-(1 / 2 : ℝ)) ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hK_L4 : 6 * Lz ^ (-(1 / 2 : ℝ)) * pipeL4Const Lz ^ 2 ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hK))
  have htrace_uncond : ZeroStreakTrace Lz Tmax u := streak_wall hL hν hs
  obtain ⟨hm_sm, hz_sm, hwall⟩ := disk_mean_smooth hL hs
  have hexp_d : ContDiff ℝ ∞ (fun p : ℝ × Space2 => Real.exp (α * p.1)) := by fun_prop
  let Z_cl : ℝ × Space2 → ℝ := fun p => Z_w p.1 p.2
  have hZ_sm : ContDiffOn ℝ ∞ Z_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := hexp_d.contDiffOn.mul hz_sm
  have hZ_slice_sm (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ContDiffOn ℝ ∞ (Z_w t) ClosedDisk :=
    hZ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hZ_wall (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : radSq2 y = 1) : Z_w t y = 0 := by
    dsimp only [Z_w]; rw [(hwall t ht y hy).2, mul_zero]
  have hZ_lap_wall (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : radSq2 y = 1) :
      lap2RClosed (Z_w t) y = 0 := by
    have hzt : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
      hz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨ht, hz⟩
    have h1 := zeroStreakTrace_lap2RClosed_wall hL hs htrace_uncond ht hy
    have hscale1 (k : Fin 2) (z : Space2) (hz : z ∈ ClosedDisk) :
        diskD k (Z_w t) z = Real.exp (α * t) * diskD k (zeroModeAxial Lz (u t)) z := by
      unfold diskD Z_w
      change fderivWithin ℝ (Real.exp (α * t) • zeroModeAxial Lz (u t)) ClosedDisk z (basis2 k) = _
      rw [fderivWithin_const_smul (closedDisk_unique z hz) (hzt.differentiableOn (by simp) z hz)]; rfl
    have hscale2 (k : Fin 2) :
        diskD k (diskD k (Z_w t)) y = Real.exp (α * t) * diskD k (diskD k (zeroModeAxial Lz (u t))) y := by
      rw [diskD_congr_closed (hscale1 k) hy.le k]
      unfold diskD
      change fderivWithin ℝ (Real.exp (α * t) • diskD k (zeroModeAxial Lz (u t))) ClosedDisk y (basis2 k) = _
      rw [fderivWithin_const_smul (closedDisk_unique y hy.le)
        ((diskD_contDiffOn hzt k).differentiableOn (by simp) y hy.le)]; rfl
    unfold lap2RClosed; rw [hscale2 0, hscale2 1, ← mul_add]; exact (congrArg _ h1).trans (mul_zero _)
  have hAlap_nn : 0 ≤ A_lap := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _)
  have hE0z2_nn : 0 ≤ E0z2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hE0h_nn : 0 ≤ E0h := zeroRollEnergy_nonneg _ _ _ _ _
  have hlap_le_H2 (t : ℝ) (ht : t ∈ Ioo 0 Tmax) :
      normL2Disk (lap2R (Z_w t)) ≤ 2 * Real.exp (α * t) * normH2Disk (zeroModeAxial Lz (u t)) := by
    have hzt : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
      hz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
    have hZw_H2 : normH2Disk (Z_w t) = Real.exp (α * t) * normH2Disk (zeroModeAxial Lz (u t)) :=
      (disk_weight_norms hzt (Real.exp_pos _).le).2.2
    have hlap_ae : lap2R (Z_w t) =ᵐ[diskMeasure]
        fun y => diskD 0 (diskD 0 (Z_w t)) y + diskD 1 (diskD 1 (Z_w t)) y := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (lap2RClosed_eq hy).symm
    rw [normL2Disk_congr_ae hlap_ae]
    have hd2 (i : Fin 2) : MemLp (diskD i (diskD i (Z_w t))) 2 diskMeasure ∧
        normL2Disk (diskD i (diskD i (Z_w t))) ≤ normH2Disk (Z_w t) := by
      have hm := disk_memLp_two (diskD_contDiffOn (diskD_contDiffOn (hZ_slice_sm t ht) i) i).continuousOn
      refine ⟨hm, ?_⟩
      have h1 : weakDerivDisk i (Z_w t) =ᵐ[diskMeasure] diskD i (Z_w t) := by
        filter_upwards [disk_weakDeriv_eq_ae (hZ_slice_sm t ht) i,
          ae_restrict_mem disk_isOpen.measurableSet] with y h1' hy
        rw [h1', diskD_eq_partial2 hy i]
      have hcl := disk_classical_weakDeriv (diskD_contDiffOn (hZ_slice_sm t ht) i) i
      have hwk : HasWeakDerivDisk i (weakDerivDisk i (Z_w t)) (partial2 i (diskD i (Z_w t))) :=
        ⟨hcl.1.ae_eq h1.symm, hcl.2.1, fun φ hφ =>
          (integral_congr_ae (h1.mono fun y hy => congrArg (partial2 i φ y • ·) hy)).trans (hcl.2.2 φ hφ)⟩
      have h2 : diskD i (diskD i (Z_w t)) =ᵐ[diskMeasure] weakDerivDisk i (weakDerivDisk i (Z_w t)) := by
        refine EventuallyEq.trans ?_ (disk_weak_unique (weakDerivDisk_spec hwk) hwk).symm
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using diskD_eq_partial2 hy i
      rw [normL2Disk_congr_ae h2]
      have hhess : normL2Disk (weakDerivDisk i (weakDerivDisk i (Z_w t))) ≤ normHessL2Disk (Z_w t) := by
        apply Real.le_sqrt_of_sq_le
        calc normL2Disk (weakDerivDisk i (weakDerivDisk i (Z_w t))) ^ 2
            ≤ ∑ k : Fin 2, normL2Disk (weakDerivDisk i (weakDerivDisk k (Z_w t))) ^ 2 :=
              Finset.single_le_sum (f := fun k => normL2Disk (weakDerivDisk i (weakDerivDisk k (Z_w t))) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          _ ≤ ∑ l : Fin 2, ∑ k : Fin 2, normL2Disk (weakDerivDisk l (weakDerivDisk k (Z_w t))) ^ 2 :=
              Finset.single_le_sum (f := fun l => ∑ k : Fin 2, normL2Disk (weakDerivDisk l (weakDerivDisk k (Z_w t))) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact hhess.trans (normHessL2Disk_le_normH2Disk _)
    linarith [normL2Disk_add_le' (hd2 0).1 (hd2 1).1, (hd2 0).2, (hd2 1).2, hZw_H2]
  have hH2_z_cont : ContinuousOn (fun t => Real.exp (α * t) * normH2Disk (zeroModeAxial Lz (u t))) (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (zeroModeAxial_H2_continuousOn_Ico hL hs hH2_all hH2_cont)).mono (Icc_subset_Ico_right hT.2)
  have hlap_bdd : BddAbove ((fun t => normL2Disk (lap2R (Z_w t))) '' Ioo 0 T) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hH2_z_cont).bddAbove
    refine ⟨2 * max M 0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have h1 : Real.exp (α * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ max M 0 :=
      (hM (mem_image_of_mem _ (Ioo_subset_Icc_self ht))).trans (le_max_left M 0)
    linarith [hlap_le_H2 t htm]
  have hlap_sq_bdd : BddAbove ((fun t => normL2Disk (lap2R (Z_w t)) ^ 2) '' Ioo 0 T) := by
    obtain ⟨M, hM⟩ := hlap_bdd
    refine ⟨max M 0 ^ 2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg ((hM (mem_image_of_mem _ ht)).trans (le_max_left M 0)) 2
  have hH2_Ioo : ∀ t ∈ Ioo 0 T, Real.exp (α * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2 := by
    intro t ht
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hzt : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
      hz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
    rw [← (disk_weight_norms hzt (Real.exp_pos (α * t)).le).2.2]
    have hgr := disk_H2_le_sqrt3_lap (hZ_slice_sm t htm) (hZ_wall t htm) hlam
    have hlap_le : normL2Disk (lap2R (Z_w t)) ≤ Real.sqrt (A_lap + ν * Z_lap) :=
      Real.le_sqrt_of_sq_le ((le_csSup hlap_sq_bdd (mem_image_of_mem _ ht)).trans
        (le_add_of_nonneg_right (mul_nonneg hν.le (sq_nonneg _))))
    have hsq3 : Real.sqrt 3 ≤ 60 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact hgr.trans (mul_le_mul hsq3 hlap_le ENNReal.toReal_nonneg (by norm_num))
  have hH2_Icc : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (α * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2 := by
    intro t ht
    have hcl : t ∈ closure (Ioo (0 : ℝ) T) := by rw [closure_Ioo hT.1.ne]; exact ht
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := hcl
    have hlim := (hH2_z_cont t ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hseq_mem n)))
    exact le_of_tendsto hlim (Eventually.of_forall fun n => hH2_Ioo (seq n) (hseq_mem n))
  -- Closed-disk smooth derivatives of `Z_w`.
  let DZ_cl (i : Fin 2) : ℝ × Space2 → ℝ := diskSpaceD Tmax i Z_cl
  let D2Z_cl (i : Fin 2) : ℝ × Space2 → ℝ := diskSpaceD Tmax i (DZ_cl i)
  let lapZ_cl : ℝ × Space2 → ℝ := fun p => D2Z_cl 0 p + D2Z_cl 1 p
  let gradLapZ_cl : ℝ × Space2 → Space2 := fun p =>
    mkSpace2 (diskSpaceD Tmax 0 lapZ_cl p) (diskSpaceD Tmax 1 lapZ_cl p)
  have hDZ_sm (i : Fin 2) : ContDiffOn ℝ ∞ (DZ_cl i) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    diskSpaceD_smooth hZ_sm i
  have hD2Z_sm (i : Fin 2) : ContDiffOn ℝ ∞ (D2Z_cl i) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    diskSpaceD_smooth (hDZ_sm i) i
  have hlapZ_sm : ContDiffOn ℝ ∞ lapZ_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hD2Z_sm 0).add (hD2Z_sm 1)
  have hgradLapZ_sm : ContDiffOn ℝ ∞ gradLapZ_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := by
    have he : gradLapZ_cl = fun p => diskSpaceD Tmax 0 lapZ_cl p • basis2 0 +
        diskSpaceD Tmax 1 lapZ_cl p • basis2 1 := by
      funext p; ext i; fin_cases i <;> simp [gradLapZ_cl, mkSpace2, basis2]
    rw [he]
    exact ((diskSpaceD_smooth hlapZ_sm 0).smul contDiffOn_const).add
      ((diskSpaceD_smooth hlapZ_sm 1).smul contDiffOn_const)
  have hlapZ_eq (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ ClosedDisk) :
      lapZ_cl (t, y) = lap2RClosed (Z_w t) y := by
    have hstep (i : Fin 2) : D2Z_cl i (t, y) = diskD i (diskD i (Z_w t)) y := by
      dsimp only [D2Z_cl]
      rw [diskSpaceD_eq_diskD (hDZ_sm i) ht hy i]
      exact diskD_congr_closed (fun z hz => diskSpaceD_eq_diskD hZ_sm ht hz i) hy i
    unfold lapZ_cl lap2RClosed; rw [hstep 0, hstep 1]
  have hgradLapZ_eq (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (y : Space2) (hy : y ∈ ClosedDisk) :
      gradLapZ_cl (t, y) = grad2RClosed (lap2RClosed (Z_w t)) y := by
    have hstep (i : Fin 2) : diskSpaceD Tmax i lapZ_cl (t, y) = diskD i (lap2RClosed (Z_w t)) y := by
      rw [diskSpaceD_eq_diskD hlapZ_sm ht hy i]
      exact diskD_congr_closed (fun z hz => hlapZ_eq t ht z hz) hy i
    ext i; fin_cases i <;> simp [gradLapZ_cl, grad2RClosed, mkSpace2, hstep]
  -- Continuity and `MemLp 2` of `t ↦ normGradL2Disk (lap2R (Z_w t))` and `t ↦ e^{αt} normH3Disk (z t)`.
  have hgradLap_cont : ContinuousOn (fun t => normGradL2Disk (lap2R (Z_w t))) (Ioo 0 Tmax) := by
    have hc : ContinuousOn (fun t => Real.sqrt (∫ y in Disk, ‖gradLapZ_cl (t, y)‖ ^ 2)) (Ioo 0 Tmax) :=
      (disk_integral_contOn (hgradLapZ_sm.continuousOn.norm.pow 2)).sqrt
    refine hc.congr fun t ht => ?_
    have hlap_ae : lap2R (Z_w t) =ᵐ[diskMeasure] lap2RClosed (Z_w t) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (lap2RClosed_eq hy).symm
    rw [normGradL2Disk_congr_ae hlap_ae, ← Real.sqrt_sq (show 0 ≤ normGradL2Disk (lap2RClosed (Z_w t)) from Real.sqrt_nonneg _),
      normGradL2Disk_sq_eq_classical (lap2RClosed_contDiffOn (hZ_slice_sm t ht))]
    congr 1; refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
    rw [hgradLapZ_eq t ht y (disk_sub_closed hy), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [grad2RClosed, mkSpace2, diskD_eq_partial2 hy]
  have hgradLap_mem : MemLp (fun t => normGradL2Disk (lap2R (Z_w t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hmeas : AEStronglyMeasurable (fun t => normGradL2Disk (lap2R (Z_w t)))
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      (hgradLap_cont.mono (Ioo_subset_Ioo le_rfl hT.2.le)).aestronglyMeasurable measurableSet_Ioo
    apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
    refine (hH3_int.const_mul ((4 * Real.exp (α * T) * Lz ^ (-(1 / 2 : ℝ))) ^ 2)).mono' (hmeas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hexp : Real.exp (α * t) ≤ Real.exp (α * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hα)
    have h1 : normGradL2Disk (lap2R (Z_w t)) ≤
        4 * Real.exp (α * T) * Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t) := by
      refine (zeroModeAxial_gradLap_le_H3 (α := α) hL hs htm).trans ?_
      have hnn1 : 0 ≤ Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz (u t) :=
        mul_nonneg (Real.rpow_nonneg hL.le _) (Real.sqrt_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 4)) hnn1
      simpa only [mul_assoc] using h2
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ normGradL2Disk (lap2R (Z_w t)) from Real.sqrt_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hH3_z_cont : ContinuousOn (fun t => normH3Disk (zeroModeAxial Lz (u t))) (Ioo 0 Tmax) := by
    let D3Z (i j k : Fin 2) : ℝ × Space2 → ℝ :=
      diskSpaceD Tmax i (diskSpaceD Tmax j (diskSpaceD Tmax k (fun p => zeroModeAxial Lz (u p.1) p.2)))
    have hD3Z_sm (i j k : Fin 2) : ContDiffOn ℝ ∞ (D3Z i j k) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      diskSpaceD_smooth (diskSpaceD_smooth (diskSpaceD_smooth hz_sm k) j) i
    have hD3_c : ContinuousOn (fun t => normD3L2Disk (zeroModeAxial Lz (u t)) ^ 2) (Ioo 0 Tmax) := by
      have hc : ContinuousOn (fun t => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          ∫ y in Disk, ‖D3Z i j k (t, y)‖ ^ 2) (Ioo 0 Tmax) :=
        continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
          continuousOn_finsetSum _ fun k _ => disk_integral_contOn ((hD3Z_sm i j k).continuousOn.norm.pow 2)
      refine hc.congr fun t ht => ?_
      have hzt : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
        hz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
      unfold normD3L2Disk
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hwk1 : weakDerivDisk k (zeroModeAxial Lz (u t)) =ᵐ[diskMeasure]
          fun y => diskSpaceD Tmax k (fun p => zeroModeAxial Lz (u p.1) p.2) (t, y) := by
        filter_upwards [disk_weakDeriv_eq_ae hzt k, ae_restrict_mem disk_isOpen.measurableSet] with y h1 hy
        rw [h1, ← diskSpaceD_eq_partial2 hz_sm ht hy k]
      have hstep {g : ℝ × Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo 0 Tmax ×ˢ ClosedDisk))
          {v : Space2 → ℝ} (hv : v =ᵐ[diskMeasure] fun y => g (t, y)) (l : Fin 2) :
          weakDerivDisk l v =ᵐ[diskMeasure] fun y => diskSpaceD Tmax l g (t, y) := by
        have hgt : ContDiffOn ℝ ∞ (fun y => g (t, y)) ClosedDisk :=
          hg.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
        have hcl := disk_classical_weakDeriv hgt l
        have hwk : HasWeakDerivDisk l v (partial2 l (fun y => g (t, y))) :=
          ⟨hcl.1.ae_eq hv.symm, hcl.2.1, fun φ hφ =>
            (integral_congr_ae (hv.mono fun y hy => congrArg (partial2 l φ y • ·) hy)).trans (hcl.2.2 φ hφ)⟩
        refine (disk_weak_unique (weakDerivDisk_spec hwk) hwk).trans ?_
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using
          (diskSpaceD_eq_partial2 hg ht hy l).symm
      have hwk2 := hstep (diskSpaceD_smooth hz_sm k) hwk1 j
      have hwk3 := hstep (diskSpaceD_smooth (diskSpaceD_smooth hz_sm k) j) hwk2 i
      have hm : MemLp (fun y => D3Z i j k (t, y)) 2 diskMeasure :=
        disk_memLp_two ((hD3Z_sm i j k).continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩)
      rw [normL2Disk_congr_ae hwk3, normL2Disk_sq_eq_integral hm]
    unfold normH3Disk
    exact (((zeroMode_H2_continuousOn hL hs).2.pow 2).add hD3_c).sqrt
  have hH3_timeL2 : timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) ≤
      ν ^ (-(1 / 2 : ℝ)) * E0z2 := by
    have hpt (t : ℝ) (ht : t ∈ Ioo 0 T) :
        Real.exp (α * t) * normH3Disk (zeroModeAxial Lz (u t)) ≤ 60 * normGradL2Disk (lap2R (Z_w t)) := by
      have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      have hzt : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
        hz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
      rw [← normH3Disk_smul_scalar (Real.exp_pos (α * t)) hzt]
      exact disk_scalar_H3_le_grad_lap (hZ_slice_sm t htm) (hZ_wall t htm) (hZ_lap_wall t htm) hlam
    have hmeas : AEStronglyMeasurable (fun t => Real.exp (α * t) * normH3Disk (zeroModeAxial Lz (u t)))
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hH3_z_cont).mono
        (Ioo_subset_Ioo le_rfl hT.2.le)).aestronglyMeasurable measurableSet_Ioo
    have hle : timeL2 T (fun t => Real.exp (α * t) * normH3Disk (zeroModeAxial Lz (u t))) ≤
        60 * timeL2 T (fun t => normGradL2Disk (lap2R (Z_w t))) := by
      rw [← timeL2_const_mul (by norm_num : (0 : ℝ) ≤ 60)]
      apply ENNReal.toReal_mono (hgradLap_mem.const_mul 60).eLpNorm_lt_top.ne
      refine eLpNorm_mono_ae hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (show 0 ≤ normH3Disk (zeroModeAxial Lz (u t)) from Real.sqrt_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (by norm_num) (show 0 ≤ normGradL2Disk (lap2R (Z_w t)) from Real.sqrt_nonneg _))]
      exact hpt t ht
    have hZlap_le : timeL2 T (fun t => normGradL2Disk (lap2R (Z_w t))) ≤
        ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (A_lap + ν * Z_lap) := by
      have hsq : ν * Z_lap ≤ Real.sqrt (A_lap + ν * Z_lap) ^ 2 := by
        rw [Real.sq_sqrt (add_nonneg hAlap_nn (mul_nonneg hν.le (sq_nonneg _)))]
        exact le_add_of_nonneg_left hAlap_nn
      apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hν.le _) (Real.sqrt_nonneg _))
      rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν.le,
        show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      exact (le_inv_mul_iff₀ hν).mpr hsq
    exact hle.trans ((mul_le_mul_of_nonneg_left hZlap_le (by norm_num)).trans_eq (by dsimp only [E0z2]; ring))
  refine ⟨hE0z2_nn, hH2_Icc, hH3_timeL2, ?_⟩
  intro _htrace
  -- Closed-disk smooth fields for `.streakGradient`.
  let Zt_cl : ℝ × Space2 → ℝ := diskTimeD Tmax Z_cl
  let dt_cl : ℝ × Space2 → Space2 := fun p =>
    mkSpace2 (diskSpaceD Tmax 0 Zt_cl p) (diskSpaceD Tmax 1 Zt_cl p)
  let base_cl : ℝ × Space2 → Space2 := fun p => mkSpace2 (DZ_cl 0 p) (DZ_cl 1 p)
  let negGradLap_cl : ℝ × Space2 → Space2 := fun p => -gradLapZ_cl p
  let lift_s : ℝ × Space2 → ℝ := fun p =>
    2 * (p.2 0 * (Real.exp (α * p.1) * zeroModeHoriz Lz (u p.1) p.2 0) +
         p.2 1 * (Real.exp (α * p.1) * zeroModeHoriz Lz (u p.1) p.2 1))
  let fz_s : ℝ × Space2 → ℝ := fun p =>
    -(Real.exp (α * p.1) * axialCLM (axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) (embedDisk p.2)))
  let src_s : ℝ × Space2 → ℝ := fun p => lift_s p + fz_s p
  let source_cl : ℝ × Space2 → Space2 := fun p =>
    mkSpace2 (diskSpaceD Tmax 0 src_s p) (diskSpaceD Tmax 1 src_s p)
  let advZ_s : ℝ × Space2 → ℝ := fun p =>
    ∑ i : Fin 2, zeroModeHoriz Lz (u p.1) p.2 i * DZ_cl i p
  let nonlin_cl : ℝ × Space2 → Space2 := fun p =>
    -mkSpace2 (diskSpaceD Tmax 0 advZ_s p) (diskSpaceD Tmax 1 advZ_s p)
  have hZt_sm : ContDiffOn ℝ ∞ Zt_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := diskTimeD_smooth hZ_sm
  have hmk_sm {f g : ℝ × Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo 0 Tmax ×ˢ ClosedDisk))
      (hg : ContDiffOn ℝ ∞ g (Ioo 0 Tmax ×ˢ ClosedDisk)) :
      ContDiffOn ℝ ∞ (fun p => mkSpace2 (f p) (g p)) (Ioo 0 Tmax ×ˢ ClosedDisk) := by
    have he : (fun p => mkSpace2 (f p) (g p)) = fun p => f p • basis2 0 + g p • basis2 1 := by
      funext p; ext i; fin_cases i <;> simp [mkSpace2, basis2]
    rw [he]; exact (hf.smul contDiffOn_const).add (hg.smul contDiffOn_const)
  have hdt_sm : ContDiffOn ℝ ∞ dt_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    hmk_sm (diskSpaceD_smooth hZt_sm 0) (diskSpaceD_smooth hZt_sm 1)
  have hbase_sm : ContDiffOn ℝ ∞ base_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    hmk_sm (hDZ_sm 0) (hDZ_sm 1)
  have hnegGL_sm : ContDiffOn ℝ ∞ negGradLap_cl (Ioo 0 Tmax ×ˢ ClosedDisk) := hgradLapZ_sm.neg
  have hlift_sm : ContDiffOn ℝ ∞ lift_s (Ioo 0 Tmax ×ˢ ClosedDisk) := by
    have hW_sm : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => Real.exp (α * p.1) • zeroModeHoriz Lz (u p.1) p.2)
        (Ioo 0 Tmax ×ˢ ClosedDisk) := hexp_d.contDiffOn.smul hm_sm
    have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => p.2 0) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => p.2 1) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
    have hw0 := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW_sm
    have hw1 := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW_sm
    exact contDiffOn_const.mul ((h0.mul hw0).add (h1.mul hw1))
  have hfz_sm : ContDiffOn ℝ ∞ fz_s (Ioo 0 Tmax ×ˢ ClosedDisk) := by
    have hemb : ContDiff ℝ ∞ (fun p : ℝ × Space2 => (p.1, embedDisk p.2)) :=
      contDiff_fst.prodMk (embedDisk.contDiff.comp contDiff_snd)
    have hmap : MapsTo (fun p : ℝ × Space2 => (p.1, embedDisk p.2))
        (Ioo 0 Tmax ×ˢ ClosedDisk) (closedTube Tmax) := fun _ hp => ⟨hp.1, hp.2⟩
    have hmean := mean_closed_smooth (u := fun s x => advNonZeroCl Lz Tmax u (s, x)) hL.le
      (advNonZeroCl_smooth hL hs)
    exact (hexp_d.contDiffOn.mul (axialCLM.contDiff.comp_contDiffOn (hmean.comp hemb.contDiffOn hmap))).neg
  have hsrc_s_sm : ContDiffOn ℝ ∞ src_s (Ioo 0 Tmax ×ˢ ClosedDisk) := hlift_sm.add hfz_sm
  have hsource_sm : ContDiffOn ℝ ∞ source_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    hmk_sm (diskSpaceD_smooth hsrc_s_sm 0) (diskSpaceD_smooth hsrc_s_sm 1)
  have hadvZ_sm : ContDiffOn ℝ ∞ advZ_s (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    ContDiffOn.sum fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hm_sm).mul (hDZ_sm i)
  have hnonlin_sm : ContDiffOn ℝ ∞ nonlin_cl (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hmk_sm (diskSpaceD_smooth hadvZ_sm 0) (diskSpaceD_smooth hadvZ_sm 1)).neg
  -- Time signals for `source` and `nonlinear`.
  obtain ⟨hfl_inf_all, _, _⟩ := high_agmon_sup (μ := μ) hL hs hT hH2_all hH2_cont
  have hH1_bdd : BddAbove ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image (fluctuation_normH1_continuousOn (μ := μ) hL hs hT.2)
  have hH2_bdd : BddAbove ((fun s => normH2Pipe Lz (w s)) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image ((high_H2_continuous (μ := μ) hL hs hH2_all hH2_cont).mono
      fun _ hs' => ⟨hs'.1, hs'.2.trans_lt hT.2⟩)
  obtain ⟨hw_G_mem, hw_H2_mem, _⟩ := high_time_signals_memLp hL hμ.le hs hT hH3_int
  obtain ⟨hq_mem, hq_bd⟩ := quarterTime_bound hw_G_mem hw_H2_mem
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  have hBh_mem : MemLp (fun s => Real.exp (α * s) * normH2Disk (zeroModeHoriz Lz (u s))) 2
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    disk_B_mem hT (zeroMode_H2_continuousOn hL hs).1 (zeroMode_H2_sq_integrable hL hc0.le hν hs hT).1
  have hBh_timeL2 : timeL2 T (fun s => Real.exp (α * s) * normH2Disk (zeroModeHoriz Lz (u s))) ≤
      ν ^ (-(1 / 2 : ℝ)) * E0h := by
    have hsq : ν * timeL2 T (fun s => Real.exp (α * s) * normH2Disk (zeroModeHoriz Lz (u s))) ^ 2 ≤ E0h ^ 2 := by
      dsimp only [E0h, zeroRollEnergy]; rw [Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hν.le _) hE0h_nn)
    rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hν.le,
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    exact (le_inv_mul_iff₀ hν).mpr hsq
  have hmeanFields := meanFields_smooth_tube (α := α) hL hs
  -- Build a `.streakGradient` `DiskSample` on `Ioo b c` for any `0 < b < c ≤ T`.
  have mkSample (b c : ℝ) (hb : 0 < b) (hbc : b < c) (hc : c ≤ T) :
      ∃ S : DiskSample ν c0,
        S.initial = normL2Disk (lap2R (Z_w b)) ∧
        S.final = normL2Disk (lap2R (Z_w c)) ∧
        S.D ^ 2 = ∫ t in Ioo b c, normGradL2Disk (lap2R (Z_w t)) ^ 2 ∧
        diskLaw .streakGradient Lz (c0 * ν) T u P S.dt S.diffusion S.base S.source
          (S.nonlinear + S.skew + S.feedback) ∧
        S.inputs K (ν ^ (-(1 / 2 : ℝ)) * E0h + (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4)) E0h E0z2 := by
    have hsub : Icc b c ×ˢ ClosedDisk ⊆ Ioo 0 Tmax ×ˢ ClosedDisk :=
      Set.prod_mono (fun s hs' => ⟨hb.trans_le hs'.1, hs'.2.trans_lt (hc.trans_lt hT.2)⟩) Subset.rfl
    have hc_tm : c < Tmax := hc.trans_lt hT.2
    have hdt_c : ContinuousOn dt_cl (Icc b c ×ˢ ClosedDisk) := hdt_sm.continuousOn.mono hsub
    have hngl_c : ContinuousOn negGradLap_cl (Icc b c ×ˢ ClosedDisk) := hnegGL_sm.continuousOn.mono hsub
    have hbase_c : ContinuousOn base_cl (Icc b c ×ˢ ClosedDisk) := hbase_sm.continuousOn.mono hsub
    have hsrc_c : ContinuousOn source_cl (Icc b c ×ˢ ClosedDisk) := hsource_sm.continuousOn.mono hsub
    have hnl_c : ContinuousOn nonlin_cl (Icc b c ×ˢ ClosedDisk) := hnonlin_sm.continuousOn.mono hsub
    let dtV := mkDiskVec hdt_c
    let testV := mkDiskVec hngl_c
    let baseV := mkDiskVec hbase_c
    let srcV := mkDiskVec hsrc_c
    let nlV := mkDiskVec hnl_c
    let Dval := Real.sqrt (∫ t in Ioo b c, normGradL2Disk (lap2R (Z_w t)) ^ 2)
    have hD_nn : 0 ≤ Dval := Real.sqrt_nonneg _
    have hD_sq : Dval ^ 2 = ∫ t in Ioo b c, normGradL2Disk (lap2R (Z_w t)) ^ 2 :=
      Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _)
    -- `time_parts`: `inner ℝ dtV testV = (‖ΔZ_w c‖₂² - ‖ΔZ_w b‖₂²) / 2`
    have htime_parts : inner ℝ dtV testV =
        (normL2Disk (lap2R (Z_w c)) ^ 2 - normL2Disk (lap2R (Z_w b)) ^ 2) / 2 := by
      rw [mkDiskVec_inner hdt_c hngl_c]
      have hslice (t : ℝ) (ht : t ∈ Ioo b c) :
          (∫ y in Disk, inner ℝ (dt_cl (t, y)) (negGradLap_cl (t, y))) =
          ∫ y in Disk, diskTimeD Tmax lapZ_cl (t, y) * lapZ_cl (t, y) := by
        have htm : t ∈ Ioo 0 Tmax := ⟨hb.trans ht.1, ht.2.trans hc_tm⟩
        have hZt_t : ContDiffOn ℝ ∞ (fun y => Zt_cl (t, y)) ClosedDisk :=
          hZt_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
        have hlap_t : ContDiffOn ℝ ∞ (lap2RClosed (Z_w t)) ClosedDisk :=
          lap2RClosed_contDiffOn (hZ_slice_sm t htm)
        have h1 : (∫ y in Disk, inner ℝ (dt_cl (t, y)) (negGradLap_cl (t, y))) =
            ∫ y in Disk, inner ℝ (grad2R (fun z => Zt_cl (t, z)) y) (-grad2R (lap2RClosed (Z_w t)) y) := by
          refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
          have hdt_eq : dt_cl (t, y) = grad2R (fun z => Zt_cl (t, z)) y := by
            ext i; fin_cases i <;> simp [dt_cl, grad2R, mkSpace2, diskSpaceD_eq_partial2 hZt_sm htm hy]
          have hngl_eq : negGradLap_cl (t, y) = -grad2R (lap2RClosed (Z_w t)) y := by
            dsimp only [negGradLap_cl]; rw [hgradLapZ_eq t htm y (disk_sub_closed hy), grad2RClosed_eq hy]
          rw [hdt_eq, hngl_eq]
        rw [h1, disk_grad_neg_grad_eq_lap hZt_t hlap_t (hZ_lap_wall t htm)]
        refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
        rw [hlapZ_eq t htm y (disk_sub_closed hy)]
        congr 1
        -- `lap2R (fun z => Zt_cl (t, z)) y = diskTimeD Tmax lapZ_cl (t, y)` by Schwarz symmetry!
        have hstep (i : Fin 2) : partial2 i (partial2 i (fun z => Zt_cl (t, z))) y =
            diskTimeD Tmax (D2Z_cl i) (t, y) := by
          rw [diskTimeD_space_comm (hDZ_sm i) htm hy i,
            diskSpaceD_eq_partial2 (diskTimeD_smooth (hDZ_sm i)) htm hy i]
          have hev : (fun z => diskTimeD Tmax (DZ_cl i) (t, z)) =ᶠ[𝓝 y] partial2 i (fun z => Zt_cl (t, z)) := by
            filter_upwards [disk_isOpen.mem_nhds hy] with z hz
            rw [diskTimeD_space_comm hZ_sm htm hz i, diskSpaceD_eq_partial2 hZt_sm htm hz i]
          exact (congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hev.fderiv_eq).symm
        have hsum_d := (diskTimeD_hasDerivAt (hD2Z_sm 0) htm (disk_sub_closed hy)).add
          (diskTimeD_hasDerivAt (hD2Z_sm 1) htm (disk_sub_closed hy))
        have hlap_d := diskTimeD_hasDerivAt hlapZ_sm htm (disk_sub_closed hy)
        unfold lap2R; rw [Fin.sum_univ_two, hstep 0, hstep 1, hlap_d.unique hsum_d]
      rw [setIntegral_congr_fun measurableSet_Ioo hslice]
      have hlap_t_c : ContinuousOn (diskTimeD Tmax lapZ_cl) (Icc b c ×ˢ ClosedDisk) :=
        (diskTimeD_smooth hlapZ_sm).continuousOn.mono hsub
      have hlap_c : ContinuousOn lapZ_cl (Icc b c ×ˢ ClosedDisk) := hlapZ_sm.continuousOn.mono hsub
      have hint_prod : Integrable (fun p : ℝ × Space2 => diskTimeD Tmax lapZ_cl p * lapZ_cl p)
          ((volume.restrict (Ioo b c)).prod (volume.restrict Disk)) := by
        rw [Measure.prod_restrict]
        exact ((hlap_t_c.mul hlap_c).integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)
      rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
      have hftc_y (y : Space2) (hy : y ∈ Disk) :
          (∫ t in Ioo b c, diskTimeD Tmax lapZ_cl (t, y) * lapZ_cl (t, y)) =
            (lapZ_cl (c, y) ^ 2 - lapZ_cl (b, y) ^ 2) / 2 := by
        have hder (t : ℝ) (ht : t ∈ Ioo b c) :
            HasDerivAt (fun s => lapZ_cl (s, y) ^ 2 / 2)
              (diskTimeD Tmax lapZ_cl (t, y) * lapZ_cl (t, y)) t := by
          have ht_tm : t ∈ Ioo 0 Tmax := ⟨hb.trans ht.1, ht.2.trans hc_tm⟩
          have hd := ((diskTimeD_hasDerivAt hlapZ_sm ht_tm (disk_sub_closed hy)).pow 2).div_const 2
          refine hd.congr_deriv ?_; ring
        have hc_fn : ContinuousOn (fun s => lapZ_cl (s, y) ^ 2 / 2) (Icc b c) :=
          ((hlap_c.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs' => ⟨hs', disk_sub_closed hy⟩).pow 2).div_const 2
        have hint_t : IntervalIntegrable (fun s => diskTimeD Tmax lapZ_cl (s, y) * lapZ_cl (s, y)) volume b c :=
          ((hlap_t_c.mul hlap_c).comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs' => ⟨hs', disk_sub_closed hy⟩).intervalIntegrable_of_Icc hbc.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc.le hc_fn hder hint_t
        rw [intervalIntegral.integral_of_le hbc.le, integral_Ioc_eq_integral_Ioo] at hftc
        rw [hftc, sub_div]
      rw [setIntegral_congr_fun disk_isOpen.measurableSet hftc_y]
      have hL2_at (t : ℝ) (ht : t ∈ Ioo 0 Tmax) :
          (∫ y in Disk, lapZ_cl (t, y) ^ 2) = normL2Disk (lap2R (Z_w t)) ^ 2 := by
        have hae : lap2R (Z_w t) =ᵐ[diskMeasure] fun y => lapZ_cl (t, y) := by
          filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
          rw [hlapZ_eq t ht y (disk_sub_closed hy), lap2RClosed_eq hy]
        have hm : MemLp (fun y => lapZ_cl (t, y)) 2 diskMeasure :=
          disk_memLp_two (hlapZ_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht, hy⟩)
        rw [normL2Disk_congr_ae hae, normL2Disk_sq_eq_integral hm]
        exact setIntegral_congr_fun disk_isOpen.measurableSet fun y _ => by simp [Real.norm_eq_abs]
      have hi_c : Integrable (fun y => lapZ_cl (c, y) ^ 2) diskMeasure :=
        continuous_disk_integrable ((hlap_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy => ⟨⟨hbc.le, le_rfl⟩, hy⟩).pow 2)
      have hi_b : Integrable (fun y => lapZ_cl (b, y) ^ 2) diskMeasure :=
        continuous_disk_integrable ((hlap_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy => ⟨⟨le_rfl, hbc.le⟩, hy⟩).pow 2)
      unfold diskMeasure at hi_c hi_b
      rw [integral_div, integral_sub hi_c hi_b, hL2_at c ⟨hb.trans hbc, hc_tm⟩, hL2_at b ⟨hb, hbc.trans hc_tm⟩]
    -- `space_parts`: `inner ℝ testV testV = Dval ^ 2`
    have hspace_parts : inner ℝ testV testV = Dval ^ 2 := by
      rw [real_inner_self_eq_norm_sq, mkDiskVec_norm_sq hngl_c, hD_sq]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have htm : t ∈ Ioo 0 Tmax := ⟨hb.trans ht.1, ht.2.trans hc_tm⟩
      have hlap_ae : lap2R (Z_w t) =ᵐ[diskMeasure] lap2RClosed (Z_w t) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (lap2RClosed_eq hy).symm
      have hm : MemLp (fun y => negGradLap_cl (t, y)) 2 diskMeasure :=
        disk_memLp_two (hngl_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy => ⟨Ioo_subset_Icc_self ht, hy⟩)
      rw [normGradL2Disk_congr_ae hlap_ae, normGradL2Disk_sq_eq_classical (lap2RClosed_contDiffOn (hZ_slice_sm t htm)),
        normL2Disk_sq_eq_integral hm]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
      dsimp only [negGradLap_cl]
      rw [norm_neg, hgradLapZ_eq t htm y (disk_sub_closed hy), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [grad2RClosed, mkSpace2, diskD_eq_partial2 hy]
    -- `poincare`: `lambda1Disk * inner ℝ baseV testV ≤ Dval ^ 2`
    have hpoin : lambda1Disk * inner ℝ baseV testV ≤ Dval ^ 2 := by
      rw [mkDiskVec_inner hbase_c hngl_c, hD_sq, ← integral_const_mul]
      have hint_l : IntegrableOn (fun t => lambda1Disk * ∫ y in Disk, inner ℝ (base_cl (t, y)) (negGradLap_cl (t, y))) (Ioo b c) := by
        have hp : Integrable (fun p : ℝ × Space2 => inner ℝ (base_cl p) (negGradLap_cl p))
            ((volume.restrict (Ioo b c)).prod (volume.restrict Disk)) := by
          rw [Measure.prod_restrict]
          exact ((hbase_c.inner hngl_c).integrableOn_compact (isCompact_Icc.prod closedDisk_compact)).mono_set
            (Set.prod_mono Ioo_subset_Icc_self disk_sub_closed)
        exact hp.integral_prod_left.const_mul lambda1Disk
      have hint_r : IntegrableOn (fun t => normGradL2Disk (lap2R (Z_w t)) ^ 2) (Ioo b c) := by
        have hm := (memLp_two_iff_integrable_sq_norm hgradLap_mem.aestronglyMeasurable).mp hgradLap_mem
        exact (IntegrableOn.mono_set hm (Ioo_subset_Ioo hb.le hc)).congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
      refine setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun t ht => ?_
      have htm : t ∈ Ioo 0 Tmax := ⟨hb.trans ht.1, ht.2.trans hc_tm⟩
      have hlap_sm_t : ContDiffOn ℝ ∞ (lap2RClosed (Z_w t)) ClosedDisk :=
        lap2RClosed_contDiffOn (hZ_slice_sm t htm)
      have hlap_ae : lap2R (Z_w t) =ᵐ[diskMeasure] lap2RClosed (Z_w t) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (lap2RClosed_eq hy).symm
      rw [normGradL2Disk_congr_ae hlap_ae]
      have h1 : (∫ y in Disk, inner ℝ (base_cl (t, y)) (negGradLap_cl (t, y))) =
          normL2Disk (lap2RClosed (Z_w t)) ^ 2 := by
        have hrew : (∫ y in Disk, inner ℝ (base_cl (t, y)) (negGradLap_cl (t, y))) =
            ∫ y in Disk, inner ℝ (grad2R (Z_w t) y) (-grad2R (lap2RClosed (Z_w t)) y) := by
          refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
          have hb_eq : base_cl (t, y) = grad2R (Z_w t) y := by
            ext i; fin_cases i <;>
              (simp [base_cl, DZ_cl, grad2R, mkSpace2, diskSpaceD_eq_partial2 hZ_sm htm hy]; rfl)
          have hngl_eq : negGradLap_cl (t, y) = -grad2R (lap2RClosed (Z_w t)) y := by
            dsimp only [negGradLap_cl]; rw [hgradLapZ_eq t htm y (disk_sub_closed hy), grad2RClosed_eq hy]
          rw [hb_eq, hngl_eq]
        rw [hrew, disk_grad_neg_grad_eq_lap (hZ_slice_sm t htm) hlap_sm_t (hZ_lap_wall t htm),
          normL2Disk_sq_eq_integral (disk_memLp_two hlap_sm_t.continuousOn)]
        refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
        rw [lap2RClosed_eq hy, Real.norm_eq_abs, sq_abs, sq]
      rw [h1]
      exact disk_poincare_scalar hlap_sm_t (hZ_lap_wall t htm)
    let S : DiskSample ν c0 :=
      { dt := dtV
        diffusion := testV
        base := baseV
        test := testV
        source := srcV
        nonlinear := nlV
        skew := 0
        feedback := 0
        initial := normL2Disk (lap2R (Z_w b))
        final := normL2Disk (lap2R (Z_w c))
        D := Dval
        T₄ := 0
        time_parts := htime_parts
        space_parts := hspace_parts
        poincare := hpoin
        cancellation := inner_zero_left _
        nonneg := ⟨hD_nn, le_rfl⟩ }
    refine ⟨S, rfl, rfl, hD_sq, ?_, ?_⟩
    · -- Verify `diskLaw .streakGradient`.
      refine ⟨b, c, hb.le, hbc.le, hc, ?_⟩
      filter_upwards [mkDiskVec_coeFn hdt_c, mkDiskVec_coeFn hngl_c, mkDiskVec_coeFn hbase_c,
        mkDiskVec_coeFn hsrc_c, mkDiskVec_coeFn hnl_c,
        Lp.coeFn_add (nlV + (0 : DiskVector)) (0 : DiskVector),
        Lp.coeFn_add nlV (0 : DiskVector),
        Lp.coeFn_zero Space2 2 volume] with p hdt hl hv hsrc hnl hadd1 hadd2 hzero
      have htot : (nlV + (0 : DiskVector) + (0 : DiskVector)) p = nlV p := by
        rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hzero, Pi.zero_apply, add_zero, add_zero]
      change if p.1 ∈ Ioo b c ∧ p.2 ∈ Disk then _ else _
      split
      next hp =>
        have htm : p.1 ∈ Ioo 0 Tmax := ⟨hb.trans hp.1.1, hp.1.2.trans hc_tm⟩
        have hhp : p.1 ∈ Ioo 0 Tmax ∧ p.2 ∈ Disk := ⟨htm, hp.2⟩
        rw [hdt, hl, hv, hsrc, htot, hnl, ite_eq_left hp, ite_eq_left hp, ite_eq_left hp,
          ite_eq_left hp, ite_eq_left hp]
        simp only [reduceCtorEq, ↓reduceIte, sub_zero, add_zero]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · -- `meanRate`
          refine diskObserve_streakGradient_of_smooth hmeanFields.2.1 hhp ?_
          have hev : (fun y => meanRate Lz α u (p.1, embedDisk y) 2) =ᶠ[𝓝 p.2] fun y => Zt_cl (p.1, y) := by
            filter_upwards [disk_isOpen.mem_nhds hp.2] with y hy
            have h1 := (mean_time_vector (Lz := Lz)
              (hs.2.2.2.2.2.2.1.1.mono (tube_sub_closedTube Tmax)) htm hy).2
            have h2 := ((hasDerivAt_id' p.1).const_mul α).exp.smul h1
            have h3 := diskTimeD_hasDerivAt hZ_sm htm (disk_sub_closed hy)
            have he : (fun s => Z_cl (s, y)) = fun s => axialCLM (meanWeighted Lz α u (s, embedDisk y)) := by
              funext s; rfl
            rw [he] at h3
            have h4 := axialCLM.hasFDerivAt.comp_hasDerivAt p.1 h2
            unfold meanRate
            exact (congrArg axialCLM h2.deriv).trans (h4.unique h3)
          ext i; fin_cases i <;>
            simp [dt_cl, grad2R, mkSpace2, partial2, hev.fderiv_eq,
              diskSpaceD_eq_partial2 hZt_sm htm hp.2]
        · -- `meanDiffusion`
          refine diskObserve_streakGradient_of_smooth hmeanFields.2.2.1 hhp ?_
          have hev : (fun y => meanDiffusion Lz α u (p.1, embedDisk y) 2) =ᶠ[𝓝 p.2]
              fun y => -lap2RClosed (Z_w p.1) y := by
            filter_upwards [disk_isOpen.mem_nhds hp.2] with y hy
            obtain ⟨hu, hper, _, _, _⟩ := hs.2.2.2.2.2.1 p.1 htm.1 htm.2
            rw [lap2RClosed_eq hy]
            unfold meanDiffusion meanWeighted
            have hl := (laplacian_mean hL hy hu hper).2
            have h1 : axialMeanR Lz (lap3R (u p.1)) (embedDisk y) 2 = lap2R (zeroModeAxial Lz (u p.1)) y := by
              rw [← hl]; unfold lineMean axialMeanR axialComponent
              rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
              have hcomm := axialCLM.integral_comp_comm
                (axial_integrable Lz (show embedDisk y ∈ PipeOpen from hy) (lap_continuous hu))
              change (Lz⁻¹ • ∫ z in Ioo 0 Lz, lap3R (u p.1) (axialLine y z)) 2 = _
              rw [PiLp.smul_apply, smul_eq_mul]
              exact congrArg (Lz⁻¹ * ·) hcomm.symm
            have h2 : lap2R (Z_w p.1) y = Real.exp (α * p.1) * lap2R (zeroModeAxial Lz (u p.1)) y := by
              rw [← lap2RClosed_eq hy, ← lap2RClosed_eq hy]
              have hzt : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u p.1)) ClosedDisk :=
                hz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨htm, hz⟩
              have hsc (k : Fin 2) (z : Space2) (hz : z ∈ ClosedDisk) :
                  diskD k (Z_w p.1) z = Real.exp (α * p.1) * diskD k (zeroModeAxial Lz (u p.1)) z := by
                unfold diskD Z_w
                change fderivWithin ℝ (Real.exp (α * p.1) • zeroModeAxial Lz (u p.1)) ClosedDisk z (basis2 k) = _
                rw [fderivWithin_const_smul (closedDisk_unique z hz) (hzt.differentiableOn (by simp) z hz)]; rfl
              have hsc2 (k : Fin 2) :
                  diskD k (diskD k (Z_w p.1)) y = Real.exp (α * p.1) * diskD k (diskD k (zeroModeAxial Lz (u p.1))) y := by
                rw [diskD_congr_closed (hsc k) (disk_sub_closed hy) k]
                unfold diskD
                change fderivWithin ℝ (Real.exp (α * p.1) • diskD k (zeroModeAxial Lz (u p.1))) ClosedDisk y (basis2 k) = _
                rw [fderivWithin_const_smul (closedDisk_unique y (disk_sub_closed hy))
                  ((diskD_contDiffOn hzt k).differentiableOn (by simp) y (disk_sub_closed hy))]; rfl
              unfold lap2RClosed; rw [hsc2 0, hsc2 1, mul_add]
            change -(Real.exp (α * p.1) * axialMeanR Lz (lap3R (u p.1)) (embedDisk y) 2) = _
            rw [h1, h2]
          dsimp only [negGradLap_cl]
          rw [hgradLapZ_eq p.1 htm p.2 (disk_sub_closed hp.2), grad2RClosed_eq hp.2]
          ext i; fin_cases i <;> simp [grad2R, mkSpace2, partial2, hev.fderiv_eq, fderiv_fun_neg]
        · -- `meanWeighted`
          refine diskObserve_streakGradient_of_smooth hmeanFields.1 hhp ?_
          ext i; fin_cases i <;>
            (simp [base_cl, DZ_cl, grad2R, mkSpace2, diskSpaceD_eq_partial2 hZ_sm htm hp.2]; rfl)
        · -- `meanSource`
          refine diskObserve_streakGradient_of_smooth hmeanFields.2.2.2.1 hhp ?_
          have hev : (fun y => meanSource Lz α u (p.1, embedDisk y) 2) =ᶠ[𝓝 p.2] fun y => src_s (p.1, y) := by
            filter_upwards [disk_isOpen.mem_nhds hp.2] with y hy
            dsimp only [meanSource, src_s, lift_s, fz_s, WfieldR]
            have ha : axialMeanR Lz (fun x => advNonZeroCl Lz Tmax u (p.1, x)) (embedDisk y) =
                axialMeanR Lz (advect3R (nonZeroAxialR Lz (u p.1)) (nonZeroAxialR Lz (u p.1))) (embedDisk y) := by
              unfold axialMeanR; congr 1
              refine setIntegral_congr_fun (measurableSet_Ioo (a := (0 : ℝ)) (b := Lz)) fun z _ => ?_
              exact (advNonZeroCl_eq hL hs (p := (p.1, mkSpace3 (y 0) (y 1) z)) ⟨htm, hy⟩).symm
            rw [ha]
            change 2 * (y 0 * (Real.exp (α * p.1) * axialMeanR Lz (u p.1) (embedDisk y) 0) +
                y 1 * (Real.exp (α * p.1) * axialMeanR Lz (u p.1) (embedDisk y) 1)) -
              Real.exp (α * p.1) * axialMeanR Lz (advect3R (nonZeroAxialR Lz (u p.1)) (nonZeroAxialR Lz (u p.1))) (embedDisk y) 2 =
              2 * (y 0 * (Real.exp (α * p.1) * axialMeanR Lz (u p.1) (embedDisk y) 0) +
                y 1 * (Real.exp (α * p.1) * axialMeanR Lz (u p.1) (embedDisk y) 1)) +
              -(Real.exp (α * p.1) * axialMeanR Lz (advect3R (nonZeroAxialR Lz (u p.1)) (nonZeroAxialR Lz (u p.1))) (embedDisk y) 2)
            ring
          ext i; fin_cases i <;>
            simp [source_cl, grad2R, mkSpace2, partial2, hev.fderiv_eq,
              diskSpaceD_eq_partial2 hsrc_s_sm htm hp.2]
        · -- `-meanAdvection - meanWeighted grad P`
          refine diskObserve_streakGradient_of_smooth hmeanFields.2.2.2.2 hhp ?_
          have hev : (fun y => (-meanAdvection Lz α u (p.1, embedDisk y) -
              meanWeighted Lz α (fun s => grad3R (P s)) (p.1, embedDisk y)) 2) =ᶠ[𝓝 p.2]
              fun y => -advZ_s (p.1, y) := by
            filter_upwards [disk_isOpen.mem_nhds hp.2] with y hy
            obtain ⟨hu, hper, _, hpz, _⟩ := hs.2.2.2.2.2.1 p.1 htm.1 htm.2
            have hp_sm : ContDiffOn ℝ ∞ (P p.1) closedPipe := (hs.2.2.2.2.2.2.1.2 p.1 htm).2.2
            have hgradP_z : meanWeighted Lz α (fun s => grad3R (P s)) (p.1, embedDisk y) 2 = 0 := by
              have h1 := (axial_periodic_derivative hy (hp_sm.mono open_sub_closed) hpz).2
              rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at h1
              unfold meanWeighted axialMeanR
              have h2 := axialCLM.integral_comp_comm
                (axial_integrable Lz (show embedDisk y ∈ PipeOpen from hy) (grad_continuous (hp_sm.mono open_sub_closed)))
              have h3 : (∫ z in Ioo 0 Lz, grad3R (P p.1) (axialLine y z)) 2 =
                  ∫ z in Ioo 0 Lz, partial3 2 (P p.1) (axialLine y z) := h2.symm
              change Real.exp (α * p.1) * (Lz⁻¹ * (∫ z in Ioo 0 Lz, grad3R (P p.1) (axialLine y z)) 2) = 0
              rw [h3, h1, mul_zero, mul_zero]
            have hadv_z : meanAdvection Lz α u (p.1, embedDisk y) 2 = advZ_s (p.1, y) := by
              unfold meanAdvection advect3R advZ_s
              rw [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_two]
              have hz : axialMeanR Lz (partial3 2 (u p.1)) (embedDisk y) = 0 := by
                have h1 := (axial_periodic_derivative hy hu hper).2
                rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at h1
                exact (congrArg (fun v : Space3 => Lz⁻¹ • v) h1).trans (smul_zero _)
              have hp_m (i : Fin 3) : partial3 i (axialMeanR Lz (u p.1)) (embedDisk y) =
                  axialMeanR Lz (partial3 i (u p.1)) (embedDisk y) :=
                mean_partial hL hu hper hy i
              have hdz (i : Fin 2) : Real.exp (α * p.1) * axialMeanR Lz (partial3 i.castSucc (u p.1)) (embedDisk y) 2 =
                  DZ_cl i (p.1, y) := by
                dsimp only [DZ_cl]
                rw [diskSpaceD_eq_partial2 hZ_sm htm hy i]
                exact (partial2_const_mul_axialMean_coord hL (Real.exp (α * p.1)) hu hper hy i 2).symm
              have hdz0 : Real.exp (α * p.1) * axialMeanR Lz (partial3 0 (u p.1)) (embedDisk y) 2 =
                  DZ_cl 0 (p.1, y) := hdz 0
              have hdz1 : Real.exp (α * p.1) * axialMeanR Lz (partial3 1 (u p.1)) (embedDisk y) 2 =
                  DZ_cl 1 (p.1, y) := hdz 1
              dsimp only
              rw [hp_m 0, hp_m 1, hp_m 2, hz, smul_zero, add_zero]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add]
              rw [mul_left_comm (Real.exp (α * p.1)), mul_left_comm (Real.exp (α * p.1)), hdz0, hdz1]
              rfl
            change -(meanAdvection Lz α u (p.1, embedDisk y) 2) -
              meanWeighted Lz α (fun s => grad3R (P s)) (p.1, embedDisk y) 2 = -advZ_s (p.1, y)
            rw [hadv_z, hgradP_z, sub_zero]
          ext i
          have hpart (j : Fin 2) :
              partial2 j (fun y => -(meanAdvection Lz α u (p.1, embedDisk y) 2) -
                meanWeighted Lz α (fun s => grad3R (P s)) (p.1, embedDisk y) 2) p.2 =
              -(diskSpaceD Tmax j advZ_s p) := by
            rw [diskSpaceD_eq_partial2 hadvZ_sm htm hp.2 j]
            unfold partial2
            have hev' : (fun y => -(meanAdvection Lz α u (p.1, embedDisk y) 2) -
                meanWeighted Lz α (fun s => grad3R (P s)) (p.1, embedDisk y) 2) =ᶠ[𝓝 p.2]
                fun y => -advZ_s (p.1, y) :=
              hev.mono fun y hy => by simpa only [PiLp.sub_apply, PiLp.neg_apply] using hy
            rw [hev'.fderiv_eq, fderiv_fun_neg]; rfl
          fin_cases i <;> simp [nonlin_cl, grad2R, mkSpace2, hpart]
      next hp =>
        rw [hdt, hl, hv, hsrc, htot, hnl, ite_eq_right hp, ite_eq_right hp, ite_eq_right hp,
          ite_eq_right hp, ite_eq_right hp]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · -- Verify `S.inputs`.
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- `‖test‖ ≤ K * D`
        have h1 : ‖testV‖ = Dval := by
          apply le_antisymm
          · exact le_of_sq_le_sq (by rw [← real_inner_self_eq_norm_sq, hspace_parts]) hD_nn
          · exact le_of_sq_le_sq (by rw [← real_inner_self_eq_norm_sq, hspace_parts]) (norm_nonneg _)
        rw [h1]; exact le_mul_of_one_le_left hD_nn hK1
      · -- `‖source‖ ≤ K * (ν^{-1/2} E0h + (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4))`
        let M1 : ℝ → ℝ := fun t => 4 * (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t)))
        let M2 : ℝ → ℝ := fun t => 6 * Lz ^ (-(1 / 2 : ℝ)) * v_LinfLinf * normH2Pipe Lz (w t)
        let M3 : ℝ → ℝ := fun t => 6 * Lz ^ (-(1 / 2 : ℝ)) * pipeL4Const Lz ^ 2 * dv_LinfL4 *
          quarterTime (fun s => normGradL2Pipe Lz (w s)) (fun s => normH2Pipe Lz (w s)) t
        have hM1 : MemLp M1 2 (volume.restrict (Ioo (0 : ℝ) T)) := hBh_mem.const_mul 4
        have hM2 : MemLp M2 2 (volume.restrict (Ioo (0 : ℝ) T)) := hw_H2_mem.const_mul _
        have hM3 : MemLp M3 2 (volume.restrict (Ioo (0 : ℝ) T)) := hq_mem.const_mul _
        have hslice_src : ∀ t ∈ Ioo b c, normL2Disk (fun y => source_cl (t, y)) ≤ M1 t + M2 t + M3 t := by
          intro t ht
          have htT : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans ht.1, ht.2.trans_le hc⟩
          have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨htT.1, htT.2.trans hT.2⟩
          let gL : Space2 → Space2 := fun y =>
            mkSpace2 (diskSpaceD Tmax 0 lift_s (t, y)) (diskSpaceD Tmax 1 lift_s (t, y))
          let gF : Space2 → Space2 := fun y =>
            mkSpace2 (diskSpaceD Tmax 0 fz_s (t, y)) (diskSpaceD Tmax 1 fz_s (t, y))
          have hae_src : (fun y => source_cl (t, y)) =ᵐ[diskMeasure] fun y => gL y + gF y := by
            filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
            have hadd (i : Fin 2) : diskSpaceD Tmax i src_s (t, y) =
                diskSpaceD Tmax i lift_s (t, y) + diskSpaceD Tmax i fz_s (t, y) := by
              rw [diskSpaceD_eq_diskD hsrc_s_sm htm (disk_sub_closed hy) i,
                diskSpaceD_eq_diskD hlift_sm htm (disk_sub_closed hy) i,
                diskSpaceD_eq_diskD hfz_sm htm (disk_sub_closed hy) i]
              exact diskD_add (hlift_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨htm, hz⟩)
                (hfz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨htm, hz⟩) hy i
            ext i; fin_cases i <;> simp [source_cl, gL, gF, mkSpace2, hadd]
          rw [normL2Disk_congr_ae hae_src]
          have hgL_m : MemLp gL 2 diskMeasure :=
            disk_memLp_two ((hmk_sm (diskSpaceD_smooth hlift_sm 0) (diskSpaceD_smooth hlift_sm 1)).continuousOn.comp
              (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨htm, hy⟩)
          have hgF_m : MemLp gF 2 diskMeasure :=
            disk_memLp_two ((hmk_sm (diskSpaceD_smooth hfz_sm 0) (diskSpaceD_smooth hfz_sm 1)).continuousOn.comp
              (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨htm, hy⟩)
          have htri := normL2Disk_add_le' hgL_m hgF_m
          have hL_bd : normL2Disk gL ≤ M1 t := by
            have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
              hm_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
            have hWt_sm : ContDiffOn ℝ ∞ (fun y => Real.exp (α * t) • zeroModeHoriz Lz (u t) y) ClosedDisk :=
              (contDiffOn_const (c := Real.exp (α * t))).smul hm_t
            have hae_L : gL =ᵐ[diskMeasure]
                grad2RClosed (fun y => 2 * (y 0 * (Real.exp (α * t) • zeroModeHoriz Lz (u t) y) 0 +
                  y 1 * (Real.exp (α * t) • zeroModeHoriz Lz (u t) y) 1)) := by
              filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
              ext i; fin_cases i <;>
                simp [gL, grad2RClosed, mkSpace2, diskSpaceD_eq_diskD hlift_sm htm (disk_sub_closed hy), lift_s]
            rw [normL2Disk_congr_ae hae_L]
            have h1 := streakGradient_lift_slice hWt_sm
            rw [(disk_weight_norms hm_t (Real.exp_pos _).le).2.2] at h1
            exact h1
          have hqt_t : normGradL2Pipe Lz (w t) ^ (1 / 4 : ℝ) * normH2Pipe Lz (w t) ^ (3 / 4 : ℝ) =
              quarterTime (fun s => normGradL2Pipe Lz (w s)) (fun s => normH2Pipe Lz (w s)) t :=
            (quarterTime_apply (f := fun s => normGradL2Pipe Lz (w s))
              (g := fun s => normH2Pipe Lz (w s))
              (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) t).symm
          have hF_bd : normL2Disk gF ≤ M2 t + M3 t :=
            streakGradient_source_fluct_slice (α := α) hL hμ hα hc0μ hs hT htT
              hfz_sm (hfl_inf_all t htT) (high_quarter_uniform w hH1_bdd hH2_bdd htT) hqt_t
          linarith only [htri, hL_bd, hF_bd]
        have hsrc_le := mkDiskVec_norm_le_of_slice hsrc_c hb.le hc ((hM1.add hM2).add hM3) hslice_src
        have htri_t := (timeL2_add_le (hM1.add hM2) hM3).trans (add_le_add (timeL2_add_le hM1 hM2) le_rfl)
        have hv_nn : 0 ≤ v_LinfLinf := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
        have hdv_nn : 0 ≤ dv_LinfL4 := by
          have h1 : 0 ≤ v_LinfH1 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
          have h2 : 0 ≤ v_LinfH2 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
          exact mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _)
        have hdv2_nn : 0 ≤ dv_L2L4 :=
          mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        have hM1_bd : timeL2 T M1 ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0h) := by
          dsimp only [M1]; rw [timeL2_const_mul (by norm_num : (0 : ℝ) ≤ 4)]
          exact (mul_le_mul_of_nonneg_left hBh_timeL2 (by norm_num)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        have hM2_bd : timeL2 T M2 ≤ K * (v_LinfLinf * v_L2H2) := by
          dsimp only [M2]; rw [timeL2_const_mul (by have := Real.rpow_nonneg hL.le (-(1 / 2 : ℝ)); positivity)]
          calc 6 * Lz ^ (-(1 / 2 : ℝ)) * v_LinfLinf * v_L2H2
              = (6 * Lz ^ (-(1 / 2 : ℝ))) * (v_LinfLinf * v_L2H2) := by ring
            _ ≤ K * (v_LinfLinf * v_L2H2) :=
                mul_le_mul_of_nonneg_right hK_Lz (mul_nonneg hv_nn ENNReal.toReal_nonneg)
        have hM3_bd : timeL2 T M3 ≤ K * (dv_LinfL4 * dv_L2L4) := by
          dsimp only [M3]
          rw [timeL2_const_mul (by have := Real.rpow_nonneg hL.le (-(1 / 2 : ℝ)); positivity)]
          calc 6 * Lz ^ (-(1 / 2 : ℝ)) * pipeL4Const Lz ^ 2 * dv_LinfL4 *
                timeL2 T (quarterTime (fun s => normGradL2Pipe Lz (w s)) (fun s => normH2Pipe Lz (w s)))
              ≤ (6 * Lz ^ (-(1 / 2 : ℝ)) * pipeL4Const Lz ^ 2) * (dv_LinfL4 * dv_L2L4) := by
                rw [mul_assoc (6 * Lz ^ (-(1 / 2 : ℝ)) * pipeL4Const Lz ^ 2)]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_bd hdv_nn)
                  (by have := Real.rpow_nonneg hL.le (-(1 / 2 : ℝ)); positivity)
            _ ≤ K * (dv_LinfL4 * dv_L2L4) :=
                mul_le_mul_of_nonneg_right hK_L4 (mul_nonneg hdv_nn hdv2_nn)
        exact (hsrc_le.trans (htri_t.trans (add_le_add (add_le_add hM1_bd hM2_bd) hM3_bd))).trans_eq (by ring)
      · -- `‖nonlinear‖ ≤ K * (ν ^ (-1/2) * E0h) * E0z2`
        let M_nl : ℝ → ℝ := fun t => 560 * E0z2 * (Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t)))
        have hM_nl : MemLp M_nl 2 (volume.restrict (Ioo (0 : ℝ) T)) := hBh_mem.const_mul (560 * E0z2)
        have hslice_nl : ∀ t ∈ Ioo b c, normL2Disk (fun y => nonlin_cl (t, y)) ≤ M_nl t := by
          intro t ht
          have htT : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans ht.1, ht.2.trans_le hc⟩
          have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨htT.1, htT.2.trans hT.2⟩
          have hm_t : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
            hm_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
          have hzt : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
            hz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨htm, hy⟩
          have hae_nl : (fun y => nonlin_cl (t, y)) =ᵐ[diskMeasure]
              fun y => -grad2RClosed (fun z => ∑ i : Fin 2, zeroModeHoriz Lz (u t) z i * diskD i (Z_w t) z) y := by
            filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
            have hcomp (j : Fin 2) :
                diskSpaceD Tmax j advZ_s (t, y) =
                diskD j (fun z => ∑ i : Fin 2, zeroModeHoriz Lz (u t) z i * diskD i (Z_w t) z) y := by
              rw [diskSpaceD_eq_diskD hadvZ_sm htm (disk_sub_closed hy) j]
              refine diskD_congr_closed (fun z hz => ?_) (disk_sub_closed hy) j
              dsimp only [advZ_s]
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [DZ_cl]
              rw [diskSpaceD_eq_diskD hZ_sm htm hz i]
            ext j; fin_cases j <;> simp [nonlin_cl, grad2RClosed, mkSpace2, hcomp]
          rw [normL2Disk_congr_ae hae_nl]
          have h1 := streakGradient_nonlinear_slice hm_t (hZ_slice_sm t htm)
          have hZ_H2 : normH2Disk (Z_w t) ≤ E0z2 := by
            change normH2Disk (fun y => Real.exp (α * t) • zeroModeAxial Lz (u t) y) ≤ E0z2
            rw [(disk_weight_norms hzt (Real.exp_pos (α * t)).le).2.2]
            exact hH2_Icc t (Ioo_subset_Icc_self htT)
          have hm_le : normH2Disk (zeroModeHoriz Lz (u t)) ≤ Real.exp (α * t) * normH2Disk (zeroModeHoriz Lz (u t)) :=
            le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_exp (mul_nonneg hα htT.1.le))
          have h2 := h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hZ_H2
            (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))))
          exact h2.trans_eq (by dsimp only [M_nl]; ring)
        have hnl_le := mkDiskVec_norm_le_of_slice hnl_c hb.le hc hM_nl hslice_nl
        dsimp only [M_nl] at hnl_le
        rw [timeL2_const_mul (by positivity)] at hnl_le
        calc ‖nlV‖ ≤ 560 * E0z2 * timeL2 T (fun s => Real.exp (α * s) * normH2Disk (zeroModeHoriz Lz (u s))) := hnl_le
          _ ≤ 560 * E0z2 * (ν ^ (-(1 / 2 : ℝ)) * E0h) := mul_le_mul_of_nonneg_left hBh_timeL2 (by positivity)
          _ = 560 * ((ν ^ (-(1 / 2 : ℝ)) * E0h) * E0z2) := by ring
          _ ≤ K * (ν ^ (-(1 / 2 : ℝ)) * E0h) * E0z2 := by
              rw [mul_assoc K]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [inner_zero_left]; positivity
      · positivity
  -- Build the two sequences `s_seq, t_seq` for `.streakGradient`.
  have hinit_lim : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 (min δ T),
      normL2Disk (lap2R (Z_w t)) ≤ K * normH3Pipe Lz u_in + ε := by
    intro ε hε
    have h0_le : 2 * (Real.exp (α * 0) * normH2Disk (zeroModeAxial Lz (u 0))) ≤ K * normH3Pipe Lz u_in := by
      rw [mul_zero, Real.exp_zero, one_mul]
      have h1 := (zeroMode_H2_le_pipe hL (hH2_all 0 le_rfl hs.1)).2.trans
        (mul_le_mul_of_nonneg_left (normH2Pipe_u0_le_H3 hL hs (hH2_all 0 le_rfl hs.1))
          (Real.rpow_nonneg hL.le _))
      have h2 : 2 * Lz ^ (-(1 / 2 : ℝ)) ≤ K := by
        have := Real.rpow_nonneg hL.le (-(1 / 2 : ℝ)); linarith
      calc 2 * normH2Disk (zeroModeAxial Lz (u 0))
          ≤ 2 * (Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz u_in) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (2 * Lz ^ (-(1 / 2 : ℝ))) * normH3Pipe Lz u_in := by ring
        _ ≤ K * normH3Pipe Lz u_in := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have hcont0 := (Metric.continuousWithinAt_iff.mp (hH2_z_cont 0 ⟨le_rfl, hT.1.le⟩)) (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hclose⟩ := hcont0
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have htm : t ∈ Ioo 0 Tmax := ⟨htT.1, htT.2.trans hT.2⟩
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    have hc1 := hclose (Ioo_subset_Icc_self htT) hdist
    rw [Real.dist_eq] at hc1
    have h1 := (abs_lt.mp hc1).2
    linarith [hlap_le_H2 t htm, h0_le, h1]
  let b_t_raw : ℕ → ℝ := fun j => T / (j + 2 : ℝ)
  have hb_t_mem : ∀ j, b_t_raw j ∈ Ioo 0 T := fun j =>
    ⟨div_pos hT.1 (by positivity), (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hT.1])⟩
  have hb_t_lim : Tendsto b_t_raw atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => T * ((j : ℝ) + 2)⁻¹) atTop (𝓝 (T * 0)) :=
      tendsto_const_nhds.mul ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    simpa [b_t_raw, div_eq_mul_inv] using h1
  obtain ⟨σ_t, i_t, hσ_t, hi_t_le, hi_t_lim⟩ := initial_subseq_of_lim_bound hT.1
    (fun _ _ => ENNReal.toReal_nonneg) hlap_bdd hinit_lim hb_t_mem hb_t_lim
  have ht_choice (j : ℕ) := mkSample (b_t_raw (σ_t j)) T (hb_t_mem (σ_t j)).1 (hb_t_mem (σ_t j)).2 le_rfl
  let t_seq : ℕ → DiskSample ν c0 := fun j => (ht_choice j).choose
  have hc_s_ex (j : ℕ) : ∃ c ∈ Ioo 0 T, A_lap - 1 / (j + 1 : ℝ) < normL2Disk (lap2R (Z_w c)) ^ 2 := by
    have hne : ((fun t => normL2Disk (lap2R (Z_w t)) ^ 2) '' Ioo 0 T).Nonempty :=
      (nonempty_Ioo.mpr hT.1).image _
    obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show A_lap - 1 / (j + 1 : ℝ) < A_lap by
      have : (0 : ℝ) < 1 / (j + 1 : ℝ) := by positivity
      linarith)
    exact ⟨c, hc, hlt⟩
  let c_s_raw : ℕ → ℝ := fun j => (hc_s_ex j).choose
  have hc_s_mem : ∀ j, c_s_raw j ∈ Ioo 0 T := fun j => (hc_s_ex j).choose_spec.1
  have hc_s_lim : Tendsto (fun j => normL2Disk (lap2R (Z_w (c_s_raw j))) ^ 2) atTop (𝓝 A_lap) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j : ℕ => A_lap - 1 / (j + 1 : ℝ))
      (h := fun _ => A_lap) ?_ tendsto_const_nhds (fun j => (hc_s_ex j).choose_spec.2.le)
      (fun j => le_csSup hlap_sq_bdd (mem_image_of_mem _ (hc_s_mem j)))
    have h0 : Tendsto (fun j : ℕ => A_lap - 1 / ((j : ℝ) + 1)) atTop (𝓝 (A_lap - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [sub_zero] at h0
  let b_s_raw : ℕ → ℝ := fun j => min (c_s_raw j / 2) (b_t_raw j)
  have hb_s_mem : ∀ j, b_s_raw j ∈ Ioo 0 T := fun j =>
    ⟨lt_min (half_pos (hc_s_mem j).1) (hb_t_mem j).1, (min_le_right _ _).trans_lt (hb_t_mem j).2⟩
  have hb_s_lt : ∀ j, b_s_raw j < c_s_raw j := fun j =>
    (min_le_left _ _).trans_lt (half_lt_self (hc_s_mem j).1)
  have hb_s_lim : Tendsto b_s_raw atTop (𝓝 0) :=
    squeeze_zero (fun j => (hb_s_mem j).1.le) (fun j => min_le_right _ _) hb_t_lim
  obtain ⟨σ_s, i_s, hσ_s, hi_s_le, hi_s_lim⟩ := initial_subseq_of_lim_bound hT.1
    (fun _ _ => ENNReal.toReal_nonneg) hlap_bdd hinit_lim hb_s_mem hb_s_lim
  have hs_choice (j : ℕ) := mkSample (b_s_raw (σ_s j)) (c_s_raw (σ_s j))
    (hb_s_mem (σ_s j)).1 (hb_s_lt (σ_s j)) (hc_s_mem (σ_s j)).2.le
  let s_seq : ℕ → DiskSample ν c0 := fun j => (hs_choice j).choose
  refine ⟨s_seq, t_seq, A_lap, Z_lap, ?_, ?_, ?_, ?_⟩
  · have heq : (fun j => (s_seq j).final ^ 2) = fun j => normL2Disk (lap2R (Z_w (c_s_raw (σ_s j)))) ^ 2 :=
      funext fun j => by rw [(hs_choice j).choose_spec.2.1]
    rw [heq]; exact hc_s_lim.comp hσ_s.tendsto_atTop
  · have heq : (fun j => (t_seq j).D ^ 2) =
        fun j => ∫ τ in Ioo (b_t_raw (σ_t j)) T, normGradL2Disk (lap2R (Z_w τ)) ^ 2 :=
      funext fun j => (ht_choice j).choose_spec.2.2.1
    rw [heq]
    have hZ_eq : Z_lap = ∫ τ in Ioo 0 T, normGradL2Disk (lap2R (Z_w τ)) ^ 2 :=
      timeL2_sq_eq_integral hgradLap_mem
    rw [hZ_eq]
    have hint_g : IntegrableOn (fun τ => normGradL2Disk (lap2R (Z_w τ)) ^ 2) (Ioo 0 T) :=
      ((memLp_two_iff_integrable_sq_norm hgradLap_mem.aestronglyMeasurable).mp hgradLap_mem).congr
        (ae_of_all _ fun τ => by simp [Real.norm_eq_abs])
    exact tendsto_integral_Ioo_left hint_g (fun j => hb_t_mem (σ_t j))
      (hb_t_lim.comp hσ_t.tendsto_atTop)
  · dsimp only [E0z2]
    rw [mul_pow, Real.sq_sqrt (add_nonneg hAlap_nn (mul_nonneg hν.le (sq_nonneg _)))]
    have h60 : (60 : ℝ) ^ 2 ≤ 2 * K ^ 2 := by nlinarith [hK600]
    exact mul_le_mul_of_nonneg_right h60 (add_nonneg hAlap_nn (mul_nonneg hν.le (sq_nonneg _)))
  · intro w_seq hw_seq
    rcases hw_seq with rfl | rfl
    · refine ⟨i_s, hi_s_le, ?_, fun j => (hs_choice j).choose_spec.2.2.2⟩
      have heq : (fun j => (s_seq j).initial ^ 2) = fun j => normL2Disk (lap2R (Z_w (b_s_raw (σ_s j)))) ^ 2 :=
        funext fun j => by rw [(hs_choice j).choose_spec.1]
      rw [heq]; exact hi_s_lim
    · refine ⟨i_t, hi_t_le, ?_, fun j => (ht_choice j).choose_spec.2.2.2⟩
      have heq : (fun j => (t_seq j).initial ^ 2) = fun j => normL2Disk (lap2R (Z_w (b_t_raw (σ_t j)))) ^ 2 :=
        funext fun j => by rw [(ht_choice j).choose_spec.1]
      rw [heq]; exact hi_t_lim

end PipePoiseuille
