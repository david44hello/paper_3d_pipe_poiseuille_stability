-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointDefs

/-!
# Appendix E. Recombining the axial modes and comparing exponential weights
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set

/-! ## Full velocity -/

-- Use the reverse triangle inequality in the two coordinates of the H¹ norm.
private lemma joint_H1_sub {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
    |normH1Pipe Lz f - normH1Pipe Lz g| ≤ normH1Pipe Lz (fun x => f x - g x) := by
  let v (u : Space3 → Space3) := mkSpace2 (normL2Pipe Lz u) (normGradL2Pipe Lz u)
  have hv (u : Space3 → Space3) : ‖v u‖ = normH1Pipe Lz u := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  rw [← hv f, ← hv g]
  refine (abs_norm_sub_norm_le (v f) (v g)).trans ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  exact Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (abs_nonneg _) (normL2Pipe_sub_le hf.1 hg.1) 2)
    (pow_le_pow_left₀ (abs_nonneg _) (normGradL2Pipe_sub_le hL hf hg) 2))

private lemma joint_recombine {a b c r z d p q : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (hpq : p ≤ q) (ha : a ≤ b + c) (hc : c ≤ d * (r + z)) :
    p * a ≤ (1 + d) * (q * b + p * r + p * z) := by
  have hqb : 0 ≤ q * b := mul_nonneg (hp.trans hpq) hb
  have hrz : 0 ≤ p * r + p * z := add_nonneg (mul_nonneg hp hr) (mul_nonneg hp hz)
  calc
    p * a ≤ p * (b + d * (r + z)) :=
      mul_le_mul_of_nonneg_left (ha.trans (add_le_add le_rfl hc)) hp
    _ = p * b + d * (p * r + p * z) := by ring
    _ ≤ q * b + d * (p * r + p * z) :=
      add_le_add (mul_le_mul_of_nonneg_right hpq hb) le_rfl
    _ ≤ _ := by linarith only [hrz, mul_nonneg hd hqb]

/-- Recombine the two disk means at rate ρ with the nonzero modes at rate σ. -/
theorem joint_total {Lz σ ρ t : ℝ} (hL : 0 < Lz) (hσ : ρ ≤ σ) (ht : 0 ≤ t)
    {u : Space3 → Space3} (hu : InH1Pipe Lz u) :
    let R := Real.exp (ρ * t) * normH1Disk (zeroModeHoriz Lz u)
    let Z := Real.exp (ρ * t) * normH1Disk (zeroModeAxial Lz u)
    Real.exp (ρ * t) * normL2Pipe Lz u ≤ (1 + Real.sqrt Lz) *
      (Real.exp (σ * t) * normL2Pipe Lz (nonZeroAxialR Lz u) + R + Z) ∧
    Real.exp (ρ * t) * normH1Pipe Lz u ≤ (1 + Real.sqrt Lz) *
      (Real.exp (σ * t) * normH1Pipe Lz (nonZeroAxialR Lz u) + R + Z) := by
  have hm : InH1Pipe Lz (axialMeanR Lz u) :=
    ⟨(axialMeanR_memLp_and_norm_le hL hu.1).1, fun i => ⟨_, axialMeanR_hasWeakDerivPipe hL hu i⟩⟩
  have hmean := (zeroMode_H1_identities hL hu).2.2.2.1
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ ht)
  have hl2 : normL2Pipe Lz u ≤ normL2Pipe Lz (nonZeroAxialR Lz u) +
      normL2Pipe Lz (axialMeanR Lz u) :=
    sub_le_iff_le_add.mp ((le_abs_self _).trans (normL2Pipe_sub_le hu.1 hm.1))
  have hh1 : normH1Pipe Lz u ≤ normH1Pipe Lz (nonZeroAxialR Lz u) +
      normH1Pipe Lz (axialMeanR Lz u) :=
    sub_le_iff_le_add.mp ((le_abs_self _).trans (joint_H1_sub hL hu hm))
  exact ⟨joint_recombine ENNReal.toReal_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.exp_pos _).le he hl2
      ((normL2Pipe_le_normH1Pipe _).trans hmean),
    joint_recombine (normH1Pipe_nonneg _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.exp_pos _).le he hh1 hmean⟩

/-! ## Spatial norms of the weighted projection -/

private lemma joint_nonzero_H1 {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH1Pipe Lz f) : InH1Pipe Lz (nonZeroAxialR Lz f) :=
  ⟨(nonZeroAxialR_memLp_and_norm_le hL hf.1).1,
    fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hf i⟩⟩

-- Group the Hessian by the inner derivative so only H¹ congruence is needed.
private lemma joint_H2_parts (Lz : ℝ) (f : Space3 → Space3) :
    normH2Pipe Lz f = Real.sqrt (normL2Pipe Lz f ^ 2 +
      ∑ i : Fin 3, normH1Pipe Lz (weakDerivPipe Lz i f) ^ 2) := by
  have hsq (g : Space3 → Space3) : normH1Pipe Lz g ^ 2 = normL2Pipe Lz g ^ 2 +
      ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i g) ^ 2 := by
    unfold normH1Pipe normGradL2Pipe
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  unfold normH2Pipe normHessL2Pipe
  simp_rw [hsq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_add_distrib, add_assoc, Finset.sum_comm]

private lemma joint_nonzero_deriv {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH2Pipe Lz f) (i : Fin 3) :
    normH1Pipe Lz (weakDerivPipe Lz i (nonZeroAxialR Lz f)) =
      normH1Pipe Lz (nonZeroAxialR Lz (weakDerivPipe Lz i f)) :=
  (normH1Pipe_congr_ae hL (joint_nonzero_H1 hL (hf.2 i))
    (real_weakDerivPipe_eq_ae hL (nonZeroAxialR_hasWeakDerivPipe hL hf.1 i)).symm).symm

private lemma joint_nonzero_H2_le {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH2Pipe Lz f) :
    normH2Pipe Lz (nonZeroAxialR Lz f) ≤ normH2Pipe Lz f := by
  rw [joint_H2_parts, joint_H2_parts Lz f]
  refine Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ ENNReal.toReal_nonneg (nonZeroAxialR_memLp_and_norm_le hL hf.1.1).2 2)
    (Finset.sum_le_sum fun i _ => ?_))
  rw [joint_nonzero_deriv hL hf i]
  exact pow_le_pow_left₀ (normH1Pipe_nonneg _ _) (nonZeroAxialR_normH1_le hL (hf.2 i)) 2

private lemma joint_fluctuation_H2 {Lz μ s : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH2Pipe Lz f) :
    normH2Pipe Lz (fluctuation Lz μ s f) =
      Real.exp (μ * s) * normH2Pipe Lz (nonZeroAxialR Lz f) := by
  let c := Real.exp (μ * s)
  have hc : 0 < c := Real.exp_pos _
  have hd (i : Fin 3) : normH1Pipe Lz (weakDerivPipe Lz i (fluctuation Lz μ s f)) =
      c * normH1Pipe Lz (weakDerivPipe Lz i (nonZeroAxialR Lz f)) := by
    let g := nonZeroAxialR Lz (weakDerivPipe Lz i f)
    have hg : InH1Pipe Lz g := joint_nonzero_H1 hL (hf.2 i)
    have hw : InH1Pipe Lz (fun x => c • g x) :=
      ⟨hg.1.const_smul c, fun j => ⟨_, hasWeakDerivPipe_smul c (real_weak hg j)⟩⟩
    have he := real_weakDerivPipe_eq_ae hL
      (hasWeakDerivPipe_smul c (nonZeroAxialR_hasWeakDerivPipe hL hf.1 i))
    rw [joint_nonzero_deriv hL hf i]
    exact (normH1Pipe_congr_ae hL hw he.symm).symm.trans
      ((normH1Pipe_smul hL c hg).trans (congrArg (· * normH1Pipe Lz g) (abs_of_pos hc)))
  have h0 : normL2Pipe Lz (fluctuation Lz μ s f) = c * normL2Pipe Lz (nonZeroAxialR Lz f) := by
    unfold fluctuation
    rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
  rw [joint_H2_parts, joint_H2_parts Lz (nonZeroAxialR Lz f), h0, mul_pow]
  simp_rw [hd, mul_pow, ← Finset.mul_sum, ← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc.le]
  rfl

/-! ## Comparison of the suprema and time integrals -/

private lemma joint_sup_sq {ρ σ T : ℝ} (hσ : 0 ≤ σ) (hs : ρ ≤ σ) (hT : 0 ≤ T)
    {a f g : ℝ → ℝ} (ha : ∀ s, 0 ≤ a s) (hb : BddAbove (a '' Icc 0 T))
    (hf : ∀ s ∈ Icc (0 : ℝ) T, f s = Real.exp (ρ * s) * a s)
    (hg : ∀ s ∈ Icc (0 : ℝ) T, g s = Real.exp (σ * s) * a s) :
    sSup (f '' Icc 0 T) ^ 2 ≤ sSup (g '' Icc 0 T) ^ 2 := by
  obtain ⟨M, hM⟩ := hb
  have hbg : BddAbove (g '' Icc 0 T) := by
    refine ⟨Real.exp (σ * T) * M, ?_⟩
    rintro _ ⟨s, ht, rfl⟩
    rw [hg s ht]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hσ))
      (hM ⟨s, ht, rfl⟩) (ha s) (Real.exp_pos _).le
  have hle (s : ℝ) (ht : s ∈ Icc (0 : ℝ) T) : f s ≤ sSup (g '' Icc 0 T) := by
    refine le_trans ?_ (le_csSup hbg ⟨s, ht, rfl⟩)
    rw [hf s ht, hg s ht]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs ht.1))
      (ha s)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hbf : BddAbove (f '' Icc 0 T) := ⟨_, forall_mem_image.mpr hle⟩
  have hnn : 0 ≤ f 0 := by rw [hf 0 h0]; exact mul_nonneg (Real.exp_pos _).le (ha 0)
  exact pow_le_pow_left₀ (hnn.trans (le_csSup hbf ⟨0, h0, rfl⟩))
    (csSup_le ⟨f 0, 0, h0, rfl⟩ (forall_mem_image.mpr hle)) 2

private lemma joint_time_sq {ρ σ T : ℝ} (hσ : 0 ≤ σ) (hs : ρ ≤ σ)
    {a f g : ℝ → ℝ} (ha : MemLp a 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hf : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), f s = Real.exp (ρ * s) * a s)
    (hg : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), g s = Real.exp (σ * s) * a s) :
    timeL2 T f ^ 2 ≤ timeL2 T g ^ 2 := by
  have hm (μ : ℝ) : AEStronglyMeasurable (fun s => Real.exp (μ * s) * a s)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (show Continuous (fun s => Real.exp (μ * s)) by fun_prop).aestronglyMeasurable.mul
      ha.aestronglyMeasurable
  have hmg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (ha.const_mul (Real.exp (σ * T))).mono ((hm σ).congr (hg.mono fun _ h => h.symm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg] with s ht he
    rw [he, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos (σ * T)).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2.le hσ)) (norm_nonneg _)
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hmg.ne
    (eLpNorm_mono_ae ((hm ρ).congr (hf.mono fun _ h => h.symm)) ?_)) 2
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hf, hg] with s ht he₁ he₂
  rw [he₁, he₂, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos (σ * s)).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hs ht.1.le)) (norm_nonneg _)

/-- The energy comparison only needs spatial Sobolev regularity and bounds
on the unweighted nonzero modes. No equation or pressure is required. -/
theorem joint_weight_of_projected {Lz ν σ ρ T : ℝ} {u : RealFlow}
    (hL : 0 < Lz) (hn : 0 < ν) (hρ : 0 ≤ ρ) (hs : ρ ≤ σ) (ht : 0 ≤ T)
    (h1 : ∀ s ∈ Icc (0 : ℝ) T, InH1Pipe Lz (u s))
    (h2 : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), InH2Pipe Lz (u s))
    (hb : BddAbove ((fun s => normH1Pipe Lz (nonZeroAxialR Lz (u s))) '' Icc 0 T))
    (hg : MemLp (fun s => normGradL2Pipe Lz (nonZeroAxialR Lz (u s))) 2
      (volume.restrict (Ioo (0 : ℝ) T)))
    (hh : MemLp (fun s => normH2Pipe Lz (nonZeroAxialR Lz (u s))) 2
      (volume.restrict (Ioo (0 : ℝ) T))) :
    jointE0 Lz ν ρ u T ≤ jointE0 Lz ν σ u T ∧ jointE1 Lz ν ρ u T ≤ jointE1 Lz ν σ u T := by
  let v := fun s => nonZeroAxialR Lz (u s)
  let w := fun μ s => fluctuation Lz μ s (u s)
  have hv (s : ℝ) (h : s ∈ Icc (0 : ℝ) T) : InH1Pipe Lz (v s) :=
    joint_nonzero_H1 hL (h1 s h)
  have hb0 : BddAbove ((fun s => normL2Pipe Lz (v s)) '' Icc 0 T) := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    rintro _ ⟨s, h, rfl⟩
    exact (normL2Pipe_le_normH1Pipe _).trans (hM ⟨s, h, rfl⟩)
  have he0 (μ s : ℝ) (_ : s ∈ Icc (0 : ℝ) T) :
      normL2Pipe Lz (w μ s) = Real.exp (μ * s) * normL2Pipe Lz (v s) := by
    unfold w fluctuation
    rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
  have he1 (μ s : ℝ) (h : s ∈ Icc (0 : ℝ) T) :
      normH1Pipe Lz (w μ s) = Real.exp (μ * s) * normH1Pipe Lz (v s) := by
    unfold w fluctuation
    rw [normH1Pipe_smul hL _ (hv s h), abs_of_pos (Real.exp_pos _)]
  have heg (μ : ℝ) : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      normGradL2Pipe Lz (w μ s) = Real.exp (μ * s) * normGradL2Pipe Lz (v s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
    unfold w fluctuation
    rw [normGradL2Pipe_smul hL _ (hv s (Ioo_subset_Icc_self h)), abs_of_pos (Real.exp_pos _)]
  have heh (μ : ℝ) : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      normH2Pipe Lz (w μ s) = Real.exp (μ * s) * normH2Pipe Lz (v s) :=
    h2.mono fun _ h => joint_fluctuation_H2 hL h
  have hσ := hρ.trans hs
  constructor
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add
      (joint_sup_sq hσ hs ht (fun _ => ENNReal.toReal_nonneg) hb0 (he0 ρ) (he0 σ))
      (mul_le_mul_of_nonneg_left (joint_time_sq hσ hs hg (heg ρ) (heg σ)) hn.le))
      (by norm_num : (0 : ℝ) ≤ 2))
  · exact Real.sqrt_le_sqrt (add_le_add
      (joint_sup_sq hσ hs ht (fun _ => normH1Pipe_nonneg _ _) hb (he1 ρ) (he1 σ))
      (mul_le_mul_of_nonneg_left (joint_time_sq hσ hs hh (heh ρ) (heh σ)) hn.le))

/-! ## Deriving the projected bounds from regularity of the full velocity -/

open scoped ContDiff

private lemma joint_smooth_deriv {T Lz : ℝ} {w : Field} (hL : 0 < Lz)
    (hw : ContDiffOn ℝ ∞ w (closedTube T))
    (hp : ∀ s ∈ Ioo (0 : ℝ) T, ∀ x ∈ PipeOpen, w (s, shiftZ Lz x) = w (s, x))
    (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
    let D := alongWithin T (0, basis3 i) w
    HasWeakDerivPipe Lz i (fun x => w (s, x)) (fun x => D (s, x)) ∧
    ∀ x ∈ PipeOpen, D (s, shiftZ Lz x) = D (s, x) := by
  intro D
  have he (x : Space3) (hx : x ∈ PipeOpen) :
      partial3 i (fun y => w (s, y)) x = D (s, x) := by
    have hmem : (s, x) ∈ Tube T := ⟨hs, hx⟩
    unfold D
    rw [alongWithin_eq_along hmem]
    have hd := ((hw.mono (tube_sub_closedTube T)).contDiffAt
      (tube_open.mem_nhds hmem)).differentiableAt (by simp)
    have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) hcomp.fderiv
  constructor
  · have hw' : ContDiffOn ℝ ∞ (fun x => w (s, x)) closedPipe :=
      hw.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hs, hx⟩
    have hd' : ContDiffOn ℝ ∞ (fun x => D (s, x)) closedPipe :=
      (alongWithin_smooth hw (0, basis3 i)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hx => ⟨hs, hx⟩
    exact real_vector_classical hL hw'.continuousOn
      ((hw'.mono open_sub_closed).differentiableOn (by simp)) hd'.continuousOn he (hp s hs)
  · intro x hx
    have hsx : shiftZ Lz x ∈ PipeOpen := hx
    have hper := derivativeFieldClosed_periodic (f := fun y => w (s, y)) (hp s hs) x hx
    rw [derivativeFieldClosed_eq hsx, derivativeFieldClosed_eq hx] at hper
    rw [← he _ hsx, ← he x hx]
    exact congrArg (fun v : PiLp 2 (fun _ : Fin 3 => Space3) => v i) hper

private lemma joint_meas_L2 {T : ℝ} {w : Field} (Lz : ℝ)
    (hw : ContDiffOn ℝ ∞ w (closedTube T)) :
    AEStronglyMeasurable (fun s => normL2Pipe Lz (fun x => w (s, x)) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hm : AEStronglyMeasurable w ((volume.restrict (Ioo (0 : ℝ) T)).prod (pipeMeasure Lz)) := by
    unfold pipeMeasure
    rw [Measure.prod_restrict]
    exact (hw.continuousOn.mono
      (Set.prod_mono Subset.rfl fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable
        (measurableSet_Ioo.prod (fund_measurable Lz))
  refine (hm.norm.pow 2).integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hc : ContinuousOn (fun x => w (s, x)) closedPipe :=
    hw.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hs, hx⟩
  exact (normL2Pipe_sq_eq_integral (Lz := Lz) (continuousOn_closedPipe_memLp hc)).symm

private lemma joint_smooth_H1 {T Lz : ℝ} {w : Field} (hL : 0 < Lz)
    (hw : ContDiffOn ℝ ∞ w (closedTube T))
    (hp : ∀ s ∈ Ioo (0 : ℝ) T, ∀ x ∈ PipeOpen, w (s, shiftZ Lz x) = w (s, x)) :
    (∀ s ∈ Ioo (0 : ℝ) T, InH1Pipe Lz (fun x => w (s, x))) ∧
    AEStronglyMeasurable (fun s => normGradL2Pipe Lz (fun x => w (s, x)))
      (volume.restrict (Ioo (0 : ℝ) T)) ∧
    AEStronglyMeasurable (fun s => normH1Pipe Lz (fun x => w (s, x)))
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hd := joint_smooth_deriv hL hw hp
  have hg : AEStronglyMeasurable (fun s => normGradL2Pipe Lz (fun x => w (s, x)))
      (volume.restrict (Ioo (0 : ℝ) T)) := by
    unfold normGradL2Pipe
    refine Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_)
    refine (joint_meas_L2 Lz (alongWithin_smooth hw (0, basis3 i))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact congrArg (· ^ 2) (normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (hd i s hs).1)).symm
  exact ⟨fun s hs => ⟨(hd 0 s hs).1.1, fun i => ⟨_, (hd i s hs).1⟩⟩, hg,
    Real.continuous_sqrt.comp_aestronglyMeasurable ((joint_meas_L2 Lz hw).add (hg.pow 2))⟩

private lemma joint_smooth_H2 {T Lz : ℝ} {w : Field} (hL : 0 < Lz)
    (hw : ContDiffOn ℝ ∞ w (closedTube T))
    (hp : ∀ s ∈ Ioo (0 : ℝ) T, ∀ x ∈ PipeOpen, w (s, shiftZ Lz x) = w (s, x)) :
    (∀ s ∈ Ioo (0 : ℝ) T, InH2Pipe Lz (fun x => w (s, x))) ∧
    AEStronglyMeasurable (fun s => normGradL2Pipe Lz (fun x => w (s, x)))
      (volume.restrict (Ioo (0 : ℝ) T)) ∧
    AEStronglyMeasurable (fun s => normH2Pipe Lz (fun x => w (s, x)))
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hd := joint_smooth_deriv hL hw hp
  have h1 := joint_smooth_H1 hL hw hp
  have hD (i : Fin 3) := joint_smooth_H1 hL (alongWithin_smooth hw (0, basis3 i))
    (fun s hs => (hd i s hs).2)
  refine ⟨?_, h1.2.1, ?_⟩
  · intro s hs
    refine ⟨h1.1 s hs, fun i => ?_⟩
    have h := (hD i).1 s hs
    have he := (real_weakDerivPipe_eq_ae hL (hd i s hs).1).symm
    exact ⟨h.1.ae_eq he, fun j => ⟨_, weak_congr (real_weak h j) he (ae_of_all _ fun _ => rfl)⟩⟩
  · simp_rw [joint_H2_parts]
    refine Real.continuous_sqrt.comp_aestronglyMeasurable ((joint_meas_L2 Lz hw).add
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_))
    refine ((hD i).2.2.pow 2).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact congrArg (· ^ 2) (normH1Pipe_congr_ae hL ((hD i).1 s hs)
      (real_weakDerivPipe_eq_ae hL (hd i s hs).1).symm)

/-- A version for linear or nonlinear flows. Only the regularity of the full
velocity enters. Smoothness and periodicity are needed only at positive times. -/
theorem joint_weight_of_regular {Lz ν σ ρ T : ℝ} {u : RealFlow}
    (hL : 0 < Lz) (hn : 0 < ν) (hρ : 0 ≤ ρ) (hs : ρ ≤ σ) (ht : 0 ≤ T)
    (h1 : ∀ s ∈ Icc (0 : ℝ) T, InH1Pipe Lz (u s))
    (hb : BddAbove ((fun s => normH1Pipe Lz (u s)) '' Icc 0 T))
    (hi : IntegrableOn (fun s => normH2Pipe Lz (u s) ^ 2) (Ioo (0 : ℝ) T))
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube T))
    (hp : ∀ s ∈ Ioo (0 : ℝ) T, IsAxialPeriodic Lz (u s)) :
    jointE0 Lz ν ρ u T ≤ jointE0 Lz ν σ u T ∧ jointE1 Lz ν ρ u T ≤ jointE1 Lz ν σ u T := by
  have h2 := (joint_smooth_H2 hL hu (fun s h x _ => hp s h x)).1
  let v : Field := fun p => nonZeroAxialR Lz (u p.1) p.2
  have hv : ContDiffOn ℝ ∞ v (closedTube T) := hu.sub (mean_closed_smooth hL.le hu)
  have hvp (s : ℝ) (h : s ∈ Ioo (0 : ℝ) T) (x : Space3) (_ : x ∈ PipeOpen) :
      v (s, shiftZ Lz x) = v (s, x) := by
    unfold v nonZeroAxialR
    rw [hp s h x]
    rfl
  obtain ⟨_, hg, hh⟩ := joint_smooth_H2 hL hv hvp
  refine joint_weight_of_projected hL hn hρ hs ht h1 ?_ ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h using h2 s h
  · obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    rintro _ ⟨s, h, rfl⟩
    exact (nonZeroAxialR_normH1_le hL (h1 s h)).trans (hM ⟨s, h, rfl⟩)
  · refine (memLp_two_iff_integrable_sq_norm hg).mpr (hi.mono' (hg.norm.pow 2) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((normGradL2Pipe_le_normH1Pipe (nonZeroAxialR Lz (u s))).trans
        ((normH1Pipe_le_normH2Pipe _).trans (joint_nonzero_H2_le hL (h2 s h)))) 2
  · refine (memLp_two_iff_integrable_sq_norm hh).mpr (hi.mono' (hh.norm.pow 2) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (joint_nonzero_H2_le hL (h2 s h)) 2

/-- Lowering the exponential weight decreases both joint energies. -/
theorem joint_weight {Lz ν σ ρ Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hn : 0 < ν) (hρ : 0 ≤ ρ) (hs : ρ ≤ σ)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) Tmax) :
    jointE0 Lz ν ρ u T ≤ jointE0 Lz ν σ u T ∧ jointE1 Lz ν ρ u T ≤ jointE1 Lz ν σ u T :=
  joint_weight_of_regular hL hn hρ hs ht.1.le
    (fun s h => (sol.2.1 s h.1 (h.2.trans_lt ht.2)).1.1)
    (isCompact_Icc.image_of_continuousOn (normH1_continuous_on_Icc hL sol ht.2)).bddAbove
    (sol.2.2.2.2.1 T ht.1 ht.2)
    (sol.2.2.2.2.2.2.1.1.mono (Set.prod_mono (Ioo_subset_Ioo le_rfl ht.2.le) Subset.rfl))
    (fun s h => (sol.2.2.2.2.2.1 s h.1 (h.2.trans ht.2)).2.1)

end PipePoiseuille
