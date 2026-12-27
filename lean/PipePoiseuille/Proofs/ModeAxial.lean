-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeSobolev
public import PipePoiseuille.Proofs.PipeDrift

/-!
# Axial derivatives, zero axial mean and the Parseval identities for the pipe
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz : ℝ} {φ g : Space3 → ℂ} {f u : Space3 → Space3C}

lemma circD_axial (φ : Space3 → ℂ) : circD 2 φ = partial3 2 φ := by
  funext y
  simp [circD,Fin.sum_univ_three,circ]

lemma cast_test {χ : Space3 → ℝ} (hχ : IsSmoothPeriodicPipeTest Lz χ) :
    IsSmoothPeriodicPipeTest Lz (fun x => (χ x : ℂ)) ∧ ∀ i x, partial3 i (fun y => (χ y : ℂ)) x = ((partial3 i χ x : ℝ) : ℂ) := by
  obtain ⟨⟨hc,hp⟩,r,hr,hw⟩ := hχ
  refine ⟨⟨⟨real_cast_smooth hc,fun x => congrArg Complex.ofReal (hp x)⟩,r,hr,fun x hx => ?_⟩,fun i x => ?_⟩
  · simp only [hw x hx,Complex.ofReal_zero]
  · unfold partial3
    have h := Complex.ofRealCLM.hasFDerivAt.comp x ((hc.differentiable (by simp)) x).hasFDerivAt
    rw [show fderiv ℝ (fun y => (χ y : ℂ)) x = _ from h.fderiv]
    rfl

/-- The projected field has an explicit axial derivative. -/
theorem axial_weak_mode (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) (m k : ℤ) :
    HasWeakDerivPipe Lz 2 (modeAvg Lz φ m k) (fun x => Complex.I * (axialWave Lz k : ℂ) * modeAvg Lz φ m k x) := by
  have hS := modeAvg_mem hL hφ m k
  refine ⟨hS,hS.const_mul _,fun χ hχ => ?_⟩
  obtain ⟨hX,hd⟩ := cast_test hχ
  have hXm := pipe_continuous_l2 hX.1.1.continuous Lz
  have hDm := pipe_continuous_l2 (test_partial_continuous hX.1.1 2) Lz
  have h₁ := modeAvg_dual hL hDm hφ (-m) (-k)
  have h₂ := modeAvg_dual hL hXm hφ (-m) (-k)
  rw [neg_neg,neg_neg] at h₁ h₂
  have h₃ (x : Space3) : modeAvg Lz (partial3 2 fun y => (χ y : ℂ)) (-m) (-k) x =
      -(Complex.I * (axialWave Lz k : ℂ)) * modeAvg Lz (fun y => (χ y : ℂ)) (-m) (-k) x := by
    have h := modeAvg_circ hX.1.1 hL hX.1.2 (-m) (-k) 2 x
    rw [circD_axial,circD_axial,modeAvg_axial hX.1.1,show -m + spin 2 = -m from add_zero _] at h
    rw [← h]
    simp only [axialWave]
    push_cast
    ring
  change ∫ x, partial3 2 χ x • modeAvg Lz φ m k x ∂pipeMeasure Lz =
    -∫ x, χ x • (Complex.I * (axialWave Lz k : ℂ) * modeAvg Lz φ m k x) ∂pipeMeasure Lz
  have e₁ : (fun x => partial3 2 χ x • modeAvg Lz φ m k x) = fun x => partial3 2 (fun y => (χ y : ℂ)) x * modeAvg Lz φ m k x := by
    funext x
    rw [Complex.real_smul,hd]
  have e₂ : (fun x => χ x • (Complex.I * (axialWave Lz k : ℂ) * modeAvg Lz φ m k x)) =
      fun x => Complex.I * (axialWave Lz k : ℂ) * ((χ x : ℂ) * modeAvg Lz φ m k x) := by
    funext x
    rw [Complex.real_smul]
    ring
  rw [e₁,e₂,integral_const_mul,← h₁,← h₂]
  simp_rw [h₃,mul_assoc]
  rw [integral_const_mul]
  ring

theorem axial_mode_eq (hL : 0 < Lz) (h : HasWeakDerivPipe Lz 2 φ g) (m k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, modeAvg Lz g m k x = Complex.I * (axialWave Lz k : ℂ) * modeAvg Lz φ m k x := by
  apply weak_unique hL (u := modeAvg Lz φ m k) (i := 2) _ (axial_weak_mode hL h.1 m k)
  refine ⟨modeAvg_mem hL h.1 m k,modeAvg_mem hL h.2.1 m k,fun χ hχ => ?_⟩
  obtain ⟨hX,hd⟩ := cast_test hχ
  have hXm := pipe_continuous_l2 hX.1.1.continuous Lz
  have hDm := pipe_continuous_l2 (test_partial_continuous hX.1.1 2) Lz
  have h₁ := modeAvg_dual hL hDm h.1 (-m) (-k)
  have h₂ := modeAvg_dual hL hXm h.2.1 (-m) (-k)
  rw [neg_neg,neg_neg] at h₁ h₂
  have h₃ : modeAvg Lz (partial3 2 fun y => (χ y : ℂ)) (-m) (-k) = partial3 2 (modeAvg Lz (fun y => (χ y : ℂ)) (-m) (-k)) := by
    funext x
    have h := modeAvg_circ hX.1.1 hL hX.1.2 (-m) (-k) 2 x
    rw [circD_axial,circD_axial,show -m + spin 2 = -m from add_zero _] at h
    exact h.symm
  change ∫ x, partial3 2 χ x • modeAvg Lz φ m k x ∂pipeMeasure Lz = -∫ x, χ x • modeAvg Lz g m k x ∂pipeMeasure Lz
  have e₁ : (fun x => partial3 2 χ x • modeAvg Lz φ m k x) = fun x => partial3 2 (fun y => (χ y : ℂ)) x * modeAvg Lz φ m k x := by
    funext x
    rw [Complex.real_smul,hd]
  have e₂ : (fun x => χ x • modeAvg Lz g m k x) = fun x => (χ x : ℂ) * modeAvg Lz g m k x := by
    funext x
    rw [Complex.real_smul]
  rw [e₁,e₂,← h₁,← h₂,h₃]
  exact weak_test h (modeAvg_test hL hX _ _)

/-- A smooth bounded approximation of a horizontal unit coordinate. -/
def softRatio (i : Fin 3) (ε : ℝ) (x : Space3) : ℝ := x i * (Real.sqrt (radSq3 x + ε))⁻¹

lemma rad_square (x : Space3) : 0 ≤ radSq3 x := by unfold radSq3; positivity

lemma softRatio_smooth (i : Fin 3) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (softRatio i ε) := by
  have hr : ContDiff ℝ ∞ (fun x : Space3 => radSq3 x + ε) := by
    unfold radSq3
    exact (((coord_smooth 0).pow 2).add ((coord_smooth 1).pow 2)).add contDiff_const
  have hp (x : Space3) : 0 < radSq3 x + ε := add_pos_of_nonneg_of_pos (rad_square x) hε
  exact (coord_smooth i).mul ((hr.sqrt fun x => (hp x).ne').inv fun x => (Real.sqrt_pos.mpr (hp x)).ne')

lemma coord_rad (i : Fin 3) (hi : i ≠ 2) (x : Space3) : |x i| ≤ rad3 x := by
  apply Real.abs_le_sqrt
  unfold radSq3
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact absurd rfl hi

lemma softRatio_bound (i : Fin 3) (hi : i ≠ 2) {ε : ℝ} (hε : 0 < ε) (x : Space3) : |softRatio i ε x| ≤ 1 := by
  have hp : 0 < Real.sqrt (radSq3 x + ε) := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (rad_square x) hε)
  rw [softRatio,abs_mul,abs_inv,abs_of_pos hp,← div_eq_mul_inv]
  exact (div_le_one hp).mpr ((coord_rad i hi x).trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)))

lemma softRatio_limit (i : Fin 3) (hi : i ≠ 2) (x : Space3) :
    Tendsto (fun j : ℕ => softRatio i (1 / ((j : ℝ) + 1)) x) atTop (𝓝 (x i / rad3 x)) := by
  by_cases hx : rad3 x = 0
  · have h₀ : x i = 0 := abs_nonpos_iff.mp ((coord_rad i hi x).trans_eq hx)
    simp [softRatio,h₀]
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (radSq3 x)
    rw [add_zero] at h
    exact ((h.sqrt).inv₀ hx).const_mul (x i)

lemma softRatio_axial (i : Fin 3) (hi : i ≠ 2) {ε : ℝ} (hε : 0 < ε) (x : Space3) : partial3 2 (softRatio i ε) x = 0 := by
  have hl : (fun t : ℝ => softRatio i ε (x + t • basis3 2)) = fun _ => softRatio i ε x := by
    funext t
    have h₀ : (x + t • basis3 2) 0 = x 0 := by simp [basis3]
    have h₁ : (x + t • basis3 2) 1 = x 1 := by simp [basis3]
    have h₂ : (x + t • basis3 2) i = x i := by simp [basis3,hi]
    simp only [softRatio,radSq3,h₀,h₁,h₂]
  have h := (((softRatio_smooth i hε).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (basis3 2)).lineDeriv
  unfold partial3
  rw [← h,lineDeriv,hl,deriv_const]

/-- An axial weak derivative commutes with multiplication by a horizontal unit coordinate. -/
theorem axial_ratio (h : HasWeakDerivPipe Lz 2 φ g) (i : Fin 3) (hi : i ≠ 2) :
    HasWeakDerivPipe Lz 2 (fun x => (x i / rad3 x) • φ x) (fun x => (x i / rad3 x) • g x) := by
  have hm : AEStronglyMeasurable (fun x : Space3 => x i / rad3 x) (pipeMeasure Lz) :=
    ((coord_smooth i).continuous.measurable.div rad_continuous.measurable).aestronglyMeasurable
  have hb (x : Space3) : ‖x i / rad3 x‖ ≤ 1 := by
    have h₀ : 0 ≤ rad3 x := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg h₀]
    exact div_le_one_of_le₀ (coord_rad i hi x) (Real.sqrt_nonneg _)
  have hmem {v : Space3 → ℂ} (hv : MemLp v 2 (pipeMeasure Lz)) :
      MemLp (fun x => (x i / rad3 x) • v x) 2 (pipeMeasure Lz) := by
    apply hv.of_le (hm.smul hv.aestronglyMeasurable)
    filter_upwards with x
    change ‖(x i / rad3 x) • v x‖ ≤ ‖v x‖
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  refine ⟨hmem h.1,hmem h.2.1,fun χ hχ => ?_⟩
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  let X : ℕ → Space3 → ℝ := fun j x => softRatio i (ε j) x * χ x
  have hX (j : ℕ) : IsSmoothPeriodicPipeTest Lz (X j) := by
    obtain ⟨⟨hc,hp⟩,r,hr,hw⟩ := hχ
    refine ⟨⟨(softRatio_smooth i (hε j)).mul hc,fun x => ?_⟩,r,hr,fun x hx => ?_⟩
    · have hs : softRatio i (ε j) (shiftZ Lz x) = softRatio i (ε j) x := by
        fin_cases i
        · rfl
        · rfl
        · exact absurd rfl hi
      simp only [X,hp x,hs]
    · simp only [X,hw x hx,mul_zero]
  have hXd (j : ℕ) (x : Space3) : partial3 2 (X j) x = softRatio i (ε j) x * partial3 2 χ x := by
    have hd := (((softRatio_smooth i (hε j)).differentiable (by simp)) x).hasFDerivAt.mul
      ((hχ.1.1.differentiable (by simp)) x).hasFDerivAt
    have hz := softRatio_axial i hi (hε j) x
    unfold partial3 at hz ⊢
    rw [show fderiv ℝ (X j) x = _ from hd.fderiv]
    simp [hz]
  have hlim {ψ : Space3 → ℝ} (hψ : Continuous ψ) {v : Space3 → ℂ} (hv : MemLp v 2 (pipeMeasure Lz)) :
      Tendsto (fun j => ∫ x, (softRatio i (ε j) x * ψ x) • v x ∂pipeMeasure Lz) atTop
        (𝓝 (∫ x, ψ x • ((x i / rad3 x) • v x) ∂pipeMeasure Lz)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖ψ x • v x‖)
    · intro j
      exact (((softRatio_smooth i (hε j)).continuous.mul hψ).aestronglyMeasurable).smul hv.aestronglyMeasurable
    · exact (test_integrable hv hψ).norm
    · intro j
      filter_upwards with x
      rw [mul_smul,norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (softRatio_bound i hi (hε j) x)
    · filter_upwards with x
      have := ((softRatio_limit i hi x).mul_const (ψ x)).smul_const (v x)
      simpa only [mul_comm (x i / rad3 x),mul_smul] using this
  have h₁ := hlim (test_partial_continuous hχ.1.1 2) h.1
  have h₂ := (hlim hχ.1.1.continuous h.2.1).neg
  refine tendsto_nhds_unique h₁ (h₂.congr fun j => ?_)
  have hj := h.2.2 (X j) (hX j)
  simp only [hXd] at hj
  exact hj.symm

lemma radial_split (u : Space3 → Space3C) (x : Space3) :
    compR_C u x = (x 0 / rad3 x) • vecComp u 0 x + (x 1 / rad3 x) • vecComp u 1 x := by
  unfold compR_C
  split_ifs with h
  · simp [h]
  · simp only [WfieldC,vecComp,Complex.real_smul]
    push_cast
    ring

theorem radial_axial (hu : HasWeakDerivPipe Lz 2 u f) : HasWeakDerivPipe Lz 2 (compR_C u) (compR_C f) := by
  have h := (axial_ratio (vecComp_weak hu 0) 0 (by decide)).add (axial_ratio (vecComp_weak hu 1) 1 (by decide))
  have he (v : Space3 → Space3C) : compR_C v =
      (fun x => (x 0 / rad3 x) • vecComp v 0 x) + fun x => (x 1 / rad3 x) • vecComp v 1 x := funext (radial_split v)
  rw [he u,he f]
  exact h

/-- Parseval for one scalar component. -/
lemma scalar_sum (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) :
    Summable (fun p : ℤ × ℤ => radL2Norm (fourierCoeffCyl Lz φ p.1 p.2) ^ 2) ∧
    normL2Pipe Lz φ ^ 2 = (2 * Real.pi * Lz) * ∑' p : ℤ × ℤ, radL2Norm (fourierCoeffCyl Lz φ p.1 p.2) ^ 2 := by
  have h := modeAvg_hasSum hL hφ
  simp_rw [modeAvg_norm_sq hL hφ] at h
  have hA : 2 * Real.pi * Lz ≠ 0 := by positivity
  refine ⟨(summable_mul_left_iff hA).mp h.summable,?_⟩
  rw [← tsum_mul_left,h.tsum_eq]

lemma scalar_axial_sum (hL : 0 < Lz) (h : HasWeakDerivPipe Lz 2 φ g) :
    normL2Pipe Lz g ^ 2 = (2 * Real.pi * Lz) *
      ∑' p : ℤ × ℤ, axialWave Lz p.2 ^ 2 * radL2Norm (fourierCoeffCyl Lz φ p.1 p.2) ^ 2 := by
  have hs := modeAvg_hasSum hL h.2.1
  rw [← hs.tsum_eq,← tsum_mul_left]
  congr 1
  funext p
  rw [norm_congr (axial_mode_eq hL h p.1 p.2)]
  have hc : normL2Pipe Lz (fun x => Complex.I * (axialWave Lz p.2 : ℂ) * modeAvg Lz φ p.1 p.2 x) =
      |axialWave Lz p.2| * normL2Pipe Lz (modeAvg Lz φ p.1 p.2) := by
    unfold normL2Pipe normLpPipe
    have he := eLpNorm_const_smul (Complex.I * (axialWave Lz p.2 : ℂ)) (modeAvg Lz φ p.1 p.2) 2 (pipeMeasure Lz)
    rw [show (fun x => Complex.I * (axialWave Lz p.2 : ℂ) * modeAvg Lz φ p.1 p.2 x) =
      (Complex.I * (axialWave Lz p.2 : ℂ)) • modeAvg Lz φ p.1 p.2 from rfl,he,ENNReal.toReal_mul]
    congr 1
    simp
  rw [hc,mul_pow,sq_abs,modeAvg_norm_sq hL h.1]
  ring

lemma mean_coeff (hL : 0 < Lz) (h : ∀ᵐ x ∂pipeMeasure Lz, ∫ z in Ioo (0 : ℝ) Lz, φ (mkSpace3 (x 0) (x 1) z) = 0) :
    ∀ᵐ r ∂radialMeasure, ∀ n, fourierCoeffCyl Lz φ n 0 r = 0 := by
  have hc := (cyl_preserving Lz).quasiMeasurePreserving.ae h
  have hne : NeBot (ae (axisMeasure Lz)) := by
    rw [ae_neBot]
    intro h0
    have := congrArg (fun μ => μ univ) h0
    simp only [Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,Measure.coe_zero,Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at this
    exact absurd hL (not_lt.mpr this)
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with r hr n
  rw [coeff_raw]
  have hz : rawCoeff Lz φ n 0 r = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hr] with θ hθ
    obtain ⟨z,hz⟩ := hθ.exists
    change ∫ w in Ioo (0 : ℝ) Lz, φ (cylPt r θ w) = 0 at hz
    have he : (fun w => φ (cylPt r θ w) * Complex.exp (-Complex.I * (((n : ℝ) * θ + axialWave Lz 0 * w : ℝ) : ℂ))) =
        fun w => φ (cylPt r θ w) * Complex.exp (-Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
      funext w
      simp [axialWave]
    rw [he,integral_mul_const,hz,zero_mul]
    rfl
  rw [hz,smul_zero]

/-- Zero axial mean removes every mode with axial frequency zero. -/
theorem mean_mode (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (hm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) (n : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n 0 f x = 0 := by
  have hc (α : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, ∀ m, fourierCoeffCyl Lz (Frame.vector.comp (vecComp f) α) m 0 (rad3 x) = 0 := by
    refine radial_ae (P := fun r => ∀ m, fourierCoeffCyl Lz (Frame.vector.comp (vecComp f) α) m 0 r = 0) ?_
    apply mean_coeff hL
    let A : Space3C →L[ℂ] ℂ := ∑ γ, Frame.vector.C α γ • projC γ
    filter_upwards [hm,pipe_slice_ae hf] with x hx hi
    have ha : ∫ z in Ioo (0 : ℝ) Lz, f (mkSpace3 (x 0) (x 1) z) = 0 := by
      have h := (smul_eq_zero.mp hx).resolve_left (inv_ne_zero hL.ne')
      exact h
    have h := A.integral_comp_comm hi
    rw [ha,map_zero] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards with z
    simp [A,Frame.comp,vecComp]
  filter_upwards [ae_all_iff.mpr hc] with x hx
  have h (α : Fin 3) (m : ℤ) : modeAvg Lz (Frame.vector.comp (vecComp f) α) m 0 x = 0 := by
    rw [← norm_eq_zero,modeAvg_norm,hx α m,norm_zero]
  ext c
  change Frame.vector.avg Lz n 0 (vecComp f) c x = 0
  simp [Frame.avg,h]

lemma component_le (u : Space3 → Space3C) (n k : ℤ) : radL2Norm (modeHatR Lz u n k) ≤ modeNormL2 Lz u n k ∧
    radL2Norm (modeHatTheta Lz u n k) ≤ modeNormL2 Lz u n k ∧ radL2Norm (modeHatZ Lz u n k) ≤ modeNormL2 Lz u n k := by
  refine ⟨?_,?_,?_⟩ <;> apply Real.le_sqrt_of_sq_le <;>
    linarith only [sq_nonneg (radL2Norm (modeHatR Lz u n k)),sq_nonneg (radL2Norm (modeHatTheta Lz u n k)),
      sq_nonneg (radL2Norm (modeHatZ Lz u n k))]

/-- Orders, Bessel inequalities and Parseval identities for forcing and velocity. -/
theorem parseval_data (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz))
    (hfm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) (hu : InH1Pipe Lz u)
    (hum : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz u x = 0) :
      (∀ p : ℤ × ℤ, 0 ≤ modeNormL2 Lz f p.1 p.2 ∧ modeNormL2 Lz f p.1 p.2 ≤ modeNormH1 Lz f p.1 p.2 ∧
        modeNormH1 Lz f p.1 p.2 ≤ modeNormH2 Lz f p.1 p.2 ∧ (p.2 = 0 → modeNormH2 Lz f p.1 p.2 = 0)) ∧
      ((∀ᵐ x ∂pipeMeasure Lz, f x = 0) → ∀ p : ℤ × ℤ, modeNormH2 Lz f p.1 p.2 = 0) ∧
      Summable (fun p : ℤ × ℤ => modeNormL2 Lz f p.1 p.2 ^ 2) ∧
      (InH2Pipe Lz f → Summable (fun p : ℤ × ℤ => modeNormH2 Lz f p.1 p.2 ^ 2)) ∧
      (2 * Real.pi * Lz) * (∑' p : ℤ × ℤ, modeNormL2 Lz f p.1 p.2 ^ 2) ≤ normL2Pipe Lz f ^ 2 ∧
      (InH2Pipe Lz f → (2 * Real.pi * Lz) * (∑' p : ℤ × ℤ, modeNormH2 Lz f p.1 p.2 ^ 2) ≤ normH2Pipe Lz f ^ 2) ∧
      Summable (fun p : ℤ × ℤ => radL2Norm (modeHatR Lz u p.1 p.2) ^ 2) ∧
      Summable (fun p : ℤ × ℤ => radL2Norm (modeHatTheta Lz u p.1 p.2) ^ 2) ∧
      Summable (fun p : ℤ × ℤ => radL2Norm (modeHatZ Lz u p.1 p.2) ^ 2) ∧
      normL2Pipe Lz (compR_C u) ^ 2 = (2 * Real.pi * Lz) * (∑' p : ℤ × ℤ, radL2Norm (modeHatR Lz u p.1 p.2) ^ 2) ∧
      normL2Pipe Lz (compZ_C u) ^ 2 = (2 * Real.pi * Lz) * (∑' p : ℤ × ℤ, radL2Norm (modeHatZ Lz u p.1 p.2) ^ 2) ∧
      normL2Pipe Lz u ^ 2 = (2 * Real.pi * Lz) * (∑' p : ℤ × ℤ, modeNormL2 Lz u p.1 p.2 ^ 2) ∧
      normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) ^ 2 =
        (2 * Real.pi * Lz) * (∑' p : ℤ × ℤ, (axialWave Lz p.2) ^ 2 * radL2Norm (modeHatR Lz u p.1 p.2) ^ 2) ∧
      normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ^ 2 =
        (2 * Real.pi * Lz) * (∑' p : ℤ × ℤ, (axialWave Lz p.2) ^ 2 * radL2Norm (modeHatZ Lz u p.1 p.2) ^ 2) ∧
      (∀ p : ℤ × ℤ, p.2 = 0 → radL2Norm (modeHatR Lz u p.1 p.2) = 0 ∧
        radL2Norm (modeHatTheta Lz u p.1 p.2) = 0 ∧ radL2Norm (modeHatZ Lz u p.1 p.2) = 0) := by
  have hA : 2 * Real.pi * Lz ≠ 0 := by positivity
  have hs₀ := mode_l2_sum hL hf
  have hsu := mode_l2_sum hL hu.1
  have hR := scalar_sum hL (cylindrical_mem hu.1).1
  have hT := scalar_sum hL (theta_mem hu.1)
  have hZ := scalar_sum hL (cylindrical_mem hu.1).2.1
  have hweak {φ g : Space3 → ℂ} (h : HasWeakDerivPipe Lz 2 φ g) : HasWeakDerivPipe Lz 2 φ (weakDerivPipe Lz 2 φ) := by
    have hh : ∃ g, HasWeakDerivPipe Lz 2 φ g := ⟨g,h⟩
    rw [weakDerivPipe,dite_eq_left hh]
    exact hh.choose_spec
  have hdR := scalar_axial_sum hL (hweak (radial_axial (hu.weak 2)))
  have hdZ := scalar_axial_sum hL (hweak (vecComp_weak (hu.weak 2) 2))
  have hor (p : ℤ × ℤ) := mode_norm_order hL f p.1 p.2
  have hnR (p : ℤ × ℤ) : radL2Norm (modeHatR Lz u p.1 p.2) = radL2Norm (fourierCoeffCyl Lz (compR_C u) p.1 p.2) := hat_norm _
  have hnT (p : ℤ × ℤ) : radL2Norm (modeHatTheta Lz u p.1 p.2) = radL2Norm (fourierCoeffCyl Lz (compTheta_C u) p.1 p.2) := hat_norm _
  have hdiv {F : ℤ × ℤ → ℝ} {S : ℝ} (h : HasSum (fun p => 2 * Real.pi * Lz * F p) S) :
      Summable F ∧ (2 * Real.pi * Lz) * ∑' p, F p = S :=
    ⟨(summable_mul_left_iff hA).mp h.summable,by rw [← tsum_mul_left,h.tsum_eq]⟩
  refine ⟨fun p => ⟨(hor p).1,(hor p).2.1,(hor p).2.2,fun hp => ?_⟩,fun hz p => ?_,(hdiv hs₀).1,
    fun hf2 => (hdiv (mode_h2_sum hL hf2)).1,(hdiv hs₀).2.le,fun hf2 => (hdiv (mode_h2_sum hL hf2)).2.le,
    ?_,?_,hZ.1,?_,hZ.2,(hdiv hsu).2.symm,?_,hdZ,fun p hp => ?_⟩
  · rw [hp]
    exact mode_norm_zero hL hf (mean_mode hL hf hfm p.1)
  · apply mode_norm_zero hL hf
    have hc (γ : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, vecComp f γ x = (fun (_ : Fin 3) (_ : Space3) => (0 : ℂ)) γ x :=
      hz.mono fun x hx => by simp [vecComp,hx]
    filter_upwards [Frame.avg_congr (F := Frame.vector) hc p.1 p.2] with x hx
    ext c
    refine (hx c).trans ?_
    simp [Frame.avg,Frame.comp,modeAvg]
  · simp_rw [hnR]
    exact hR.1
  · simp_rw [hnT]
    exact hT.1
  · simp_rw [hnR]
    exact hR.2
  · simp_rw [hnR]
    exact hdR
  · have hz := mode_norm_zero hL hu.1 (mean_mode hL hu.1 hum p.1)
    have ho := mode_norm_order hL u p.1 0
    have h₀ : modeNormL2 Lz u p.1 0 = 0 := le_antisymm ((ho.2.1.trans ho.2.2).trans_eq hz) ho.1
    obtain ⟨h₁,h₂,h₃⟩ := component_le (Lz := Lz) u p.1 0
    rw [h₀] at h₁ h₂ h₃
    rw [hp]
    exact ⟨le_antisymm h₁ (Real.sqrt_nonneg _),le_antisymm h₂ (Real.sqrt_nonneg _),le_antisymm h₃ (Real.sqrt_nonneg _)⟩

end PipePoiseuille
