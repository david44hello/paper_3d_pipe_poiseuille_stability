-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeCircular

/-!
# The frequency average on square-integrable fields
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ENNReal ContDiff

variable {Lz : ℝ} {φ ψ : Space3 → ℂ}

lemma rad_cyl {r : ℝ} (hr : 0 ≤ r) (α z : ℝ) : rad3 (cylPt r α z) = r := by
  rw [rad3,show radSq3 (cylPt r α z) = r ^ 2 by
    simp only [radSq3,cylPt,mkSpace3,WithLp.equiv_symm_apply,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq α],Real.sqrt_sq hr]

lemma rad_continuous : Continuous rad3 := by
  unfold rad3 radSq3
  fun_prop

lemma radial_unit : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

/-- A property valid at almost every radius is valid almost everywhere in the pipe. -/
lemma radial_ae {P : ℝ → Prop} (h : ∀ᵐ r ∂radialMeasure, P r) : ∀ᵐ x ∂pipeMeasure Lz, P (rad3 x) := by
  obtain ⟨N,hs,hm,hz⟩ := exists_measurable_superset_of_null h
  have hn : ∀ᵐ r ∂radialMeasure, r ∉ N := measure_eq_zero_iff_ae_notMem.mp hz
  have hx : ∀ᵐ x ∂pipeMeasure Lz, rad3 x ∉ N := by
    rw [← (cyl_preserving Lz).map_eq]
    refine (ae_map_iff (p := fun x => rad3 x ∉ N) (cyl_preserving Lz).measurable.aemeasurable
      ((rad_continuous.measurable hm).compl)).mpr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,Measure.quasiMeasurePreserving_fst.ae radial_unit] with p h₁ h₂
    rwa [cylMap,rad_cyl h₂.1.le]
  filter_upwards [hx] with x hx
  by_contra hc
  exact hx (hs hc)

lemma rad_quasi (Lz : ℝ) : QuasiMeasurePreserving rad3 (pipeMeasure Lz) radialMeasure := by
  refine ⟨rad_continuous.measurable,Measure.AbsolutelyContinuous.mk fun s hs h => ?_⟩
  rw [Measure.map_apply rad_continuous.measurable hs]
  exact measure_eq_zero_iff_ae_notMem.mpr (radial_ae (measure_eq_zero_iff_ae_notMem.mp h))

lemma rad_unit : ∀ᵐ x ∂pipeMeasure Lz, rad3 x ∈ Ioo (0 : ℝ) 1 := radial_ae radial_unit

lemma pipe_integral {F : Space3 → ℂ} (hF : Integrable F (pipeMeasure Lz)) :
    ∫ x, F x ∂pipeMeasure Lz =
      ∫ r, ∫ q, F (cylPt r q.1 q.2) ∂(angleMeasure.prod (axisMeasure Lz)) ∂radialMeasure := by
  have hp := cyl_preserving Lz
  have hm : AEStronglyMeasurable F (Measure.map cylMap (cylMeasure Lz)) := by
    rw [hp.map_eq]; exact hF.aestronglyMeasurable
  have h := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at h
  rw [h]
  exact integral_prod (fun p => F (cylMap p)) ((hp.integrable_comp hF.aestronglyMeasurable).mpr hF)

lemma coeff_congr (h : ∀ᵐ x ∂pipeMeasure Lz, φ x = ψ x) :
    ∀ᵐ r ∂radialMeasure, ∀ n k, fourierCoeffCyl Lz φ n k r = fourierCoeffCyl Lz ψ n k r := by
  have hc := (cyl_preserving Lz).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with r hr n k
  rw [coeff_raw,coeff_raw]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hr] with θ hθ
  apply integral_congr_ae
  filter_upwards [hθ] with z hz
  change φ (cylPt r θ z) = ψ (cylPt r θ z) at hz
  rw [hz]

lemma coeff_linear (hφ : MemLp φ 2 (pipeMeasure Lz)) (hψ : MemLp ψ 2 (pipeMeasure Lz)) (a b : ℂ) :
    ∀ᵐ r ∂radialMeasure, ∀ n k, fourierCoeffCyl Lz (fun x => a * φ x + b * ψ x) n k r =
      a * fourierCoeffCyl Lz φ n k r + b * fourierCoeffCyl Lz ψ n k r := by
  filter_upwards [cyl_slice hφ,cyl_slice hψ] with r h₁ h₂ n k
  have h₃ : MemLp (fun q : ℝ × ℝ => (fun x => a * φ x + b * ψ x) (cylPt r q.1 q.2)) 2 (angleMeasure.prod (axisMeasure Lz)) :=
    (h₁.const_mul a).add (h₂.const_mul b)
  have hi {g : ℝ × ℝ → ℂ} (hg : MemLp g 2 (angleMeasure.prod (axisMeasure Lz))) :
      Integrable (fun q => g q * cylWave Lz n k q) (angleMeasure.prod (axisMeasure Lz)) :=
    (hg.integrable (by norm_num)).mul_bdd (c := 1) (cylWave_continuous Lz n k).aestronglyMeasurable
      (ae_of_all _ fun q => (cylWave_norm Lz n k q).le)
  rw [coeff_raw,coeff_raw,coeff_raw,rawCoeff_prod h₁,rawCoeff_prod h₂,rawCoeff_prod h₃]
  have e : (fun q : ℝ × ℝ => (a * φ (cylPt r q.1 q.2) + b * ψ (cylPt r q.1 q.2)) * cylWave Lz n k q) =
      fun q => a * (φ (cylPt r q.1 q.2) * cylWave Lz n k q) + b * (ψ (cylPt r q.1 q.2) * cylWave Lz n k q) := by
    funext q
    ring
  rw [e,integral_add ((hi h₁).const_mul a) ((hi h₂).const_mul b),integral_const_mul,integral_const_mul]
  simp only [Complex.real_smul]
  ring

lemma modeAvg_at (Lz : ℝ) (φ : Space3 → ℂ) (m k : ℤ) (x : Space3) :
    ∃ α : ℝ, x = cylPt (rad3 x) α (x 2) ∧ modeAvg Lz φ m k x =
      Complex.exp (Complex.I * ((m * α + axialWave Lz k * x 2 : ℝ) : ℂ)) * fourierCoeffCyl Lz φ m k (rad3 x) := by
  obtain ⟨α,hα⟩ := cyl_surjective x
  refine ⟨α,hα,?_⟩
  conv_lhs => rw [hα]
  exact modeAvg_cyl Lz φ m k _ α _

lemma modeAvg_norm (Lz : ℝ) (φ : Space3 → ℂ) (m k : ℤ) (x : Space3) :
    ‖modeAvg Lz φ m k x‖ = ‖fourierCoeffCyl Lz φ m k (rad3 x)‖ := by
  obtain ⟨α,_,h⟩ := modeAvg_at Lz φ m k x
  rw [h,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- The average in terms of the radial coefficient and Cartesian coordinates. -/
lemma modeAvg_phase (Lz : ℝ) (φ : Space3 → ℂ) (m k : ℤ) {x : Space3} (hx : rad3 x ≠ 0) :
    modeAvg Lz φ m k x = ((x 0 : ℂ) / (rad3 x : ℂ) + Complex.I * ((x 1 : ℂ) / (rad3 x : ℂ))) ^ m *
      axialPhase Lz k x * fourierCoeffCyl Lz φ m k (rad3 x) := by
  obtain ⟨α,hα,h⟩ := modeAvg_at Lz φ m k x
  have hr : (rad3 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have h₀ : x 0 = rad3 x * Real.cos α := congrArg (fun y : Space3 => y 0) hα
  have h₁ : x 1 = rad3 x * Real.sin α := congrArg (fun y : Space3 => y 1) hα
  have he : (x 0 : ℂ) / (rad3 x : ℂ) + Complex.I * ((x 1 : ℂ) / (rad3 x : ℂ)) = Complex.exp ((α : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    rw [show (x 0 : ℂ) = (rad3 x : ℂ) * (Real.cos α : ℂ) by rw [← Complex.ofReal_mul,← h₀],
      show (x 1 : ℂ) = (rad3 x : ℂ) * (Real.sin α : ℂ) by rw [← Complex.ofReal_mul,← h₁]]
    field_simp
  rw [h,he,← Complex.exp_int_mul,axialPhase,← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma modeAvg_congr (h : ∀ᵐ x ∂pipeMeasure Lz, φ x = ψ x) (m k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, modeAvg Lz φ m k x = modeAvg Lz ψ m k x := by
  filter_upwards [radial_ae (coeff_congr h),rad_unit] with x hx hr
  rw [modeAvg_phase Lz φ m k hr.1.ne',modeAvg_phase Lz ψ m k hr.1.ne',hx m k]

lemma modeAvg_linear (hφ : MemLp φ 2 (pipeMeasure Lz)) (hψ : MemLp ψ 2 (pipeMeasure Lz)) (a b : ℂ) (m k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, modeAvg Lz (fun y => a * φ y + b * ψ y) m k x =
      a * modeAvg Lz φ m k x + b * modeAvg Lz ψ m k x := by
  filter_upwards [radial_ae (coeff_linear hφ hψ a b),rad_unit] with x hx hr
  rw [modeAvg_phase Lz _ m k hr.1.ne',modeAvg_phase Lz φ m k hr.1.ne',modeAvg_phase Lz ψ m k hr.1.ne',hx m k]
  ring

lemma zpow_measurable {f : Space3 → ℂ} (hf : Measurable f) (m : ℤ) : Measurable (fun x => f x ^ m) := by
  cases m with
  | ofNat n => simpa using hf.pow_const n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hf.pow_const (n+1)).inv

lemma modeAvg_measurable (hφ : MemLp φ 2 (pipeMeasure Lz)) (m k : ℤ) :
    AEStronglyMeasurable (modeAvg Lz φ m k) (pipeMeasure Lz) := by
  have hc := (coeff_measurable hφ m k).comp_quasiMeasurePreserving (rad_quasi Lz)
  have hr : Measurable (fun x : Space3 => (rad3 x : ℂ)) := (Complex.continuous_ofReal.comp rad_continuous).measurable
  have h₀ : Measurable (fun x : Space3 => (x 0 : ℂ)) := (Complex.continuous_ofReal.comp (coord_smooth 0).continuous).measurable
  have h₁ : Measurable (fun x : Space3 => (x 1 : ℂ)) := (Complex.continuous_ofReal.comp (coord_smooth 1).continuous).measurable
  have hp : Measurable (fun x : Space3 => ((x 0 : ℂ) / (rad3 x : ℂ) + Complex.I * ((x 1 : ℂ) / (rad3 x : ℂ))) ^ m) :=
    zpow_measurable ((h₀.div hr).add ((h₁.div hr).const_mul Complex.I)) m
  apply ((hp.aestronglyMeasurable.mul (axial_phase_smooth Lz k).continuous.aestronglyMeasurable).mul hc).congr
  filter_upwards [rad_unit] with x hx
  exact (modeAvg_phase Lz φ m k hx.1.ne').symm

lemma torus_mass (Lz : ℝ) : (angleMeasure.prod (axisMeasure Lz)) univ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal Lz := by
  rw [← univ_prod_univ,Measure.prod_prod]
  simp

/-- Energy of one frequency in terms of its radial coefficient. -/
lemma modeAvg_energy (hφ : MemLp φ 2 (pipeMeasure Lz)) (m k : ℤ) :
    ∫⁻ x, ‖modeAvg Lz φ m k x‖ₑ ^ 2 ∂pipeMeasure Lz =
      ENNReal.ofReal (2 * Real.pi * Lz) * ∫⁻ r, ‖fourierCoeffCyl Lz φ m k r‖ₑ ^ 2 ∂radialMeasure := by
  rw [pipe_lintegral (modeAvg_measurable hφ m k),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [radial_unit] with r hr
  have h (q : ℝ × ℝ) : ‖modeAvg Lz φ m k (cylPt r q.1 q.2)‖ₑ = ‖fourierCoeffCyl Lz φ m k r‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm,modeAvg_norm,rad_cyl hr.1.le]
  simp_rw [h]
  rw [lintegral_const,torus_mass,ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),mul_comm]

lemma coeff_finite (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) (m k : ℤ) :
    MemLp (fourierCoeffCyl Lz φ m k) 2 radialMeasure := by
  rw [square_mem (coeff_measurable hφ m k)]
  have h := pipe_parseval hL hφ
  have hfin := (square_mem hφ.aestronglyMeasurable).mp hφ
  rw [← h] at hfin
  have hA : ENNReal.ofReal (2 * Real.pi * Lz) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hs := ENNReal.lt_top_of_mul_ne_top_right hfin hA
  exact ne_top_of_le_ne_top hs.ne
    (ENNReal.le_tsum (f := fun p : ℤ × ℤ => ∫⁻ r, ‖fourierCoeffCyl Lz φ p.1 p.2 r‖ₑ ^ 2 ∂radialMeasure) (m,k))

theorem modeAvg_mem (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) (m k : ℤ) :
    MemLp (modeAvg Lz φ m k) 2 (pipeMeasure Lz) := by
  rw [square_mem (modeAvg_measurable hφ m k),modeAvg_energy hφ m k]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((square_mem (coeff_measurable hφ m k)).mp (coeff_finite hL hφ m k))

/-- The radial norm is an L² norm for r dr. -/
lemma rad_norm {f : ℝ → ℂ} (hf : AEStronglyMeasurable f radialMeasure) :
    radL2Norm f = (eLpNorm f 2 radialMeasure).toReal := by
  have hint : ∫ r in Ioo (0 : ℝ) 1, ‖f r‖ ^ 2 * r = ∫ r, ‖f r‖ ^ 2 ∂radialMeasure := by
    rw [radialMeasure,integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [ENNReal.toReal_ofReal hr.1.le,smul_eq_mul,mul_comm]
  have hsq : ∫ r, ‖f r‖ ^ 2 ∂radialMeasure = (eLpNorm f 2 radialMeasure).toReal ^ 2 := by
    rw [← ENNReal.toReal_pow,square_norm hf,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hf.norm.pow 2)]
    congr 1
    apply lintegral_congr
    intro r
    rw [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]
  rw [radL2Norm,hint,hsq,Real.sqrt_sq ENNReal.toReal_nonneg]

lemma pipe_norm_sq {E : Type} [NormedAddCommGroup E] {f : Space3 → E} (hf : AEStronglyMeasurable f (pipeMeasure Lz)) :
    normL2Pipe Lz f ^ 2 = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂pipeMeasure Lz).toReal := by
  rw [normL2Pipe,normLpPipe,← ENNReal.toReal_pow,square_norm hf]

lemma rad_norm_sq {f : ℝ → ℂ} (hf : AEStronglyMeasurable f radialMeasure) :
    radL2Norm f ^ 2 = (∫⁻ r, ‖f r‖ₑ ^ 2 ∂radialMeasure).toReal := by
  rw [rad_norm hf,← ENNReal.toReal_pow,square_norm hf]

lemma modeAvg_norm_sq (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) (m k : ℤ) :
    normL2Pipe Lz (modeAvg Lz φ m k) ^ 2 = 2 * Real.pi * Lz * radL2Norm (fourierCoeffCyl Lz φ m k) ^ 2 := by
  rw [pipe_norm_sq (modeAvg_measurable hφ m k),modeAvg_energy hφ m k,rad_norm_sq (coeff_measurable hφ m k),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

/-- Parseval in terms of the energies of the individual frequencies. -/
theorem modeAvg_hasSum (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) :
    HasSum (fun p : ℤ × ℤ => normL2Pipe Lz (modeAvg Lz φ p.1 p.2) ^ 2) (normL2Pipe Lz φ ^ 2) := by
  have he (p : ℤ × ℤ) : normL2Pipe Lz (modeAvg Lz φ p.1 p.2) ^ 2 =
      (ENNReal.ofReal (2 * Real.pi * Lz) * ∫⁻ r, ‖fourierCoeffCyl Lz φ p.1 p.2 r‖ₑ ^ 2 ∂radialMeasure).toReal := by
    rw [pipe_norm_sq (modeAvg_measurable hφ p.1 p.2),modeAvg_energy hφ p.1 p.2]
  have h := pipe_parseval hL hφ
  rw [← ENNReal.tsum_mul_left] at h
  simp_rw [he]
  have hfin := (square_mem hφ.aestronglyMeasurable).mp hφ
  rw [← h] at hfin
  rw [pipe_norm_sq hφ.aestronglyMeasurable,← h,ENNReal.tsum_toReal_eq (fun p => ENNReal.ne_top_of_tsum_ne_top hfin p)]
  exact ENNReal.hasSum_toReal hfin

lemma wave_neg (Lz : ℝ) (m k : ℤ) (q : ℝ × ℝ) :
    cylWave Lz (-m) (-k) q = Complex.exp (Complex.I * ((m * q.1 + axialWave Lz k * q.2 : ℝ) : ℂ)) := by
  unfold cylWave axialWave
  congr 1
  push_cast
  ring

lemma pipe_product_integrable (hφ : MemLp φ 2 (pipeMeasure Lz)) (hψ : MemLp ψ 2 (pipeMeasure Lz)) :
    Integrable (fun x => φ x * ψ x) (pipeMeasure Lz) := memLp_one_iff_integrable.mp (hφ.mul hψ)

private lemma dual_half (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) (hψ : MemLp ψ 2 (pipeMeasure Lz)) (m k : ℤ) :
    ∫ x, modeAvg Lz φ m k x * ψ x ∂pipeMeasure Lz =
      ((2 * Real.pi * Lz : ℝ) : ℂ) * ∫ r, fourierCoeffCyl Lz φ m k r * fourierCoeffCyl Lz ψ (-m) (-k) r ∂radialMeasure := by
  rw [pipe_integral (pipe_product_integrable (modeAvg_mem hL hφ m k) hψ),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [cyl_slice hψ] with r hr
  have h (q : ℝ × ℝ) : modeAvg Lz φ m k (cylPt r q.1 q.2) * ψ (cylPt r q.1 q.2) =
      fourierCoeffCyl Lz φ m k r * (ψ (cylPt r q.1 q.2) * cylWave Lz (-m) (-k) q) := by
    rw [modeAvg_cyl,wave_neg]
    ring
  simp_rw [h]
  rw [integral_const_mul,← rawCoeff_prod hr,coeff_raw Lz ψ,Complex.real_smul]
  have hne : ((2 * Real.pi * Lz : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_inv]
  field_simp

/-- The transpose of one frequency average has the opposite frequency. -/
theorem modeAvg_dual (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) (hψ : MemLp ψ 2 (pipeMeasure Lz)) (m k : ℤ) :
    ∫ x, modeAvg Lz φ m k x * ψ x ∂pipeMeasure Lz = ∫ x, φ x * modeAvg Lz ψ (-m) (-k) x ∂pipeMeasure Lz := by
  rw [dual_half hL hφ hψ]
  simp_rw [mul_comm (φ _)]
  rw [dual_half hL hψ hφ,neg_neg,neg_neg]
  simp_rw [mul_comm (fourierCoeffCyl Lz φ m k _)]

end PipePoiseuille
