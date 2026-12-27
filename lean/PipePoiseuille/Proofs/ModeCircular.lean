-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeAverage

/-!
# Circular derivatives shift the angular frequency of a smooth average
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ContDiff

def circD (a : Fin 3) (φ : Space3 → ℂ) (x : Space3) : ℂ := ∑ i : Fin 3, circ a i * partial3 i φ x

/-- The derivative in the angular direction, equal to zero on the axis. -/
def angularD (φ : Space3 → ℂ) (x : Space3) : ℂ := (x 0 : ℂ) * partial3 1 φ x - (x 1 : ℂ) * partial3 0 φ x

lemma circD_smooth {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (a : Fin 3) : ContDiff ℝ ∞ (circD a φ) := by
  unfold circD
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

lemma wave_turn (Lz : ℝ) (m k : ℤ) (θ z : ℝ) (j : ℤ) :
    cylWave Lz (m + j) k (θ,z) = Complex.exp (-Complex.I * ((j * θ : ℝ) : ℂ)) * cylWave Lz m k (θ,z) := by
  unfold cylWave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exp_turn (θ : ℝ) : Complex.exp (-Complex.I * ((((1 : ℤ) : ℝ) * θ : ℝ) : ℂ)) = Real.cos θ - Real.sin θ * Complex.I := by
  rw [show -Complex.I * ((((1 : ℤ) : ℝ) * θ : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

lemma exp_turn' (θ : ℝ) : Complex.exp (-Complex.I * ((((-1 : ℤ) : ℝ) * θ : ℝ) : ℂ)) = Real.cos θ + Real.sin θ * Complex.I := by
  rw [show -Complex.I * ((((-1 : ℤ) : ℝ) * θ : ℝ) : ℂ) = (θ : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

/-- Integrate a derivative against an exponential over one period. -/
lemma line_parts {f g w : ℝ → ℂ} {c : ℂ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ z, HasDerivAt f (g z) z)
    (hw : ∀ z, HasDerivAt w (-c * w z) z) (hg : Continuous g) (he : f L * w L = f 0 * w 0) :
    ∫ z in Ioo (0 : ℝ) L, g z * w z = c * ∫ z in Ioo (0 : ℝ) L, f z * w z := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun z => (hw z).continuousAt
  have hc₁ := hg.mul hwc
  have hc₂ := hfc.mul hwc
  have hi₁ : IntegrableOn (fun z => g z * w z) (Ioo 0 L) := hc₁.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi₂ : IntegrableOn (fun z => f z * w z) (Ioo 0 L) := hc₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcd : Continuous (fun z => g z * w z + f z * (-c * w z)) := by fun_prop
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => f z * w z)
    (fun z _ => (hf z).mul (hw z)) (hcd.intervalIntegrable 0 L)
  rw [he,sub_self,intervalIntegral.integral_of_le hL,integral_Ioc_eq_integral_Ioo] at hz
  have hs : ∫ z in Ioo (0 : ℝ) L, (g z * w z + f z * (-c * w z)) =
      (∫ z in Ioo (0 : ℝ) L, g z * w z) - c * ∫ z in Ioo (0 : ℝ) L, f z * w z := by
    have e : (fun z => g z * w z + f z * (-c * w z)) = fun z => g z * w z - c * (f z * w z) := by
      funext z
      ring
    rw [e,integral_sub hi₁ (hi₂.const_mul c),integral_const_mul]
  rw [hs] at hz
  exact sub_eq_zero.mp hz

lemma wave_axial_deriv (Lz : ℝ) (m k : ℤ) (θ z : ℝ) :
    HasDerivAt (fun t => cylWave Lz m k (θ,t)) (-(Complex.I * (axialWave Lz k : ℂ)) * cylWave Lz m k (θ,z)) z := by
  have h : HasDerivAt (fun t : ℝ => (m * θ + axialWave Lz k * t : ℝ)) (axialWave Lz k) z := by
    simpa using ((hasDerivAt_id' z).const_mul (axialWave Lz k)).const_add (m * θ)
  have hh : HasDerivAt (fun t => cylWave Lz m k (θ,t)) _ z := (h.ofReal_comp.const_mul (-Complex.I)).cexp
  refine hh.congr_deriv ?_
  unfold cylWave
  ring

lemma wave_angle_deriv (Lz : ℝ) (m k : ℤ) (θ z : ℝ) :
    HasDerivAt (fun t => cylWave Lz m k (t,z)) (-(Complex.I * (m : ℂ)) * cylWave Lz m k (θ,z)) θ := by
  have h : HasDerivAt (fun t : ℝ => (m * t + axialWave Lz k * z : ℝ)) (m : ℝ) θ := by
    simpa using ((hasDerivAt_id' θ).const_mul (m : ℝ)).add_const (axialWave Lz k * z)
  have hh : HasDerivAt (fun t => cylWave Lz m k (t,z)) _ θ := (h.ofReal_comp.const_mul (-Complex.I)).cexp
  refine hh.congr_deriv ?_
  unfold cylWave
  push_cast
  ring

lemma probe_axial_deriv (x : Space3) (θ z : ℝ) : HasDerivAt (fun t => probe x θ t) (basis3 2) z := by
  have he : (fun t => probe x θ t) = fun t => probeLinear θ x + t • basis3 2 := funext fun t => probe_linear θ t x
  rw [he]
  simpa using ((hasDerivAt_id' z).smul_const (basis3 2)).const_add (probeLinear θ x)

lemma wave_axial_period {Lz : ℝ} (hL : 0 < Lz) (m k : ℤ) (θ : ℝ) :
    cylWave Lz m k (θ,Lz) = cylWave Lz m k (θ,0) := by
  unfold cylWave
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k,?_⟩
  have hne : (Lz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  unfold axialWave
  push_cast
  field_simp
  ring

lemma axial_parts {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) {Lz : ℝ} (hL : 0 < Lz) (hp : IsAxialPeriodic Lz φ)
    (m k : ℤ) (x : Space3) (θ : ℝ) :
    ∫ z in Ioo (0 : ℝ) Lz, partial3 2 φ (probe x θ z) * cylWave Lz m k (θ,z) =
      Complex.I * (axialWave Lz k : ℂ) * ∫ z in Ioo (0 : ℝ) Lz, φ (probe x θ z) * cylWave Lz m k (θ,z) := by
  have hd (z : ℝ) : HasDerivAt (fun t => φ (probe x θ t)) (partial3 2 φ (probe x θ z)) z :=
    ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt z (probe_axial_deriv x θ z)
  have hcp : Continuous (fun z => probe x θ z) := continuous_iff_continuousAt.mpr fun z => (probe_axial_deriv x θ z).continuousAt
  have he : φ (probe x θ Lz) = φ (probe x θ 0) := by
    have h := hp (probe x θ 0)
    have hs : shiftZ Lz (probe x θ 0) = probe x θ Lz := by
      ext i
      fin_cases i <;> simp [shiftZ,probe,mkSpace3]
    rwa [hs] at h
  exact line_parts hL.le hd (wave_axial_deriv Lz m k θ) ((test_partial_continuous hφ 2).comp hcp)
    (by rw [he,wave_axial_period hL])

lemma probe_angle_deriv (x : Space3) (θ z : ℝ) :
    HasDerivAt (fun t => probe x t z) ((probe x θ z 0) • basis3 1 - (probe x θ z 1) • basis3 0) θ := by
  have he : (fun t => probe x t z) = fun t => (Real.cos t * x 0 - Real.sin t * x 1) • basis3 0 +
      (Real.sin t * x 0 + Real.cos t * x 1) • basis3 1 + z • basis3 2 := by
    funext t
    ext i
    fin_cases i <;> simp [probe,mkSpace3,basis3]
  rw [he]
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  have h := ((((hc.mul_const (x 0)).sub (hs.mul_const (x 1))).smul_const (basis3 0)).add
    (((hs.mul_const (x 0)).add (hc.mul_const (x 1))).smul_const (basis3 1))).add_const (z • basis3 2)
  refine h.congr_deriv ?_
  ext i
  fin_cases i <;> simp [probe,mkSpace3,basis3] <;> ring

/-- An angular derivative acts on one frequency by multiplication. -/
theorem modeAvg_angular {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (Lz : ℝ) (m k : ℤ) (x : Space3) :
    modeAvg Lz (angularD φ) m k x = Complex.I * (m : ℂ) * modeAvg Lz φ m k x := by
  have hD : Continuous (angularD φ) := by
    unfold angularD
    exact ((Complex.continuous_ofReal.comp (coord_smooth 0).continuous).mul (test_partial_continuous hφ 1)).sub
      ((Complex.continuous_ofReal.comp (coord_smooth 1).continuous).mul (test_partial_continuous hφ 0))
  have hint {f : Space3 → ℂ} (hf : Continuous f) :
      Integrable (Function.uncurry fun θ z => f (probe x θ z) * cylWave Lz m k (θ,z))
        ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioo (0 : ℝ) Lz))) := by
    rw [Measure.prod_restrict]
    exact ((kernel_continuous hf Lz m k x).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hd (z θ : ℝ) : HasDerivAt (fun t => φ (probe x t z)) (angularD φ (probe x θ z)) θ := by
    have h := ((hφ.differentiable (by simp)) (probe x θ z)).hasFDerivAt.comp_hasDerivAt θ (probe_angle_deriv x θ z)
    refine h.congr_deriv ?_
    simp [angularD,partial3]
  have hcp (z : ℝ) : Continuous (fun θ => probe x θ z) :=
    continuous_iff_continuousAt.mpr fun θ => (probe_angle_deriv x θ z).continuousAt
  have hper (z : ℝ) : φ (probe x (2 * Real.pi) z) * cylWave Lz m k (2 * Real.pi,z) =
      φ (probe x 0 z) * cylWave Lz m k (0,z) := by
    have hw := wave_period Lz m k 0 z
    rw [zero_add] at hw
    rw [hw,show probe x (2 * Real.pi) z = probe x 0 z by simp [probe]]
  rw [modeAvg_split,modeAvg_split]
  unfold torusAvg
  rw [integral_integral_swap (hint hD),integral_integral_swap (hint hφ.continuous)]
  have hz (z : ℝ) := line_parts (c := Complex.I * (m : ℂ)) (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (hd z)
    (fun θ => wave_angle_deriv Lz m k θ z) (hD.comp (hcp z)) (hper z)
  simp_rw [hz]
  rw [integral_const_mul]
  simp only [Complex.real_smul]
  ring

lemma partial_smooth {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ (partial3 i φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Average commutes with a circular derivative after shifting the frequency. -/
theorem modeAvg_circ {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) {Lz : ℝ} (hL : 0 < Lz) (hp : IsAxialPeriodic Lz φ)
    (m k : ℤ) (a : Fin 3) (x : Space3) :
    circD a (modeAvg Lz φ m k) x = modeAvg Lz (circD a φ) (m + spin a) k x := by
  have hc (i : Fin 3) := kernel_continuous (test_partial_continuous hφ i) Lz m k x
  have h₀ := modeAvg_partial hφ Lz m k x 0 (by decide)
  have h₁ := modeAvg_partial hφ Lz m k x 1 (by decide)
  have hcos : Continuous (fun p : ℝ × ℝ => (Real.cos p.1 : ℂ)) := by fun_prop
  have hsin : Continuous (fun p : ℝ × ℝ => (Real.sin p.1 : ℂ)) := by fun_prop
  have hK₀ : Continuous (fun p : ℝ × ℝ => partial3 0 (fun y => φ (probe y p.1 p.2)) x * cylWave Lz m k (p.1,p.2)) := by
    refine ((hcos.mul (hc 0)).add (hsin.mul (hc 1))).congr fun p => ?_
    rw [probe_partial hφ]
    simp only [Matrix.cons_val_zero,Pi.add_apply,Pi.mul_apply]
    ring
  have hK₁ : Continuous (fun p : ℝ × ℝ => partial3 1 (fun y => φ (probe y p.1 p.2)) x * cylWave Lz m k (p.1,p.2)) := by
    refine ((hcos.mul (hc 1)).sub (hsin.mul (hc 0))).congr fun p => ?_
    rw [probe_partial hφ]
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Pi.sub_apply,Pi.mul_apply]
    ring
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  fin_cases a
  · change circD 0 _ x = modeAvg Lz (circD 0 φ) (m + 1) k x
    have he : circD 0 (modeAvg Lz φ m k) x = c * partial3 0 (modeAvg Lz φ m k) x +
        c * Complex.I * partial3 1 (modeAvg Lz φ m k) x := by
      simp [circD,Fin.sum_univ_three,circ,c]
    rw [he,h₀,h₁,modeAvg_split,mul_left_comm c,mul_left_comm (c * Complex.I),← mul_add,
      ← torusAvg_combine hK₀ hK₁]
    congr 2
    funext θ z
    rw [probe_partial hφ,probe_partial hφ,wave_turn,exp_turn]
    simp only [circD,Fin.sum_univ_three,circ,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    linear_combination (c * (Real.sin θ : ℂ) * partial3 1 φ (probe x θ z) * cylWave Lz m k (θ,z)) * Complex.I_sq
  · change circD 1 _ x = modeAvg Lz (circD 1 φ) (m + -1) k x
    have he : circD 1 (modeAvg Lz φ m k) x = c * partial3 0 (modeAvg Lz φ m k) x +
        -(c * Complex.I) * partial3 1 (modeAvg Lz φ m k) x := by
      simp [circD,Fin.sum_univ_three,circ,c]
    rw [he,h₀,h₁,modeAvg_split,mul_left_comm c,mul_left_comm (-(c * Complex.I)),← mul_add,
      ← torusAvg_combine hK₀ hK₁]
    congr 2
    funext θ z
    rw [probe_partial hφ,probe_partial hφ,wave_turn,exp_turn']
    simp only [circD,Fin.sum_univ_three,circ,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    linear_combination (c * (Real.sin θ : ℂ) * partial3 1 φ (probe x θ z) * cylWave Lz m k (θ,z)) * Complex.I_sq
  · change circD 2 _ x = modeAvg Lz (circD 2 φ) (m + 0) k x
    have he (g : Space3 → ℂ) : circD 2 g = partial3 2 g := by
      funext y
      simp [circD,Fin.sum_univ_three,circ]
    rw [he,he,modeAvg_axial hφ,add_zero,modeAvg_split,modeAvg_split]
    unfold torusAvg
    simp_rw [axial_parts hφ hL hp]
    rw [integral_const_mul]
    simp only [Complex.real_smul]
    ring

end PipePoiseuille
