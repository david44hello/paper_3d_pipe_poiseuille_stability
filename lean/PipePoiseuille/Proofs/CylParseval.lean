-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.CylMeasure
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Parseval's identity for the angular and axial Fourier coefficients

The two one-dimensional identities are applied in turn on each radius.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ENNReal

lemma wave_fourier {T : ℝ} (hT : 0 < T) (n : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle T) = Complex.exp (-Complex.I * ((2 * Real.pi / T * n * x : ℝ) : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  field_simp

/-- Square integrability in extended nonnegative form. -/
lemma square_mem {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf : AEStronglyMeasurable f μ) : MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
  rw [memLp_iff,eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hf,lt_top_iff_ne_top]
  simp

lemma square_norm {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simpa using h

/-- Bessel's identity in extended nonnegative form on one period. -/
theorem interval_parseval {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) (hfin : ∫⁻ x in Ioo 0 T, ‖f x‖ₑ ^ 2 ≠ ⊤) :
    ∑' n : ℤ, ‖∫ x in Ioo 0 T, f x * Complex.exp (-Complex.I * ((2 * Real.pi / T * n * x : ℝ) : ℂ))‖ₑ ^ 2 =
      ENNReal.ofReal T * ∫⁻ x in Ioo 0 T, ‖f x‖ₑ ^ 2 := by
  have hr : (volume.restrict (Ioc (0 : ℝ) T)) = volume.restrict (Ioo 0 T) := Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hL : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)) := (square_mem hf).mpr hfin
  have hs := hasSum_sq_fourierCoeffOn (a := 0) (b := T) hT (by rw [hr]; exact hL)
  have hi : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Ioo 0 T)) := hL.integrable_norm_pow (by norm_num)
  have hc (n : ℤ) : fourierCoeffOn hT f n = (T⁻¹ : ℝ) •
      ∫ x in Ioo 0 T, f x * Complex.exp (-Complex.I * ((2 * Real.pi / T * n * x : ℝ) : ℂ)) := by
    rw [fourierCoeffOn_eq_integral,sub_zero,one_div,intervalIntegral.integral_of_le hT.le,hr]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [wave_fourier hT n x,smul_eq_mul,mul_comm]
  have hs' : HasSum (fun n : ℤ => ‖∫ x in Ioo 0 T, f x * Complex.exp (-Complex.I * ((2 * Real.pi / T * n * x : ℝ) : ℂ))‖ ^ 2)
      (T * ∫ x in Ioo 0 T, ‖f x‖ ^ 2) := by
    have h := hs.mul_left (T^2)
    convert h using 1
    · funext n
      rw [hc,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    · rw [sub_zero,intervalIntegral.integral_of_le hT.le,hr,smul_eq_mul]
      field_simp
  have he : ∀ n : ℤ, ‖∫ x in Ioo 0 T, f x * Complex.exp (-Complex.I * ((2 * Real.pi / T * n * x : ℝ) : ℂ))‖ₑ ^ 2 =
      ENNReal.ofReal (‖∫ x in Ioo 0 T, f x * Complex.exp (-Complex.I * ((2 * Real.pi / T * n * x : ℝ) : ℂ))‖ ^ 2) := by
    intro n
    rw [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs'.summable,hs'.tsum_eq,
    ENNReal.ofReal_mul hT.le,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]

/-- The cylindrical coefficient before normalization by the area of the torus. -/
def rawCoeff (Lz : ℝ) (φ : Space3 → ℂ) (n k : ℤ) (r : ℝ) : ℂ :=
  ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ z in Ioo (0 : ℝ) Lz,
    φ (cylPt r θ z) * Complex.exp (-Complex.I * (((n : ℝ) * θ + axialWave Lz k * z : ℝ) : ℂ))

lemma coeff_raw (Lz : ℝ) (φ : Space3 → ℂ) (n k : ℤ) (r : ℝ) :
    fourierCoeffCyl Lz φ n k r = ((2 * Real.pi * Lz)⁻¹ : ℝ) • rawCoeff Lz φ n k r := rfl

def cylWave (Lz : ℝ) (n k : ℤ) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((n : ℝ) * q.1 + axialWave Lz k * q.2 : ℝ) : ℂ))

lemma cylWave_norm (Lz : ℝ) (n k : ℤ) (q : ℝ × ℝ) : ‖cylWave Lz n k q‖ = 1 := by
  rw [cylWave,show -Complex.I * (((n : ℝ) * q.1 + axialWave Lz k * q.2 : ℝ) : ℂ) =
    ((-((n : ℝ) * q.1 + axialWave Lz k * q.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma cylWave_continuous (Lz : ℝ) (n k : ℤ) : Continuous (cylWave Lz n k) := by
  unfold cylWave; fun_prop

/-- On almost every radius a square-integrable field has square-integrable slices. -/
lemma cyl_slice {Lz : ℝ} {φ : Space3 → ℂ} (hφ : MemLp φ 2 (pipeMeasure Lz)) :
    ∀ᵐ r ∂radialMeasure, MemLp (fun q : ℝ × ℝ => φ (cylPt r q.1 q.2)) 2 (angleMeasure.prod (axisMeasure Lz)) := by
  have hc := hφ.comp_measurePreserving (cyl_preserving Lz)
  have hs := hc.aestronglyMeasurable
  have hfin := (square_mem hs).mp hc
  rw [lintegral_prod _ (hs.enorm.pow_const _)] at hfin
  filter_upwards [hs.prodMk_left,ae_lt_top' (hs.enorm.pow_const _).lintegral_prod_right' hfin] with r h₁ h₂
  exact (square_mem h₁).mpr h₂.ne

lemma rawCoeff_prod {Lz : ℝ} {φ : Space3 → ℂ} {r : ℝ}
    (h : MemLp (fun q : ℝ × ℝ => φ (cylPt r q.1 q.2)) 2 (angleMeasure.prod (axisMeasure Lz))) (n k : ℤ) :
    rawCoeff Lz φ n k r = ∫ q, φ (cylPt r q.1 q.2) * cylWave Lz n k q ∂(angleMeasure.prod (axisMeasure Lz)) := by
  have hi : Integrable (fun q : ℝ × ℝ => φ (cylPt r q.1 q.2) * cylWave Lz n k q) (angleMeasure.prod (axisMeasure Lz)) :=
    (h.integrable (by norm_num)).mul_bdd (c := 1) (cylWave_continuous Lz n k).aestronglyMeasurable
      (ae_of_all _ fun q => (cylWave_norm Lz n k q).le)
  rw [integral_prod _ hi]
  rfl

/-- Parseval on a single radius. -/
theorem torus_parseval {Lz : ℝ} (hL : 0 < Lz) {g : ℝ × ℝ → ℂ}
    (hg : MemLp g 2 (angleMeasure.prod (axisMeasure Lz))) :
    ∑' p : ℤ × ℤ, ‖∫ q, g q * cylWave Lz p.1 p.2 q ∂(angleMeasure.prod (axisMeasure Lz))‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi * Lz) * ∫⁻ q, ‖g q‖ₑ ^ 2 ∂(angleMeasure.prod (axisMeasure Lz)) := by
  have hT : 0 < 2 * Real.pi := by positivity
  have hs := hg.aestronglyMeasurable
  have hfin' := (square_mem hs).mp hg
  rw [lintegral_prod _ (hs.enorm.pow_const _)] at hfin'
  let e : ℤ → ℝ → ℂ := fun k z => Complex.exp (-Complex.I * ((2 * Real.pi / Lz * k * z : ℝ) : ℂ))
  let c : ℤ → ℝ → ℂ := fun k θ => ∫ z in Ioo (0 : ℝ) Lz, g (θ,z) * e k z
  have hen (k : ℤ) (z : ℝ) : ‖e k z‖ = 1 := by
    have h := cylWave_norm Lz 0 k (0,z)
    simpa [cylWave,axialWave,e] using h
  have hee (k : ℤ) : Continuous (e k) := by unfold e; fun_prop
  have hi (n k : ℤ) : Integrable (fun q : ℝ × ℝ => g q * cylWave Lz n k q) (angleMeasure.prod (axisMeasure Lz)) :=
    (hg.integrable (by norm_num)).mul_bdd (c := 1) (cylWave_continuous Lz n k).aestronglyMeasurable
      (ae_of_all _ fun q => (cylWave_norm Lz n k q).le)
  have hslice : ∀ᵐ θ ∂angleMeasure, ∑' k : ℤ, ‖c k θ‖ₑ ^ 2 =
      ENNReal.ofReal Lz * ∫⁻ z in Ioo (0 : ℝ) Lz, ‖g (θ,z)‖ₑ ^ 2 := by
    filter_upwards [hs.prodMk_left,ae_lt_top' (hs.enorm.pow_const _).lintegral_prod_right' hfin'] with θ h₁ h₂
    exact interval_parseval hL h₁ h₂.ne
  have hcm (k : ℤ) : AEStronglyMeasurable (c k) angleMeasure := by
    have h : AEStronglyMeasurable (fun q : ℝ × ℝ => g q * e k q.2) (angleMeasure.prod (axisMeasure Lz)) :=
      hs.mul ((hee k).comp continuous_snd).aestronglyMeasurable
    exact h.integral_prod_right'
  have hcfin (k : ℤ) : ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ‖c k θ‖ₑ ^ 2 ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Lz)) hfin')
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hslice] with θ h
    rw [← h]
    exact ENNReal.le_tsum (f := fun j => ‖c j θ‖ₑ ^ 2) k
  have hinner (n k : ℤ) : ∫ q, g q * cylWave Lz n k q ∂(angleMeasure.prod (axisMeasure Lz)) =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), c k θ *
        Complex.exp (-Complex.I * ((2 * Real.pi / (2 * Real.pi) * n * θ : ℝ) : ℂ)) := by
    rw [integral_prod _ (hi n k)]
    apply integral_congr_ae
    filter_upwards with θ
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    simp only [cylWave,e,axialWave]
    rw [mul_assoc (g (θ,z)),← Complex.exp_add,div_self hT.ne']
    congr 2
    push_cast
    ring
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm]
  simp_rw [hinner]
  have hsum (k : ℤ) := interval_parseval hT (hcm k) (hcfin k)
  simp_rw [hsum]
  rw [ENNReal.tsum_mul_left,← lintegral_tsum (fun k => ((hcm k).enorm.pow_const _)),
    lintegral_congr_ae hslice,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,
    ← ENNReal.ofReal_mul hT.le,lintegral_prod _ (hs.enorm.pow_const _)]

lemma rawCoeff_measurable {Lz : ℝ} {φ : Space3 → ℂ} (hφ : MemLp φ 2 (pipeMeasure Lz)) (n k : ℤ) :
    AEStronglyMeasurable (rawCoeff Lz φ n k) radialMeasure := by
  have hc := hφ.comp_measurePreserving (cyl_preserving Lz)
  have h : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => φ (cylMap p) * cylWave Lz n k p.2) (cylMeasure Lz) :=
    hc.aestronglyMeasurable.mul ((cylWave_continuous Lz n k).comp continuous_snd).aestronglyMeasurable
  apply h.integral_prod_right'.congr
  filter_upwards [cyl_slice hφ] with r hr
  exact (rawCoeff_prod hr n k).symm

lemma pipe_lintegral {Lz : ℝ} {φ : Space3 → ℂ} (hφ : AEStronglyMeasurable φ (pipeMeasure Lz)) :
    ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂pipeMeasure Lz =
      ∫⁻ r, ∫⁻ q, ‖φ (cylPt r q.1 q.2)‖ₑ ^ 2 ∂(angleMeasure.prod (axisMeasure Lz)) ∂radialMeasure := by
  have hc := hφ.comp_measurePreserving (cyl_preserving Lz)
  have hm : AEMeasurable (fun x => ‖φ x‖ₑ ^ 2) (Measure.map cylMap (cylMeasure Lz)) := by
    rw [(cyl_preserving Lz).map_eq]
    exact hφ.enorm.pow_const _
  have h := lintegral_map' hm (cyl_preserving Lz).measurable.aemeasurable
  rw [(cyl_preserving Lz).map_eq] at h
  exact h.trans (lintegral_prod (fun p => ‖φ (cylMap p)‖ₑ ^ 2) (hc.enorm.pow_const 2))

lemma coeff_enorm {Lz : ℝ} (hL : 0 < Lz) (φ : Space3 → ℂ) (n k : ℤ) (r : ℝ) :
    ‖fourierCoeffCyl Lz φ n k r‖ₑ ^ 2 =
      (ENNReal.ofReal (2 * Real.pi * Lz))⁻¹ ^ 2 * ‖rawCoeff Lz φ n k r‖ₑ ^ 2 := by
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  rw [coeff_raw,enorm_smul,mul_pow,Real.enorm_eq_ofReal (by positivity),ENNReal.ofReal_inv_of_pos hA]

lemma radius_parseval {Lz : ℝ} (hL : 0 < Lz) {φ : Space3 → ℂ} (hφ : MemLp φ 2 (pipeMeasure Lz)) :
    ∀ᵐ r ∂radialMeasure, ∑' p : ℤ × ℤ, ‖fourierCoeffCyl Lz φ p.1 p.2 r‖ₑ ^ 2 =
      (ENNReal.ofReal (2 * Real.pi * Lz))⁻¹ *
        ∫⁻ q, ‖φ (cylPt r q.1 q.2)‖ₑ ^ 2 ∂(angleMeasure.prod (axisMeasure Lz)) := by
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  filter_upwards [cyl_slice hφ] with r h
  simp_rw [coeff_enorm hL,rawCoeff_prod h]
  rw [ENNReal.tsum_mul_left,torus_parseval hL h,sq,← mul_assoc,mul_assoc (ENNReal.ofReal (2 * Real.pi * Lz))⁻¹,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top,mul_one]

lemma coeff_measurable {Lz : ℝ} {φ : Space3 → ℂ} (hφ : MemLp φ 2 (pipeMeasure Lz)) (n k : ℤ) :
    AEStronglyMeasurable (fourierCoeffCyl Lz φ n k) radialMeasure :=
  (rawCoeff_measurable hφ n k).const_smul ((2 * Real.pi * Lz)⁻¹ : ℝ)

/-- Cylindrical Parseval identity in extended nonnegative form. -/
theorem pipe_parseval {Lz : ℝ} (hL : 0 < Lz) {φ : Space3 → ℂ} (hφ : MemLp φ 2 (pipeMeasure Lz)) :
    ENNReal.ofReal (2 * Real.pi * Lz) *
      ∑' p : ℤ × ℤ, ∫⁻ r, ‖fourierCoeffCyl Lz φ p.1 p.2 r‖ₑ ^ 2 ∂radialMeasure =
      ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂pipeMeasure Lz := by
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  rw [← lintegral_tsum (fun p : ℤ × ℤ => ((coeff_measurable hφ p.1 p.2).enorm.pow_const 2)),
    lintegral_congr_ae (radius_parseval hL hφ),
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hA).ne'),
    ← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top,one_mul,
    pipe_lintegral hφ.aestronglyMeasurable]

end PipePoiseuille
