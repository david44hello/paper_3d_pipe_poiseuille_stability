-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.CylParseval
public import PipePoiseuille.Proofs.MeanSmooth
public import PipePoiseuille.Proofs.TestDerivatives

/-!
# One angular and axial frequency as an average over the symmetries

The average is smooth across the axis when the given field is smooth.
A derivative in a circular direction shifts the angular frequency by one.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ContDiff

/-- Rotate the horizontal part and replace the axial coordinate. -/
def probe (x : Space3) (θ z : ℝ) : Space3 :=
  mkSpace3 (Real.cos θ * x 0 - Real.sin θ * x 1) (Real.sin θ * x 0 + Real.cos θ * x 1) z

def modeAvg (Lz : ℝ) (φ : Space3 → ℂ) (m k : ℤ) (x : Space3) : ℂ :=
  Complex.exp (Complex.I * ((axialWave Lz k * x 2 : ℝ) : ℂ)) *
    (((2 * Real.pi * Lz)⁻¹ : ℝ) • ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ z in Ioo (0 : ℝ) Lz,
      φ (probe x θ z) * cylWave Lz m k (θ,z))

lemma probe_cyl (r α z θ w : ℝ) : probe (cylPt r α z) θ w = cylPt r (α + θ) w := by
  ext i
  fin_cases i <;> simp [probe,cylPt,mkSpace3,Real.cos_add,Real.sin_add] <;> ring

lemma probe_rad (x : Space3) (θ z : ℝ) : radSq3 (probe x θ z) = radSq3 x := by
  simp only [radSq3,probe,mkSpace3,WithLp.equiv_symm_apply,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma cyl_period (r θ z : ℝ) : cylPt r (θ + 2 * Real.pi) z = cylPt r θ z := by
  simp [cylPt]

lemma wave_period (Lz : ℝ) (m k : ℤ) (θ z : ℝ) :
    cylWave Lz m k (θ + 2 * Real.pi,z) = cylWave Lz m k (θ,z) := by
  unfold cylWave
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-m,by push_cast; ring⟩

lemma wave_shift (Lz : ℝ) (m k : ℤ) (α θ z : ℝ) :
    cylWave Lz m k (θ,z) = Complex.exp (Complex.I * ((m * α : ℝ) : ℂ)) * cylWave Lz m k (α + θ,z) := by
  unfold cylWave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The average evaluated in cylindrical coordinates. -/
theorem modeAvg_cyl (Lz : ℝ) (φ : Space3 → ℂ) (m k : ℤ) (r α z : ℝ) :
    modeAvg Lz φ m k (cylPt r α z) =
      Complex.exp (Complex.I * ((m * α + axialWave Lz k * z : ℝ) : ℂ)) * fourierCoeffCyl Lz φ m k r := by
  let h : ℝ → ℂ := fun θ => ∫ w in Ioo (0 : ℝ) Lz, φ (cylPt r θ w) * cylWave Lz m k (θ,w)
  have hp : Function.Periodic h (2 * Real.pi) := by
    intro θ
    simp only [h,cyl_period,wave_period]
  have hT : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have he : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ w in Ioo (0 : ℝ) Lz,
      φ (probe (cylPt r α z) θ w) * cylWave Lz m k (θ,w) =
      Complex.exp (Complex.I * ((m * α : ℝ) : ℂ)) * ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ := by
    have h₁ (θ : ℝ) : ∫ w in Ioo (0 : ℝ) Lz, φ (probe (cylPt r α z) θ w) * cylWave Lz m k (θ,w) =
        Complex.exp (Complex.I * ((m * α : ℝ) : ℂ)) * h (α + θ) := by
      rw [← integral_const_mul]
      congr 1
      funext w
      rw [probe_cyl,wave_shift Lz m k α θ w]
      ring
    simp_rw [h₁]
    rw [integral_const_mul]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hT,
      ← intervalIntegral.integral_of_le hT,intervalIntegral.integral_comp_add_left (fun θ => h θ) α,add_zero]
    have := hp.intervalIntegral_add_eq α 0
    rwa [zero_add] at this
  unfold modeAvg
  rw [he,coeff_raw,show rawCoeff Lz φ m k r = ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ from rfl,
    show ((m * α + axialWave Lz k * z : ℝ) : ℂ) = ((m * α : ℝ) : ℂ) + ((axialWave Lz k * z : ℝ) : ℂ) by push_cast; ring,
    mul_add,Complex.exp_add,show (cylPt r α z) 2 = z from rfl]
  simp only [Complex.real_smul]
  ring

lemma cyl_surjective (x : Space3) : ∃ α : ℝ, x = cylPt (rad3 x) α (x 2) := by
  let w : ℂ := ⟨x 0,x 1⟩
  have hn : ‖w‖ = rad3 x := by
    rw [Complex.norm_def,Complex.normSq_apply]
    unfold rad3 radSq3
    congr 1
    simp only [w]
    ring
  refine ⟨Complex.arg w,?_⟩
  ext i
  fin_cases i
  · change x 0 = rad3 x * Real.cos (Complex.arg w)
    rw [← hn,Complex.norm_mul_cos_arg]
  · change x 1 = rad3 x * Real.sin (Complex.arg w)
    rw [← hn,Complex.norm_mul_sin_arg]
  · rfl

lemma modeAvg_periodic {Lz : ℝ} (hL : 0 < Lz) (φ : Space3 → ℂ) (m k : ℤ) : IsAxialPeriodic Lz (modeAvg Lz φ m k) := by
  intro x
  have hp (θ z : ℝ) : probe (shiftZ Lz x) θ z = probe x θ z := rfl
  unfold modeAvg
  simp_rw [hp]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k,?_⟩
  change Complex.I * ((axialWave Lz k * (x 2 + Lz) : ℝ) : ℂ) = _
  unfold axialWave
  have h : (Lz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  field_simp

lemma coord_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space3 => x i) :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff

lemma real_cast_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf

lemma probe_smooth : ContDiff ℝ ∞ (fun p : (Space3 × ℝ) × ℝ => probe p.1.1 p.1.2 p.2) := by
  have he : (fun p : (Space3 × ℝ) × ℝ => probe p.1.1 p.1.2 p.2) = fun p =>
      (Real.cos p.1.2 * p.1.1 0 - Real.sin p.1.2 * p.1.1 1) • basis3 0 +
      (Real.sin p.1.2 * p.1.1 0 + Real.cos p.1.2 * p.1.1 1) • basis3 1 + p.2 • basis3 2 := by
    funext p
    ext i
    fin_cases i <;> simp [probe,mkSpace3,basis3]
  rw [he]
  have h₀ : ContDiff ℝ ∞ (fun p : (Space3 × ℝ) × ℝ => p.1.1 0) := (coord_smooth 0).comp (by fun_prop)
  have h₁ : ContDiff ℝ ∞ (fun p : (Space3 × ℝ) × ℝ => p.1.1 1) := (coord_smooth 1).comp (by fun_prop)
  have hc : ContDiff ℝ ∞ (fun p : (Space3 × ℝ) × ℝ => Real.cos p.1.2) := by fun_prop
  have hs : ContDiff ℝ ∞ (fun p : (Space3 × ℝ) × ℝ => Real.sin p.1.2) := by fun_prop
  have hz : ContDiff ℝ ∞ (fun p : (Space3 × ℝ) × ℝ => p.2) := by fun_prop
  exact ((((hc.mul h₀).sub (hs.mul h₁)).smul contDiff_const).add
    (((hs.mul h₀).add (hc.mul h₁)).smul contDiff_const)).add (hz.smul contDiff_const)

lemma cylWave_smooth (Lz : ℝ) (m k : ℤ) : ContDiff ℝ ∞ (cylWave Lz m k) := by
  have hr : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (m * q.1 + axialWave Lz k * q.2 : ℝ)) := by fun_prop
  exact (contDiff_const.mul (real_cast_smooth hr)).cexp

def axialPhase (Lz : ℝ) (k : ℤ) (x : Space3) : ℂ :=
  Complex.exp (Complex.I * ((axialWave Lz k * x 2 : ℝ) : ℂ))

lemma axial_phase_smooth (Lz : ℝ) (k : ℤ) : ContDiff ℝ ∞ (axialPhase Lz k) := by
  have hr : ContDiff ℝ ∞ (fun x : Space3 => (axialWave Lz k * x 2 : ℝ)) := contDiff_const.mul (coord_smooth 2)
  exact (contDiff_const.mul (real_cast_smooth hr)).cexp

lemma kernel_smooth {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (Lz : ℝ) (m k : ℤ) :
    ContDiff ℝ ∞ (fun p : (Space3 × ℝ) × ℝ => φ (probe p.1.1 p.1.2 p.2) * cylWave Lz m k (p.1.2,p.2)) :=
  (hφ.comp probe_smooth).mul ((cylWave_smooth Lz m k).comp (by fun_prop))

lemma smooth_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (L : ℝ) : ContDiff ℝ ∞ (fun x => ∫ z in Ioo 0 L, f (x,z)) := by
  rw [← contDiffOn_univ]
  exact smooth_axial_integral isOpen_univ L hf.contDiffOn

theorem modeAvg_smooth {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (Lz : ℝ) (m k : ℤ) :
    ContDiff ℝ ∞ (modeAvg Lz φ m k) := by
  have h := smooth_integral (smooth_integral (kernel_smooth hφ Lz m k) Lz) (2 * Real.pi)
  exact (axial_phase_smooth Lz k).mul (contDiff_const (c := ((2 * Real.pi * Lz)⁻¹ : ℝ)) |>.smul h)

theorem modeAvg_test {Lz : ℝ} (hL : 0 < Lz) {φ : Space3 → ℂ} (hφ : IsSmoothPeriodicPipeTest Lz φ) (m k : ℤ) :
    IsSmoothPeriodicPipeTest Lz (modeAvg Lz φ m k) := by
  obtain ⟨⟨hc,hp⟩,r,hr,hw⟩ := hφ
  refine ⟨⟨modeAvg_smooth hc Lz m k,modeAvg_periodic hL φ m k⟩,r,hr,fun x hx => ?_⟩
  have h (θ z : ℝ) : φ (probe x θ z) = 0 := by
    apply hw
    rwa [rad3,probe_rad]
  simp [modeAvg,h]

/-- Differentiate a smooth integrand in its spatial variable. -/
lemma partial_integral {f : Space3 × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (L : ℝ) (i : Fin 3) (x : Space3) :
    partial3 i (fun y => ∫ z in Ioo 0 L, f (y,z)) x = ∫ z in Ioo 0 L, partial3 i (fun y => f (y,z)) x := by
  let df : Space3 → ℝ → Space3 →L[ℝ] ℂ := fun y z => (fderiv ℝ f (y,z)).comp (ContinuousLinearMap.inl ℝ Space3 ℝ)
  have hd (y : Space3) (z : ℝ) : HasFDerivAt (fun t => f (t,z)) (df y z) y :=
    ((hf.differentiable (by simp)) (y,z)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y z)
  have hc : Continuous (fun p : Space3 × ℝ => df p.1 p.2) :=
    (hf.continuous_fderiv (by simp)).clm_comp continuous_const
  have h := integrate_slice_derivative isOpen_univ L (mem_univ x) (f := fun y z => f (y,z)) (df := df)
    (fun y _ => hf.continuous.comp (by fun_prop)) hc.continuousOn (fun y _ z => hd y z)
  have hi : IntegrableOn (fun z => df x z) (Ioo 0 L) :=
    ((hc.comp (by fun_prop : Continuous fun z : ℝ => (x,z))).integrableOn_Icc (a := 0) (b := L)).mono_set Ioo_subset_Icc_self
  unfold partial3
  rw [h.fderiv,ContinuousLinearMap.integral_apply hi]
  congr 1
  funext z
  rw [(hd x z).fderiv]

/-- The two circular directions and the axis form a unitary basis. -/
def circ (a i : Fin 3) : ℂ :=
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  (!![c, c * Complex.I, 0; c, -(c * Complex.I), 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ) a i

/-- The change of angular frequency caused by a circular component. -/
def spin (a : Fin 3) : ℤ := ![1,-1,0] a

def probeLinear (θ : ℝ) : Space3 →L[ℝ] Space3 :=
  (Real.cos θ • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) -
    Real.sin θ • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ)).smulRight (basis3 0) +
  (Real.sin θ • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) +
    Real.cos θ • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ)).smulRight (basis3 1)

lemma probe_linear (θ z : ℝ) (x : Space3) : probe x θ z = probeLinear θ x + z • basis3 2 := by
  ext j
  fin_cases j <;> simp [probe,mkSpace3,basis3,probeLinear]

lemma probe_basis (θ : ℝ) (j : Fin 3) : probeLinear θ (basis3 j) =
    ![Real.cos θ • basis3 0 + Real.sin θ • basis3 1,-Real.sin θ • basis3 0 + Real.cos θ • basis3 1,0] j := by
  ext l
  fin_cases j <;> fin_cases l <;> simp [probeLinear,basis3]

lemma probe_deriv (θ z : ℝ) (x : Space3) : HasFDerivAt (fun y => probe y θ z) (probeLinear θ) x := by
  have he : (fun y => probe y θ z) = fun y => probeLinear θ y + z • basis3 2 := funext (probe_linear θ z)
  rw [he]
  exact (probeLinear θ).hasFDerivAt.add_const _

lemma probe_comp_deriv {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (θ z : ℝ) (x : Space3) :
    HasFDerivAt (fun y => φ (probe y θ z)) ((fderiv ℝ φ (probe x θ z)).comp (probeLinear θ)) x :=
  ((hφ.differentiable (by simp)) (probe x θ z)).hasFDerivAt.comp x (probe_deriv θ z x)

lemma probe_partial {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (θ z : ℝ) (x : Space3) (i : Fin 3) :
    partial3 i (fun y => φ (probe y θ z)) x =
      ![(Real.cos θ : ℂ) * partial3 0 φ (probe x θ z) + (Real.sin θ : ℂ) * partial3 1 φ (probe x θ z),
        -(Real.sin θ : ℂ) * partial3 0 φ (probe x θ z) + (Real.cos θ : ℂ) * partial3 1 φ (probe x θ z), 0] i := by
  unfold partial3
  rw [(probe_comp_deriv hφ θ z x).fderiv,ContinuousLinearMap.comp_apply,probe_basis]
  fin_cases i <;> simp

/-- Average a kernel depending on the point and both symmetry variables. -/
def torusAvg (Lz : ℝ) (K : ℝ → ℝ → ℂ) : ℂ :=
  ((2 * Real.pi * Lz)⁻¹ : ℝ) • ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ z in Ioo (0 : ℝ) Lz, K θ z

lemma modeAvg_split (Lz : ℝ) (φ : Space3 → ℂ) (m k : ℤ) (x : Space3) :
    modeAvg Lz φ m k x = axialPhase Lz k x * torusAvg Lz (fun θ z => φ (probe x θ z) * cylWave Lz m k (θ,z)) := rfl

lemma product_partial {E H : Space3 → ℂ} {x : Space3} {i : Fin 3} (hE : DifferentiableAt ℝ E x)
    (hH : DifferentiableAt ℝ H x) :
    partial3 i (fun y => E y * H y) x = E x * partial3 i H x + H x * partial3 i E x := by
  unfold partial3
  rw [show fderiv ℝ (fun y => E y * H y) x = _ from (hE.hasFDerivAt.mul hH.hasFDerivAt).fderiv]
  simp

lemma phase_partial (Lz : ℝ) (k : ℤ) (x : Space3) (i : Fin 3) :
    partial3 i (axialPhase Lz k) x = if i = 2 then Complex.I * (axialWave Lz k : ℂ) * axialPhase Lz k x else 0 := by
  have hr : HasFDerivAt (fun y : Space3 => (axialWave Lz k * y 2 : ℝ))
      (axialWave Lz k • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ)) x :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).hasFDerivAt.const_mul (axialWave Lz k)
  have hc := (((Complex.ofRealCLM.hasFDerivAt (x := (axialWave Lz k * x 2 : ℝ))).comp x hr).const_mul Complex.I).cexp
  unfold partial3
  rw [show fderiv ℝ (axialPhase Lz k) x = _ from hc.fderiv]
  fin_cases i <;> simp [basis3,axialPhase]
  ring

lemma torusAvg_smooth {K : Space3 → ℝ → ℝ → ℂ} (Lz : ℝ)
    (hK : ContDiff ℝ ∞ (fun p : (Space3 × ℝ) × ℝ => K p.1.1 p.1.2 p.2)) :
    ContDiff ℝ ∞ (fun x => torusAvg Lz (K x)) :=
  contDiff_const (c := ((2 * Real.pi * Lz)⁻¹ : ℝ)) |>.smul (smooth_integral (smooth_integral hK Lz) (2 * Real.pi))

lemma scalar_partial {G : Space3 → ℂ} {x : Space3} (hG : DifferentiableAt ℝ G x) (c : ℝ) (i : Fin 3) :
    partial3 i (fun y => c • G y) x = c • partial3 i G x := by
  unfold partial3
  rw [show fderiv ℝ (fun y => c • G y) x = _ from (hG.hasFDerivAt.const_smul c).fderiv]
  rfl

lemma torusAvg_partial {K : Space3 → ℝ → ℝ → ℂ} (Lz : ℝ)
    (hK : ContDiff ℝ ∞ (fun p : (Space3 × ℝ) × ℝ => K p.1.1 p.1.2 p.2)) (i : Fin 3) (x : Space3) :
    partial3 i (fun y => torusAvg Lz (K y)) x = torusAvg Lz (fun θ z => partial3 i (fun y => K y θ z) x) := by
  have hG := smooth_integral hK Lz
  have hs := smooth_integral hG (2 * Real.pi)
  unfold torusAvg
  rw [scalar_partial (hs.differentiable (by simp) x),partial_integral hG]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  exact partial_integral (f := fun p : Space3 × ℝ => K p.1 θ p.2)
    (hK.comp (by fun_prop : ContDiff ℝ ∞ fun p : Space3 × ℝ => ((p.1,θ),p.2))) Lz i x

/-- Differentiate the classical average in a horizontal direction. -/
theorem modeAvg_partial {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (Lz : ℝ) (m k : ℤ) (x : Space3) (i : Fin 3)
    (hi : i ≠ 2) :
    partial3 i (modeAvg Lz φ m k) x = axialPhase Lz k x *
      torusAvg Lz (fun θ z => partial3 i (fun y => φ (probe y θ z)) x * cylWave Lz m k (θ,z)) := by
  have hK := kernel_smooth hφ Lz m k
  have hs := torusAvg_smooth (K := fun y θ z => φ (probe y θ z) * cylWave Lz m k (θ,z)) Lz hK
  have he : modeAvg Lz φ m k = fun y => axialPhase Lz k y *
      torusAvg Lz (fun θ z => φ (probe y θ z) * cylWave Lz m k (θ,z)) := rfl
  rw [he,product_partial ((axial_phase_smooth Lz k).differentiable (by simp) x) (hs.differentiable (by simp) x),
    phase_partial,ite_eq_right hi,mul_zero,add_zero,
    torusAvg_partial (K := fun y θ z => φ (probe y θ z) * cylWave Lz m k (θ,z)) Lz hK]
  congr 2
  funext θ z
  have hd := (probe_comp_deriv hφ θ z x).differentiableAt.hasFDerivAt
  unfold partial3
  rw [show fderiv ℝ (fun y => φ (probe y θ z) * cylWave Lz m k (θ,z)) x = _ from (hd.mul_const _).fderiv]
  simp [mul_comm]

/-- The average depends on the axial coordinate only through its phase. -/
theorem modeAvg_axial {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (Lz : ℝ) (m k : ℤ) (x : Space3) :
    partial3 2 (modeAvg Lz φ m k) x = Complex.I * (axialWave Lz k : ℂ) * modeAvg Lz φ m k x := by
  have hK := kernel_smooth hφ Lz m k
  have hs := torusAvg_smooth (K := fun y θ z => φ (probe y θ z) * cylWave Lz m k (θ,z)) Lz hK
  have he : modeAvg Lz φ m k = fun y => axialPhase Lz k y *
      torusAvg Lz (fun θ z => φ (probe y θ z) * cylWave Lz m k (θ,z)) := rfl
  rw [he,product_partial ((axial_phase_smooth Lz k).differentiable (by simp) x) (hs.differentiable (by simp) x),
    phase_partial,ite_eq_left rfl,torusAvg_partial (K := fun y θ z => φ (probe y θ z) * cylWave Lz m k (θ,z)) Lz hK]
  have hz (θ z : ℝ) : partial3 2 (fun y => φ (probe y θ z) * cylWave Lz m k (θ,z)) x = 0 := by
    have hd := (probe_comp_deriv hφ θ z x).differentiableAt.hasFDerivAt
    have hp := probe_partial hφ θ z x 2
    unfold partial3 at hp ⊢
    rw [show fderiv ℝ (fun y => φ (probe y θ z) * cylWave Lz m k (θ,z)) x = _ from (hd.mul_const _).fderiv]
    simp [hp]
  simp only [hz]
  simp [torusAvg]
  ring

lemma torusAvg_combine {K J : ℝ → ℝ → ℂ} (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hJ : Continuous (fun p : ℝ × ℝ => J p.1 p.2)) (Lz : ℝ) (a b : ℂ) :
    torusAvg Lz (fun θ z => a * K θ z + b * J θ z) = a * torusAvg Lz K + b * torusAvg Lz J := by
  have hin {f : ℝ → ℝ → ℂ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (θ : ℝ) :
      IntegrableOn (f θ) (Ioo 0 Lz) :=
    ((hf.comp (by fun_prop : Continuous fun z : ℝ => (θ,z))).integrableOn_Icc (a := 0) (b := Lz)).mono_set
      Ioo_subset_Icc_self
  have hout {f : ℝ → ℝ → ℂ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
      IntegrableOn (fun θ => ∫ z in Ioo (0 : ℝ) Lz, f θ z) (Ioo 0 (2 * Real.pi)) := by
    have hc : Continuous (fun θ => ∫ z in Ioo (0 : ℝ) Lz, f θ z) := by
      simp_rw [← integral_Icc_eq_integral_Ioo]
      exact continuous_parametric_integral_of_continuous hf isCompact_Icc
    exact (hc.integrableOn_Icc (a := 0) (b := 2 * Real.pi)).mono_set Ioo_subset_Icc_self
  unfold torusAvg
  have h₁ (θ : ℝ) : ∫ z in Ioo (0 : ℝ) Lz, (a * K θ z + b * J θ z) =
      a * (∫ z in Ioo (0 : ℝ) Lz, K θ z) + b * (∫ z in Ioo (0 : ℝ) Lz, J θ z) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add ((hin hK θ).const_mul a) ((hin hJ θ).const_mul b)]
  simp_rw [h₁]
  rw [integral_add ((hout hK).const_mul a) ((hout hJ).const_mul b),integral_const_mul,integral_const_mul]
  simp only [Complex.real_smul]
  ring

lemma kernel_continuous {f : Space3 → ℂ} (hf : Continuous f) (Lz : ℝ) (m k : ℤ) (x : Space3) :
    Continuous (fun p : ℝ × ℝ => f (probe x p.1 p.2) * cylWave Lz m k (p.1,p.2)) := by
  have hq : Continuous (fun p : ℝ × ℝ => probe x p.1 p.2) :=
    probe_smooth.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((x,p.1),p.2))
  exact (hf.comp hq).mul (cylWave_continuous Lz m k)

end PipePoiseuille
