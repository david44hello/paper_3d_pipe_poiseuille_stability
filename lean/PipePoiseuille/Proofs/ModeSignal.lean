-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeAxial
public import PipePoiseuille.Proofs.ForcedFourier
public import PipePoiseuille.Proofs.RestoreHeat
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Cylindrical coefficients of square-integrable signals

Each coefficient is a bounded map, so it commutes with the transform in time.
Parseval's identity in space and Plancherel's in time give the axial derivative
of a signal and the sum over modes of a product at two frequencies.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open scoped ENNReal

variable {Lz : ℝ}

abbrev RadialData := Lp ℂ 2 ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun r => ENNReal.ofReal r)

/-- A family of bounded maps which compute the cylindrical coefficients. -/
def ComputesModes (Lz : ℝ) (M : ℤ × ℤ → PipeScalar Lz →L[ℂ] RadialData) : Prop :=
  ∀ (p : ℤ × ℤ) (X : PipeScalar Lz) (φ : Space3 → ℂ), (∀ᵐ x ∂pipeMeasure Lz, X x = φ x) →
    ‖M p X‖ = radL2Norm (fourierCoeffCyl Lz φ p.1 p.2)

theorem mode_maps (hL : 0 < Lz) : ∃ M, ComputesModes Lz M := by
  have h (p : ℤ × ℤ) : ∃ A : PipeScalar Lz →L[ℂ] RadialData, ∀ (X : PipeScalar Lz) (φ : Space3 → ℂ),
      (∀ᵐ x ∂pipeMeasure Lz, X x = φ x) → ‖A X‖ = radL2Norm (fourierCoeffCyl Lz φ p.1 p.2) := by
    have hm (X : PipeScalar Lz) := coeff_finite hL (Lp.memLp X) p.1 p.2
    let T : PipeScalar Lz → RadialData := fun X => (hm X).toLp _
    have hT (X : PipeScalar Lz) : ∀ᵐ r ∂radialMeasure, T X r = fourierCoeffCyl Lz X p.1 p.2 r := (hm X).coeFn_toLp
    have hn (X : PipeScalar Lz) : ‖T X‖ = radL2Norm (fourierCoeffCyl Lz X p.1 p.2) := by
      rw [rad_norm (hm X).aestronglyMeasurable]
      exact Lp.norm_toLp _ _
    have hl (a b : ℂ) (X Y : PipeScalar Lz) : T (a • X + b • Y) = a • T X + b • T Y := by
      apply Lp.ext
      have he : ∀ᵐ x ∂pipeMeasure Lz, (a • X + b • Y) x = a * X x + b * Y x := by
        filter_upwards [Lp.coeFn_add (a • X) (b • Y),Lp.coeFn_smul a X,Lp.coeFn_smul b Y] with x h₁ h₂ h₃
        rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      filter_upwards [hT (a • X + b • Y),hT X,hT Y,coeff_congr he,coeff_linear (Lp.memLp X) (Lp.memLp Y) a b,
        Lp.coeFn_add (a • T X) (b • T Y),Lp.coeFn_smul a (T X),Lp.coeFn_smul b (T Y)] with r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      rw [h₁,h₄,h₅,h₆,Pi.add_apply,h₇,h₈,Pi.smul_apply,Pi.smul_apply,h₂,h₃,smul_eq_mul,smul_eq_mul]
    let A : PipeScalar Lz →ₗ[ℂ] RadialData :=
      { toFun := T
        map_add' := fun X Y => by simpa only [one_smul] using hl 1 1 X Y
        map_smul' := fun a X => by simpa only [zero_smul,add_zero,RingHom.id_apply] using hl a 0 X X }
    have hb (X : PipeScalar Lz) : ‖A X‖ ≤ Real.sqrt ((2 * Real.pi * Lz)⁻¹) * ‖X‖ := by
      change ‖T X‖ ≤ _
      obtain ⟨hs,he⟩ := scalar_sum hL (Lp.memLp X)
      have h₁ := hs.le_tsum p (fun _ _ => sq_nonneg _)
      have h₂ : ‖X‖ ^ 2 = 2 * Real.pi * Lz * ∑' q : ℤ × ℤ, radL2Norm (fourierCoeffCyl Lz X q.1 q.2) ^ 2 := by
        rw [← he,pipe_norm_ae (v := X) (f := X) (ae_of_all _ fun _ => rfl)]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity),h₂,hn,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
      exact h₁
    refine ⟨A.mkContinuous _ hb,fun X φ he => ?_⟩
    change ‖T X‖ = _
    rw [hn,rad_norm (hm X).aestronglyMeasurable,
      rad_norm ((hm X).aestronglyMeasurable.congr ((coeff_congr he).mono fun r hr => hr p.1 p.2)),
      eLpNorm_congr_ae ((coeff_congr he).mono fun r hr => hr p.1 p.2)]
  choose M hM using h
  exact ⟨M,hM⟩

variable {M : ℤ × ℤ → PipeScalar Lz →L[ℂ] RadialData}

lemma signal_square {E : Type} [NormedAddCommGroup E] (S : TimeL2 E) : ∫⁻ t, ‖S t‖ₑ ^ 2 = ‖S‖ₑ ^ 2 := by
  rw [← square_norm (Lp.aestronglyMeasurable S),Lp.enorm_def]

/-- Integrate the spatial Parseval identity in time. -/
theorem signal_parseval (hL : 0 < Lz) (hM : ComputesModes Lz M) (S : TimeL2 (PipeScalar Lz)) :
    HasSum (fun p => 2 * Real.pi * Lz * ‖(M p).compLp S‖ ^ 2) (‖S‖ ^ 2) := by
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  have he : ∀ᵐ t : ℝ, ‖S t‖ₑ ^ 2 = ∑' p, ENNReal.ofReal (2 * Real.pi * Lz) * ‖(M p).compLp S t‖ₑ ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun p => (M p).coeFn_compLp S] with t ht
    obtain ⟨hs,he⟩ := scalar_sum hL (Lp.memLp (S t))
    have hp (p : ℤ × ℤ) : ENNReal.ofReal (2 * Real.pi * Lz) * ‖(M p).compLp S t‖ₑ ^ 2 =
        ENNReal.ofReal (2 * Real.pi * Lz * radL2Norm (fourierCoeffCyl Lz (S t) p.1 p.2) ^ 2) := by
      rw [ht p,ENNReal.ofReal_mul hA.le,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),hM p (S t) (S t) (ae_of_all _ fun _ => rfl)]
    simp_rw [hp]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) (hs.mul_left _),tsum_mul_left,← he,← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _),pipe_norm_ae (v := S t) (f := S t) (ae_of_all _ fun _ => rfl)]
  have hsum : ‖S‖ₑ ^ 2 = ∑' p, ENNReal.ofReal (2 * Real.pi * Lz * ‖(M p).compLp S‖ ^ 2) := by
    rw [← signal_square,lintegral_congr_ae he,lintegral_tsum fun p => ((Lp.aestronglyMeasurable _).enorm.pow_const 2).const_mul _]
    congr 1
    funext p
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,signal_square,ENNReal.ofReal_mul hA.le,← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]
  have hf : ∑' p, ENNReal.ofReal (2 * Real.pi * Lz * ‖(M p).compLp S‖ ^ 2) ≠ ⊤ := by
    rw [← hsum]
    exact ENNReal.pow_ne_top enorm_ne_top
  have hs : Summable (fun p => 2 * Real.pi * Lz * ‖(M p).compLp S‖ ^ 2) := by
    refine (ENNReal.summable_toReal hf).congr fun p => ENNReal.toReal_ofReal (by positivity)
  rw [hs.hasSum_iff]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) hs,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)] at hsum
  exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (tsum_nonneg fun p => by positivity)).mp hsum).symm

lemma signal_bessel (hL : 0 < Lz) (hM : ComputesModes Lz M) (S : TimeL2 (PipeScalar Lz)) {Y : ℝ} (hY : ‖S‖ ≤ Y) :
    SpatialBessel Lz (fun p => (M p).compLp S) Y := by
  have h := signal_parseval hL hM S
  have hA : 2 * Real.pi * Lz ≠ 0 := by positivity
  refine ⟨(summable_mul_left_iff hA).mp h.summable,?_⟩
  rw [← tsum_mul_left,h.tsum_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hY 2

lemma weak_choice {u : Space3 → ℂ} (h : ∃ g, HasWeakDerivPipe Lz 2 u g) : HasWeakDerivPipe Lz 2 u (weakDerivPipe Lz 2 u) := by
  unfold weakDerivPipe
  rw [dite_eq_left h]
  exact Classical.choose_spec h

def axialNorm (Lz : ℝ) (S : TimeL2 (PipeScalar Lz)) (t : ℝ) : ℝ := normL2Pipe Lz (weakDerivPipe Lz 2 (S t))

/-- The time integral of the axial derivative is a sum over the coefficients. -/
lemma axial_energy (hL : 0 < Lz) (hM : ComputesModes Lz M) (S : TimeL2 (PipeScalar Lz))
    (h : ∀ᵐ t : ℝ, ∃ g, HasWeakDerivPipe Lz 2 (S t) g) :
    AEStronglyMeasurable (axialNorm Lz S) volume ∧
      ∫⁻ t, ‖axialNorm Lz S t‖ₑ ^ 2 =
        ∑' p : ℤ × ℤ, ENNReal.ofReal (2 * Real.pi * Lz * axialWave Lz p.2 ^ 2) * ‖(M p).compLp S‖ₑ ^ 2 := by
  let c : ℤ × ℤ → ℝ := fun p => 2 * Real.pi * Lz * axialWave Lz p.2 ^ 2
  have hc (p) : 0 ≤ c p := by unfold c; positivity
  have he : ∀ᵐ t : ℝ, ‖axialNorm Lz S t‖ₑ ^ 2 = ∑' p, ENNReal.ofReal (c p) * ‖(M p).compLp S t‖ₑ ^ 2 := by
    filter_upwards [h,ae_all_iff.mpr fun p => (M p).coeFn_compLp S] with t ht hm
    have hw := weak_choice ht
    have hs := modeAvg_hasSum hL hw.2.1
    have hp (p : ℤ × ℤ) : normL2Pipe Lz (modeAvg Lz (weakDerivPipe Lz 2 (S t)) p.1 p.2) ^ 2 =
        c p * ‖(M p).compLp S t‖ ^ 2 := by
      rw [norm_congr (axial_mode_eq hL hw p.1 p.2)]
      have hn : normL2Pipe Lz (fun x => Complex.I * (axialWave Lz p.2 : ℂ) * modeAvg Lz (S t) p.1 p.2 x) =
          |axialWave Lz p.2| * normL2Pipe Lz (modeAvg Lz (S t) p.1 p.2) := by
        unfold normL2Pipe normLpPipe
        rw [show (fun x => Complex.I * (axialWave Lz p.2 : ℂ) * modeAvg Lz (S t) p.1 p.2 x) =
          (Complex.I * (axialWave Lz p.2 : ℂ)) • modeAvg Lz (S t) p.1 p.2 from rfl,eLpNorm_const_smul,ENNReal.toReal_mul]
        congr 1
        simp
      rw [hn,mul_pow,sq_abs,modeAvg_norm_sq hL hw.1,hm p,hM p (S t) (S t) (ae_of_all _ fun _ => rfl)]
      unfold c
      ring
    simp_rw [hp] at hs
    have hi (p : ℤ × ℤ) : ENNReal.ofReal (c p) * ‖(M p).compLp S t‖ₑ ^ 2 = ENNReal.ofReal (c p * ‖(M p).compLp S t‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (hc p),← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [hi]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (hc p) (sq_nonneg _)) hs.summable,hs.tsum_eq,
      ← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
    rfl
  have hm (p : ℤ × ℤ) : AEMeasurable (fun t => ENNReal.ofReal (c p) * ‖(M p).compLp S t‖ₑ ^ 2) volume :=
    ((Lp.aestronglyMeasurable _).enorm.pow_const 2).const_mul _
  refine ⟨?_,?_⟩
  · have hr : AEMeasurable (fun t => Real.sqrt (∑' p, ENNReal.ofReal (c p) * ‖(M p).compLp S t‖ₑ ^ 2).toReal) volume :=
      (AEMeasurable.tsum hm).ennreal_toReal.sqrt
    refine (hr.congr ?_).aestronglyMeasurable
    filter_upwards [he] with t ht
    rw [← ht,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
    exact Real.norm_of_nonneg ENNReal.toReal_nonneg
  · rw [lintegral_congr_ae he,lintegral_tsum hm]
    congr 1
    funext p
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,signal_square]

/-- A bound of the axial derivative for almost every frequency gives the
same bound for the square integral in time. -/
theorem axial_transfer (hL : 0 < Lz) {S : TimeL2 (PipeScalar Lz)} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {G : TimeL2 E} {N : ℝ} (hN : 0 ≤ N) (ht : ∀ᵐ t : ℝ, ∃ g, HasWeakDerivPipe Lz 2 (S t) g)
    (hξ : ∀ᵐ ξ : ℝ, (∃ g, HasWeakDerivPipe Lz 2 ((𝓕 S) ξ) g) ∧ axialNorm Lz (𝓕 S) ξ ≤ N * ‖(𝓕 G) ξ‖) :
    eLpNorm (axialNorm Lz S) 2 volume ≤ ENNReal.ofReal (N * ‖G‖) := by
  obtain ⟨M,hM⟩ := mode_maps hL
  obtain ⟨hs,h₁⟩ := axial_energy hL hM S ht
  obtain ⟨_,h₂⟩ := axial_energy hL hM (𝓕 S) (hξ.mono fun _ h => h.1)
  have hp (p : ℤ × ℤ) : ‖(M p).compLp (𝓕 S)‖ₑ = ‖(M p).compLp S‖ₑ := by
    have he : (M p).compLp (𝓕 S) = 𝓕 ((M p).compLp S) := by
      apply Lp.ext
      filter_upwards [(M p).coeFn_compLp (𝓕 S),fourier_map_signal (M p) S] with ξ h₃ h₄
      rw [h₃,h₄]
    rw [he,← ofReal_norm,← ofReal_norm,Lp.norm_fourier_eq]
  simp_rw [hp] at h₂
  have hb : ∫⁻ ξ, ‖axialNorm Lz (𝓕 S) ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (N * ‖G‖) ^ 2 := by
    calc
      _ ≤ ∫⁻ ξ, ENNReal.ofReal N ^ 2 * ‖(𝓕 G) ξ‖ₑ ^ 2 := by
        apply lintegral_mono_ae
        filter_upwards [hξ] with ξ h
        rw [← mul_pow]
        gcongr
        rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hN]
        exact ENNReal.ofReal_le_ofReal ((Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le h.2)
      _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),signal_square,← mul_pow,← ofReal_norm,Lp.norm_fourier_eq,
          ENNReal.ofReal_mul hN]
  rw [h₂,← h₁,← square_norm hs] at hb
  exact (ENNReal.pow_le_pow_left_iff (by norm_num)).mp hb

lemma sum_lower {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ t, f i t ≤ ∫⁻ t, ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- The product estimate at two independent frequencies, with one weight for
each mode. No measurability of the weights is needed. -/
theorem weighted_bilinear {ι E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ E]
    [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F] (v w : ι → TimeSignal F) (f : TimeSignal E)
    (X : ι → ℝ → ℝ) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hX : ∀ i ξ, 0 ≤ X i ξ)
    (hs : ∀ᵐ ξ : ℝ, ∀ s : Finset ι, ∑ i ∈ s, X i ξ ^ 2 ≤ A * ‖(𝓕 f) ξ‖ ^ 2)
    (h : ∀ i, ∀ᵐ ξ : ℝ, ∀ᵐ η : ℝ, ‖(𝓕 (v i)) ξ‖ * ‖(𝓕 (w i)) η‖ ≤ C * X i ξ * X i η) :
    Summable (fun i => ∫ t : ℝ, ‖v i t‖ * ‖w i t‖) ∧ (∑' i, ∫ t : ℝ, ‖v i t‖ * ‖w i t‖) ≤ C * (A * ‖f‖ ^ 2) := by
  let Y : ι → ℝ≥0∞ := fun i => ∫⁻ ξ, ENNReal.ofReal (X i ξ ^ 2)
  have hY (s : Finset ι) : ∑ i ∈ s, Y i ≤ ENNReal.ofReal (A * ‖f‖ ^ 2) := by
    refine (sum_lower s _).trans ?_
    calc
      _ ≤ ∫⁻ ξ, ENNReal.ofReal A * ‖(𝓕 f) ξ‖ₑ ^ 2 := by
        apply lintegral_mono_ae
        filter_upwards [hs] with ξ hξ
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul hA]
        exact ENNReal.ofReal_le_ofReal (hξ s)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,signal_square,← ofReal_norm,Lp.norm_fourier_eq,
          ← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_mul hA]
  have hfin (i : ι) : Y i ≠ ⊤ := by
    have := hY {i}
    rw [Finset.sum_singleton] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  have hi (i : ι) : ∫ t : ℝ, ‖v i t‖ * ‖w i t‖ ≤ C * (Y i).toReal := by
    refine (time_cauchy_schwarz (v i) (w i)).trans ?_
    have key : ‖v i‖ₑ ^ 2 * ‖w i‖ₑ ^ 2 ≤ (ENNReal.ofReal C * Y i) ^ 2 := by
      have h₁ : ∀ᵐ ξ : ℝ, ‖(𝓕 (v i)) ξ‖ₑ ^ 2 * ‖w i‖ₑ ^ 2 ≤ (ENNReal.ofReal C ^ 2 * Y i) * ENNReal.ofReal (X i ξ ^ 2) := by
        filter_upwards [h i] with ξ hξ
        have e : ‖w i‖ₑ ^ 2 = ∫⁻ η, ‖(𝓕 (w i)) η‖ₑ ^ 2 := by
          rw [signal_square,← ofReal_norm,← ofReal_norm,Lp.norm_fourier_eq]
        rw [e,← lintegral_const_mul' _ _ (by finiteness)]
        calc
          _ ≤ ∫⁻ η, (ENNReal.ofReal C ^ 2 * ENNReal.ofReal (X i ξ ^ 2)) * ENNReal.ofReal (X i η ^ 2) := by
            apply lintegral_mono_ae
            filter_upwards [hξ] with η hη
            rw [← mul_pow,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _),
              ENNReal.ofReal_pow (hX i ξ),ENNReal.ofReal_pow (hX i η),← mul_pow,← mul_pow,
              ← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (mul_nonneg hC (hX i ξ))]
            gcongr
          _ = _ := by
            rw [lintegral_const_mul' _ _ (by finiteness)]
            ring
      calc
        _ = ∫⁻ ξ, ‖w i‖ₑ ^ 2 * ‖(𝓕 (v i)) ξ‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ (by finiteness),signal_square,← ofReal_norm (𝓕 (v i)),Lp.norm_fourier_eq,ofReal_norm,mul_comm]
        _ ≤ ∫⁻ ξ, (ENNReal.ofReal C ^ 2 * Y i) * ENNReal.ofReal (X i ξ ^ 2) :=
          lintegral_mono_ae (h₁.mono fun ξ hξ => (mul_comm _ _).trans_le hξ)
        _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by finiteness) (hfin i))]
          ring
    rw [← mul_pow] at key
    have hk := (ENNReal.pow_le_pow_left_iff (by norm_num)).mp key
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)) hk
    rwa [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,toReal_enorm,toReal_enorm] at hr
  have hp (s : Finset ι) : ∑ i ∈ s, ∫ t : ℝ, ‖v i t‖ * ‖w i t‖ ≤ C * (A * ‖f‖ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [← Finset.mul_sum,← ENNReal.toReal_sum fun i _ => hfin i]
    apply mul_le_mul_of_nonneg_left _ hC
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hY s)
  have h₀ (i : ι) : 0 ≤ ∫ t : ℝ, ‖v i t‖ * ‖w i t‖ := integral_nonneg fun _ => by positivity
  exact ⟨summable_of_sum_le h₀ hp,Real.tsum_le_of_sum_le h₀ hp⟩

end PipePoiseuille
