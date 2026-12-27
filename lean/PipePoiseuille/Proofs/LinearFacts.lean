-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Linear
public import PipePoiseuille.Proofs.ModeBounds
public import PipePoiseuille.Proofs.ModeDensity
public import PipePoiseuille.Proofs.SmoothModes

/-!
# Modal data derived from the background facts of the linear problem

Parseval, the modal energy test, the restriction of the Stokes spectral
expansion to one frequency and convergence of the modal norms are proved
here. They are used in the same form by the proof of Theorem 1.1.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- Projection, Stokes spectral data and order-zero multiplication.
These background properties do not refer to a choice of parametrix. -/
structure ModalStokes (Lz K : ℝ) : Prop where
  project : ∀ ν s g u, 0 < ν → InHPipeC Lz g → IsResolventSol Lz ν s g u →
    ∀ (n k : ℤ), k ≠ 0 → ∃ f v, SingleMode Lz n k f ∧ InHPipeC Lz f ∧ IsResolventSol Lz ν s f v ∧
      modeNormL2 Lz f n k = modeNormL2 Lz g n k ∧
      ∀ m ∈ ({modeHatR, modeHatTheta, modeHatZ} : Set _), radL2Norm (m Lz u n k) = radL2Norm (m Lz v n k)
  triangle : ∀ v w, InHPipeC Lz v → InHPipeC Lz w → ∀ (n k : ℤ),
    ∀ m ∈ ({modeHatR, modeHatTheta, modeHatZ} : Set _),
      radL2Norm (m Lz v n k) ≤ radL2Norm (m Lz w n k) + radL2Norm (m Lz (v - w) n k)
  resolvent : ∀ (ν : ℝ) (s : ℂ) (g : Space3 → Space3C) (n k : ℤ), k ≠ 0 → 0 < ν → 1 ≤ s.re →
    InHPipeC Lz g → SingleMode Lz n k g → ∃ w, ShiftedStokes Lz ν s g w ∧ SingleMode Lz n k w ∧
      StokesExpansion s ν K (modeNormL2 Lz g n k) (modeNormL2 Lz w n k)
        (modeNormH1 Lz w n k) (modeNormH2 Lz w n k)
  axial : ∀ n k w, SingleMode Lz n k w → InDomainLnu Lz w →
    ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz 2 w x = (Complex.I * (axialWave Lz k : ℂ)) • w x
  multiply : ∀ n k w, k ≠ 0 → SingleMode Lz n k w → InDomainLnu Lz w → ∀ a b c,
    let f := pipeMultiplier a b c w
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) ∧ InH2Pipe Lz f ∧
    modeNormH1 Lz f n k ≤ K * (‖a‖ + ‖b‖ + 2 * ‖c‖) * modeNormH1 Lz w n k ∧
    modeNormH2 Lz f n k ≤ K * (‖a‖ + ‖b‖ + 2 * ‖c‖) * modeNormH2 Lz w n k

variable {Lz : ℝ} {hLz : 0 < Lz}

theorem LinearInputs.hC_pde (h : LinearInputs Lz hLz) : 1 ≤ h.C_pde := by
  linarith only [h.constant_large]

/-- A larger comparison constant is admissible in the spectral expansion. -/
lemma StokesExpansion.mono {s : ℂ} {ν K K' G U H₁ H₂ : ℝ} (h : StokesExpansion s ν K G U H₁ H₂) (hK : 0 ≤ K) (hKK : K ≤ K') :
    StokesExpansion s ν K' G U H₁ H₂ := by
  obtain ⟨d,g,v,A,B,hv,hg,hu,ha,hb,h₁,h₂⟩ := h
  have hA : 0 ≤ A := ha.nonneg fun i => mul_nonneg (hv i).1.le (sq_nonneg _)
  have hB : 0 ≤ B := hb.nonneg fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs : K ^ 2 ≤ K' ^ 2 := pow_le_pow_left₀ hK hKK 2
  exact ⟨d,g,v,A,B,hv,hg,hu,ha,hb,h₁.trans (mul_le_mul_of_nonneg_right hs hA),h₂.trans (mul_le_mul_of_nonneg_right hs hB)⟩

theorem LinearInputs.modal_stokes (h : LinearInputs Lz hLz) : ∃ K : ℝ, 0 ≤ K ∧ 4 * K ^ 2 ≤ h.C_pde ∧ ModalStokes Lz K := by
  obtain ⟨K,hK,hc,hs⟩ := h.stokes_spectrum
  have hm : (0 : ℝ) ≤ max K 40 := hK.trans (le_max_left _ _)
  refine ⟨max K 40,hm,?_,?_⟩
  · rcases le_total K 40 with h₁ | h₁
    · rw [max_eq_right h₁]
      linarith only [h.constant_large]
    · rwa [max_eq_left h₁]
  refine ⟨fun ν s g u _ hg hu n k hk => mode_project hLz hg hu n k hk,fun v w hv hw => mode_triangle hLz hv.1.1 hw.1.1,
    fun ν s g n k hk hν hs₁ hg hm₁ => ?_,fun n k w hw hd => mode_axial hLz hw hd.1.1,fun n k w hk hw hd a b c => ?_⟩
  · refine mode_spectrum hLz (fun g₁ hg₁ => ?_) hν hs₁ hg hk hm₁
    obtain ⟨w,hw,he⟩ := hs ν s g₁ hν hs₁ hg₁
    exact ⟨w,hw,he.mono hK (le_max_left _ _)⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := mode_multiply hLz hd.1 hk hw a b c
    have hf : 40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) ≤ max K 40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact ⟨h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)),
      h₄.trans (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _))⟩

/-- Smooth approximation with convergence of the three modal norms at each frequency. -/
theorem LinearInputs.smooth_modal (h : LinearInputs Lz hLz) : ∀ f : Space3 → Space3C, MemLp f 2 (pipeMeasure Lz) →
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) → ∃ F : ℕ → Space3 → Space3C,
    (∀ j, IsSmoothPeriodicPipe Lz (F j) ∧ InH2Pipe Lz (F j) ∧
      ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (F j) x = 0) ∧
    Tendsto (fun j => normL2Pipe Lz (F j - f)) atTop (𝓝 0) ∧ ∀ n k,
      Tendsto (fun j => modeNormL2 Lz (F j) n k) atTop (𝓝 (modeNormL2 Lz f n k)) ∧
      (InH1Pipe Lz f → Tendsto (fun j => modeNormH1 Lz (F j) n k) atTop (𝓝 (modeNormH1 Lz f n k))) ∧
      (InH2Pipe Lz f → Tendsto (fun j => modeNormH2 Lz (F j) n k) atTop (𝓝 (modeNormH2 Lz f n k))) := by
  intro f hf hm
  obtain ⟨F,hF,h₀,h₁,h₂⟩ := h.smooth_dense f hf hm
  have hH (j) := (hF j).1.h2 hLz
  refine ⟨F,fun j => ⟨(hF j).1,hH j,(hF j).2⟩,h₀,fun n k => ?_⟩
  obtain ⟨c₀,c₁,c₂⟩ := modal_tendsto hLz hf hH n k
  exact ⟨c₀ h₀,fun hh => c₁ hh (h₁ hh),fun hh => c₂ hh (h₂ hh)⟩

/-- Component equations and force derivatives for smooth forcing. -/
theorem LinearInputs.smooth_modes (h : LinearInputs Lz hLz) : ∀ (ν : ℝ) (s : ℂ) (f u : Space3 → Space3C),
      0 < ν → IsResolventSol Lz ν s f u → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      ∀ (n k : ℤ), k ≠ 0 →
        let l := axialWave Lz k
        (n ≠ 0 → IsSmoothPeriodicPipe Lz f → ∃ (W W1 U F1 F2 F2_lap d_r_rf F2_div : ℝ → ℂ),
            (RadialL2 F1 ∧ RadialL2 F2 ∧ IsRadialStrongZero W ∧ IsRadialStrongZero W1 ∧ IsRadialStrongZero U ∧
             IsRadialBoundedCont (fun r => W r / (r : ℂ)) ∧ IsRadialBoundedCont (deltaHat n l W) ∧
             IsRadialBoundedCont (modeHatR Lz u n k) ∧ IsRadialBoundedCont (modeHatZ Lz u n k) ∧
             IsRadialBoundedCont (modeHatTheta Lz u n k) ∧ IsRadialBoundedCont F2_lap ∧
             IsRadialBoundedCont d_r_rf ∧ IsRadialBoundedCont F2_div) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, F2 r = F2_lap r - (delta1Coeff n l r : ℂ) * d_r_rf r - F2_div r) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, modeHatR Lz u n k r = W r / (r : ℂ) ∧
               deltaHat n l W r = W1 r + (delta1Coeff n l r : ℂ) * deriv W r ∧
               2 * Complex.I * (l : ℂ) * modeHatZ Lz u n k r = U r - deltaHat n l W r ∧
               Complex.I * (n : ℂ) * modeHatTheta Lz u n k r = -deriv W r - Complex.I * (l : ℂ) * (r : ℂ) * modeHatZ Lz u n k r) ∧
            ∃ P D J : ℝ → ℂ, ModalMomentum n l ν s W U (modeHatTheta Lz u n k) (modeHatZ Lz u n k)
              (radialMoment (modeHatR Lz f n k)) (modeHatTheta Lz f n k) (modeHatZ Lz f n k) P D J ∧
              LocalForcing n l (radialMoment (modeHatR Lz f n k)) (modeHatZ Lz f n k) D F1 F2_lap d_r_rf F2_div ∧
              ModeDerivatives n l h.C_pde (modeNormH2 Lz f n k)
                (modeHatR Lz f n k) (modeHatTheta Lz f n k) (modeHatZ Lz f n k) D) ∧
        (n = 0 → IsSmoothPeriodicPipe Lz f → ∃ (G_th Om1 : ℝ → ℂ),
            RadialL2 (modeHatTheta Lz f 0 k) ∧ RadialL2 G_th ∧ IsRadialStrongZero (modeHatTheta Lz u 0 k) ∧
            IsRadialStrongZero (modeHatR Lz u 0 k) ∧ IsRadialStrongZero Om1 ∧
            IsRadialBoundedCont (fun r => modeHatR Lz u 0 k r / (r : ℂ)) ∧ IsRadialBoundedCont (modeHatZ Lz u 0 k) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, s * modeHatTheta Lz u 0 k r - (ν : ℂ) * deltaAxi l (modeHatTheta Lz u 0 k) r +
              Complex.I * (l : ℂ) * profileTimes (modeHatTheta Lz u 0 k) r = modeHatTheta Lz f 0 k r) ∧
            AxisMomentum l ν s (modeHatR Lz u 0 k) (modeHatZ Lz u 0 k) Om1 (modeHatR Lz f 0 k) (modeHatZ Lz f 0 k) G_th ∧
            AxiDerivatives l h.C_pde (modeNormH1 Lz f 0 k) (modeNormH2 Lz f 0 k)
              (modeHatR Lz f 0 k) (modeHatZ Lz f 0 k)) := by
  intro ν s f u hν hs _ n k _ l
  have hC := h.constant_large
  refine ⟨fun hn hf => ?_,fun hn hf => ?_⟩
  · obtain ⟨U,P,hU,hP,hu,he⟩ := h.smooth_extension ν s f u hν hs hf
    exact nonaxis_modes hLz (by linarith only [hC]) hf hU.1 hu hn (mode_system hLz hs hf hU hP hu he n k)
  · subst hn
    obtain ⟨U,P,hU,hP,hu,he⟩ := h.smooth_extension ν s f u hν hs hf
    exact axis_modes hLz (by linarith only [hC]) hf hU.1 hu (mode_system hLz hs hf hU hP hu he 0 k)

/-- Parseval, the energy test and the differential equations for each frequency. -/
theorem LinearInputs.fourier_components (h : LinearInputs Lz hLz) :
    ∀ (ν : ℝ) (s : ℂ) (f u : Space3 → Space3C),
      0 < ν → IsResolventSol Lz ν s f u → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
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
        radL2Norm (modeHatTheta Lz u p.1 p.2) = 0 ∧ radL2Norm (modeHatZ Lz u p.1 p.2) = 0) ∧
      ∀ (n k : ℤ), k ≠ 0 →
        let l := axialWave Lz k
        PhysicalTest Lz ν s f u n k ∧
        (n ≠ 0 → IsSmoothPeriodicPipe Lz f → ∃ (W W1 U F1 F2 F2_lap d_r_rf F2_div : ℝ → ℂ),
            (RadialL2 F1 ∧ RadialL2 F2 ∧ IsRadialStrongZero W ∧ IsRadialStrongZero W1 ∧ IsRadialStrongZero U ∧
             IsRadialBoundedCont (fun r => W r / (r : ℂ)) ∧ IsRadialBoundedCont (deltaHat n l W) ∧
             IsRadialBoundedCont (modeHatR Lz u n k) ∧ IsRadialBoundedCont (modeHatZ Lz u n k) ∧
             IsRadialBoundedCont (modeHatTheta Lz u n k) ∧ IsRadialBoundedCont F2_lap ∧
             IsRadialBoundedCont d_r_rf ∧ IsRadialBoundedCont F2_div) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, F2 r = F2_lap r - (delta1Coeff n l r : ℂ) * d_r_rf r - F2_div r) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, modeHatR Lz u n k r = W r / (r : ℂ) ∧
               deltaHat n l W r = W1 r + (delta1Coeff n l r : ℂ) * deriv W r ∧
               2 * Complex.I * (l : ℂ) * modeHatZ Lz u n k r = U r - deltaHat n l W r ∧
               Complex.I * (n : ℂ) * modeHatTheta Lz u n k r = -deriv W r - Complex.I * (l : ℂ) * (r : ℂ) * modeHatZ Lz u n k r) ∧
            ∃ P D J : ℝ → ℂ, ModalMomentum n l ν s W U (modeHatTheta Lz u n k) (modeHatZ Lz u n k)
              (radialMoment (modeHatR Lz f n k)) (modeHatTheta Lz f n k) (modeHatZ Lz f n k) P D J ∧
              LocalForcing n l (radialMoment (modeHatR Lz f n k)) (modeHatZ Lz f n k) D F1 F2_lap d_r_rf F2_div ∧
              ModeDerivatives n l h.C_pde (modeNormH2 Lz f n k)
                (modeHatR Lz f n k) (modeHatTheta Lz f n k) (modeHatZ Lz f n k) D) ∧
        (n = 0 → IsSmoothPeriodicPipe Lz f → ∃ (G_th Om1 : ℝ → ℂ),
            RadialL2 (modeHatTheta Lz f 0 k) ∧ RadialL2 G_th ∧ IsRadialStrongZero (modeHatTheta Lz u 0 k) ∧
            IsRadialStrongZero (modeHatR Lz u 0 k) ∧ IsRadialStrongZero Om1 ∧
            IsRadialBoundedCont (fun r => modeHatR Lz u 0 k r / (r : ℂ)) ∧ IsRadialBoundedCont (modeHatZ Lz u 0 k) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, s * modeHatTheta Lz u 0 k r - (ν : ℂ) * deltaAxi l (modeHatTheta Lz u 0 k) r +
              Complex.I * (l : ℂ) * profileTimes (modeHatTheta Lz u 0 k) r = modeHatTheta Lz f 0 k r) ∧
            AxisMomentum l ν s (modeHatR Lz u 0 k) (modeHatZ Lz u 0 k) Om1 (modeHatR Lz f 0 k) (modeHatZ Lz f 0 k) G_th ∧
            AxiDerivatives l h.C_pde (modeNormH1 Lz f 0 k) (modeNormH2 Lz f 0 k)
              (modeHatR Lz f 0 k) (modeHatZ Lz f 0 k)) := by
  intro ν s f u hν hs hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := parseval_data hLz (hs.force_mem hLz) hm hs.1.1.1 hs.2.1.2
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,
    fun n k hk => ⟨physical_mode hLz hs n hk,h.smooth_modes ν s f u hν hs hm n k hk⟩⟩

end PipePoiseuille
