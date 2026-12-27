-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LinearFacts
public import PipePoiseuille.Proofs.RadialGreen
public import PipePoiseuille.Proofs.ForceDerivatives
public import PipePoiseuille.Proofs.ModalTesting

/-!
# Derivation of the mode data used by the resolvent proof

The inputs are Parseval, the component equations, regularity, kinematics
and bounds on individual derivatives of the smooth forcing. This file
assembles the Green identities, wall conditions, pressure equations,
forcing estimates, energy and meridional curl equation.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

theorem LinearInputs.fourier_parseval_and_mode_ode {Lz : ℝ} {hLz : 0 < Lz}
    (pde : LinearInputs Lz hLz) :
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
        let lam := s / (Complex.I * (l : ℂ)) + 1
        let u_m := modeNormL2 Lz u n k
        (∃ grad_m : ℝ, 0 ≤ grad_m ∧ modeKappa n l ^ 2 * u_m ^ 2 ≤ grad_m ^ 2 ∧
          s.re * u_m ^ 2 + ν * grad_m ^ 2 ≤
            2 * radL2Norm (modeHatR Lz u n k) * radL2Norm (modeHatZ Lz u n k) + modeNormL2 Lz f n k * u_m) ∧
        (n ≠ 0 → IsSmoothPeriodicPipe Lz f → ∃ (W W1 U F1 F2 F2_lap d_r_rf F2_div : ℝ → ℂ),
            (RadialL2 F1 ∧ RadialL2 F2 ∧ IsRadialStrongZero W ∧ IsRadialStrongZero W1 ∧ IsRadialStrongZero U ∧
             IsRadialBoundedCont (fun r => W r / (r : ℂ)) ∧ IsRadialBoundedCont (deltaHat n l W) ∧
             IsRadialBoundedCont (modeHatR Lz u n k) ∧ IsRadialBoundedCont (modeHatZ Lz u n k) ∧
             IsRadialBoundedCont (modeHatTheta Lz u n k) ∧ IsRadialBoundedCont F2_lap ∧
             IsRadialBoundedCont d_r_rf ∧ IsRadialBoundedCont F2_div) ∧
            (((InH2Pipe Lz f ∨ ∀ᵐ x ∂pipeMeasure Lz, f x = 0) →
              radL2Norm F1 ≤ pde.C_pde * modeNormH2 Lz f n k ∧
              radL2Norm F2_lap ≤ pde.C_pde * modeNormH2 Lz f n k ∧
              radL2Norm F2_div ≤ pde.C_pde * modeNormH2 Lz f n k ∧
              |l| * radL2Norm d_r_rf ≤ pde.C_pde * modeNormH2 Lz f n k) ∧
             ∀ r ∈ Set.Ioo (0 : ℝ) 1, F2 r = F2_lap r - (delta1Coeff n l r : ℂ) * d_r_rf r - F2_div r) ∧
            (-(radInner W1 W) = sesqA1 n l W W ∧
             ∀ r ∈ Set.Ioo (0 : ℝ) 1, modeHatR Lz u n k r = W r / (r : ℂ) ∧
               deltaHat n l W r = W1 r + (delta1Coeff n l r : ℂ) * deriv W r ∧
               2 * Complex.I * (l : ℂ) * modeHatZ Lz u n k r = U r - deltaHat n l W r ∧
               Complex.I * (n : ℂ) * modeHatTheta Lz u n k r = -deriv W r - Complex.I * (l : ℂ) * (r : ℂ) * modeHatZ Lz u n k r) ∧
            (W 1 = 0 ∧ deriv W 1 = 0 ∧ U 1 = W1 1 ∧
             PressureSystem n l ν s W W1 U F1 F2_lap d_r_rf F2_div)) ∧
        (n = 0 → IsSmoothPeriodicPipe Lz f → ∃ (f_th G_th Om1 : ℝ → ℂ),
            (RadialL2 f_th ∧ RadialL2 G_th ∧ IsRadialStrongZero (modeHatTheta Lz u 0 k) ∧ IsRadialStrongZero (modeHatR Lz u 0 k) ∧
             IsRadialStrongZero Om1 ∧
             IsRadialBoundedCont (fun r => modeHatR Lz u 0 k r / (r : ℂ))) ∧
            (modeHatTheta Lz u 0 k 1 = 0 ∧ radL2Norm f_th ≤ modeNormL2 Lz f 0 k ∧
             ∀ r ∈ Set.Ioo (0 : ℝ) 1, -(ν : ℂ) * deltaAxi l (modeHatTheta Lz u 0 k) r +
               Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * modeHatTheta Lz u 0 k r = f_th r) ∧
            (normV1 1 l (modeHatR Lz u 0 k) ^ 2 ≤ -(radInner Om1 (modeHatR Lz u 0 k)).re ∧
             radL2Norm (modeHatZ Lz u 0 k) ≤ |l|⁻¹ * normV1 1 l (modeHatR Lz u 0 k) ∧
             ((InH1Pipe Lz f ∨ ∀ᵐ x ∂pipeMeasure Lz, f x = 0) → radL2Norm G_th ≤ pde.C_pde * |l| * modeNormH1 Lz f 0 k) ∧
             ((InH2Pipe Lz f ∨ ∀ᵐ x ∂pipeMeasure Lz, f x = 0) → radL2Norm G_th ≤ pde.C_pde * modeNormH2 Lz f 0 k) ∧
             modeHatR Lz u 0 k 1 = 0 ∧ deriv (modeHatR Lz u 0 k) 1 = 0 ∧
             MeridionalODE l ν lam Om1 (modeHatR Lz u 0 k) G_th)) := by
  intro ν s f u hnus hsol hax
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h⟩ :=
    pde.fourier_components ν s f u hnus hsol hax
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,?_⟩
  intro n k hk l lam u_m
  have hl : l ≠ 0 := mul_ne_zero (div_ne_zero (by positivity) hLz.ne') (Int.cast_ne_zero.mpr hk)
  obtain ⟨hen,hnon,haxi⟩ := h n k hk
  have hw := physical_wall hsol n k
  obtain ⟨test,hg,hw',hf',hr',hz',_⟩ := hen
  have hg' : 0 ≤ test.G := by
    rw [hg]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have et : ModalTesting Lz ν l s n (modeNormL2 Lz u n k) (modeNormL2 Lz f n k)
      (radL2Norm (modeHatR Lz u n k)) (radL2Norm (modeHatZ Lz u n k)) :=
    ⟨test,hg',hw',hf',hr',hz'⟩
  refine ⟨modal_energy et,?_,?_⟩
  · intro hn hsmooth
    obtain ⟨W,Y,U,F₁,F₂,A,G,H,hreg,hF₂,hkin,P,D,J,hmom,hforce,hder⟩ := hnon hn hsmooth
    obtain ⟨hf,hf₂,hW,hY,hU,hq,hΔ,hR,hZ,hT,hA,hG,hH⟩ := hreg
    obtain ⟨hw₀,hw₁,hu₁⟩ := nonaxis_wall hn l hR hT hZ hW hY hU hw hkin
    have hgreen := nonaxis_green hn l hW hY hq hw₀ (fun r hr => (hkin r hr).2.1)
    have hpress := modal_to_pressure hn hW hY hU hmom hforce
      (fun r hr => (hkin r hr).2.1) (fun r hr => (hkin r hr).2.2.1) (fun r hr => (hkin r hr).2.2.2)
    have hbd := force_estimates hn hl hmom hforce hder hf hA.integrableOn_norm_sq_mul_r
      hG.integrableOn_norm_sq_mul_r hH.integrableOn_norm_sq_mul_r
    exact ⟨W,Y,U,F₁,F₂,A,G,H,⟨hf,hf₂,hW,hY,hU,hq,hΔ,hR,hZ,hT,hA,hG,hH⟩,
      ⟨fun _ => hbd,hF₂⟩,⟨hgreen,hkin⟩,hw₀,hw₁,hu₁,hpress⟩
  · intro hn hsmooth
    obtain ⟨G,Ω,hf,hg,ht,hr,ho,hq,hz,hsw,hmom,hder⟩ := haxi hn hsmooth
    have hw₀ := physical_wall hsol 0 k
    have hwd := axis_wall hr hz hmom hw₀.1 hw₀.2.2
    have hmer := momentum_to_meridional hl hr ho hmom
    have hgreen := axis_green hr ho hq hw₀.1 (fun r h => (hmer r h).2)
    obtain ⟨hf₁,hf₂⟩ := axis_force_estimates hmom hder hg
    obtain ⟨P,hP⟩ := hmom
    have hd := axis_divergence hl hr hz hq hw₀.1 (fun r h => (hP r h).2.2.2.2.2.1)
    refine ⟨modeHatTheta Lz f 0 k,G,Ω,⟨hf,hg,ht,hr,ho,hq⟩,⟨hw₀.2.1,?_,?_⟩,
      hgreen,hd,fun _ => hf₁,fun _ => hf₂,hw₀.1,hwd,hmer⟩
    · unfold modeNormL2
      apply Real.le_sqrt_of_sq_le
      linarith only [sq_nonneg (radL2Norm (modeHatR Lz f 0 k)),sq_nonneg (radL2Norm (modeHatZ Lz f 0 k))]
    · intro r h
      unfold lam
      rw [mul_sub (Complex.I * (l : ℂ)), mul_add, mul_div_cancel₀ _
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)), Complex.ofReal_pow, ← hsw r h]
      unfold profileTimes
      ring

end PipePoiseuille
