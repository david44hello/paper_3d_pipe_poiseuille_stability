-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HarmonicTest
public import PipePoiseuille.Proofs.HarmonicLower
public import PipePoiseuille.Proofs.AuxiliaryRegularity
public import PipePoiseuille.Proofs.AirySplit
public import PipePoiseuille.Proofs.RadialCorrector
public import PipePoiseuille.Proofs.AiryAbsorb
public import PipePoiseuille.Proofs.AiryMoment
public import PipePoiseuille.Proofs.AiryResidual
public import PipePoiseuille.Proofs.AiryFrozen
public import PipePoiseuille.Proofs.FrozenExistence

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set MeasureTheory
open scoped ContDiff

theorem wall_cover {c m ν l : ℝ} {z : ℂ} (hc : 0 < c) (hc' : c ≤ 1 / 5)
    (hm : 0 ≤ m) (hn : 0 < ν) (hl : l ≠ 0)
    (hs : l * z.im ≤ c * (|ν * m * l|) ^ (1 / 2 : ℝ)) :
    WallRegime c m l ν z := by
  have h := wall_regimes hc hc' hm hn hl hs
  rcases le_or_gt c⁻¹ (|ν / l| ^ (1 / 3 : ℝ) * wallScale m l ν z) with h'|h'
  · exact Or.inl ⟨h',h.1 h'⟩
  · exact Or.inr ⟨h',h.2 h'⟩

theorem CWZ2023Inputs.prop_5_1_5_2_5_6 (cwz : CWZ2023Inputs) :
    ∀ (n : ℤ) (l ν : ℝ) (lam : ℂ) (Ua Wa : ℝ → ℂ),
      n ≠ 0 → l ≠ 0 → 0 < ν → ν < min cwz.c4' cwz.c5 * min |l| 1 →
      l * lam.im ≤ min cwz.c3 (min cwz.c4 cwz.c5) * (|ν * (n : ℝ) * l|) ^ (1 / 2 : ℝ) →
      IsRadialStrongZero Ua → IsRadialStrongZero Wa →
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        -(ν : ℂ) * delta1 n l Ua r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * Ua r = 0 ∧
        delta1 n l Wa r = Ua r) →
      Wa 1 = 0 →
      ((Ua 1 = 0 → radL2Norm Ua = 0) ∧
       (Ua 1 = 1 →
         cwz.C_cwz⁻¹ * (cwzA n l ν lam 1)⁻¹ ≤ ‖deriv Wa 1‖ ∧
         radL2Norm Ua ≤ cwz.C_cwz * (cwzA n l ν lam 1) ^ (-(1 / 2 : ℝ)))) := by
  intro n l ν lam U W hn hl hν hv hs
  have hc : 0 < min cwz.c3 (min cwz.c4 cwz.c5) :=
    lt_min cwz.hc3.1 (lt_min cwz.hc4.1 cwz.hc5.1)
  have hc' : min cwz.c3 (min cwz.c4 cwz.c5) ≤ 1 / 5 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans cwz.small_cases.1)
  have he : |ν * |(n : ℝ)| * l| = |ν * (n : ℝ) * l| := by simp [abs_mul]
  have hh := wall_cover (m := |(n : ℝ)|) (z := lam) hc hc' (abs_nonneg _) hν hl (by rw [he]; exact hs)
  intro hU hW heq hw
  obtain ⟨hU₂,hW₂⟩ := auxiliary_second_deriv_memLp hn hν hU hW heq
  exact cwz.auxiliary_estimates n l ν lam U W hn hl hν hv hs hh hU hW heq hw hU₂ hW₂

set_option maxHeartbeats 800000 in
theorem CWZ2023Inputs.prop_7_1_7_2 (cwz : CWZ2023Inputs) :
    ∀ (l ν : ℝ) (lam : ℂ),
      l ≠ 0 → 0 < ν → ν < cwz.c9 * min |l| 1 →
      l * lam.im ≤ min cwz.c7 cwz.c8 * (|ν * l|) ^ (1 / 2 : ℝ) →
      (∀ (J1 F : ℝ → ℂ),
        IsRadialStrongZero J1 → RadialL2 F →
        (∀ r ∈ Set.Ioo (0 : ℝ) 1,
          -(ν : ℂ) * deltaAxi l J1 r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * J1 r = F r) →
        J1 1 = 0 →
        ((|ν * l|) ^ (1 / 2 : ℝ) + (‖(ν : ℂ) * lam * ((l ^ 2 : ℝ) : ℂ)‖) ^ (1 / 3 : ℝ)) *
          radL2Norm J1 + ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) *
          (∫ r in Set.Ioo (0 : ℝ) 1, r ^ 2 * ‖J1 r‖) ≤ cwz.C_cwz * radL2Norm F) ∧
      (∀ (Om1b W2b : ℝ → ℂ),
        IsRadialStrongZero Om1b → IsRadialStrongZero W2b →
        (∀ r ∈ Set.Ioo (0 : ℝ) 1,
          -(ν : ℂ) * deltaAxi l Om1b r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * Om1b r = 0 ∧
          deltaAxi l W2b r = Om1b r) →
        W2b 1 = 0 → Om1b 1 = 1 →
        let At1 := (‖(l : ℂ) * (lam - 1) / (ν : ℂ)‖ + 1 + l ^ 2) ^ (1 / 2 : ℝ)
        let Lairy := (2 * |l| / ν) ^ (1 / 3 : ℝ)
        cwz.C_cwz⁻¹ * (cwzATilde l ν lam)⁻¹ ≤ ‖deriv W2b 1‖ ∧
        (((|ν / l|) ^ (1 / 3 : ℝ) * At1 ≥ cwz.c8⁻¹ →
          ∃ Om1a Om1e : ℝ → ℂ, ContinuousOn Om1a (Set.Icc 0 1) ∧ ContinuousOn Om1e (Set.Icc 0 1) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, Om1b r = Om1a r + Om1e r) ∧
            radL2Norm Om1a ≤ cwz.C_cwz * At1 ^ (-(1 / 2 : ℝ)) ∧
            (|ν * l|) ^ (1 / 2 : ℝ) * radL2Norm Om1e ≤ cwz.C_cwz * |l| * At1 ^ (-(3 / 2 : ℝ))) ∧
         ((|ν / l|) ^ (1 / 3 : ℝ) * At1 < cwz.c8⁻¹ →
          ∃ Om1a Om1e : ℝ → ℂ, ContinuousOn Om1a (Set.Icc 0 1) ∧ ContinuousOn Om1e (Set.Icc 0 1) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, Om1b r = Om1a r + Om1e r) ∧
            radL2Norm Om1a ≤ cwz.C_cwz * Lairy ^ (-(1 / 2 : ℝ)) ∧
            (|ν * l|) ^ (1 / 2 : ℝ) * radL2Norm Om1e ≤ cwz.C_cwz * ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ)))) ∧
      (∃ J : ℝ → ℝ, ContinuousOn J (Set.Icc 0 1) ∧ (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ J r ∧ J r ≤ r) ∧
        ∀ (Om1 W2 : ℝ → ℂ),
          IsRadialStrongZero Om1 → IsRadialStrongZero W2 →
          (∀ r ∈ Set.Ioo (0 : ℝ) 1, deltaAxi l W2 r = Om1 r) → W2 1 = 0 →
          deriv W2 1 = ∫ r in Set.Ioo (0 : ℝ) 1, ((r * J r : ℝ) : ℂ) * Om1 r) := by
  intro l ν lam hl hν hv hs
  obtain ⟨K,hK,hkd,hzero⟩ := cwz.meridional_estimates l ν lam hl hν hv hs
  have hD := cwz.frozen_one
  have hB := cwz.airy_one
  have h36 : 36 * cwz.airyC ≤ cwz.C_cwz :=
    (mul_le_mul_of_nonneg_right (by linarith only [hD] : (36 : ℝ) ≤ 36 * cwz.frozenC)
      (by linarith only [hB] : 0 ≤ cwz.airyC)).trans cwz.wall_constants
  have h2 : 2 * cwz.frozenC ≤ cwz.C_cwz := by
    have hh := le_mul_of_one_le_right (by positivity : 0 ≤ 36 * cwz.frozenC) hB
    linarith only [hh, cwz.wall_constants, hD]
  have hk : K ≤ cwz.C_cwz := by linarith only [hkd,hD,h2]
  have hs' : l * lam.im ≤ cwz.c8 * (|ν * 1 * l|) ^ (1 / 2 : ℝ) := by
    rw [mul_one]
    exact hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hreg := wall_regimes cwz.hc8.1 cwz.small_cases.2 zero_le_one hν hl hs'
  obtain ⟨J,hcont,hbound,hregJ,hwall,harm,hj,hmono⟩ := cwz.harmonic_profile l hl
  have hjlow := harmonic_lower hregJ hwall harm
  have htest := harmonic_test hregJ hwall harm
  refine ⟨?_,?_,J,hcont,hbound,htest⟩
  · intro φ F hj₀ hf he hw
    exact (hzero φ F hj₀ hf he hw).trans (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))
  intro Ω W hΩ hW he hw ho At1 Lairy
  have hAt : At1 = wallScale 1 l ν lam := by simp [At1, wallScale]
  have hWtest := htest Ω W hΩ hW (fun r hr => (he r hr).2) hw
  -- The residual controls both the L² error and its pairing with the harmonic test.
  have recover {a F : ℝ → ℂ} (ha : IsRadialStrongZero a) (ha1 : a 1 = 1)
      (hF : RadialL2 F) (hres : ∀ r ∈ Ioo (0 : ℝ) 1, (ν : ℂ) * deltaAxi l a r -
        Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * a r = F r) :
      let e := subtractProfile Ω a 1
      ContinuousOn e (Set.Icc 0 1) ∧ (∀ r ∈ Ioo (0 : ℝ) 1, Ω r = a r + e r) ∧
        (|ν * l|) ^ (1 / 2 : ℝ) * radL2Norm e ≤ K * radL2Norm F ∧
        ν ^ (1 / 6 : ℝ) * |l| ^ (5 / 6 : ℝ) * (∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖e r‖) ≤ K * radL2Norm F ∧
        ‖∫ r in Ioo (0 : ℝ) 1, ((r * J r : ℝ) : ℂ) * a r‖ ≤
          ‖deriv W 1‖ + ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖e r‖ := by
    intro e
    have hr : IsRadialStrongZero e := regular_subtractProfile hΩ ha 1
    have hw0 : e 1 = 0 := by simp [e,subtractProfile,ho,ha1]
    have hp (r : ℝ) (hr' : r ∈ Ioo (0 : ℝ) 1) : -(ν : ℂ) * deltaAxi l e r +
        Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * e r = F r := by
      have h₁ := (he r hr').1
      have h₂ := hres r hr'
      unfold deltaAxi at h₁ h₂ ⊢
      unfold e
      rw [lap_subtractProfile hΩ ha 1 l 1 hr']
      unfold subtractProfile
      linear_combination h₁ + h₂
    have hi : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖e r‖ :=
      setIntegral_nonneg measurableSet_Ioo (fun r _ => by positivity)
    have hn : 0 ≤ radL2Norm e := Real.sqrt_nonneg _
    have hz := hzero e F hr hF hp hw0
    refine ⟨hr.1, fun r _ => by simp [e, subtractProfile], ?_, ?_, ?_⟩
    · exact (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn)
        (by positivity)).trans hz
    · exact (le_add_of_nonneg_left (by positivity)).trans hz
    · rw [hWtest]
      exact wall_moment_error hcont hbound hΩ ha
  have hws : 0 < wallScale 1 l ν lam := by unfold wallScale; positivity
  rw [hAt]
  rcases le_or_gt cwz.c8⁻¹ (|ν / l| ^ (1 / 3 : ℝ) * wallScale 1 l ν lam) with hb|hsz
  · obtain ⟨a,b,ha,hb',ha1,hb0,heq,hba⟩ := frozen_existence hl hν (hreg.1 hb)
    obtain ⟨hsize,hweighted,hmain⟩ :=
      cwz.frozen_profile l ν lam hl hν (hreg.1 hb) a b ha hb' ha1 hb0 heq hba
    obtain ⟨F,hF,hres,herr⟩ := frozen_residual hl ha heq hweighted
    obtain ⟨hcont',hsum,hL2,hL1,hpair⟩ := recover ha ha1 hF hres
    have hmul : K * radL2Norm F ≤ cwz.frozenC ^ 2 * (|l| * (wallScale 1 l ν lam) ^ (-(3 / 2 : ℝ))) := by
      rw [sq, mul_assoc]
      exact mul_le_mul hkd herr (Real.sqrt_nonneg _) (by positivity)
    rw [htest a b ha hb' hba hb0] at hmain
    have hC2 : cwz.frozenC ^ 2 ≤ cwz.C_cwz := by
      exact cwz.frozen_square
    refine ⟨frozen_absorption hl hν cwz.hc8.1 hD h2 cwz.frozen_small hb
      (hmain.trans hpair) (hL1.trans hmul), fun _ => ?_, fun h => False.elim (not_lt.mpr hb h)⟩
    refine ⟨a, subtractProfile Ω a 1, ha.1, hcont', hsum,
      hsize.trans (mul_le_mul_of_nonneg_right (by linarith only [h2,hD]) (by positivity)), ?_⟩
    rw [mul_assoc]
    exact (hL2.trans hmul).trans (mul_le_mul_of_nonneg_right hC2 (by positivity))
  · have hnl : ν ≤ |l| := hv.le.trans ((mul_le_of_le_one_left
      (lt_min (abs_pos.mpr hl) zero_lt_one).le cwz.hc9.2.le).trans (min_le_left _ _))
    obtain ⟨w,g,hw',hw1,hode,h0,hd,h22,hg,hder,hdecay,hmain⟩ :=
      cwz.airy_profile l ν lam hl hν hnl (hreg.2 hsz)
    obtain ⟨ha,ha1,hsize,F,hF,hres,herr⟩ := airy_residual hl hν hnl hB hw' hw1 hode h0 hd h22
    let a := fun r : ℝ => (r : ℂ)^2 * w r
    obtain ⟨hcont',hsum,hL2,hL1,hpair⟩ := recover ha ha1 hF hres
    have hmul : K * radL2Norm F ≤ cwz.C_cwz * (ν ^ (5 / 6 : ℝ) * |l| ^ (1 / 6 : ℝ)) := by
      refine (mul_le_mul hkd herr (Real.sqrt_nonneg _) (by positivity)).trans ?_
      rw [← mul_assoc]
      have hh : cwz.frozenC * (32 * cwz.airyC) ≤ cwz.C_cwz := by
        linarith only [cwz.wall_constants, show 0 ≤ cwz.frozenC * cwz.airyC by positivity]
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    have hmain' := airy_profile_moment (L := Lairy) (l := l) (by dsimp only [Lairy]; positivity)
      (by linarith only [hB] : 0 < cwz.airyC) hregJ hwall hj hmono hjlow hg hw'.continuous.continuousOn hder hdecay hmain
    simp only [Complex.ofReal_pow] at hmain'
    have hsec := hmain'.trans (mul_le_mul_of_nonneg_left hpair (by dsimp only [Lairy]; positivity))
    refine ⟨airy_absorption hl hν cwz.hc8.1 cwz.hc9.1 hv hB h36 cwz.airy_small hsz
      hsec (hL1.trans hmul), fun h => False.elim (not_lt.mpr h hsz), fun _ => ?_⟩
    exact ⟨a, subtractProfile Ω a 1, ha.1, hcont', hsum,
      hsize.trans (mul_le_mul_of_nonneg_right (by linarith only [hB,h36]) (by positivity)), by rw [mul_assoc]; exact hL2.trans hmul⟩

end PipePoiseuille
