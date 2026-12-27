-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LinearFacts
public import PipePoiseuille.Proofs.ResolventMix

/-!
# Spectral estimates for the first Stokes step in Theorem 3.6(i)
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille

/-- Transfer the pointwise scalar resolvent bounds across a Stokes eigenbasis. -/
theorem shifted_stokes_estimates {s : ℂ} {ν K G U H₁ H₂ : ℝ}
    (hs : 1 ≤ s.re) (hν : 0 < ν) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (he : StokesExpansion s ν K G U H₁ H₂) :
    U ≤ G ∧ H₁ ≤ K * ν ^ (-(1 / 2 : ℝ)) * G ∧ H₂ ≤ K * ν ^ (-(1 : ℝ)) * G := by
  obtain ⟨d, g, v, A, B, hv, hg, hu, ha, hb, h1, h2⟩ := he
  have hdom (i : ℕ) : (1 + ν * d i) ^ 2 * ‖v i‖ ^ 2 ≤ ‖g i‖ ^ 2 := by
    have hdi := (hv i).1
    have hle : 1 + ν * d i ≤ ‖s + ((ν * d i : ℝ) : ℂ)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [Complex.add_re, Complex.ofReal_re]
      exact add_le_add hs le_rfl
    rw [← (hv i).2, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2) (sq_nonneg _)
  have hu' : U ^ 2 ≤ G ^ 2 := by
    refine hasSum_le (fun i => ?_) hu hg
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀
      (le_add_of_nonneg_right (mul_nonneg hν.le (hv i).1.le) : 1 ≤ 1 + ν * d i))).trans (hdom i)
  have ha' : ν * A ≤ G ^ 2 := by
    refine hasSum_le (fun i => ?_) (ha.mul_left ν) hg
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hdom i)
    nlinarith only [sq_nonneg (1 - ν * d i), mul_nonneg hν.le (hv i).1.le]
  have hb' : ν ^ 2 * B ≤ G ^ 2 := by
    refine hasSum_le (fun i => ?_) (hb.mul_left (ν ^ 2)) hg
    rw [← mul_assoc, ← mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hdom i)
    exact pow_le_pow_left₀ (mul_nonneg hν.le (hv i).1.le) (le_add_of_nonneg_left zero_le_one) _
  refine ⟨(Real.le_sqrt_of_sq_le hu').trans_eq (Real.sqrt_sq hG), ?_, ?_⟩
  · have hA : A ≤ G ^ 2 / ν := (le_div_iff₀ hν).mpr (by rw [mul_comm]; exact ha')
    have hsq : H₁ ^ 2 ≤ (K * ν ^ (-(1 / 2 : ℝ)) * G) ^ 2 := by
      refine (h1.trans (mul_le_mul_of_nonneg_left hA (sq_nonneg _))).trans_eq ?_
      have hid : (ν ^ (-(1 / 2 : ℝ))) ^ 2 = ν⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hν.le,
          show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      rw [mul_pow, mul_pow, hid]; ring
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  · have hB : B ≤ G ^ 2 / ν ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hν)).mpr (by rw [mul_comm]; exact hb')
    have hsq : H₂ ^ 2 ≤ (K * ν ^ (-(1 : ℝ)) * G) ^ 2 := by
      refine (h2.trans (mul_le_mul_of_nonneg_left hB (sq_nonneg _))).trans_eq ?_
      rw [Real.rpow_neg_one]; ring
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- The coefficient of axial transport grows by at most one axial frequency. -/
lemma stokes_multiplier_bound {C K μ l b g h : ℝ} (hc : 4 * K ^ 2 ≤ C)
    (hK : 0 ≤ K) (hμ : μ ≤ 1 / 2) (hμ0 : 0 ≤ μ) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hh : h ≤ K * b * g) :
    K * (1 + μ + |l| + 2) * h ≤ C * b * (1 + |l|) * g := by
  have hf : 1 + μ + |l| + 2 ≤ 4 * (1 + |l|) := by linarith only [hμ, abs_nonneg l]
  calc
    _ ≤ K * (4 * (1 + |l|)) * (K * b * g) :=
      (mul_le_mul_of_nonneg_left hh (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hK) (by positivity))
    _ = (4 * K ^ 2) * b * (1 + |l|) * g := by ring
    _ ≤ _ := by gcongr

/-- A single excited eigenfunction with eigenvalue one and forcing two. -/
lemma stokes_expansion_witness : StokesExpansion 1 1 1 2 1 1 1 := by
  let f : ℕ → ℂ := fun i => if i = 0 then 1 else 0
  have hu : HasSum (fun i => ‖f i‖ ^ 2) (1 : ℝ) := by
    simpa [f, apply_ite] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  refine ⟨fun _ => 1, fun i => 2 * f i, f, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num [one_add_one_eq_two]
  · simpa only [norm_mul, mul_pow, mul_one, Complex.norm_ofNat] using hu.mul_left ((2 : ℝ) ^ 2)
  · simpa using hu
  · simpa using hu
  · simpa using hu
  · norm_num
  · norm_num

/-- Subtract the Stokes solution at shift s + 1 + μ. The remainder has
forcing (1 + μ)w - V∂zw + 2r wᵣ e_z, before applying the Leray projection. -/
theorem stokes_correction {Lz ν μ C K : ℝ} (hL : 0 < Lz) (h : ModalStokes Lz K)
    (hK : 0 ≤ K) (hc : 4 * K ^ 2 ≤ C) (s : ℂ) (g u : Space3 → Space3C)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2) (hs : -μ ≤ s.re)
    (hg : InHPipeC Lz g) (hu : IsResolventSol Lz ν s g u) (n k : ℤ) (hk : k ≠ 0) :
    ∃ u1 g1, IsResolventSol Lz ν s g1 u1 ∧ (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz g1 x = 0) ∧ InH2Pipe Lz g1 ∧
      radL2Norm (modeHatR Lz u n k) ≤ modeNormL2 Lz g n k + radL2Norm (modeHatR Lz u1 n k) ∧
      radL2Norm (modeHatZ Lz u n k) ≤ modeNormL2 Lz g n k + radL2Norm (modeHatZ Lz u1 n k) ∧
      radL2Norm (modeHatTheta Lz u n k) ≤ modeNormL2 Lz g n k + radL2Norm (modeHatTheta Lz u1 n k) ∧
      modeNormH1 Lz g1 n k ≤ C * ν ^ (-(1 / 2 : ℝ)) * (1 + |axialWave Lz k|) * modeNormL2 Lz g n k ∧
      modeNormH2 Lz g1 n k ≤ C * ν ^ (-(1 : ℝ)) * (1 + |axialWave Lz k|) * modeNormL2 Lz g n k := by
  obtain ⟨f, v, hf, hfH, hv, hfg, hcomp⟩ := h.project ν s g u hν hg hu n k hk
  let a : ℂ := ((1 + μ : ℝ) : ℂ)
  let b := Complex.I * (axialWave Lz k : ℂ)
  have hshift : 1 ≤ (s + a).re := by simp [a]; linarith
  obtain ⟨w, hw, hwmode, hspec⟩ := h.resolvent ν (s + a) f n k hk hν hshift hfH hf
  rw [hfg] at hspec
  have hg0 : 0 ≤ modeNormL2 Lz g n k := Real.sqrt_nonneg _
  obtain ⟨hw0, hw1, hw2⟩ := shifted_stokes_estimates hshift hν hK hg0 hspec
  obtain ⟨hdom, hwH, hcont, hper, hwall, p, hp, hpper, heq⟩ := hw
  let g1 := pipeMultiplier a (-b) (-1) w
  have hsolw : IsResolventSol Lz ν s (f - g1) w := by
    refine ⟨hdom, hwH, hcont, hper, hwall, p, hp, hpper, ?_⟩
    filter_upwards [heq, h.axial n k w hwmode hdom] with x hx hz
    change weakDerivPipe Lz 2 w x = b • w x at hz
    rw [Pi.sub_apply, ← hx, hz, add_smul, smul_comm (poiseuilleV x : ℂ) b]
    dsimp only [g1, pipeMultiplier]
    rw [neg_smul, neg_one_smul]
    abel
  have hsub := hv.sub hL hsolw
  rw [sub_sub_cancel] at hsub
  have hmult := h.multiply n k w hk hwmode hdom a (-b) (-1)
  have hcoef : ‖a‖ + ‖-b‖ + 2 * ‖(-1 : ℂ)‖ = 1 + μ + |axialWave Lz k| + 2 := by
    have ha : ‖a‖ = 1 + μ := by
      unfold a
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp [ha, b, Complex.norm_real]
  dsimp only at hmult
  rw [hcoef] at hmult
  obtain ⟨hax, hh, h1, h2⟩ := hmult
  have hcomponent (m) (hm : m ∈ ({modeHatR, modeHatTheta, modeHatZ} : Set _)) :
      radL2Norm (m Lz u n k) ≤ modeNormL2 Lz g n k + radL2Norm (m Lz (v - w) n k) := by
    rw [hcomp m hm]
    refine (h.triangle v w hv.2.1 hwH n k m hm).trans (add_le_add_left ?_ _)
    refine le_trans ?_ hw0
    unfold modeNormL2
    apply Real.le_sqrt_of_sq_le
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl <;> linarith only
      [sq_nonneg (radL2Norm (modeHatR Lz w n k)), sq_nonneg (radL2Norm (modeHatZ Lz w n k)),
        sq_nonneg (radL2Norm (modeHatTheta Lz w n k))]
  exact ⟨v - w, g1, hsub, hax, hh, hcomponent _ (by simp), hcomponent _ (by simp),
    hcomponent _ (by simp), h1.trans (stokes_multiplier_bound hc hK hμ1 hμ.le
      (Real.rpow_nonneg hν.le _) hg0 hw1), h2.trans (stokes_multiplier_bound hc hK hμ1 hμ.le
      (Real.rpow_nonneg hν.le _) hg0 hw2)⟩

end PipePoiseuille
