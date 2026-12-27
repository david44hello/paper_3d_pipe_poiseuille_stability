-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StokesDataBuild

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology

/-- Integrate the disk energy inequality up to the final time and control both the
uniform spatial norm and the time-integrated dissipation. -/
theorem disk_integrate_loss {T ν K a F : ℝ} {G A B J Q : ℝ → ℝ}
    (hT : 0 < T) (hν : 0 < ν) (hk : 1 ≤ K) (ha : 0 ≤ a) (hf : 0 ≤ F)
    (hG : ContinuousOn G (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T))
    (hAn : ∀ t ∈ Icc 0 T, 0 ≤ A t) (hpoin : ∀ t ∈ Ioo 0 T, A t ^ 2 ≤ 2 * G t ^ 2)
    (hzero : G 0 ^ 2 ≤ (K * a) ^ 2)
    (hB : MemLp B 2 (volume.restrict (Ioo 0 T)))
    (hQ : IntegrableOn Q (Ioo 0 T)) (hQpos : ∀ t, 0 ≤ Q t)
    (hF : (∫ t in Ioo 0 T, Q t) ≤ (K * F) ^ 2)
    (hJ : ∀ b c : ℝ, 0 < b → b < c → c ≤ T →
      IntegrableOn J (Ioo b c) ∧ (∫ t in Ioo b c, J t) = (G c ^ 2 - G b ^ 2) / 2)
    (hloss : ∀ᵐ t : ℝ, t ∈ Ioo 0 T →
      J t + (ν / (4 * K ^ 2)) * B t ^ 2 ≤ (2 / ν) * Q t) :
    Real.sqrt (sSup (A '' Icc 0 T) ^ 2 + ν * timeL2 T B ^ 2) ≤
      8 * K ^ 3 * (a + ν ^ (-(1 / 2 : ℝ)) * F) := by
  have hK : 0 < K := zero_lt_one.trans_le hk
  let d := ν / (4 * K ^ 2)
  let R := (K * a) ^ 2 + 2 * ((2 / ν) * (K * F) ^ 2)
  have hd : 0 ≤ d := by unfold d; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hB2 : IntegrableOn (fun t => B t ^ 2) (Ioo 0 T) := hB.integrable_sq

  -- Integrate away from zero, where the time derivative has an integral identity.
  have hbc_bound (b c : ℝ) (hb : 0 < b) (hbc : b < c) (hc : c ≤ T) :
      (G c ^ 2 - G b ^ 2) / 2 + d * (∫ t in Ioo b c, B t ^ 2) ≤ (2 / ν) * (K * F) ^ 2 := by
    obtain ⟨hJi, hJe⟩ := hJ b c hb hbc hc
    have hsub : Ioo b c ⊆ Ioo 0 T := Ioo_subset_Ioo hb.le hc
    have hBi := (hB2.mono_set hsub).const_mul d
    have hQi := (hQ.mono_set hsub).const_mul (2 / ν)
    have hint : (∫ t in Ioo b c, J t + d * B t ^ 2) ≤ ∫ t in Ioo b c, (2 / ν) * Q t := by
      refine integral_mono_ae (hJi.add hBi) hQi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hloss] with t ht h
      exact h (hsub ht)
    rw [integral_add hJi hBi, hJe, integral_const_mul, integral_const_mul] at hint
    have hQle := setIntegral_mono_set hQ (ae_of_all _ hQpos) (ae_of_all _ hsub)
    exact hint.trans (mul_le_mul_of_nonneg_left (hQle.trans hF) (by positivity))

  -- Let the lower endpoint tend to zero. The upper endpoint may already be T.
  have hbound (c : ℝ) (hc : 0 < c) (hcT : c ≤ T) :
      G c ^ 2 + 2 * d * (∫ t in Ioo 0 c, B t ^ 2) ≤ R := by
    have hcl : (0 : ℝ) ∈ closure (Ioo 0 c) := by
      rw [closure_Ioo hc.ne]
      exact ⟨le_rfl, hc.le⟩
    obtain ⟨b, hb, hb0⟩ := mem_closure_iff_seq_limit.mp hcl
    have hlimB := tendsto_setIntegral_Ioo_left hc (hB2.mono_set (Ioo_subset_Ioo le_rfl hcT))
      (fun n => (hb n).1) (fun n => (hb n).2.le) hb0
    have hlimG : Tendsto (fun n => G (b n) ^ 2) atTop (𝓝 (G 0 ^ 2)) :=
      ((hG.pow 2) 0 ⟨le_rfl, hT.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb0
          (Eventually.of_forall fun n => ⟨(hb n).1.le, (hb n).2.le.trans hcT⟩))
    have hlim : Tendsto (fun n => (G c ^ 2 - G (b n) ^ 2) / 2 +
        d * (∫ t in Ioo (b n) c, B t ^ 2)) atTop
        (𝓝 ((G c ^ 2 - G 0 ^ 2) / 2 + d * (∫ t in Ioo 0 c, B t ^ 2))) :=
      ((tendsto_const_nhds.sub hlimG).div_const 2).add (tendsto_const_nhds.mul hlimB)
    have hle := le_of_tendsto hlim (Eventually.of_forall fun n =>
      hbc_bound (b n) c (hb n).1 (hb n).2 hcT)
    unfold R
    linarith only [hle, hzero]

  -- Extend the interior bound by continuity before taking the supremum.
  have hsup : sSup (A '' Icc 0 T) ^ 2 ≤ 2 * R := by
    have hopen : ∀ t ∈ Ioo 0 T, A t ≤ Real.sqrt (2 * R) := by
      intro t ht
      have hnonneg : 0 ≤ 2 * d * (∫ s in Ioo 0 t, B s ^ 2) :=
        mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
      apply Real.le_sqrt_of_sq_le
      linarith only [hpoin t ht, hbound t ht.1 ht.2.le, hnonneg]
    have hle : sSup (A '' Icc 0 T) ≤ Real.sqrt (2 * R) := by
      refine csSup_le ⟨A 0, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact le_on_closure (g := fun _ => Real.sqrt (2 * R)) hopen
        (by rw [closure_Ioo hT.ne]; exact hA) continuousOn_const
        (by rw [closure_Ioo hT.ne]; exact ht)
    have hnn : 0 ≤ sSup (A '' Icc 0 T) := by
      apply Real.sSup_nonneg
      rintro _ ⟨t, ht, rfl⟩
      exact hAn t ht
    exact (pow_le_pow_left₀ hnn hle 2).trans_eq (Real.sq_sqrt (by positivity))
  have hdiss : ν * timeL2 T B ^ 2 ≤ 2 * K ^ 2 * R := by
    rw [timeL2_sq_eq_integral hB]
    calc
      _ = 2 * K ^ 2 * (2 * d * (∫ t in Ioo 0 T, B t ^ 2)) := by
        unfold d
        field_simp
        norm_num
      _ ≤ 2 * K ^ 2 * R := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (sq_nonneg (G T))).trans (hbound T hT le_rfl)) (by positivity)

  -- Express the forcing contribution using the same viscosity weight as the conclusion.
  let x := ν ^ (-(1 / 2 : ℝ)) * F
  have hx : 0 ≤ x := by unfold x; positivity
  have hx2 : x ^ 2 = ν⁻¹ * F ^ 2 := by
    unfold x
    rw [mul_pow, Real.rpow_neg hν.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hν.le]
  have hRle : R ≤ K ^ 2 * (4 * (a + x) ^ 2) := by
    calc
      R = K ^ 2 * (a ^ 2 + 4 * x ^ 2) := by
        unfold R
        rw [hx2, div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg a, mul_nonneg ha hx]) (sq_nonneg _)
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hk
  have hK23 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hk (by decide)
  change _ ≤ 8 * K ^ 3 * (a + x)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ 2 * R + 2 * K ^ 2 * R := add_le_add hsup hdiss
    _ = (2 + 2 * K ^ 2) * R := by ring
    _ ≤ (4 * K ^ 2) * (K ^ 2 * (4 * (a + x) ^ 2)) :=
      mul_le_mul (by linarith only [hK2]) hRle hR (by positivity)
    _ = (4 * K ^ 2 * (a + x)) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith only [hK2, hK23]) (by positivity)) 2

end PipePoiseuille
