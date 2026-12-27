-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskDissipation

/-!
# Roll and streak estimates for the zero mode

The weighting derivative in the differentiated roll equation contributes
an additional quadratic term. We keep this term until the roll bound and
the viscosity comparison are both available.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

private lemma disk_constants {K C δ ν R : ℝ} (h : DiskConstants K C δ) (hn : 0 < ν)
    (hR : R ≤ δ * ν) : 8 * K ^ 3 * R ≤ ν ∧ 1 ≤ 8 * K ^ 3 ∧
      8 * K ^ 3 ≤ C ∧ 4 * (8 * K ^ 3) ^ 2 ≤ C := by
  obtain ⟨hk,hs,hc⟩ := h
  have hk0 := zero_le_one.trans hk
  have hl : 1 ≤ 8 * K ^ 3 := by linarith only [one_le_pow₀ hk (n := 3)]
  have h₂ : 8 * K ^ 3 ≤ (8 * K ^ 3) ^ 2 := le_self_pow₀ hl (by decide)
  have h₃ : (8 * K ^ 3) ^ 2 ≤ (8 * K ^ 3) ^ 3 := by gcongr; norm_num
  refine ⟨?_,hl,by linarith only [hl,hc,h₂,h₃],by linarith only [hl,hc,h₂,h₃]⟩
  linarith only [mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 8 * K ^ 3),
    mul_le_mul_of_nonneg_right hs hn.le]

private lemma inverse_half_sq {ν : ℝ} (hn : 0 < ν) :
    ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) = ν ^ (-(1 : ℝ)) := by
  rw [← Real.rpow_add hn]; norm_num

private lemma streak_raw {Z : DiskLaw} {K ν c a P R E : ℝ}
    (hn : 0 < ν) (hc : 0 ≤ c) (hLam : 4 * c ≤ lambda1Disk) (hk : 1 ≤ K)
    (ha : 0 ≤ a) (hr : 0 ≤ R) (hp : 0 ≤ P) (he : 0 ≤ E) (hs : 8 * K ^ 3 * R ≤ ν)
    (data : DiskTests Z K ν c a (ν ^ (-(1 / 2 : ℝ)) * R + P) R E) (heq : DiskEquation Z ν c) :
    E ≤ 8 * K ^ 3 * (a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 / 2 : ℝ)) * P) := by
  refine (disk_dissipation hn hc hLam hk ha hr (by positivity) he hs data heq).trans_eq ?_
  rw [← inverse_half_sq hn]; ring

theorem roll_and_streak_H3 {D Z : DiskLaw} {M K C δ ν μ c a F G P R U U₀ E : ℝ}
    (hk : DiskConstants K C δ) (hδ : δ ≤ 1) (hn : 0 < ν)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hLam : 4 * c ≤ lambda1Disk) (hμ : c * ν ≤ μ)
    (ha : 0 ≤ a) (han : a ≤ ν) (hF : 0 ≤ F) (hG : 0 ≤ G) (hP : 0 ≤ P)
    (hr : 0 ≤ R) (hu : 0 ≤ U₀) (he : 0 ≤ E) (hsmall : R ≤ δ * ν)
    (hCM : C ≤ M)
    (hroll : R ≤ M * (a + ν ^ (-(1 / 2 : ℝ)) * F))
    (diff : DiskTests D K ν c (ν * a + a ^ 2) (μ * F + G + c * ν ^ (1 / 2 : ℝ) * R ^ 2) R U₀)
    (htrace : U ≤ U₀ + c * ν * R)
    (streak : DiskTests Z K ν c a (ν ^ (-(1 / 2 : ℝ)) * R + P) R E)
    (hD : DiskEquation D ν c) (hZ : DiskEquation Z ν c) :
    U ≤ 4 * M ^ 2 * (ν * a + ν ^ (-(1 / 2 : ℝ)) * (μ * F + G)) ∧
    E ≤ C * (a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 / 2 : ℝ)) * P) := by
  obtain ⟨hs,hm',hcM,_⟩ := disk_constants hk hn hsmall
  have hkm := hcM.trans hCM
  have hm := hm'.trans hkm
  have hmu := (mul_nonneg hc hn.le).trans hμ
  have hz := streak_raw hn hc hLam hk.1 ha hr hP he hs streak hZ
  refine ⟨?_, hz.trans (by gcongr)⟩
  have hdt := disk_dissipation hn hc hLam hk.1 (by positivity) hr (by positivity) hu hs diff hD
  have hm0 := zero_le_one.trans hm
  have hrn : R ≤ ν := hsmall.trans (mul_le_of_le_one_left hn.le hδ)
  have hcr : c * R ^ 2 ≤ c * ν * R := by rw [sq, ← mul_assoc]; gcongr
  have hweight : c * ν * R ≤ M * (ν * a + ν ^ (-(1 / 2 : ℝ)) * (μ * F + G)) := by
    calc
      c * ν * R ≤ c * ν * (M * (a + ν ^ (-(1 / 2 : ℝ)) * F)) :=
        mul_le_mul_of_nonneg_left hroll (mul_nonneg hc hn.le)
      _ = M * (c * (ν * a) + ν ^ (-(1 / 2 : ℝ)) * (c * ν * F)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left (by positivity) hc1)
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hμ hF).trans
          (le_add_of_nonneg_right hG)) (by positivity))) hm0
  have hpow : ν ^ (-(1 / 2 : ℝ)) * ν ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hn]; norm_num
  have heq : ν ^ (-(1 / 2 : ℝ)) * (μ * F + G + c * ν ^ (1 / 2 : ℝ) * R ^ 2) =
      ν ^ (-(1 / 2 : ℝ)) * (μ * F + G) + c * R ^ 2 := by
    linear_combination c * R ^ 2 * hpow
  rw [heq] at hdt
  let X := ν * a + ν ^ (-(1 / 2 : ℝ)) * (μ * F + G)
  have hx : 0 ≤ X := by unfold X; positivity
  have hM : 1 ≤ M := hm
  have hinner : ν * a + a ^ 2 + (ν ^ (-(1 / 2 : ℝ)) * (μ * F + G) + c * R ^ 2) ≤ 3 * M * X := by
    have hle : X ≤ M * X := le_mul_of_one_le_left hx hM
    have hxa : ν * a ≤ X := le_add_of_nonneg_right (by positivity)
    unfold X at hle hxa hx ⊢
    linarith only [hle,hxa,hx,hcr,hweight,mul_le_mul_of_nonneg_right han ha]
  have hu' : U₀ ≤ 3 * M ^ 2 * X := hdt.trans
    ((mul_le_mul hkm hinner (by positivity) hm0).trans_eq (by ring))
  have hc' : c * ν * R ≤ M ^ 2 * X := hweight.trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hM (by decide)) hx)
  change U ≤ 4 * M ^ 2 * X
  linarith only [htrace,hu',hc']

theorem roll_and_streak_H1 {L Z : DiskLaw} {K C δ ν c a P R E F : ℝ}
    (hk : DiskConstants K C δ) (hn : 0 < ν) (hn1 : ν ≤ 1)
    (hc : 0 ≤ c) (hLam : 4 * c ≤ lambda1Disk)
    (ha : 0 ≤ a) (hP : 0 ≤ P) (hr : 0 ≤ R) (he : 0 ≤ E) (hsmall : R ≤ δ * ν)
    (hf : 0 ≤ F) (hsrc : F ≤ ν ^ (-(1 / 2 : ℝ)) * (K * P))
    (roll : DiskTests L K ν c a F R R)
    (streak : DiskTests Z K ν c a (ν ^ (-(1 / 2 : ℝ)) * R + F) R E)
    (hL : DiskEquation L ν c) (hZ : DiskEquation Z ν c) :
    R ≤ C * (a + ν ^ (-(1 : ℝ)) * P) ∧
    E ≤ C * (ν ^ (-(1 : ℝ)) * a + ν ^ (-(2 : ℝ)) * P) := by
  obtain ⟨hs,hm,hcM,hcM2⟩ := disk_constants hk hn hsmall
  have hr₀ := disk_dissipation hn hc hLam hk.1 ha hr hf hr hs roll hL
  have hz₀ := streak_raw hn hc hLam hk.1 ha hr hf he hs streak hZ
  have hsource := mul_le_mul_of_nonneg_left hsrc (Real.rpow_nonneg hn.le (-(1 / 2 : ℝ)))
  rw [← mul_assoc, inverse_half_sq hn] at hsource
  have hroll := hr₀.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsource) (zero_le_one.trans hm))
  have hz := hz₀.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsource) (zero_le_one.trans hm))
  have hpow : ν ^ (-(1 : ℝ)) * ν ^ (-(1 : ℝ)) = ν ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hn]; norm_num
  let M := 8 * K ^ 3
  have hM : 1 ≤ M := hm
  have hKM : K ≤ M := by
    have h₀ : K ≤ K ^ 3 := le_self_pow₀ hk.1 (by decide)
    unfold M
    linarith only [h₀,hk.1]
  have hC : 4 * M ^ 2 * K ≤ C := by
    have h₀ := mul_le_mul_of_nonneg_left hKM (by positivity : 0 ≤ M ^ 2)
    have hcM2' : 16 * M ^ 3 ≤ C := hk.2.2
    linarith only [h₀,hcM2',show 0 ≤ M ^ 3 by positivity]
  have hK := hk.1
  have hK0 := zero_le_one.trans hK
  let Y := a + ν ^ (-(1 : ℝ)) * (K * P)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hY : Y ≤ K * (a + ν ^ (-(1 : ℝ)) * P) := by
    unfold Y
    linarith only [le_mul_of_one_le_left ha hK]
  refine ⟨hroll.trans ((mul_le_mul_of_nonneg_left hY (zero_le_one.trans hM)).trans ?_), ?_⟩
  · have hMC : M * K ≤ C := (mul_le_mul_of_nonneg_right
      (show M ≤ 4 * M ^ 2 by nlinarith only [hM]) hK0).trans hC
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMC (by positivity)
  have hnv : 1 ≤ ν ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; exact one_le_inv₀ hn |>.mpr hn1
  have h₁ : Y ≤ ν ^ (-(1 : ℝ)) * Y := le_mul_of_one_le_left hy hnv
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ ν ^ (-(1 : ℝ)) * Y) hM
  have h₃ : ν ^ (-(1 : ℝ)) * R ≤ ν ^ (-(1 : ℝ)) * (M * Y) :=
    mul_le_mul_of_nonneg_left hroll (by positivity)
  have h₄ : a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 : ℝ)) * (K * P) ≤ 4 * M * (ν ^ (-(1 : ℝ)) * Y) := by
    rw [show a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 : ℝ)) * (K * P) = Y + ν ^ (-(1 : ℝ)) * R by unfold Y; ring]
    linarith only [h₁,h₂,h₃,hy]
  refine hz.trans ((mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hm)).trans ?_)
  rw [← hpow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 4 * M ^ 2 * ν ^ (-(1 : ℝ)))]

end PipePoiseuille
