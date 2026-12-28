-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ViscousEnergy

/-! The viscous powers for the two energy levels after the two velocity factors have been estimated. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


def viscousSize (ν a H : ℝ) := a + ν ^ (-(1/2:ℝ)) * H

def viscousCost (J K : ℝ) := 64*J*K

lemma viscous_base {ν a H : ℝ} (hn : 0 < ν) (hn1 : ν ≤ 1) (ha : 0 ≤ a) (hh : 0 ≤ H) :
    let N := viscousSize ν a H
    a + H ≤ N ∧ a^2 ≤ (ν⁻¹*N)^2 ∧ ν⁻¹*H^2 ≤ (ν⁻¹*N)^2 := by
  intro N
  have hhh := le_mul_of_one_le_left hh
    (rpow_one_le_of_nonpos hn hn1 (by norm_num : 0 ≤ (1/2:ℝ)))
  have hY : a + H ≤ N := add_le_add le_rfl hhh
  have hN : 0 ≤ N := (add_nonneg ha hh).trans hY
  have he := le_mul_of_one_le_left hN ((one_le_inv₀ hn).mpr hn1)
  have hv : ν ^ (-(1/2:ℝ)) * H ≤ N := le_add_of_nonneg_left ha
  refine ⟨hY,pow_le_pow_left₀ ha (((le_add_of_nonneg_right hh).trans hY).trans he) 2,?_⟩
  have hs : (ν ^ (-(1/2:ℝ)) * H)^2 = ν⁻¹ * H^2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hn.le]
    norm_num [Real.rpow_neg_one]
  exact hs.symm.le.trans (pow_le_pow_left₀ (by positivity) (hv.trans he) 2)

theorem viscous_algebra {ν a H W Z E₀ E₁ G J K : ℝ}
    (hn : 0 < ν) (hn1 : ν ≤ 1) (ha : 0 ≤ a) (hh : 0 ≤ H)
    (hj : 1 ≤ J) (hk : 1 ≤ K) (hw : 0 ≤ W) (hz : 0 ≤ Z)
    (hW : W ≤ K * ν⁻¹ * viscousSize ν a H)
    (hZ : Z ≤ K * ν⁻¹ * viscousSize ν a H)
    (he : E₀^2 ≤ 64*a^2 + 256*(W*Z) + 512*ν⁻¹*H^2)
    (hg : ν * G^2 ≤ E₀^2)
    (hd : E₁^2 ≤ J * ((a+H)^2 + ν ^ (-(1/3:ℝ)) * G^2 + ν ^ (-(1:ℝ)) * W^2 +
      ν ^ (-(1:ℝ)) * (a+H)^2)) :
    let N := viscousSize ν a H
    let D := viscousCost J K
    E₀ ≤ D * ν ^ (-(1:ℝ)) * N ∧ E₁ ≤ D * ν ^ (-(5/3:ℝ)) * N := by
  intro N D
  obtain ⟨hY,ha',hh'⟩ := viscous_base hn hn1 ha hh
  have hN : 0 ≤ N := (add_nonneg ha hh).trans hY
  have hj' := one_pos.trans_le hj
  have hk' := one_pos.trans_le hk
  let M := K * ν⁻¹ * N
  have hM : 0 ≤ M := by unfold M; positivity
  have hm : (ν⁻¹*N)^2 ≤ M^2 := by
    unfold M; rw [mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hk) 2
  have hprod : W*Z ≤ M^2 := (mul_le_mul hW hZ hz hM).trans_eq (sq M).symm
  have e₀ : E₀^2 ≤ 1024 * M^2 := by
    linarith only [he,hprod,ha'.trans hm,hh'.trans hm,sq_nonneg M]
  constructor
  · rw [Real.rpow_neg_one]
    have h₀ : E₀ ≤ 32*M := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      linarith only [e₀]
    have hD : 32*K ≤ D := by
      unfold D viscousCost; nlinarith only [hk,le_mul_of_one_le_left hk'.le hj]
    exact h₀.trans (by unfold M; rw [← mul_assoc, ← mul_assoc]; gcongr)
  let R := ν ^ (-(10/3:ℝ)) * (K*N)^2
  have hR : 0 ≤ R := by unfold R; positivity
  have hR_eq : ν ^ (-(1/3:ℝ)) * (ν⁻¹ * M^2) = R := by
    unfold R M
    rw [show K * ν⁻¹ * N = ν ^ (-(1:ℝ)) * (K*N) by rw [Real.rpow_neg_one]; ring,
      mul_pow, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_neg_one ν,
      ← mul_assoc, ← mul_assoc, ← Real.rpow_add hn, ← Real.rpow_add hn]
    norm_num
  have hRM : ν⁻¹ * M^2 ≤ R := by
    rw [← hR_eq]
    exact le_mul_of_one_le_left (by positivity) (rpow_one_le_of_nonpos hn hn1 (by norm_num))
  have hY' : (a+H)^2 ≤ M^2 :=
    (pow_le_pow_left₀ (add_nonneg ha hh)
      (hY.trans (le_mul_of_one_le_left hN ((one_le_inv₀ hn).mpr hn1))) 2).trans hm
  have hY'' : (a+H)^2 ≤ R := hY'.trans
    ((le_mul_of_one_le_left (sq_nonneg M) ((one_le_inv₀ hn).mpr hn1)).trans hRM)
  have hG : ν ^ (-(1/3:ℝ)) * G^2 ≤ 1024 * R := by
    have h := mul_le_mul_of_nonneg_left (hg.trans e₀) (by positivity : 0 ≤ ν⁻¹)
    rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul] at h
    rw [← hR_eq]
    exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn.le _)).trans_eq (by ring)
  have hW' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hW 2) (by positivity : 0 ≤ ν⁻¹)).trans hRM
  have hH' := (mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ ν⁻¹)).trans hRM
  rw [Real.rpow_neg_one] at hd
  have hsum := hd.trans (mul_le_mul_of_nonneg_left (by
    linarith only [hY'',hG,hW',hH',hR] :
      (a+H)^2 + ν ^ (-(1/3:ℝ)) * G^2 + ν⁻¹ * W^2 + ν⁻¹ * (a+H)^2 ≤ 4096 * R) hj'.le)
  have hD : 0 ≤ D := by unfold D viscousCost; positivity
  apply le_of_sq_le_sq _ (by positivity)
  refine hsum.trans ?_
  calc
    J * (4096 * R) ≤ J^2 * (4096 * R) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hj (by decide)) (by positivity)
    _ = _ := by
      unfold R D viscousCost
      rw [mul_pow (64*J*K*_), mul_pow (64*J*K), ← Real.rpow_mul_natCast hn.le]
      norm_num
      ring

end PipePoiseuille
