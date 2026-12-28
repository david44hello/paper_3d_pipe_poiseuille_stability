-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixUpperEnergy

/-!
# The upper powers in Proposition E.1 and Lemma E.5

Starting with the lower bounds for the weighted gradient and the radial
moment, integration of Lemma E.2 costs a further two thirds in the exponent.
The same argument applies with a global upper bound for the forcing norm.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace AppendixUpper
open MeasureTheory Set AppendixTest

def gradTimeL2 (Lz σ : ℝ) (u : RealFlow) (T : ℝ) : ℝ :=
  timeL2 T (fun t => normGradL2Pipe Lz (fluctuation Lz σ t (u t)))

def WtimeL2 (Lz σ : ℝ) (u : RealFlow) (T : ℝ) : ℝ :=
  timeL2 T (fun t => normL2Pipe Lz (WfieldR (fluctuation Lz σ t (u t))))

def HtimeL2 (Lz σ : ℝ) (F : RealFlow) (T : ℝ) : ℝ :=
  timeL2 T (fun t => normL2Pipe Lz (weightedForce Lz σ F t))

lemma sqrt_mul_grad_le_jointE0 {Lz ν σ T : ℝ} {u : RealFlow} (hn : 0 < ν) :
    Real.sqrt ν * gradTimeL2 Lz σ u T ≤ jointE0 Lz ν σ u T := by
  let w := fun s => fluctuation Lz σ s (u s)
  let L := sSup ((fun s => normL2Pipe Lz (w s)) '' Icc 0 T)
  let G := gradTimeL2 Lz σ u T
  change Real.sqrt ν * G ≤ Real.sqrt (2 * (L ^ 2 + ν * G ^ 2))
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hn.le]
  linarith only [sq_nonneg L, mul_nonneg hn.le (sq_nonneg G)]

private lemma power_algebra {ν a G W H E J C b M : ℝ} (hn : 0 < ν) (hn1 : ν ≤ 1)
    (ha : 0 ≤ a) (hw : 0 ≤ W) (hh : 0 ≤ H) (hj : 1 ≤ J) (hc : 1 ≤ C)
    (hb : 0 ≤ b) (hm : a + H ≤ M)
    (hg : Real.sqrt ν * G ≤ C * ν ^ (-b) * M) (hg₀ : 0 ≤ G)
    (hr : W ≤ C * ν ^ (-b) * M)
    (he : E ^ 2 ≤ J * (a ^ 2 + ν ^ (-(1/3:ℝ)) * G ^ 2 + ν⁻¹ * W ^ 2 + ν⁻¹ * H ^ 2)) :
    E ≤ 2 * Real.sqrt J * C * ν ^ (-(b + 2/3)) * M := by
  let B := C * ν ^ (-b) * M
  let Q := C * ν ^ (-(b + 2/3)) * M
  have hc₀ := zero_le_one.trans hc
  have hj₀ := zero_le_one.trans hj
  have hm₀ := (add_nonneg ha hh).trans hm
  have hB : a + H ≤ B := hm.trans (le_mul_of_one_le_left hm₀
    (one_le_mul_of_one_le_of_one_le hc (rpow_one_le_of_nonpos hn hn1 hb)))
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hqeq : ν ^ (-(1/3:ℝ)) * (ν⁻¹ * B ^ 2) = Q ^ 2 := by
    have heq : Q = ν ^ (-(2/3:ℝ)) * B := by
      unfold Q B
      rw [neg_add, Real.rpow_add hn]
      ring
    rw [heq, mul_pow (ν ^ (-(2/3:ℝ))) B 2, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_neg_one ν,
      ← mul_assoc, ← Real.rpow_add hn]
    norm_num
  have hlow : ν⁻¹ * B ^ 2 ≤ Q ^ 2 := by
    rw [← hqeq]
    exact le_mul_of_one_le_left (by positivity) (rpow_one_le_of_nonpos hn hn1 (by norm_num))
  have ha' : a ^ 2 ≤ Q ^ 2 :=
    (pow_le_pow_left₀ ha ((le_add_of_nonneg_right hh).trans hB) 2).trans
      ((le_mul_of_one_le_left (sq_nonneg B) ((one_le_inv₀ hn).mpr hn1)).trans hlow)
  have hW' : ν⁻¹ * W ^ 2 ≤ Q ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hr 2) (inv_nonneg.mpr hn.le)).trans hlow
  have hH' : ν⁻¹ * H ^ 2 ≤ Q ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh ((le_add_of_nonneg_left ha).trans hB) 2)
      (inv_nonneg.mpr hn.le)).trans hlow
  have hg' : ν ^ (-(1/3:ℝ)) * G ^ 2 ≤ Q ^ 2 := by
    have h : (Real.sqrt ν * G) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hg 2
    rw [mul_pow, Real.sq_sqrt hn.le] at h
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)
    rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul] at h'
    exact (mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hn.le _)).trans_eq hqeq
  have hs : E ^ 2 ≤ J * (4 * Q ^ 2) :=
    he.trans (mul_le_mul_of_nonneg_left (by linarith only [ha',hg',hW',hH']) hj₀)
  rw [mul_assoc (2 * Real.sqrt J * C), mul_assoc (2 * Real.sqrt J), ← mul_assoc C]
  change E ≤ 2 * Real.sqrt J * Q
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hj₀]
  linarith only [hs]

variable {F u : RealFlow} {Lz ν σ T Tmax C b M : ℝ} {u₀ : Space3 → Space3}
  {P : ℝ → Space3 → ℝ}

/-- Transfer the two lower estimates to the H¹ estimate. The data size M
can also include forcing on a longer interval. -/
theorem upper_power (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hσ : σ ∈ Icc (0 : ℝ) (1/2))
    (hs : GeneralOn F Lz ν u₀ Tmax u P) (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hH : MemLp (fun t => normL2Pipe Lz (weightedForce Lz σ F t)) 2
      (volume.restrict (Ioo (0 : ℝ) T)))
    (hc : 1 ≤ C) (hb : 0 ≤ b) (hm : normH1Pipe Lz u₀ + HtimeL2 Lz σ F T ≤ M)
    (hg : Real.sqrt ν * gradTimeL2 Lz σ u T ≤ C * ν ^ (-b) * M)
    (hr : WtimeL2 Lz σ u T ≤ C * ν ^ (-b) * M) :
    jointE1 Lz ν σ u T ≤ 2 * Real.sqrt (stokesConst Lz hL HL) * C * ν ^ (-(b + 2/3)) * M :=
  power_algebra hn hn1 (normH1Pipe_nonneg _ _) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (stokesConst_ge_one Lz hL HL) hc hb hm hg ENNReal.toReal_nonneg hr
    (stokes_energy_W hL HL hn hn1 hσ hs ht hH)

/-- Proposition E.1 for the weighted fluctuation, given the first estimate
of that proposition. The force size A can be a half-line norm. -/
theorem viscous_H1 (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1)
    (hs : GeneralOn F Lz ν u₀ Tmax u P) (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hH : MemLp (fun t => normL2Pipe Lz (weightedForce Lz (c0Const * ν) F t)) 2
      (volume.restrict (Ioo (0 : ℝ) T)))
    (hc : 1 ≤ C) {A : ℝ} (hA : HtimeL2 Lz (c0Const * ν) F T ≤ A) :
    let σ := c0Const * ν
    let N := normH1Pipe Lz u₀ + ν ^ (-(1/2:ℝ)) * A
    Real.sqrt ν * gradTimeL2 Lz σ u T ≤ C * ν⁻¹ * N →
    WtimeL2 Lz σ u T ≤ C * ν⁻¹ * N →
    jointE1 Lz ν σ u T ≤ 2 * Real.sqrt (stokesConst Lz hL HL) * C * ν ^ (-(5/3:ℝ)) * N := by
  intro σ N hg hr
  have hσ : σ ∈ Icc (0 : ℝ) (1/2) := by
    have h₀ : c0Const ≤ 1/4 :=
      mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1)
    refine ⟨(mul_pos (c0Const_pos_and_lt HL).1 hn).le, ?_⟩
    unfold σ
    linarith only [mul_le_mul_of_nonneg_right h₀ hn.le, hn1]
  have hA₀ : 0 ≤ A := ENNReal.toReal_nonneg.trans hA
  have hm : normH1Pipe Lz u₀ + HtimeL2 Lz σ F T ≤ N :=
    add_le_add le_rfl (hA.trans (le_mul_of_one_le_left hA₀
      (rpow_one_le_of_nonpos hn hn1 (by norm_num))))
  have h := upper_power hL HL hn hn1 hσ hs ht hH hc (b := 1) zero_le_one hm
    (by rw [Real.rpow_neg_one]; exact hg) (by rw [Real.rpow_neg_one]; exact hr)
  rwa [show (1:ℝ) + 2/3 = 5/3 by norm_num] at h

/-- Lemma E.5 for the weighted fluctuation from the fast gradient and
radial bounds. The exponent is 33/16 + 2/3 = 131/48. -/
theorem fast_H1 (cwz : CWZ2023Inputs) (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hv : ν ≤ nu0Of cwz Lz)
    (hs : GeneralOn F Lz ν u₀ Tmax u P) (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hH : MemLp (fun t => normL2Pipe Lz (weightedForce Lz (muOf cwz Lz ν) F t)) 2
      (volume.restrict (Ioo (0 : ℝ) T)))
    (hc : 1 ≤ C) {A : ℝ} (hA : HtimeL2 Lz (muOf cwz Lz ν) F T ≤ A) :
    let σ := muOf cwz Lz ν
    let N := normH1Pipe Lz u₀ + A
    Real.sqrt ν * gradTimeL2 Lz σ u T ≤ C * ν ^ (-(33/16:ℝ)) * N →
    WtimeL2 Lz σ u T ≤ C * ν ^ (-(33/16:ℝ)) * N →
    jointE1 Lz ν σ u T ≤ 2 * Real.sqrt (stokesConst Lz hL HL) * C * ν ^ (-(131/48:ℝ)) * N := by
  intro σ N hg hr
  have hn1 := hv.trans (nu0Of_pos_and_lt_one cwz hL HL).2.le
  have hσ : σ ∈ Icc (0 : ℝ) (1/2) :=
    ⟨(mul_pos (cStarOf_pos cwz) (Real.rpow_pos_of_pos (div_pos hn hL) _)).le,
      (nu0_properties cwz hL HL hn hv (l := 2 * Real.pi / Lz)
        (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hL)])).2.2.1⟩
  have h := upper_power hL HL hn hn1 hσ hs ht hH hc (b := 33/16) (by norm_num)
    (M := N) (add_le_add le_rfl hA) hg hr
  rwa [show (33/16:ℝ) + 2/3 = 131/48 by norm_num] at h

end AppendixUpper
end PipePoiseuille
