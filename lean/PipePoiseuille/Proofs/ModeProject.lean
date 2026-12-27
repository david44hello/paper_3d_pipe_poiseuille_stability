-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeAxial
public import PipePoiseuille.Proofs.WeakGreen
public import PipePoiseuille.Proofs.ResolventMix

/-!
# Projection of the pipe equation onto one frequency

The projection preserves the no-slip closure and solenoidal fields and
commutes with every term of the linear equation, including the pressure.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz ν : ℝ} {s : ℂ} {φ ψ : Space3 → ℂ} {f u v : Space3 → Space3C}

lemma radial_multiplier (Lz : ℝ) {q : Space3 → ℂ} (hq : ∀ x θ z, q (probe x θ z) = q x) (φ : Space3 → ℂ) (m k : ℤ) (x : Space3) :
    modeAvg Lz (fun y => q y * φ y) m k x = q x * modeAvg Lz φ m k x := by
  unfold modeAvg
  simp_rw [hq,mul_assoc,integral_const_mul]
  simp only [Complex.real_smul]
  ring

lemma base_probe (x : Space3) (θ z : ℝ) : (poiseuilleV (probe x θ z) : ℂ) = poiseuilleV x := by
  unfold poiseuilleV
  rw [probe_rad]

lemma radius_probe (x : Space3) (θ z : ℝ) : (rad3 (probe x θ z) : ℂ) = rad3 x := by
  unfold rad3
  rw [probe_rad]

lemma vecAvg_apply (n k : ℤ) (f : Space3 → Space3C) (x : Space3) (c : Fin 3) :
    vecAvg Lz n k f x c = ∑ α, star (circ α c) * modeAvg Lz (Frame.vector.comp (vecComp f) α) (n + spin α) k x := rfl

lemma vecAvg_axial (n k : ℤ) (f : Space3 → Space3C) (x : Space3) :
    vecAvg Lz n k f x 2 = modeAvg Lz (compZ_C f) n k x := by
  rw [vecAvg_apply,show compZ_C f = Frame.vector.comp (vecComp f) 2 from (funext (frame_two f)).symm]
  simp [Fin.sum_univ_three,circ,spin]

lemma vecAvg_congr (h : ∀ᵐ x ∂pipeMeasure Lz, f x = u x) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k f x = vecAvg Lz n k u x := by
  filter_upwards [Frame.avg_congr (F := Frame.vector) (T := vecComp f) (S := vecComp u)
    (fun γ => h.mono fun x hx => by simp only [vecComp,hx]) n k] with x hx
  ext c
  exact hx c

lemma vecAvg_linear (hf : MemLp f 2 (pipeMeasure Lz)) (hu : MemLp u 2 (pipeMeasure Lz)) (a b : ℂ) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k (a • f + b • u) x = a • vecAvg Lz n k f x + b • vecAvg Lz n k u x := by
  filter_upwards [Frame.avg_linear (F := Frame.vector) (vecComp_mem hf) (vecComp_mem hu) a b n k] with x hx
  ext c
  exact hx c

lemma vecAvg_base (n k : ℤ) (f : Space3 → Space3C) (x : Space3) :
    vecAvg Lz n k (fun y => (poiseuilleV y : ℂ) • f y) x = (poiseuilleV x : ℂ) • vecAvg Lz n k f x := by
  ext c
  rw [PiLp.smul_apply,vecAvg_apply,vecAvg_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  have h : Frame.vector.comp (vecComp fun y => (poiseuilleV y : ℂ) • f y) α =
      fun y => (poiseuilleV y : ℂ) * Frame.vector.comp (vecComp f) α y := by
    funext y
    simp only [Frame.comp,vecComp,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring
  rw [h,radial_multiplier Lz base_probe]
  ring

/-- Radial and angular components of the projected field. -/
lemma vecAvg_polar (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) : ∀ᵐ x ∂pipeMeasure Lz,
    WfieldC (vecAvg Lz n k f) x = (rad3 x : ℂ) * modeAvg Lz (compR_C f) n k x ∧
    compR_C (vecAvg Lz n k f) x = modeAvg Lz (compR_C f) n k x ∧
    compTheta_C (vecAvg Lz n k f) x = modeAvg Lz (compTheta_C f) n k x := by
  filter_upwards [modeLift_avg hf n k,rad_unit] with x hx hr
  have h₀ : (rad3 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hab : (x 0 : ℂ) * (x 0 : ℂ) + (x 1 : ℂ) * (x 1 : ℂ) = (rad3 x : ℂ) * (rad3 x : ℂ) := by
    have hs : x 0 * x 0 + x 1 * x 1 = rad3 x * rad3 x := by
      rw [rad3,Real.mul_self_sqrt (rad_square x)]
      unfold radSq3
      ring
    exact_mod_cast hs
  let P := ((x 0 : ℂ) / (rad3 x : ℂ) + Complex.I * ((x 1 : ℂ) / (rad3 x : ℂ))) ^ n * axialPhase Lz k x
  let R := fourierCoeffCyl Lz (compR_C f) n k (rad3 x)
  let T := fourierCoeffCyl Lz (compTheta_C f) n k (rad3 x)
  have hlift : modeLift Lz f n k x = P • mkSpace3C ((x 0 : ℂ) / (rad3 x : ℂ) * R - (x 1 : ℂ) / (rad3 x : ℂ) * T)
      ((x 1 : ℂ) / (rad3 x : ℂ) * R + (x 0 : ℂ) / (rad3 x : ℂ) * T) (fourierCoeffCyl Lz (compZ_C f) n k (rad3 x)) := by
    unfold modeLift modeHatR modeHatTheta modeHatZ
    simp only [hat_value _ hr]
    rfl
  have c₀ : vecAvg Lz n k f x 0 = P * ((x 0 : ℂ) / (rad3 x : ℂ) * R - (x 1 : ℂ) / (rad3 x : ℂ) * T) := by
    rw [← hx,hlift]; rfl
  have c₁ : vecAvg Lz n k f x 1 = P * ((x 1 : ℂ) / (rad3 x : ℂ) * R + (x 0 : ℂ) / (rad3 x : ℂ) * T) := by
    rw [← hx,hlift]; rfl
  have hW : WfieldC (vecAvg Lz n k f) x = (rad3 x : ℂ) * (P * R) := by
    rw [WfieldC,c₀,c₁]
    field_simp
    linear_combination (P * R) * hab
  have hR : modeAvg Lz (compR_C f) n k x = P * R := modeAvg_phase Lz _ n k hr.1.ne'
  have hT : modeAvg Lz (compTheta_C f) n k x = P * T := modeAvg_phase Lz _ n k hr.1.ne'
  refine ⟨by rw [hW,hR],?_,?_⟩
  · rw [compR_C,ite_eq_right hr.1.ne',hW,hR]
    field_simp
  · rw [compTheta_C,ite_eq_right hr.1.ne',c₀,c₁,hT]
    field_simp
    linear_combination (P * T) * hab

lemma field_radius (f : Space3 → Space3C) : WfieldC f = fun y => (rad3 y : ℂ) * compR_C f y := by
  funext y
  unfold compR_C
  split_ifs with h
  · have h₀ : y 0 = 0 := abs_nonpos_iff.mp ((coord_rad 0 (by decide) y).trans_eq h)
    have h₁ : y 1 = 0 := abs_nonpos_iff.mp ((coord_rad 1 (by decide) y).trans_eq h)
    simp [WfieldC,h₀,h₁]
  · have hc : (rad3 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    field_simp

/-- The lift of the radial velocity commutes with the projection. -/
lemma vecAvg_lift (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k (liftField f) x = liftField (vecAvg Lz n k f) x := by
  filter_upwards [vecAvg_polar hf n k] with x hx
  have hc (α : Fin 3) (hα : α ≠ 2) : Frame.vector.comp (vecComp (liftField f)) α = fun _ => 0 := by
    funext y
    fin_cases α
    · simp [Frame.comp,Fin.sum_univ_three,Frame.vector,circ,vecComp,liftField,mkSpace3C]
    · simp [Frame.comp,Fin.sum_univ_three,Frame.vector,circ,vecComp,liftField,mkSpace3C]
    · exact absurd rfl hα
  have hz (m : ℤ) : modeAvg Lz (fun _ => (0 : ℂ)) m k x = 0 := by simp [modeAvg]
  have h₂ : compZ_C (liftField f) = fun y => (-2 : ℂ) * (rad3 y : ℂ) * compR_C f y := by
    funext y
    change (-2 : ℂ) * WfieldC f y = _
    rw [field_radius f]
    ring
  ext c
  fin_cases c
  · change vecAvg Lz n k (liftField f) x 0 = 0
    rw [vecAvg_apply,Fin.sum_univ_three,hc 0 (by decide),hc 1 (by decide),hz,hz]
    simp [circ]
  · change vecAvg Lz n k (liftField f) x 1 = 0
    rw [vecAvg_apply,Fin.sum_univ_three,hc 0 (by decide),hc 1 (by decide),hz,hz]
    simp [circ]
  · change vecAvg Lz n k (liftField f) x 2 = -2 * WfieldC (vecAvg Lz n k f) x
    rw [vecAvg_axial,h₂,radial_multiplier Lz (q := fun y => (-2 : ℂ) * (rad3 y : ℂ))
      (fun y θ z => by rw [radius_probe]),hx.1]
    ring

lemma modeAvg_three {a b c : Space3 → ℂ} (ha : MemLp a 2 (pipeMeasure Lz)) (hb : MemLp b 2 (pipeMeasure Lz))
    (hc : MemLp c 2 (pipeMeasure Lz)) (m k : ℤ) : ∀ᵐ x ∂pipeMeasure Lz,
      modeAvg Lz (fun y => a y + b y + c y) m k x = modeAvg Lz a m k x + modeAvg Lz b m k x + modeAvg Lz c m k x := by
  filter_upwards [modeAvg_linear ha hb 1 1 m k,modeAvg_linear (ha.add hb) hc 1 1 m k] with x h₁ h₂
  simp only [one_mul,Pi.add_apply] at h₁ h₂
  rw [h₂,show (a + b) = fun y => a y + b y from rfl,h₁]

lemma circ_contract (j l : Fin 3) :
    circ 0 j * circ 1 l + circ 1 j * circ 0 l + circ 2 j * circ 2 l = if j = l then 1 else 0 := by
  have h := halfRoot_square
  fin_cases j <;> fin_cases l <;> simp [circ,-Complex.ofReal_inv]
  · linear_combination 2 * h
  · linear_combination 2 * h - 2 * (halfRoot * halfRoot) * Complex.I_sq

lemma circ_pair (a b : Fin 3) : ∑ i, star (circ a i) * star (circ b i) =
    if (a,b) = (0,1) ∨ (a,b) = (1,0) ∨ (a,b) = (2,2) then 1 else 0 := by
  have h := halfRoot_square
  fin_cases a <;> fin_cases b <;> simp [circ,Fin.sum_univ_three,-Complex.ofReal_inv]
  · linear_combination (halfRoot * halfRoot) * Complex.I_sq
  · linear_combination 2 * h - (halfRoot * halfRoot) * Complex.I_sq
  · linear_combination 2 * h - (halfRoot * halfRoot) * Complex.I_sq
  · linear_combination (halfRoot * halfRoot) * Complex.I_sq

lemma trace_comp (T : Fin 3 × (Fin 3 × Fin 3) → Space3 → ℂ) (α : Fin 3) (y : Space3) :
    Frame.vector.comp (fun γ y => ∑ i, T (i,(i,γ)) y) α y =
      hessFrame.comp T (0,(1,α)) y + hessFrame.comp T (1,(0,α)) y + hessFrame.comp T (2,(2,α)) y := by
  have he (a b : Fin 3) : hessFrame.comp T (a,(b,α)) y =
      ∑ j, ∑ l, ∑ γ, circ a j * circ b l * (circ α γ * T (j,(l,γ)) y) := by
    simp only [Frame.comp,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun γ _ => by
      simp only [Frame.next,Frame.vector]
      ring
  rw [he,he,he,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have hj (j : Fin 3) : (∑ l, ∑ γ, circ 0 j * circ 1 l * (circ α γ * T (j,(l,γ)) y)) +
      (∑ l, ∑ γ, circ 1 j * circ 0 l * (circ α γ * T (j,(l,γ)) y)) +
      (∑ l, ∑ γ, circ 2 j * circ 2 l * (circ α γ * T (j,(l,γ)) y)) = ∑ γ, circ α γ * T (j,(j,γ)) y := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    have hl (l : Fin 3) : (∑ γ, circ 0 j * circ 1 l * (circ α γ * T (j,(l,γ)) y)) +
        (∑ γ, circ 1 j * circ 0 l * (circ α γ * T (j,(l,γ)) y)) +
        (∑ γ, circ 2 j * circ 2 l * (circ α γ * T (j,(l,γ)) y)) =
        if j = l then ∑ γ, circ α γ * T (j,(l,γ)) y else 0 := by
      rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← add_mul,← add_mul,circ_contract]
      split_ifs <;> simp
    simp_rw [hl]
    simp
  simp_rw [hj]
  rw [Finset.sum_comm]
  simp only [Frame.comp,Finset.mul_sum]
  rfl

/-- Contracting the two derivative indices commutes with projection. -/
lemma trace_avg {T : Fin 3 × (Fin 3 × Fin 3) → Space3 → ℂ} (hT : ∀ p, MemLp (T p) 2 (pipeMeasure Lz)) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, ∀ c, ∑ i, hessFrame.avg Lz n k T (i,(i,c)) x =
      Frame.vector.avg Lz n k (fun γ y => ∑ i, T (i,(i,γ)) y) c x := by
  have hm (p) := Frame.comp_mem (F := hessFrame) hT p
  filter_upwards [ae_all_iff.mpr fun α : Fin 3 => modeAvg_three (hm (0,(1,α))) (hm (1,(0,α))) (hm (2,(2,α))) (n + spin α) k]
    with x hx c
  let M : Fin 3 → Fin 3 → Fin 3 → ℂ := fun a b α => modeAvg Lz (hessFrame.comp T (a,(b,α))) (n + spin α + (spin a + spin b)) k x
  have hr (α : Fin 3) : modeAvg Lz (Frame.vector.comp (fun γ y => ∑ i, T (i,(i,γ)) y) α) (n + spin α) k x =
      M 0 1 α + M 1 0 α + M 2 2 α := by
    rw [show Frame.vector.comp (fun γ y => ∑ i, T (i,(i,γ)) y) α = _ from funext (trace_comp T α),hx α]
    simp [M,spin]
  have hl (i : Fin 3) : hessFrame.avg Lz n k T (i,(i,c)) x =
      ∑ a, ∑ b, ∑ α, star (circ a i) * star (circ b i) * (star (circ α c) * M a b α) := by
    simp only [Frame.avg,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun α _ => ?_
    have hw : n + hessFrame.w (a,(b,α)) = n + spin α + (spin a + spin b) := by
      simp only [Frame.next,Frame.vector]
      ring
    rw [hw,show hessFrame.C (a,(b,α)) (i,(i,c)) = circ a i * (circ b i * circ α c) from rfl,star_mul,star_mul]
    ring
  simp_rw [hl]
  have hswap : ∑ i, ∑ a, ∑ b, ∑ α, star (circ a i) * star (circ b i) * (star (circ α c) * M a b α) =
      ∑ a, ∑ b, (∑ i, star (circ a i) * star (circ b i)) * ∑ α, star (circ α c) * M a b α := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  simp_rw [circ_pair]
  change _ = ∑ α, star (circ α c) * modeAvg Lz (Frame.vector.comp (fun γ y => ∑ i, T (i,(i,γ)) y) α) (n + spin α) k x
  simp_rw [hr,mul_add,Finset.sum_add_distrib]
  simp [Fin.sum_univ_three (f := fun a : Fin 3 => ∑ b : Fin 3, _),Fin.sum_univ_three (f := fun b : Fin 3 => (if _ then (1 : ℂ) else 0) * _)]

end PipePoiseuille
