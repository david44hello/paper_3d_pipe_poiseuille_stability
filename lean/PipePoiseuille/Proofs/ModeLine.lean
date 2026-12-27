-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeResolvent

/-!
# Smooth fields of one frequency on a radial line

A field of one angular and axial frequency is determined by its values on
the horizontal line through the axis. Its Cartesian derivatives there are
the radial expressions of the mode equations.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {F G : Space3 → ℂ} {V : Space3 → Space3C} {m n : ℤ} {l : ℝ}

/-- The point with signed radius r at angle and height zero. -/
def linePt (r : ℝ) : Space3 := cylPt r 0 0

lemma linePt_smul (r : ℝ) : linePt r = r • basis3 0 := by
  ext i
  fin_cases i <;> simp [linePt,cylPt,mkSpace3,basis3]

lemma linePt_zero (r : ℝ) : linePt r 0 = r := by simp [linePt,cylPt,mkSpace3]
lemma linePt_one (r : ℝ) : linePt r 1 = 0 := by simp [linePt,cylPt,mkSpace3]
lemma linePt_two (r : ℝ) : linePt r 2 = 0 := by simp [linePt,cylPt,mkSpace3]

lemma line_deriv (hF : ContDiff ℝ ∞ F) (r : ℝ) : HasDerivAt (fun t => F (linePt t)) (partial3 0 F (linePt r)) r := by
  have h : HasDerivAt linePt (basis3 0) r := by
    rw [show linePt = fun t => t • basis3 0 from funext linePt_smul]
    simpa using (hasDerivAt_id r).smul_const (basis3 0)
  exact ((hF.differentiable (by simp)) (linePt r)).hasFDerivAt.comp_hasDerivAt r h

lemma line_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun t => F (linePt t)) := by
  refine hF.comp ?_
  rw [show linePt = fun t => t • basis3 0 from funext linePt_smul]
  exact contDiff_id.smul contDiff_const

/-- Smooth fields multiplied by a character under rotations and axial shifts. -/
structure IsMode (m : ℤ) (l : ℝ) (F : Space3 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ F
  turn : ∀ x θ z, F (probe x θ z) = Complex.exp (Complex.I * ((m * θ + l * (z - x 2) : ℝ) : ℂ)) * F x

lemma probe_self (x : Space3) : probe x 0 (x 2) = x := by
  ext i
  fin_cases i <;> simp [probe,mkSpace3]

lemma modeAvg_mode {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (Lz : ℝ) (m k : ℤ) :
    IsMode m (axialWave Lz k) (modeAvg Lz φ m k) := by
  refine ⟨modeAvg_smooth hφ Lz m k,fun x θ z => ?_⟩
  obtain ⟨r,α,w,rfl⟩ : ∃ r α w, x = cylPt r α w := by
    obtain ⟨α,h⟩ := cyl_surjective x
    exact ⟨_,α,_,h⟩
  rw [probe_cyl,modeAvg_cyl,modeAvg_cyl,← mul_assoc,← Complex.exp_add,show cylPt r α w 2 = w by simp [cylPt,mkSpace3]]
  congr 2
  push_cast
  ring

lemma IsMode.const_mul (h : IsMode m l F) (c : ℂ) : IsMode m l (fun x => c * F x) :=
  ⟨contDiff_const.mul h.smooth,fun x θ z => by rw [h.turn]; ring⟩

lemma IsMode.angular (h : IsMode m l F) (x : Space3) : angularD F x = Complex.I * (m : ℂ) * F x := by
  have h₁ : HasDerivAt (fun t => F (probe x t (x 2))) (angularD F x) 0 := by
    have hd := ((h.smooth.differentiable (by simp)) (probe x 0 (x 2))).hasFDerivAt.comp_hasDerivAt 0 (probe_angle_deriv x 0 (x 2))
    refine hd.congr_deriv ?_
    rw [probe_self]
    simp [angularD,partial3]
  have h₂ : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((m * t + l * (x 2 - x 2) : ℝ) : ℂ)) * F x) (Complex.I * (m : ℂ) * F x) 0 := by
    have hr : HasDerivAt (fun t : ℝ => (m * t + l * (x 2 - x 2) : ℝ)) (m : ℝ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (m : ℝ)).add_const (l * (x 2 - x 2))
    refine (((hr.ofReal_comp.const_mul Complex.I).cexp).mul_const (F x)).congr_deriv ?_
    simp
  exact h₁.unique (by simpa only [h.turn] using h₂)

lemma IsMode.axial (h : IsMode m l F) (x : Space3) : partial3 2 F x = Complex.I * (l : ℂ) * F x := by
  have h₁ : HasDerivAt (fun t => F (probe x 0 t)) (partial3 2 F x) (x 2) := by
    have hd := ((h.smooth.differentiable (by simp)) (probe x 0 (x 2))).hasFDerivAt.comp_hasDerivAt (x 2) (probe_axial_deriv x 0 (x 2))
    rwa [probe_self] at hd
  have h₂ : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((m * 0 + l * (t - x 2) : ℝ) : ℂ)) * F x) (Complex.I * (l : ℂ) * F x) (x 2) := by
    have hr : HasDerivAt (fun t : ℝ => (m * 0 + l * (t - x 2) : ℝ)) l (x 2) := by
      simpa using (((hasDerivAt_id' (x 2)).sub_const (x 2)).const_mul l).const_add ((m : ℝ) * 0)
    refine (((hr.ofReal_comp.const_mul Complex.I).cexp).mul_const (F x)).congr_deriv ?_
    simp
  exact h₁.unique (by simpa only [h.turn] using h₂)

lemma IsMode.line_angular (h : IsMode m l F) (r : ℝ) :
    (r : ℂ) * partial3 1 F (linePt r) = Complex.I * (m : ℂ) * F (linePt r) := by
  have hh := h.angular (linePt r)
  rw [angularD,linePt_zero,linePt_one] at hh
  simpa using hh

lemma IsMode.line_second (h : IsMode m l F) (r : ℝ) :
    (r : ℂ) ^ 2 * partial3 1 (partial3 1 F) (linePt r) = (r : ℂ) * partial3 0 F (linePt r) - (m : ℂ) ^ 2 * F (linePt r) := by
  have hd (i : Fin 3) (x : Space3) : DifferentiableAt ℝ (partial3 i F) x := (partial_smooth h.smooth i).differentiable (by simp) x
  have hx (i : Fin 3) (x : Space3) : DifferentiableAt ℝ (fun y : Space3 => (y i : ℂ)) x := (real_cast_smooth (coord_smooth i)).differentiable (by simp) x
  have e₁ : partial3 1 (angularD F) (linePt r) = (r : ℂ) * partial3 1 (partial3 1 F) (linePt r) - partial3 0 F (linePt r) := by
    have hs : partial3 1 (angularD F) (linePt r) = partial3 1 (fun y => (y 0 : ℂ) * partial3 1 F y) (linePt r) -
        partial3 1 (fun y => (y 1 : ℂ) * partial3 0 F y) (linePt r) := by
      exact congrArg (fun A => A (basis3 1)) (((hx 0 (linePt r)).mul (hd 1 (linePt r))).hasFDerivAt.sub ((hx 1 (linePt r)).mul (hd 0 (linePt r))).hasFDerivAt).fderiv
    have hc (i j : Fin 3) : partial3 i (fun y : Space3 => (y j : ℂ)) (linePt r) = if i = j then 1 else 0 := by
      unfold partial3
      have hh := Complex.ofRealCLM.hasFDerivAt.comp (linePt r) (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).hasFDerivAt
      rw [show fderiv ℝ (fun y : Space3 => (y j : ℂ)) (linePt r) = _ from hh.fderiv]
      by_cases hij : i = j <;> simp [basis3,hij,eq_comm]
    rw [hs,product_partial (hx 0 _) (hd 1 _),product_partial (hx 1 _) (hd 0 _),hc,hc,linePt_zero,linePt_one]
    simp
  have e₂ : partial3 1 (angularD F) (linePt r) = Complex.I * (m : ℂ) * partial3 1 F (linePt r) := by
    rw [show angularD F = fun x => Complex.I * (m : ℂ) * F x from funext h.angular]
    unfold partial3
    rw [fderiv_const_mul (h.smooth.differentiable (by simp) _)]
    rfl
  have e₃ := h.line_angular r
  linear_combination (-(r : ℂ)) * e₁ + (r : ℂ) * e₂ + (Complex.I * (m : ℂ)) * e₃ + ((m : ℂ) ^ 2 * F (linePt r)) * Complex.I_sq

/-- The classical scalar Laplacian. -/
def lapS (F : Space3 → ℂ) (x : Space3) : ℂ := ∑ i : Fin 3, partial3 i (partial3 i F) x

lemma lapS_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (lapS F) :=
  ContDiff.sum fun i _ => partial_smooth (partial_smooth hF i) i

/-- The radial operator of a smooth profile, written with ordinary derivatives. -/
lemma deltaHat_formula {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (m : ℤ) (l : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deltaHat m l φ r = deriv (deriv φ) r + deriv φ r / (r : ℂ) - ((m : ℂ) ^ 2 / (r : ℂ) ^ 2 + (l : ℂ) ^ 2) * φ r := by
  have hd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h := (Complex.ofRealCLM.hasDerivAt (x := r)).mul (hd.differentiable (by simp) r).hasDerivAt
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  unfold deltaHat
  rw [show deriv (fun s : ℝ => (s : ℂ) * deriv φ s) r = _ from h.deriv]
  simp only [Complex.ofRealCLM_apply]
  push_cast
  field_simp
  ring

lemma line_deriv_two (hF : ContDiff ℝ ∞ F) (r : ℝ) :
    deriv (fun t => F (linePt t)) = (fun t => partial3 0 F (linePt t)) ∧
    deriv (deriv (fun t => F (linePt t))) r = partial3 0 (partial3 0 F) (linePt r) := by
  have h₁ : deriv (fun t => F (linePt t)) = fun t => partial3 0 F (linePt t) := funext fun t => (line_deriv hF t).deriv
  exact ⟨h₁,by rw [h₁]; exact (line_deriv (partial_smooth hF 0) r).deriv⟩

/-- The Laplacian of one frequency is the modal radial operator on the line. -/
theorem IsMode.lap (h : IsMode m l F) {r : ℝ} (hr : r ≠ 0) : lapS F (linePt r) = deltaHat m l (fun t => F (linePt t)) r := by
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  obtain ⟨h₁,h₂⟩ := line_deriv_two h.smooth r
  have h₃ : partial3 2 (partial3 2 F) (linePt r) = (Complex.I * (l : ℂ)) * (Complex.I * (l : ℂ) * F (linePt r)) := by
    rw [show partial3 2 F = fun x => Complex.I * (l : ℂ) * F x from funext h.axial]
    have hh := (h.const_mul (Complex.I * (l : ℂ))).axial (linePt r)
    exact hh
  have h₄ := h.line_second r
  rw [deltaHat_formula (line_smooth h.smooth) m l hr,h₂,h₁,lapS,Fin.sum_univ_three,h₃]
  have h₅ : partial3 1 (partial3 1 F) (linePt r) = partial3 0 F (linePt r) / (r : ℂ) - (m : ℂ) ^ 2 * F (linePt r) / (r : ℂ) ^ 2 := by
    field_simp
    linear_combination h₄
  rw [h₅]
  linear_combination ((l : ℂ) ^ 2 * F (linePt r)) * Complex.I_sq

/-- Values on the axis vanish unless the angular index is zero. -/
lemma IsMode.axis (h : IsMode m l F) (hm : m ≠ 0) : F (linePt 0) = 0 := by
  have hp : probe (linePt 0) (Real.pi / m) 0 = linePt 0 := by
    ext i
    fin_cases i <;> simp [probe,mkSpace3,linePt,cylPt]
  have ht := h.turn (linePt 0) (Real.pi / m) 0
  have hc : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [hp,linePt_two,mul_div_cancel₀ _ hc,sub_zero,mul_zero,add_zero,mul_comm Complex.I,Complex.exp_pi_mul_I] at ht
  linear_combination ht / 2

lemma IsMode.parity (h : IsMode m l F) (hm : m = 1 ∨ m = -1) (r : ℝ) : F (linePt (-r)) = -F (linePt r) := by
  have hp : probe (linePt r) Real.pi 0 = linePt (-r) := by
    ext i
    fin_cases i <;> simp [probe,mkSpace3,linePt,cylPt]
  have ht := h.turn (linePt r) Real.pi 0
  rw [hp,linePt_two,sub_zero,mul_zero,add_zero] at ht
  rw [ht]
  rcases hm with rfl | rfl
  · rw [show Complex.I * (((1 : ℤ) * Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by push_cast; ring,Complex.exp_pi_mul_I]
    ring
  · rw [show Complex.I * (((-1 : ℤ) * Real.pi : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num

/-- Velocity fields whose circular components have the shifted frequencies. -/
structure VecMode (n : ℤ) (l : ℝ) (V : Space3 → Space3C) : Prop where
  plus : IsMode (n + 1) l (fun x => V x 0 + Complex.I * V x 1)
  minus : IsMode (n - 1) l (fun x => V x 0 - Complex.I * V x 1)
  axial : IsMode n l (fun x => V x 2)

lemma vecAvg_mode {f : Space3 → Space3C} (hf : ContDiff ℝ ∞ f) (Lz : ℝ) (n k : ℤ) :
    VecMode n (axialWave Lz k) (vecAvg Lz n k f) := by
  have hg (α : Fin 3) : Frame.vector.comp (vecComp (vecAvg Lz n k f)) α = modeAvg Lz (Frame.vector.comp (vecComp f) α) (n + spin α) k := by
    funext y
    exact Frame.vector.coinverse (fun β => modeAvg Lz (Frame.vector.comp (vecComp f) β) (n + spin β) k y) α
  have hm (α : Fin 3) := modeAvg_mode (frame_smooth hf α) Lz (n + spin α) k
  refine ⟨?_,?_,?_⟩
  · have h := (hm 0).const_mul (2 * halfRoot)
    rw [← hg] at h
    have e : (fun x => vecAvg Lz n k f x 0 + Complex.I * vecAvg Lz n k f x 1) =
        fun x => 2 * halfRoot * Frame.vector.comp (vecComp (vecAvg Lz n k f)) 0 x := by
      funext x
      rw [frame_zero]
      linear_combination (-2 * (vecAvg Lz n k f x 0 + Complex.I * vecAvg Lz n k f x 1)) * halfRoot_square
    rw [e]
    exact h
  · have h := (hm 1).const_mul (2 * halfRoot)
    rw [← hg] at h
    have e : (fun x => vecAvg Lz n k f x 0 - Complex.I * vecAvg Lz n k f x 1) =
        fun x => 2 * halfRoot * Frame.vector.comp (vecComp (vecAvg Lz n k f)) 1 x := by
      funext x
      rw [frame_one]
      linear_combination (-2 * (vecAvg Lz n k f x 0 - Complex.I * vecAvg Lz n k f x 1)) * halfRoot_square
    rw [e]
    exact h
  · have h := hm 2
    rw [← hg,show n + spin 2 = n from add_zero n] at h
    rwa [show Frame.vector.comp (vecComp (vecAvg Lz n k f)) 2 = fun x => vecAvg Lz n k f x 2 from funext (frame_two _)] at h

lemma partial_combine (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (c : ℂ) (i : Fin 3) (x : Space3) :
    partial3 i (fun y => F y + c * G y) x = partial3 i F x + c * partial3 i G x := by
  unfold partial3
  rw [fderiv_fun_add (hF.differentiable (by simp) x) ((hG.differentiable (by simp) x).const_mul c),fderiv_const_mul (hG.differentiable (by simp) x)]
  rfl

lemma lapS_combine (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (c : ℂ) (x : Space3) :
    lapS (fun y => F y + c * G y) x = lapS F x + c * lapS G x := by
  unfold lapS
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show partial3 i (fun y => F y + c * G y) = fun y => partial3 i F y + c * partial3 i G y from funext (partial_combine hF hG c i)]
  exact partial_combine (partial_smooth hF i) (partial_smooth hG i) c i x

namespace VecMode
variable (h : VecMode n l V)
include h

lemma smooth_zero : ContDiff ℝ ∞ (fun x => V x 0) := by
  have hs := contDiff_const (c := (1 / 2 : ℂ)) |>.mul (h.plus.smooth.add h.minus.smooth)
  rw [show (fun x => V x 0) = fun x => (1 / 2 : ℂ) * ((V x 0 + Complex.I * V x 1) + (V x 0 - Complex.I * V x 1)) from funext fun x => by ring]
  exact hs

lemma smooth_one : ContDiff ℝ ∞ (fun x => V x 1) := by
  have hs := contDiff_const (c := (-Complex.I / 2 : ℂ)) |>.mul (h.plus.smooth.sub h.minus.smooth)
  rw [show (fun x => V x 1) = fun x => (-Complex.I / 2 : ℂ) * ((V x 0 + Complex.I * V x 1) - (V x 0 - Complex.I * V x 1)) from
    funext fun x => by linear_combination V x 1 * Complex.I_sq]
  exact hs

lemma smooth_two : ContDiff ℝ ∞ (fun x => V x 2) := h.axial.smooth

/-- Laplacian of a vector mode in the radial, angular and axial directions. -/
theorem lap {r : ℝ} (hr : r ≠ 0) :
    lapS (fun x => V x 0) (linePt r) = lapRadial n l (fun t => V (linePt t) 0) (fun t => V (linePt t) 1) r ∧
    lapS (fun x => V x 1) (linePt r) = deltaHat n l (fun t => V (linePt t) 1) r -
      (V (linePt r) 1 - 2 * Complex.I * (n : ℂ) * V (linePt r) 0) / (r : ℂ) ^ 2 ∧
    lapS (fun x => V x 2) (linePt r) = deltaHat n l (fun t => V (linePt t) 2) r := by
  have h₀ := h.smooth_zero
  have h₁ := h.smooth_one
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsum (c : ℂ) : deriv (fun t => V (linePt t) 0 + c * V (linePt t) 1) = fun t => partial3 0 (fun x => V x 0) (linePt t) + c * partial3 0 (fun x => V x 1) (linePt t) :=
    funext fun t => ((line_deriv h₀ t).add ((line_deriv h₁ t).const_mul c)).deriv
  have hsum₂ (c : ℂ) : deriv (deriv (fun t => V (linePt t) 0 + c * V (linePt t) 1)) r =
      partial3 0 (partial3 0 (fun x => V x 0)) (linePt r) + c * partial3 0 (partial3 0 (fun x => V x 1)) (linePt r) := by
    rw [hsum]
    exact ((line_deriv (partial_smooth h₀ 0) r).add ((line_deriv (partial_smooth h₁ 0) r).const_mul c)).deriv
  have hp := h.plus.lap hr
  have hq := h.minus.lap hr
  have hq' : (fun x => V x 0 - Complex.I * V x 1) = fun x => V x 0 + (-Complex.I) * V x 1 := funext fun x => by ring
  have hq'' : (fun t => V (linePt t) 0 - Complex.I * V (linePt t) 1) = fun t => V (linePt t) 0 + (-Complex.I) * V (linePt t) 1 := funext fun x => by ring
  rw [hq',hq''] at hq
  rw [lapS_combine h₀ h₁,deltaHat_formula ((line_smooth h₀).add (contDiff_const.mul (line_smooth h₁))) _ _ hr,hsum₂,hsum] at hp hq
  obtain ⟨d₀,e₀⟩ := line_deriv_two h₀ r
  obtain ⟨d₁,e₁⟩ := line_deriv_two h₁ r
  refine ⟨?_,?_,h.axial.lap hr⟩
  · rw [lapRadial,deltaHat_formula (line_smooth h₀) _ _ hr,e₀,d₀]
    push_cast at hp hq
    linear_combination hp / 2 + hq / 2
  · rw [deltaHat_formula (line_smooth h₁) _ _ hr,e₁,d₁]
    push_cast at hp hq
    linear_combination (-Complex.I / 2) * (hp - hq) + (lapS (fun x => V x 1) (linePt r) - (partial3 0 (partial3 0 fun x => V x 1) (linePt r) +
      partial3 0 (fun x => V x 1) (linePt r) / (r : ℂ) - (((n : ℂ) ^ 2 + 1) / (r : ℂ) ^ 2 + (l : ℂ) ^ 2) * V (linePt r) 1)) * Complex.I_sq

/-- Divergence of a vector mode on the line. -/
theorem div (r : ℝ) : (r : ℂ) * div3C V (linePt r) = (r : ℂ) * deriv (fun t => V (linePt t) 0) r + V (linePt r) 0 +
    Complex.I * (n : ℂ) * V (linePt r) 1 + Complex.I * (l : ℂ) * (r : ℂ) * V (linePt r) 2 := by
  have h₀ := h.smooth_zero
  have h₁ := h.smooth_one
  have hp := h.plus.line_angular r
  have hq := h.minus.line_angular r
  have hq' : (fun x => V x 0 - Complex.I * V x 1) = fun x => V x 0 + (-Complex.I) * V x 1 := funext fun x => by ring
  rw [hq'] at hq
  rw [partial_combine h₀ h₁] at hp hq
  rw [div3C,Fin.sum_univ_three,(line_deriv h₀ r).deriv,h.axial.axial]
  push_cast at hp hq
  linear_combination (-Complex.I / 2) * (hp - hq) + ((r : ℂ) * partial3 1 (fun y => V y 1) (linePt r) - V (linePt r) 0 - Complex.I * n * V (linePt r) 1) * Complex.I_sq

end VecMode

end PipePoiseuille
