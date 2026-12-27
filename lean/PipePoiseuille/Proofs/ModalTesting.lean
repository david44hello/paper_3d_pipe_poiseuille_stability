-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeTypes
public import PipePoiseuille.Proofs.Section2Algebra

/-!
# Kinematic coercivity and the energy estimate for each mode

Cartesian circular components shift the angular index by one in either
direction. The minimum of the three angular energies controls all
components simultaneously, including the axisymmetric case.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

private lemma shifted_norm {Lz : ℝ} (k : ℝ) (x : PipeScalar Lz) :
    ‖(Complex.I * (k : ℂ)) • x‖ ^ 2 = k ^ 2 * ‖x‖ ^ 2 := by
  simp [norm_smul, mul_pow, sq_abs]

theorem modal_coercivity {Lz ν l : ℝ} {s : ℂ} {n : ℤ} (w : ModalTest Lz ν l s n) :
    modeKappa n l ^ 2 * ‖w.w‖ ^ 2 ≤ w.G ^ 2 := by
  let p := w.x + Complex.I • w.y
  let m := w.x - Complex.I • w.y
  have hid : ‖p‖ ^ 2 + ‖m‖ ^ 2 = 2 * ‖w.x‖ ^ 2 + 2 * ‖w.y‖ ^ 2 := by
    simpa [p, m, norm_smul, mul_add] using parallelogram_law_with_norm ℂ w.x (Complex.I • w.y)
  have hder := w.derivatives
  have hℓ : ‖(Complex.I * (l : ℂ)) • w.w‖ ^ 2 = l ^ 2 * ‖w.w‖ ^ 2 := by
    simp [norm_smul, mul_pow, sq_abs]
  rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      shifted_norm, shifted_norm, hℓ] at hder
  have hz : ‖(Complex.I * (n : ℂ)) • w.z‖ ^ 2 = (n : ℝ) ^ 2 * ‖w.z‖ ^ 2 := by
    simpa using shifted_norm (n : ℝ) w.z
  rw [hz] at hder
  let d := (max ((|n| : ℝ) - 1) 0) ^ 2
  have hp : d ≤ ((n : ℝ) + 1) ^ 2 := (lemma_2_1_min_sq n).ge.trans (min_le_left _ _)
  have hm : d ≤ ((n : ℝ) - 1) ^ 2 := (lemma_2_1_min_sq n).ge.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hn : d ≤ (n : ℝ) ^ 2 := (lemma_2_1_min_sq n).ge.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ : modeKappa n l ^ 2 = d + l ^ 2 := Real.sq_sqrt (by positivity)
  rw [hκ]
  have hxyz : ‖w.w‖ ^ 2 = (‖p‖ ^ 2 + ‖m‖ ^ 2) / 2 + ‖w.z‖ ^ 2 := by
    rw [w.components, hid]; ring
  change (((n : ℝ) + 1) ^ 2 * ‖p‖ ^ 2 + ((n : ℝ) - 1) ^ 2 * ‖m‖ ^ 2) / 2 +
    (n : ℝ) ^ 2 * ‖w.z‖ ^ 2 + l ^ 2 * ‖w.w‖ ^ 2 ≤ w.G ^ 2 at hder
  linarith only [hder, mul_le_mul_of_nonneg_right hp (sq_nonneg ‖p‖),
    mul_le_mul_of_nonneg_right hm (sq_nonneg ‖m‖), mul_le_mul_of_nonneg_right hn (sq_nonneg ‖w.z‖),
    congrArg (fun x => d * x) hxyz]

theorem modal_energy_identity {Lz ν l : ℝ} {s : ℂ} {n : ℤ} (w : ModalTest Lz ν l s n) :
    s.re * ‖w.w‖ ^ 2 + ν * w.G ^ 2 = 2 * (inner ℂ w.z w.rwᵣ).re + (inner ℂ w.w w.f).re := by
  have h := congrArg (fun y => (inner ℂ w.w y).re) w.momentum
  have he : inner ℂ w.w w.w = (‖w.w‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  simp only [inner_add_right, inner_sub_right, inner_smul_right, w.axial, w.pressure, he,
    ← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.re_ofNat, Complex.im_ofNat, w.green, w.skew] at h
  linarith only [h]

theorem modal_energy {Lz ν l : ℝ} {s : ℂ} {n : ℤ} {U F R Z : ℝ}
    (h : ModalTesting Lz ν l s n U F R Z) :
    ∃ G : ℝ, 0 ≤ G ∧ modeKappa n l ^ 2 * U ^ 2 ≤ G ^ 2 ∧
      s.re * U ^ 2 + ν * G ^ 2 ≤ 2 * R * Z + F * U := by
  obtain ⟨w,hg,rfl,rfl,hr,rfl⟩ := h
  refine ⟨w.G,hg,modal_coercivity w,?_⟩
  rw [modal_energy_identity]
  have h1 := ((Complex.re_le_norm _).trans (norm_inner_le_norm w.z w.rwᵣ)).trans
    (mul_le_mul_of_nonneg_left hr (norm_nonneg w.z))
  have h2 := (Complex.re_le_norm _).trans (norm_inner_le_norm w.w w.f)
  linarith only [h1,h2]

end PipePoiseuille
