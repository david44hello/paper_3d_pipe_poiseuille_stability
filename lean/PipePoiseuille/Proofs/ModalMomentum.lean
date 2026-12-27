-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeTypes
public import PipePoiseuille.Proofs.RadialLinear

/-!
# Pressure equation and both physical radial equations

The proof uses the three velocity components, the divergence constraint
for velocity and its Laplacian, and the force components before projection.
The ordinary Laplacian of radial momentum plus twice the axial derivative
of axial momentum eliminates the pressure in the first equation.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology

variable {n : ℤ} {l ν : ℝ} {s : ℂ} {W U T Z R S B P D J : ℝ → ℂ}

private lemma differentiate_radial (h : ModalMomentum n l ν s W U T Z R S B P D J)
    (hw : C2rad W) (hu : C2rad U) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deriv R r = s * deriv W r - (ν : ℂ) * deriv U r +
        Complex.I * (l : ℂ) * deriv (profileTimes W) r + deriv (pressureFlux P) r ∧
    deltaHat n l R r = s * deltaHat n l W r - (ν : ℂ) * deltaHat n l U r +
        Complex.I * (l : ℂ) * deltaHat n l (profileTimes W) r + deltaHat n l (pressureFlux P) r := by
  let f := radialSum s W (-(ν : ℂ)) U
  let g := radialSum (Complex.I * (l : ℂ)) (profileTimes W) 1 (pressureFlux P)
  have he : ∀ r ∈ Ioo (0 : ℝ) 1, R r = radialSum 1 f 1 g r := by
    intro r hr
    rw [(h.2.2 r hr).2.2.1]
    unfold f g radialSum
    ring
  have hf : C2rad f := hw.linear hu _ _
  have hp : C2rad (pressureFlux P) := h.2.1
  have hg : C2rad g := hw.profile.linear hp _ _
  obtain ⟨hd,hl⟩ := radial_equal he n l hr
  rw [hf.dsum hg 1 1 hr] at hd
  rw [hf.lap_sum hg n l 1 1 hr] at hl
  unfold f g at hd hl
  rw [hw.dsum hu _ _ hr, hw.profile.dsum hp _ _ hr] at hd
  rw [hw.lap_sum hu _ _ _ _ hr, hw.profile.lap_sum hp _ _ _ _ hr] at hl
  exact ⟨hd.trans (by ring),hl.trans (by ring)⟩

theorem projected_pressure (h : ModalMomentum n l ν s W U T Z R S B P D J)
    (hw : C2rad W) (hu : C2rad U)
    (hdiv : ∀ r ∈ Ioo (0 : ℝ) 1,
      Complex.I * (n : ℂ) * T r = -deriv W r - Complex.I * (l : ℂ) * (r : ℂ) * Z r)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deltaHat n l P r = 4 * Complex.I * (l : ℂ) * W r + D r := by
  obtain ⟨_,_,_,hS,hB,hD,hJ⟩ := h.2.2 r hr
  have hd := (differentiate_radial h hw hu hr).1
  rw [profile_first (hw.diff hr)] at hd
  have hS' : Complex.I * (n : ℂ) * S r =
      (s + Complex.I * (l : ℂ) * (1 - (r : ℂ) ^ 2)) * (Complex.I * (n : ℂ) * T r) -
      (ν : ℂ) * (Complex.I * (n : ℂ) * J r) - (n : ℂ) ^ 2 / (r : ℂ) * P r := by
    rw [hS]
    unfold profileTimes
    linear_combination (n : ℂ) ^ 2 / (r : ℂ) * P r * Complex.I_sq
  rw [hdiv r hr, hJ] at hS'
  rw [hD, hd, hS', hB]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  unfold deltaHat profileTimes pressureFlux
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem modal_to_pressure {Y F₁ A G H : ℝ → ℂ}
    (hn : n ≠ 0) (hw : IsRadialStrongZero W) (hy : IsRadialStrongZero Y)
    (hu : IsRadialStrongZero U)
    (h : ModalMomentum n l ν s W U T Z R S B P D J)
    (hforce : LocalForcing n l R B D F₁ A G H)
    (hW : ∀ r ∈ Ioo (0 : ℝ) 1, deltaHat n l W r = Y r + (delta1Coeff n l r : ℂ) * deriv W r)
    (hZ : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (l : ℂ) * Z r = U r - deltaHat n l W r)
    (hdiv : ∀ r ∈ Ioo (0 : ℝ) 1,
      Complex.I * (n : ℂ) * T r = -deriv W r - Complex.I * (l : ℂ) * (r : ℂ) * Z r) :
    PressureSystem n l ν s W Y U F₁ A G H := by
  have hUw : C2rad U := hu.2.2.2.2
  have hWw : C2rad W := hw.2.2.2.2
  have hZw : C2rad Z := h.1
  have hy' (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : Y r = delta1 n l W r := by
    rw [delta1, hW r hr, add_sub_cancel_right]
  let Φ := fun r => 4 * Complex.I * (l : ℂ) * W r + D r
  have hP (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : deltaHat n l P r = Φ r :=
    projected_pressure h hWw hUw hdiv hr
  have hΔ (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      radialSum 1 U (-2 * Complex.I * (l : ℂ)) Z r = deltaHat n l W r := by
    unfold radialSum
    linear_combination -(hZ r hr)
  refine ⟨P,D,?_⟩
  intro r hr
  obtain ⟨hp,hd,_,_,hB,_,_⟩ := h.2.2 r hr
  obtain ⟨hA,hG,hH,hF⟩ := hforce r hr
  obtain ⟨hr₁,hr₂⟩ := differentiate_radial h hWw hUw hr
  refine ⟨hp,hd,hP r hr,hH,?_,?_⟩
  · have hfac := radial_factorization hn l hWw hy.2.2.2.2 hy' hΔ hr
    rw [hUw.lap_sum hZw n l _ _ hr] at hfac
    have hΦ : HasDerivAt Φ (4 * Complex.I * (l : ℂ) * deriv W r + deriv D r) r :=
      ((hWw.diff hr).hasDerivAt.const_mul _).add hd.hasDerivAt
    have hpressure := pressure_lap hn l hP hr hp hΦ.differentiableAt
    rw [hΦ.deriv] at hpressure
    rw [hF, hA, hr₂, profile_lap hn l hw hr, hpressure, hB, ← hfac, ← hΔ r hr]
    unfold radialSum profileTimes Φ
    linear_combination -2 * (l : ℂ) ^ 2 * P r * Complex.I_sq
  · rw [hA, hG, hr₁, hr₂, hy' r hr]
    unfold delta1
    ring

end PipePoiseuille
