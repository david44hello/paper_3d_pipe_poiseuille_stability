-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeSystem

/-!
# Component equations and force derivatives for smooth data

The values on the radial line satisfy the component momentum equations,
the divergence relations and all regularity conditions at the axis and
at the wall. This proves the modal differential identities of Section 2
from a smooth velocity and pressure.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz ν l C : ℝ} {s : ℂ} {f u U V g : Space3 → Space3C} {P Q : Space3 → ℂ} {n : ℤ}

/-- A component of a vector field along the line. -/
abbrev lineC (V : Space3 → Space3C) (c : Fin 3) (r : ℝ) : ℂ := V (linePt r) c

lemma lineC_smooth (h : VecMode n l V) (c : Fin 3) : ContDiff ℝ ∞ (lineC V c) := line_smooth (h.smooth_comp c)

lemma lineC_deriv (h : VecMode n l V) (c : Fin 3) (r : ℝ) : deriv (lineC V c) r = partial3 0 (fun x => V x c) (linePt r) :=
  (line_deriv (h.smooth_comp c) r).deriv

lemma div_smooth (h : VecMode n l V) : ContDiff ℝ ∞ (div3C V) := ContDiff.sum fun i _ => partial_smooth (h.smooth_comp i) i

namespace ModeSystem
variable (h : ModeSystem n l ν s V g Q)
include h

lemma flat (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : flatDiv n l (lineC V 0) (lineC V 1) (lineC V 2) r = 0 := by
  have hd := h.velocity.div r
  rw [h.div r hr,mul_zero] at hd
  exact hd.symm

/-- The radial moment equation up to the wall. -/
lemma moment (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : deltaHat n l (radialMoment (lineC V 0)) r =
    (r : ℂ) * lapS (fun x => V x 0) (linePt r) - 2 * Complex.I * (l : ℂ) * lineC V 2 r := by
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have h₁ := moment_lap (n := n) (l := l) (lineC_smooth h.velocity 0) (lineC V 1) hr.1.ne'
  have h₂ := h.flat r ⟨hr.1.le,hr.2⟩
  rw [(h.velocity.lap hr.1.ne').1]
  unfold flatDiv at h₂
  have h₃ : deriv (lineC V 0) r + (lineC V 0 r + Complex.I * (n : ℂ) * lineC V 1 r) / (r : ℂ) = -(Complex.I * (l : ℂ) * lineC V 2 r) := by
    field_simp
    linear_combination h₂
  rw [h₃] at h₁
  linear_combination -h₁

/-- The vector Laplacian satisfies the divergence relation on the open interval. -/
lemma lap_div (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : Complex.I * (n : ℂ) * lapS (fun x => V x 1) (linePt r) =
    -deriv (fun t : ℝ => (t : ℂ) * lapS (fun x => V x 0) (linePt t)) r - Complex.I * (l : ℂ) * (r : ℂ) * deltaHat n l (lineC V 2) r := by
  have h₁ := lap_divergence (lineC_smooth h.velocity 0) (lineC_smooth h.velocity 1) (lineC_smooth h.velocity 2)
    (fun t ht => h.flat t (Ioo_subset_Icc_self ht)) hr
  have he : (fun t : ℝ => (t : ℂ) * lapS (fun x => V x 0) (linePt t)) =ᶠ[𝓝 r] fun t => (t : ℂ) * lapRadial n l (lineC V 0) (lineC V 1) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [(h.velocity.lap hx.1.ne').1]
  rw [he.deriv_eq,(h.velocity.lap hr.1.ne').2.1]
  exact h₁

end ModeSystem

lemma drift_smooth (hn : n ≠ 0) (l : ℝ) : ContDiff ℝ ∞ (fun r => (delta1Coeff n l r : ℂ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn; positivity
  apply real_cast_smooth
  unfold delta1Coeff
  exact ContDiff.div (by fun_prop) (by fun_prop) fun r => by positivity

lemma denominator_continuous (hn : n ≠ 0) (l : ℝ) : Continuous (fun r : ℝ => 2 * (n : ℂ) ^ 2 / angularDenom n l r) := by
  refine continuous_const.div (by unfold angularDenom; fun_prop) fun r => ?_
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn; positivity
  have he : angularDenom n l r = (((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) : ℂ) := by unfold angularDenom; push_cast; rfl
  rw [he]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma three_square (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h₁ := norm_add₃_le (a := a) (b := b) (c := c)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  linarith only [h₂,sq_nonneg (‖a‖ - ‖b‖),sq_nonneg (‖b‖ - ‖c‖),sq_nonneg (‖a‖ - ‖c‖)]

/-- Three distinct entries of a finite family of squares. -/
lemma three_entries {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ → ℂ) {i j k : κ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ‖a i + a j + a k‖ ^ 2 ≤ 3 * ∑ p, ‖a p‖ ^ 2 := by
  refine (three_square _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j,k} : Finset κ)) fun p _ _ => sq_nonneg ‖a p‖
  rwa [Finset.sum_insert (by simp [hij,hik]),Finset.sum_insert (by simp [hjk]),Finset.sum_singleton,← add_assoc] at h

lemma one_entry {κ : Type} [Fintype κ] (a : κ → ℂ) (i : κ) : ‖a i‖ ^ 2 ≤ ∑ p, ‖a p‖ ^ 2 :=
  Finset.single_le_sum (f := fun p => ‖a p‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Radial norm of the square root of a continuous energy. -/
lemma root_energy {E : ℝ → ℝ} (hE : Continuous E) (h₀ : ∀ r, 0 ≤ E r) : RadialL2 (fun r => ((Real.sqrt (E r) : ℝ) : ℂ)) ∧
    radL2Norm (fun r => ((Real.sqrt (E r) : ℝ) : ℂ)) ^ 2 = ∫ r in Ioo (0 : ℝ) 1, E r * r ∧
    ∀ r, ‖((Real.sqrt (E r) : ℝ) : ℂ)‖ ^ 2 = E r := by
  have hs (r : ℝ) : ‖((Real.sqrt (E r) : ℝ) : ℂ)‖ ^ 2 = E r := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (h₀ r)]
  refine ⟨radialL2_smooth (Complex.continuous_ofReal.comp hE.sqrt),?_,hs⟩
  rw [radL2Norm,Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg (sq_nonneg _) hr.1.le)]
  simp only [hs]

lemma norm_of_square {a b : ℂ} {E : ℝ} (hb : ‖b‖ ^ 2 = E) (ha : ‖a‖ ^ 2 ≤ E) : ‖a‖ ≤ ‖b‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ha.trans_eq hb.symm)

/-- Modal differential identities for a nonzero angular frequency. -/
theorem nonaxis_modes (hL : 0 < Lz) (hC : 16 ≤ C) (hf : IsSmoothPeriodicPipe Lz f) (hU : ContDiff ℝ ∞ U) (hu : ∀ x, radSq3 x ≤ 1 → U x = u x)
    {k : ℤ} (hn : n ≠ 0) (h : ModeSystem n (axialWave Lz k) ν s (vecAvg Lz n k U) (vecAvg Lz n k f) Q) :
    let l := axialWave Lz k
    ∃ (W W1 U F1 F2 F2_lap d_r_rf F2_div : ℝ → ℂ),
            (RadialL2 F1 ∧ RadialL2 F2 ∧ IsRadialStrongZero W ∧ IsRadialStrongZero W1 ∧ IsRadialStrongZero U ∧
             IsRadialBoundedCont (fun r => W r / (r : ℂ)) ∧ IsRadialBoundedCont (deltaHat n l W) ∧
             IsRadialBoundedCont (modeHatR Lz u n k) ∧ IsRadialBoundedCont (modeHatZ Lz u n k) ∧
             IsRadialBoundedCont (modeHatTheta Lz u n k) ∧ IsRadialBoundedCont F2_lap ∧
             IsRadialBoundedCont d_r_rf ∧ IsRadialBoundedCont F2_div) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, F2 r = F2_lap r - (delta1Coeff n l r : ℂ) * d_r_rf r - F2_div r) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, modeHatR Lz u n k r = W r / (r : ℂ) ∧
               deltaHat n l W r = W1 r + (delta1Coeff n l r : ℂ) * deriv W r ∧
               2 * Complex.I * (l : ℂ) * modeHatZ Lz u n k r = U r - deltaHat n l W r ∧
               Complex.I * (n : ℂ) * modeHatTheta Lz u n k r = -deriv W r - Complex.I * (l : ℂ) * (r : ℂ) * modeHatZ Lz u n k r) ∧
            ∃ P D J : ℝ → ℂ, ModalMomentum n l ν s W U (modeHatTheta Lz u n k) (modeHatZ Lz u n k)
              (radialMoment (modeHatR Lz f n k)) (modeHatTheta Lz f n k) (modeHatZ Lz f n k) P D J ∧
              LocalForcing n l (radialMoment (modeHatR Lz f n k)) (modeHatZ Lz f n k) D F1 F2_lap d_r_rf F2_div ∧
              ModeDerivatives n l C (modeNormH2 Lz f n k)
                (modeHatR Lz f n k) (modeHatTheta Lz f n k) (modeHatZ Lz f n k) D := by
  intro l
  set V := vecAvg Lz n k U with hV
  set g := vecAvg Lz n k f with hg
  have hu' := (line_hats (Lz := Lz) hU hu n k).1
  have hf' := (line_hats (Lz := Lz) hf.1 (fun _ _ => rfl) n k).1
  have ur (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : modeHatR Lz u n k r = lineC V 0 r := (hu' r hr).2.2.1
  have ut (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : modeHatTheta Lz u n k r = lineC V 1 r := (hu' r hr).2.2.2.1
  have uz (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : modeHatZ Lz u n k r = lineC V 2 r := (hu' r hr).2.2.2.2
  have fr (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : modeHatR Lz f n k r = lineC g 0 r := (hf' r (Ioo_subset_Ioc_self hr)).2.2.1
  have ft (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : modeHatTheta Lz f n k r = lineC g 1 r := (hf' r (Ioo_subset_Ioc_self hr)).2.2.2.1
  have fz (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : modeHatZ Lz f n k r = lineC g 2 r := (hf' r (Ioo_subset_Ioc_self hr)).2.2.2.2
  have fm (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : radialMoment (modeHatR Lz f n k) r = radialMoment (lineC g 0) r := by
    unfold radialMoment
    rw [fr r hr]
  have sV := lineC_smooth h.velocity
  have sg := lineC_smooth h.force
  have sL (c : Fin 3) : ContDiff ℝ ∞ (fun t => lapS (fun x => V x c) (linePt t)) := line_smooth (lapS_smooth (h.velocity.smooth_comp c))
  have sG : ContDiff ℝ ∞ (fun t => lapS (fun x => g x 0) (linePt t)) := line_smooth (lapS_smooth (h.force.smooth_comp 0))
  have sD : ContDiff ℝ ∞ (fun t => div3C g (linePt t)) := line_smooth (div_smooth h.force)
  have sQ : ContDiff ℝ ∞ (fun t => Q (linePt t)) := line_smooth h.pressure.smooth
  have sW := moment_smooth (sV 0)
  have sδ := drift_smooth hn l
  have sr := radius_smooth
  let W := radialMoment (lineC V 0)
  let Y : ℝ → ℂ := fun t => (t : ℂ) * lapS (fun x => V x 0) (linePt t)
  let W₁ : ℝ → ℂ := fun t => Y t - 2 * Complex.I * (l : ℂ) * lineC V 2 t - (delta1Coeff n l t : ℂ) * deriv W t
  let D : ℝ → ℂ := fun t => div3C g (linePt t)
  let A : ℝ → ℂ := fun t => (t : ℂ) * lapS (fun x => g x 0) (linePt t) + 2 * (D t - Complex.I * (l : ℂ) * lineC g 2 t)
  let G : ℝ → ℂ := deriv (radialMoment (lineC g 0))
  let H : ℝ → ℂ := fun t => (t : ℂ) * deriv D t + 2 * (n : ℂ) ^ 2 / angularDenom n l t * D t
  let F₁ : ℝ → ℂ := fun t => (t : ℂ) * lapS (fun x => g x 0) (linePt t) - (t : ℂ) * deriv D t
  let F₂ : ℝ → ℂ := fun t => A t - (delta1Coeff n l t : ℂ) * G t - H t
  have sY : ContDiff ℝ ∞ Y := sr.mul (sL 0)
  have sW₁ : ContDiff ℝ ∞ W₁ := (sY.sub (contDiff_const.mul (sV 2))).sub (sδ.mul (smooth_deriv sW))
  have cA : Continuous A := ((sr.mul sG).add (contDiff_const.mul (sD.sub (contDiff_const.mul (sg 2))))).continuous
  have cG : Continuous G := (smooth_deriv (moment_smooth (sg 0))).continuous
  have cH : Continuous H := (sr.mul (smooth_deriv sD)).continuous.add ((denominator_continuous hn l).mul sD.continuous)
  have cF₁ : Continuous F₁ := ((sr.mul sG).sub (sr.mul (smooth_deriv sD))).continuous
  have cF₂ : Continuous F₂ := (cA.sub (sδ.continuous.mul cG)).sub cH
  have hz₂ : lineC V 2 0 = 0 := h.velocity.axial.axis hn
  have hW₀ : W 0 = 0 := by simp [W,radialMoment]
  have hY₀ : Y 0 = 0 := by simp [Y]
  have hW₁₀ : W₁ 0 = 0 := by
    have hδ₀ : delta1Coeff n l 0 = 0 := by simp [delta1Coeff]
    simp only [W₁,hY₀,hz₂,hδ₀,Complex.ofReal_zero]
    ring
  have hmom (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : deltaHat n l W r = Y r - 2 * Complex.I * (l : ℂ) * lineC V 2 r := h.moment r hr
  have hdiv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : D r = (deriv (radialMoment (lineC g 0)) r + Complex.I * (n : ℂ) * lineC g 1 r) / (r : ℂ) +
      Complex.I * (l : ℂ) * lineC g 2 r := by
    have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hh := h.force.div r
    rw [moment_deriv (sg 0)]
    field_simp
    linear_combination hh
  have hfl (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : deltaHat n l (radialMoment (lineC g 0)) r = A r := by
    have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have h₁ := moment_lap (n := n) (l := l) (sg 0) (lineC g 1) hr.1.ne'
    have h₂ := hdiv r hr
    rw [moment_deriv (sg 0)] at h₂
    have h₃ : deriv (lineC g 0) r + (lineC g 0 r + Complex.I * (n : ℂ) * lineC g 1 r) / (r : ℂ) = D r - Complex.I * (l : ℂ) * lineC g 2 r := by
      rw [h₂]
      field_simp
      ring
    rw [h₃,← (h.force.lap hr.1.ne').1] at h₁
    unfold A
    linear_combination -h₁
  refine ⟨W,W₁,Y,F₁,F₂,A,G,H,⟨radialL2_smooth cF₁,radialL2_smooth cF₂,strong_smooth sW hW₀,strong_smooth sW₁ hW₁₀,strong_smooth sY hY₀,
    bounded_congr (bounded_smooth (sV 0).continuous) fun r hr => ?_,
    bounded_congr (bounded_smooth (sY.sub (contDiff_const.mul (sV 2))).continuous) hmom,
    bounded_congr (bounded_smooth (sV 0).continuous) ur,bounded_congr (bounded_smooth (sV 2).continuous) uz,
    bounded_congr (bounded_smooth (sV 1).continuous) ut,bounded_smooth cA,bounded_smooth cG,bounded_smooth cH⟩,fun _ _ => rfl,fun r hr => ?_,
    fun t => Q (linePt t),D,fun t => lapS (fun x => V x 1) (linePt t),⟨?_,?_,fun r hr => ?_⟩,fun r hr => ?_,?_⟩
  · have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    exact mul_div_cancel_left₀ _ hc
  · have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hr' := Ioo_subset_Ioc_self hr
    rw [ur r hr',ut r hr',uz r hr',hmom r hr']
    refine ⟨(mul_div_cancel_left₀ _ hc).symm,?_,by ring,?_⟩
    · unfold W₁
      ring
    · have h₁ := h.flat r (Ioo_subset_Icc_self hr)
      unfold flatDiv at h₁
      rw [show deriv W r = lineC V 0 r + (r : ℂ) * deriv (lineC V 0) r from congrFun (moment_deriv (sV 0)) r]
      linear_combination h₁
  · exact (smooth_two (sV 2)).contDiffOn.congr fun r hr => uz r (Ioo_subset_Ioc_self hr)
  · exact (smooth_two (sr.mul (smooth_deriv sQ))).contDiffOn
  · have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hr' := Ioo_subset_Ioc_self hr
    have hi := Ioo_subset_Icc_self hr
    have eZ := (radial_equal (fun x hx => uz x (Ioo_subset_Ioc_self hx)) n l hr).2
    have eM := (radial_equal fm n l hr).1
    have eQ : deriv (fun t => Q (linePt t)) r = partial3 0 Q (linePt r) := (line_deriv h.pressure.smooth r).deriv
    have eA : partial3 1 Q (linePt r) = Complex.I * (n : ℂ) / (r : ℂ) * Q (linePt r) := by
      field_simp
      linear_combination h.pressure.line_angular r
    have h₀ := h.radial r hi
    have h₁ := h.angular r hi
    have h₂ := h.axial r hi
    rw [(h.velocity.lap hr.1.ne').2.2,h.pressure.axial] at h₂
    refine ⟨sQ.differentiable (by simp) r,sD.differentiable (by simp) r,?_,?_,?_,?_,?_⟩
    · rw [fm r hr]
      simp only [radialMoment,pressureFlux,profileTimes,eQ,W,Y]
      linear_combination (-(r : ℂ)) * h₀
    · rw [ft r hr,ut r hr',← eA]
      unfold profileTimes
      rw [ut r hr']
      linear_combination -h₁
    · rw [fz r hr,uz r hr',eZ]
      unfold profileTimes
      rw [uz r hr']
      simp only [W,radialMoment]
      linear_combination -h₂
    · rw [eM,ft r hr,fz r hr]
      exact hdiv r hr
    · rw [eZ]
      exact h.lap_div r hr
  · have eM := radial_equal fm n l hr
    refine ⟨(hfl r hr).symm.trans eM.2.symm,eM.1.symm,rfl,?_⟩
    rw [fz r hr]
    simp only [F₁,A]
    ring
  · obtain ⟨E₁,E₂,c₁,c₂,p₁,p₂,_,hE,hv⟩ := mode_energies hL hf n k
    let E : ℝ → ℝ := fun r => 3 * (E₁ r + E₂ r)
    have cE : Continuous E := continuous_const.mul (c₁.add c₂)
    have pE (r : ℝ) : 0 ≤ E r := by have := p₁ r; have := p₂ r; unfold E; positivity
    obtain ⟨j₁,j₂,j₃⟩ := root_energy cE pE
    have i₁ : IntegrableOn (fun r => E₁ r * r) (Ioo (0 : ℝ) 1) := (c₁.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have i₂ : IntegrableOn (fun r => E₂ r * r) (Ioo (0 : ℝ) 1) := (c₂.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint : ∫ r in Ioo (0 : ℝ) 1, E r * r = 3 * ((∫ r in Ioo (0 : ℝ) 1, E₁ r * r) + ∫ r in Ioo (0 : ℝ) 1, E₂ r * r) := by
      rw [← integral_add i₁ i₂,← integral_const_mul]
      congr 1
      funext r
      unfold E
      ring
    refine ⟨(smooth_two (sg 0)).contDiffOn.congr fr,_,j₁,?_,fun r hr => ?_⟩
    · have hX : 0 ≤ modeNormH2 Lz f n k := Real.sqrt_nonneg _
      have hb : radL2Norm (fun r => ((Real.sqrt (E r) : ℝ) : ℂ)) ≤ 2 * modeNormH2 Lz f n k := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [j₂,hint]
        nlinarith only [hE,sq_nonneg (modeNormH2 Lz f n k)]
      calc _ ≤ 8 * (2 * modeNormH2 Lz f n k) := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = 16 * modeNormH2 Lz f n k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC hX
    · have hE' : E₁ r ≤ 3 * E₁ r ∧ E₂ r ≤ 3 * E₂ r := ⟨by linarith only [p₁ r],by linarith only [p₂ r]⟩
      have b₁ {a : ℂ} (ha : ‖a‖ ^ 2 ≤ 3 * E₁ r) : ‖a‖ ≤ ‖((Real.sqrt (E r) : ℝ) : ℂ)‖ :=
        norm_of_square (j₃ r) (ha.trans (by unfold E; linarith only [p₂ r]))
      have b₂ {a : ℂ} (ha : ‖a‖ ^ 2 ≤ 3 * E₂ r) : ‖a‖ ≤ ‖((Real.sqrt (E r) : ℝ) : ℂ)‖ :=
        norm_of_square (j₃ r) (ha.trans (by unfold E; linarith only [p₁ r]))
      obtain ⟨v₁,v₂⟩ := hv r hr.1.le
      have hlx (z : ℂ) : |l| * ‖z‖ = ‖Complex.I * (l : ℂ) * z‖ := by
        rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      refine ⟨b₂ ?_,b₁ ?_,b₂ ?_,?_,?_,?_⟩
      · have e : lapRadial n l (modeHatR Lz f n k) (modeHatTheta Lz f n k) r = hessT g (0,(0,0)) (linePt r) + hessT g (1,(1,0)) (linePt r) + hessT g (2,(2,0)) (linePt r) := by
          rw [lapRadial,(radial_equal fr n l hr).2,fr r hr,ft r hr]
          refine (h.force.lap hr.1.ne').1.symm.trans ?_
          rw [lapS,Fin.sum_univ_three]
          rfl
        rw [e,← v₂]
        exact three_entries (fun p => hessT g p (linePt r)) (by decide) (by decide) (by decide)
      · have e : D r = gradT g (0,0) (linePt r) + gradT g (1,1) (linePt r) + gradT g (2,2) (linePt r) := by
          simp only [D,div3C,Fin.sum_univ_three]
          rfl
        rw [e,← v₁]
        exact three_entries (fun p => gradT g p (linePt r)) (by decide) (by decide) (by decide)
      · have e : deriv D r = hessT g (0,(0,0)) (linePt r) + hessT g (0,(1,1)) (linePt r) + hessT g (0,(2,2)) (linePt r) := by
          rw [show deriv D r = partial3 0 (div3C g) (linePt r) from (line_deriv (div_smooth h.force) r).deriv]
          have hs := partial_combination (g := fun i => gradT g (i,i)) (fun i => partial_smooth (h.force.smooth_comp i) i) (fun _ => 1) 0 (linePt r)
          simp only [one_mul] at hs
          refine Eq.trans ?_ (hs.trans (Fin.sum_univ_three _))
          rfl
        rw [e,← v₂]
        exact three_entries (fun p => hessT g p (linePt r)) (by decide) (by decide) (by decide)
      · rw [fz r hr,hlx,← h.force.axial_all 2 (linePt r)]
        exact b₁ (((one_entry (fun p => gradT g p (linePt r)) (2,2)).trans_eq v₁).trans hE'.1)
      · rw [fr r hr,hlx,← h.force.axial_all 0 (linePt r)]
        exact b₁ (((one_entry (fun p => gradT g p (linePt r)) (2,0)).trans_eq v₁).trans hE'.1)
      · rw [(radial_equal fr n l hr).1,hlx,lineC_deriv h.force]
        have e : Complex.I * (l : ℂ) * partial3 0 (fun x => g x 0) (linePt r) = hessT g (0,(2,0)) (linePt r) := by
          have h₁ : gradT g (2,0) = fun x => Complex.I * (l : ℂ) * g x 0 := funext (h.force.axial_all 0)
          rw [hessT,h₁]
          unfold partial3
          rw [fderiv_const_mul ((h.force.smooth_comp 0).differentiable (by simp) _)]
          rfl
        rw [e]
        exact b₂ (((one_entry (fun p => hessT g p (linePt r)) (0,(2,0))).trans_eq v₂).trans hE'.2)

/-- Modal differential identities without angular dependence. -/
theorem axis_modes (hL : 0 < Lz) (hC : 2 ≤ C) (hf : IsSmoothPeriodicPipe Lz f) (hU : ContDiff ℝ ∞ U) (hu : ∀ x, radSq3 x ≤ 1 → U x = u x)
    {k : ℤ} (h : ModeSystem 0 (axialWave Lz k) ν s (vecAvg Lz 0 k U) (vecAvg Lz 0 k f) Q) :
    let l := axialWave Lz k
    ∃ (G_th Om1 : ℝ → ℂ),
            RadialL2 (modeHatTheta Lz f 0 k) ∧ RadialL2 G_th ∧ IsRadialStrongZero (modeHatTheta Lz u 0 k) ∧
            IsRadialStrongZero (modeHatR Lz u 0 k) ∧ IsRadialStrongZero Om1 ∧
            IsRadialBoundedCont (fun r => modeHatR Lz u 0 k r / (r : ℂ)) ∧ IsRadialBoundedCont (modeHatZ Lz u 0 k) ∧
            (∀ r ∈ Set.Ioo (0 : ℝ) 1, s * modeHatTheta Lz u 0 k r - (ν : ℂ) * deltaAxi l (modeHatTheta Lz u 0 k) r +
              Complex.I * (l : ℂ) * profileTimes (modeHatTheta Lz u 0 k) r = modeHatTheta Lz f 0 k r) ∧
            AxisMomentum l ν s (modeHatR Lz u 0 k) (modeHatZ Lz u 0 k) Om1 (modeHatR Lz f 0 k) (modeHatZ Lz f 0 k) G_th ∧
            AxiDerivatives l C (modeNormH1 Lz f 0 k) (modeNormH2 Lz f 0 k)
              (modeHatR Lz f 0 k) (modeHatZ Lz f 0 k) := by
  intro l
  set V := vecAvg Lz 0 k U with hV
  set g := vecAvg Lz 0 k f with hg
  obtain ⟨hu',hr₀,ht₀⟩ := line_hats (Lz := Lz) hU hu 0 k
  have hf' := (line_hats (Lz := Lz) hf.1 (fun _ _ => rfl) 0 k).1
  have ur (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : modeHatR Lz u 0 k r = lineC V 0 r := (hu' r hr).2.2.1
  have ut (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : modeHatTheta Lz u 0 k r = lineC V 1 r := (hu' r hr).2.2.2.1
  have uz (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : modeHatZ Lz u 0 k r = lineC V 2 r := (hu' r hr).2.2.2.2
  have fr (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : modeHatR Lz f 0 k r = lineC g 0 r := (hf' r (Ioo_subset_Ioc_self hr)).2.2.1
  have ft (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : modeHatTheta Lz f 0 k r = lineC g 1 r := (hf' r (Ioo_subset_Ioc_self hr)).2.2.2.1
  have fz (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : modeHatZ Lz f 0 k r = lineC g 2 r := (hf' r (Ioo_subset_Ioc_self hr)).2.2.2.2
  have sV := lineC_smooth h.velocity
  have sg := lineC_smooth h.force
  have sL : ContDiff ℝ ∞ (fun t => lapS (fun x => V x 0) (linePt t)) := line_smooth (lapS_smooth (h.velocity.smooth_comp 0))
  have sQ : ContDiff ℝ ∞ (fun t => Q (linePt t)) := line_smooth h.pressure.smooth
  have hp (r : ℝ) := h.velocity.plus.parity (Or.inl (zero_add 1)) r
  have hq (r : ℝ) := h.velocity.minus.parity (Or.inr (zero_sub 1)) r
  have oR (r : ℝ) : lineC V 0 (-r) = -lineC V 0 r := by linear_combination (hp r) / 2 + (hq r) / 2
  have oT (r : ℝ) : lineC V 1 (-r) = -lineC V 1 r := by
    linear_combination (-Complex.I / 2) * (hp r - hq r) + (lineC V 1 (-r) + lineC V 1 r) * Complex.I_sq
  have hodd₀ {φ : ℝ → ℂ} (ho : ∀ r, φ (-r) = -φ r) : φ 0 = 0 := by
    have hh := ho 0
    rw [neg_zero] at hh
    linear_combination hh / 2
  have hneg {φ : ℝ → ℂ} {c : ℂ} (ho : ∀ r, φ (-r) = c * φ r) (r : ℝ) : deriv φ (-r) = -c * deriv φ r := by
    have h₁ : deriv (fun t => φ (-t)) r = -deriv φ (-r) := deriv_comp_neg φ r
    rw [show (fun t => φ (-t)) = fun t => c * φ t from funext ho,show deriv (fun t => c * φ t) r = c * deriv φ r from deriv_const_mul_field c] at h₁
    linear_combination h₁
  have oL : lapS (fun x => V x 0) (linePt 0) = 0 := by
    have he (r : ℝ) (hr : r ≠ 0) : lapS (fun x => V x 0) (linePt (-r)) + lapS (fun x => V x 0) (linePt r) = 0 := by
      have d₁ := hneg (fun r => (oR r).trans (neg_one_mul _).symm) r
      have d₂ := hneg (φ := deriv (lineC V 0)) (c := 1) (fun r => by rw [hneg (fun r => (oR r).trans (neg_one_mul _).symm) r]; ring) r
      rw [(h.velocity.lap hr).1,(h.velocity.lap (neg_ne_zero.mpr hr)).1,lapRadial,lapRadial,deltaHat_formula (sV 0) _ _ hr,
        deltaHat_formula (sV 0) _ _ (neg_ne_zero.mpr hr),d₁,d₂,oR,show V (linePt (-r)) 0 = -V (linePt r) 0 from oR r]
      push_cast
      ring
    have hc : Continuous (fun r : ℝ => lapS (fun x => V x 0) (linePt (-r)) + lapS (fun x => V x 0) (linePt r)) :=
      (sL.continuous.comp continuous_neg).add sL.continuous
    have hz := congrFun (hc.ext_on (dense_compl_singleton (0 : ℝ)) continuous_const (g := fun _ => 0) fun r hr => he r hr) 0
    dsimp only at hz
    rw [neg_zero] at hz
    linear_combination hz / 2
  have w (c : Fin 3) : lineC V c 1 = 0 := by rw [lineC,h.wall]; rfl
  refine ⟨fun t => Complex.I * (l : ℂ) * (Complex.I * (l : ℂ) * lineC g 0 t - deriv (lineC g 2) t),fun t => lapS (fun x => V x 0) (linePt t),
    radialL2_congr (radialL2_smooth (sg 1).continuous) ft,
    radialL2_smooth (contDiff_const.mul ((contDiff_const.mul (sg 0)).sub (smooth_deriv (sg 2)))).continuous,
    reflect_strong (sV 1) oT (w 1) (fun r hr => (hu' r hr).2.1) ht₀,reflect_strong (sV 0) oR (w 0) (fun r hr => (hu' r hr).1) hr₀,
    strong_smooth sL oL,bounded_congr (bounded_quotient (sV 0) (hodd₀ oR)) fun r hr => by rw [ur r hr],
    bounded_congr (bounded_smooth (sV 2).continuous) uz,fun r hr => ?_,⟨fun t => Q (linePt t),fun r hr => ?_⟩,?_⟩
  · have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hr' := Ioo_subset_Ioc_self hr
    have h₁ := h.angular r (Ioo_subset_Icc_self hr)
    have h₂ : partial3 1 Q (linePt r) = 0 := by
      have hh := h.pressure.line_angular r
      rw [Int.cast_zero,mul_zero,zero_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hc
    have h₃ : deltaAxi l (modeHatTheta Lz u 0 k) r = lapS (fun x => V x 1) (linePt r) := by
      rw [deltaAxi,(radial_equal (fun x hx => ut x (Ioo_subset_Ioc_self hx)) 1 l hr).2,(h.velocity.lap hr.1.ne').2.1,
        deltaHat_formula (sV 1) _ _ hr.1.ne',show (fun t => V (linePt t) 1) = lineC V 1 from rfl,deltaHat_formula (sV 1) _ _ hr.1.ne']
      push_cast
      ring
    rw [h₃,ft r hr,ut r hr']
    unfold profileTimes
    rw [ut r hr']
    rw [h₂] at h₁
    linear_combination h₁
  · have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hr' := Ioo_subset_Ioc_self hr
    have hi := Ioo_subset_Icc_self hr
    have eR := radial_equal (fun x hx => ur x (Ioo_subset_Ioc_self hx)) 1 l hr
    have eZ := (radial_equal (fun x hx => uz x (Ioo_subset_Ioc_self hx)) 0 l hr).2
    have eB := (radial_equal fz 0 l hr).1
    have hdB : DifferentiableAt ℝ (modeHatZ Lz f 0 k) r := by
      refine ((sg 2).differentiable (by simp) r).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using fz x hx
    have eQ : deriv (fun t => Q (linePt t)) r = partial3 0 Q (linePt r) := (line_deriv h.pressure.smooth r).deriv
    have h₀ := h.radial r hi
    have h₂ := h.axial r hi
    rw [(h.velocity.lap hr.1.ne').2.2,h.pressure.axial] at h₂
    have h₃ := h.flat r hi
    have h₄ := h.lap_div r hr
    rw [show deriv (fun t : ℝ => (t : ℂ) * lapS (fun x => V x 0) (linePt t)) r = lapS (fun x => V x 0) (linePt r) +
      (r : ℂ) * deriv (fun t => lapS (fun x => V x 0) (linePt t)) r from congrFun (moment_deriv sL) r] at h₄
    refine ⟨sQ.differentiable (by simp) r,hdB,?_,?_,?_,?_,?_,?_⟩
    · rw [fr r hr,ur r hr',eQ]
      unfold profileTimes
      rw [ur r hr']
      linear_combination -h₀
    · rw [fz r hr,uz r hr',eZ,ur r hr']
      unfold profileTimes
      rw [uz r hr']
      linear_combination -h₂
    · rw [deltaAxi,eR.2]
      refine Eq.trans ?_ (h.velocity.lap hr.1.ne').1.symm
      rw [lapRadial,show (fun t => V (linePt t) 0) = lineC V 0 from rfl,deltaHat_formula (sV 0) _ _ hr.1.ne',deltaHat_formula (sV 0) _ _ hr.1.ne']
      push_cast
      ring
    · rw [uz r hr',radialDivergence,eR.1,ur r hr']
      unfold flatDiv at h₃
      push_cast at h₃
      field_simp
      linear_combination h₃
    · rw [eZ,radialDivergence]
      push_cast at h₄
      field_simp
      linear_combination h₄
    · rw [fr r hr,eB]
  · obtain ⟨E₁,E₂,c₁,c₂,p₁,p₂,hE₁,hE,hv⟩ := mode_energies hL hf 0 k
    obtain ⟨j₁,j₂,j₃⟩ := root_energy c₁ p₁
    have i₁ : IntegrableOn (fun r => E₁ r * r) (Ioo (0 : ℝ) 1) := (c₁.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have i₂ : IntegrableOn (fun r => E₂ r * r) (Ioo (0 : ℝ) 1) := (c₂.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hz₁ : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, E₁ r * r := setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg (p₁ r) hr.1.le
    have hlx (z : ℂ) : |l| * ‖z‖ = ‖Complex.I * (l : ℂ) * z‖ := by
      rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    have hle (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : l ^ 2 * (E₁ r * r) ≤ E₂ r * r := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hr.1.le
      obtain ⟨v₁,v₂⟩ := hv r hr.1.le
      rw [← v₁,← v₂,Finset.mul_sum]
      have hs (p : Fin 3 × Fin 3) : l ^ 2 * ‖gradT g p (linePt r)‖ ^ 2 = ‖hessT g (p.1,(2,p.2)) (linePt r)‖ ^ 2 := by
        have h₁ : gradT g (2,p.2) = fun x => Complex.I * (l : ℂ) * g x p.2 := funext (h.force.axial_all p.2)
        have e : hessT g (p.1,(2,p.2)) (linePt r) = Complex.I * (l : ℂ) * gradT g p (linePt r) := by
          rw [hessT,h₁]
          unfold partial3
          rw [fderiv_const_mul ((h.force.smooth_comp p.2).differentiable (by simp) _)]
          rfl
        rw [e,← hlx,mul_pow,sq_abs]
      rw [Finset.sum_congr rfl fun p _ => hs p]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
        (Finset.univ.image fun p : Fin 3 × Fin 3 => ((p.1,(2,p.2)) : Fin 3 × (Fin 3 × Fin 3)))) fun p _ _ => sq_nonneg ‖hessT g p (linePt r)‖)
      rw [Finset.sum_image]
      intro a _ b _ hab
      simp only [Prod.mk.injEq,true_and] at hab
      exact Prod.ext hab.1 hab.2
    have hint : l ^ 2 * ∫ r in Ioo (0 : ℝ) 1, E₁ r * r ≤ ∫ r in Ioo (0 : ℝ) 1, E₂ r * r := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (i₁.const_mul _) i₂ measurableSet_Ioo hle
    have hX : 0 ≤ modeNormH1 Lz f 0 k := Real.sqrt_nonneg _
    have hY : 0 ≤ modeNormH2 Lz f 0 k := Real.sqrt_nonneg _
    refine ⟨_,j₁,?_,?_,fun r hr => ?_⟩
    · have hb : radL2Norm (fun r => ((Real.sqrt (E₁ r) : ℝ) : ℂ)) ≤ modeNormH1 Lz f 0 k :=
        le_of_sq_le_sq (j₂.trans_le hE₁) hX
      exact mul_le_mul hC hb (Real.sqrt_nonneg _) (by linarith only [hC])
    · have hb : |l| * radL2Norm (fun r => ((Real.sqrt (E₁ r) : ℝ) : ℂ)) ≤ modeNormH2 Lz f 0 k := by
        apply le_of_sq_le_sq _ hY
        rw [mul_pow,sq_abs,j₂]
        linarith only [hint,hE,hz₁]
      rw [mul_assoc]
      exact mul_le_mul hC hb (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by linarith only [hC])
    · obtain ⟨v₁,_⟩ := hv r hr.1.le
      constructor
      · rw [fr r hr,hlx,← h.force.axial_all 0 (linePt r)]
        exact norm_of_square (j₃ r) ((one_entry (fun p => gradT g p (linePt r)) (2,0)).trans_eq v₁)
      · rw [(radial_equal fz 0 l hr).1,lineC_deriv h.force]
        exact norm_of_square (j₃ r) ((one_entry (fun p => gradT g p (linePt r)) (0,2)).trans_eq v₁)

end PipePoiseuille
