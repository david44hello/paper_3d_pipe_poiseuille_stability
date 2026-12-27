-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeMajorant
public import PipePoiseuille.Proofs.ModeRadial

/-!
# The classical equation of one frequency on the radial line

Averages of a smooth velocity and pressure satisfy the projected equation
at every point of the closed pipe. On the line the averages coincide with
the cylindrical Fourier coefficients.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz ν : ℝ} {s : ℂ} {f u U : Space3 → Space3C} {P : Space3 → ℂ}

/-- Points on the line up to the wall are limits of points of the fundamental pipe. -/
lemma line_closure (hL : 0 < Lz) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : linePt r ∈ closure (PipeFund Lz) := by
  let q : ℝ → Space3 := fun ε => ((1 - ε) * r) • basis3 0 + (ε * (Lz / 2)) • basis3 2
  have hq : Continuous q := by unfold q; fun_prop
  have h₀ : q 0 = linePt r := by simp [q,linePt_smul]
  have ht : Tendsto q (𝓝[>] 0) (𝓝 (linePt r)) := by
    rw [← h₀]
    exact hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  have e₀ : q ε 0 = (1 - ε) * r := by simp [q,basis3]
  have e₁ : q ε 1 = 0 := by simp [q,basis3]
  have e₂ : q ε 2 = ε * (Lz / 2) := by simp [q,basis3]
  change q ε 0 ^ 2 + q ε 1 ^ 2 < 1 ∧ 0 < q ε 2 ∧ q ε 2 < Lz
  rw [e₀,e₁,e₂]
  have hp : (1 - ε) * r < 1 := by nlinarith only [hε.1,hε.2,hr.1,hr.2]
  have hn : 0 ≤ (1 - ε) * r := mul_nonneg (sub_nonneg.mpr hε.2.le) hr.1
  exact ⟨by nlinarith only [hp,hn],mul_pos hε.1 (half_pos hL),by nlinarith only [hε.1,hε.2,hL]⟩

lemma line_zero (hL : 0 < Lz) {E : Space3 → ℂ} (hE : Continuous E) (h : ∀ᵐ x ∂pipeMeasure Lz, E x = 0) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : E (linePt r) = 0 := by
  have hz : EqOn E (fun _ => 0) (PipeFund Lz) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) h (pipeFund_open Lz) hE.continuousOn continuousOn_const
  exact hz.closure hE continuous_const (line_closure hL hr)

/-- The equations of one frequency at the points of the line. -/
structure ModeSystem (n : ℤ) (l ν : ℝ) (s : ℂ) (V g : Space3 → Space3C) (Q : Space3 → ℂ) : Prop where
  velocity : VecMode n l V
  force : VecMode n l g
  pressure : IsMode n l Q
  wall : V (linePt 1) = 0
  div : ∀ r ∈ Icc (0 : ℝ) 1, div3C V (linePt r) = 0
  radial : ∀ r ∈ Icc (0 : ℝ) 1, s * V (linePt r) 0 - (ν : ℂ) * lapS (fun x => V x 0) (linePt r) +
    Complex.I * (l : ℂ) * ((1 - (r : ℂ) ^ 2) * V (linePt r) 0) + partial3 0 Q (linePt r) = g (linePt r) 0
  angular : ∀ r ∈ Icc (0 : ℝ) 1, s * V (linePt r) 1 - (ν : ℂ) * lapS (fun x => V x 1) (linePt r) +
    Complex.I * (l : ℂ) * ((1 - (r : ℂ) ^ 2) * V (linePt r) 1) + partial3 1 Q (linePt r) = g (linePt r) 1
  axial : ∀ r ∈ Icc (0 : ℝ) 1, s * V (linePt r) 2 - (ν : ℂ) * lapS (fun x => V x 2) (linePt r) +
    Complex.I * (l : ℂ) * ((1 - (r : ℂ) ^ 2) * V (linePt r) 2) - 2 * ((r : ℂ) * V (linePt r) 0) + partial3 2 Q (linePt r) = g (linePt r) 2

lemma VecMode.smooth_comp {n : ℤ} {l : ℝ} {V : Space3 → Space3C} (h : VecMode n l V) (c : Fin 3) : ContDiff ℝ ∞ (fun x => V x c) := by
  fin_cases c
  · exact h.smooth_zero
  · exact h.smooth_one
  · exact h.smooth_two

lemma VecMode.axial_all {n : ℤ} {l : ℝ} {V : Space3 → Space3C} (h : VecMode n l V) (c : Fin 3) (x : Space3) :
    partial3 2 (fun y => V y c) x = Complex.I * (l : ℂ) * V x c := by
  have hp := h.plus.axial x
  have hq := h.minus.axial x
  rw [show (fun x => V x 0 - Complex.I * V x 1) = fun x => V x 0 + (-Complex.I) * V x 1 from funext fun x => by ring] at hq
  rw [partial_combine h.smooth_zero h.smooth_one] at hp hq
  fin_cases c
  · change partial3 2 (fun y => V y 0) x = Complex.I * (l : ℂ) * V x 0
    linear_combination hp / 2 + hq / 2
  · change partial3 2 (fun y => V y 1) x = Complex.I * (l : ℂ) * V x 1
    linear_combination (-Complex.I / 2) * (hp - hq) + (partial3 2 (fun y => V y 1) x - Complex.I * (l : ℂ) * V x 1) * Complex.I_sq
  · exact h.axial.axial x

lemma line_radius {r : ℝ} : radSq3 (linePt r) = r ^ 2 := by
  rw [radSq3,linePt_zero,linePt_one]
  ring

/-- Evaluate the projected equation at every point of the line. -/
theorem mode_system (hL : 0 < Lz) (h : IsResolventSol Lz ν s f u) (hf : IsSmoothPeriodicPipe Lz f)
    (hU : IsSmoothPeriodicPipe Lz U) (hP : IsSmoothPeriodicPipe Lz P) (hu : ∀ x, radSq3 x ≤ 1 → U x = u x)
    (he : ∀ᵐ x ∂pipeMeasure Lz, s • u x - (ν : ℂ) • weakLapPipe Lz u x +
      (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x + mkSpace3C 0 0 (-2 * WfieldC u x) + weakGradPipeC Lz P x = f x) (n k : ℤ) :
    ModeSystem n (axialWave Lz k) ν s (vecAvg Lz n k U) (vecAvg Lz n k f) (modeAvg Lz P n k) := by
  have hVm := vecAvg_mode hU.1 Lz n k
  have hgm := vecAvg_mode hf.1 Lz n k
  have hQm := modeAvg_mode hP.1 Lz n k
  have hV : IsSmoothPeriodicPipe Lz (vecAvg Lz n k U) := ⟨vecAvg_smooth hU.1 n k,vecAvg_periodic hL U n k⟩
  have hQ : IsSmoothPeriodicPipe Lz (modeAvg Lz P n k) := ⟨modeAvg_smooth hP.1 Lz n k,modeAvg_periodic hL P n k⟩
  have hrad : ∀ᵐ x ∂pipeMeasure Lz, radSq3 x ≤ 1 := by
    filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx using hx.1.le
  have hae : ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k u x = vecAvg Lz n k U x :=
    vecAvg_congr (hrad.mono fun x hx => (hu x hx).symm) n k
  have hlap (x : Space3) : weakLapPipe Lz (vecAvg Lz n k u) x = weakLapPipe Lz (vecAvg Lz n k U) x := by
    unfold weakLapPipe
    exact Finset.sum_congr rfl fun i _ => by rw [weak_derivative_ae i hae]
  have hd := h.1
  have heq := (project_equation hL hd (hP.h1 hL) 1 (he.mono fun x hx => (resolvent_terms x).symm.trans hx) n k).2
  have hdV := hV.h1 hL
  have hD : ∀ᵐ x ∂pipeMeasure Lz, ∀ i, weakDerivPipe Lz i (vecAvg Lz n k U) x = partial3 i (vecAvg Lz n k U) x :=
    ae_all_iff.mpr fun i => weak_unique hL (hdV.weak i) (smooth_weak hL hV i)
  have hDD : ∀ᵐ x ∂pipeMeasure Lz, ∀ i, weakDerivPipe Lz i (weakDerivPipe Lz i (vecAvg Lz n k U)) x =
      partial3 i (partial3 i (vecAvg Lz n k U)) x := ae_all_iff.mpr fun i => by
    rw [weak_derivative_ae i (weak_unique hL (hdV.weak i) (smooth_weak hL hV i))]
    exact weak_unique hL (((hV.partial i).h1 hL).weak i) (smooth_weak hL (hV.partial i) i)
  have hG : ∀ᵐ x ∂pipeMeasure Lz, ∀ i, weakDerivPipe Lz i (modeAvg Lz P n k) x = partial3 i (modeAvg Lz P n k) x :=
    ae_all_iff.mpr fun i => weak_unique hL ((hQ.h1 hL).weak i) (smooth_weak hL hQ i)
  have hcc (i c : Fin 3) (x : Space3) : partial3 i (partial3 i (vecAvg Lz n k U)) x c = partial3 i (partial3 i fun y => vecAvg Lz n k U y c) x := by
    rw [component_smooth (hV.partial i).1,show vecComp (partial3 i (vecAvg Lz n k U)) c = partial3 i (fun y => vecAvg Lz n k U y c) from
      funext fun y => component_smooth hV.1 i c y]
  let E : Fin 3 → Space3 → ℂ := fun c x => s * vecAvg Lz n k U x c - (ν : ℂ) * lapS (fun y => vecAvg Lz n k U y c) x +
    Complex.I * (axialWave Lz k : ℂ) * ((poiseuilleV x : ℂ) * vecAvg Lz n k U x c) +
    (if c = 2 then -2 * WfieldC (vecAvg Lz n k U) x else 0) + partial3 c (modeAvg Lz P n k) x - vecAvg Lz n k f x c
  have hEc (c : Fin 3) : Continuous (E c) := by
    have hv (c) := (hVm.smooth_comp c).continuous
    have hx (i : Fin 3) : Continuous (fun x : Space3 => (x i : ℂ)) := by fun_prop
    have h₁ := (lapS_smooth (hVm.smooth_comp c)).continuous
    have h₂ := (partial_smooth hQm.smooth c).continuous
    have h₃ := (hgm.smooth_comp c).continuous
    have h₄ : Continuous (fun x => if c = 2 then -2 * WfieldC (vecAvg Lz n k U) x else 0) := by
      by_cases hc : c = 2
      · simp only [hc,ite_true]
        exact continuous_const.mul (((hx 0).mul (hv 0)).add ((hx 1).mul (hv 1)))
      · simp only [hc,ite_false]
        exact continuous_const
    exact ((((continuous_const.mul (hv c)).sub (continuous_const.mul h₁)).add
      (continuous_const.mul (base_cast_smooth.continuous.mul (hv c)))).add h₄).add h₂ |>.sub h₃
  have hEz (c : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, E c x = 0 := by
    filter_upwards [heq,hae,hD,hDD,hG] with x h₁ h₂ h₃ h₄ h₅
    rw [← resolvent_terms,hlap,weak_derivative_ae 2 hae] at h₁
    have hc := congrArg (fun y : Space3C => y c) h₁
    have hl : weakLapPipe Lz (vecAvg Lz n k U) x c = lapS (fun y => vecAvg Lz n k U y c) x := by
      unfold weakLapPipe lapS
      rw [WithLp.ofLp_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [h₄ i]; exact hcc i c x
    have hw : WfieldC (vecAvg Lz n k u) x = WfieldC (vecAvg Lz n k U) x := by
      unfold WfieldC
      rw [h₂]
    have ha : weakDerivPipe Lz 2 (vecAvg Lz n k U) x c = Complex.I * (axialWave Lz k : ℂ) * vecAvg Lz n k U x c := by
      rw [h₃ 2,component_smooth hV.1]
      exact hVm.axial_all c x
    have hp : weakGradPipeC Lz (modeAvg Lz P n k) x c = partial3 c (modeAvg Lz P n k) x := h₅ c
    have hm : mkSpace3C 0 0 (-2 * WfieldC (vecAvg Lz n k U) x) c = if c = 2 then -2 * WfieldC (vecAvg Lz n k U) x else 0 := by
      fin_cases c <;> simp [mkSpace3C]
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hw,h₂,hl,ha,hp,hm] at hc
    unfold E
    linear_combination hc
  have hbase (r : ℝ) : (poiseuilleV (linePt r) : ℂ) = 1 - (r : ℂ) ^ 2 := by
    rw [poiseuilleV,line_radius]
    push_cast
    ring
  have hW (r : ℝ) : WfieldC (vecAvg Lz n k U) (linePt r) = (r : ℂ) * vecAvg Lz n k U (linePt r) 0 := by
    rw [WfieldC,linePt_zero,linePt_one]
    simp
  refine ⟨hVm,hgm,hQm,?_,fun r hr => ?_,fun r hr => ?_,fun r hr => ?_,fun r hr => ?_⟩
  · refine vecAvg_vanish (fun θ z => ?_) n k
    have hw : radSq3 (probe (linePt 1) θ z) = 1 := by rw [probe_rad,line_radius]; norm_num
    rw [hu _ hw.le]
    exact h.2.2.2.2.1 _ hw
  · refine line_zero hL (E := div3C (vecAvg Lz n k U)) ?_ ?_ hr
    · exact continuous_finsetSum _ fun i _ => (partial_smooth (hVm.smooth_comp i) i).continuous
    · filter_upwards [weak_div_zero hL (vecAvg_domain hL hd n k).2,hD] with x h₁ h₂
      rw [← h₁]
      unfold div3C weakDivC
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [weak_derivative_ae i hae,h₂ i,component_smooth hV.1]
      rfl
  · have hh := line_zero hL (hEc 0) (hEz 0) hr
    simp only [E,hbase,show ((0 : Fin 3) = 2) = False by simp,ite_false] at hh
    linear_combination hh
  · have hh := line_zero hL (hEc 1) (hEz 1) hr
    simp only [E,hbase,show ((1 : Fin 3) = 2) = False by simp,ite_false] at hh
    linear_combination hh
  · have hh := line_zero hL (hEc 2) (hEz 2) hr
    simp only [E,hbase,hW,ite_true] at hh
    linear_combination hh

/-- Coefficients of two fields that are continuous on one circular cylinder. -/
lemma coeff_linear_at {φ ψ : Space3 → ℂ} {r : ℝ} (hφ : Continuous fun p : ℝ × ℝ => φ (cylPt r p.1 p.2))
    (hψ : Continuous fun p : ℝ × ℝ => ψ (cylPt r p.1 p.2)) (a b : ℂ) (n k : ℤ) :
    fourierCoeffCyl Lz (fun x => a * φ x + b * ψ x) n k r = a * fourierCoeffCyl Lz φ n k r + b * fourierCoeffCyl Lz ψ n k r := by
  have hw : Continuous (fun p : ℝ × ℝ => cylWave Lz n k (p.1,p.2)) := (cylWave_smooth Lz n k).continuous
  have h := torusAvg_combine (K := fun θ z => φ (cylPt r θ z) * cylWave Lz n k (θ,z)) (J := fun θ z => ψ (cylPt r θ z) * cylWave Lz n k (θ,z))
    (hφ.mul hw) (hψ.mul hw) Lz a b
  refine Eq.trans ?_ h
  change torusAvg Lz (fun θ z => (a * φ (cylPt r θ z) + b * ψ (cylPt r θ z)) * cylWave Lz n k (θ,z)) = _
  congr 1
  funext θ z
  ring

lemma polar_point (f : Space3 → Space3C) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    compR_C f (cylPt r θ z) = (Real.cos θ : ℂ) * f (cylPt r θ z) 0 + (Real.sin θ : ℂ) * f (cylPt r θ z) 1 ∧
    compTheta_C f (cylPt r θ z) = -(Real.sin θ : ℂ) * f (cylPt r θ z) 0 + (Real.cos θ : ℂ) * f (cylPt r θ z) 1 := by
  have h : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  constructor
  · rw [compR_C,rad_cyl hr.le,ite_eq_right hr.ne',WfieldC,show cylPt r θ z 0 = r * Real.cos θ from rfl,
      show cylPt r θ z 1 = r * Real.sin θ from rfl]
    push_cast
    field_simp
  · rw [compTheta_C,rad_cyl hr.le,ite_eq_right hr.ne',show cylPt r θ z 0 = r * Real.cos θ from rfl,
      show cylPt r θ z 1 = r * Real.sin θ from rfl]
    push_cast
    field_simp

/-- The coefficients of the polar components are the values of the average on the line. -/
theorem line_coeff (hU : ContDiff ℝ ∞ U) (n k : ℤ) {r : ℝ} (hr : 0 < r) :
    fourierCoeffCyl Lz (compR_C U) n k r = vecAvg Lz n k U (linePt r) 0 ∧
    fourierCoeffCyl Lz (compTheta_C U) n k r = vecAvg Lz n k U (linePt r) 1 ∧
    fourierCoeffCyl Lz (compZ_C U) n k r = vecAvg Lz n k U (linePt r) 2 := by
  have hcyl : Continuous fun p : ℝ × ℝ => cylPt r p.1 p.2 := by
    rw [show (fun p : ℝ × ℝ => cylPt r p.1 p.2) = fun p => (r * Real.cos p.1) • basis3 0 + (r * Real.sin p.1) • basis3 1 + p.2 • basis3 2 by
      funext p
      ext i
      fin_cases i <;> simp [cylPt,mkSpace3,basis3]]
    fun_prop
  have hU' (c : Fin 3) : Continuous fun p : ℝ × ℝ => U (cylPt r p.1 p.2) c := (projC c).continuous.comp (hU.continuous.comp hcyl)
  have hcos : Continuous fun p : ℝ × ℝ => (Real.cos p.1 : ℂ) := by fun_prop
  have hsin : Continuous fun p : ℝ × ℝ => (Real.sin p.1 : ℂ) := by fun_prop
  have hR : Continuous fun p : ℝ × ℝ => compR_C U (cylPt r p.1 p.2) := by
    simp only [(polar_point U hr _ _).1]
    exact (hcos.mul (hU' 0)).add (hsin.mul (hU' 1))
  have hT : Continuous fun p : ℝ × ℝ => compTheta_C U (cylPt r p.1 p.2) := by
    simp only [(polar_point U hr _ _).2]
    exact (hsin.neg.mul (hU' 0)).add (hcos.mul (hU' 1))
  have hg (α : Fin 3) : Frame.vector.comp (vecComp (vecAvg Lz n k U)) α (linePt r) =
      fourierCoeffCyl Lz (Frame.vector.comp (vecComp U) α) (n + spin α) k r := by
    rw [Frame.coeff_line]
    exact Frame.vector.coinverse (fun β => modeAvg Lz (Frame.vector.comp (vecComp U) β) (n + spin β) k (linePt r)) α
  have h₀ : fourierCoeffCyl Lz (Frame.vector.comp (vecComp U) 0) (n + 1) k r =
      halfRoot * fourierCoeffCyl Lz (compR_C U) n k r + halfRoot * Complex.I * fourierCoeffCyl Lz (compTheta_C U) n k r := by
    rw [← coeff_linear_at hR hT]
    apply coeff_shift
    intro θ z
    rw [wave_turn,exp_turn,frame_zero,(polar_point U hr θ z).1,(polar_point U hr θ z).2]
    linear_combination (halfRoot * (Real.sin θ : ℂ) * U (cylPt r θ z) 1 * cylWave Lz n k (θ,z)) * (-Complex.I_sq)
  have h₁ : fourierCoeffCyl Lz (Frame.vector.comp (vecComp U) 1) (n + -1) k r =
      halfRoot * fourierCoeffCyl Lz (compR_C U) n k r + -(halfRoot * Complex.I) * fourierCoeffCyl Lz (compTheta_C U) n k r := by
    rw [← coeff_linear_at hR hT]
    apply coeff_shift
    intro θ z
    rw [wave_turn,exp_turn',frame_one,(polar_point U hr θ z).1,(polar_point U hr θ z).2]
    linear_combination (halfRoot * (Real.sin θ : ℂ) * U (cylPt r θ z) 1 * cylWave Lz n k (θ,z)) * (-Complex.I_sq)
  have g₀ := (frame_zero _ _).symm.trans ((hg 0).trans h₀)
  have g₁ := (frame_one _ _).symm.trans ((hg 1).trans h₁)
  have hh := halfRoot_square
  refine ⟨?_,?_,?_⟩
  · linear_combination (-halfRoot) * (g₀ + g₁) + (2 * (vecAvg Lz n k U (linePt r) 0 - fourierCoeffCyl Lz (compR_C U) n k r)) * hh
  · linear_combination (halfRoot * Complex.I) * (g₀ - g₁) +
      (2 * Complex.I ^ 2 * (fourierCoeffCyl Lz (compTheta_C U) n k r - vecAvg Lz n k U (linePt r) 1)) * hh +
      (fourierCoeffCyl Lz (compTheta_C U) n k r - vecAvg Lz n k U (linePt r) 1) * Complex.I_sq
  · have h₂ := hg 2
    rw [frame_two,show n + spin 2 = n from add_zero n,show Frame.vector.comp (vecComp U) 2 = compZ_C U from funext (frame_two U)] at h₂
    exact h₂.symm

/-- The three hats on the line, for any velocity with the given smooth extension. -/
theorem line_hats (hU : ContDiff ℝ ∞ U) (hu : ∀ x, radSq3 x ≤ 1 → U x = u x) (n k : ℤ) :
    (∀ r ∈ Ioc (0 : ℝ) 1, fourierCoeffCyl Lz (compR_C u) n k r = vecAvg Lz n k U (linePt r) 0 ∧
      fourierCoeffCyl Lz (compTheta_C u) n k r = vecAvg Lz n k U (linePt r) 1 ∧
      modeHatR Lz u n k r = vecAvg Lz n k U (linePt r) 0 ∧ modeHatTheta Lz u n k r = vecAvg Lz n k U (linePt r) 1 ∧
      modeHatZ Lz u n k r = vecAvg Lz n k U (linePt r) 2) ∧
    fourierCoeffCyl Lz (compR_C u) n k 0 = 0 ∧ fourierCoeffCyl Lz (compTheta_C u) n k 0 = 0 := by
  refine ⟨fun r hr => ?_,?_,?_⟩
  · have hc (θ z : ℝ) : u (cylPt r θ z) = U (cylPt r θ z) := by
      refine (hu _ ?_).symm
      have h₁ : radSq3 (cylPt r θ z) = r ^ 2 := by
        change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
      rw [h₁]
      exact pow_le_one₀ hr.1.le hr.2
    have hcongr {c : (Space3 → Space3C) → Space3 → ℂ} (h : ∀ θ z, c u (cylPt r θ z) = c U (cylPt r θ z)) :
        fourierCoeffCyl Lz (c u) n k r = fourierCoeffCyl Lz (c U) n k r := coeff_shift fun θ z => by rw [h]
    obtain ⟨e₀,e₁,e₂⟩ := line_coeff (Lz := Lz) hU n k hr.1
    have f₀ := (hcongr (c := compR_C) fun θ z => by rw [(polar_point u hr.1 θ z).1,(polar_point U hr.1 θ z).1,hc]).trans e₀
    have f₁ := (hcongr (c := compTheta_C) fun θ z => by rw [(polar_point u hr.1 θ z).2,(polar_point U hr.1 θ z).2,hc]).trans e₁
    have f₂ := (hcongr (c := compZ_C) fun θ z => by rw [compZ_C,compZ_C,hc]).trans e₂
    have hv (φ : ℝ → ℂ) : reflectNoSlip φ r = φ r := by
      unfold reflectNoSlip
      rw [ite_eq_right hr.1.le.not_gt,ite_eq_right hr.2.not_gt]
    exact ⟨f₀,f₁,(hv _).trans f₀,(hv _).trans f₁,f₂⟩
  · have hz (θ z : ℝ) : compR_C u (cylPt 0 θ z) = 0 := by rw [compR_C,rad_cyl le_rfl,ite_eq_left rfl]
    simp [fourierCoeffCyl,hz]
  · have hz (θ z : ℝ) : compTheta_C u (cylPt 0 θ z) = 0 := by rw [compTheta_C,rad_cyl le_rfl,ite_eq_left rfl]
    simp [fourierCoeffCyl,hz]

end PipePoiseuille
