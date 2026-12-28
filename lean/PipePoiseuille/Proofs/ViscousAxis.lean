-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Theorem11
public import PipePoiseuille.Proofs.ComponentBound
public import PipePoiseuille.Proofs.ResolventMix
public import PipePoiseuille.Proofs.ViscousAxisEnergy
public import PipePoiseuille.Proofs.ViscousAxisWall
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Appendix E.1. Axisymmetric viscous-line estimate

`ViscousAxis.physical` bounds W and the axial component from the physical
meridional system. The proof combines the CWZ wall decomposition with an
imaginary flux identity on the artificial problem, uniformly for signed l.

`ViscousAxis.smooth_resolvent` identifies the reduced force for a smooth
pipe resolvent. `ViscousAxis.resolvent_H1` passes the velocity bounds to H¹
data. `viscous_axis` gives their sum on the low-frequency box.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace ViscousAxis

open MeasureTheory Set

variable {ν l q Lz : ℝ} {s lam : ℂ} {Ω R Z G : ℝ → ℂ}

/-- The two trace controls together pay for the spectral dependence
of the corrector, including when the gap is nonpositive. -/
private lemma weighted_trace {p y M d x C S : ℝ}
    (hpy : 0 ≤ p * y) (hpy' : p * y ≤ |l|) (hd : 0 ≤ d) (hdx : d ≤ x)
    (hS : 0 ≤ S) (htrace : p * y * d ≤ C * S) (hgap : |l| * (M - 2) * x ≤ S) :
    p * y * (M + 8) * d ≤ (1 + 10 * C) * S := by
  have h : p * y * (M - 2) * d ≤ S := by
    rcases le_total M 2 with hm | hm
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hpy (sub_nonpos.mpr hm)) hd).trans hS
    · exact (mul_le_mul (mul_le_mul_of_nonneg_right hpy' (sub_nonneg.mpr hm)) hdx hd
        (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hm))).trans hgap
  linarith only [h, htrace]

/-- The Dirichlet estimate and the compensated wall derivative. -/
theorem artificial (cwz : CWZ2023Inputs) (hl : l ≠ 0) (hn : 0 < ν)
    (hq : 2 ≤ q) (he : q = |l| / ν)
    (hv : ν < cwz.c9 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c7 cwz.c8 * |ν * l| ^ (1 / 2 : ℝ))
    (him : |lam.im| ≤ 1) {P Q : ℝ → ℂ}
    (hp : IsRadialStrongZero P) (hw : IsRadialStrongZero Q)
    (hp0 : P 1 = 0) (hw0 : Q 1 = 0) (hg : RadialL2 G) (heq : MeridionalODE l ν lam P Q G) :
    |ν * l| ^ (1 / 2 : ℝ) * radL2Norm P ≤ cwz.C_cwz * radL2Norm G ∧
    |ν * l| ^ (1 / 2 : ℝ) * q ^ (1 / 3 : ℝ) * (‖lam‖ + 8) * ‖deriv Q 1‖ ≤
      (1 + 10 * cwz.C_cwz) * radL2Norm G := by
  have h7 := cwz.prop_7_1_7_2 l ν lam hl hn hv hs
  have hd := h7.1 P G hp hg (fun r hr => (heq r hr).1) hp0
  obtain ⟨J, hj, hjb, hjw⟩ := h7.2.2
  have hb := axi_wall_deriv_bounds hj hjb hp (hjw P Q hp hw (fun r hr => (heq r hr).2) hw0)
  have hx := radL2Norm_nonneg P
  have hm : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖P r‖ :=
    setIntegral_nonneg measurableSet_Ioo (fun _ _ => by positivity)
  refine ⟨(le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx)
    (by positivity)).trans hd, ?_⟩
  have hq1 : 1 ≤ q := by linarith only [hq]
  have hq0 : 0 < q := one_pos.trans_le hq1
  have ht : |ν * l| ^ (1 / 2 : ℝ) * q ^ (1 / 3 : ℝ) = ν * q ^ (5 / 6 : ℝ) := by
    rw [(scales hl hn he).1, mul_assoc, ← Real.rpow_add hq0]
    norm_num
  have ht' : ν * q ^ (5 / 6 : ℝ) ≤ |l| := by
    calc
      _ ≤ ν * q ^ (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)) hn.le
      _ = _ := by rw [Real.rpow_one, he, mul_div_cancel₀ _ hn.ne']
  refine weighted_trace (by positivity) (ht.le.trans ht') (norm_nonneg _)
    (hb.2.trans (by linarith only [hx])) (radL2Norm_nonneg _) ?_ (spectral_gap hp hp0 hg heq him)
  rw [ht, ← (scales hl hn he).2.1]
  exact (le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left hb.1 (by positivity))).trans hd

/-- Constant for the full vorticity, uniform in both frequencies and ν. -/
def vorticityConst (cwz : CWZ2023Inputs) : ℝ :=
  cwz.C_cwz + 4 * cwz.C_cwz ^ 2 * cwz.c8⁻¹ * (1 + 10 * cwz.C_cwz)

lemma vorticityConst_pos (cwz : CWZ2023Inputs) : 0 < vorticityConst cwz := by
  have hc := one_pos.trans_le cwz.hC
  have hc8 := cwz.hc8.1
  unfold vorticityConst
  positivity

/-- Appendix E.1 vorticity estimate with the physical clamped boundary
conditions. Only the artificial solution has zero vorticity at the wall. -/
theorem vorticity (cwz : CWZ2023Inputs) (hl : l ≠ 0) (hn : 0 < ν)
    (hq : 2 ≤ q) (he : q = |l| / ν) (hb : |l| ^ 3 ≤ 4 * q)
    (hv : ν < cwz.c9 * min |l| 1)
    (hs : l * lam.im ≤ min cwz.c7 cwz.c8 * |ν * l| ^ (1 / 2 : ℝ))
    (him : |lam.im| ≤ 1)
    (ho : IsRadialStrongZero Ω) (hr : IsRadialStrongZero R) (hg : RadialL2 G)
    (hp : MeridionalODE l ν lam Ω R G) (hw : R 1 = 0) (hd : deriv R 1 = 0) :
    |ν * l| ^ (1 / 2 : ℝ) * radL2Norm Ω ≤ vorticityConst cwz * radL2Norm G := by
  obtain ⟨U,V,hu,hv',hv0,hu1,hhom⟩ := meridional_boundary cwz hl hn hv hs
  obtain ⟨P,Q,hP,hQ,hQ0,hP0,hart,β,hβ,hsplit⟩ :=
    meridional_artificial ho hr hu hv' hp hhom hw hd hv0 hu1
  obtain ⟨ht, hU⟩ := corrector cwz hl hn hq he hb hv hs hu hv' hhom hv0 hu1
  obtain ⟨hdir,hdq⟩ := artificial cwz hl hn hq he hv hs him hP hQ hP0 hQ0 hg hart
  have hc := one_pos.trans_le cwz.hC
  have hc8 := cwz.hc8.1
  have hA := cwzATilde_pos l ν lam
  have hcoef : ‖β‖ ≤ cwz.C_cwz * cwzATilde l ν lam * ‖deriv Q 1‖ := by
    have h := mul_le_mul_of_nonneg_left ht (norm_nonneg β)
    rw [← norm_mul, hβ, norm_neg, ← mul_inv, ← div_eq_mul_inv,
      div_le_iff₀ (mul_pos hc hA), mul_comm] at h
    exact h
  have hsum : radL2Norm Ω ≤ radL2Norm P + ‖β‖ * radL2Norm U := by
    rw [radL2Norm_congr hsplit, ← radL2Norm_smul_eq]
    have hc' := hu.1.const_mul β
    exact radL2Norm_add_le _ _ (integrableOn_norm_sq_mul_r hP.1) (integrableOn_norm_sq_mul_r hc')
      (integrableOn_norm_mul_norm_mul_r hP.1 hc') (integrableOn_norm_sq_mul_r (hP.1.add hc'))
  let p := |ν * l| ^ (1 / 2 : ℝ)
  have hp0 : 0 ≤ p := Real.rpow_nonneg (abs_nonneg _) _
  have hcorr : p * (‖β‖ * radL2Norm U) ≤
      4 * cwz.C_cwz ^ 2 * cwz.c8⁻¹ * ((1 + 10 * cwz.C_cwz) * radL2Norm G) := by
    calc
      _ ≤ p * (cwz.C_cwz * cwzATilde l ν lam * ‖deriv Q 1‖ * radL2Norm U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (radL2Norm_nonneg _)) hp0
      _ = p * cwz.C_cwz * ‖deriv Q 1‖ * (cwzATilde l ν lam * radL2Norm U) := by ring
      _ ≤ p * cwz.C_cwz * ‖deriv Q 1‖ *
          (4 * cwz.C_cwz * cwz.c8⁻¹ * q ^ (1 / 3 : ℝ) * (‖lam‖ + 8)) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
      _ = 4 * cwz.C_cwz ^ 2 * cwz.c8⁻¹ * (p * q ^ (1 / 3 : ℝ) * (‖lam‖ + 8) * ‖deriv Q 1‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdq (by positivity)
  refine (mul_le_mul_of_nonneg_left hsum hp0).trans ?_
  rw [mul_add]
  exact (add_le_add hdir hcorr).trans_eq (by unfold vorticityConst; ring)

/-! ### Velocity recovery from the two physical equations -/

private lemma radial_quotient (hr : IsRadialStrongZero R) :
    IsRadialBoundedCont (fun r => R r / (r : ℂ)) := by
  have hc : ContinuousOn (dslope R 0) (Icc 0 1) := by
    intro r h
    rcases eq_or_ne r 0 with rfl | h0
    · exact (continuousAt_dslope_same.mpr (hr.2.2.1 _ h)).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne h0).mpr (hr.1 _ h)
  have he (r : ℝ) (h : 0 < r) : R r / (r : ℂ) = dslope R 0 r := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr h.ne'), mul_comm, ← Complex.real_smul]
    simpa [hr.2.2.2.1] using (sub_smul_dslope R 0 r).symm
  obtain ⟨hd,M,hM⟩ := continuousOn_toBoundedCont hc
  exact ⟨hd.congr (fun r h => he r h.1), M, fun r h => by dsimp only; rw [he r h.1]; exact hM r h⟩

/-- The divergence identity determines the axial component on the open
interval. Its values at the two endpoints do not enter the estimate. -/
theorem recovery (hl : l ≠ 0) (hr : IsRadialStrongZero R) (ho : IsRadialStrongZero Ω)
    (hw : R 1 = 0) (he : ∀ r ∈ Ioo (0 : ℝ) 1, deltaAxi l R r = Ω r)
    (hz : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.I * (l : ℂ) * Z r = -radialDivergence R r) :
    radL2Norm R ≤ (1 / (1 + l ^ 2)) * radL2Norm Ω ∧
    radL2Norm Z ≤ (1 / (|l| * Real.sqrt (1 + l ^ 2))) * radL2Norm Ω := by
  have hq := radial_quotient hr
  let b := Complex.I * (l : ℂ)
  have hb : b ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)
  let z := fun r => b⁻¹ * (-radialDivergence R r)
  have hzc : IsRadialBoundedCont z :=
    (continuousOn_toBoundedCont (continuousOn_const (c := b⁻¹))).mul
      (((continuousOn_toBoundedCont hr.2.1).add hq).neg)
  have hzz : ∀ r ∈ Ioo (0 : ℝ) 1, Z r = z r := by
    intro r h
    change Z r = b⁻¹ * _
    rw [← hz r h]
    exact (inv_mul_cancel_left₀ hb (Z r)).symm
  have hdiv : radL2Norm Z ≤ |l|⁻¹ * normV1 1 l R := by
    rw [radL2Norm_congr hzz]
    exact axis_divergence hl hr hzc hq hw (fun r h => by rw [← hzz r h]; exact hz r h)
  exact (prop_2_6_vel_recovery_axi hl R Ω Z
    ⟨integrableOn_norm_sq_mul_r hr.2.1, hq.integrableOn_norm_sq_mul_r,
      integrableOn_norm_sq_mul_r hr.1⟩
    (integrableOn_norm_sq_mul_r ho.1) (integrableOn_norm_mul_norm_mul_r ho.1 hr.1)
    (axis_green hr ho hq hw he) hdiv).2

lemma radial_weight (hr : IsRadialStrongZero R) :
    radL2Norm (fun r => (r : ℂ) * R r) ≤ radL2Norm R := by
  have hc := Complex.continuous_ofReal.continuousOn.mul hr.1
  rw [← one_mul (radL2Norm R)]
  apply radL2Norm_le_mul_of_pointwise zero_le_one _ _ (integrableOn_norm_sq_mul_r hr.1)
    (integrableOn_norm_sq_mul_r hc)
  intro r h
  rw [one_mul, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2.le

/-- A positive threshold independent of the disk eigenvalue estimate in
`LinearInputs`. The first term also ensures q ≥ 2. -/
def threshold (cwz : CWZ2023Inputs) (Lz : ℝ) : ℝ :=
  min (cwz.c9 / 2 * min (2 * Real.pi / Lz) 1)
    ((min cwz.c7 cwz.c8) ^ 2 * (2 * Real.pi / Lz) / (max 1 (c0Const ^ 2)))

lemma threshold_pos (cwz : CWZ2023Inputs) (hL : 0 < Lz) : 0 < threshold cwz Lz := by
  have h9 := cwz.hc9.1
  have h78 := lt_min cwz.hc7.1 cwz.hc8.1
  unfold threshold
  positivity

/-- Obtain all spectral and viscosity conditions for the CWZ input on
the line Re s = -c₀ ν, for either sign of the axial frequency. -/
theorem parameters (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : 0 < ν)
    (hv : ν ≤ threshold cwz Lz) (hl : 2 * Real.pi / Lz ≤ |l|)
    (hs : s.re = -c0Const * ν) :
    let z := s / (Complex.I * (l : ℂ)) + 1
    2 ≤ |l| / ν ∧ ν < cwz.c9 * min |l| 1 ∧
    l * z.im ≤ min cwz.c7 cwz.c8 * |ν * l| ^ (1 / 2 : ℝ) ∧ |z.im| ≤ 1 := by
  intro z
  have hlp : 0 < |l| := lt_of_lt_of_le (by positivity) hl
  have hc := lt_min cwz.hc7.1 cwz.hc8.1
  have h9 := cwz.hc9.1
  obtain ⟨hν1,hν2⟩ := le_min_iff.mp hv
  have hν : 2 * ν ≤ cwz.c9 * min |l| 1 := by
    have h := mul_le_mul_of_nonneg_left (min_le_min_right 1 hl) h9.le
    linarith only [hν1,h]
  have hνl : 2 * ν ≤ |l| := hν.trans
    ((mul_le_of_le_one_left (le_min hlp.le zero_le_one) cwz.hc9.2.le).trans (min_le_left _ _))
  refine ⟨(le_div_iff₀ hn).mpr hνl, by linarith only [hn,hν], ?_⟩
  have he : l * z.im = c0Const * ν := by
    rw [axial_lam_im (abs_pos.mp hlp), hs, neg_mul, neg_neg]
  have hsq : ν * c0Const ^ 2 ≤ (min cwz.c7 cwz.c8) ^ 2 * |l| := by
    have h := (le_div_iff₀ (by positivity)).mp hν2
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 (c0Const ^ 2)) hn.le).trans
      (h.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _)))
  have hs' : |l * z.im| ≤ min cwz.c7 cwz.c8 * |ν * l| ^ (1 / 2 : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [he, sq_abs, mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg _),
      abs_mul, abs_of_pos hn]
    linarith only [mul_le_mul_of_nonneg_left hsq hn.le]
  refine ⟨(le_abs_self _).trans hs', ?_⟩
  have hr : |ν * l| ^ (1 / 2 : ℝ) ≤ |l| := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff, abs_mul, abs_of_pos hn]
    exact ⟨hlp.le, by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hn,hνl]) hlp.le⟩
  have hb := hs'.trans ((mul_le_of_le_one_left (by positivity)
    ((min_le_left _ _).trans cwz.hc7.2.le)).trans hr)
  rw [abs_mul] at hb
  exact le_of_mul_le_mul_left (hb.trans_eq (mul_one _).symm) hlp

/-- The only loss from the period in this estimate is the inverse square
root of the minimum nonzero axial frequency. -/
def constant (cwz : CWZ2023Inputs) (Lz : ℝ) : ℝ :=
  vorticityConst cwz * (2 * Real.pi / Lz) ^ (-(1 / 2 : ℝ))

lemma constant_pos (cwz : CWZ2023Inputs) (hL : 0 < Lz) : 0 < constant cwz Lz :=
  mul_pos (vorticityConst_pos cwz) (Real.rpow_pos_of_pos (by positivity) _)

private lemma velocity_scale (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : 0 < ν)
    (hl : 2 * Real.pi / Lz ≤ |l|) {X : ℝ} (hx : |l| * X ≤ radL2Norm Ω)
    (ho : |ν * l| ^ (1 / 2 : ℝ) * radL2Norm Ω ≤ vorticityConst cwz * radL2Norm G) :
    X ≤ constant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2Norm G / |l|) := by
  have hα : 0 < 2 * Real.pi / Lz := by positivity
  have hlp := hα.trans_le hl
  have hK := vorticityConst_pos cwz
  have hp : 0 < |ν * l| ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hn.ne' (abs_pos.mp hlp))) _
  have hS := radL2Norm_nonneg G
  have hl' := Real.rpow_le_rpow_of_nonpos hα hl (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [← mul_div_assoc, le_div_iff₀ hlp, mul_comm X]
  refine hx.trans ?_
  calc
    _ ≤ (|ν * l| ^ (1 / 2 : ℝ))⁻¹ * (vorticityConst cwz * radL2Norm G) := by
      rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]; exact ho
    _ = vorticityConst cwz * |l| ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) * radL2Norm G := by
      rw [← Real.rpow_neg (abs_nonneg _), abs_mul, abs_of_pos hn, Real.mul_rpow hn.le hlp.le]
      ring
    _ ≤ _ := by
      unfold constant
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl' hK.le) (by positivity)) hS

/-- The estimate actually holds for the unweighted radial component too.
Here Ω is the meridional vorticity variable and R is W₂ in Proposition 3.4. -/
theorem physical_components (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : 0 < ν)
    (hv : ν ≤ threshold cwz Lz) (hl : 2 * Real.pi / Lz ≤ |l|)
    (hb : |l| ^ 3 ≤ 4 * (|l| / ν)) (hs : s.re = -c0Const * ν)
    (ho : IsRadialStrongZero Ω) (hr : IsRadialStrongZero R) (hg : RadialL2 G)
    (hp : MeridionalODE l ν (s / (Complex.I * (l : ℂ)) + 1) Ω R G)
    (hw : R 1 = 0) (hd : deriv R 1 = 0)
    (hz : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.I * (l : ℂ) * Z r = -radialDivergence R r) :
    radL2Norm R ≤ constant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2Norm G / |l|) ∧
    radL2Norm Z ≤ constant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2Norm G / |l|) := by
  have hlp : 0 < |l| := lt_of_lt_of_le (by positivity) hl
  have hl0 := abs_pos.mp hlp
  obtain ⟨hq,h9,h78,him⟩ := parameters cwz hL hn hv hl hs
  have hvort := vorticity cwz hl0 hn hq rfl hb h9 h78 him ho hr hg hp hw hd
  obtain ⟨hR,hZ⟩ := recovery hl0 hr ho hw (fun r h => (hp r h).2) hz
  refine ⟨velocity_scale cwz hL hn hl ?_ hvort, velocity_scale cwz hL hn hl ?_ hvort⟩
  · refine (mul_le_mul_of_nonneg_left hR hlp.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_of_le_one_left (radL2Norm_nonneg _)
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    nlinarith only [sq_nonneg (|l| - 1), sq_nonneg l, sq_abs l]
  · refine (mul_le_mul_of_nonneg_left hZ hlp.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_of_le_one_left (radL2Norm_nonneg _)
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact le_mul_of_one_le_right hlp.le (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))

/-- Appendix E.1, physical axisymmetric mode for either sign of l.
For R = uᵣ, Z = u_z and W = r R the equations on (0,1) are
  -ν Δ₍₁₎ Ω + i l (λ - r²) Ω = G,    Δ₍₁₎ R = Ω,    i l Z = -(R′ + R/r).
Here Δ₍₁₎ = (r ∂ᵣ)′/r - (1/r² + l²), λ = 1 + s/(i l). Both strong
profiles vanish at the axis, and R(1) = R′(1) = 0. There is no prescribed
trace for Ω at the wall. The threshold ensures |l|/ν ≥ 2. -/
theorem physical (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : 0 < ν)
    (hv : ν ≤ threshold cwz Lz) (hl : 2 * Real.pi / Lz ≤ |l|)
    (hb : |l| ^ 3 ≤ 4 * (|l| / ν)) (hs : s.re = -c0Const * ν)
    (ho : IsRadialStrongZero Ω) (hr : IsRadialStrongZero R) (hg : RadialL2 G)
    (hp : MeridionalODE l ν (s / (Complex.I * (l : ℂ)) + 1) Ω R G)
    (hw : R 1 = 0) (hd : deriv R 1 = 0)
    (hz : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.I * (l : ℂ) * Z r = -radialDivergence R r) :
    radL2Norm (fun r => (r : ℂ) * R r) ≤
      constant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2Norm G / |l|) ∧
    radL2Norm Z ≤ constant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2Norm G / |l|) := by
  obtain ⟨hR,hZ⟩ := physical_components cwz hL hn hv hl hb hs ho hr hg hp hw hd hz
  exact ⟨(radial_weight hr).trans hR,hZ⟩

/-! ### Application to physical resolvent solutions -/

/-- The threshold used elsewhere in the paper suffices under the existing
linear inputs. The radial result above needs no such input. -/
lemma threshold_of_nu0 (cwz : CWZ2023Inputs) (hL : 0 < Lz) (pde : LinearInputs Lz hL)
    (hn : 0 < ν) (hv : ν ≤ nu0Of cwz Lz) : ν ≤ threshold cwz Lz := by
  let α := 2 * Real.pi / Lz
  have hα : 0 < α := by unfold α; positivity
  have hc := lt_min cwz.hc7.1 cwz.hc8.1
  have he : c0Const = 1 / 4 := by
    unfold c0Const
    rw [min_eq_right (by linarith only [pde.lambda1_disk_gt] : 1 ≤ lambda1Disk),mul_one]
  apply le_min
  · have h9 : min cwz.c4' (min cwz.c5 (min cwz.c6 cwz.c9)) ≤ cwz.c9 := by simp [min_le_iff]
    refine (hv.trans (min_le_left _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [h9]) (le_min hα.le zero_le_one)
  · have hp := nu0_properties cwz hL pde hn hv (l := α) (abs_of_pos hα).symm.le
    have hmin : min cwz.c1 (min cwz.c3 (min cwz.c4 (min cwz.c5 (min cwz.c6
        (min cwz.c7 cwz.c8))))) ≤ min cwz.c7 cwz.c8 := by simp [min_le_iff]
    have h := mul_le_mul_of_nonneg_right hmin (by positivity : 0 ≤ |ν * α| ^ (1 / 2 : ℝ))
    have h0 := hp.2.2.2.1
    rw [he] at h0
    have hn' : ν ≤ min cwz.c7 cwz.c8 * |ν * α| ^ (1 / 2 : ℝ) := by
      linarith only [h, hp.2.1, h0]
    have hsq := pow_le_pow_left₀ hn.le hn' 2
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg _),
      abs_of_pos (mul_pos hn hα)] at hsq
    rw [he, max_eq_left (by norm_num : (1 / 4 : ℝ) ^ 2 ≤ 1), div_one]
    apply le_of_mul_le_mul_left _ hn
    change ν * ν ≤ ν * (min cwz.c7 cwz.c8 ^ 2 * α)
    linarith only [hsq]

/-- Reduced meridional force for radial and axial force components F and B. -/
def reducedForce (l : ℝ) (F B : ℝ → ℂ) (r : ℝ) : ℂ :=
  Complex.I * (l : ℂ) * (Complex.I * (l : ℂ) * F r - deriv B r)

variable {f u : Space3 → Space3C} {k : ℤ}

/-- On smooth data the existing smooth-extension input and angular projection
supply the regular profiles, both wall conditions and the explicit force. -/
theorem smooth_resolvent (cwz : CWZ2023Inputs) (hL : 0 < Lz) (pde : LinearInputs Lz hL)
    (hn : 0 < ν) (hv : ν ≤ threshold cwz Lz) (hs : s.re = -c0Const * ν)
    (hf : IsSmoothPeriodicPipe Lz f) (hsol : IsResolventSol Lz ν s f u) (hk : k ≠ 0)
    (hb : |axialWave Lz k| ^ 3 ≤ 4 * (|axialWave Lz k| / ν)) :
    let l := axialWave Lz k
    let G := reducedForce l (modeHatR Lz f 0 k) (modeHatZ Lz f 0 k)
    let A := constant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (radL2Norm G / |l|)
    RadialL2 G ∧ radL2Norm G ≤ 2 * |l| * modeNormH1 Lz f 0 k ∧
    radL2Norm (radialMoment (modeHatR Lz u 0 k)) ≤ A ∧
    radL2Norm (modeHatR Lz u 0 k) ≤ A ∧ radL2Norm (modeHatZ Lz u 0 k) ≤ A := by
  intro l G A
  obtain ⟨U,P,hU,hP,hu,he⟩ := pde.smooth_extension ν s f u hn hsol hf
  obtain ⟨g,Ω,_,hg,_,hr,ho,_,hz,_,hmom,hder⟩ :=
    axis_modes hL (C := 2) le_rfl hf hU.1 hu (mode_system hL hsol hf hU hP hu he 0 k)
  have hw := physical_wall hsol 0 k
  have hd := axis_wall hr hz hmom hw.1 hw.2.2
  have hl : 2 * Real.pi / Lz ≤ |l| := axial_wave_abs_ge hL hk
  have hl0 : l ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hl)
  have hmer := momentum_to_meridional hl0 hr ho hmom
  have hforce := (axis_force_estimates hmom hder hg).1
  obtain ⟨_,hm⟩ := hmom
  have heq : ∀ r ∈ Ioo (0 : ℝ) 1, g r = G r := fun r h => (hm r h).2.2.2.2.2.2.2
  have hG : RadialL2 G := by
    unfold RadialL2 at hg ⊢
    refine hg.congr_fun ?_ measurableSet_Ioo
    intro r h
    dsimp only
    rw [heq r h]
  rw [radL2Norm_congr heq] at hforce
  obtain ⟨hR,hZ⟩ := physical_components cwz hL hn hv hl hb hs ho hr hg hmer hw.1 hd
    (Z := modeHatZ Lz u 0 k) (fun r h => (hm r h).2.2.2.2.2.1)
  rw [radL2Norm_congr heq] at hR hZ
  exact ⟨hG,hforce,(radial_weight hr).trans hR,hR,hZ⟩

open Filter Topology

private lemma moment_le (hL : 0 < Lz) (hu : MemLp u 2 (pipeMeasure Lz)) (k : ℤ) :
    radL2Norm (radialMoment (modeHatR Lz u 0 k)) ≤ radL2Norm (modeHatR Lz u 0 k) := by
  let R := fourierCoeffCyl Lz (compR_C u) 0 k
  have hr : MemLp R 2 radialMeasure := coeff_finite hL (cylindrical_mem hu).1 0 k
  have hm : AEStronglyMeasurable (radialMoment R) radialMeasure :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul hr.aestronglyMeasurable
  have he : radL2Norm (radialMoment (modeHatR Lz u 0 k)) = radL2Norm (radialMoment R) :=
    radL2Norm_congr fun r h => congrArg ((r : ℂ) * ·) (hat_value R h)
  rw [he]
  change radL2Norm (radialMoment R) ≤ radL2Norm (reflectNoSlip R)
  rw [hat_norm, rad_norm hm, rad_norm hr.aestronglyMeasurable]
  apply ENNReal.toReal_mono hr.ne
  apply eLpNorm_mono_ae hm
  filter_upwards [radial_unit] with r hr'
  change ‖(r : ℂ) * R r‖ ≤ ‖R r‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hr'.2.le

/-- Density transfer at fixed s. The qualitative inverse bound multiplies
only the approximation error and disappears as the smooth forces converge.
This formulation applies to a general zero-axial-mean H¹ force. -/
theorem resolvent_H1 (cwz : CWZ2023Inputs) (hL : 0 < Lz) (pde : LinearInputs Lz hL)
    (hn : 0 < ν) (hv : ν ≤ nu0Of cwz Lz) (hs : s.re = -c0Const * ν)
    (hf : InH1Pipe Lz f) (hsol : IsResolventSol Lz ν s f u)
    (hax : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) (hk : k ≠ 0)
    (hb : |axialWave Lz k| ^ 3 ≤ 4 * (|axialWave Lz k| / ν)) :
    let A := 2 * constant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * modeNormH1 Lz f 0 k
    radL2Norm (radialMoment (modeHatR Lz u 0 k)) ≤ A ∧
    radL2Norm (modeHatR Lz u 0 k) ≤ A ∧ radL2Norm (modeHatZ Lz u 0 k) ≤ A := by
  intro A
  have hl := axial_wave_abs_ge hL hk
  have hlp : 0 < |axialWave Lz k| := lt_of_lt_of_le (by positivity) hl
  have hμ := (nu0_properties cwz hL pde hn hv hl).2.2.2.1
  have hker := lemma_3_4_spectral_margin cwz hL pde hn hv s
    (by linarith only [hs,hμ,mul_pos (c0Const_pos_and_lt pde).1 hn])
  obtain ⟨F,hF,hlim,hfreq⟩ := pde.smooth_modal f hf.1 hax
  obtain ⟨B,_,hB⟩ := pde.fixed_bound hn s hker
  obtain ⟨D,hD0,hD⟩ := component_bound hL pde hn hker
  let K := 2 * constant cwz Lz * ν ^ (-(1 / 2 : ℝ))
  have ht : Tendsto (fun j => K * modeNormH1 Lz (F j) 0 k + D * (B * normL2Pipe Lz (F j - f)))
      atTop (𝓝 A) := by
    simpa only [mul_zero,add_zero] using
      (((hfreq 0 k).2.1 hf).const_mul K).add ((hlim.const_mul B).const_mul D)
  have hstep (j : ℕ) :
      let E := K * modeNormH1 Lz (F j) 0 k + D * (B * normL2Pipe Lz (F j - f))
      radL2Norm (modeHatR Lz u 0 k) ≤ E ∧ radL2Norm (modeHatZ Lz u 0 k) ≤ E := by
    intro E
    obtain ⟨hsm,h₂,ha⟩ := hF j
    obtain ⟨v,hv'⟩ := (hB (F j) h₂.1.1 ha).1
    have hd := hsol.sub hL hv'
    have ha' : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (f - F j) x = 0 := by
      filter_upwards [axial_mix hf.1 h₂.1.1 1 (-1), hax, ha] with x hx hy hz
      simpa only [neg_smul,one_smul,← sub_eq_add_neg,hy,hz,sub_zero] using hx
    have hd' := (hB _ (hf.1.sub h₂.1.1) ha').2 _ hd
    have hnorm : normL2Pipe Lz (f - F j) = normL2Pipe Lz (F j - f) := by
      unfold normL2Pipe normLpPipe
      rw [eLpNorm_sub_comm]
    rw [hnorm] at hd'
    obtain ⟨_,hforce,_,hR,hZ⟩ :=
      smooth_resolvent cwz hL pde hn (threshold_of_nu0 cwz hL pde hn hv) hs hsm hv' hk hb
    have hforce' := (div_le_iff₀ hlp).mpr
      (hforce.trans_eq (show 2 * |axialWave Lz k| * modeNormH1 Lz (F j) 0 k =
        2 * modeNormH1 Lz (F j) 0 k * |axialWave Lz k| by ring))
    have hK := constant_pos cwz hL
    have hbound := (mul_le_mul_of_nonneg_left hforce'
      (by positivity : 0 ≤ constant cwz Lz * ν ^ (-(1 / 2 : ℝ)))).trans_eq
      (show constant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * (2 * modeNormH1 Lz (F j) 0 k) =
        K * modeNormH1 Lz (F j) 0 k by unfold K; ring)
    have hcomp (m) (hm : m ∈ ({modeHatR,modeHatTheta,modeHatZ} : Set _))
        (hvj : radL2Norm (m Lz v 0 k) ≤ K * modeNormH1 Lz (F j) 0 k) :
        radL2Norm (m Lz u 0 k) ≤ E :=
      (mode_triangle hL hsol.1.1.1.1 hv'.1.1.1.1 0 k m hm).trans
        (add_le_add hvj ((hD _ hd.2.1 0 k m hm).trans (mul_le_mul_of_nonneg_left hd' hD0.le)))
    exact ⟨hcomp modeHatR (by simp) (hR.trans hbound), hcomp modeHatZ (by simp) (hZ.trans hbound)⟩
  have hr := le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun j => (hstep j).1)
  have hz := le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun j => (hstep j).2)
  exact ⟨(moment_le hL hsol.1.1.1.1 k).trans hr,hr,hz⟩

/-- The independent swirl equation with zero source has only the zero
regular Dirichlet solution on the same spectral line. -/
theorem unforced_swirl (cwz : CWZ2023Inputs) (hL : 0 < Lz) (hn : 0 < ν)
    (hv : ν ≤ threshold cwz Lz) (hl : 2 * Real.pi / Lz ≤ |l|)
    (hs : s.re = -c0Const * ν) {U : ℝ → ℂ} (hu : IsRadialStrongZero U) (hw : U 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, -(ν : ℂ) * deltaAxi l U r +
      Complex.I * (l : ℂ) * (s / (Complex.I * (l : ℂ)) + 1 - ((r ^ 2 : ℝ) : ℂ)) * U r = 0) :
    ∀ r ∈ Ioo (0 : ℝ) 1, U r = 0 := by
  obtain ⟨_,h9,h78,_⟩ := parameters cwz hL hn hv hl hs
  have hl0 : l ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hl)
  have hd := (cwz.prop_7_1_7_2 l ν _ hl0 hn h9 h78).1 U 0 hu (by simp [RadialL2]) he hw
  have hm : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * ‖U r‖ :=
    setIntegral_nonneg measurableSet_Ioo (fun _ _ => by positivity)
  have hp : 0 < |ν * l| ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hn.ne' hl0)) _
  rw [show radL2Norm 0 = 0 by simp [radL2Norm], mul_zero] at hd
  apply regular_zero_of_radL2 hu
  exact le_antisymm (nonpos_of_mul_nonpos_right
    ((le_add_of_nonneg_right (by positivity)).trans hd)
    (add_pos_of_pos_of_nonneg hp (by positivity))) (radL2Norm_nonneg _)

end ViscousAxis

open MeasureTheory

/-- Summed physical mode estimate for the axisymmetric part of the box
ν l² ≤ 4, with the same H¹ forcing norm used for the other frequencies. -/
theorem viscous_axis (cwz : CWZ2023Inputs) {Lz ν : ℝ} (hL : 0 < Lz)
    (pde : LinearInputs Lz hL) (hn : 0 < ν) (hv : ν ≤ nu0Of cwz Lz)
    {s : ℂ} (hs : s.re = -(c0Const * ν)) {f u : Space3 → Space3C}
    (hf : InH1Pipe Lz f) (hu : IsResolventSol Lz ν s f u)
    (hax : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) {k : ℤ} (hk : k ≠ 0)
    (hbox : ν * (axialWave Lz k) ^ 2 ≤ 4) :
    radL2Norm (fun r => (r : ℂ) * modeHatR Lz u 0 k r) + radL2Norm (modeHatZ Lz u 0 k) ≤
      4 * ViscousAxis.constant cwz Lz * ν ^ (-(1 / 2 : ℝ)) * modeNormH1 Lz f 0 k := by
  have hb : |axialWave Lz k| ^ 3 ≤ 4 * (|axialWave Lz k| / ν) := by
    rw [← mul_div_assoc, le_div_iff₀ hn, pow_succ, sq_abs]
    linarith only [mul_le_mul_of_nonneg_right hbox (abs_nonneg (axialWave Lz k))]
  rw [← neg_mul] at hs
  obtain ⟨hW,_,hZ⟩ := ViscousAxis.resolvent_H1 cwz hL pde hn hv hs hf hu hax hk hb
  exact (add_le_add hW hZ).trans_eq (by ring)

end PipePoiseuille
