-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Theorem11

/-!
# Appendix E. Purely axial forcing in the radial resolvent

The axial coefficient is the Fourier coefficient of the physical source.
Its radial derivative is one entry of the Cartesian gradient of the projected
vector field on the radial line. This gives the one-derivative estimate for
the explicit reduced forces, without a smoothness assumption on any solution.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace ViscousForcing

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {Lz ν l : ℝ} {s : ℂ} {f u : Space3 → Space3C} {n k : ℤ}

/-- Meridional source, with B the axial Fourier coefficient of the force. -/
def Gθ (l : ℝ) (B : ℝ → ℂ) (r : ℝ) : ℂ :=
  -(Complex.I * (l : ℂ)) * deriv B r

/-- First source of the coupled system. -/
def F₁ (l : ℝ) (B : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * Gθ l B r

/-- Second source of the coupled system after pressure elimination. -/
def F₂ (n : ℤ) (l : ℝ) (B : ℝ → ℂ) (r : ℝ) : ℂ :=
  F₁ l B r - 2 * (n : ℂ) ^ 2 / angularDenom n l r * (Complex.I * (l : ℂ) * B r)

lemma horizontal_zero (hax : ∀ x, f x 0 = 0 ∧ f x 1 = 0) (Lz : ℝ) (n k : ℤ) :
    modeHatR Lz f n k = (fun _ => 0) ∧ modeHatTheta Lz f n k = (fun _ => 0) := by
  have h₀ (x) := (hax x).1
  have h₁ (x) := (hax x).2
  constructor <;> funext r <;>
    simp [modeHatR, modeHatTheta, reflectNoSlip, fourierCoeffCyl, compR_C,
      compTheta_C, WfieldC, h₀, h₁]

lemma axial_smooth (hf : IsSmoothPeriodicPipe Lz f) (n k : ℤ) :
    ContDiff ℝ ∞ (modeHatZ Lz f n k) := by
  have hc : ContDiff ℝ ∞ (compZ_C f) := (vecComp_periodic hf 2).1
  rw [show modeHatZ Lz f n k = fun r => modeAvg Lz (compZ_C f) n k (linePt r)
    from funext (Frame.coeff_line _ _ _)]
  exact line_smooth (modeAvg_smooth hc Lz n k)

/-- The derivative costs at most one modal H¹ norm, uniformly in both indices. -/
theorem axial_deriv_le (hL : 0 < Lz) (hf : IsSmoothPeriodicPipe Lz f) (n k : ℤ) :
    radL2Norm (deriv (modeHatZ Lz f n k)) ≤ modeNormH1 Lz f n k := by
  obtain ⟨E, _, hc, _, hp, _, hE, _, hv⟩ := mode_energies hL hf n k
  obtain ⟨hj, hsq, hpt⟩ := root_energy hc hp
  let J : ℝ → ℂ := fun r => (Real.sqrt (E r) : ℂ)
  have hj' : radL2Norm J ≤ modeNormH1 Lz f n k :=
    le_of_sq_le_sq (hsq.trans_le hE) (Real.sqrt_nonneg _)
  have hd := radialL2_smooth (smooth_deriv (axial_smooth hf n k)).continuous
  have hz (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      modeHatZ Lz f n k r = lineC (vecAvg Lz n k f) 2 r :=
    (line_coeff hf.1 n k hr.1).2.2
  refine le_trans (radL2Norm_le_mul_of_pointwise zero_le_one J _ hj hd ?_) (by rwa [one_mul])
  intro r hr
  rw [one_mul, (radial_equal hz n (axialWave Lz k) hr).1,
    lineC_deriv (vecAvg_mode hf.1 Lz n k)]
  exact norm_of_square (hpt r) ((one_entry
    (fun p => gradT (vecAvg Lz n k f) p (linePt r)) (0, 2)).trans_eq (hv r hr.1.le).1)

/-- Axisymmetric force estimate. It also controls the common derivative
term in every angular mode. -/
theorem Gθ_bound (hL : 0 < Lz) (hf : IsSmoothPeriodicPipe Lz f) (n k : ℤ) :
    let l := axialWave Lz k
    let B := modeHatZ Lz f n k
    RadialL2 (Gθ l B) ∧ radL2Norm (Gθ l B) ≤ |l| * modeNormH1 Lz f n k := by
  intro l B
  have hd : Continuous (deriv B) := (smooth_deriv (axial_smooth hf n k)).continuous
  refine ⟨radialL2_smooth (continuous_const.mul hd), ?_⟩
  unfold Gθ
  rw [radL2Norm_smul_eq, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (axial_deriv_le hL hf n k) (abs_nonneg _)

/-- Appendix E, (axial-forces) and (S-bound), for the reduced pair. The
constant is independent of the period and of both signed frequencies. -/
theorem pair_bound (hL : 0 < Lz) (hf : IsSmoothPeriodicPipe Lz f) (hn : n ≠ 0) (k : ℤ) :
    let l := axialWave Lz k
    let B := modeHatZ Lz f n k
    RadialL2 (F₁ l B) ∧ RadialL2 (F₂ n l B) ∧
      radL2PairNorm (F₁ l B) (F₂ n l B) ≤ 4 * |l| * modeNormH1 Lz f n k := by
  intro l B
  let H : ℝ → ℂ := fun r =>
    2 * (n : ℂ) ^ 2 / angularDenom n l r * (Complex.I * (l : ℂ) * B r)
  have hb : Continuous B := (axial_smooth hf n k).continuous
  have hd : Continuous (deriv B) := (smooth_deriv (axial_smooth hf n k)).continuous
  have hc : Continuous (F₁ l B) := Complex.continuous_ofReal.mul (continuous_const.mul hd)
  have hh : Continuous H := (denominator_continuous hn l).mul (continuous_const.mul hb)
  have h₁ : RadialL2 (F₁ l B) := radialL2_smooth hc
  have h₂ : RadialL2 (F₂ n l B) := radialL2_smooth (hc.sub hh)
  obtain ⟨hg, hg'⟩ := Gθ_bound hL hf n k
  have ha : radL2Norm (F₁ l B) ≤ |l| * modeNormH1 Lz f n k := by
    refine le_trans (radL2Norm_le_mul_of_pointwise zero_le_one _ _ hg h₁ ?_) (by rwa [one_mul])
    intro r hr
    rw [F₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg _)
  have hz : radL2Norm B ≤ modeNormH1 Lz f n k := by
    refine le_trans ?_ (mode_norm_order hL f n k).2.1
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have he : radL2Norm H ≤ 2 * |l| * modeNormH1 Lz f n k := by
    refine le_trans (radL2Norm_le_mul_of_pointwise (by positivity) B H
      (radialL2_smooth hb) (radialL2_smooth hh) ?_) (mul_le_mul_of_nonneg_left hz (by positivity))
    intro r _
    unfold H
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_assoc 2 |l|]
    exact mul_le_mul_of_nonneg_right (divergence_weight hn l r) (by positivity)
  have ht : radL2Norm (F₂ n l B) ≤ radL2Norm (F₁ l B) + radL2Norm H :=
    radL2Norm_sub_le_bc (bounded_smooth hc) (bounded_smooth hh)
  refine ⟨h₁, h₂, (radL2PairNorm_le_add _ _).trans ?_⟩
  linarith only [ha, he, ht]

/-- The local forcing of the momentum equations becomes exactly the two
axial sources on the open interval. The divergence reduces to i l B there. -/
theorem nonaxis_sources {W U T Z B P D J F G A M H : ℝ → ℂ}
    (hb : ContDiff ℝ ∞ B)
    (hm : ModalMomentum n l ν s W U T Z (fun _ => 0) (fun _ => 0) B P D J)
    (hf : LocalForcing n l (fun _ => 0) B D F A M H)
    (hg : ∀ r ∈ Ioo (0 : ℝ) 1, G r = A r - (delta1Coeff n l r : ℂ) * M r - H r) :
    ∀ r ∈ Ioo (0 : ℝ) 1, F r = F₁ l B r ∧ G r = F₂ n l B r := by
  have hD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      D r = Complex.I * (l : ℂ) * B r := by
    simpa using (hm.2.2 r hr).2.2.2.2.2.1
  intro r hr
  have hd : deriv D r = Complex.I * (l : ℂ) * deriv B r :=
    (radial_equal (g := fun t => Complex.I * (l : ℂ) * B t) hD n l hr).1.trans
      ((smooth_has hb r).const_mul _).deriv
  obtain ⟨ha, hm', hh, hf'⟩ := hf r hr
  have ha' : A r = 0 := by simp [ha, deltaHat]
  have hm0 : M r = 0 := by simp [hm']
  rw [hf', hg r hr, hh, hd, hD r hr, ha', hm0]
  unfold F₂ F₁ Gθ
  constructor <;> ring

/-- Curl of the physical forcing when the radial component vanishes. -/
theorem axis_source {R Z Ω B G : ℝ → ℂ}
    (hm : AxisMomentum l ν s R Z Ω (fun _ => 0) B G) :
    ∀ r ∈ Ioo (0 : ℝ) 1, G r = Gθ l B r := by
  obtain ⟨P, hp⟩ := hm
  intro r hr
  obtain ⟨_, _, _, _, _, _, _, hg⟩ := hp r hr
  rw [hg, Gθ]
  ring

/-- The physical non-axisymmetric mode with pressure eliminated. The three
velocity hats are kept in the kinematic identities for velocity recovery. -/
structure NonaxisData (Lz ν : ℝ) (s : ℂ) (f u : Space3 → Space3C)
    (n k : ℤ) (W W₁ U : ℝ → ℂ) : Prop where
  hW : IsRadialStrongZero W
  hW₁ : IsRadialStrongZero W₁
  hU : IsRadialStrongZero U
  hF₁ : RadialL2 (F₁ (axialWave Lz k) (modeHatZ Lz f n k))
  hF₂ : RadialL2 (F₂ n (axialWave Lz k) (modeHatZ Lz f n k))
  ode : let l := axialWave Lz k
        let B := modeHatZ Lz f n k
        CoupledODE n l ν (s / (Complex.I * (l : ℂ)) + 1) W W₁ U (F₁ l B) (F₂ n l B)
  wall : W 1 = 0
  deriv_wall : deriv W 1 = 0
  match_wall : U 1 = W₁ 1
  bound : let l := axialWave Lz k
          let B := modeHatZ Lz f n k
          radL2PairNorm (F₁ l B) (F₂ n l B) ≤ 4 * |l| * modeNormH1 Lz f n k
  quotient : IsRadialBoundedCont (fun r => W r / (r : ℂ))
  lap : IsRadialBoundedCont (deltaHat n (axialWave Lz k) W)
  hR : IsRadialBoundedCont (modeHatR Lz u n k)
  hT : IsRadialBoundedCont (modeHatTheta Lz u n k)
  hZ : IsRadialBoundedCont (modeHatZ Lz u n k)
  green : -(radInner W₁ W) = sesqA1 n (axialWave Lz k) W W
  kin : let l := axialWave Lz k
        ∀ r ∈ Ioo (0 : ℝ) 1, modeHatR Lz u n k r = W r / (r : ℂ) ∧
          deltaHat n l W r = W₁ r + (delta1Coeff n l r : ℂ) * deriv W r ∧
          2 * Complex.I * (l : ℂ) * modeHatZ Lz u n k r = U r - deltaHat n l W r ∧
          Complex.I * (n : ℂ) * modeHatTheta Lz u n k r =
            -deriv W r - Complex.I * (l : ℂ) * (r : ℂ) * modeHatZ Lz u n k r

/-- Axial recovery in the form used after subtracting the common profile. -/
lemma NonaxisData.axial {W W₁ U : ℝ → ℂ} (h : NonaxisData Lz ν s f u n k W W₁ U) :
    ∀ r ∈ Ioo (0 : ℝ) 1, 2 * Complex.I * (axialWave Lz k : ℂ) * modeHatZ Lz u n k r =
      U r - W₁ r - (delta1Coeff n (axialWave Lz k) r : ℂ) * deriv W r := by
  intro r hr
  obtain ⟨_, hΔ, hz, _⟩ := h.kin r hr
  rw [hz, hΔ, sub_add_eq_sub_sub]

/-- Recover the physical radial moment in the norm of Appendix E. -/
lemma NonaxisData.moment {W W₁ U : ℝ → ℂ} (h : NonaxisData Lz ν s f u n k W W₁ U) :
    radL2Norm (fun r => (r : ℂ) * modeHatR Lz u n k r) = radL2Norm W := by
  refine radL2Norm_congr fun r hr => ?_
  rw [(h.kin r hr).1, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.1.ne')]

/-- Pair estimate with the frequency factor cancelled. -/
lemma NonaxisData.div_bound {W W₁ U : ℝ → ℂ} (h : NonaxisData Lz ν s f u n k W W₁ U)
    (hl : axialWave Lz k ≠ 0) :
    let l := axialWave Lz k
    let B := modeHatZ Lz f n k
    radL2PairNorm (F₁ l B) (F₂ n l B) / |l| ≤ 4 * modeNormH1 Lz f n k := by
  intro l B
  exact (div_le_iff₀ (abs_pos.mpr hl)).mpr (h.bound.trans_eq (by ring))

/-- The axisymmetric mode with the physical clamped conditions on R and
the homogeneous swirl equation. No wall condition on Ω is imposed. -/
structure AxisData (Lz ν : ℝ) (s : ℂ) (f u : Space3 → Space3C) (k : ℤ) (Ω : ℝ → ℂ) : Prop where
  hΩ : IsRadialStrongZero Ω
  hR : IsRadialStrongZero (modeHatR Lz u 0 k)
  hG : RadialL2 (Gθ (axialWave Lz k) (modeHatZ Lz f 0 k))
  ode : let l := axialWave Lz k
        MeridionalODE l ν (s / (Complex.I * (l : ℂ)) + 1) Ω (modeHatR Lz u 0 k)
          (Gθ l (modeHatZ Lz f 0 k))
  wall : modeHatR Lz u 0 k 1 = 0
  deriv_wall : deriv (modeHatR Lz u 0 k) 1 = 0
  div : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.I * (axialWave Lz k : ℂ) * modeHatZ Lz u 0 k r =
    -radialDivergence (modeHatR Lz u 0 k) r
  bound : let l := axialWave Lz k
          radL2Norm (Gθ l (modeHatZ Lz f 0 k)) ≤ |l| * modeNormH1 Lz f 0 k
  quotient : IsRadialBoundedCont (fun r => modeHatR Lz u 0 k r / (r : ℂ))
  hZ : IsRadialBoundedCont (modeHatZ Lz u 0 k)
  green : normV1 1 (axialWave Lz k) (modeHatR Lz u 0 k) ^ 2 ≤ -(radInner Ω (modeHatR Lz u 0 k)).re
  hT : IsRadialStrongZero (modeHatTheta Lz u 0 k)
  swirl_wall : modeHatTheta Lz u 0 k 1 = 0
  swirl : let l := axialWave Lz k
          let lam := s / (Complex.I * (l : ℂ)) + 1
          let T := modeHatTheta Lz u 0 k
          ∀ r ∈ Ioo (0 : ℝ) 1, -(ν : ℂ) * deltaAxi l T r +
            Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * T r = 0

/-- Meridional estimate with the frequency factor cancelled. -/
lemma AxisData.div_bound {Ω : ℝ → ℂ} (h : AxisData Lz ν s f u k Ω)
    (hl : axialWave Lz k ≠ 0) :
    let l := axialWave Lz k
    radL2Norm (Gθ l (modeHatZ Lz f 0 k)) / |l| ≤ modeNormH1 Lz f 0 k := by
  intro l
  exact (div_le_iff₀ (abs_pos.mpr hl)).mpr (h.bound.trans_eq (mul_comm _ _))

/-- The coupled equations of a physical non-axisymmetric mode. The only
use of the existing linear input record is its smooth extension theorem. -/
theorem nonaxis (hL : 0 < Lz) (pde : LinearInputs Lz hL) (hν : 0 < ν)
    (hsol : IsResolventSol Lz ν s f u) (hf : IsSmoothPeriodicPipe Lz f)
    (hax : ∀ x, f x 0 = 0 ∧ f x 1 = 0) (hn : n ≠ 0) (hk : k ≠ 0) :
    ∃ W W₁ U, NonaxisData Lz ν s f u n k W W₁ U := by
  let l := axialWave Lz k
  have hl : l ≠ 0 := mul_ne_zero (div_ne_zero (by positivity) hL.ne') (Int.cast_ne_zero.mpr hk)
  obtain ⟨V, Q, hV, hQ, hv, he⟩ := pde.smooth_extension ν s f u hν hsol hf
  have hsys := mode_system hL hsol hf hV hQ hv he n k
  obtain ⟨W, W₁, U, F, G, A, M, H, hreg, hg, hkin, P, D, J, hm, hforce, _⟩ :=
    nonaxis_modes hL le_rfl hf hV.1 hv hn hsys
  obtain ⟨_, _, hw, hw₁, hu, hq, hΔ, hr, hz, ht, _⟩ := hreg
  obtain ⟨hw0, hd, hmatch⟩ :=
    nonaxis_wall hn l hr ht hz hw hw₁ hu (physical_wall hsol n k) hkin
  have hgreen := nonaxis_green hn l hw hw₁ hq hw0 (fun r h => (hkin r h).2.1)
  have hpress := modal_to_pressure hn hw hw₁ hu hm hforce
    (fun r h => (hkin r h).2.1) (fun r h => (hkin r h).2.2.1) (fun r h => (hkin r h).2.2.2)
  have hc := pressure_system_to_coupled hn hl hw hpress (fun r h => (hkin r h).2.1) hg
  obtain ⟨hfr, hft⟩ := horizontal_zero hax Lz n k
  have hm0 : radialMoment (modeHatR Lz f n k) = (fun _ => 0) := by
    funext r
    simp [radialMoment, hfr]
  rw [hm0, hft] at hm
  rw [hm0] at hforce
  have hfg := nonaxis_sources (axial_smooth hf n k) hm hforce hg
  obtain ⟨hf₁, hf₂, hbound⟩ := pair_bound hL hf hn k
  refine ⟨W, W₁, U, hw, hw₁, hu, hf₁, hf₂, ?_, hw0, hd, hmatch, hbound,
    hq, hΔ, hr, ht, hz, hgreen, hkin⟩
  intro _ _ r h
  obtain ⟨h₁, h₂, h₃⟩ := hc r h
  exact ⟨h₁.trans (hfg r h).1, h₂.trans (hfg r h).2, h₃⟩

/-- The physical meridional equations with the axial force, divergence
and homogeneous swirl equation. No restriction on the spectral parameter
or axial mean of the source is needed for either reduction. -/
theorem axis (hL : 0 < Lz) (pde : LinearInputs Lz hL) (hν : 0 < ν)
    (hsol : IsResolventSol Lz ν s f u) (hf : IsSmoothPeriodicPipe Lz f)
    (hax : ∀ x, f x 0 = 0 ∧ f x 1 = 0) (hk : k ≠ 0) :
    ∃ Ω, AxisData Lz ν s f u k Ω := by
  let l := axialWave Lz k
  have hl : l ≠ 0 := mul_ne_zero (div_ne_zero (by positivity) hL.ne') (Int.cast_ne_zero.mpr hk)
  obtain ⟨V, Q, hV, hQ, hv, he⟩ := pde.smooth_extension ν s f u hν hsol hf
  have hsys := mode_system hL hsol hf hV hQ hv he 0 k
  obtain ⟨G, Ω, _, _, ht, hr, ho, hq, hz, hsw, hm, _⟩ := axis_modes hL le_rfl hf hV.1 hv hsys
  obtain ⟨hw, htw, hzw⟩ := physical_wall hsol 0 k
  have hd := axis_wall hr hz hm hw hzw
  have hmer := momentum_to_meridional hl hr ho hm
  have hgreen := axis_green hr ho hq hw (fun r h => (hmer r h).2)
  obtain ⟨hfr, hft⟩ := horizontal_zero hax Lz 0 k
  rw [hfr] at hm
  rw [hft] at hsw
  have hsrc := axis_source hm
  obtain ⟨P, hp⟩ := hm
  obtain ⟨hg, hbound⟩ := Gθ_bound hL hf 0 k
  refine ⟨Ω, ho, hr, hg, ?_, hw, hd, fun r h => (hp r h).2.2.2.2.2.1,
    hbound, hq, hz, hgreen, ht, htw, ?_⟩
  · intro _ r h
    exact ⟨(hmer r h).1.trans (hsrc r h), (hmer r h).2⟩
  · dsimp only
    intro r h
    have h₁ := hsw r h
    unfold profileTimes at h₁
    rw [mul_sub (Complex.I * (axialWave Lz k : ℂ)), mul_add, mul_div_cancel₀ _
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)), Complex.ofReal_pow]
    linear_combination h₁

end ViscousForcing
end PipePoiseuille
