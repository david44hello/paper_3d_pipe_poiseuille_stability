-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.TransportEnergy
public import PipePoiseuille.Proofs.ViscousAxialLift
public import PipePoiseuille.Proofs.ViscousPoincare
public import PipePoiseuille.Proofs.Section3Core

/-!
# Appendix E.1, viscous estimate for the axial mean with L² data

The two velocities are pipe fields. The horizontal field solves the projected
heat equation, and its radial moment forces the axial field. Local gradient
integrability and continuity at zero suffice for the energy test. Global
spacetime integrability, including that of the lift, is a conclusion.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology

/-- A weighted, axially constant component on the positive half-line. The
forcing is written pointwise so that its global L² membership can be proved
after estimating the horizontal velocity. The cutoff only affects time
differentiability. No Sobolev regularity at time zero is required. -/
structure MeanLinearComponent (Lz ν σ T : ℝ) (V : ℝ → PipeVelocity Lz)
    (F : ℝ → Space3 → Space3C) : Prop where
  cont : ContinuousOn V (Ici 0)
  diff : ∀ t, 0 < t → t ≠ T → DifferentiableAt ℝ V t
  localGrad : ∀ R > (0 : ℝ),
    IntegrableOn (fun t => normGradL2Pipe Lz (V t) ^ 2) (Ioc 0 R)
  field : ∀ᵐ t : ℝ, 0 < t → InDomainLnu Lz (V t) ∧
    (∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz 2 (V t) x = 0) ∧
    ∃ P, InH1Pipe Lz P ∧ IsAxialPeriodic Lz P ∧
      ∀ᵐ x ∂pipeMeasure Lz, deriv V t x - (ν : ℂ) • weakLapPipe Lz (V t) x +
        weakGradPipeC Lz P x = σ • V t x + F t x

/-- The split equations for the axial mean. The only two prescribed source
signals are the external forces. The lift has the positive forcing sign. -/
structure MeanLinearOrbit (Lz ν σ T : ℝ) (V Z : ℝ → PipeVelocity Lz)
    (G H : TimeL2 (PipeVelocity Lz)) : Prop where
  horizontal : MeanLinearComponent Lz ν σ T V (fun t x => G t x)
  axial : MeanLinearComponent Lz ν σ T Z (fun t x => H t x + viscousLift (V t) x)
  split : ∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂pipeMeasure Lz,
    V t x 2 = 0 ∧ Z t x 0 = 0 ∧ Z t x 1 = 0

variable {Lz ν σ T : ℝ} {V Z : ℝ → PipeVelocity Lz}
  {F : ℝ → Space3 → Space3C} {G H : TimeL2 (PipeVelocity Lz)}

/-- The two terms in E₀, with an ordinary supremum by L² continuity. -/
def meanLinearE0 (ν : ℝ) (V : ℝ → PipeVelocity Lz) : ℝ :=
  sSup ((fun t => ‖V t‖) '' Ici 0) +
    Real.sqrt ν * Real.sqrt (∫ t in Ioi (0 : ℝ), normGradL2Pipe Lz (V t) ^ 2)

/-- Green's identity for the projected heat equation allows a nonzero
axial mean. In particular the pressure does no work on either component. -/
lemma meanLinear_pairing {U D B : PipeVelocity Lz} {P : Space3 → ℂ}
    (hL : 0 < Lz) (hu : InDomainLnu Lz U) (hp : InH1Pipe Lz P)
    (he : ∀ᵐ x ∂pipeMeasure Lz, D x - (ν : ℂ) • weakLapPipe Lz U x +
      weakGradPipeC Lz P x = σ • U x + B x) :
    inner ℝ U D = σ * ‖U‖ ^ 2 - ν * normGradL2Pipe Lz U ^ 2 + inner ℝ U B := by
  have hstep : ∀ᵐ x ∂pipeMeasure Lz, inner ℝ (U x) (D x) =
      ν * inner ℝ (U x) (weakLapPipe Lz U x) - inner ℝ (U x) (weakGradPipeC Lz P x) +
      σ * inner ℝ (U x) (U x) + inner ℝ (U x) (B x) := by
    filter_upwards [he] with x hx
    have h := congrArg (fun y => inner ℝ (U x) y) hx
    rw [show (ν : ℂ) • weakLapPipe Lz U x = ν • weakLapPipe Lz U x by
      rw [Complex.coe_smul]] at h
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at h
    linarith only [h]
  obtain ⟨⟨hLap,h₁⟩,_,hgrad⟩ := weak_green hL U hu
  obtain ⟨hPress,h₂⟩ := hgrad P hp
  have hQ := (hLap.const_mul ν).sub hPress
  have hM := (L2.integrable_inner (𝕜 := ℝ) U U).const_mul σ
  have hi : inner ℝ U D = _ := (L2.inner_def (𝕜 := ℝ) U D).trans (integral_congr_ae hstep)
  erw [integral_add (hQ.add hM) (L2.integrable_inner (𝕜 := ℝ) U B), integral_add hQ hM,
    integral_sub (hLap.const_mul ν) hPress, integral_const_mul, integral_const_mul,
    h₁, h₂, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq] at hi
  linarith only [hi]

private lemma meanLinear_absorb {u f : ℝ} (hn : 0 < ν) :
    2 * (u * f) ≤ ν / 2 * u ^ 2 + 2 * ν⁻¹ * f ^ 2 := by
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, show ν * (2 * ν⁻¹ * f ^ 2) = 2 * f ^ 2 by field_simp]
  linarith only [sq_nonneg (ν * u - 2 * f)]

private lemma MeanLinearComponent.rate (hL : 0 < Lz) (ho : MeanLinearComponent Lz ν σ T V F)
    (hf : ∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂pipeMeasure Lz, H t x = F t x) :
    ∀ᵐ t : ℝ, 0 < t →
      inner ℝ (V t) (deriv V t) = σ * ‖V t‖ ^ 2 - ν * normGradL2Pipe Lz (V t) ^ 2 +
        inner ℝ (V t) (H t) ∧
      ‖V t‖ ^ 2 ≤ normGradL2Pipe Lz (V t) ^ 2 := by
  filter_upwards [ho.field,hf] with t ht he
  intro hpos
  obtain ⟨hu,_,P,hp,_,heq⟩ := ht hpos
  constructor
  · apply meanLinear_pairing hL hu hp
    filter_upwards [heq,he hpos] with x hx hy
    rw [hx,hy]
  · have hv : ‖V t‖ = normL2Pipe Lz (V t) := pipe_norm_ae (ae_of_all _ fun _ => rfl)
    exact pow_le_pow_left₀ (norm_nonneg _) (hv.le.trans (viscous_poincare_complex hL hu.2.1)) 2

/-- The finite-time estimate retains the terminal velocity and the
dissipation, even when the interval passes through the cutoff. -/
theorem MeanLinearComponent.energy_on (hL : 0 < Lz) (hn : 0 < ν) (hs : σ ≤ ν / 4)
    (ho : MeanLinearComponent Lz ν σ T V F)
    (hf : ∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂pipeMeasure Lz, H t x = F t x)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖V R‖ ^ 2 + ν * (∫ t in Ioc (0 : ℝ) R, normGradL2Pipe Lz (V t) ^ 2) ≤
      ‖V 0‖ ^ 2 + 2 * ν⁻¹ * ‖H‖ ^ 2 := by
  rcases hR.eq_or_lt with rfl | hR
  · simp only [Ioc_self, setIntegral_empty, mul_zero, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hc : ContinuousOn V (Icc 0 R) := ho.cont.mono Icc_subset_Ici_self
  have hi : IntegrableOn (fun t => ‖V t‖ ^ 2) (Ioc 0 R) :=
    (hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : MemLp V 2 (volume.restrict (Ioc 0 R)) :=
    (memLp_two_iff_integrable_sq_norm
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr hi
  have hH : MemLp (fun t => H t) 2 (volume.restrict (Ioc 0 R)) := (Lp.memLp H).restrict _
  have hw : IntegrableOn (fun t => inner ℝ (V t) (H t)) (Ioc 0 R) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hm.toLp V) (hH.toLp _)).congr
    filter_upwards [hm.coeFn_toLp, hH.coeFn_toLp] with t h₁ h₂
    rw [h₁, h₂]
  have hrate := ho.rate hL hf
  have hj := (ho.localGrad R hR).const_mul ν
  have hd : IntegrableOn (fun t => 2 * inner ℝ (V t) (deriv V t)) (Ioc 0 R) := by
    apply ((((hi.const_mul σ).sub hj).add hw).const_mul 2).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hrate] with t ht h
    exact congrArg (fun x => 2 * x) (h ht.1).1.symm
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => ‖V t‖ ^ 2) (fun t => 2 * inner ℝ (V t) (deriv V t)) hR.le
    (countable_singleton T) (hc.norm.pow 2)
    (fun t ht => (ho.diff t ht.1.1 ht.2).hasDerivAt.norm_sq)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hd)
  rw [intervalIntegral.integral_of_le hR.le] at hftc
  have hforce := (signal_integrable_sq H).const_mul (2 * ν⁻¹)
  have hle := (integral_mono_ae (hd.add hj) hforce.integrableOn (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hrate] with t ht h
    obtain ⟨he,hp⟩ := h ht.1
    change 2 * inner ℝ (V t) (deriv V t) + ν * normGradL2Pipe Lz (V t) ^ 2 ≤
      2 * ν⁻¹ * ‖H t‖ ^ 2
    linarith only [he, mul_le_mul_of_nonneg_left hp hn.le,
      mul_le_mul_of_nonneg_right hs (sq_nonneg ‖V t‖), real_inner_le_norm (V t) (H t),
      meanLinear_absorb (u := ‖V t‖) (f := ‖H t‖) hn])).trans
        (setIntegral_le_integral hforce (ae_of_all _ fun t => by positivity))
  erw [integral_add hd hj, hftc, integral_const_mul, integral_const_mul, ← signal_norm_sq] at hle
  linarith only [hle]

/-- Global conclusions for one velocity. The signal on the full time line is
the zero extension, so its norm is exactly the positive-time L² norm. -/
structure MeanLinearControl (ν : ℝ) (V : ℝ → PipeVelocity Lz)
    (U : TimeL2 (PipeVelocity Lz)) (B : ℝ) : Prop where
  signal : ∀ᵐ t : ℝ, U t = (Ioi (0 : ℝ)).indicator V t
  grad_integrable : IntegrableOn (fun t => normGradL2Pipe Lz (V t) ^ 2) (Ioi (0 : ℝ))
  uniform : ∀ t ≥ (0 : ℝ), ‖V t‖ ≤ B
  dissipation : Real.sqrt ν * Real.sqrt (∫ t in Ioi (0 : ℝ),
    normGradL2Pipe Lz (V t) ^ 2) ≤ B
  velocity : ‖U‖ ≤ ν ^ (-(1/2 : ℝ)) * B

variable {U Y : TimeL2 (PipeVelocity Lz)} {B C : ℝ}

lemma MeanLinearControl.mono (hn : 0 < ν) (hc : MeanLinearControl ν V U B) (h : B ≤ C) :
    MeanLinearControl ν V U C :=
  ⟨hc.signal, hc.grad_integrable, fun t ht => (hc.uniform t ht).trans h,
    hc.dissipation.trans h, hc.velocity.trans (mul_le_mul_of_nonneg_left h (by positivity))⟩

lemma MeanLinearControl.energy (hc : MeanLinearControl ν V U B) :
    meanLinearE0 ν V ≤ 2 * B := by
  have hs : sSup ((fun t => ‖V t‖) '' Ici 0) ≤ B :=
    csSup_le ⟨‖V 0‖, 0, le_rfl, rfl⟩ (forall_mem_image.mpr hc.uniform)
  unfold meanLinearE0
  linarith only [hs,hc.dissipation]

private lemma meanLinear_global_grad {D : ℝ → ℝ}
    (hi : ∀ R > (0 : ℝ), IntegrableOn (fun t => D t ^ 2) (Ioc 0 R))
    (hb : ∀ R > (0 : ℝ), (∫ t in Ioc (0 : ℝ) R, D t ^ 2) ≤ B) :
    IntegrableOn (fun t => D t ^ 2) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), D t ^ 2) ≤ B := by
  have hg : IntegrableOn (fun t => D t ^ 2) (Ioi (0 : ℝ)) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 _ tendsto_id
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
      have hr : 0 < R := hR
      simp only [id_eq, intervalIntegral.integral_of_le hr.le, Real.norm_of_nonneg (sq_nonneg _)]
      exact hb R hr
    intro R
    rcases lt_or_ge 0 R with hr | hr
    · exact hi R hr
    simp [Ioc_eq_empty_of_le hr]
  refine ⟨hg, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi _ hg tendsto_id) ?_⟩
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  rw [id_eq, intervalIntegral.integral_of_le (show 0 < R from hR).le]
  exact hb R hR

/-- Poincaré converts dissipation into an actual time signal without imposing
any decay or global square integrability on the original orbit. -/
private lemma meanLinear_velocity (hL : 0 < Lz) (ho : MeanLinearComponent Lz ν σ T V F)
    (hg : IntegrableOn (fun t => normGradL2Pipe Lz (V t) ^ 2) (Ioi (0 : ℝ))) :
    ∃ U : TimeL2 (PipeVelocity Lz), (∀ᵐ t : ℝ, U t = (Ioi (0 : ℝ)).indicator V t) ∧
      ‖U‖ ^ 2 ≤ ∫ t in Ioi (0 : ℝ), normGradL2Pipe Lz (V t) ^ 2 := by
  have hm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))) :=
    (ho.cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hp : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖V t‖ ^ 2 ≤ normGradL2Pipe Lz (V t) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae ho.field] with t ht h
    have hv : ‖V t‖ = normL2Pipe Lz (V t) := pipe_norm_ae (ae_of_all _ fun _ => rfl)
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hv.le.trans (viscous_poincare_complex hL (h ht).1.2.1)) 2
  have hi : IntegrableOn (fun t => ‖V t‖ ^ 2) (Ioi (0 : ℝ)) := by
    apply hg.mono' (hm.norm.pow 2)
    filter_upwards [hp] with t ht
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact ht
  have hU := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
    ((memLp_two_iff_integrable_sq_norm hm).mpr hi)
  refine ⟨hU.toLp _,hU.coeFn_toLp,?_⟩
  rw [signal_norm_sq]
  refine le_trans ?_ (integral_mono_ae hi hg hp)
  rw [← integral_indicator measurableSet_Ioi]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hU.coeFn_toLp] with t ht
  rw [ht]
  by_cases ht' : t ∈ Ioi (0 : ℝ) <;> simp [ht']

private lemma meanLinear_scale (hn : 0 < ν) :
    (ν ^ (-(1/2 : ℝ))) ^ 2 = ν⁻¹ ∧ Real.sqrt ν * ν ^ (-(1/2 : ℝ)) = 1 := by
  rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hn.le,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hn).ne']
  exact ⟨rfl,rfl⟩

/-- Global heat/Stokes estimate, valid also when the source contains the
lift produced by a different component. -/
theorem MeanLinearComponent.energy (hL : 0 < Lz) (hn : 0 < ν) (hs : σ ≤ ν / 4)
    (ho : MeanLinearComponent Lz ν σ T V F)
    (hf : ∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂pipeMeasure Lz, H t x = F t x) :
    ∃ U : TimeL2 (PipeVelocity Lz), MeanLinearControl ν V U
      (2 * (‖V 0‖ + ν ^ (-(1/2 : ℝ)) * ‖H‖)) := by
  let s := ν ^ (-(1/2 : ℝ))
  let A := 2 * (‖V 0‖ + s * ‖H‖)
  have hs₀ : 0 ≤ s := by unfold s; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hs₂ : s ^ 2 = ν⁻¹ := (meanLinear_scale hn).1
  have hb : ‖V 0‖ ^ 2 + 2 * ν⁻¹ * ‖H‖ ^ 2 ≤ A ^ 2 := by
    unfold A
    rw [← hs₂]
    linarith only [sq_nonneg ‖V 0‖, sq_nonneg (s * ‖H‖),
      mul_nonneg (norm_nonneg (V 0)) (mul_nonneg hs₀ (norm_nonneg H))]
  have hfin (R : ℝ) (hR : 0 ≤ R) := (ho.energy_on hL hn hs hf hR).trans hb
  have hgrad (R : ℝ) (hR : 0 < R) :
      (∫ t in Ioc (0 : ℝ) R, normGradL2Pipe Lz (V t) ^ 2) ≤ (s * A) ^ 2 := by
    rw [mul_pow,hs₂,← div_eq_inv_mul,le_div_iff₀' hn]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hfin R hR.le)
  obtain ⟨hg,hg'⟩ := meanLinear_global_grad ho.localGrad hgrad
  obtain ⟨U,hU,hbU⟩ := meanLinear_velocity hL ho hg
  refine ⟨U,hU,hg,?_,?_,le_of_sq_le_sq (hbU.trans hg') (mul_nonneg hs₀ hA)⟩
  · intro t ht
    have hpos : 0 ≤ ∫ r in Ioc (0 : ℝ) t, normGradL2Pipe Lz (V r) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (mul_nonneg hn.le hpos)).trans (hfin t ht)) hA
  · have hd := (Real.sqrt_le_iff.mpr ⟨mul_nonneg hs₀ hA,hg'⟩)
    refine (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg ν)).trans_eq ?_
    have he : Real.sqrt ν * s = 1 := (meanLinear_scale hn).2
    rw [← mul_assoc,he,one_mul]

/-- The radial moment and the effective axial forcing are actual L² signals.
The former is a contraction and the lift has norm at most twice its norm. -/
theorem MeanLinearControl.lift (hc : MeanLinearControl ν V U B)
    (H : TimeL2 (PipeVelocity Lz)) :
    ∃ (W : TimeL2 (PipeScalar Lz)) (K : TimeL2 (PipeVelocity Lz)),
      (∀ᵐ t : ℝ, (t ≤ 0 → W t = 0) ∧
        (0 < t → ∀ᵐ x ∂pipeMeasure Lz, W t x = WfieldC (V t) x)) ∧
      (∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂pipeMeasure Lz,
        K t x = H t x + viscousLift (V t) x) ∧
      ‖W‖ ≤ ‖U‖ ∧ ‖K‖ ≤ ‖H‖ + 2 * ‖W‖ := by
  obtain ⟨P,hP⟩ := lift_map Lz
  obtain ⟨A,hA⟩ := viscous_lift_map Lz
  let W := P.compLp U
  let J := A.compLp U
  refine ⟨W,H + J,?_,?_,?_,?_⟩
  · filter_upwards [hc.signal,P.coeFn_compLp U] with t ht hw
    change W t = P (U t) at hw
    rw [hw,ht]
    constructor
    · intro ht'
      rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.mpr ht'),map_zero]
    · intro ht'
      rw [indicator_of_mem (mem_Ioi.mpr ht')]
      exact hP (V t) (V t) (ae_of_all _ fun _ => rfl)
  · filter_upwards [hc.signal,A.coeFn_compLp U,Lp.coeFn_add H J] with t ht hj hadd
    intro ht'
    change J t = A (U t) at hj
    rw [hadd,Pi.add_apply,hj,ht,indicator_of_mem (mem_Ioi.mpr ht')]
    filter_upwards [Lp.coeFn_add (H t) (A (V t)),
      hA (V t) (V t) (ae_of_all _ fun _ => rfl)] with x hx hy
    rw [hx,Pi.add_apply,hy]
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [P.coeFn_compLp U] with t ht
    change W t = P (U t) at ht
    rw [ht]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hP (U t) (U t) (ae_of_all _ fun _ => rfl),
      ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hx'
    have hr : rad3 x ≤ 1 := Real.sqrt_le_one.mpr hx'.1.le
    rw [hx,radial_moment_identity,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ rad3 x from Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (radial_le _ _)
  · refine (norm_add_le H J).trans (add_le_add le_rfl ?_)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [P.coeFn_compLp U,A.coeFn_compLp U] with t hw hj
    change J t = A (U t) at hj
    change W t = P (U t) at hw
    rw [hj,hw]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hP (U t) (U t) (ae_of_all _ fun _ => rfl),
      hA (U t) (U t) (ae_of_all _ fun _ => rfl)] with x hx hy
    rw [hx,hy]
    apply le_of_eq
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [viscousLift,mkSpace3C]

/-- The split data size in Proposition E.1. -/
def meanLinearSize (ν : ℝ) (V Z : ℝ → PipeVelocity Lz)
    (G H : TimeL2 (PipeVelocity Lz)) : ℝ :=
  ‖V 0‖ + ‖Z 0‖ + ν ^ (-(1/2 : ℝ)) * (‖G‖ + ‖H‖)

/-- Identification of the moment on both the horizontal and the total field. -/
def MeanLinearMoment (V Z : ℝ → PipeVelocity Lz) (W : TimeL2 (PipeScalar Lz)) : Prop :=
  ∀ᵐ t : ℝ, (t ≤ 0 → W t = 0) ∧ (0 < t → ∀ᵐ x ∂pipeMeasure Lz,
    W t x = WfieldC (V t) x ∧ W t x = WfieldC (V t + Z t) x)

private lemma meanLinear_weight (hn : 0 < ν) : c0Const * ν ≤ ν / 4 := by
  have hc : c0Const ≤ 1/4 :=
    mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1)
  linarith only [mul_le_mul_of_nonneg_right hc hn.le]

/-- The horizontal velocity has the heat estimate with its own data.
The axial velocity loses one power of viscosity through the lift. -/
theorem MeanLinearOrbit.controls (hL : 0 < Lz) (hn : 0 < ν) (hn1 : ν ≤ 1)
    (ho : MeanLinearOrbit Lz ν (c0Const * ν) T V Z G H) :
    ∃ (U Y : TimeL2 (PipeVelocity Lz)) (W : TimeL2 (PipeScalar Lz)),
      MeanLinearControl ν V U (2 * (‖V 0‖ + ν ^ (-(1/2 : ℝ)) * ‖G‖)) ∧
      MeanLinearControl ν Z Y (8 * ν⁻¹ * meanLinearSize ν V Z G H) ∧
      MeanLinearMoment V Z W ∧ ‖W‖ ≤ ‖U‖ := by
  have hs := meanLinear_weight hn
  obtain ⟨U,hu⟩ := ho.horizontal.energy hL hn hs (H := G)
    (ae_of_all _ fun _ _ => ae_of_all _ fun _ => rfl)
  obtain ⟨W,K,hw,hk,hwU,hkW⟩ := hu.lift H
  obtain ⟨Y,hy⟩ := ho.axial.energy hL hn hs hk
  refine ⟨U,Y,W,hu,hy.mono hn ?_,?_,hwU⟩
  · let s := ν ^ (-(1/2 : ℝ))
    have hp : 0 ≤ s := by unfold s; positivity
    have hsq : s ^ 2 = ν⁻¹ := (meanLinear_scale hn).1
    have hstep : s * ‖W‖ ≤ 2 * ν⁻¹ * (‖V 0‖ + s * ‖G‖) :=
      (mul_le_mul_of_nonneg_left (hwU.trans hu.velocity) hp).trans_eq (by
        change s * (s * (2 * (‖V 0‖ + s * ‖G‖))) = _
        rw [← mul_assoc,← sq,hsq]
        ring)
    have hz := le_mul_of_one_le_left
      (show 0 ≤ ‖Z 0‖ + s * ‖H‖ by positivity)
      (show 1 ≤ 4 * ν⁻¹ by linarith only [(one_le_inv₀ hn).mpr hn1])
    unfold meanLinearSize
    change 2 * (‖Z 0‖ + s * ‖K‖) ≤ 8 * ν⁻¹ * (‖V 0‖ + ‖Z 0‖ + s * (‖G‖ + ‖H‖))
    linarith only [hstep,hz,mul_le_mul_of_nonneg_left hkW hp]
  · filter_upwards [hw,ho.split] with t ht he
    refine ⟨ht.1, fun ht' => ?_⟩
    filter_upwards [ht.2 ht',he ht'] with x hx hz
    refine ⟨hx,?_⟩
    rw [hx]
    simp [WfieldC,hz.2.1,hz.2.2]

/-- The radial moment also represents the sum taken in the pipe L² space,
whose chosen representative agrees with the pointwise sum almost everywhere. -/
lemma MeanLinearMoment.total {W : TimeL2 (PipeScalar Lz)} (hw : MeanLinearMoment V Z W) :
    ∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂pipeMeasure Lz, W t x = WfieldC ((V + Z) t) x := by
  filter_upwards [hw] with t ht
  intro hpos
  filter_upwards [ht.2 hpos,Lp.coeFn_add (V t) (Z t)] with x hx hadd
  rw [hx.2]
  simp only [WfieldC,Pi.add_apply,hadd]

/-- The two loss factors in Appendix E for the mean. The weighted horizontal
field costs half a power in spacetime, the axial field costs three halves. -/
theorem MeanLinearOrbit.factors (hL : 0 < Lz) (hn : 0 < ν) (hn1 : ν ≤ 1)
    (ho : MeanLinearOrbit Lz ν (c0Const * ν) T V Z G H) :
    let N := meanLinearSize ν V Z G H
    ∃ (U Y : TimeL2 (PipeVelocity Lz)) (W : TimeL2 (PipeScalar Lz)),
      MeanLinearControl ν V U (2 * N) ∧ MeanLinearControl ν Z Y (8 * ν⁻¹ * N) ∧
      MeanLinearMoment V Z W ∧
      ‖W‖ ≤ 2 * ν ^ (-(1/2 : ℝ)) * N ∧ ‖Y‖ ≤ 8 * ν ^ (-(3/2 : ℝ)) * N ∧
      ‖W‖ * ‖Y‖ ≤ 16 * (ν⁻¹ * N) ^ 2 := by
  intro N
  obtain ⟨U,Y,W,hu,hy,hw,hwU⟩ := ho.controls hL hn hn1
  have hN : 0 ≤ N := by unfold N meanLinearSize; positivity
  have hu' : MeanLinearControl ν V U (2 * N) := by
    refine hu.mono hn ?_
    unfold N meanLinearSize
    linarith only [norm_nonneg (Z 0),mul_nonneg (Real.rpow_nonneg hn.le (-(1/2 : ℝ))) (norm_nonneg H)]
  let s := ν ^ (-(1/2 : ℝ))
  have hp : 0 ≤ s := by unfold s; positivity
  have hW : ‖W‖ ≤ 2 * s * N := (hwU.trans hu'.velocity).trans_eq (by
    change s * (2 * N) = _
    ring)
  have hY : ‖Y‖ ≤ 8 * ν ^ (-(3/2 : ℝ)) * N := by
    refine hy.velocity.trans_eq ?_
    rw [show -(3/2 : ℝ) = -(1/2 : ℝ) + (-1 : ℝ) by norm_num,
      Real.rpow_add hn,Real.rpow_neg_one]
    unfold N
    ring
  refine ⟨U,Y,W,hu',hy,hw,hW,hY,?_⟩
  refine (mul_le_mul hW hy.velocity (norm_nonneg _) (by positivity)).trans_eq ?_
  have hsq : s ^ 2 = ν⁻¹ := (meanLinear_scale hn).1
  change 2 * s * N * (s * (8 * ν⁻¹ * N)) = _
  calc
    _ = 16 * s ^ 2 * ν⁻¹ * N ^ 2 := by ring
    _ = _ := by rw [hsq]; ring

/-- Proposition E.1 for the axial mean in split form, with L² initial data.
Both infinite-time dissipations are finite, and W is the radial moment of
the mean velocity. The estimate holds on the full viscosity range (0,1]. -/
theorem appendix_mean_linear (hL : 0 < Lz) (hn : 0 < ν) (hn1 : ν ≤ 1)
    (ho : MeanLinearOrbit Lz ν (c0Const * ν) T V Z G H) :
    ∃ W : TimeL2 (PipeScalar Lz), MeanLinearMoment V Z W ∧
      IntegrableOn (fun t => normGradL2Pipe Lz (V t) ^ 2) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun t => normGradL2Pipe Lz (Z t) ^ 2) (Ioi (0 : ℝ)) ∧
      meanLinearE0 ν V + meanLinearE0 ν Z + ‖W‖ ≤
        22 * ν⁻¹ * meanLinearSize ν V Z G H := by
  obtain ⟨U,Y,W,hu,hy,hw,hW,_,_⟩ := ho.factors hL hn hn1
  refine ⟨W,hw,hu.grad_integrable,hy.grad_integrable,?_⟩
  have hN : 0 ≤ meanLinearSize ν V Z G H := by unfold meanLinearSize; positivity
  have hs : ν ^ (-(1/2 : ℝ)) ≤ ν⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hn hn1 (by norm_num)
  linarith only [hu.energy,hy.energy,hW,mul_le_mul_of_nonneg_right hs hN,
    le_mul_of_one_le_left hN ((one_le_inv₀ hn).mpr hn1)]

end PipePoiseuille
