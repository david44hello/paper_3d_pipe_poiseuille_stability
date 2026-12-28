-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenDefs
public import PipePoiseuille.Proofs.TransportJet
public import PipePoiseuille.Proofs.ViscousPoincare
public import PipePoiseuille.Proofs.WeakGreen
public import PipePoiseuille.Proofs.OrbitTransfer
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Energy of the transported Stokes flow in Appendix E

Green's identity expresses the derivative of the kinetic energy in terms of
the H¹ jet and the work of the source. The local H¹ hypothesis thus suffices
to integrate through the cutoff. The estimate is uniform in the final time.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology

variable {Lz ν σ T : ℝ}

private lemma transport_pairing {U D F : PipeVelocity Lz} {P : Space3 → ℂ}
    (hL : 0 < Lz) (hu : InDomainLnu Lz U) (hp : InH1Pipe Lz P)
    (he : ∀ᵐ x ∂pipeMeasure Lz,
      D x - (ν : ℂ) • weakLapPipe Lz U x + (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 U x +
        weakGradPipeC Lz P x = σ • U x + F x) :
    inner ℝ U D = ν * (-(normGradL2Pipe Lz U ^ 2)) + σ * ‖U‖ ^ 2 + inner ℝ U F := by
  have hstep : ∀ᵐ x ∂pipeMeasure Lz, inner ℝ (U x) (D x) =
      ν * inner ℝ (U x) (weakLapPipe Lz U x) -
      inner ℝ (U x) ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 U x) -
      inner ℝ (U x) (weakGradPipeC Lz P x) +
      σ * inner ℝ (U x) (U x) + inner ℝ (U x) (F x) := by
    filter_upwards [he] with x hx
    have h := congrArg (fun y => inner ℝ (U x) y) hx
    rw [show (ν : ℂ) • weakLapPipe Lz U x = ν • weakLapPipe Lz U x by
      rw [Complex.coe_smul]] at h
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at h
    linarith only [h]
  obtain ⟨⟨hLap,h₁⟩,⟨hAdv,h₂⟩,hgrad⟩ := weak_green hL U hu
  obtain ⟨hPress,h₃⟩ := hgrad P hp
  have hA := (hLap.const_mul ν).sub hAdv
  have hQ := hA.sub hPress
  have hM := (L2.integrable_inner (𝕜 := ℝ) U U).const_mul σ
  have hi : inner ℝ U D = _ := (L2.inner_def (𝕜 := ℝ) U D).trans (integral_congr_ae hstep)
  erw [integral_add (hQ.add hM) (L2.integrable_inner (𝕜 := ℝ) U F), integral_add hQ hM,
    integral_sub hA hPress, integral_sub (hLap.const_mul ν) hAdv, integral_const_mul,
    integral_const_mul, h₁, h₂, h₃, ← L2.inner_def, ← L2.inner_def,
    real_inner_self_eq_norm_sq, sub_zero, sub_zero] at hi
  exact hi

private lemma transport_absorb {u f : ℝ} (hn : 0 < ν) :
    2 * (u * f) ≤ ν / 2 * u ^ 2 + 2 * ν⁻¹ * f ^ 2 := by
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, show ν * (2 * ν⁻¹ * f ^ 2) = 2 * f ^ 2 by field_simp]
  linarith only [sq_nonneg (ν * u - 2 * f)]

variable {H : TimeL2 (PipeVelocity Lz)} {E : ℝ → PipeVelocity Lz} {J : ℝ → H2Data Lz}

private lemma transport_jet_work (hL : 0 < Lz) (ho : TransportOrbit Lz ν σ T H E J) :
    ∀ᵐ t : ℝ, 0 < t →
      inner ℝ (E t) (deriv E t) =
        (σ + ν) * ‖E t‖ ^ 2 - ν * ‖J t‖ ^ 2 + inner ℝ (E t) (H t) ∧
      2 * ‖E t‖ ^ 2 ≤ ‖J t‖ ^ 2 := by
  filter_upwards [ho.field] with t ht
  intro hpos
  obtain ⟨he, hu, _, hd, hz, P, hp, _, heq⟩ := ht.2 hpos
  have hj : TransportJet Lz (J t) := ⟨hd,hz⟩
  have hu' : ‖E t‖ = normL2Pipe Lz (E t) := pipe_norm_ae (ae_of_all _ fun _ => rfl)
  have hsq : ‖J t‖ ^ 2 = ‖E t‖ ^ 2 + normGradL2Pipe Lz (E t) ^ 2 := by
    rw [hj.norm hL, he, normH1Pipe, Real.sq_sqrt (by positivity), hu']
  rw [hsq, transport_pairing hL hu hp heq]
  constructor
  · ring
  · have hle := hu'.le.trans (viscous_poincare_complex hL hu.2.1)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hle 2]

/-- The strong orbit has locally integrable energy derivative, including at the cutoff. -/
lemma TransportOrbit.energy_integrable (hL : 0 < Lz) (ho : TransportOrbit Lz ν σ T H E J)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t => 2 * inner ℝ (E t) (deriv E t)) (Ioc 0 R) := by
  have hc : ContinuousOn E (Icc 0 R) := ho.cont.mono Icc_subset_Ici_self
  have hi : IntegrableOn (fun t => ‖E t‖ ^ 2) (Ioc 0 R) :=
    (hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : MemLp E 2 (volume.restrict (Ioc 0 R)) :=
    (memLp_two_iff_integrable_sq_norm
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr hi
  have hf : MemLp (fun t => H t) 2 (volume.restrict (Ioc 0 R)) := (Lp.memLp H).restrict _
  have hw : IntegrableOn (fun t => inner ℝ (E t) (H t)) (Ioc 0 R) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hm.toLp E) (hf.toLp _)).congr
    filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp] with t h₁ h₂
    rw [h₁, h₂]
  apply ((((hi.const_mul (σ + ν)).sub ((ho.localH1 R hR).const_mul ν)).add hw).const_mul 2).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (transport_jet_work hL ho)]
    with t ht h
  exact congrArg (fun x => 2 * x) (h ht.1).1.symm

/-- Finite-time energy estimate retaining the terminal energy and the entire H¹ jet. -/
theorem transport_energy_on (hL : 0 < Lz) (hn : 0 < ν) (hs : σ ≤ ν / 4)
    (ho : TransportOrbit Lz ν σ T H E J) {R : ℝ} (hR : 0 ≤ R) :
    ‖E R‖ ^ 2 + ν / 2 * (∫ t in Ioc (0 : ℝ) R, ‖J t‖ ^ 2) ≤
      ‖E 0‖ ^ 2 + 2 * ν⁻¹ * ‖H‖ ^ 2 := by
  rcases hR.eq_or_lt with rfl | hR
  · simp only [Ioc_self, setIntegral_empty, mul_zero, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hd := ho.energy_integrable hL hR
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => ‖E t‖ ^ 2) (fun t => 2 * inner ℝ (E t) (deriv E t)) hR.le
    (countable_singleton T) ((ho.cont.norm.pow 2).mono Icc_subset_Ici_self)
    (fun t ht => (ho.diff t ht.1.1 ht.2).hasDerivAt.norm_sq)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hd)
  rw [intervalIntegral.integral_of_le hR.le] at hftc
  have hj := (ho.localH1 R hR).const_mul (ν / 2)
  have hf := (signal_integrable_sq H).const_mul (2 * ν⁻¹)
  have hle := (integral_mono_ae (hd.add hj) hf.integrableOn (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (transport_jet_work hL ho)]
      with t ht h
    obtain ⟨he, hp⟩ := h ht.1
    change 2 * inner ℝ (E t) (deriv E t) + ν / 2 * ‖J t‖ ^ 2 ≤ 2 * ν⁻¹ * ‖H t‖ ^ 2
    linarith only [he, mul_le_mul_of_nonneg_left hp hn.le,
      mul_le_mul_of_nonneg_right hs (sq_nonneg ‖E t‖), real_inner_le_norm (E t) (H t),
      transport_absorb (u := ‖E t‖) (f := ‖H t‖) hn])).trans
        (setIntegral_le_integral hf (ae_of_all _ fun t => by positivity))
  erw [integral_add hd hj, hftc, integral_const_mul, integral_const_mul, ← signal_norm_sq] at hle
  linarith only [hle]

/-- Pass to the whole time line using the zero extension supplied by the orbit. -/
private lemma transport_global (ho : TransportOrbit Lz ν σ T H E J) {B : ℝ}
    (hb : ∀ R > (0 : ℝ), (∫ t in Ioc (0 : ℝ) R, ‖J t‖ ^ 2) ≤ B) :
    Integrable (fun t => ‖J t‖ ^ 2) ∧ (∫ t, ‖J t‖ ^ 2) ≤ B := by
  have hi : IntegrableOn (fun t => ‖J t‖ ^ 2) (Ioi (0 : ℝ)) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 _ tendsto_id
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
      have hr : 0 < R := hR
      simp only [id_eq, intervalIntegral.integral_of_le hr.le, Real.norm_of_nonneg (sq_nonneg _)]
      exact hb R hr
    intro R
    rcases lt_or_ge 0 R with hr | hr
    · exact ho.localH1 R hr
    simp [Ioc_eq_empty_of_le hr]
  have hz : (Ioi (0 : ℝ)).indicator (fun t => ‖J t‖ ^ 2) =ᵐ[volume] (fun t => ‖J t‖ ^ 2) := by
    filter_upwards [ho.field] with t ht
    by_cases h : t ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h, ht.1 (not_lt.mp h)]
    simp
  refine ⟨((integrable_indicator_iff measurableSet_Ioi).mpr hi).congr hz, ?_⟩
  rw [← integral_congr_ae hz, integral_indicator measurableSet_Ioi]
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id) ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  rw [id_eq, intervalIntegral.integral_of_le (show 0 < R from hR).le]
  exact hb R hR

private lemma transport_scale {a b : ℝ} (hn : 0 < ν) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 + 2 * ν⁻¹ * b ^ 2 ≤
      ν / 2 * (4 * ν ^ (-(1/2:ℝ)) * (a + ν ^ (-(1/2:ℝ)) * b)) ^ 2 := by
  let s := ν ^ (-(1/2:ℝ))
  have hs : s ^ 2 = ν⁻¹ := by
    rw [show s = _ from (Real.rpow_neg hn.le (1/2:ℝ)), ← Real.sqrt_eq_rpow,
      inv_pow, Real.sq_sqrt hn.le]
  have he : ν / 2 * (4 * s * (a + s * b)) ^ 2 = 8 * (a + s * b) ^ 2 := by
    rw [mul_pow, mul_pow, hs]
    field_simp
    ring
  change a ^ 2 + 2 * ν⁻¹ * b ^ 2 ≤ ν / 2 * (4 * s * (a + s * b)) ^ 2
  rw [he, ← hs]
  have hpos : 0 ≤ s := Real.rpow_nonneg hn.le _
  linarith only [sq_nonneg a, sq_nonneg (s*b), mul_nonneg ha (mul_nonneg hpos hb)]

/-- The H¹ time signal of the transported Stokes flow satisfies the quantitative
energy bound of Appendix E, uniformly in the cutoff. -/
theorem transport_energy (hL : 0 < Lz) (hn : 0 < ν) (hs : σ ≤ ν/4)
    (ho : TransportOrbit Lz ν σ T H E J) :
    ∃ Y : TimeL2 (H2Data Lz), (∀ᵐ t : ℝ, Y t = J t) ∧
      ‖Y‖ ≤ 4 * ν ^ (-(1/2:ℝ)) * (‖E 0‖ + ν ^ (-(1/2:ℝ)) * ‖H‖) := by
  let C := 4 * ν ^ (-(1/2:ℝ)) * (‖E 0‖ + ν ^ (-(1/2:ℝ)) * ‖H‖)
  have hb (R : ℝ) (hR : 0 < R) : (∫ t in Ioc (0 : ℝ) R, ‖J t‖ ^ 2) ≤ C ^ 2 := by
    apply le_of_mul_le_mul_left _ (half_pos hn)
    exact (le_add_of_nonneg_left (sq_nonneg ‖E R‖)).trans
      ((transport_energy_on hL hn hs ho hR.le).trans
        (transport_scale hn (norm_nonneg _) (norm_nonneg _)))
  obtain ⟨hi, hbound⟩ := transport_global ho hb
  have hm := (memLp_two_iff_integrable_sq_norm ho.meas).mpr hi
  refine ⟨hm.toLp J, hm.coeFn_toLp, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [signal_norm_sq]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hbound
  filter_upwards [hm.coeFn_toLp] with t ht
  rw [ht]

end PipePoiseuille
