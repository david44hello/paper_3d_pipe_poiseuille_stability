-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Theorem11Main
public import PipePoiseuille.Proofs.ForcedTransfer
public import PipePoiseuille.Proofs.LiftPairing
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Appendix E.5, low energy with the fast weight

The given weighted orbit and source are L² in time. The first-unit ramp
permits a whole-line Fourier transform with no initial trace term. The
radial and axial bounds control the lift in the energy identity, which
retains the spatial dissipation on every finite interval.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform Filter Topology

variable {Lz ν μ T : ℝ} {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)}

/-- First-unit cutoff and time Plancherel for an arbitrary source in a
mean-free forced orbit. The component representatives are on the full line. -/
theorem appendix_fast_time (cwz : CWZ2023Inputs) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν T : ℝ}, 0 < ν → ν ≤ nu0Of cwz Lz →
      ∀ {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)},
      ForcedOrbit Lz ν (muOf cwz Lz ν) T V U H →
      ‖U‖ ≤ C * ν ^ (-(37 / 16 : ℝ)) * (‖V 0‖ + ‖H‖) ∧
      ∃ R Z : TimeL2 (PipeScalar Lz),
        (∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz,
          R t x = compR_C (U t) x ∧ Z t x = compZ_C (U t) x) ∧
        ‖R‖ + ‖Z‖ ≤ C * ν ^ (-(33 / 16 : ℝ)) * (‖V 0‖ + ‖H‖) := by
  obtain ⟨K,hK,hres⟩ := theorem_1_1_at_cStar cwz Lz hL HL
  refine ⟨28 * K, by linarith only [hK], ?_⟩
  intro ν T hn hv V U H ho
  let μ := muOf cwz Lz ν
  have hv1 : ν ≤ 1 := hv.trans (nu0Of_pos_and_lt_one cwz hL HL).2.le
  have hμ : 0 < μ :=
    mul_pos (cStarOf_pos cwz) (Real.rpow_pos_of_pos (div_pos hn hL) _)
  have hsmall : μ ≤ 1 / 2 :=
    (nu0_properties cwz hL HL hn hv (l := 2 * Real.pi / Lz)
      (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hL)])).2.2.1
  have hk := lemma_3_4_spectral_margin cwz hL HL hn hv ((-μ : ℝ) : ℂ)
    (by rw [Complex.ofReal_re]; change -2 * μ ≤ -μ; linarith only [hμ])
  have hM : 1 ≤ K * ν ^ (-(37 / 16 : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hK (rpow_one_le_of_nonpos hn hv1 (by norm_num))
  have hN : 1 ≤ K * ν ^ (-(33 / 16 : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hK (rpow_one_le_of_nonpos hn hv1 (by norm_num))
  obtain ⟨R₀,hR₀⟩ := radial_map Lz
  obtain ⟨Z₀,hZ₀⟩ := axial_map Lz
  let R := R₀.compLp U
  let Z := Z₀.compLp U
  have hr : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz,
      R t x = compR_C (U t) x ∧ Z t x = compZ_C (U t) x := by
    filter_upwards [R₀.coeFn_compLp U,Z₀.coeFn_compLp U] with t h₁ h₂
    unfold R Z
    rw [h₁,h₂]
    exact (hR₀ (U t) (U t) (ae_of_all _ fun _ => rfl)).and
      (hZ₀ (U t) (U t) (ae_of_all _ fun _ => rfl))
  have hcomp := hr.mono fun _ hx => physical_components hx
  have hen := forced_energy_from_orbit hn (weak_green hL) hr le_rfl ho
  obtain ⟨G,W,hg,hw,hfreq⟩ := forced_transform HL hn hk ho
  have hout : ∀ᵐ t : ℝ, t ∉ Ioc (0 : ℝ) 1 →
      W t = U t ∧ (R₀.compLp W) t = R t ∧ (Z₀.compLp W) t = Z t := by
    filter_upwards [hw,R₀.coeFn_compLp W,Z₀.coeFn_compLp W,R₀.coeFn_compLp U,
      Z₀.coeFn_compLp U] with t h₀ h₁ h₂ h₃ h₄ hi
    exact ⟨h₀.2 hi,by rw [h₁,h₀.2 hi]; exact h₃.symm,by rw [h₂,h₀.2 hi]; exact h₄.symm⟩
  have hm : ∀ᵐ ξ : ℝ,
      ‖(𝓕 W) ξ‖ ≤ K * ν ^ (-(37 / 16 : ℝ)) * ‖(𝓕 G) ξ‖ ∧
      ‖(𝓕 (R₀.compLp W)) ξ‖ + ‖(𝓕 (Z₀.compLp W)) ξ‖ ≤
        K * ν ^ (-(33 / 16 : ℝ)) * ‖(𝓕 G) ξ‖ := by
    filter_upwards [hfreq,fourier_map_signal R₀ W,fourier_map_signal Z₀ W] with ξ hξ h₁ h₂
    obtain ⟨v,hgH,hsol,he⟩ := hξ
    have hb := ((hres ν hn hv).2.1 (verticalLine μ ξ) _ (by simp [verticalLine, μ, muOf])
      hgH).2 v hsol
    have hG : ‖(𝓕 G) ξ‖ = normL2Pipe Lz ((𝓕 G) ξ) := pipe_norm_ae (ae_of_all _ fun _ => rfl)
    rw [h₁,h₂,hG,pipe_norm_ae he,pipe_norm_ae (hR₀ _ _ he),pipe_norm_ae (hZ₀ _ _ he)]
    exact ⟨hb.2,hb.1⟩
  obtain ⟨hrz,hu⟩ := forced_time_estimates U H G W R Z _ _ (norm_nonneg (V 0))
    (norm_nonneg H) hsmall hM hN le_rfl hcomp hen hg hout hm
  rw [← mul_assoc] at hrz hu
  refine ⟨hu.trans ?_, R, Z, hr, hrz⟩
  gcongr
  norm_num

/-- The weighted energy identity on one time slice, before estimating either
the lift or the work of the source. -/
private lemma appendix_fast_pairing {U D H : PipeVelocity Lz} {W Z : PipeScalar Lz}
    {P : Space3 → ℂ} (hL : 0 < Lz) (hu : InDomainLnu Lz U) (hp : InH1Pipe Lz P)
    (hwz : ∀ᵐ x ∂pipeMeasure Lz, W x = WfieldC U x ∧ Z x = compZ_C U x)
    (he : ∀ᵐ x ∂pipeMeasure Lz,
       D x - (ν : ℂ) • weakLapPipe Lz U x + (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 U x +
         mkSpace3C 0 0 (-2 * WfieldC U x) + weakGradPipeC Lz P x = μ • U x + H x) :
    inner ℝ U D = μ * ‖U‖ ^ 2 - ν * normGradL2Pipe Lz U ^ 2 +
      2 * inner ℝ W Z + inner ℝ U H := by
  have hstep : ∀ᵐ x ∂pipeMeasure Lz, inner ℝ (U x) (D x) =
      ν * inner ℝ (U x) (weakLapPipe Lz U x) -
      inner ℝ (U x) ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 U x) +
      2 * inner ℝ (W x) (Z x) - inner ℝ (U x) (weakGradPipeC Lz P x) +
      μ * inner ℝ (U x) (U x) + inner ℝ (U x) (H x) := by
    filter_upwards [he, hwz] with x hx hy
    have h := congrArg (fun y => inner ℝ (U x) y) hx
    rw [show (ν : ℂ) • weakLapPipe Lz U x = ν • weakLapPipe Lz U x by
      rw [Complex.coe_smul]] at h
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, lift_work] at h
    rw [hy.1, hy.2]
    linarith only [h]
  obtain ⟨⟨hLap,h₁⟩,⟨hAdv,h₂⟩,hgrad⟩ := weak_green hL U hu
  obtain ⟨hPress,h₃⟩ := hgrad P hp
  have hI := (L2.integrable_inner (𝕜 := ℝ) W Z).const_mul 2
  have hJ := (hLap.const_mul ν).sub hAdv
  have hQ := (hJ.add hI).sub hPress
  have hM := (L2.integrable_inner (𝕜 := ℝ) U U).const_mul μ
  have hi : inner ℝ U D = _ := (L2.inner_def (𝕜 := ℝ) U D).trans (integral_congr_ae hstep)
  erw [integral_add (hQ.add hM) (L2.integrable_inner (𝕜 := ℝ) U H), integral_add hQ hM,
    integral_sub (hJ.add hI) hPress, integral_add hJ hI, integral_sub (hLap.const_mul ν) hAdv,
    integral_const_mul, integral_const_mul, integral_const_mul, h₁, h₂, h₃,
    ← L2.inner_def, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq] at hi
  linarith only [hi]

private lemma appendix_fast_work {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y : TimeSignal E) (b : ℝ) :
    (∫ t in Ioc (0 : ℝ) b, inner ℝ (X t) (Y t)) ≤ ‖X‖ * ‖Y‖ := by
  have hm := (Lp.memLp X).indicator (measurableSet_Ioc (a := 0) (b := b)).nullMeasurableSet
  let Xb := hm.toLp _
  have hx : ∀ᵐ t : ℝ, Xb t = (Ioc 0 b).indicator (fun s => X s) t := hm.coeFn_toLp
  have hle : ‖Xb‖ ≤ ‖X‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hx] with t ht
    by_cases h : t ∈ Ioc 0 b <;> simp [ht,h]
  have he : (∫ t in Ioc (0 : ℝ) b, inner ℝ (X t) (Y t)) = inner ℝ Xb Y := by
    rw [← integral_indicator measurableSet_Ioc, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx] with t ht
    by_cases h : t ∈ Ioc 0 b <;> simp [ht,h]
  exact he.le.trans ((real_inner_le_norm Xb Y).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))

variable {R Z : TimeL2 (PipeScalar Lz)}

/-- The lift has the extra factor of the radius. -/
private lemma appendix_fast_moment
    (hr : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, R t x = compR_C (U t) x) :
    ∃ W : TimeL2 (PipeScalar Lz), ‖W‖ ≤ ‖R‖ ∧
      ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, W t x = WfieldC (U t) x := by
  obtain ⟨A,hA⟩ := lift_map Lz
  have hw : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, (A.compLp U) t x = WfieldC (U t) x := by
    filter_upwards [A.coeFn_compLp U] with t ht
    rw [ht]
    exact hA (U t) (U t) (ae_of_all _ fun _ => rfl)
  refine ⟨A.compLp U, ?_, hw⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hr, hw] with t ht ht'
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ht,ht',rad_unit (Lz := Lz)] with x hx hy hz
  rw [hy,hx,radial_moment_identity,norm_mul,Complex.norm_real,Real.norm_of_nonneg hz.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hz.2.le

/-- Integrate the energy identity through the possible jump of the derivative
at T. Keep both the terminal energy and the full dissipation. -/
theorem appendix_fast_energy_on (hL : 0 < Lz) (hμ : 0 ≤ μ)
    (ho : ForcedOrbit Lz ν μ T V U H)
    (hrz : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz,
      R t x = compR_C (U t) x ∧ Z t x = compZ_C (U t) x)
    {b : ℝ} (hb : 0 < b)
    (hg : IntegrableOn (fun t => normGradL2Pipe Lz (U t) ^ 2) (Ioc 0 b)) :
    ‖V b‖ ^ 2 + 2 * ν * (∫ t in Ioc (0 : ℝ) b, normGradL2Pipe Lz (U t) ^ 2) ≤
      ‖V 0‖ ^ 2 + 2 * μ * ‖U‖ ^ 2 + (‖R‖ + ‖Z‖) ^ 2 + 2 * ‖U‖ * ‖H‖ := by
  obtain ⟨W,hwr,hw⟩ := appendix_fast_moment (U := U) (R := R)
    (hrz.mono fun _ h => h.mono fun _ hx => hx.1)
  have hrate : (fun t => 2 * inner ℝ (V t) (deriv V t)) =ᵐ[volume.restrict (Ioc 0 b)]
      (fun t => 2 * (μ * ‖U t‖ ^ 2 - ν * normGradL2Pipe Lz (U t) ^ 2 +
        2 * inner ℝ (W t) (Z t) + inner ℝ (U t) (H t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ho.2.2.2,
      ae_restrict_of_ae hrz, ae_restrict_of_ae hw] with t ht he hz hwt
    obtain ⟨hv, hu, _, _, P, hp, _, heq⟩ := he.2 ht.1
    rw [hv, appendix_fast_pairing hL hu hp (hwt.and (hz.mono fun _ hx => hx.2)) heq]
  have hu := (signal_integrable_sq U).integrableOn (s := Ioc 0 b)
  have hwz := (L2.integrable_inner (𝕜 := ℝ) W Z).integrableOn (s := Ioc 0 b)
  have hf := (L2.integrable_inner (𝕜 := ℝ) U H).integrableOn (s := Ioc 0 b)
  have hbase := (hu.const_mul μ).sub (hg.const_mul ν)
  have hsum := hbase.add (hwz.const_mul 2)
  have hd : IntegrableOn (fun t => 2 * inner ℝ (V t) (deriv V t)) (Ioc 0 b) :=
    (((hsum.add hf).const_mul 2).congr hrate.symm)
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => ‖V t‖ ^ 2) (fun t => 2 * inner ℝ (V t) (deriv V t)) hb.le
    (countable_singleton T) ((ho.1.norm.pow 2).mono Icc_subset_Ici_self)
    (fun t ht => (ho.2.1 t ht.1.1 ht.2).hasDerivAt.norm_sq)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hd)
  rw [intervalIntegral.integral_of_le hb.le, integral_congr_ae hrate] at hftc
  erw [integral_const_mul, integral_add hsum hf, integral_add hbase (hwz.const_mul 2),
    integral_sub (hu.const_mul μ) (hg.const_mul ν), integral_const_mul,
    integral_const_mul, integral_const_mul] at hftc
  have hU : (∫ t in Ioc (0 : ℝ) b, ‖U t‖ ^ 2) ≤ ‖U‖ ^ 2 := by
    rw [signal_norm_sq]
    exact setIntegral_le_integral (signal_integrable_sq U) (ae_of_all _ fun _ => sq_nonneg _)
  have hWZ := (appendix_fast_work W Z b).trans (mul_le_mul_of_nonneg_right hwr (norm_nonneg _))
  linarith only [hftc, mul_le_mul_of_nonneg_left hU hμ, hWZ, sq_nonneg (‖R‖ - ‖Z‖),
    appendix_fast_work U H b]

private lemma appendix_fast_halfline {g : ℝ → ℝ} {B : ℝ}
    (hg : ∀ R > (0 : ℝ), IntegrableOn (fun t => g t ^ 2) (Ioc 0 R))
    (hb : ∀ R > (0 : ℝ), (∫ t in Ioc (0 : ℝ) R, g t ^ 2) ≤ B) :
    IntegrableOn (fun t => g t ^ 2) (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), g t ^ 2) ≤ B := by
  have hi : IntegrableOn (fun t => g t ^ 2) (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 _ tendsto_id
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
      have hr : 0 < R := hR
      simp only [id_eq, intervalIntegral.integral_of_le hr.le, Real.norm_of_nonneg (sq_nonneg _)]
      exact hb R hr
    intro R
    rcases lt_or_ge 0 R with hr | hr
    · exact hg R hr
    simp [Ioc_eq_empty_of_le hr]
  refine ⟨hi, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id) ?_⟩
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  rw [id_eq, intervalIntegral.integral_of_le (show 0 < R from hR).le]
  exact hb R hR

private lemma appendix_fast_norm {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t)
    (hi : IntegrableOn (fun t => g t ^ 2) (Ioi 0)) :
    MemLp g 2 (volume.restrict (Ioi 0)) ∧
    (eLpNorm g 2 (volume.restrict (Ioi 0))).toReal ^ 2 =
      ∫ t in Ioi (0 : ℝ), g t ^ 2 := by
  have hm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable).congr
    exact ae_of_all _ fun t => Real.sqrt_sq (hg t)
  have h : MemLp g 2 (volume.restrict (Ioi 0)) := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    simp only [Real.norm_eq_abs, sq_abs]
    exact hi
  refine ⟨h, ?_⟩
  rw [← Lp.norm_toLp g h, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with t ht
  rw [real_inner_self_eq_norm_sq, ht, Real.norm_eq_abs, sq_abs]

/-- The weight restores precisely the half power needed in the square of
the full velocity estimate. The source term uses only one velocity factor. -/
private lemma appendix_fast_scale {a f u r K : ℝ} (hn : 0 < ν) (hv : ν ≤ 1)
    (hK : 1 ≤ K) (hμ : μ ≤ K * ν ^ (1 / 2 : ℝ))
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hfull : u ≤ K * ν ^ (-(37 / 16 : ℝ)) * (a + f))
    (hcomp : r ≤ K * ν ^ (-(33 / 16 : ℝ)) * (a + f)) :
    a ^ 2 + 2 * μ * u ^ 2 + r ^ 2 + 2 * u * f ≤
      (3 * K ^ 2 * ν ^ (-(33 / 16 : ℝ)) * (a + f)) ^ 2 := by
  let Y := a + f
  let A := K * ν ^ (-(33 / 16 : ℝ)) * Y
  have hY : 0 ≤ Y := add_nonneg ha hf
  have ha' : a ≤ A := (le_add_of_nonneg_right hf).trans (le_mul_of_one_le_left hY
    (one_le_mul_of_one_le_of_one_le hK (rpow_one_le_of_nonpos hn hv (by norm_num))))
  have hpow : ν ^ (1 / 2 : ℝ) * (ν ^ (-(37 / 16 : ℝ))) ^ 2 =
      (ν ^ (-(33 / 16 : ℝ))) ^ 2 := by
    rw [sq, sq, ← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
    norm_num
  have hw : μ * u ^ 2 ≤ K * A ^ 2 := by
    calc
      _ ≤ (K * ν ^ (1 / 2 : ℝ)) * (K * ν ^ (-(37 / 16 : ℝ)) * Y) ^ 2 :=
        mul_le_mul hμ (pow_le_pow_left₀ hu hfull 2) (sq_nonneg _) (by positivity)
      _ = K ^ 3 * (ν ^ (1 / 2 : ℝ) * (ν ^ (-(37 / 16 : ℝ))) ^ 2) * Y ^ 2 := by ring
      _ = K * A ^ 2 := by rw [hpow]; unfold A; ring
  have hwork : u * f ≤ A ^ 2 := by
    have hp : ν ^ (-(37 / 16 : ℝ)) ≤ (ν ^ (-(33 / 16 : ℝ))) ^ 2 := by
      rw [sq, ← Real.rpow_add hn, ← neg_add]
      exact rpow_neg_le_rpow_neg hn hv (by norm_num)
    have hk : K ≤ K ^ 2 := le_self_pow₀ hK (by decide)
    calc
      _ ≤ K * ν ^ (-(37 / 16 : ℝ)) * Y * Y :=
        mul_le_mul hfull (le_add_of_nonneg_left ha) hf (by positivity)
      _ = K * ν ^ (-(37 / 16 : ℝ)) * Y ^ 2 := by ring
      _ ≤ K ^ 2 * (ν ^ (-(33 / 16 : ℝ))) ^ 2 * Y ^ 2 := by gcongr
      _ = A ^ 2 := by unfold A; ring
  have hc : 4 + 2 * K ≤ (3 * K) ^ 2 := by nlinarith only [hK, sq_nonneg (K - 1)]
  calc
    _ ≤ (4 + 2 * K) * A ^ 2 := by
      have hr' : r ≤ A := hcomp
      linarith only [pow_le_pow_left₀ ha ha' 2, hw, pow_le_pow_left₀ hr hr' 2, hwork]
    _ ≤ (3 * K) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by unfold A Y; ring

/-- Appendix E.5, fast linear estimate for a given forced orbit. The same
constant works for all viscosities up to the threshold of Theorem 1.1 and
every observation time. No time support condition is imposed on the source. -/
theorem appendix_fast_linear (cwz : CWZ2023Inputs) (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν T : ℝ}, 0 < ν → ν ≤ nu0Of cwz Lz → 0 < T →
      ∀ {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)},
      ForcedOrbit Lz ν (muOf cwz Lz ν) T V U H →
      (∀ b > (0 : ℝ), IntegrableOn (fun t => normGradL2Pipe Lz (U t) ^ 2) (Ioc 0 b)) →
      ‖U‖ ≤ C * ν ^ (-(37 / 16 : ℝ)) * (‖V 0‖ + ‖H‖) ∧
      MemLp (fun t => normGradL2Pipe Lz (U t)) 2 (volume.restrict (Ioi 0)) ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖V t‖ + Real.sqrt ν * (eLpNorm (fun s => normGradL2Pipe Lz (U s)) 2
          (volume.restrict (Ioi 0))).toReal ≤
          C * ν ^ (-(33 / 16 : ℝ)) * (‖V 0‖ + ‖H‖) := by
  obtain ⟨K₀,hK₀,htime⟩ := appendix_fast_time cwz hL HL
  let K := max K₀ (cStarOf cwz * Lz ^ (-(1 / 2 : ℝ)))
  have hbase : K₀ ≤ K := le_max_left _ _
  have hK := hK₀.trans hbase
  have hcost : K ≤ 6 * K ^ 2 := by
    linarith only [le_self_pow₀ hK (by decide : (2 : ℕ) ≠ 0), sq_nonneg K]
  refine ⟨6 * K ^ 2, hK.trans hcost, ?_⟩
  intro ν T hn hv _hT V U H ho hg
  let μ := muOf cwz Lz ν
  have hμ : 0 < μ := mul_pos (cStarOf_pos cwz) (Real.rpow_pos_of_pos (div_pos hn hL) _)
  have hμK : μ ≤ K * ν ^ (1 / 2 : ℝ) := by
    have he : μ = (cStarOf cwz * Lz ^ (-(1 / 2 : ℝ))) * ν ^ (1 / 2 : ℝ) := by
      unfold μ muOf
      rw [Real.div_rpow hn.le hL.le, div_eq_mul_inv, ← Real.rpow_neg hL.le]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn.le _)
  obtain ⟨hu,R,Z,hrz,hr⟩ := htime hn hv ho
  have hv1 : ν ≤ 1 := hv.trans (nu0Of_pos_and_lt_one cwz hL HL).2.le
  have hscale := appendix_fast_scale hn hv1 hK hμK (norm_nonneg (V 0)) (norm_nonneg H)
    (norm_nonneg U) (add_nonneg (norm_nonneg R) (norm_nonneg Z))
    (hu.trans (by gcongr)) (hr.trans (by gcongr))
  let B := 3 * K ^ 2 * ν ^ (-(33 / 16 : ℝ)) * (‖V 0‖ + ‖H‖)
  have hB : 0 ≤ B := by unfold B; positivity
  have he (b : ℝ) (hb : 0 < b) :
      ‖V b‖ ^ 2 + 2 * ν * (∫ t in Ioc (0 : ℝ) b, normGradL2Pipe Lz (U t) ^ 2) ≤ B ^ 2 :=
    (appendix_fast_energy_on hL hμ.le ho hrz hb (hg b hb)).trans hscale
  have hbound (b : ℝ) (hb : 0 < b) :
      (∫ t in Ioc (0 : ℝ) b, normGradL2Pipe Lz (U t) ^ 2) ≤ B ^ 2 / ν := by
    rw [le_div_iff₀ hn]
    have hj := (le_add_of_nonneg_left (sq_nonneg _)).trans (he b hb)
    linarith only [hj, sq_nonneg B]
  obtain ⟨hi,hgi⟩ := appendix_fast_halfline hg hbound
  obtain ⟨hm,heq⟩ := appendix_fast_norm (g := fun t => normGradL2Pipe Lz (U t))
    (fun _ => Real.sqrt_nonneg _) hi
  have hgrad : Real.sqrt ν * (eLpNorm (fun t => normGradL2Pipe Lz (U t)) 2
      (volume.restrict (Ioi 0))).toReal ≤ B := by
    apply le_of_sq_le_sq _ hB
    rw [mul_pow, Real.sq_sqrt hn.le, heq, mul_comm]
    exact (le_div_iff₀ hn).mp hgi
  refine ⟨hu.trans ?_,hm,fun t ht => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbase.trans hcost)
      (Real.rpow_nonneg hn.le _)) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have ht' : ‖V t‖ ≤ B := by
    apply le_of_sq_le_sq _ hB
    rcases ht.eq_or_lt with rfl | ht
    · have hμ' : 0 ≤ muOf cwz Lz ν := hμ.le
      refine le_trans ?_ hscale
      exact ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (by positivity))
    have hpos : 0 ≤ ∫ s in Ioc (0 : ℝ) t, normGradL2Pipe Lz (U s) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) hpos)).trans (he t ht)
  refine (add_le_add ht' hgrad).trans_eq ?_
  unfold B
  ring

/-- Appendix E.5 energy of the continuous representative on the half-line. -/
def fastLinearE0 (ν : ℝ) (V : ℝ → PipeVelocity Lz) : ℝ :=
  sSup ((fun t => ‖V t‖) '' Ici 0) +
    Real.sqrt ν * Real.sqrt (∫ t in Ioi (0 : ℝ), normGradL2Pipe Lz (V t) ^ 2)

private lemma appendix_fast_gradient_scale {C M I : ℝ} (hn : 0 < ν)
    (h : ν * I ≤ (C * ν ^ (-(33 / 16 : ℝ)) * M) ^ 2) :
    I ≤ C ^ 2 * ν ^ (-(41 / 8 : ℝ)) * M ^ 2 := by
  have hp : (ν ^ (-(33 / 16 : ℝ))) ^ 2 = ν * ν ^ (-(41 / 8 : ℝ)) := by
    rw [sq, ← Real.rpow_add hn]
    exact (show ν ^ (-(33 / 16 : ℝ) + -(33 / 16 : ℝ)) =
        ν ^ (1 : ℝ) * ν ^ (-(41 / 8 : ℝ)) by rw [← Real.rpow_add hn]; norm_num).trans
      (by rw [Real.rpow_one])
  apply le_of_mul_le_mul_left _ hn
  refine h.trans_eq ?_
  rw [mul_pow, mul_pow, hp]
  ring

/-- Supremum version of the low-energy estimate, including finiteness of
both terms and the squared gradient bound used at the next energy level. -/
theorem appendix_fast_E0 (cwz : CWZ2023Inputs) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν T : ℝ}, 0 < ν → ν ≤ nu0Of cwz Lz → 0 < T →
      ∀ {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)},
      ForcedOrbit Lz ν (muOf cwz Lz ν) T V U H →
      (∀ b > (0 : ℝ), IntegrableOn (fun t => normGradL2Pipe Lz (U t) ^ 2) (Ioc 0 b)) →
      BddAbove ((fun t => ‖V t‖) '' Ici 0) ∧
      IntegrableOn (fun t => normGradL2Pipe Lz (V t) ^ 2) (Ioi 0) ∧
      fastLinearE0 ν V ≤ C * ν ^ (-(33 / 16 : ℝ)) * (‖V 0‖ + ‖H‖) ∧
      ‖U‖ ≤ C * ν ^ (-(37 / 16 : ℝ)) * (‖V 0‖ + ‖H‖) ∧
      (∫ t in Ioi (0 : ℝ), normGradL2Pipe Lz (V t) ^ 2) ≤
        C ^ 2 * ν ^ (-(41 / 8 : ℝ)) * (‖V 0‖ + ‖H‖) ^ 2 := by
  obtain ⟨C,hC,hest⟩ := appendix_fast_linear cwz hL HL
  refine ⟨C,hC,?_⟩
  intro ν T hn hv hT V U H ho hg
  obtain ⟨hu,hm,hpt⟩ := hest hn hv hT ho hg
  let G := fun t => normGradL2Pipe Lz (U t)
  let D := (eLpNorm G 2 (volume.restrict (Ioi 0))).toReal
  let B := C * ν ^ (-(33 / 16 : ℝ)) * (‖V 0‖ + ‖H‖)
  have hi : IntegrableOn (fun t => G t ^ 2) (Ioi 0) := by
    have hi' := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    simp only [Real.norm_eq_abs, sq_abs] at hi'
    exact hi'
  have hrep : (fun t => G t ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => normGradL2Pipe Lz (V t) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae ho.2.2.2] with t ht he
    rw [(he.2 ht).1]
  have heq : D ^ 2 = ∫ t in Ioi (0 : ℝ), normGradL2Pipe Lz (V t) ^ 2 :=
    (appendix_fast_norm (g := G) (fun _ => Real.sqrt_nonneg _) hi).2.trans (integral_congr_ae hrep)
  have hub : B - Real.sqrt ν * D ∈ upperBounds ((fun t => ‖V t‖) '' Ici 0) :=
    forall_mem_image.mpr fun t ht => le_sub_iff_add_le.mpr (hpt t ht)
  refine ⟨⟨_,hub⟩, hi.congr hrep, ?_, hu, ?_⟩
  · unfold fastLinearE0
    rw [← heq, Real.sqrt_sq (show 0 ≤ D from ENNReal.toReal_nonneg)]
    exact le_sub_iff_add_le.mp (csSup_le ⟨‖V 0‖,0,le_rfl,rfl⟩ hub)
  · have hd : Real.sqrt ν * D ≤ B := (le_add_of_nonneg_left (norm_nonneg _)).trans (hpt 0 le_rfl)
    have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg) hd 2
    rw [mul_pow, Real.sq_sqrt hn.le, heq] at hs
    exact appendix_fast_gradient_scale hn hs

end PipePoiseuille
