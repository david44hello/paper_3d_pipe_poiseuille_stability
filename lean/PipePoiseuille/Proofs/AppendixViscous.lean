-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.TransportConclusion
public import PipePoiseuille.Proofs.ForcedPairing

/-!
# Appendix E.1, the viscous estimate for L² initial data

We retain the dissipation in the real energy identity for a given mean-free
forced orbit. The only regularity used at zero for this test is continuity
in L² and local square integrability of the spatial gradient. The two
velocity factors are estimated on the entire trajectory, including the
part after the cutoff.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology

variable {Lz ν σ T : ℝ}

/-- The weighted energy identity on one time slice, before estimating either
the lift or the work of the source. -/
lemma appendix_viscous_pairing {U D H : PipeVelocity Lz} {W Z : PipeScalar Lz}
    {P : Space3 → ℂ} (hL : 0 < Lz) (hu : InDomainLnu Lz U) (hp : InH1Pipe Lz P)
    (hwz : ∀ᵐ x ∂pipeMeasure Lz, W x = WfieldC U x ∧ Z x = compZ_C U x)
    (he : ∀ᵐ x ∂pipeMeasure Lz,
       D x - (ν : ℂ) • weakLapPipe Lz U x + (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 U x +
         mkSpace3C 0 0 (-2 * WfieldC U x) + weakGradPipeC Lz P x = σ • U x + H x) :
    inner ℝ U D = σ * ‖U‖ ^ 2 - ν * normGradL2Pipe Lz U ^ 2 +
      2 * inner ℝ W Z + inner ℝ U H := by
  have hstep : ∀ᵐ x ∂pipeMeasure Lz, inner ℝ (U x) (D x) =
      ν * inner ℝ (U x) (weakLapPipe Lz U x) -
      inner ℝ (U x) ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 U x) +
      2 * inner ℝ (W x) (Z x) - inner ℝ (U x) (weakGradPipeC Lz P x) +
      σ * inner ℝ (U x) (U x) + inner ℝ (U x) (H x) := by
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
  have hM := (L2.integrable_inner (𝕜 := ℝ) U U).const_mul σ
  have hi : inner ℝ U D = _ := (L2.inner_def (𝕜 := ℝ) U D).trans (integral_congr_ae hstep)
  erw [integral_add (hQ.add hM) (L2.integrable_inner (𝕜 := ℝ) U H), integral_add hQ hM,
    integral_sub (hJ.add hI) hPress, integral_add hJ hI, integral_sub (hLap.const_mul ν) hAdv,
    integral_const_mul, integral_const_mul, integral_const_mul, h₁, h₂, h₃,
    ← L2.inner_def, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq] at hi
  linarith only [hi]

variable {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)}
  {W Z : TimeL2 (PipeScalar Lz)}

private lemma appendix_viscous_rate (hL : 0 < Lz) (ho : ForcedOrbit Lz ν σ T V U H)
    (hwz : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz,
      W t x = WfieldC (U t) x ∧ Z t x = compZ_C (U t) x) :
    ∀ᵐ t : ℝ, 0 < t →
      inner ℝ (V t) (deriv V t) = σ * ‖U t‖ ^ 2 - ν * normGradL2Pipe Lz (U t) ^ 2 +
        2 * inner ℝ (W t) (Z t) + inner ℝ (U t) (H t) ∧
      ‖U t‖ ^ 2 ≤ normGradL2Pipe Lz (U t) ^ 2 := by
  filter_upwards [ho.2.2.2, hwz] with t ht hw
  intro hpos
  obtain ⟨hv, hu, _, _, P, hp, _, he⟩ := ht.2 hpos
  rw [hv]
  refine ⟨appendix_viscous_pairing hL hu hp hw he, ?_⟩
  have heq : ‖U t‖ = normL2Pipe Lz (U t) := pipe_norm_ae (ae_of_all _ fun _ => rfl)
  exact pow_le_pow_left₀ (norm_nonneg _) (heq.le.trans (viscous_poincare_complex hL hu.2.1)) 2

private lemma appendix_viscous_absorb {u f : ℝ} (hn : 0 < ν) :
    2 * (u * f) ≤ ν / 2 * u ^ 2 + 2 * ν⁻¹ * f ^ 2 := by
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, show ν * (2 * ν⁻¹ * f ^ 2) = 2 * f ^ 2 by field_simp]
  linarith only [sq_nonneg (ν * u - 2 * f)]

/-- Finite-horizon viscous bound, retaining both the terminal energy and the
gradient integral. The horizon may extend past the cutoff. -/
theorem appendix_viscous_energy_on (hL : 0 < Lz) (hn : 0 < ν) (hs : σ ≤ ν / 4)
    (ho : ForcedOrbit Lz ν σ T V U H)
    (hwz : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz,
      W t x = WfieldC (U t) x ∧ Z t x = compZ_C (U t) x)
    {R : ℝ} (hR : 0 < R)
    (hg : IntegrableOn (fun t => normGradL2Pipe Lz (U t) ^ 2) (Ioc 0 R)) :
    ‖V R‖ ^ 2 + ν * (∫ t in Ioc (0 : ℝ) R, normGradL2Pipe Lz (U t) ^ 2) ≤
      ‖V 0‖ ^ 2 + 2 * (‖W‖ ^ 2 + ‖Z‖ ^ 2) + 2 * ν⁻¹ * ‖H‖ ^ 2 := by
  have hrate := appendix_viscous_rate hL ho hwz
  have hd : IntegrableOn (fun t => 2 * inner ℝ (V t) (deriv V t)) (Ioc 0 R) := by
    have hu := (signal_integrable_sq U).const_mul σ
    have hw := (L2.integrable_inner (𝕜 := ℝ) W Z).const_mul 2
    have hf := L2.integrable_inner (𝕜 := ℝ) U H
    apply ((((hu.integrableOn.sub (hg.const_mul ν)).add hw.integrableOn).add
      hf.integrableOn).const_mul 2).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hrate] with t ht h
    exact congrArg (fun x => 2 * x) (h ht.1).1.symm
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => ‖V t‖ ^ 2) (fun t => 2 * inner ℝ (V t) (deriv V t)) hR.le
    (countable_singleton T) ((ho.1.norm.pow 2).mono Icc_subset_Ici_self)
    (fun t ht => (ho.2.1 t ht.1.1 ht.2).hasDerivAt.norm_sq)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hd)
  rw [intervalIntegral.integral_of_le hR.le] at hftc
  have hj := hg.const_mul ν
  have hw := signal_integrable_sq W
  have hz := signal_integrable_sq Z
  have hlift := (hw.add hz).const_mul 2
  have hf := (signal_integrable_sq H).const_mul (2 * ν⁻¹)
  have hb := hlift.add hf
  have hle := (integral_mono_ae (hd.add hj) hb.integrableOn (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hrate] with t ht h
    obtain ⟨he, hp⟩ := h ht.1
    change 2 * inner ℝ (V t) (deriv V t) + ν * normGradL2Pipe Lz (U t) ^ 2 ≤
      2 * (‖W t‖ ^ 2 + ‖Z t‖ ^ 2) + 2 * ν⁻¹ * ‖H t‖ ^ 2
    linarith only [he, mul_le_mul_of_nonneg_left hp hn.le,
      mul_le_mul_of_nonneg_right hs (sq_nonneg ‖U t‖), real_inner_le_norm (U t) (H t),
      real_inner_le_norm (W t) (Z t), sq_nonneg (‖W t‖ - ‖Z t‖),
      appendix_viscous_absorb (u := ‖U t‖) (f := ‖H t‖) hn])).trans
        (setIntegral_le_integral hb (ae_of_all _ fun t => by
          change 0 ≤ 2 * (‖W t‖ ^ 2 + ‖Z t‖ ^ 2) + 2 * ν⁻¹ * ‖H t‖ ^ 2
          positivity))
  erw [integral_add hd hj, hftc, integral_const_mul, integral_add hlift hf,
    integral_const_mul, integral_add hw hz, integral_const_mul,
    ← signal_norm_sq, ← signal_norm_sq, ← signal_norm_sq] at hle
  linarith only [hle]

private lemma appendix_viscous_halfline {g : ℝ → ℝ} {B : ℝ}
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

private lemma appendix_viscous_norm {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t)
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

private lemma appendix_viscous_moment
    (hw : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, W t x = WfieldC (U t) x) :
    MemLp (fun t => normL2Pipe Lz (WfieldC (U t))) 2 (volume.restrict (Ioi 0)) ∧
    (eLpNorm (fun t => normL2Pipe Lz (WfieldC (U t))) 2
      (volume.restrict (Ioi 0))).toReal ≤ ‖W‖ := by
  have he : (fun t => ‖W t‖ ^ 2) =ᵐ[volume] (fun t => normL2Pipe Lz (WfieldC (U t)) ^ 2) := by
    filter_upwards [hw] with t ht
    rw [pipe_norm_ae ht]
  have hi := (signal_integrable_sq W).congr he
  obtain ⟨hm, hn⟩ := appendix_viscous_norm
    (g := fun t => normL2Pipe Lz (WfieldC (U t))) (fun _ => ENNReal.toReal_nonneg) hi.integrableOn
  refine ⟨hm, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [hn, signal_norm_sq, integral_congr_ae he]
  exact setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)

private lemma appendix_viscous_scale {a f w z K : ℝ}
    (hn : 0 < ν) (hn1 : ν ≤ 1) (ha : 0 ≤ a) (hf : 0 ≤ f)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hk : 1 ≤ K)
    (hfac : w + z ≤ K * ν⁻¹ * viscousSize ν a f) :
    a ^ 2 + 2 * (w ^ 2 + z ^ 2) + 2 * ν⁻¹ * f ^ 2 ≤
      (3 * (K * ν⁻¹ * viscousSize ν a f)) ^ 2 := by
  obtain ⟨hsize, ha', hf'⟩ := viscous_base hn hn1 ha hf
  have hN : 0 ≤ viscousSize ν a f := (add_nonneg ha hf).trans hsize
  have hm : (ν⁻¹ * viscousSize ν a f) ^ 2 ≤ (K * ν⁻¹ * viscousSize ν a f) ^ 2 := by
    rw [mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hk) 2
  linarith only [ha'.trans hm, hf'.trans hm, pow_le_pow_left₀ (add_nonneg hw hz) hfac 2,
    mul_nonneg hw hz, sq_nonneg (K * ν⁻¹ * viscousSize ν a f)]

/-- Appendix E.1, equation `viscous-L2`, for a given mean-free trajectory.
Both time L² norms are over the whole positive half-line. The same constant
works for every cutoff, every trajectory, and every observation time. -/
theorem appendix_viscous_L2 (cwz : CWZ2023Inputs) (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (reg : TransportRegularity Lz) :
    ∃ ν₀ C : ℝ, 0 < ν₀ ∧ ν₀ ≤ nu0Of cwz Lz ∧ 1 ≤ C ∧
      ∀ {ν T : ℝ}, 0 < ν → ν ≤ ν₀ → 0 < T →
      ∀ {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)},
      ForcedOrbit Lz ν (c0Const * ν) T V U H → TruncatedSource Lz T H →
      (∀ R > (0 : ℝ), IntegrableOn (fun t => normGradL2Pipe Lz (U t) ^ 2) (Ioc 0 R)) →
      MemLp (fun t => normGradL2Pipe Lz (U t)) 2 (volume.restrict (Ioi 0)) ∧
      MemLp (fun t => normL2Pipe Lz (WfieldC (U t))) 2 (volume.restrict (Ioi 0)) ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖V t‖ + Real.sqrt ν * (eLpNorm (fun s => normGradL2Pipe Lz (U s)) 2
          (volume.restrict (Ioi 0))).toReal +
          (eLpNorm (fun s => normL2Pipe Lz (WfieldC (U s))) 2
            (volume.restrict (Ioi 0))).toReal ≤
          C * ν⁻¹ * viscousSize ν ‖V 0‖ ‖H‖ := by
  obtain ⟨δ, K, hδ, hk, hfac⟩ := two_factors cwz hL HL reg
  obtain ⟨hν₀, hsmall⟩ := nu0Of_pos_and_lt_one cwz hL HL
  refine ⟨min δ (nu0Of cwz Lz), 7 * K, lt_min hδ hν₀, min_le_right _ _,
    by linarith only [hk], ?_⟩
  intro ν T hn hν hT V U H ho htr hg
  obtain ⟨hδ', hv⟩ := le_min_iff.mp hν
  obtain ⟨A, hA⟩ := lift_map Lz
  obtain ⟨B, hB⟩ := axial_map Lz
  let W := A.compLp U
  let Z := B.compLp U
  let M := K * ν⁻¹ * viscousSize ν ‖V 0‖ ‖H‖
  have hwz : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz,
      W t x = WfieldC (U t) x ∧ Z t x = compZ_C (U t) x := by
    filter_upwards [A.coeFn_compLp U, B.coeFn_compLp U] with t hw hz
    unfold W Z
    rw [hw, hz]
    exact (hA (U t) (U t) (ae_of_all _ fun _ => rfl)).and
      (hB (U t) (U t) (ae_of_all _ fun _ => rfl))
  have hf : ‖W‖ + ‖Z‖ ≤ M := hfac ν hn hδ' hT ho htr A B hA hB
  have hw : ‖W‖ ≤ M := (le_add_of_nonneg_right (norm_nonneg _)).trans hf
  have hm := (norm_nonneg W).trans hw
  have hs : c0Const * ν ≤ ν / 4 := by
    have hc : c0Const ≤ 1 / 4 :=
      mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1)
    linarith only [mul_le_mul_of_nonneg_right hc hn.le]
  have hscale := appendix_viscous_scale hn (hv.trans hsmall.le) (norm_nonneg (V 0))
    (norm_nonneg H) (norm_nonneg W) (norm_nonneg Z) hk hf
  have he (R : ℝ) (hR : 0 < R) :
      ‖V R‖ ^ 2 + ν * (∫ t in Ioc (0 : ℝ) R, normGradL2Pipe Lz (U t) ^ 2) ≤
        (3 * M) ^ 2 :=
    (appendix_viscous_energy_on hL hn hs ho hwz hR (hg R hR)).trans hscale
  have hbound (R : ℝ) (hR : 0 < R) :
      (∫ t in Ioc (0 : ℝ) R, normGradL2Pipe Lz (U t) ^ 2) ≤ (3 * M) ^ 2 / ν := by
    rw [le_div_iff₀ hn, mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (he R hR)
  obtain ⟨hi, hgi⟩ := appendix_viscous_halfline hg hbound
  obtain ⟨hgm, hgn⟩ := appendix_viscous_norm (g := fun t => normGradL2Pipe Lz (U t))
    (fun _ => Real.sqrt_nonneg _) hi
  have hg' : Real.sqrt ν * (eLpNorm (fun t => normGradL2Pipe Lz (U t)) 2
      (volume.restrict (Ioi 0))).toReal ≤ 3 * M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hn.le, hgn, mul_comm]
    exact (le_div_iff₀ hn).mp hgi
  obtain ⟨hwm, hwn⟩ := appendix_viscous_moment (U := U) (W := W)
    (hwz.mono fun _ h => h.mono fun _ hx => hx.1)
  refine ⟨hgm, hwm, fun t ht => ?_⟩
  have ht' : ‖V t‖ ≤ 3 * M := by
    apply le_of_sq_le_sq _ (by positivity)
    rcases ht.eq_or_lt with rfl | ht
    · refine le_trans ?_ hscale
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * (‖W‖ ^ 2 + ‖Z‖ ^ 2))).trans
        (le_add_of_nonneg_right (by positivity))
    have hi' : 0 ≤ ∫ s in Ioc (0 : ℝ) t, normGradL2Pipe Lz (U s) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_right (mul_nonneg hn.le hi')).trans (he t ht)
  refine (add_le_add (add_le_add ht' hg') (hwn.trans hw)).trans_eq ?_
  unfold M
  ring

end PipePoiseuille
