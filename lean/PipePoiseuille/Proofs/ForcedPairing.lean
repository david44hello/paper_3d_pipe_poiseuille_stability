-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import all PipePoiseuille.Proofs.OrbitTransfer

public import PipePoiseuille.Defs.Dynamics
public import PipePoiseuille.Proofs.OrbitEquation
public import PipePoiseuille.Proofs.ForcedEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy estimate on the first time unit for a truncated source

The strong orbit may change its equation when the forcing stops.
We pair its equation with velocity and split the time integral at
the truncation point.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν μ : ℝ}

lemma physical_components {U : PipeVelocity Lz} {R Z : PipeScalar Lz}
    (he : ∀ᵐ x ∂pipeMeasure Lz, R x = compR_C U x ∧ Z x = compZ_C U x) :
    ‖R‖ ^ 2 + ‖Z‖ ^ 2 ≤ ‖U‖ ^ 2 := by
  have hi {E : Type} [NormedAddCommGroup E] (v : Lp E 2 (pipeMeasure Lz)) :
      Integrable (fun x => ‖v x‖ ^ 2) (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  rw [pipe_signal_sq,pipe_signal_sq,pipe_signal_sq,
    ← integral_add (hi R) (hi Z)]
  apply integral_mono_ae ((hi R).add (hi Z)) (hi U)
  filter_upwards [he] with x hx
  simp only [Pi.add_apply,hx.1,hx.2]
  exact cylindrical_sq U x

lemma weighted_pairing {U D H : PipeVelocity Lz} {R Z : PipeScalar Lz} {P : Space3 → ℂ}
    (hgreen : PipeGreen Lz) (hν : 0 < ν) (hu : InDomainLnu Lz U) (hp : InH1Pipe Lz P)
    (hz : ∀ᵐ x ∂pipeMeasure Lz, R x = compR_C U x ∧ Z x = compZ_C U x)
    (he : ∀ᵐ x ∂pipeMeasure Lz,
       D x - (ν : ℂ) • weakLapPipe Lz U x + (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 U x +
         mkSpace3C 0 0 (-2 * WfieldC U x) + weakGradPipeC Lz P x = μ • U x + H x) :
    2 * inner ℝ U D ≤ 2 * μ * ‖U‖ ^ 2 + (4 * ‖R‖ * ‖Z‖ + 2 * ‖H‖ * ‖U‖) := by
  obtain ⟨_,_,hw⟩ := cylindrical_mem (Lp.memLp U)
  let w := hw.toLp _
  have hw' : ∀ᵐ x ∂pipeMeasure Lz, w x = WfieldC U x := hw.coeFn_toLp
  have hr : ‖w‖ ≤ ‖R‖ := by
    apply radial_contraction
    filter_upwards [hz,hw'] with x hx hy
    rw [hy,hx.1,radial_moment_identity]
  have hstep : ∀ᵐ x ∂pipeMeasure Lz, inner ℝ (U x) (D x) =
      ν * inner ℝ (U x) (weakLapPipe Lz U x) -
      inner ℝ (U x) ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 U x) +
      2 * inner ℝ (w x) (Z x) - inner ℝ (U x) (weakGradPipeC Lz P x) +
      μ * inner ℝ (U x) (U x) + inner ℝ (U x) (H x) := by
    filter_upwards [he,hw',hz] with x hx hy hz
    have h := congrArg (fun y => inner ℝ (U x) y) hx
    rw [show (ν : ℂ) • weakLapPipe Lz U x = ν • weakLapPipe Lz U x by rw [Complex.coe_smul]] at h
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, lift_work] at h
    rw [hy,hz.2]
    linarith only [h]
  obtain ⟨⟨hLap,h₁⟩,⟨hAdv,h₂⟩,hgrad⟩ := hgreen _ hu
  obtain ⟨hPress,h₃⟩ := hgrad P hp
  have hI := L2.integrable_inner (𝕜 := ℝ) w Z
  have hJ := (hLap.const_mul ν).sub hAdv
  have hQ := (hJ.add (hI.const_mul 2)).sub hPress
  have hM := (L2.integrable_inner (𝕜 := ℝ) U U).const_mul μ
  have hi : inner ℝ U D = _ := (L2.inner_def (𝕜 := ℝ) U D).trans (integral_congr_ae hstep)
  erw [integral_add (hQ.add hM) (L2.integrable_inner (𝕜 := ℝ) U H), integral_add hQ hM,
    integral_sub (hJ.add (hI.const_mul 2)) hPress, integral_add hJ (hI.const_mul 2),
    integral_sub (hLap.const_mul ν) hAdv,integral_const_mul,integral_const_mul,integral_const_mul,
    h₁,h₂,h₃, ← L2.inner_def, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq] at hi
  have hwz := (real_inner_le_norm w Z).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  linarith only [hi,hwz,real_inner_le_norm U H,mul_nonneg hν.le (sq_nonneg (normGradL2Pipe Lz U))]

lemma split_energy {T t : ℝ} {V : ℝ → PipeVelocity Lz}
    (hc : ContinuousOn V (Icc (0 : ℝ) 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ T → DifferentiableAt ℝ V s)
    (hi : IntegrableOn (fun s => 2 * inner ℝ (V s) (deriv V s)) (Ioc (0 : ℝ) 1))
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ s in Ioc (0 : ℝ) t, 2 * inner ℝ (V s) (deriv V s)) = ‖V t‖ ^ 2 - ‖V 0‖ ^ 2 := by
  let E := fun s => ‖V s‖ ^ 2
  let D := fun s => 2 * inner ℝ (V s) (deriv V s)
  have hseg (b c : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) (hc' : c ≤ 1) (h : T ≤ b ∨ c ≤ T) :
      (∫ s in b..c, D s) = E c - E b := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc
    · exact (hc.norm.pow 2).mono (Icc_subset_Icc hb hc')
    · intro x hx
      have hxT : x ≠ T := by
        rcases h with h|h
        · exact ne_of_gt (h.trans_lt hx.1)
        · exact ne_of_lt (hx.2.trans_le h)
      exact (hd x ⟨hb.trans_lt hx.1,hx.2.trans_le hc'⟩ hxT).hasDerivAt.norm_sq
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mpr
        (hi.mono_set (Ioc_subset_Ioc hb hc'))
  rw [← intervalIntegral.integral_of_le ht.1.le]
  by_cases h : T ≤ 0 ∨ t ≤ T
  · exact hseg 0 t le_rfl ht.1.le ht.2 h
  push Not at h
  have hi₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.1.le).mpr
    (hi.mono_set (Ioc_subset_Ioc_right (h.2.le.trans ht.2)))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.2.le).mpr
    (hi.mono_set (Ioc_subset_Ioc h.1.le ht.2))
  change (∫ s in (0 : ℝ)..t, D s) = E t - E 0
  erw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    hseg 0 T le_rfl h.1.le (h.2.le.trans ht.2) (Or.inr le_rfl),
    hseg T t h.1.le h.2.le ht.2 (Or.inl le_rfl)]
  ring

theorem forced_energy_from_orbit {a T : ℝ} {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)}
    {R Z : TimeL2 (PipeScalar Lz)} (hν : 0 < ν) (hgreen : PipeGreen Lz)
    (hcomp : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, R t x = compR_C (U t) x ∧ Z t x = compZ_C (U t) x)
    (h₀ : ‖V 0‖ ≤ a) (ho : ForcedOrbit Lz ν μ T V U H) :
    ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ‖U t‖ ^ 2 ≤ a ^ 2 + 2 * μ * firstEnergy U t +
        ∫ s in Ioc (0 : ℝ) t, 4 * ‖R s‖ * ‖Z s‖ + 2 * ‖H s‖ * ‖U s‖ := by
  obtain ⟨hc',hd',hi,he'⟩ := ho
  have hc : ContinuousOn V (Icc (0 : ℝ) 1) := hc'.mono fun _ hx => hx.1
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ T → DifferentiableAt ℝ V s := fun s hs => hd' s hs.1
  have he : ∀ᵐ s : ℝ, s ∈ Ioc (0 : ℝ) 1 → V s = U s ∧ InDomainLnu Lz (U s) ∧
      ∃ P, InH1Pipe Lz P ∧ ∀ᵐ x ∂pipeMeasure Lz, deriv V s x - (ν : ℂ) • weakLapPipe Lz (U s) x +
        (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
        weakGradPipeC Lz P x = μ • U s x + H s x := by
    filter_upwards [he'] with s hs ht
    obtain ⟨h₁,h₂,_,_,P,hp,_,hq⟩ := hs.2 ht.1
    exact ⟨h₁,h₂,P,hp,hq⟩
  have hstep : ∀ᵐ s : ℝ, s ∈ Ioc (0 : ℝ) 1 → 2 * inner ℝ (V s) (deriv V s) ≤
      2 * μ * ‖U s‖ ^ 2 + (4 * ‖R s‖ * ‖Z s‖ + 2 * ‖H s‖ * ‖U s‖) := by
    filter_upwards [he,hcomp] with s hs hr
    intro ht
    obtain ⟨hv,hu,P,hp,h⟩ := hs ht
    rw [hv]
    exact weighted_pairing hgreen hν hu hp hr h
  have hi₁ := (signal_integrable_sq U).const_mul (2 * μ)
  have hi₂ : Integrable (fun s => 4 * ‖R s‖ * ‖Z s‖ + 2 * ‖H s‖ * ‖U s‖) := by
    simp_rw [mul_assoc]
    exact (((Lp.memLp R).norm.integrable_mul (Lp.memLp Z).norm).const_mul 4).add
      (((Lp.memLp H).norm.integrable_mul (Lp.memLp U).norm).const_mul 2)
  filter_upwards [he] with t ht
  intro ht'
  have hle := integral_mono_ae (hi.mono_set (Ioc_subset_Ioc_right ht'.2)) (hi₁.add hi₂).integrableOn
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hstep] with s hs h
      exact h (Ioc_subset_Ioc_right ht'.2 hs))
  erw [split_energy hc hd hi ht', integral_add hi₁.integrableOn hi₂.integrableOn,
    integral_const_mul, (ht ht').1] at hle
  unfold firstEnergy
  linarith only [hle, pow_le_pow_left₀ (norm_nonneg _) h₀ 2]

end PipePoiseuille
