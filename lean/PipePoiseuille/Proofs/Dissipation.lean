-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Dissipation
public import PipePoiseuille.Proofs.TimeBalance
public import PipePoiseuille.Proofs.OrbitWork

/-!
# Weighted kinetic energy including viscosity dissipation
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem weighted_dissipation {U W D R Z : ℝ → ℝ} {μ a M N T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1/2) (ha : 0 ≤ a)
    (hc : ContinuousOn U (Ici 0)) (hw : ContinuousOn W (Ici 0)) (hT : 0 ≤ T)
    (hinit : U 0 = a) (hu : ∀ t, 0 ≤ t → 0 ≤ U t)
    (hg : ∀ t, 0 ≤ t → U t ≤ Real.exp t * a)
    (hd : ∀ t, 0 < t → HasDerivAt (fun s => U s ^ 2) (W t - D t) t)
    (hn : ∀ t, 0 < t → 0 ≤ D t)
    (hW : ∀ t, 0 < t → W t ≤ 2 * U t ^ 2 ∧ W t ≤ 2 * (R t ^ 2 + Z t ^ 2))
    (g w : TimeSignal E) (r z : TimeSignal F)
    (h₁ : ∀ᵐ t : ℝ, ‖g t‖ = (Ioc (0 : ℝ) 1).indicator (fun s => Real.exp (μ*s) * U s) t)
    (h₂ : ∀ᵐ t : ℝ, 1 ≤ t → ‖w t‖ = Real.exp (μ*t) * U t ∧
      ‖r t‖ = Real.exp (μ*t) * R t ∧ ‖z t‖ = Real.exp (μ*t) * Z t)
    (hm : ∀ᵐ ξ : ℝ, ‖(𝓕 w) ξ‖ ≤ M * ‖(𝓕 g) ξ‖ ∧
      ‖(𝓕 r) ξ‖ + ‖(𝓕 z) ξ‖ ≤ N * ‖(𝓕 g) ξ‖) :
    IntegrableOn (fun t => Real.exp (μ*t)^2 * D t) (Ioc 0 T) ∧
    (Real.exp (μ*T) * U T)^2 + (∫ t in Ioc 0 T, Real.exp (μ*t)^2 * D t) ≤
      cutoffConstant * (1 + μ * M ^ 2 + N ^ 2) * a ^ 2 := by
  obtain ⟨hi,he⟩ := dissipation_balance (μ := μ) hc hw hT hd hn
  refine ⟨hi,?_⟩
  rw [he,hinit]
  let B := fun t => Real.exp (μ*t)^2 * (2 * μ * U t ^ 2 + W t)
  let A := (Real.exp 2 * a)^2
  have hB : ContinuousOn B (Ici 0) := by unfold B; fun_prop
  have hbi (b : ℝ) : IntegrableOn B (Ioc 0 b) :=
    (hB.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hunit (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : Real.exp (μ*t) * U t ≤ Real.exp 2 * a := by
    apply (mul_le_mul_of_nonneg_left (hg t ht.1.le) (Real.exp_pos _).le).trans
    rw [← mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [ht.2,mul_le_mul_of_nonneg_right hμ1 ht.1.le])) ha
  have hshort (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) : (∫ t in Ioc 0 b, B t) ≤ 3 * A := by
    calc
      _ ≤ (∫ _t in Ioc 0 b, 3 * A) := by
        apply setIntegral_mono_on (hbi b) (integrableOn_const (by simp)) measurableSet_Ioc
        intro t ht
        have h := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hu t ht.1.le))
          (hunit t ⟨ht.1,ht.2.trans hb'⟩) 2
        have hle : 2 * μ * U t ^ 2 + W t ≤ 3 * U t ^ 2 := by
          linarith only [(hW t ht.1).1,mul_le_mul_of_nonneg_right hμ1 (sq_nonneg (U t))]
        apply (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans
        rw [mul_left_comm,← mul_pow]
        exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := by
        rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hb,smul_eq_mul]
        exact mul_le_of_le_one_left (by unfold A; positivity) hb'
  have hin : ‖g‖ ^ 2 ≤ A := by
    apply input_norm_sq
    filter_upwards [h₁] with t ht
    rw [ht]
    by_cases h : t ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact hunit t h
    simp [h]
  have hsq {x L : ℝ} (hx : 0 ≤ x) (h : x ≤ L * ‖g‖) : x^2 ≤ L^2 * A := by
    apply (pow_le_pow_left₀ hx h 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hin (sq_nonneg _)
  have hv := hsq (norm_nonneg _) (time_plancherel_bound g w (hm.mono fun _ h => h.1))
  have hr := hsq (norm_nonneg _) (time_plancherel_bound g r (M := N)
    (hm.mono fun _ h => (le_add_of_nonneg_right (norm_nonneg _)).trans h.2))
  have hz := hsq (norm_nonneg _) (time_plancherel_bound g z (M := N)
    (hm.mono fun _ h => (le_add_of_nonneg_left (norm_nonneg _)).trans h.2))
  have htail : (∫ t in Ioc 0 T, B t) ≤ 3 * A + 2 * μ * (M^2 * A) + 4 * (N^2 * A) := by
    rcases le_total T 1 with ht|ht
    · exact (hshort _ hT ht).trans (by unfold A; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    let J := fun t : ℝ => 2 * μ * ‖w t‖^2 + 2 * (‖r t‖^2 + ‖z t‖^2)
    have hJ : Integrable J :=
      ((signal_integrable_sq w).const_mul (2*μ)).add (((signal_integrable_sq r).add (signal_integrable_sq z)).const_mul 2)
    have hB' : IntegrableOn B (Ioc 1 T) := (hbi T).mono_set (Ioc_subset_Ioc_left zero_le_one)
    have hle : (∫ t in Ioc 1 T, B t) ≤ ∫ t, J t := by
      refine (integral_mono_ae hB' hJ.integrableOn ?_).trans
        (setIntegral_le_integral hJ (ae_of_all _ fun t => by unfold J; positivity))
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae h₂] with t ht' hv'
      obtain ⟨h₃,h₄,h₅⟩ := hv' ht'.1.le
      unfold J B
      rw [h₃,h₄,h₅]
      linarith only [mul_le_mul_of_nonneg_left (hW t (zero_lt_one.trans ht'.1)).2
        (sq_nonneg (Real.exp (μ*t)))]
    unfold J at hle
    erw [integral_add ((signal_integrable_sq w).const_mul (2*μ))
      (((signal_integrable_sq r).add (signal_integrable_sq z)).const_mul 2),
      integral_const_mul,integral_const_mul,integral_add (signal_integrable_sq r) (signal_integrable_sq z),
      ← signal_norm_sq,← signal_norm_sq,← signal_norm_sq] at hle
    rw [← Ioc_union_Ioc_eq_Ioc zero_le_one ht,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hbi 1) hB']
    linarith only [hshort 1 zero_le_one le_rfl,hle,mul_le_mul_of_nonneg_left hv hμ.le,hr,hz]
  have ha' : a^2 ≤ A := pow_le_pow_left₀ ha (le_mul_of_one_le_left ha (Real.one_le_exp (by norm_num))) 2
  change a^2 + (∫ t in Ioc 0 T, B t) ≤ _
  apply (add_le_add ha' htail).trans
  unfold cutoffConstant A
  linarith only [mul_nonneg (mul_nonneg hμ.le (sq_nonneg M)) (sq_nonneg (Real.exp 2 * a))]

private lemma dissipation_limit {D : ℝ → ℝ} {B : ℝ} (hn : ∀ t, 0 ≤ D t)
    (h : ∀ T, 0 ≤ T → IntegrableOn D (Ioc 0 T) ∧ (∫ t in Ioc 0 T, D t) ≤ B) :
    IntegrableOn D (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), D t) ≤ B := by
  have hi : IntegrableOn D (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 _ tendsto_id
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with T hT
      simp only [id_eq,intervalIntegral.integral_of_le (show 0 ≤ T from hT),Real.norm_of_nonneg (hn _)]
      exact (h T hT).2
    intro T
    rcases le_total 0 T with hT|hT
    · exact (h T hT).1
    simp [Ioc_eq_empty_of_le hT]
  refine ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id) ?_⟩
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with T hT
  rw [id_eq,intervalIntegral.integral_of_le (show 0 ≤ T from hT)]
  exact (h T hT).2

theorem orbit_dissipation {Lz ν μ C : ℝ} {hL : 0 < Lz} (H : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1/2) (hres : ResolventControl Lz ν μ C) :
    DissipationBound Lz ν μ C := by
  intro u₀ u h₀ hu D B
  obtain ⟨U,hU,hc⟩ := lift_orbit hu
  have hcont : ContinuousOn (fun t => normL2Pipe Lz (u t)) (Ici 0) :=
    hc.norm.congr (fun t ht => (pipe_norm_ae (hU t ht)).symm)
  have hi : normL2Pipe Lz (u 0) = normL2Pipe Lz u₀ := by
    unfold normL2Pipe normLpPipe
    rw [eLpNorm_congr_ae hu.2.1]
  obtain ⟨W,hw,hwork⟩ := continuous_work hL hν h₀ hu
  have hq := faster_rate H hν hres hμ hμ1 _ _ h₀ hu
  obtain ⟨g,w,r,z,hg,hout,hfreq⟩ := orbit_signals H hν hu hres hq le_rfl
    (lt_add_of_pos_right _ (rateStep_pos _))
  have h (T : ℝ) (hT : 0 ≤ T) : IntegrableOn D (Ioc 0 T) ∧
      (Real.exp (μ*T) * normL2Pipe Lz (u T))^2 + (∫ t in Ioc 0 T, D t) ≤ B :=
    weighted_dissipation (D := fun t => 2 * ν * normGradL2Pipe Lz (u t)^2)
      (R := fun t => normL2Pipe Lz (compR_C (u t))) (Z := fun t => normL2Pipe Lz (compZ_C (u t)))
      hμ hμ1 ENNReal.toReal_nonneg hcont hw hT hi (fun _ _ => ENNReal.toReal_nonneg)
      (orbit_growth (orbit_energy hL) hν h₀ hu)
      (fun _ ht => (hwork _ ht).1) (fun _ _ => by positivity)
      (fun _ ht => (hwork _ ht).2) g w r z hg hout hfreq
  have ht := dissipation_limit (D := D) (B := B) (fun _ => by unfold D; positivity)
    (fun T hT => ⟨(h T hT).1,(le_add_of_nonneg_left (sq_nonneg _)).trans (h T hT).2⟩)
  exact ⟨ht.1,ht.2,fun _ hT => (h _ hT).2⟩

end PipePoiseuille
