-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenDefs
public import PipePoiseuille.Proofs.FluctuationOrbit
public import PipePoiseuille.Proofs.ForcedContinuation
public import PipePoiseuille.Proofs.HeatFlow

/-!
# Continuation and heat response for the driven equation

The weighted fluctuation of `u` follows the driven equation up to `T` and
continues by the homogeneous linear evolution. Only the source depends on
`carrier`. The damped Stokes orbit starts from the initial trace of `u`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace Driven

open MeasureTheory Set FourierTransform Filter Topology
open scoped ContDiff

variable {carrier : RealFlow}

/-- The weighted projection followed by complexification has H¹ operator norm
at most the exponential weight. -/
private lemma lifted_H1_le {Lz μ t : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH1Pipe Lz f) :
    normH1Pipe Lz (fun x => realToComplex (fluctuation Lz μ t f x)) ≤
      Real.exp (μ * t) * normH1Pipe Lz f := by
  have hn : InH1Pipe Lz (nonZeroAxialR Lz f) :=
    ⟨nonZeroAxialR_memLp hL hf.1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hf i⟩⟩
  have hv : InH1Pipe Lz (fluctuation Lz μ t f) :=
    ⟨hn.1.const_smul (Real.exp (μ * t)), fun i =>
      ⟨_, hasWeakDerivPipe_smul (Real.exp (μ * t)) (real_weak hn i)⟩⟩
  have he : normH1Pipe Lz (fun x => realToComplex (fluctuation Lz μ t f x)) =
      normH1Pipe Lz (fluctuation Lz μ t f) := by
    unfold normH1Pipe normGradL2Pipe
    rw [real_to_complex_normL2 hv.1]
    have hd (i : Fin 3) :
        normL2Pipe Lz (weakDerivPipe Lz i (fun x => realToComplex (fluctuation Lz μ t f x))) =
          normL2Pipe Lz (weakDerivPipe Lz i (fluctuation Lz μ t f)) := by
      rw [norm_congr ((real_to_complex_H1 hL hv).2 i), real_to_complex_normL2 (real_weak hv i).2.1]
    simp_rw [hd]
  rw [he]
  unfold fluctuation
  rw [normH1Pipe_smul hL _ hn, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (nonZeroAxialR_normH1_le hL hf) (Real.exp_pos _).le

section FluctuationRegularity

variable {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}

/-- At any positive time `t ∈ (0, Tmax)` of a driven solution, the weighted fluctuation
lies in `D(L_ν) ∩ H`, has classical derivatives matching weak derivatives, and satisfies
the weighted forced linear PDE with pressure `exp(μ t) (P t - P₀(P t))`. -/
private lemma positive_slice (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let v := fluctuation Lz μ t (u t)
    let vc := fun x => realToComplex (v x)
    InDomainLnu Lz vc ∧ InHPipeC Lz vc ∧
    (∀ i : Fin 3, ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i vc x = realToComplex (partial3 i v x)) ∧
    (∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz vc x = realToComplex (lap3R v x)) ∧
    ∃ q : Space3 → ℂ, InH1Pipe Lz q ∧ IsAxialPeriodic Lz q ∧
      ∀ᵐ x ∂pipeMeasure Lz,
        realToComplex (deriv (fun s => fluctuation Lz μ s (u s) x) t) - (ν : ℂ) • weakLapPipe Lz vc x +
          (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 vc x + mkSpace3C 0 0 (-2 * WfieldC vc x) +
          weakGradPipeC Lz q x = μ • vc x - realToComplex (nonZeroAxialR Lz (weightedConvection μ t (carrier t)) x) := by
  obtain ⟨_, hH10, _, _, _, hreg, hjoint, _⟩ := id hs
  have hu_sm : ContDiffOn ℝ ∞ (u t) closedPipe :=
    hjoint.1.comp (f := fun x : Space3 => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun x hx => ⟨ht, hx⟩)
  have hu_per : IsAxialPeriodic Lz (u t) := (hreg t ht.1 ht.2).2.1
  have hu_open : ContDiffOn ℝ ∞ (u t) PipeOpen := (hreg t ht.1 ht.2).1
  have hP_sm : ContDiffOn ℝ ∞ (P t) closedPipe := (hjoint.2 t ht).2.2
  have hP_per : IsAxialPeriodic Lz (P t) := (hreg t ht.1 ht.2).2.2.2.1
  have hP_open : ContDiffOn ℝ ∞ (P t) PipeOpen := (hreg t ht.1 ht.2).2.2.1
  set c := Real.exp (μ * t)
  set v := fluctuation Lz μ t (u t)
  set vc : Space3 → Space3C := fun x => realToComplex (v x)
  have hvc_eq : vc = (c : ℂ) • fun x => realToComplex (nonZeroAxialR Lz (u t) x) := by
    funext x
    change realToComplex (c • nonZeroAxialR Lz (u t) x) = (c : ℂ) • realToComplex (nonZeroAxialR Lz (u t) x)
    rw [← realToComplexCLM_apply, realToComplexCLM.map_smul, Complex.coe_smul]; rfl
  -- Weak first and second derivatives via `complement_weak`
  have hw1 (i : Fin 3) : HasWeakDerivPipe Lz i vc (fun x => realToComplex (partial3 i v x)) := by
    have h1 := (complement_weak hL hu_per hu_sm (fun _ _ => rfl) (a := none) (b := some (i, none)) rfl hu_per).smul (c : ℂ)
    refine weak_congr h1 (ae_of_all _ fun x => (congrFun hvc_eq x).symm) ?_
    filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
    change (c : ℂ) • realToComplex (partial3 i (nonZeroAxialR Lz (u t)) x) = realToComplex (partial3 i v x)
    rw [show partial3 i v x = c • partial3 i (nonZeroAxialR Lz (u t)) x from by
      rw [fluctuation_partial hL hu_open hu_per hx.1 i, partial_complement hL hu_open hu_per hx.1 i]
      rfl]
    rw [Complex.coe_smul, ← realToComplexCLM_apply, ← realToComplexCLM.map_smul]; rfl
  have hw2 (i j : Fin 3) : HasWeakDerivPipe Lz i (fun x => realToComplex (partial3 j v x))
      (fun x => realToComplex (partial3 i (partial3 j v) x)) := by
    have h1 := (complement_weak hL hu_per hu_sm (fun _ _ => rfl) (a := some (j, none))
      (b := some (i, some j)) rfl (partial3_periodic hu_per j)).smul (c : ℂ)
    refine weak_congr h1 ?_ ?_
    · filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
      change (c : ℂ) • realToComplex (partial3 j (nonZeroAxialR Lz (u t)) x) = realToComplex (partial3 j v x)
      rw [show partial3 j v x = c • partial3 j (nonZeroAxialR Lz (u t)) x from by
        rw [fluctuation_partial hL hu_open hu_per hx.1 j, partial_complement hL hu_open hu_per hx.1 j]; rfl]
      rw [Complex.coe_smul, ← realToComplexCLM_apply, ← realToComplexCLM.map_smul]; rfl
    · filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
      change (c : ℂ) • realToComplex (partial3 i (partial3 j (nonZeroAxialR Lz (u t))) x) =
        realToComplex (partial3 i (partial3 j v) x)
      have hhe : (fun y => fderiv ℝ v y (basis3 j)) =ᶠ[𝓝 x]
          fun y => c • fderiv ℝ (nonZeroAxialR Lz (u t)) y (basis3 j) := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
        change partial3 j v y = c • partial3 j (nonZeroAxialR Lz (u t)) y
        rw [fluctuation_partial hL hu_open hu_per hy j, partial_complement hL hu_open hu_per hy j]; rfl
      have hd_eq : partial3 i (partial3 j v) x = c • partial3 i (partial3 j (nonZeroAxialR Lz (u t))) x := by
        unfold partial3
        rw [hhe.fderiv_eq]
        have hd : DifferentiableAt ℝ (fun y => fderiv ℝ (nonZeroAxialR Lz (u t)) y (basis3 j)) x :=
          ((partial3_smooth (hu_open.sub ((JointSmooth.mean (T := 1) (u := fun _ => u t)
            (hu_open.comp contDiffOn_snd fun q hq => hq.2) Lz).spatial (t := 1 / 2) (by norm_num))) j).differentiableOn
            (by simp)).differentiableAt (pipeOpen_isOpen.mem_nhds hx.1)
        rw [fderiv_fun_const_smul hd c]; rfl
      rw [hd_eq, Complex.coe_smul, ← realToComplexCLM_apply, ← realToComplexCLM.map_smul]; rfl
  have hH1 : InH1Pipe Lz vc := ⟨(hw1 0).1, fun i => ⟨_, hw1 i⟩⟩
  have hwd1 (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i vc x = realToComplex (partial3 i v x) :=
    weak_unique hL (hH1.weak i) (hw1 i)
  have hH2 : InH2Pipe Lz vc := ⟨hH1, fun j =>
    ⟨(hw2 0 j).1.ae_eq ((hwd1 j).mono fun _ h => h.symm), fun i =>
      ⟨_, weak_congr (hw2 i j) ((hwd1 j).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl)⟩⟩⟩
  have hlap : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz vc x = realToComplex (lap3R v x) := by
    have he2 (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
        weakDerivPipe Lz i (weakDerivPipe Lz i vc) x = realToComplex (partial3 i (partial3 i v) x) :=
      weak_unique hL ((hH2.2 i).weak i)
        (weak_congr (hw2 i i) ((hwd1 i).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
    filter_upwards [ae_all_iff.mpr he2, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hx'
    unfold weakLapPipe
    have hlv := lap_vector (fluctuation_diff μ t Lz hu_open)
      (fun i => (fluctuation_diff μ t Lz (partial3_smooth hu_open i)).congr
        (fun y hy => fluctuation_partial hL hu_open hu_per hy i)) hx'.1
    rw [hlv, ← realToComplexCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => hx i
  -- Solenoidal and mean-free
  have hsolC : IsSolenoidalPipeC Lz vc := fluctuation_solenoidal hL (hH10 t ht.1.le ht.2).2 c
  have hmeanC : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz vc x = 0 := by
    have h0 := axialMeanC_nonZeroAxialR hL (hH10 t ht.1.le ht.2).1.1.1
    have hmc : MemLp (fun x => realToComplex (nonZeroAxialR Lz (u t) x)) 2 (pipeMeasure Lz) :=
      realToComplexCLM.comp_memLp' (nonZeroAxialR_memLp hL (hH10 t ht.1.le ht.2).1.1.1)
    filter_upwards [h0, axial_mix hmc hmc (c : ℂ) 0] with x hx hm
    rw [hvc_eq]
    simpa only [zero_smul, add_zero, hx, smul_zero] using hm
  -- Zero wall trace `InH10Pipe Lz vc`
  have hH10C : InH10Pipe Lz vc := by
    refine ⟨hH1, fun ε hε => ?_⟩
    have hc_pos : 0 < c := Real.exp_pos _
    obtain ⟨φ, hφ_test, hφ_close⟩ := (hH10 t ht.1.le ht.2).1.2 (ε / c) (div_pos hε hc_pos)
    let ψR : Space3 → Space3 := fluctuation Lz μ t φ
    let ψC : Space3 → Space3C := fun x => realToComplex (ψR x)
    have hψR_test : IsSmoothPeriodicPipeTest Lz ψR := by
      obtain ⟨⟨hc', hp'⟩, r, hr, hw'⟩ := nonZeroAxialR_test_smooth hφ_test
      exact ⟨⟨(contDiff_const (c := c)).smul hc', fun x => by change c • _ = c • _; rw [hp' x]⟩,
        r, hr, fun x hx => by change c • _ = 0; rw [hw' x hx, smul_zero]⟩
    have hψC_test : IsSmoothPeriodicPipeTest Lz ψC := by
      obtain ⟨⟨hc', hp'⟩, r, hr, hw'⟩ := hψR_test
      exact ⟨⟨realToComplexCLM.contDiff.comp hc', fun x => congrArg realToComplex (hp' x)⟩,
        r, hr, fun x hx => by change realToComplex (ψR x) = 0; rw [hw' x hx]; exact realToComplexCLM.map_zero⟩
    refine ⟨ψC, hψC_test, ?_⟩
    let w : Space3 → Space3 := fun x => u t x - φ x
    have hw : InH1Pipe Lz w :=
      ⟨(hH10 t ht.1.le ht.2).1.1.1.sub (pipe_continuous_l2 hφ_test.1.1.continuous Lz),
       fun i => ⟨_, real_weak_sub (real_weak (hH10 t ht.1.le ht.2).1.1 i)
         (real_vector_classical hL hφ_test.1.1.continuous.continuousOn
           (hφ_test.1.1.differentiable (by simp)).differentiableOn
           (test_partial_continuous hφ_test.1.1 i).continuousOn (fun _ _ => rfl)
           (fun x _ => hφ_test.1.2 x))⟩⟩
    have hdiff_ae : ∀ᵐ x ∂pipeMeasure Lz, vc x - ψC x =
        realToComplex (c • nonZeroAxialR Lz w x) := by
      filter_upwards [nonZeroAxialR_sub_ae (hH10 t ht.1.le ht.2).1.1.1
        (pipe_continuous_l2 hφ_test.1.1.continuous Lz)] with x hx
      change realToComplex (c • nonZeroAxialR Lz (u t) x) - realToComplex (c • nonZeroAxialR Lz φ x) =
        realToComplex (c • nonZeroAxialR Lz w x)
      rw [hx, smul_sub, ← realToComplexCLM_apply, ← realToComplexCLM_apply, ← realToComplexCLM_apply,
        map_sub]
    have hH1_le : normH1Pipe Lz (fun x => vc x - ψC x) ≤ c * normH1Pipe Lz w := by
      rw [normH1_congr hdiff_ae]
      exact lifted_H1_le (μ := μ) (t := t) hL hw
    calc normH1Pipe Lz (fun x => vc x - ψC x) ≤ c * normH1Pipe Lz w := hH1_le
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hφ_close hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'
  -- Pressure `q`
  let qR : Space3 → ℝ := fun x => c * nonZeroAxialScalar Lz (P t) x
  let q : Space3 → ℂ := fun x => (qR x : ℂ)
  have hqR_cont : ContinuousOn qR closedPipe :=
    continuousOn_const.mul (hP_sm.continuousOn.sub (meanScalar_continuous Lz hP_sm.continuousOn))
  have hqR_diff : DifferentiableOn ℝ qR PipeOpen :=
    (contDiffOn_const.mul (hP_open.sub (meanScalar_smooth_open Lz hP_open))).differentiableOn (by simp)
  have hqR_per : IsAxialPeriodic Lz qR := fun x => by
    unfold qR nonZeroAxialScalar axialMeanScalar
    rw [hP_per x]
    simp [shiftZ, mkSpace3]
  have hq_weak (i : Fin 3) : HasWeakDerivPipe Lz i q
      (fun x => ((c * nonZeroAxialR Lz (grad3R (P t)) x i : ℝ) : ℂ)) := by
    let g_i : Space3 → ℝ := fun x => c * nonZeroAxialR Lz (fun y => WithLp.toLp 2 fun j =>
      fderivWithin ℝ (P t) closedPipe y (basis3 j)) x i
    have hg_cont : ContinuousOn g_i closedPipe := by
      have hgw : ContDiffOn ℝ ∞ (fun y => WithLp.toLp 2 fun j : Fin 3 =>
          fderivWithin ℝ (P t) closedPipe y (basis3 j)) closedPipe := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp_contDiffOn ?_
        exact contDiffOn_pi.mpr fun j => (hP_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
      exact continuousOn_const.mul ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
        (hgw.continuousOn.sub (mean_continuous Lz hgw.continuousOn)))
    have hg_eq (x : Space3) (hx : x ∈ PipeOpen) : g_i x = c * nonZeroAxialR Lz (grad3R (P t)) x i := by
      dsimp only [g_i]
      congr 1
      have hagree : ∀ y ∈ PipeOpen, (WithLp.toLp 2 fun j : Fin 3 =>
          fderivWithin ℝ (P t) closedPipe y (basis3 j)) = grad3R (P t) y := fun y hy => by
        ext j
        change fderivWithin ℝ (P t) closedPipe y (basis3 j) = partial3 j (P t) y
        unfold partial3
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hy) open_sub_closed)]
      exact congrArg (fun w : Space3 => w i) (complement_agree hagree hx)
    have hsc := scalar_classical hL hqR_cont hqR_diff hg_cont (i := i) (fun x hx => by
      rw [hg_eq x hx]
      have hd : DifferentiableAt ℝ (nonZeroAxialScalar Lz (P t)) x :=
        (hP_open.sub (meanScalar_smooth_open Lz hP_open)).differentiableOn (by simp) |>.differentiableAt (pipeOpen_isOpen.mem_nhds hx)
      unfold qR partial3
      rw [fderiv_const_mul hd c]
      simpa [partial3] using congrArg (c * ·) (nonZeroAxialScalar_partial hL hP_open hP_per hx i))
      (fun x _ => hqR_per x)
    refine weak_congr hsc (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
    rw [hg_eq x hx.1]
  have hqH1 : InH1Pipe Lz q := ⟨(hq_weak 0).1, fun i => ⟨_, hq_weak i⟩⟩
  have hqGrad : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz q x = realToComplex (fluctuation Lz μ t (grad3R (P t)) x) := by
    have he (i : Fin 3) := weak_unique hL (hqH1.weak i) (hq_weak i)
    filter_upwards [ae_all_iff.mpr he] with x hx
    ext i
    change weakDerivPipe Lz i q x = realToComplex (fluctuation Lz μ t (grad3R (P t)) x) i
    rw [hx i]
    fin_cases i <;> simp [realToComplex, mkSpace3C, fluctuation, PiLp.smul_apply, c]
  refine ⟨⟨hH2, hH10C, hsolC⟩, ⟨hsolC, hmeanC⟩, hwd1, hlap, q, hqH1, fun x => congrArg Complex.ofReal (hqR_per x), ?_⟩
  filter_upwards [hlap, hwd1 2, hqGrad, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hlp hdz hqg hx
  have heq := Driven.fluctuation_equation (μ := μ) hL hs ht hx.1
  dsimp only at heq
  have h1 := congrArg realToComplex heq
  rw [hlp, hdz, hqg]
  have hlift : mkSpace3C 0 0 (-2 * WfieldC vc x) = -((2 : ℝ) • realToComplexCLM (pipeLift x (v x))) := by
    ext j
    fin_cases j <;>
      simp [vc, realToComplexCLM, realToComplex, mkSpace3C, WfieldC, pipeLift, mkSpace3,
        Complex.real_smul]
    ring
  have hconv : fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x = nonZeroAxialR Lz (weightedConvection μ t (carrier t)) x := by
    unfold fluctuation weightedConvection nonZeroAxialR axialMeanR
    rw [smul_sub, smul_comm (Real.exp (μ * t)) Lz⁻¹, ← integral_smul]
  rw [hlift, ← hconv]
  simp only [← realToComplexCLM_apply, map_add, map_sub, map_smul] at h1 ⊢
  rw [Complex.coe_smul, Complex.coe_smul]
  -- Now pure linear algebra from h1
  change realToComplexCLM (deriv (fun s => fluctuation Lz μ s (u s) x) t) -
      ν • realToComplexCLM (lap3R v x) + poiseuilleV x • realToComplexCLM (partial3 2 v x) +
      -((2 : ℝ) • realToComplexCLM (pipeLift x (v x))) + realToComplexCLM (fluctuation Lz μ t (grad3R (P t)) x) =
    μ • realToComplexCLM (v x) - realToComplexCLM (fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x)
  have h1' : realToComplexCLM (deriv (fun s => fluctuation Lz μ s (u s) x) t) -
      ν • realToComplexCLM (lap3R v x) + poiseuilleV x • realToComplexCLM (partial3 2 v x) +
      realToComplexCLM (fluctuation Lz μ t (grad3R (P t)) x) =
      μ • realToComplexCLM (v x) + (2 : ℝ) • realToComplexCLM (pipeLift x (v x)) -
      realToComplexCLM (fluctuation Lz μ t (advect3R (carrier t) (carrier t)) x) := h1
  rw [← sub_eq_zero] at h1' ⊢
  rw [← h1']
  abel

end FluctuationRegularity

private lemma orbit_H1_continuous {Lz ν Tmax m : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hm : m < Tmax) : ContinuousOn (fun s => normH1Pipe Lz (u s)) (Icc (0 : ℝ) m) := by
  have hu (s : ℝ) (h : s ∈ Icc (0 : ℝ) m) := (hs.2.1 s h.1 (h.2.trans_lt hm)).1.1
  have hc (N : (Space3 → Space3) → ℝ)
      (hN : ∀ f g, InH1Pipe Lz f → InH1Pipe Lz g →
        |N f - N g| ≤ normH1Pipe Lz (fun x => f x - g x)) :
      ContinuousOn (fun s => N (u s)) (Icc (0 : ℝ) m) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨δ, hδ, hd⟩ := hs.2.2.2.1 t ht.1 (ht.2.trans_lt hm) ε hε
    refine ⟨δ, hδ, fun s hs' hst => ?_⟩
    rw [Real.dist_eq] at hst ⊢
    exact (hN _ _ (hu s hs') (hu t ht)).trans_lt (hd s hs'.1 (hs'.2.trans_lt hm) hst)
  have h0 := hc (normL2Pipe Lz) fun _ _ hf hg =>
    (normL2Pipe_sub_le hf.1 hg.1).trans (normL2Pipe_le_normH1Pipe _)
  have h1 := hc (normGradL2Pipe Lz) fun _ _ hf hg =>
    (normGradL2Pipe_sub_le hL hf hg).trans (normGradL2Pipe_le_normH1Pipe _)
  exact ((h0.pow 2).add (h1.pow 2)).sqrt

section LeftCurve

variable {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}

/-- Continuity on `[0, T]` of a curve representing `realToComplex ∘ fluctuation Lz μ s (u s)`. -/
private lemma orbit_left_cont (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) {V : ℝ → PipeVelocity Lz}
    (hV : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x)) :
    ContinuousOn V (Icc (0 : ℝ) T) := by
  obtain ⟨_, hH10, _, hcontH1, _, _, _, _⟩ := hs
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hM0 : 0 ≤ normL2Pipe Lz (u s₀) := ENNReal.toReal_nonneg
  have hE0 : 0 < Real.exp (μ * s₀) := Real.exp_pos _
  have hexp_cont : ContinuousAt (fun r => Real.exp (μ * r)) s₀ := by fun_prop
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hexp_cont
    (min (Real.exp (μ * s₀)) (ε / (2 * (normL2Pipe Lz (u s₀) + 1))))
    (lt_min hE0 (div_pos hε (by positivity)))
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := hcontH1 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)
    (ε / (4 * Real.exp (μ * s₀))) (div_pos hε (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs_in hdist => ?_⟩
  rw [Real.dist_eq] at hdist
  have hd1 := hδ₁_bd (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _))
  rw [Real.dist_eq] at hd1
  have hd2 := hδ₂_bd s hs_in.1 (hs_in.2.trans_lt hT.2) (lt_of_lt_of_le hdist (min_le_right _ _))
  have hexp_le : Real.exp (μ * s) ≤ 2 * Real.exp (μ * s₀) := by
    have h1 : |Real.exp (μ * s) - Real.exp (μ * s₀)| < Real.exp (μ * s₀) :=
      lt_of_lt_of_le hd1 (min_le_left _ _)
    linarith [(abs_lt.mp h1).2]
  have hdiff_ae : ∀ᵐ x ∂pipeMeasure Lz, (V s - V s₀) x =
      realToComplex ((Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x +
        Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x) := by
    filter_upwards [Lp.coeFn_sub (V s) (V s₀), hV s hs_in, hV s₀ hs₀,
      nonZeroAxialR_sub_ae (hH10 s hs_in.1 (hs_in.2.trans_lt hT.2)).1.1.1
        (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃]
    change realToComplex (Real.exp (μ * s) • nonZeroAxialR Lz (u s) x) -
      realToComplex (Real.exp (μ * s₀) • nonZeroAxialR Lz (u s₀) x) = _
    rw [← realToComplexCLM_apply, ← realToComplexCLM_apply, ← realToComplexCLM_apply, ← map_sub, h₄]
    congr 1
    rw [sub_smul, smul_sub]
    abel
  have hmem_a : MemLp (fun x => (Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x) 2 (pipeMeasure Lz) :=
    (nonZeroAxialR_memLp hL (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1).const_smul (Real.exp (μ * s) - Real.exp (μ * s₀))
  have hmem_b : MemLp (fun x => Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x) 2 (pipeMeasure Lz) :=
    (nonZeroAxialR_memLp hL ((hH10 s hs_in.1 (hs_in.2.trans_lt hT.2)).1.1.1.sub
      (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1)).const_smul (Real.exp (μ * s))
  have hmem_sum : MemLp (fun x => (Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x +
      Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x) 2 (pipeMeasure Lz) :=
    hmem_a.add hmem_b
  rw [dist_eq_norm, pipe_norm_ae hdiff_ae, real_to_complex_normL2 hmem_sum]
  have htri : normL2Pipe Lz (fun x => (Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x +
      Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x) ≤
      |Real.exp (μ * s) - Real.exp (μ * s₀)| * normL2Pipe Lz (nonZeroAxialR Lz (u s₀)) +
      Real.exp (μ * s) * normL2Pipe Lz (nonZeroAxialR Lz (fun y => u s y - u s₀ y)) := by
    have hlp := norm_add_le (hmem_a.toLp _) (hmem_b.toLp _)
    have hsum_ae : ∀ᵐ x ∂pipeMeasure Lz, (hmem_a.toLp _ + hmem_b.toLp _) x =
        (Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x +
        Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x := by
      filter_upwards [Lp.coeFn_add (hmem_a.toLp _) (hmem_b.toLp _), hmem_a.coeFn_toLp, hmem_b.coeFn_toLp]
        with x h₁ h₂ h₃
      rw [h₁, Pi.add_apply, h₂, h₃]
    rw [← pipe_norm_ae hsum_ae]
    refine hlp.trans (add_le_add ?_ ?_)
    · rw [pipe_norm_ae hmem_a.coeFn_toLp]
      unfold normL2Pipe normLpPipe
      change (eLpNorm ((Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀)) 2 (pipeMeasure Lz)).toReal ≤ _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    · rw [pipe_norm_ae hmem_b.coeFn_toLp]
      unfold normL2Pipe normLpPipe
      change (eLpNorm (Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y)) 2 (pipeMeasure Lz)).toReal ≤ _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have h1_lt : |Real.exp (μ * s) - Real.exp (μ * s₀)| * normL2Pipe Lz (nonZeroAxialR Lz (u s₀)) < ε / 2 := by
    have hle := nonZeroAxialR_normL2_le hL (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1
    have hlt : |Real.exp (μ * s) - Real.exp (μ * s₀)| < ε / (2 * (normL2Pipe Lz (u s₀) + 1)) :=
      lt_of_lt_of_le hd1 (min_le_right _ _)
    calc |Real.exp (μ * s) - Real.exp (μ * s₀)| * normL2Pipe Lz (nonZeroAxialR Lz (u s₀))
        ≤ |Real.exp (μ * s) - Real.exp (μ * s₀)| * normL2Pipe Lz (u s₀) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ ≤ |Real.exp (μ * s) - Real.exp (μ * s₀)| * (normL2Pipe Lz (u s₀) + 1) := by
          linarith [abs_nonneg (Real.exp (μ * s) - Real.exp (μ * s₀))]
      _ < (ε / (2 * (normL2Pipe Lz (u s₀) + 1))) * (normL2Pipe Lz (u s₀) + 1) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ε / 2 := by field_simp
  have h2_lt : Real.exp (μ * s) * normL2Pipe Lz (nonZeroAxialR Lz (fun y => u s y - u s₀ y)) < ε / 2 := by
    have hle := (nonZeroAxialR_normL2_le hL ((hH10 s hs_in.1 (hs_in.2.trans_lt hT.2)).1.1.1.sub
      (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1)).trans (real_value_le_H1 _ _)
    calc Real.exp (μ * s) * normL2Pipe Lz (nonZeroAxialR Lz (fun y => u s y - u s₀ y))
        ≤ (2 * Real.exp (μ * s₀)) * normH1Pipe Lz (fun y => u s y - u s₀ y) :=
          mul_le_mul hexp_le hle ENNReal.toReal_nonneg (by positivity)
      _ < (2 * Real.exp (μ * s₀)) * (ε / (4 * Real.exp (μ * s₀))) :=
          mul_lt_mul_of_pos_left hd2 (by positivity)
      _ = ε / 2 := by field_simp; ring
  linarith only [htri, h1_lt, h2_lt]

/-- Differentiability on `(0, T)` of a curve representing `realToComplex ∘ fluctuation Lz μ s (u s)`. -/
private lemma orbit_left_diff (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) {V : ℝ → PipeVelocity Lz}
    (hV : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x))
    {s : ℝ} (hs_in : s ∈ Ioo (0 : ℝ) T) :
    ∃ D : PipeVelocity Lz, HasDerivAt V D s ∧
      ∀ᵐ x ∂pipeMeasure Lz, D x = realToComplex (deriv (fun r => fluctuation Lz μ r (u r) x) s) := by
  have hjoint := hs.2.2.2.2.2.2.1.1
  let a := s / 2
  let b := (s + T) / 2
  have ha0 : 0 < a := half_pos hs_in.1
  have has : a < s := half_lt_self hs_in.1
  have hsb : s < b := by dsimp only [b]; linarith [hs_in.2]
  have hbT : b < T := by dsimp only [b]; linarith [hs_in.2]
  have hsub_ab : Icc a b ×ˢ closedPipe ⊆ Ioo 0 Tmax ×ˢ closedPipe :=
    Set.prod_mono (fun r hr => ⟨ha0.trans_le hr.1, hr.2.trans_lt (hbT.trans hT.2)⟩) Subset.rfl
  let wdt : ℝ × Space3 → Space3 := fun p =>
    μ • (Real.exp (μ * p.1) • (u p.1 p.2 - axialMeanR Lz (u p.1) p.2)) +
    Real.exp (μ * p.1) • (wallTimeDeriv Tmax u p.1 p.2 -
      axialMeanR Lz (wallTimeDeriv Tmax u p.1) p.2)
  have hwdt_cont : ContinuousOn wdt (Icc a b ×ˢ closedPipe) := by
    have hu_c : ContinuousOn (fun p : ℝ × Space3 => u p.1 p.2) (Icc a b ×ˢ closedPipe) :=
      hjoint.continuousOn.mono hsub_ab
    have hud_c : ContinuousOn (fun p : ℝ × Space3 => wallTimeDeriv Tmax u p.1 p.2) (Icc a b ×ˢ closedPipe) :=
      (wallTimeDeriv_continuous hjoint).mono hsub_ab
    have hm1 := joint_mean_continuous Lz hu_c
    have hm2 := joint_mean_continuous Lz hud_c
    have hexp : ContinuousOn (fun p : ℝ × Space3 => Real.exp (μ * p.1)) (Icc a b ×ˢ closedPipe) :=
      (by fun_prop : Continuous fun p : ℝ × Space3 => Real.exp (μ * p.1)).continuousOn
    exact ((continuousOn_const (c := μ)).smul (hexp.smul (hu_c.sub hm1))).add (hexp.smul (hud_c.sub hm2))
  have hwdt_eq : ∀ r ∈ Icc a b, ∀ x ∈ PipeOpen,
      wdt (r, x) = deriv (fun τ => fluctuation Lz μ τ (u τ) x) r := fun r hr x hx => by
    have hr' : r ∈ Ioo (0 : ℝ) Tmax := ⟨ha0.trans_le hr.1, hr.2.trans_lt (hbT.trans hT.2)⟩
    have hj_open : JointSmooth Tmax u := hjoint.mono (Set.prod_mono Subset.rfl open_sub_closed)
    rw [fluctuation_time hj_open hr' hx]
    unfold wdt fluctuation nonZeroAxialR
    congr 1; congr 1
    rw [wallTimeDeriv_eq_deriv hjoint hr' hx]
    congr 1; unfold axialMeanR; congr 1
    apply integral_congr_ae; filter_upwards with z
    exact wallTimeDeriv_eq_deriv hjoint hr' (show mkSpace3 (x 0) (x 1) z ∈ PipeOpen from hx)
  have hD_mem : MemLp (fun x => realToComplex (wdt (s, x))) 2 (pipeMeasure Lz) := by
    have hc : ContinuousOn (fun x => wdt (s, x)) closedPipe :=
      hwdt_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨⟨has.le, hsb.le⟩, hx⟩)
    exact realToComplexCLM.comp_memLp' (continuousOn_closedPipe_memLp hc)
  let D : PipeVelocity Lz := hD_mem.toLp _
  have hD_ae : ∀ᵐ x ∂pipeMeasure Lz, D x = realToComplex (deriv (fun r => fluctuation Lz μ r (u r) x) s) := by
    filter_upwards [hD_mem.coeFn_toLp, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x h₁ hx
    rw [h₁, hwdt_eq s ⟨has.le, hsb.le⟩ x hx.1]
  refine ⟨D, ?_, hD_ae⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  set vol := (pipeMeasure Lz univ).toReal
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  set η := ε / (2 * Real.sqrt (vol + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hK_comp : IsCompact (Icc a b ×ˢ compactPipe Lz) := isCompact_Icc.prod (compactPipe_isCompact Lz)
  have huc : UniformContinuousOn wdt (Icc a b ×ˢ compactPipe Lz) :=
    hK_comp.uniformContinuousOn_of_continuous (hwdt_cont.mono (Set.prod_mono Subset.rfl fun _ h => h.1))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, huc_bd⟩ := huc η hη_pos
  set δ := min δ₀ (min (s - a) (b - s))
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min (sub_pos.mpr has) (sub_pos.mpr hsb))
  refine ⟨δ, hδ_pos, fun h hh hh_dist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_dist
  have hsh_ab : s + h ∈ Icc a b := by
    have h1 := (abs_lt.mp (lt_of_lt_of_le hh_dist (min_le_right _ _))).1
    have h2 := (abs_lt.mp (lt_of_lt_of_le hh_dist (min_le_right _ _))).2
    exact ⟨by linarith [min_le_left (s - a) (b - s)], by linarith [min_le_right (s - a) (b - s)]⟩
  have hsh_0T : s + h ∈ Icc (0 : ℝ) T := ⟨ha0.le.trans hsh_ab.1, hsh_ab.2.trans hbT.le⟩
  have hs_0T : s ∈ Icc (0 : ℝ) T := ⟨hs_in.1.le, hs_in.2.le⟩
  have hpt : ∀ x ∈ PipeFund Lz,
      ‖h⁻¹ • (fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - wdt (s, x)‖ ≤ η := by
    intro x hx
    have hxK : x ∈ compactPipe Lz := pipeFund_subset_compactPipe Lz hx
    have hsub_seg : uIcc s (s + h) ⊆ Icc a b :=
      Set.uIcc_subset_Icc ⟨has.le, hsb.le⟩ hsh_ab
    have hderiv_seg : ∀ r ∈ uIcc s (s + h),
        HasDerivAt (fun τ => fluctuation Lz μ τ (u τ) x - τ • wdt (s, x)) (wdt (r, x) - wdt (s, x)) r := by
      intro r hr
      have hr_ab : r ∈ Icc a b := hsub_seg hr
      have hr' : r ∈ Ioo (0 : ℝ) Tmax := ⟨ha0.trans_le hr_ab.1, hr_ab.2.trans_lt (hbT.trans hT.2)⟩
      have hj_open : JointSmooth Tmax u := hjoint.mono (Set.prod_mono Subset.rfl open_sub_closed)
      have hfl_sm : JointSmooth Tmax (fun τ => fluctuation Lz μ τ (u τ)) :=
        (hj_open.sub (hj_open.mean Lz)).exp_weight μ
      have hc_r : ContDiffOn ℝ ∞ (fun τ => fluctuation Lz μ τ (u τ) x) (Ioo 0 Tmax) :=
        hfl_sm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun τ hτ => ⟨hτ, hx.1⟩)
      have hda : DifferentiableAt ℝ (fun τ => fluctuation Lz μ τ (u τ) x) r :=
        (hc_r.contDiffAt (isOpen_Ioo.mem_nhds hr')).differentiableAt (by simp)
      have h1 : HasDerivAt (fun τ => fluctuation Lz μ τ (u τ) x) (wdt (r, x)) r := by
        rw [hwdt_eq r hr_ab x hx.1]; exact hda.hasDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => τ • wdt (s, x)) (wdt (s, x)) r := by
        simpa using (hasDerivAt_id' r).smul_const (wdt (s, x))
      exact h1.sub h2
    have hbound_seg : ∀ r ∈ uIcc s (s + h), ‖wdt (r, x) - wdt (s, x)‖ ≤ η := by
      intro r hr
      have hr_ab : r ∈ Icc a b := hsub_seg hr
      have hdist_rs : dist (r, x) (s, x) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have habs : |r - s| ≤ |h| := by
          rcases le_total s (s + h) with hle | hle
          · rw [uIcc_of_le hle] at hr
            rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (by linarith)]; linarith [hr.2]
          · rw [uIcc_of_ge hle] at hr
            rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (by linarith)]; linarith [hr.1]
        exact habs.trans_lt (lt_of_lt_of_le hh_dist (min_le_left _ _))
      have huc' := huc_bd (r, x) ⟨hr_ab, hxK⟩ (s, x) ⟨⟨has.le, hsb.le⟩, hxK⟩ hdist_rs
      rw [dist_eq_norm] at huc'
      exact huc'.le
    have hint_seg : IntervalIntegrable (fun r => wdt (r, x) - wdt (s, x)) volume s (s + h) := by
      have hc1 : ContinuousOn (fun r : ℝ => wdt (r, x)) (uIcc s (s + h)) :=
        hwdt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr => ⟨hsub_seg hr, hxK.1⟩)
      exact (hc1.sub continuousOn_const).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_seg hint_seg
    have hnorm_sub : ‖(fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - h • wdt (s, x)‖ ≤
        η * |h| := by
      have hrew : (fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - h • wdt (s, x) =
          (fluctuation Lz μ (s + h) (u (s + h)) x - (s + h) • wdt (s, x)) -
          (fluctuation Lz μ s (u s) x - s • wdt (s, x)) := by rw [add_smul]; abel
      rw [hrew, ← hftc]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + h) (C := η)
        (fun r hr => hbound_seg r (uIoc_subset_uIcc hr))
      simpa only [add_sub_cancel_left] using h1
    have hrew2 : h⁻¹ • (fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - wdt (s, x) =
        h⁻¹ • ((fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - h • wdt (s, x)) := by
      symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul]
    rw [hrew2, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |h|⁻¹ * ‖(fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - h • wdt (s, x)‖
        ≤ |h|⁻¹ * (η * |h|) := mul_le_mul_of_nonneg_left hnorm_sub (inv_nonneg.mpr (abs_nonneg _))
      _ = η := by field_simp [abs_ne_zero.mpr hh]
  have hdiff_slope : ∀ᵐ x ∂pipeMeasure Lz, (h⁻¹ • (V (s + h) - V s) - D) x =
      realToComplex (h⁻¹ • (fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - wdt (s, x)) := by
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (V (s + h) - V s)) D, Lp.coeFn_smul h⁻¹ (V (s + h) - V s),
      Lp.coeFn_sub (V (s + h)) (V s), hV (s + h) hsh_0T, hV s hs_0T, hD_mem.coeFn_toLp]
      with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, h₅, h₆]
    simp only [← realToComplexCLM_apply, map_sub, map_smul]
  rw [dist_eq_norm]
  have hsq : ‖h⁻¹ • (V (s + h) - V s) - D‖ ^ 2 ≤ η ^ 2 * vol := by
    rw [pipe_signal_sq]
    have hint_lhs : Integrable (fun x => ‖(h⁻¹ • (V (s + h) - V s) - D) x‖ ^ 2) (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have hmono := integral_mono_ae hint_lhs (integrable_const (η ^ 2)) (by
      filter_upwards [hdiff_slope, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hx'
      rw [hx, realToComplex_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpt x hx') 2)
    rw [integral_const, smul_eq_mul] at hmono
    simpa only [Measure.real, mul_comm] using hmono
  have hlt : ‖h⁻¹ • (V (s + h) - V s) - D‖ ≤ η * Real.sqrt (vol + 1) := by
    have hsq' : ‖h⁻¹ • (V (s + h) - V s) - D‖ ^ 2 ≤ (η * Real.sqrt (vol + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [sq_nonneg η, hsq]
    exact (Real.le_sqrt_of_sq_le hsq').trans_eq (Real.sqrt_sq (by positivity))
  calc ‖h⁻¹ • (V (s + h) - V s) - D‖ ≤ η * Real.sqrt (vol + 1) := hlt
    _ = ε / 2 := by dsimp only [η]; field_simp
    _ < ε := half_lt_self hε

/-- Gradient bound at positive times for the lifted fluctuation curve. -/
private lemma orbit_left_grad (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) {V : ℝ → PipeVelocity Lz}
    (hV : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x))
    {s : ℝ} (hs_in : s ∈ Ioo (0 : ℝ) T) :
    normGradL2Pipe Lz (V s) ≤ Real.exp (μ * s) * normH1Pipe Lz (u s) := by
  refine (normGradL2Pipe_le_normH1Pipe _).trans ?_
  rw [normH1_congr (hV s ⟨hs_in.1.le, hs_in.2.le⟩)]
  exact lifted_H1_le hL (hs.2.1 s hs_in.1.le (hs_in.2.trans hT.2)).1.1

/-- Lift the weighted fluctuation on `[0, T]` to a continuous `L²`-valued curve
differentiable on `(0, T)`. -/
private lemma orbit_left_curve (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    ∃ V : ℝ → PipeVelocity Lz,
      (∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x)) ∧
      ContinuousOn V (Icc (0 : ℝ) T) ∧
      ‖V 0‖ ≤ normL2Pipe Lz u₀ ∧
      (∀ s ∈ Ioo (0 : ℝ) T, ∃ D : PipeVelocity Lz, HasDerivAt V D s ∧
        ∀ᵐ x ∂pipeMeasure Lz, D x = realToComplex (deriv (fun r => fluctuation Lz μ r (u r) x) s)) ∧
      (∀ s ∈ Ioo (0 : ℝ) T, normGradL2Pipe Lz (V s) ≤ Real.exp (μ * s) * normH1Pipe Lz (u s)) := by
  have hmem (s : ℝ) (h : s ∈ Icc (0 : ℝ) T) :
      MemLp (fun x => realToComplex (fluctuation Lz μ s (u s) x)) 2 (pipeMeasure Lz) :=
    realToComplexCLM.comp_memLp'
      ((nonZeroAxialR_memLp hL (hs.2.1 s h.1 (h.2.trans_lt hT.2)).1.1.1).const_smul (Real.exp (μ * s)))
  let V : ℝ → PipeVelocity Lz := fun s => if h : s ∈ Icc (0 : ℝ) T then (hmem s h).toLp _ else 0
  have hV (s : ℝ) (h : s ∈ Icc (0 : ℝ) T) :
      ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x) := by
    unfold V; rw [dite_eq_left h]; exact (hmem s h).coeFn_toLp
  have hV0 : ‖V 0‖ ≤ normL2Pipe Lz u₀ := by
    have hm0 : MemLp (fluctuation Lz μ 0 (u 0)) 2 (pipeMeasure Lz) :=
      (nonZeroAxialR_memLp hL (hs.2.1 0 le_rfl (hT.1.trans hT.2)).1.1.1).const_smul (Real.exp (μ * 0))
    rw [pipe_norm_ae (hV 0 ⟨le_rfl, hT.1.le⟩), real_to_complex_normL2 hm0]
    have h0 : fluctuation Lz μ 0 (u 0) = nonZeroAxialR Lz (u 0) := by
      funext x; simp [fluctuation]
    rw [h0]
    exact (nonZeroAxialR_normL2_le hL (hs.2.1 0 le_rfl (hT.1.trans hT.2)).1.1.1).trans_eq
      (norm_congr hs.2.2.1)
  exact ⟨V, hV, orbit_left_cont hL hs hT hV, hV0,
    fun s hs_in => orbit_left_diff hs hT hV hs_in,
    fun s hs_in => orbit_left_grad hL hs hT hV hs_in⟩

end LeftCurve

section GluedOrbit

variable {Lz ν μ T Tmax M N : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}

/-- Energy derivative integrability on `(0, min 1 T]` for the left part of the glued orbit. -/
private lemma left_energy_integrable {V₀ : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)}
    (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 < μ) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) (hV₀_cont : ContinuousOn V₀ (Ici 0))
    (hV₀_diff : ∀ s, 0 < s → s ≠ T → DifferentiableAt ℝ V₀ s)
    (hV₀_grad : ∀ s ∈ Ioo (0 : ℝ) T, normGradL2Pipe Lz (V₀ s) ≤ Real.exp (μ * s) * normH1Pipe Lz (u s))
    (hPDE_ae : ∀ᵐ s : ℝ, 0 < s → V₀ s = U s ∧ InDomainLnu Lz (U s) ∧
      ∃ q, InH1Pipe Lz q ∧ ∀ᵐ x ∂pipeMeasure Lz,
        deriv V₀ s x - (ν : ℂ) • weakLapPipe Lz (U s) x +
          (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
          weakGradPipeC Lz q x = μ • U s x + H s x) :
    IntegrableOn (fun s => 2 * inner ℝ (V₀ s) (deriv V₀ s)) (Ioc (0 : ℝ) (min 1 T)) := by
  let m := min 1 T
  have hmT : m ≤ T := min_le_right _ _
  have hH1_cont : ContinuousOn (fun s => normH1Pipe Lz (u s)) (Icc 0 m) :=
    orbit_H1_continuous hL hs (hmT.trans_lt hT.2)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hH1_cont
  obtain ⟨M_V, hM_V⟩ := isCompact_Icc.bddAbove_image
    (hV₀_cont.mono (Icc_subset_Ici_self : Icc 0 m ⊆ Ici 0)).norm
  set M₁' := max M₁ 0
  set M_V' := max M_V 0
  set C_bd := 2 * ν * (Real.exp (μ * m) * M₁') ^ 2 + (4 + 2 * μ) * M_V' ^ 2
  have hdom_int : IntegrableOn (fun s => C_bd + 2 * M_V' * ‖H s‖) (Ioc 0 m) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) m)) := ⟨by simp⟩
    have hH_int : IntegrableOn (fun s => ‖H s‖) (Ioc 0 m) :=
      ((Lp.memLp H).norm.mono_measure Measure.restrict_le_self).integrable (by norm_num)
    exact (integrableOn_const (by simp)).add (hH_int.const_mul (2 * M_V'))
  have hmeas_der : AEStronglyMeasurable (fun s => 2 * inner ℝ (V₀ s) (deriv V₀ s))
      (volume.restrict (Ioc 0 m)) := by
    have hV_m : AEStronglyMeasurable V₀ (volume.restrict (Ioc 0 m)) :=
      (hV₀_cont.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
    have hD_m : AEStronglyMeasurable (deriv V₀) (volume.restrict (Ioc 0 m)) := by
      have hseq (n : ℕ) : AEStronglyMeasurable
          (fun s => ((n : ℝ) + 1) • (V₀ (s + ((n : ℝ) + 1)⁻¹) - V₀ s)) (volume.restrict (Ioc 0 m)) := by
        have hshift_c : ContinuousOn (fun s => V₀ (s + ((n : ℝ) + 1)⁻¹)) (Icc 0 m) :=
          hV₀_cont.comp (continuous_id.add continuous_const).continuousOn
            (fun s hs_in => show 0 ≤ s + ((n : ℝ) + 1)⁻¹ from add_nonneg hs_in.1 (by positivity))
        have h1 := ((hshift_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).sub hV_m
        exact h1.const_smul ((n : ℝ) + 1)
      refine aestronglyMeasurable_of_tendsto_ae atTop hseq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume m)] with s hs_in hne_m
      have hs_oo : s ∈ Ioo 0 T := ⟨hs_in.1, (lt_of_le_of_ne hs_in.2 hne_m).trans_le hmT⟩
      have hd := (hV₀_diff s hs_oo.1 hs_oo.2.ne).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      have hinv_t : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n => inv_ne_zero (by positivity))
      simpa only [Function.comp_def, slope_def_module, vsub_eq_sub, inv_inv] using hd.comp hinv_t
    exact (hV_m.inner hD_m).const_mul 2
  refine hdom_int.mono' hmeas_der ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hPDE_ae,
    ae_restrict_of_ae (Measure.ae_ne volume m)] with s hs_in hpe hne_m
  have hs_oo : s ∈ Ioo 0 m := ⟨hs_in.1, lt_of_le_of_ne hs_in.2 hne_m⟩
  have hs_0T : s ∈ Ioo 0 T := ⟨hs_oo.1, hs_oo.2.trans_le hmT⟩
  obtain ⟨hVU, hdomU, q, hqH1, hqEq⟩ := hpe hs_0T.1
  rw [← hVU] at hdomU hqEq
  obtain ⟨hR_m, hZ_m, hW_m⟩ := cylindrical_mem (Lp.memLp (V₀ s))
  let r_s := hR_m.toLp _; let z_s := hZ_m.toLp _; let w_s := hW_m.toLp _
  have hr_s : ‖w_s‖ ≤ ‖V₀ s‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hW_m.coeFn_toLp, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hx'
    rw [hx, radial_moment_identity, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ rad3 x from Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hx'.1.le)).trans (radial_le _ x)
  have hz_s : ‖z_s‖ ≤ ‖V₀ s‖ := Lp.norm_le_norm_of_ae_le
    (hZ_m.coeFn_toLp.mono fun x hx => by rw [hx]; exact axial_le _ x)
  have hstep : ∀ᵐ x ∂pipeMeasure Lz, inner ℝ (V₀ s x) (deriv V₀ s x) =
      ν * inner ℝ (V₀ s x) (weakLapPipe Lz (V₀ s) x) -
      inner ℝ (V₀ s x) ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (V₀ s) x) +
      2 * inner ℝ (w_s x) (z_s x) - inner ℝ (V₀ s x) (weakGradPipeC Lz q x) +
      μ * inner ℝ (V₀ s x) (V₀ s x) + inner ℝ (V₀ s x) (H s x) := by
    filter_upwards [hqEq, hW_m.coeFn_toLp, hZ_m.coeFn_toLp] with x hx hwx hzx
    have h := congrArg (fun y => inner ℝ (V₀ s x) y) hx
    rw [show (ν : ℂ) • weakLapPipe Lz (V₀ s) x = ν • weakLapPipe Lz (V₀ s) x by rw [Complex.coe_smul]] at h
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, lift_work] at h
    rw [hwx, hzx]; linarith only [h]
  obtain ⟨⟨hLap, h₁⟩, ⟨hAdv, h₂⟩, hgrad⟩ := weak_green hL (V₀ s) hdomU
  obtain ⟨hPress, h₃⟩ := hgrad q hqH1
  have hI := L2.integrable_inner (𝕜 := ℝ) w_s z_s
  have hJ := (hLap.const_mul ν).sub hAdv
  have hQ := (hJ.add (hI.const_mul 2)).sub hPress
  have hM := (L2.integrable_inner (𝕜 := ℝ) (V₀ s) (V₀ s)).const_mul μ
  have hi : inner ℝ (V₀ s) (deriv V₀ s) = _ :=
    (L2.inner_def (𝕜 := ℝ) (V₀ s) (deriv V₀ s)).trans (integral_congr_ae hstep)
  erw [integral_add (hQ.add hM) (L2.integrable_inner (𝕜 := ℝ) (V₀ s) (H s)), integral_add hQ hM,
    integral_sub (hJ.add (hI.const_mul 2)) hPress, integral_add hJ (hI.const_mul 2),
    integral_sub (hLap.const_mul ν) hAdv, integral_const_mul, integral_const_mul, integral_const_mul,
    h₁, h₂, h₃, ← L2.inner_def, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq] at hi
  have hVs_le : ‖V₀ s‖ ≤ M_V' := (hM_V (mem_image_of_mem _ ⟨hs_oo.1.le, hs_oo.2.le⟩)).trans (le_max_left _ _)
  have hus_le : normH1Pipe Lz (u s) ≤ M₁' :=
    (hM₁ (mem_image_of_mem _ ⟨hs_oo.1.le, hs_oo.2.le⟩)).trans (le_max_left _ _)
  have hg_le : normGradL2Pipe Lz (V₀ s) ≤ Real.exp (μ * m) * M₁' :=
    (hV₀_grad s hs_0T).trans (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs_oo.2, hμ]))
      hus_le (normH1Pipe_nonneg _ _) (Real.exp_pos _).le)
  have h1_abs : |inner ℝ w_s z_s| ≤ M_V' ^ 2 :=
    (abs_real_inner_le_norm w_s z_s).trans
      ((mul_le_mul (hr_s.trans hVs_le) (hz_s.trans hVs_le) (norm_nonneg _) (le_max_right _ _)).trans_eq (sq _).symm)
  have h2_abs : |inner ℝ (V₀ s) (H s)| ≤ M_V' * ‖H s‖ :=
    (abs_real_inner_le_norm (V₀ s) (H s)).trans (mul_le_mul_of_nonneg_right hVs_le (norm_nonneg _))
  have h3_sq : normGradL2Pipe Lz (V₀ s) ^ 2 ≤ (Real.exp (μ * m) * M₁') ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_le 2
  have h4_sq : ‖V₀ s‖ ^ 2 ≤ M_V' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hVs_le 2
  rw [Real.norm_eq_abs, hi]
  have habs : |2 * (ν * -(normGradL2Pipe Lz (V₀ s) ^ 2) - 0 + 2 * inner ℝ w_s z_s - 0 +
      μ * ‖V₀ s‖ ^ 2 + inner ℝ (V₀ s) (H s))| ≤
      2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2 + 4 * |inner ℝ w_s z_s| + 2 * μ * ‖V₀ s‖ ^ 2 +
      2 * |inner ℝ (V₀ s) (H s)| := by
    have hrew : 2 * (ν * -(normGradL2Pipe Lz (V₀ s) ^ 2) - 0 + 2 * inner ℝ w_s z_s - 0 +
        μ * ‖V₀ s‖ ^ 2 + inner ℝ (V₀ s) (H s)) =
        -(2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2) + 4 * inner ℝ w_s z_s + 2 * μ * ‖V₀ s‖ ^ 2 +
        2 * inner ℝ (V₀ s) (H s) := by ring
    rw [hrew]
    have ha1 := abs_add_le (-(2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2) + 4 * inner ℝ w_s z_s + 2 * μ * ‖V₀ s‖ ^ 2)
      (2 * inner ℝ (V₀ s) (H s))
    have ha2 := abs_add_le (-(2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2) + 4 * inner ℝ w_s z_s) (2 * μ * ‖V₀ s‖ ^ 2)
    have ha3 := abs_add_le (-(2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2)) (4 * inner ℝ w_s z_s)
    have hnn1 : 0 ≤ 2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2 := mul_nonneg (mul_nonneg zero_le_two hν.le) (sq_nonneg _)
    have hnn2 : 0 ≤ 2 * μ * ‖V₀ s‖ ^ 2 := mul_nonneg (mul_nonneg zero_le_two hμ.le) (sq_nonneg _)
    rw [abs_neg, abs_of_nonneg hnn1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at ha3
    rw [abs_of_nonneg hnn2] at ha2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha1
    linarith only [ha1, ha2, ha3]
  dsimp only [C_bd]
  linarith [habs, mul_le_mul_of_nonneg_left h3_sq (by positivity : 0 ≤ 2 * ν),
    mul_le_mul_of_nonneg_left h1_abs (by norm_num : (0 : ℝ) ≤ 4),
    mul_le_mul_of_nonneg_left h4_sq (by positivity : 0 ≤ 2 * μ),
    mul_le_mul_of_nonneg_left h2_abs (by norm_num : (0 : ℝ) ≤ 2)]

set_option maxHeartbeats 600000 in
/-- Construct the full `ForcedOrbit` and `ForcedFields` by gluing the weighted physical
fluctuation on `[0, T]` with the exponentially weighted homogeneous linear orbit on `[T, ∞)`. -/
theorem build_forced_orbit {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    (hs : DrivenOn carrier Lz ν u₀ Tmax u P) (hcar : CarrierSmooth Tmax carrier)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (F : TimeL2 (Lp Space3 2 (pipeMeasure Lz)))
    (hF : ∀ᵐ s : ℝ, if s ∈ Ioo (0 : ℝ) T then
        ∀ᵐ x ∂pipeMeasure Lz, F s x = nonZeroAxialR Lz (weightedConvection μ s (carrier s)) x
      else F s = 0) :
    ∃ (V₀ : ℝ → PipeVelocity Lz) (U H : TimeL2 (PipeVelocity Lz)),
      (∀ᵐ x ∂pipeMeasure Lz, V₀ 0 x = realToComplex (nonZeroAxialR Lz (u 0) x)) ∧
      ‖V₀ 0‖ ≤ normL2Pipe Lz u₀ ∧
      ForcedFields Lz μ T u F U H ∧ ForcedOrbit Lz ν μ T V₀ U H := by
  obtain ⟨V_left, hVl_ae, hVl_cont, hVl_0, hVl_diff, hVl_grad⟩ :=
    orbit_left_curve (μ := μ) hL hs hT
  let negRTC : Lp Space3 2 (pipeMeasure Lz) →L[ℝ] PipeVelocity Lz :=
    (-realToComplexCLM).compLpL 2 (pipeMeasure Lz)
  let H : TimeL2 (PipeVelocity Lz) := negRTC.compLp F
  have hH_ae : ∀ᵐ s : ℝ, ∀ᵐ x ∂pipeMeasure Lz, H s x = -realToComplex (F s x) := by
    filter_upwards [negRTC.coeFn_compLp F] with s hs_eq
    rw [hs_eq]
    filter_upwards [(-realToComplexCLM).coeFn_compLp (F s)] with x hx
    exact hx
  have hH_zero : ∀ᵐ s : ℝ, s ∉ Ioo (0 : ℝ) T → H s = 0 := by
    filter_upwards [negRTC.coeFn_compLp F, hF] with s h1 h2 hs_not
    rw [ite_eq_right hs_not] at h2
    rw [h1, h2, map_zero]
  have hpos_T := positive_slice (μ := μ) hL hs hT
  have hVT_inH : InHPipeC Lz (V_left T) := by
    rw [← state_iff hL (ae_of_all _ fun _ => rfl)]
    exact (state_iff hL (hVl_ae T ⟨hT.1.le, le_rfl⟩)).mpr hpos_T.2.1
  obtain ⟨w, hwg⟩ := HL.orbit_exists ν hν (V_left T) hVT_inH
  obtain ⟨W_orb, hW_ae, hW_cont⟩ := lift_orbit hwg
  have hW0 : W_orb 0 = V_left T := by
    apply Lp.ext
    filter_upwards [hW_ae 0 le_rfl, hwg.2.1] with x h1 h2 using h1.trans h2
  let V₀ : ℝ → PipeVelocity Lz := fun s =>
    if s ≤ T then V_left s else Real.exp (μ * (s - T)) • W_orb (s - T)
  have hV₀_left : ∀ s ≤ T, V₀ s = V_left s := fun s h => ite_eq_left h
  have hV₀_right : ∀ s ≥ T, V₀ s = Real.exp (μ * (s - T)) • W_orb (s - T) := fun s h => by
    unfold V₀
    split_ifs with hle
    · have heq : s = T := le_antisymm hle h
      rw [heq, sub_self, mul_zero, Real.exp_zero, one_smul, hW0]
    · rfl
  have hV₀_cont : ContinuousOn V₀ (Ici 0) := by
    have h1 : ContinuousOn V₀ (Icc 0 T) := hVl_cont.congr fun s hs_in => hV₀_left s hs_in.2
    have h2 : ContinuousOn V₀ (Ici T) := by
      have hcr : ContinuousOn (fun s => Real.exp (μ * (s - T)) • W_orb (s - T)) (Ici T) :=
        (by fun_prop : Continuous fun s => Real.exp (μ * (s - T))).continuousOn.smul
          (hW_cont.comp (continuous_id.sub continuous_const).continuousOn
            (fun s hs_in => sub_nonneg.mpr hs_in))
      exact hcr.congr fun s hs_in => hV₀_right s hs_in
    have hunion : Ici (0 : ℝ) = Icc 0 T ∪ Ici T := by
      ext s; simp only [mem_Ici, mem_union, mem_Icc]
      constructor
      · intro hs0; rcases le_total s T with h | h; exact Or.inl ⟨hs0, h⟩; exact Or.inr h
      · rintro (⟨hs0, _⟩ | h); exact hs0; exact hT.1.le.trans h
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  have hV₀_diff : ∀ s, 0 < s → s ≠ T → DifferentiableAt ℝ V₀ s := by
    intro s hs0 hsT
    rcases lt_or_gt_of_ne hsT with hlt | hgt
    · obtain ⟨D, hD, _⟩ := hVl_diff s ⟨hs0, hlt⟩
      refine (hD.congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [Iio_mem_nhds hlt] with r hr using hV₀_left r hr.le
    · obtain ⟨D, hD, _⟩ := strong_resolvent_pair hwg hW_ae 0 (s - T) (sub_pos.mpr hgt)
      have h1 : HasDerivAt (fun r => Real.exp (μ * (r - T))) (Real.exp (μ * (s - T)) * μ) s := by
        simpa only [mul_one] using (((hasDerivAt_id' s).sub_const T).const_mul μ).exp
      have h2 : HasDerivAt (fun r => W_orb (r - T)) D s := by
        simpa only [Function.comp_def, one_smul] using hD.scomp s ((hasDerivAt_id' s).sub_const T)
      refine ((h1.smul h2).congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [Ioi_mem_nhds hgt] with r hr using hV₀_right r hr.le
  -- Faster decay makes U ∈ TimeL2
  obtain ⟨C_dec, hC_dec⟩ := faster_rate HL hν hres2 hμ hμ1 (V_left T) w hVT_inH hwg
  set δ_rate := rateStep M
  have hδ_pos : 0 < δ_rate := rateStep_pos M
  let U_raw : ℝ → PipeVelocity Lz := fun s => if 0 < s then V₀ s else 0
  have hU_mem : MemLp U_raw 2 volume := by
    have hmeas : AEStronglyMeasurable U_raw volume := by
      have h1 : AEStronglyMeasurable (Set.Ioi (0 : ℝ) |>.indicator V₀) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
          ((hV₀_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      exact h1.congr (ae_of_all _ fun s => by simp [U_raw, Set.indicator])
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have h0 : IntegrableOn (fun s => ‖U_raw s‖ ^ 2) (Iic 0) :=
      (integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
        (fun s hs => by simp [U_raw, not_lt.mpr hs]) measurableSet_Iic
    have h1 : IntegrableOn (fun s => ‖U_raw s‖ ^ 2) (Ioc 0 T) := by
      have hc : ContinuousOn (fun s => ‖V₀ s‖ ^ 2) (Icc 0 T) :=
        (hV₀_cont.mono Icc_subset_Ici_self).norm.pow 2
      exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun s hs => by simp [U_raw, hs.1]) measurableSet_Ioc
    have h2 : IntegrableOn (fun s => ‖U_raw s‖ ^ 2) (Ioi T) := by
      have hshift : IntegrableOn (fun s => C_dec ^ 2 * Real.exp (-(2 * δ_rate * (s - T)))) (Ioi T) := by
        have hi : IntegrableOn (fun s => (C_dec ^ 2 * Real.exp (2 * δ_rate * T)) * Real.exp ((-(2 * δ_rate)) * s)) (Ioi T) :=
          (integrableOn_exp_mul_Ioi (a := -(2 * δ_rate)) (by linarith) T).const_mul _
        refine hi.congr_fun (fun s _ => ?_) measurableSet_Ioi
        dsimp only
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      refine hshift.mono' ((hmeas.norm.pow 2).mono_measure Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs_gt
      have hs0 : 0 < s := hT.1.trans hs_gt
      have hst : 0 ≤ s - T := sub_nonneg.mpr hs_gt.le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [U_raw, ite_eq_left hs0, hV₀_right s hs_gt.le, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, pipe_norm_ae (hW_ae (s - T) hst)]
      have hwn : 0 ≤ normL2Pipe Lz (w (s - T)) := ENNReal.toReal_nonneg
      have hb : Real.exp (μ * (s - T)) * normL2Pipe Lz (w (s - T)) ≤
          C_dec * Real.exp (-δ_rate * (s - T)) := by
        calc Real.exp (μ * (s - T)) * normL2Pipe Lz (w (s - T))
            ≤ Real.exp (μ * (s - T)) * (C_dec * Real.exp (-(μ + δ_rate) * (s - T))) :=
              mul_le_mul_of_nonneg_left (hC_dec (s - T) hst) (Real.exp_pos _).le
          _ = C_dec * (Real.exp (μ * (s - T)) * Real.exp (-(μ + δ_rate) * (s - T))) := by ring
          _ = C_dec * Real.exp (-δ_rate * (s - T)) := by
              rw [← Real.exp_add]; congr 2; ring
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hwn) hb 2
      have hrhs : (C_dec * Real.exp (-δ_rate * (s - T))) ^ 2 =
          C_dec ^ 2 * Real.exp (-(2 * δ_rate * (s - T))) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      exact hsq.trans_eq hrhs
    have hunion : (univ : Set ℝ) = Iic 0 ∪ (Ioc 0 T ∪ Ioi T) := by
      ext s; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
      rcases le_or_gt s 0 with h | h
      · exact Or.inl h
      · rcases le_or_gt s T with h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr h')
    rw [← integrableOn_univ, hunion]
    exact h0.union (h1.union h2)
  let U : TimeL2 (PipeVelocity Lz) := hU_mem.toLp U_raw
  have hU_ae : ∀ᵐ s : ℝ, U s = U_raw s := hU_mem.coeFn_toLp
  -- PDE on (0, T) and (T, ∞)
  have hPDE_ae : ∀ᵐ s : ℝ, (s ≤ 0 → U s = 0 ∧ H s = 0) ∧ (0 < s → V₀ s = U s ∧ InDomainLnu Lz (U s) ∧
      InHPipeC Lz (U s) ∧ (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H s) x = 0) ∧
      ∃ q, InH1Pipe Lz q ∧ IsAxialPeriodic Lz q ∧ ∀ᵐ x ∂pipeMeasure Lz,
        deriv V₀ s x - (ν : ℂ) • weakLapPipe Lz (U s) x +
          (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
          weakGradPipeC Lz q x = μ • U s x + H s x) := by
    filter_upwards [hU_ae, hH_ae, hH_zero, hF, Measure.ae_ne volume T] with s hUs hHs hHz hFs hneT
    constructor
    · intro hs0
      refine ⟨by rw [hUs]; simp [U_raw, not_lt.mpr hs0], hHz (fun h => not_lt.mpr hs0 h.1)⟩
    · intro hs0
      have hVU : V₀ s = U s := by rw [hUs]; simp [U_raw, hs0]
      rcases lt_or_gt_of_ne hneT with hlt | hgt
      · -- s ∈ (0, T)
        rw [ite_eq_left ⟨hs0, hlt⟩] at hFs
        have hpos := positive_slice (μ := μ) hL hs ⟨hs0, hlt.trans hT.2⟩
        obtain ⟨hdom, hH, _, _, q, hqH1, hqPer, hqEq⟩ := hpos
        obtain ⟨D, hD, hD_ae⟩ := hVl_diff s ⟨hs0, hlt⟩
        have hder_eq : deriv V₀ s = D :=
          (hD.congr_of_eventuallyEq (by
            filter_upwards [Iio_mem_nhds hlt] with r hr using hV₀_left r hr.le)).deriv
        have hU_eq : ∀ᵐ x ∂pipeMeasure Lz, U s x = realToComplex (fluctuation Lz μ s (u s) x) := by
          rw [← hVU, hV₀_left s hlt.le]; exact hVl_ae s ⟨hs0.le, hlt.le⟩
        have hdomU : InDomainLnu Lz (U s) :=
          InDomainLnu.ae_congr hL hdom (hU_eq.mono fun _ h => h.symm)
        have hHU : InHPipeC Lz (U s) :=
          (state_iff hL (ae_of_all _ fun _ => rfl)).mp ((state_iff hL hU_eq).mpr hH)
        have hHm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H s) x = 0 := by
          have hsm_s : ContDiffOn ℝ ∞ (carrier s) closedPipe :=
            (show ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => carrier p.1 p.2)
              (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) from hcar).comp (f := fun x : Space3 => (s, x))
              (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨⟨hs0, hlt.trans hT.2⟩, hx⟩)
          have hwc_c : ContinuousOn (fun x => Real.exp (μ * s) • ∑ i : Fin 3, carrier s x i • wallPartial i (carrier s) x) closedPipe :=
            (continuousOn_const (c := Real.exp (μ * s))).smul (continuousOn_finsetSum _ fun i _ =>
              ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hsm_s.continuousOn).smul
                (wallPartial_smooth hsm_s i).continuousOn)
          have hwc_mem : MemLp (weightedConvection μ s (carrier s)) 2 (pipeMeasure Lz) :=
            (continuousOn_closedPipe_memLp hwc_c).ae_eq (by
              filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
              unfold weightedConvection advect3R
              simp only [wallPartial_inside (carrier s) _ hx.1])
          have hmc : MemLp (fun x => realToComplex (nonZeroAxialR Lz (weightedConvection μ s (carrier s)) x)) 2 (pipeMeasure Lz) :=
            realToComplexCLM.comp_memLp' (nonZeroAxialR_memLp hL hwc_mem)
          have h0 := axialMeanC_nonZeroAxialR hL hwc_mem
          have hHs_eq : ∀ᵐ x ∂pipeMeasure Lz, H s x =
              ((-1 : ℂ) • fun y => realToComplex (nonZeroAxialR Lz (weightedConvection μ s (carrier s)) y)) x := by
            filter_upwards [hHs, hFs] with x h1 h2
            rw [h1, h2, Pi.smul_apply, neg_one_smul]
          have hmf : H s ∈ meanFree Lz := (meanFree_iff hL hHs_eq).mpr (by
            filter_upwards [h0, axial_mix hmc hmc (-1 : ℂ) 0] with x hx hm
            simpa only [zero_smul, add_zero, hx, smul_zero] using hm)
          exact (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp hmf
        refine ⟨hVU, hdomU, hHU, hHm, q, hqH1, hqPer, ?_⟩
        have hlap_U : weakLapPipe Lz (U s) =
            weakLapPipe Lz (fun y => realToComplex (fluctuation Lz μ s (u s) y)) := by
          unfold weakLapPipe
          simp_rw [weak_derivative_ae _ hU_eq]
        filter_upwards [hqEq, hU_eq, hD_ae, hHs, hFs] with x h1 h2 h5 h6 h7
        rw [hder_eq, h5, hlap_U, weak_derivative_ae 2 hU_eq, h6, h7]
        have hw_eq : WfieldC (U s) x = WfieldC (fun y => realToComplex (fluctuation Lz μ s (u s) y)) x := by
          unfold WfieldC; rw [h2]
        rw [hw_eq, h2, ← sub_eq_add_neg]
        exact h1
      · -- s > T
        have hH0 : H s = 0 := hHz (fun h => hgt.not_gt h.2)
        set τ := s - T
        have hτ : 0 < τ := sub_pos.mpr hgt
        set e := Real.exp (μ * τ)
        obtain ⟨hdom_w, dtw, pw, hdtw_H, hpw_H1, hpw_per, hdtw_der, hpw_eq⟩ := hwg.2.2.2 τ hτ
        let D_w : PipeVelocity Lz := hdtw_H.1.1.toLp dtw
        have hD_w : HasDerivAt W_orb D_w τ :=
          strong_orbit_deriv hτ hW_ae hdtw_H.1.1.coeFn_toLp hdtw_der
        have hder_V₀ : deriv V₀ s = e • D_w + (e * μ) • W_orb τ := by
          have h1 : HasDerivAt (fun r => Real.exp (μ * (r - T))) (e * μ) s := by
            simpa only [τ, e, mul_one] using (((hasDerivAt_id' s).sub_const T).const_mul μ).exp
          have h2 : HasDerivAt (fun r => W_orb (r - T)) D_w s := by
            simpa only [τ, Function.comp_def, one_smul] using hD_w.scomp s ((hasDerivAt_id' s).sub_const T)
          exact ((h1.smul h2).congr_of_eventuallyEq (by
            filter_upwards [Ioi_mem_nhds hgt] with r hr using hV₀_right r hr.le)).deriv
        have hU_eq : ∀ᵐ x ∂pipeMeasure Lz, U s x = (e : ℂ) • w τ x := by
          rw [← hVU, hV₀_right s hgt.le]
          filter_upwards [Lp.coeFn_smul e (W_orb τ), hW_ae τ hτ.le] with x h1 h2
          rw [h1, Pi.smul_apply, h2, Complex.coe_smul]
        have hscaled : SobolevResolvent Lz ν 0 (-((e : ℂ) • dtw)) ((e : ℂ) • w τ) := by
          have hraw : SobolevResolvent Lz ν 0 (-dtw) (w τ) := by
            refine ⟨hdom_w, hwg.1 τ hτ.le, pw, hpw_H1, hpw_per, ?_⟩
            filter_upwards [hpw_eq] with x hx
            rw [zero_smul, Pi.neg_apply]
            exact sub_eq_zero.mp (by rw [zero_sub]; exact Eq.trans (by abel) hx)
          have hmix := hraw.mix hL hraw (e : ℂ) 0
          simpa only [zero_smul, add_zero, smul_neg, neg_zero] using hmix
        have hU_sol : SobolevResolvent Lz ν 0 (-((e : ℂ) • dtw)) (U s) :=
          hscaled.congr ((state_iff hL (ae_of_all _ fun _ => rfl)).mp
            ((state_iff hL hU_eq).mpr hscaled.2.1)) (hU_eq.mono fun _ h => h.symm)
        obtain ⟨hdomU, hHU, q, hqH1, hqPer, hqEq⟩ := hU_sol
        have hHm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H s) x = 0 := by
          rw [hH0]
          exact (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp (meanFree Lz).zero_mem
        refine ⟨hVU, hdomU, hHU, hHm, q, hqH1, hqPer, ?_⟩
        filter_upwards [hqEq, hU_eq, Lp.coeFn_add (e • D_w) ((e * μ) • W_orb τ),
          Lp.coeFn_smul (e * μ) (W_orb τ), Lp.coeFn_smul e D_w, hW_ae τ hτ.le,
          hdtw_H.1.1.coeFn_toLp, Lp.coeFn_zero Space3C 2 (pipeMeasure Lz)]
          with x h1 h2 h3 h4 h5 h6 h7 h8
        rw [hder_V₀, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7, hH0, h8,
          Pi.zero_apply, add_zero]
        rw [zero_smul, zero_sub] at h1
        have hmul : (e * μ) • w τ x = μ • U s x := by
          rw [h2, Complex.coe_smul, mul_comm e μ, mul_smul]
        rw [hmul]
        have h1' : -((ν : ℂ) • weakLapPipe Lz (U s) x) +
            (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
            weakGradPipeC Lz q x = -(e • dtw x) := by
          simpa only [Pi.neg_apply, Pi.smul_apply, Complex.coe_smul] using h1
        rw [← sub_eq_zero]
        have h1'' : -((ν : ℂ) • weakLapPipe Lz (U s) x) +
            (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
            weakGradPipeC Lz q x + e • dtw x = 0 := by rw [h1', neg_add_cancel]
        rw [← h1'']
        abel
  -- Integrability on (0, 1]
  have hInt01 : IntegrableOn (fun s => 2 * inner ℝ (V₀ s) (deriv V₀ s)) (Ioc (0 : ℝ) 1) := by
    let m := min 1 T
    have hm0 : 0 < m := lt_min zero_lt_one hT.1
    have hm1 : m ≤ 1 := min_le_left _ _
    have hLeft := left_energy_integrable hL hν hμ hs hT hV₀_cont hV₀_diff
      (fun s hs_in => by rw [hV₀_left s hs_in.2.le]; exact hVl_grad s hs_in)
      (hPDE_ae.mono fun s h hs0 => by
        obtain ⟨h1, h2, _, _, q, hq, _, he⟩ := h.2 hs0
        exact ⟨h1, h2, q, hq, he⟩)
    have hRight : IntegrableOn (fun s => 2 * inner ℝ (V₀ s) (deriv V₀ s)) (Ioc m 1) := by
      rcases le_or_gt 1 T with h1T | hT1
      · have hm_eq : m = 1 := min_eq_left h1T
        rw [hm_eq, Ioc_self]; exact integrableOn_empty
      · have hm_eq : m = T := min_eq_right hT1.le
        rw [hm_eq]
        obtain ⟨W_wk, hW_wk_cont, hW_wk⟩ := continuous_work hL hν hVT_inH hwg
        have hcont_U : ContinuousOn (fun τ => normL2Pipe Lz (w τ)) (Ici 0) :=
          hW_cont.norm.congr fun τ hτ => (pipe_norm_ae (hW_ae τ hτ)).symm
        obtain ⟨hD_int, _⟩ := dissipation_balance (μ := μ) hcont_U hW_wk_cont (sub_nonneg.mpr hT1.le)
          (fun τ hτ => (hW_wk τ hτ).1) (fun τ _ => by positivity)
        let B : ℝ → ℝ := fun τ => Real.exp (μ * τ) ^ 2 * (2 * μ * normL2Pipe Lz (w τ) ^ 2 + W_wk τ)
        have hB_int : IntegrableOn B (Ioc 0 (1 - T)) :=
          ((by unfold B; fun_prop : ContinuousOn B (Ici 0)).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        have htot : IntegrableOn (fun τ => B τ - Real.exp (μ * τ) ^ 2 * (2 * ν * normGradL2Pipe Lz (w τ) ^ 2))
            (Ioc 0 (1 - T)) := hB_int.sub hD_int
        have hshift : IntegrableOn (fun s => B (s - T) - Real.exp (μ * (s - T)) ^ 2 *
            (2 * ν * normGradL2Pipe Lz (w (s - T)) ^ 2)) (Ioc T 1) := by
          have hind : Integrable ((Ioc (0 : ℝ) (1 - T)).indicator
              (fun τ => B τ - Real.exp (μ * τ) ^ 2 * (2 * ν * normGradL2Pipe Lz (w τ) ^ 2))) volume :=
            (integrable_indicator_iff measurableSet_Ioc).mpr htot
          have hcomp := hind.comp_sub_right T
          rw [← integrable_indicator_iff measurableSet_Ioc]
          refine hcomp.congr (ae_of_all _ fun s => ?_)
          change (Ioc (0 : ℝ) (1 - T)).indicator _ (s - T) = (Ioc T 1).indicator _ s
          by_cases h : s ∈ Ioc T 1
          · have h' : s - T ∈ Ioc (0 : ℝ) (1 - T) := ⟨sub_pos.mpr h.1, by linarith [h.2]⟩
            rw [indicator_of_mem h', indicator_of_mem h]
          · have h' : s - T ∉ Ioc (0 : ℝ) (1 - T) := fun hc => h ⟨by linarith [hc.1], by linarith [hc.2]⟩
            rw [indicator_of_notMem h', indicator_of_notMem h]
        refine hshift.congr_fun (fun s hs_in => ?_) measurableSet_Ioc
        set τ := s - T
        have hτ : 0 < τ := sub_pos.mpr hs_in.1
        have h1 : HasDerivAt (fun r => ‖V₀ r‖ ^ 2) (2 * inner ℝ (V₀ s) (deriv V₀ s)) s :=
          (hV₀_diff s (hT.1.trans hs_in.1) hs_in.1.ne').hasDerivAt.norm_sq
        have h2 : HasDerivAt (fun r => ‖V₀ r‖ ^ 2)
            (B τ - Real.exp (μ * τ) ^ 2 * (2 * ν * normGradL2Pipe Lz (w τ) ^ 2)) s := by
          have hnorm_eq : (fun r => ‖V₀ r‖ ^ 2) =ᶠ[𝓝 s]
              fun r => Real.exp (μ * (r - T)) ^ 2 * normL2Pipe Lz (w (r - T)) ^ 2 := by
            filter_upwards [Ioi_mem_nhds hs_in.1] with r hr
            rw [hV₀_right r hr.le, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
              pipe_norm_ae (hW_ae (r - T) (sub_nonneg.mpr hr.le))]
          have he : HasDerivAt (fun r => Real.exp (μ * (r - T))) (Real.exp (μ * τ) * μ) s := by
            simpa only [τ, mul_one] using (((hasDerivAt_id' s).sub_const T).const_mul μ).exp
          have hw_d : HasDerivAt (fun r => normL2Pipe Lz (w (r - T)) ^ 2)
              (W_wk τ - 2 * ν * normGradL2Pipe Lz (w τ) ^ 2) s := by
            simpa only [τ, Function.comp_def, mul_one] using (hW_wk τ hτ).1.comp s ((hasDerivAt_id' s).sub_const T)
          exact (((he.pow 2).mul hw_d).congr_of_eventuallyEq hnorm_eq).congr_deriv (by
            dsimp only [B, Pi.pow_apply]; ring)
        exact h2.unique h1
    rw [← Ioc_union_Ioc_eq_Ioc hm0.le hm1]
    exact hLeft.union hRight
  refine ⟨V₀, U, H, ?_, ?_, ?_, hV₀_cont, hV₀_diff, hInt01, hPDE_ae⟩
  · rw [hV₀_left 0 hT.1.le]
    filter_upwards [hVl_ae 0 ⟨le_rfl, hT.1.le⟩] with x hx
    simpa [fluctuation] using hx
  · rw [hV₀_left 0 hT.1.le]; exact hVl_0
  · filter_upwards [hU_ae, hH_ae] with s hUs hHs
    refine ⟨fun hs_in => ?_, hHs⟩
    rw [hUs]; simp only [U_raw, ite_eq_left hs_in.1, hV₀_left s hs_in.2.le]
    exact hVl_ae s ⟨hs_in.1.le, hs_in.2.le⟩

/-- Derive `ForcedResponse` directly from `build_forced_orbit` for the driven H¹ estimate. -/
theorem build_forced_response {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    (hs : DrivenOn carrier Lz ν u₀ Tmax u P) (hcar : CarrierSmooth Tmax carrier)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {p q r : TimeL2 ℝ} {F : TimeL2 (Lp Space3 2 (pipeMeasure Lz))}
    (hprod : ProductSlices Lz μ T carrier p q r F) :
    ForcedResponse u Lz ν μ T (normH1Pipe Lz u₀)
      (timeL2 T (fun s => normL2Pipe Lz (compR_R (fluctuation Lz μ s (u s)))) +
       timeL2 T (fun s => normL2Pipe Lz (fun x => fluctuation Lz μ s (u s) x 2)))
      (timeL2 T (fun s => normL2Pipe Lz (fluctuation Lz μ s (u s)))) F := by
  have hF : ∀ᵐ s : ℝ, if s ∈ Ioo (0 : ℝ) T then
      ∀ᵐ x ∂pipeMeasure Lz, F s x = nonZeroAxialR Lz (weightedConvection μ s (carrier s)) x
    else F s = 0 := by
    filter_upwards [hprod] with s hs_p
    split at hs_p
    · rename_i h
      simp only [h, ↓reduceIte]
      obtain ⟨_, _, _, _, _, _, hrep⟩ := hs_p
      exact hrep.mono fun _ hx => hx.1
    · rename_i h
      simp only [h, ↓reduceIte]
      exact hs_p
  obtain ⟨V₀, U, H, _, hV0_L2, hfields, horb⟩ :=
    Driven.build_forced_orbit HL hν hμ hμ1 hres2 hs hcar hT F hF
  refine ⟨V₀, U, H, hV0_L2.trans (real_value_le_H1 Lz u₀), hfields, horb, ?_, ?_⟩
  · have hR : timeL2 T (fun s => normL2Pipe Lz (compR_R (fluctuation Lz μ s (u s)))) =
        timeL2 T (fun s => normL2Pipe Lz (compR_C (U s))) := by
      unfold timeL2 timeLp
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfields] with s hs_in hf
      unfold normL2Pipe normLpPipe
      congr 1
      have h1 : ∀ᵐ x ∂pipeMeasure Lz, compR_C (U s) x = ((compR_R (fluctuation Lz μ s (u s)) x : ℝ) : ℂ) := by
        filter_upwards [hf.1 hs_in] with x hx
        unfold compR_C compR_R WfieldC WfieldR
        rw [hx]
        split_ifs with h0
        · simp
        · simp only [realToComplex, mkSpace3C, WithLp.equiv_symm_apply, PiLp.toLp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          push_cast; ring
      have hmemU := (cylindrical_mem (Lp.memLp (U s))).1
      have hmemR : MemLp (compR_R (fluctuation Lz μ s (u s))) 2 (pipeMeasure Lz) :=
        (Complex.reCLM.comp_memLp' hmemU).ae_eq (h1.mono fun x hx => by simp [hx])
      exact eLpNorm_congr_norm_ae hmemR.aestronglyMeasurable hmemU.aestronglyMeasurable
        (h1.mono fun x hx => by rw [hx, Complex.norm_real])
    have hZ : timeL2 T (fun s => normL2Pipe Lz (fun x => fluctuation Lz μ s (u s) x 2)) =
        timeL2 T (fun s => normL2Pipe Lz (compZ_C (U s))) := by
      unfold timeL2 timeLp
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfields] with s hs_in hf
      unfold normL2Pipe normLpPipe
      congr 1
      have h1 : ∀ᵐ x ∂pipeMeasure Lz, compZ_C (U s) x = ((fluctuation Lz μ s (u s) x 2 : ℝ) : ℂ) := by
        filter_upwards [hf.1 hs_in] with x hx
        simp [compZ_C, hx, realToComplex, mkSpace3C]
      have hmemU := (cylindrical_mem (Lp.memLp (U s))).2.1
      have hmemZ : MemLp (fun x => fluctuation Lz μ s (u s) x 2) 2 (pipeMeasure Lz) :=
        (Complex.reCLM.comp_memLp' hmemU).ae_eq (h1.mono fun x hx => by simp [hx])
      exact eLpNorm_congr_norm_ae hmemZ.aestronglyMeasurable hmemU.aestronglyMeasurable
        (h1.mono fun x hx => by rw [hx, Complex.norm_real])
    rw [hR, hZ]
  · unfold localNorm timeL2 timeLp
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfields] with s hs_in hf
    rw [pipe_norm_ae (hf.1 hs_in)]
    have hm : MemLp (fluctuation Lz μ s (u s)) 2 (pipeMeasure Lz) :=
      (nonZeroAxialR_memLp hL (hs.2.1 s hs_in.1.le (hs_in.2.trans hT.2)).1.1.1).const_smul (Real.exp (μ * s))
    exact (real_to_complex_normL2 hm).symm

end GluedOrbit

section HeatResponseProof

open scoped BigOperators Classical ENNReal InnerProductSpace

variable {Lz : ℝ}

set_option maxHeartbeats 400000 in
/-- Only the initial trace and its H³ representative enter the damped heat orbit. -/
private lemma build_stokes_heat_orbit {ν μ : ℝ} {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    {u₀ : Space3 → Space3} {u : RealFlow}
    (hu3 : InH3Pipe Lz u₀) (hu0_H10 : InH10SigmaPipeR Lz (u 0))
    (htrace : ∀ᵐ x ∂pipeMeasure Lz, u 0 x = u₀ x) :
    ∃ (V₀ : ℝ → PipeVelocity Lz) (U Z B : TimeL2 (H2Data Lz)),
      HeatOrbit Lz ν μ u V₀ U Z B ∧
      DampedGraph ν μ (heatK Lz hL HL) (normH3Pipe Lz u₀) (fun t => ‖U t‖) ∧
      DampedGraph ν μ (heatK Lz hL HL) (normH3Pipe Lz u₀) (fun t => ‖Z t‖) ∧
      ‖B‖ ≤ heatK Lz hL HL * (‖U‖ + ‖Z‖) := by
  -- 1. Extract Stokes inverse `D` and countable simultaneous eigenbasis `B`
  let D : StokesInverseData Lz := (build_stokes_inverse HL).choose
  obtain ⟨B⟩ := build_stokes_joint_basis (hL := hL) D
  have : Countable B.ι := B.hCount
  let κ_L : ℝ := 1 + 2 * (Lz / (2 * Real.pi)) ^ 2
  let K : ℝ := heatK Lz hL HL
  have hK_80 : 80 ≤ K := le_max_left _ _
  have hK_1 : 1 ≤ K := by linarith only [hK_80]
  have hK_sqrt3 : Real.sqrt 3 ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK_st_κ : D.K_st * κ_L ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hκ_pos : 0 < κ_L := by dsimp only [κ_L]; positivity
  -- 2. Lift initial data `u₀` to `u_C ∈ InH3Pipe ∩ InH10SigmaPipeC` and `v₀ : stateSpace Lz`
  let u_C : Space3 → Space3C := fun x => realToComplex (u₀ x)
  have hu3C : InH3Pipe Lz u_C := (real_to_complex_H3 hL hu3).1
  have hu10C : InH10SigmaPipeC Lz u_C := real_to_complex_H10Sigma hL hu0_H10 htrace
  have hv0_mem : MemLp (fun x => realToComplex (nonZeroAxialR Lz (u 0) x)) 2 (pipeMeasure Lz) :=
    realToComplexCLM.comp_memLp' (nonZeroAxialR_memLp hL hu0_H10.1.1.1)
  have hv0_inH : InHPipeC Lz (fun x => realToComplex (nonZeroAxialR Lz (u 0) x)) := by
    have hsol0 : IsSolenoidalPipeC Lz (fun x => realToComplex (nonZeroAxialR Lz (u 0) x)) := by
      simpa only [one_smul] using fluctuation_solenoidal hL hu0_H10.2 1
    exact ⟨hsol0, axialMeanC_nonZeroAxialR hL hu0_H10.1.1.1⟩
  let v₀ : stateSpace Lz :=
    ⟨hv0_mem.toLp _, (state_iff hL hv0_mem.coeFn_toLp).mpr hv0_inH⟩
  have hv0_ae_u0 : ∀ᵐ x ∂pipeMeasure Lz, v₀.val x = realToComplex (nonZeroAxialR Lz (u 0) x) :=
    hv0_mem.coeFn_toLp
  have hv0_ae_uC : ∀ᵐ x ∂pipeMeasure Lz, v₀.val x = nonZeroAxialC Lz u_C x := by
    have hu0_eq : ∀ᵐ x ∂pipeMeasure Lz,
        realToComplex (nonZeroAxialR Lz (u 0) x) = nonZeroAxialC Lz u_C x := by
      have hslice_u0 := pipe_slice_ae_real hu0_H10.1.1.1
      have hdiff_z : ∀ᵐ x ∂pipeMeasure Lz,
          axialMeanR Lz (u 0) x = axialMeanR Lz u₀ x := by
        -- `u 0 =ᵃᵉ u₀` implies their `z`-integrals agree for a.e. horizontal slice
        have hzero : ∀ᵐ x ∂pipeMeasure Lz,
            axialMeanR Lz (fun y => u 0 y - u₀ y) x = 0 := by
          have hsub_ae : ∀ᵐ y ∂pipeMeasure Lz, u 0 y - u₀ y = 0 :=
            htrace.mono fun y hy => sub_eq_zero.mpr hy
          have hnorm0 : normL2Pipe Lz (fun y => u 0 y - u₀ y) = 0 := by
            rw [norm_congr hsub_ae]; unfold normL2Pipe normLpPipe; simp
          have hsub_mem : MemLp (fun y => u 0 y - u₀ y) 2 (pipeMeasure Lz) :=
            hu0_H10.1.1.1.sub hu3.1.1.1
          have hnz := nonZeroAxialR_normL2_le hL hsub_mem
          have hmean_mem : MemLp (axialMeanR Lz (fun y => u 0 y - u₀ y)) 2 (pipeMeasure Lz) := by
            have heq : axialMeanR Lz (fun y => u 0 y - u₀ y) =
                fun y => (u 0 y - u₀ y) - nonZeroAxialR Lz (fun z => u 0 z - u₀ z) y := by
              funext y; simp [nonZeroAxialR]
            rw [heq]; exact hsub_mem.sub (nonZeroAxialR_memLp hL hsub_mem)
          have hmn0 : normL2Pipe Lz (axialMeanR Lz (fun y => u 0 y - u₀ y)) = 0 := by
            have h1 : normL2Pipe Lz (nonZeroAxialR Lz (fun y => u 0 y - u₀ y)) = 0 :=
              le_antisymm (hnz.trans_eq hnorm0) ENNReal.toReal_nonneg
            have htri : normL2Pipe Lz (axialMeanR Lz (fun y => u 0 y - u₀ y)) ≤
                normL2Pipe Lz (fun y => u 0 y - u₀ y) +
                normL2Pipe Lz (nonZeroAxialR Lz (fun y => u 0 y - u₀ y)) := by
              have hlp := norm_sub_le (hsub_mem.toLp _) ((nonZeroAxialR_memLp hL hsub_mem).toLp _)
              have hsub2 : ∀ᵐ y ∂pipeMeasure Lz,
                  (hsub_mem.toLp _ - (nonZeroAxialR_memLp hL hsub_mem).toLp _) y =
                  axialMeanR Lz (fun z => u 0 z - u₀ z) y := by
                filter_upwards [Lp.coeFn_sub (hsub_mem.toLp _)
                  ((nonZeroAxialR_memLp hL hsub_mem).toLp _), hsub_mem.coeFn_toLp,
                  (nonZeroAxialR_memLp hL hsub_mem).coeFn_toLp] with y e1 e2 e3
                rw [e1, Pi.sub_apply, e2, e3]; simp [nonZeroAxialR]
              rw [← pipe_norm_ae hsub2, ← pipe_norm_ae hsub_mem.coeFn_toLp,
                ← pipe_norm_ae (nonZeroAxialR_memLp hL hsub_mem).coeFn_toLp]
              exact hlp
            exact le_antisymm (by linarith only [htri, hnorm0, h1]) ENNReal.toReal_nonneg
          have hzero_lp : hmean_mem.toLp _ = 0 := by
            apply norm_eq_zero.mp
            rw [pipe_norm_ae hmean_mem.coeFn_toLp]; exact hmn0
          filter_upwards [hmean_mem.coeFn_toLp, Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x hx hz
          rw [← hx, hzero_lp, hz]; rfl
        filter_upwards [hzero, pipe_slice_ae_real hu0_H10.1.1.1, pipe_slice_ae_real hu3.1.1.1]
          with x hz hi1 hi2
        have hsub : axialMeanR Lz (fun y => u 0 y - u₀ y) x =
            axialMeanR Lz (u 0) x - axialMeanR Lz u₀ x := by
          unfold axialMeanR; rw [integral_sub hi1 hi2, smul_sub]
        exact sub_eq_zero.mp (hsub.symm.trans hz)
      filter_upwards [htrace, hdiff_z, pipe_slice_ae_real hu3.1.1.1] with x hx hm hi
      unfold nonZeroAxialR nonZeroAxialC u_C
      rw [hx, hm]
      unfold axialMeanC axialMeanR
      change realToComplex (u₀ x - Lz⁻¹ • ∫ z in Ioo 0 Lz, u₀ (mkSpace3 (x 0) (x 1) z)) =
        realToComplex (u₀ x) - Lz⁻¹ • ∫ z in Ioo 0 Lz, realToComplex (u₀ (mkSpace3 (x 0) (x 1) z))
      rw [← realToComplexCLM_apply, map_sub, map_smul, ← realToComplexCLM.integral_comp_comm hi]
      rfl
    filter_upwards [hv0_ae_u0, hu0_eq] with x h1 h2 using h1.trans h2
  -- 3. Eigenbasis coefficients and Bessel bounds from `stokes_basis_lap_coeffs`
  let c : B.ι → ℂ := fun i => B.b.repr v₀ i
  have hc_eq (i : B.ι) : c i = inner ℂ (B.b i) v₀ := B.b.repr_apply_apply v₀ i
  let lapU : PipeVelocity Lz := (lap_mem hu3C.1).neg.toLp (-weakLapPipe Lz u_C)
  let lapZ : PipeVelocity Lz := (lap_mem (hu3C.2 2)).neg.toLp (-weakLapPipe Lz (weakDerivPipe Lz 2 u_C))
  have hlap_coeff (i : B.ι) := stokes_basis_lap_coeffs (hL := hL) B hu3C hu10C v₀ hv0_ae_uC i
  have hBessel (G : PipeVelocity Lz) :
      Summable (fun i : B.ι => ‖inner ℂ (B.b i).val G‖ ^ 2) ∧
      (∑' i : B.ι, ‖inner ℂ (B.b i).val G‖ ^ 2) ≤ ‖G‖ ^ 2 := by
    have horth : Orthonormal ℂ (fun i : B.ι => (B.b i).val) := B.b.orthonormal
    have hfin (s : Finset B.ι) : (∑ i ∈ s, ‖inner ℂ (B.b i).val G‖ ^ 2) ≤ ‖G‖ ^ 2 := by
      have h1 := horth.sum_inner_products_le (s := s) G
      simpa only [RCLike.norm_sq_eq_def] using h1
    exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hfin,
      Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hfin⟩
  have hlapU_norm : ‖lapU‖ ^ 2 ≤ 3 * normH3Pipe Lz u₀ ^ 2 := by
    rw [pipe_norm_ae (lap_mem hu3C.1).neg.coeFn_toLp]
    exact (lap_norms_le_H3 hL hu3).1
  have hlapZ_norm : ‖lapZ‖ ^ 2 ≤ 3 * normH3Pipe Lz u₀ ^ 2 := by
    rw [pipe_norm_ae (lap_mem (hu3C.2 2)).neg.coeFn_toLp]
    exact (lap_norms_le_H3 hL hu3).2
  have hU_bessel : Summable (fun i : B.ι => (B.d i * ‖c i‖) ^ 2) ∧
      (∑' i : B.ι, (B.d i * ‖c i‖) ^ 2) ≤ 3 * normH3Pipe Lz u₀ ^ 2 := by
    have heq : (fun i : B.ι => (B.d i * ‖c i‖) ^ 2) = fun i => ‖inner ℂ (B.b i).val lapU‖ ^ 2 := by
      funext i
      rw [← (hlap_coeff i).1, ← hc_eq i, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (B.hd_pos i).le]
    rw [heq]
    exact ⟨(hBessel lapU).1, (hBessel lapU).2.trans hlapU_norm⟩
  have hZ_bessel : Summable (fun i : B.ι => (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) ^ 2) ∧
      (∑' i : B.ι, (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) ^ 2) ≤ 3 * normH3Pipe Lz u₀ ^ 2 := by
    have heq : (fun i : B.ι => (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) ^ 2) =
        fun i => ‖inner ℂ (B.b i).val lapZ‖ ^ 2 := by
      funext i
      rw [← (hlap_coeff i).2, ← hc_eq i, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (B.hd_pos i).le]
    rw [heq]
    exact ⟨(hBessel lapZ).1, (hBessel lapZ).2.trans hlapZ_norm⟩
  -- 4. Build initial `lp 2` vectors for `V_st`, `f_st`, `g_st`, `D_st`
  have h2d_le (i : B.ι) : 2 + B.d i ≤ κ_L * B.d i := by
    have hd_lo := B.hd_lower i
    have hd_pos := B.hd_pos i
    have hdiv : 2 / B.d i ≤ 2 * (Lz / (2 * Real.pi)) ^ 2 := by
      rw [div_le_iff₀ hd_pos]
      have h1 : (2 * Real.pi / Lz) ^ 2 * (Lz / (2 * Real.pi)) ^ 2 = 1 := by
        field_simp [hL.ne', Real.pi_ne_zero]
      nlinarith [hd_lo, h1]
    have h2 : 2 ≤ 2 * (Lz / (2 * Real.pi)) ^ 2 * B.d i := (div_le_iff₀ hd_pos).mp hdiv
    dsimp only [κ_L]; linarith
  let w_V : lp (fun _ : B.ι => ℂ) 2 := B.b.repr v₀
  let w_f : lp (fun _ : B.ι => ℂ) 2 :=
    mkLp2 (fun i => ((2 + B.d i : ℝ) : ℂ) * c i) <|
      (hU_bessel.1.mul_left (κ_L ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
        have h2d_nn : 0 ≤ 2 + B.d i := by linarith [B.hd_pos i]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2d_nn, mul_pow]
        have h1 : (2 + B.d i) * ‖c i‖ ≤ κ_L * (B.d i * ‖c i‖) := by
          nlinarith [h2d_le i, norm_nonneg (c i)]
        calc (2 + B.d i) ^ 2 * ‖c i‖ ^ 2 = ((2 + B.d i) * ‖c i‖) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (κ_L * (B.d i * ‖c i‖)) ^ 2 := pow_le_pow_left₀ (mul_nonneg h2d_nn (norm_nonneg _)) h1 2
          _ = κ_L ^ 2 * (B.d i * ‖c i‖) ^ 2 := mul_pow _ _ _
  let w_g : lp (fun _ : B.ι => ℂ) 2 :=
    mkLp2 (fun i => ((2 + B.d i : ℝ) : ℂ) * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) * c i) <|
      (hZ_bessel.1.mul_left (κ_L ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
        have hdi := B.hd_pos i
        have h2d_nn : 0 ≤ 2 + B.d i := by linarith
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg h2d_nn, Real.norm_eq_abs]
        have h1 : (2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖ ≤
            κ_L * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) := by
          calc (2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖
              ≤ (κ_L * B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖ := by gcongr; exact h2d_le i
            _ = κ_L * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) := by ring
        exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg h2d_nn (abs_nonneg _)) (norm_nonneg _)) h1 2).trans_eq
          (mul_pow _ _ _)
  let α : B.ι → ℝ := fun i => 1 - μ + ν * B.d i
  have hα_half (i : B.ι) : (1 / 2 : ℝ) ≤ α i := by
    dsimp only [α]; linarith [mul_pos hν (B.hd_pos i), hμ1]
  have hα_pos (i : B.ι) : 0 < α i := lt_of_lt_of_le (by norm_num) (hα_half i)
  let w_D : lp (fun _ : B.ι => ℂ) 2 :=
    mkLp2 (fun i => (α i : ℂ) * c i) <|
      ((lp2_summable_sq w_f).mul_left ((max 1 ν) ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
        have hαi := hα_pos i
        have hα_le : α i ≤ max 1 ν * (2 + B.d i) := by
          dsimp only [α]
          have h1 : 1 - μ ≤ max 1 ν * 2 := by nlinarith [le_max_left (1 : ℝ) ν, hμ]
          have h2 : ν * B.d i ≤ max 1 ν * B.d i :=
            mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ν) (B.hd_pos i).le
          linarith
        have hwf_norm : ‖w_f i‖ = (2 + B.d i) * ‖c i‖ := by
          change ‖((2 + B.d i : ℝ) : ℂ) * c i‖ = _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [B.hd_pos i])]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hαi.le, hwf_norm]
        have h1 : α i * ‖c i‖ ≤ max 1 ν * ((2 + B.d i) * ‖c i‖) := by
          nlinarith [hα_le, norm_nonneg (c i)]
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (mul_pow _ _ _)
  -- 5. Define spectral curves in `stateSpace Lz`
  let V_st : ℝ → stateSpace Lz := fun t => B.b.repr.symm (semigroupLp α (fun i => (hα_pos i).le) w_V t)
  let f_st : ℝ → stateSpace Lz := fun t => B.b.repr.symm (semigroupLp α (fun i => (hα_pos i).le) w_f t)
  let g_st : ℝ → stateSpace Lz := fun t => B.b.repr.symm (semigroupLp α (fun i => (hα_pos i).le) w_g t)
  let D_st : ℝ → stateSpace Lz := fun t => B.b.repr.symm (-semigroupLp α (fun i => (hα_pos i).le) w_D t)
  let V₀ : ℝ → PipeVelocity Lz := fun t => (V_st t).val
  -- Helper: action of `D.S` in basis `B.b`
  have hS_repr (X : stateSpace Lz) (i : B.ι) :
      B.b.repr (D.S X) i = (((2 + B.d i : ℝ) : ℂ)⁻¹) * B.b.repr X i := by
    rw [B.b.repr_apply_apply, B.b.repr_apply_apply]
    have hsym := D.hS_symm (B.b i) X
    change inner ℂ (D.S (B.b i)) X = inner ℂ (B.b i) (D.S X) at hsym
    rw [← hsym, B.hS_eig i]
    change inner ℂ ((((2 + B.d i : ℝ) : ℂ)⁻¹) • (B.b i).val) X.val = _
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal]; rfl
  have hS_fst (t : ℝ) : D.S (f_st t) = V_st t := by
    apply B.b.repr.injective; ext i
    rw [hS_repr, B.b.repr.apply_symm_apply, B.b.repr.apply_symm_apply,
      semigroupLp_apply, semigroupLp_apply]
    change (((2 + B.d i : ℝ) : ℂ)⁻¹) * ((Real.exp (-α i * max t 0) : ℂ) * (((2 + B.d i : ℝ) : ℂ) * c i)) =
      (Real.exp (-α i * max t 0) : ℂ) * c i
    have hne : ((2 + B.d i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [B.hd_pos i])
    field_simp [hne]
  have hD_rel (t : ℝ) :
      D_st t = ((μ - 1 + 2 * ν : ℝ) : ℂ) • V_st t - (ν : ℂ) • f_st t := by
    apply B.b.repr.injective; ext i
    rw [map_sub, map_smul, map_smul, B.b.repr.apply_symm_apply, B.b.repr.apply_symm_apply,
      B.b.repr.apply_symm_apply]
    change -(semigroupLp α (fun i => (hα_pos i).le) w_D t i) =
      ((μ - 1 + 2 * ν : ℝ) : ℂ) * semigroupLp α (fun i => (hα_pos i).le) w_V t i -
      (ν : ℂ) * semigroupLp α (fun i => (hα_pos i).le) w_f t i
    rw [semigroupLp_apply, semigroupLp_apply, semigroupLp_apply]
    change -((Real.exp (-α i * max t 0) : ℂ) * ((α i : ℂ) * c i)) =
      ((μ - 1 + 2 * ν : ℝ) : ℂ) * ((Real.exp (-α i * max t 0) : ℂ) * c i) -
      (ν : ℂ) * ((Real.exp (-α i * max t 0) : ℂ) * (((2 + B.d i : ℝ) : ℂ) * c i))
    dsimp only [α]; push_cast; ring
  -- Axial weak derivative of `V_st t` is `D.S (g_st t)`!
  have hdz_V (t : ℝ) : HasWeakDerivPipe Lz 2 (V_st t).val (D.S (g_st t)).val := by
    refine ⟨Lp.memLp _, Lp.memLp _, fun φ hφ => ?_⟩
    -- Define continuous linear functionals `L, R : stateSpace Lz →L[ℂ] Space3C`
    let Lfun (ψ : Space3 → ℝ) (hψ : Continuous ψ) : stateSpace Lz →L[ℂ] Space3C := by
      have hψm : MemLp ψ 2 (pipeMeasure Lz) := pipe_continuous_l2 hψ Lz
      let f : stateSpace Lz →ₗ[ℂ] Space3C :=
        { toFun := fun X => ∫ x in PipeFund Lz, ψ x • X.val x
          map_add' := fun X Y => by
            have iX : Integrable (fun x => ψ x • X.val x) (pipeMeasure Lz) :=
              memLp_one_iff_integrable.mp (hψm.smul (Lp.memLp X.val))
            have iY : Integrable (fun x => ψ x • Y.val x) (pipeMeasure Lz) :=
              memLp_one_iff_integrable.mp (hψm.smul (Lp.memLp Y.val))
            erw [← integral_add iX iY]
            exact integral_congr_ae ((Lp.coeFn_add X.val Y.val).mono fun x hx => by
              change ψ x • (X.val + Y.val) x = _; rw [hx, Pi.add_apply, smul_add])
          map_smul' := fun a X => by
            dsimp only [RingHom.id_apply]
            have h1 : (∫ x in PipeFund Lz, ψ x • (a • X).val x) =
                ∫ x in PipeFund Lz, a • (ψ x • X.val x) :=
              integral_congr_ae ((Lp.coeFn_smul a X.val).mono fun x hx => by
                change ψ x • (a • X.val) x = _; rw [hx, Pi.smul_apply, smul_comm])
            rw [h1, integral_smul] }
      refine f.mkContinuous (normL2Pipe Lz ψ) fun X => ?_
      change ‖∫ x, ψ x • X.val x ∂pipeMeasure Lz‖ ≤ normL2Pipe Lz ψ * ‖X‖
      have hi : Integrable (fun x => ‖ψ x‖ * ‖X.val x‖) (pipeMeasure Lz) :=
        hψm.norm.integrable_mul (Lp.memLp X.val).norm
      have h1 : ‖∫ x, ψ x • X.val x ∂pipeMeasure Lz‖ ≤
          ∫ x, ‖ψ x‖ * ‖X.val x‖ ∂pipeMeasure Lz :=
        (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun x => norm_smul (ψ x) (X.val x)))
      have hcs : ∫ x, ‖ψ x‖ * ‖X.val x‖ ∂pipeMeasure Lz ≤
          normL2Pipe Lz ψ * ‖X‖ := by
        have h2 := real_inner_le_norm (hψm.norm.toLp (fun x => ‖ψ x‖))
          ((Lp.memLp X.val).norm.toLp (fun x => ‖X.val x‖))
        rw [L2.inner_def] at h2
        have heq : (∫ x, inner ℝ ((hψm.norm.toLp (fun y => ‖ψ y‖)) x)
            (((Lp.memLp X.val).norm.toLp (fun y => ‖X.val y‖)) x) ∂pipeMeasure Lz) =
            ∫ x, ‖ψ x‖ * ‖X.val x‖ ∂pipeMeasure Lz := by
          apply integral_congr_ae
          filter_upwards [hψm.norm.coeFn_toLp, (Lp.memLp X.val).norm.coeFn_toLp] with x e1 e2
          rw [e1, e2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
        rw [heq, pipe_norm_ae hψm.norm.coeFn_toLp, pipe_norm_ae (Lp.memLp X.val).norm.coeFn_toLp] at h2
        have hn1 : normL2Pipe Lz (fun x => ‖ψ x‖) = normL2Pipe Lz ψ := by
          unfold normL2Pipe normLpPipe; congr 1
          exact eLpNorm_congr_norm_ae hψm.norm.aestronglyMeasurable hψm.aestronglyMeasurable
            (ae_of_all _ fun x => norm_norm _)
        have hn2 : normL2Pipe Lz (fun x => ‖X.val x‖) = ‖X‖ := by
          have hXnorm : ‖X‖ = normL2Pipe Lz X.val := pipe_norm_ae (ae_of_all _ fun _ => rfl)
          rw [hXnorm]
          unfold normL2Pipe normLpPipe; congr 1
          exact eLpNorm_congr_norm_ae (Lp.memLp X.val).norm.aestronglyMeasurable
            (Lp.memLp X.val).aestronglyMeasurable (ae_of_all _ fun x => norm_norm _)
        rwa [hn1, hn2] at h2
      exact h1.trans hcs
    let L := Lfun (partial3 2 φ) (test_partial_continuous hφ.1.1 2)
    let R := -Lfun φ hφ.1.1.continuous
    have hL_sum : HasSum (fun i => B.b.repr (V_st t) i • L (B.b i)) (L (V_st t)) := by
      simpa only [Function.comp_def, map_smul, ContinuousLinearMap.coe_coe] using
        (B.b.hasSum_repr (V_st t)).map L.toLinearMap L.continuous
    have hR_sum : HasSum (fun i => B.b.repr (D.S (g_st t)) i • R (B.b i)) (R (D.S (g_st t))) := by
      simpa only [Function.comp_def, map_smul, ContinuousLinearMap.coe_coe] using
        (B.b.hasSum_repr (D.S (g_st t))).map R.toLinearMap R.continuous
    have hterm (i : B.ι) :
        B.b.repr (V_st t) i • L (B.b i) = B.b.repr (D.S (g_st t)) i • R (B.b i) := by
      have hdz_i := (B.h_dz i).2.2 φ hφ
      have hLi : L (B.b i) = (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) • R (B.b i) := by
        change ∫ x in PipeFund Lz, partial3 2 φ x • (B.b i).val x =
          (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) • -(∫ x in PipeFund Lz, φ x • (B.b i).val x)
        rw [hdz_i, smul_neg]
        congr 1
        have h1 : (fun x => φ x • ((Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) • (B.b i).val x)) =
            fun x => (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) • (φ x • (B.b i).val x) := by
          funext x; rw [smul_comm]
        rw [h1, integral_smul]
      have hcoeff : B.b.repr (D.S (g_st t)) i =
          B.b.repr (V_st t) i * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) := by
        rw [hS_repr, B.b.repr.apply_symm_apply, B.b.repr.apply_symm_apply,
          semigroupLp_apply, semigroupLp_apply]
        change (((2 + B.d i : ℝ) : ℂ)⁻¹) * ((Real.exp (-α i * max t 0) : ℂ) *
            (((2 + B.d i : ℝ) : ℂ) * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) * c i)) =
          ((Real.exp (-α i * max t 0) : ℂ) * c i) * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ))
        have hne : ((2 + B.d i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [B.hd_pos i])
        field_simp [hne]
      rw [hLi, hcoeff, smul_smul]
    simp_rw [hterm] at hL_sum
    exact hL_sum.unique hR_sum
  -- 6. Build `U, Z, B : TimeL2 (H2Data Lz)`
  let U_raw : ℝ → H2Data Lz := fun t => if 0 < t then D.jetStokes (f_st t) else 0
  let Z_raw : ℝ → H2Data Lz := fun t => if 0 < t then D.jetStokes (g_st t) else 0
  let M_trans : stateSpace Lz →L[ℂ] H2Data Lz := multJetStokes hL D 0 1 0
  let M_lift : stateSpace Lz →L[ℂ] H2Data Lz := multJetStokes hL D 0 0 1
  let B_raw : ℝ → H2Data Lz := fun t => if 0 < t then M_trans (g_st t) + M_lift (f_st t) else 0
  have hf_cont : ContinuousOn f_st (Ici 0) :=
    B.b.repr.symm.continuous.comp_continuousOn (semigroupLp_continuousOn α (fun i => (hα_pos i).le) w_f)
  have hg_cont : ContinuousOn g_st (Ici 0) :=
    B.b.repr.symm.continuous.comp_continuousOn (semigroupLp_continuousOn α (fun i => (hα_pos i).le) w_g)
  have hV_cont : ContinuousOn V₀ (Ici 0) :=
    continuous_subtype_val.comp_continuousOn
      (B.b.repr.symm.continuous.comp_continuousOn (semigroupLp_continuousOn α (fun i => (hα_pos i).le) w_V))
  have hU_mem : MemLp U_raw 2 volume :=
    memLp_pos_exp (D.jetStokes.continuous.comp_continuousOn hf_cont) (c := 1 / 2) (by norm_num)
      (mul_nonneg D.hK_st (norm_nonneg w_f)) fun t ht => by
        calc ‖D.jetStokes (f_st t)‖ = normH2Pipe Lz (D.S (f_st t)).val := D.hjet_norm _
          _ ≤ D.K_st * ‖f_st t‖ := (D.hS_H2 _).2
          _ = D.K_st * ‖semigroupLp α (fun i => (hα_pos i).le) w_f t‖ := by rw [B.b.repr.symm.norm_map]
          _ ≤ D.K_st * (Real.exp (-(1 / 2) * t) * ‖w_f‖) :=
              mul_le_mul_of_nonneg_left (semigroupLp_norm_le α _ w_f hα_half ht) D.hK_st
          _ = D.K_st * ‖w_f‖ * Real.exp (-(1 / 2) * t) := by ring
  have hZ_mem : MemLp Z_raw 2 volume :=
    memLp_pos_exp (D.jetStokes.continuous.comp_continuousOn hg_cont) (c := 1 / 2) (by norm_num)
      (mul_nonneg D.hK_st (norm_nonneg w_g)) fun t ht => by
        calc ‖D.jetStokes (g_st t)‖ = normH2Pipe Lz (D.S (g_st t)).val := D.hjet_norm _
          _ ≤ D.K_st * ‖g_st t‖ := (D.hS_H2 _).2
          _ = D.K_st * ‖semigroupLp α (fun i => (hα_pos i).le) w_g t‖ := by rw [B.b.repr.symm.norm_map]
          _ ≤ D.K_st * (Real.exp (-(1 / 2) * t) * ‖w_g‖) :=
              mul_le_mul_of_nonneg_left (semigroupLp_norm_le α _ w_g hα_half ht) D.hK_st
          _ = D.K_st * ‖w_g‖ * Real.exp (-(1 / 2) * t) := by ring
  have hB_pt (t : ℝ) : ‖B_raw t‖ ≤ 80 * (‖U_raw t‖ + ‖Z_raw t‖) := by
    by_cases ht : 0 < t
    · simp only [B_raw, U_raw, Z_raw, ite_eq_left ht]
      have h1 : ‖M_trans (g_st t)‖ ≤ 40 * ‖D.jetStokes (g_st t)‖ := by
        simpa using multJetStokes_norm_le hL D 0 1 0 (g_st t)
      have h2 : ‖M_lift (f_st t)‖ ≤ 80 * ‖D.jetStokes (f_st t)‖ := by
        calc ‖M_lift (f_st t)‖
            ≤ 40 * (‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + 2 * ‖(1 : ℂ)‖) * ‖D.jetStokes (f_st t)‖ :=
              multJetStokes_norm_le hL D 0 0 1 (f_st t)
          _ = 80 * ‖D.jetStokes (f_st t)‖ := by norm_num
      linarith only [norm_add_le (M_trans (g_st t)) (M_lift (f_st t)), h1, h2,
        norm_nonneg (D.jetStokes (g_st t)), norm_nonneg (D.jetStokes (f_st t))]
    · simp [B_raw, U_raw, Z_raw, ht]
  have hB_mem : MemLp B_raw 2 volume := by
    have hcont : ContinuousOn (fun t => M_trans (g_st t) + M_lift (f_st t)) (Ici 0) :=
      (M_trans.continuous.comp_continuousOn hg_cont).add (M_lift.continuous.comp_continuousOn hf_cont)
    have hKst_nn := D.hK_st
    refine memLp_pos_exp hcont (c := 1 / 2) (by norm_num)
      (by positivity : 0 ≤ 80 * (D.K_st * ‖w_f‖ + D.K_st * ‖w_g‖)) fun t ht => ?_
    have h1 : ‖M_trans (g_st t) + M_lift (f_st t)‖ ≤
        80 * (‖D.jetStokes (f_st t)‖ + ‖D.jetStokes (g_st t)‖) := by
      have hm1 : ‖M_trans (g_st t)‖ ≤ 40 * ‖D.jetStokes (g_st t)‖ := by
        simpa using multJetStokes_norm_le hL D 0 1 0 (g_st t)
      have hm2 : ‖M_lift (f_st t)‖ ≤ 80 * ‖D.jetStokes (f_st t)‖ := by
        calc ‖M_lift (f_st t)‖
            ≤ 40 * (‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + 2 * ‖(1 : ℂ)‖) * ‖D.jetStokes (f_st t)‖ :=
              multJetStokes_norm_le hL D 0 0 1 (f_st t)
          _ = 80 * ‖D.jetStokes (f_st t)‖ := by norm_num
      linarith only [norm_add_le (M_trans (g_st t)) (M_lift (f_st t)), hm1, hm2,
        norm_nonneg (D.jetStokes (g_st t))]
    have hf_b : ‖D.jetStokes (f_st t)‖ ≤ D.K_st * ‖w_f‖ * Real.exp (-(1 / 2) * t) := by
      rw [D.hjet_norm]
      calc normH2Pipe Lz (D.S (f_st t)).val ≤ D.K_st * ‖f_st t‖ := (D.hS_H2 _).2
        _ = D.K_st * ‖semigroupLp α (fun i => (hα_pos i).le) w_f t‖ := by rw [B.b.repr.symm.norm_map]
        _ ≤ D.K_st * (Real.exp (-(1 / 2) * t) * ‖w_f‖) :=
            mul_le_mul_of_nonneg_left (semigroupLp_norm_le α _ w_f hα_half ht) D.hK_st
        _ = _ := by ring
    have hg_b : ‖D.jetStokes (g_st t)‖ ≤ D.K_st * ‖w_g‖ * Real.exp (-(1 / 2) * t) := by
      rw [D.hjet_norm]
      calc normH2Pipe Lz (D.S (g_st t)).val ≤ D.K_st * ‖g_st t‖ := (D.hS_H2 _).2
        _ = D.K_st * ‖semigroupLp α (fun i => (hα_pos i).le) w_g t‖ := by rw [B.b.repr.symm.norm_map]
        _ ≤ D.K_st * (Real.exp (-(1 / 2) * t) * ‖w_g‖) :=
            mul_le_mul_of_nonneg_left (semigroupLp_norm_le α _ w_g hα_half ht) D.hK_st
        _ = _ := by ring
    linarith only [h1, hf_b, hg_b]
  let U_sig : TimeL2 (H2Data Lz) := hU_mem.toLp U_raw
  let Z_sig : TimeL2 (H2Data Lz) := hZ_mem.toLp Z_raw
  let B_sig : TimeL2 (H2Data Lz) := hB_mem.toLp B_raw
  -- 7. Verify `‖B_sig‖ ≤ K * (‖U_sig‖ + ‖Z_sig‖)`
  have hB_norm : ‖B_sig‖ ≤ K * (‖U_sig‖ + ‖Z_sig‖) := by
    have h80 : ‖B_sig‖ ≤ 80 * (‖U_sig‖ + ‖Z_sig‖) := by
      have h1 : eLpNorm B_sig 2 volume ≤ ENNReal.ofReal 80 * (eLpNorm U_sig 2 volume + eLpNorm Z_sig 2 volume) := by
        calc eLpNorm B_sig 2 volume
            ≤ eLpNorm (fun t => (80 : ℝ) * (‖U_sig t‖ + ‖Z_sig t‖)) 2 volume := by
              refine eLpNorm_mono_ae (Lp.aestronglyMeasurable B_sig) ?_
              filter_upwards [hB_mem.coeFn_toLp, hU_mem.coeFn_toLp, hZ_mem.coeFn_toLp] with t hB hU hZ
              rw [hB, hU, hZ, Real.norm_of_nonneg (by positivity)]; exact hB_pt t
          _ = ENNReal.ofReal 80 * eLpNorm (fun t => ‖U_sig t‖ + ‖Z_sig t‖) 2 volume := by
              have he : (fun t => (80 : ℝ) * (‖U_sig t‖ + ‖Z_sig t‖)) =
                  (80 : ℝ) • fun t => ‖U_sig t‖ + ‖Z_sig t‖ := rfl
              rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num)]
          _ ≤ ENNReal.ofReal 80 * (eLpNorm (fun t => ‖U_sig t‖) 2 volume +
                eLpNorm (fun t => ‖Z_sig t‖) 2 volume) := by
              gcongr
              exact eLpNorm_add_le (f := fun t => ‖U_sig t‖) (g := fun t => ‖Z_sig t‖) (by norm_num)
          _ = ENNReal.ofReal 80 * (eLpNorm U_sig 2 volume + eLpNorm Z_sig 2 volume) := by
              rw [eLpNorm_norm _ (Lp.aestronglyMeasurable U_sig), eLpNorm_norm _ (Lp.aestronglyMeasurable Z_sig)]
      have hfin : ENNReal.ofReal 80 * (eLpNorm U_sig 2 volume + eLpNorm Z_sig 2 volume) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr ⟨(Lp.memLp U_sig).ne, (Lp.memLp Z_sig).ne⟩)
      have h2 := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_add (Lp.memLp U_sig).ne (Lp.memLp Z_sig).ne] at h2
      simpa only [Lp.norm_def] using h2
    exact h80.trans (mul_le_mul_of_nonneg_right hK_80 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  -- 8. Verify `HeatOrbit Lz ν μ u V₀ U_sig Z_sig B_sig`
  have hHeatOrbit : HeatOrbit Lz ν μ u V₀ U_sig Z_sig B_sig := by
    refine ⟨hV_cont, ?_, ?_, ?_⟩
    · have hV0_eq : V₀ 0 = v₀.val := by
        dsimp only [V₀, V_st]; rw [semigroupLp_zero, B.b.repr.symm_apply_apply]
      rw [hV0_eq]; exact hv0_ae_u0
    · intro t ht
      have hV_deriv : HasDerivAt V₀ (D_st t).val t := by
        let L_emb : (lp (fun _ : B.ι => ℂ) 2) →L[ℝ] PipeVelocity Lz :=
          ((stateSpace Lz).subtypeL.comp
            B.b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
        exact L_emb.hasFDerivAt.comp_hasDerivAt t (semigroupLp_hasDerivAt α hα_pos w_V w_D (fun _ => rfl) ht)
      have hdom_V : InDomainLnu Lz (V₀ t) := by
        dsimp only [V₀]; rw [← hS_fst t]; exact (D.hS_H2 (f_st t)).1
      have hH_V : InHPipeC Lz (V₀ t) :=
        (state_iff hL (ae_of_all _ fun _ => rfl)).mp (V_st t).2
      refine ⟨hV_deriv.differentiableAt, hdom_V, hH_V, ?_⟩
      obtain ⟨w, hw, hSw⟩ := D.hS_sol (f_st t)
      obtain ⟨hdw, _, _, _, _, q, hqH1, hqPer, hqEq⟩ := hw
      have hVw : ∀ᵐ x ∂pipeMeasure Lz, V₀ t x = w x := by
        dsimp only [V₀]; rw [← hS_fst t]; exact hSw
      have hlap_Vw : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz (V₀ t) x = weakLapPipe Lz w x := by
        have h1 (j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz j (V₀ t) x = weakDerivPipe Lz j w x :=
          weak_unique hL (hdom_V.1.1.weak j)
            (weak_congr (hdw.1.1.weak j) (hVw.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
        have h2 (j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
            weakDerivPipe Lz j (weakDerivPipe Lz j (V₀ t)) x = weakDerivPipe Lz j (weakDerivPipe Lz j w) x :=
          weak_unique hL ((hdom_V.1.2 j).weak j)
            (weak_congr ((hdw.1.2 j).weak j) ((h1 j).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
        filter_upwards [ae_all_iff.mpr h2] with x hx
        unfold weakLapPipe; exact Finset.sum_congr rfl fun j _ => hx j
      let p : Space3 → ℂ := (ν : ℂ) • q
      have hpH1 : InH1Pipe Lz p := by
        simpa only [zero_smul, add_zero] using hqH1.mix hqH1 (ν : ℂ) 0
      have hpPer : IsAxialPeriodic Lz p := fun x => by simp [p, hqPer x]
      have hpGrad : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz p x = (ν : ℂ) • weakGradPipeC Lz q x := by
        filter_upwards [grad_mix hL hqH1 hqH1 (ν : ℂ) 0] with x hx
        simpa only [zero_smul, add_zero] using hx
      refine ⟨p, hpH1, hpPer, ?_⟩
      have hD_ae : ∀ᵐ x ∂pipeMeasure Lz, deriv V₀ t x =
          ((μ - 1 + 2 * ν : ℝ) : ℂ) • V₀ t x - (ν : ℂ) • (f_st t).val x := by
        rw [hV_deriv.deriv]
        have heq : (D_st t).val =
            ((μ - 1 + 2 * ν : ℝ) : ℂ) • (V_st t).val - (ν : ℂ) • (f_st t).val := by
          rw [hD_rel t]; rfl
        rw [heq]
        filter_upwards [Lp.coeFn_sub (((μ - 1 + 2 * ν : ℝ) : ℂ) • (V_st t).val) ((ν : ℂ) • (f_st t).val),
          Lp.coeFn_smul ((μ - 1 + 2 * ν : ℝ) : ℂ) (V_st t).val,
          Lp.coeFn_smul (ν : ℂ) (f_st t).val] with x e1 e2 e3
        rw [e1, Pi.sub_apply, e2, e3]; rfl
      filter_upwards [hD_ae, hqEq, hVw, hlap_Vw, hpGrad] with x e1 e2 e3 e4 e5
      rw [e1, e4, e5]
      have hsc := congrArg ((ν : ℂ) • ·) e2
      simp only [smul_add, smul_sub, Complex.ofReal_one, one_smul] at hsc
      rw [← hsc, ← e3]
      change ((μ - 1 + 2 * ν : ℝ) : ℂ) • V₀ t x -
          ((ν : ℂ) • ((2 : ℂ) • V₀ t x) - (ν : ℂ) • weakLapPipe Lz w x + (ν : ℂ) • weakGradPipeC Lz q x) -
          (ν : ℂ) • weakLapPipe Lz w x + (ν : ℂ) • weakGradPipeC Lz q x = (μ - 1) • V₀ t x
      rw [← Complex.coe_smul (μ - 1) (V₀ t x)]
      push_cast; module
    · filter_upwards [hU_mem.coeFn_toLp, hZ_mem.coeFn_toLp, hB_mem.coeFn_toLp] with t hUt hZt hBt
      by_cases ht : 0 < t
      · rw [ite_eq_left ht]
        rw [hUt, hZt, hBt]
        simp only [U_raw, Z_raw, B_raw, ite_eq_left ht]
        have hV_dom : InDomainLnu Lz (V₀ t) := by
          dsimp only [V₀]; rw [← hS_fst t]; exact (D.hS_H2 (f_st t)).1
        have hV_inH : InHPipeC Lz (V₀ t) :=
          (state_iff hL (ae_of_all _ fun _ => rfl)).mp (V_st t).2
        have hdz_eq : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz 2 (V₀ t) x = (D.S (g_st t)).val x :=
          weak_unique hL (hV_dom.1.1.weak 2) (hdz_V t)
        have hdz_H2 : InH2Pipe Lz (weakDerivPipe Lz 2 (V₀ t)) :=
          (D.hS_H2 (g_st t)).1.1.congr_ae hL (hdz_eq.mono fun _ h => h.symm)
        have hB_jet : JetData Lz (M_trans (g_st t) + M_lift (f_st t)) :=
          (jetSpace Lz).add_mem (multJetStokes_jetData hL D 0 1 0 (g_st t))
            (multJetStokes_jetData hL D 0 0 1 (f_st t))
        have hB_H2 : InH2Pipe Lz ((M_trans (g_st t) + M_lift (f_st t)) none) :=
          hB_jet.regular hL
        have hB_drift : ∀ᵐ x ∂pipeMeasure Lz,
            (M_trans (g_st t) + M_lift (f_st t)) none x = driftField Lz (V₀ t) x := by
          filter_upwards [Lp.coeFn_add (M_trans (g_st t) none) (M_lift (f_st t) none),
            multJetStokes_ae hL D 0 1 0 (g_st t) none, multJetStokes_ae hL D 0 0 1 (f_st t) none,
            hdz_eq] with x e1 e2 e3 e4
          change (M_trans (g_st t) none + M_lift (f_st t) none) x = _
          rw [e1, Pi.add_apply, e2, e3, weakJet, weakJet]
          simp only [pipeMultiplier, zero_smul, zero_add, one_smul, add_zero, driftField]
          have h5 : D.S (f_st t) = V_st t := hS_fst t
          rw [← e4, h5]; rfl
        have hB_orth : ∀ w, IsSolenoidalPipeC Lz w →
            ∫ x in PipeFund Lz, inner ℂ ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (V₀ t) x +
              mkSpace3C 0 0 (-2 * WfieldC (V₀ t) x) - (M_trans (g_st t) + M_lift (f_st t)) none x) (w x) = 0 := by
          intro w _
          have h0 : ∀ᵐ x ∂pipeMeasure Lz,
              inner ℂ ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (V₀ t) x +
                mkSpace3C 0 0 (-2 * WfieldC (V₀ t) x) - (M_trans (g_st t) + M_lift (f_st t)) none x) (w x) = 0 :=
            hB_drift.mono fun x hx => by
              change inner ℂ (driftField Lz (V₀ t) x - (M_trans (g_st t) + M_lift (f_st t)) none x) (w x) = 0
              rw [hx, sub_self, inner_zero_left]
          exact integral_eq_zero_of_ae h0
        have hB_mean : ∀ᵐ x ∂pipeMeasure Lz,
            axialMeanC Lz ((M_trans (g_st t) + M_lift (f_st t)) none) x = 0 := by
          have hmf : (M_trans (g_st t) + M_lift (f_st t)) none ∈ meanFree Lz :=
            (meanFree_iff hL hB_drift).mpr (drift_mean hL hV_dom hV_inH)
          exact (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp hmf
        refine ⟨hB_orth, hB_mean, hdz_H2, hB_H2, fun k => ?_⟩
        have hU_k : ∀ᵐ x ∂pipeMeasure Lz, D.jetStokes (f_st t) k x = weakJet Lz (V₀ t) k x := by
          dsimp only [V₀]; rw [← hS_fst t]; exact D.hjet_ae (f_st t) k
        have hZ_k : ∀ᵐ x ∂pipeMeasure Lz,
            D.jetStokes (g_st t) k x = weakJet Lz (weakDerivPipe Lz 2 (V₀ t)) k x := by
          have hwk_eq : ∀ᵐ x ∂pipeMeasure Lz,
              weakJet Lz (D.S (g_st t)).val k x = weakJet Lz (weakDerivPipe Lz 2 (V₀ t)) k x := by
            rcases k with _ | ⟨i, _ | j⟩
            · exact hdz_eq.mono fun _ h => h.symm
            · exact weak_unique hL ((D.hS_H2 (g_st t)).1.1.1.weak i)
                (weak_congr (hdz_H2.1.weak i) hdz_eq (ae_of_all _ fun _ => rfl))
            · have hj := weak_unique hL ((D.hS_H2 (g_st t)).1.1.1.weak j)
                (weak_congr (hdz_H2.1.weak j) hdz_eq (ae_of_all _ fun _ => rfl))
              exact weak_unique hL (((D.hS_H2 (g_st t)).1.1.2 j).weak i)
                (weak_congr ((hdz_H2.2 j).weak i) (hj.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
          filter_upwards [D.hjet_ae (g_st t) k, hwk_eq] with x e1 e2 using e1.trans e2
        have hB_k : ∀ᵐ x ∂pipeMeasure Lz,
            (M_trans (g_st t) + M_lift (f_st t)) k x =
            weakJet Lz ((M_trans (g_st t) + M_lift (f_st t)) none) k x := by
          rcases k with _ | ⟨i, _ | j⟩
          · exact ae_of_all _ fun _ => rfl
          · exact weak_unique hL (hB_jet.1 i) (hB_H2.1.weak i)
          · have hj := weak_unique hL (hB_jet.1 j) (hB_H2.1.weak j)
            exact weak_unique hL
              (weak_congr (hB_jet.2 i j) hj (ae_of_all _ fun _ => rfl))
              ((hB_H2.2 j).weak i)
        filter_upwards [hU_k, hZ_k, hB_k] with x e1 e2 e3 using ⟨e1, e2, e3⟩
      · rw [ite_eq_right ht, hUt, hZt, hBt]
        simp [U_raw, Z_raw, B_raw, ht]
  -- 9. Verify `DampedGraph` for `U_sig` and `Z_sig`
  have hDamp_U : DampedGraph ν μ K (normH3Pipe Lz u₀) (fun t => ‖U_sig t‖) := by
    refine build_damped_graph hν hμ1 (by linarith only [hK_1])
      (mul_nonneg (by linarith only [hK_1]) (normH3Pipe_nonneg _ _))
      B.hd_pos hU_bessel.1 ?_ ?_
    · calc ∑' i, (B.d i * ‖c i‖) ^ 2 ≤ 3 * normH3Pipe Lz u₀ ^ 2 := hU_bessel.2
        _ = (Real.sqrt 3 * normH3Pipe Lz u₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
        _ ≤ (K * normH3Pipe Lz u₀) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (normH3Pipe_nonneg _ _))
              (mul_le_mul_of_nonneg_right hK_sqrt3 (normH3Pipe_nonneg _ _)) 2
    · filter_upwards [hU_mem.coeFn_toLp] with t hUt
      rw [hUt]
      refine ⟨fun ht => by simp [U_raw, not_lt.mpr ht], fun ht => ?_⟩
      simp only [U_raw, ite_eq_left ht]
      have h1 : ‖D.jetStokes (f_st t)‖ ≤ D.K_st * ‖f_st t‖ := by
        rw [D.hjet_norm]; exact (D.hS_H2 _).2
      have h2 : ‖f_st t‖ ^ 2 ≤ κ_L ^ 2 * ∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2 := by
        rw [B.b.repr.symm.norm_map, lp2_norm_sq, ← tsum_mul_left]
        have hs_rhs : Summable (fun i : B.ι => (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2) := by
          refine hU_bessel.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun i => ?_
          rw [mul_pow]
          have hle1 : Real.exp ((μ - 1 - ν * B.d i) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [B.hd_pos i, hν, hμ1]) ht.le)
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [Real.exp_pos ((μ - 1 - ν * B.d i) * t), hle1])
        refine Summable.tsum_le_tsum (fun i => ?_) (lp2_summable_sq _) (hs_rhs.mul_left _)
        rw [semigroupLp_apply, max_eq_left ht.le]
        have h2d_nn : 0 ≤ 2 + B.d i := by linarith [B.hd_pos i]
        change ‖(Real.exp (-α i * t) : ℂ) * (((2 + B.d i : ℝ) : ℂ) * c i)‖ ^ 2 ≤ _
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg h2d_nn]
        have hexp_eq : -α i * t = (μ - 1 - ν * B.d i) * t := by dsimp only [α]; ring
        rw [hexp_eq]
        have hle : Real.exp ((μ - 1 - ν * B.d i) * t) * ((2 + B.d i) * ‖c i‖) ≤
            κ_L * (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) := by
          have h3 : (2 + B.d i) * ‖c i‖ ≤ κ_L * (B.d i * ‖c i‖) := by
            nlinarith [h2d_le i, norm_nonneg (c i)]
          have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos ((μ - 1 - ν * B.d i) * t)).le
          linarith only [h4]
        exact (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (mul_nonneg h2d_nn (norm_nonneg _))) hle 2).trans_eq
          (mul_pow _ _ _)
      have h3 : ‖f_st t‖ ≤ κ_L * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2) :=
        (Real.le_sqrt_of_sq_le h2).trans_eq (by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ_pos.le])
      calc ‖D.jetStokes (f_st t)‖ ≤ D.K_st * ‖f_st t‖ := h1
        _ ≤ (D.K_st * κ_L) * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 D.hK_st
        _ ≤ K * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2) :=
            mul_le_mul_of_nonneg_right hK_st_κ (Real.sqrt_nonneg _)
  have hDamp_Z : DampedGraph ν μ K (normH3Pipe Lz u₀) (fun t => ‖Z_sig t‖) := by
    refine build_damped_graph hν hμ1 (by linarith only [hK_1])
      (mul_nonneg (by linarith only [hK_1]) (normH3Pipe_nonneg _ _))
      B.hd_pos hZ_bessel.1 ?_ ?_
    · calc ∑' i, (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) ^ 2 ≤ 3 * normH3Pipe Lz u₀ ^ 2 := hZ_bessel.2
        _ = (Real.sqrt 3 * normH3Pipe Lz u₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
        _ ≤ (K * normH3Pipe Lz u₀) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (normH3Pipe_nonneg _ _))
              (mul_le_mul_of_nonneg_right hK_sqrt3 (normH3Pipe_nonneg _ _)) 2
    · filter_upwards [hZ_mem.coeFn_toLp] with t hZt
      rw [hZt]
      refine ⟨fun ht => by simp [Z_raw, not_lt.mpr ht], fun ht => ?_⟩
      simp only [Z_raw, ite_eq_left ht]
      have h1 : ‖D.jetStokes (g_st t)‖ ≤ D.K_st * ‖g_st t‖ := by
        rw [D.hjet_norm]; exact (D.hS_H2 _).2
      have h2 : ‖g_st t‖ ^ 2 ≤
          κ_L ^ 2 * ∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2 := by
        rw [B.b.repr.symm.norm_map, lp2_norm_sq, ← tsum_mul_left]
        have hs_rhs : Summable (fun i : B.ι =>
            (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2) := by
          refine hZ_bessel.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun i => ?_
          rw [mul_pow]
          have hle1 : Real.exp ((μ - 1 - ν * B.d i) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [B.hd_pos i, hν, hμ1]) ht.le)
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [Real.exp_pos ((μ - 1 - ν * B.d i) * t), hle1])
        refine Summable.tsum_le_tsum (fun i => ?_) (lp2_summable_sq _) (hs_rhs.mul_left _)
        rw [semigroupLp_apply, max_eq_left ht.le]
        have h2d_nn : 0 ≤ 2 + B.d i := by linarith [B.hd_pos i]
        change ‖(Real.exp (-α i * t) : ℂ) *
            (((2 + B.d i : ℝ) : ℂ) * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) * c i)‖ ^ 2 ≤ _
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg h2d_nn,
          Real.norm_eq_abs]
        have hexp_eq : -α i * t = (μ - 1 - ν * B.d i) * t := by dsimp only [α]; ring
        rw [hexp_eq]
        have hle : Real.exp ((μ - 1 - ν * B.d i) * t) * ((2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖) ≤
            κ_L * (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) := by
          have h3 : (2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖ ≤
              κ_L * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) := by
            calc (2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖
                ≤ (κ_L * B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖ := by gcongr; exact h2d_le i
              _ = κ_L * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) := by ring
          have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos ((μ - 1 - ν * B.d i) * t)).le
          linarith only [h4]
        exact (pow_le_pow_left₀
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg h2d_nn (abs_nonneg _)) (norm_nonneg _)))
          hle 2).trans_eq (mul_pow _ _ _)
      have h3 : ‖g_st t‖ ≤
          κ_L * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2) :=
        (Real.le_sqrt_of_sq_le h2).trans_eq (by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ_pos.le])
      calc ‖D.jetStokes (g_st t)‖ ≤ D.K_st * ‖g_st t‖ := h1
        _ ≤ (D.K_st * κ_L) * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 D.hK_st
        _ ≤ K * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2) :=
            mul_le_mul_of_nonneg_right hK_st_κ (Real.sqrt_nonneg _)
  exact ⟨V₀, U_sig, Z_sig, B_sig, hHeatOrbit, hDamp_U, hDamp_Z, hB_norm⟩

private lemma scalar_weakDeriv_ae {Lz : ℝ} (i : Fin 3) {f g : Space3 → ℂ}
    (h : ∀ᵐ x ∂pipeMeasure Lz, f x = g x) :
    weakDerivPipe Lz i f = weakDerivPipe Lz i g := by
  have heq : (fun d => HasWeakDerivPipe Lz i f d) = (fun d => HasWeakDerivPipe Lz i g d) := by
    funext d
    exact propext ⟨fun hd => weak_congr hd h (ae_of_all _ fun _ => rfl),
      fun hd => weak_congr hd (h.mono fun _ e => e.symm) (ae_of_all _ fun _ => rfl)⟩
  unfold weakDerivPipe; simp_rw [heq]

/-- Derive `HeatResponse` for H³ data from `LinearInputs`, a driven solution,
the L² resolvent bounds in `hres2` and the forcing representatives in `jetSlices`. -/
theorem build_heat_response {ν μ T Tmax M N : ℝ} {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hu3 : InH3Pipe Lz u₀) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hcar : CarrierSmooth Tmax carrier) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (Lp Space3 2 (pipeMeasure Lz))}
    (hjets : jetSlices Lz T (forcingField Lz μ carrier) F dF) :
    let fl : ℝ → Space3 → Space3C := fun t x => realToComplex (fluctuation Lz μ t (u t) x)
    HeatResponse u Lz ν μ T (heatConst Lz hL HL) (normH3Pipe Lz u₀)
      (timeL2 T (fun t => normL2Pipe Lz (compR_C (fl t))))
      (timeL2 T (fun t => normL2Pipe Lz (fl t)))
      (∑' p : ℤ × ℤ, ∫ t in Set.Ioo (0 : ℝ) T,
        radL2Norm (modeHatR Lz (fl t) p.1 p.2) * radL2Norm (modeHatZ Lz (fl t) p.1 p.2))
      (timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))) +
       timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t))))) F := by
  intro fl
  let K : ℝ := heatK Lz hL HL
  have hK_80 : 80 ≤ K := le_max_left _ _
  have hK_1 : 1 ≤ K := by linarith only [hK_80]
  have hK_vol : (2 * Real.pi * Lz)⁻¹ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge : 32 * K ^ 6 ≤ heatConst Lz hL HL :=
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  obtain ⟨V₀, U_sig, Z_sig, B_sig, hHeatOrbit, hDamp_U, hDamp_Z, hB_norm⟩ :=
    build_stokes_heat_orbit (u := u) HL hν hμ hμ1 hu3 (hs.2.1 0 le_rfl hs.1) hs.2.2.1
  -- 10. Build forced orbit `(Y, X, H_none)` via `build_forced_orbit` and lift `H := negComplexJetCLM.compLp F`
  let projNone : PipeJet Lz →L[ℝ] Lp Space3 2 (pipeMeasure Lz) :=
    PiLp.proj 2 (fun _ : JetIndex => Lp Space3 2 (pipeMeasure Lz)) none
  let F_none : TimeL2 (Lp Space3 2 (pipeMeasure Lz)) := projNone.compLp F
  have hF_none : ∀ᵐ s : ℝ, if s ∈ Ioo (0 : ℝ) T then
      ∀ᵐ x ∂pipeMeasure Lz, F_none s x = nonZeroAxialR Lz (weightedConvection μ s (carrier s)) x
    else F_none s = 0 := by
    filter_upwards [hjets, projNone.coeFn_compLp F] with s hs_j hs_p
    rw [hs_p]
    split_ifs with hm
    · rw [ite_eq_left hm] at hs_j
      exact hs_j.1 none
    · rw [ite_eq_right hm] at hs_j
      rw [hs_j.1]; rfl
  obtain ⟨Y, X, H_none, hY0_ae, _, hfields_none, horb_none⟩ :=
    Driven.build_forced_orbit HL hν hμ hμ1 hres2 hs hcar hT F_none hF_none
  let H_sig : TimeL2 (H2Data Lz) := (negComplexJetCLM Lz).compLp F
  have hH_ae : ∀ᵐ t : ℝ, ∀ k, ∀ᵐ x ∂pipeMeasure Lz, H_sig t k x = -realToComplex (F t k x) := by
    filter_upwards [(negComplexJetCLM Lz).coeFn_compLp F] with t ht k
    rw [ht]; exact negComplexJetCLM_ae Lz (F t) k
  have hH_eq_none : ∀ᵐ t : ℝ, H_sig t none = H_none t := by
    filter_upwards [hH_ae, hfields_none, projNone.coeFn_compLp F] with t hHt hf hp
    apply Lp.ext
    filter_upwards [hHt none, hf.2] with x h1 h2
    rw [h1, h2, hp]; rfl
  have hY0_eq_V0 : Y 0 = V₀ 0 := by
    apply Lp.ext
    filter_upwards [hY0_ae, hHeatOrbit.2.1] with x h1 h2 using h1.trans h2.symm
  have hForcedOrbit : ForcedOrbit Lz ν μ T Y X (fun t => H_sig t none) := by
    obtain ⟨hc, hd, hi, hpe⟩ := horb_none
    refine ⟨hc, hd, hi, ?_⟩
    filter_upwards [hpe, hH_eq_none] with s hs_e hs_H
    rw [hs_H]; exact hs_e
  have hForcedFields : ForcedFields Lz μ T u (fun t => F t none) X (fun t => H_sig t none) := by
    filter_upwards [hfields_none, hH_ae] with s hf hHs
    exact ⟨hf.1, hHs none⟩
  -- 11. Match `Vr, V, Prod, Dz` between `fl` and `X` on `(0, T)`
  have hVr_eq : timeL2 T (fun t => normL2Pipe Lz (compR_C (fl t))) =
      timeL2 T (fun t => normL2Pipe Lz (compR_C (X t))) := by
    unfold timeL2 timeLp; congr 1
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
    exact (norm_congr ((hf.1 ht).mono fun x hx => by unfold compR_C WfieldC; rw [hx])).symm
  have hV_eq : timeL2 T (fun t => normL2Pipe Lz (fl t)) = localNorm T X := by
    unfold localNorm timeL2 timeLp; congr 1
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
    exact (pipe_norm_ae (hf.1 ht)).symm
  have hProd_eq :
      (∑' p : ℤ × ℤ, ∫ t in Set.Ioo (0 : ℝ) T,
        radL2Norm (modeHatR Lz (fl t) p.1 p.2) * radL2Norm (modeHatZ Lz (fl t) p.1 p.2)) =
      ∑' p : ℤ × ℤ, ∫ t in Set.Ioo (0 : ℝ) T,
        radL2Norm (modeHatR Lz (X t) p.1 p.2) * radL2Norm (modeHatZ Lz (X t) p.1 p.2) := by
    obtain ⟨R₀, hR₀⟩ := radial_map Lz
    obtain ⟨Z₀, hZ₀⟩ := axial_map Lz
    obtain ⟨Q, hQ⟩ := mode_maps hL
    congr 1; funext p
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
    have hR_m : radL2Norm (modeHatR Lz (fl t) p.1 p.2) = radL2Norm (modeHatR Lz (X t) p.1 p.2) :=
      ((mode_value hR₀ hQ (hf.1 ht) p).1).symm.trans (mode_value hR₀ hQ (ae_of_all _ fun _ => rfl) p).1
    have hZ_m : radL2Norm (modeHatZ Lz (fl t) p.1 p.2) = radL2Norm (modeHatZ Lz (X t) p.1 p.2) :=
      ((mode_value hZ₀ hQ (hf.1 ht) p).2).symm.trans (mode_value hZ₀ hQ (ae_of_all _ fun _ => rfl) p).2
    rw [hR_m, hZ_m]
  have hDz_eq :
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))) +
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t)))) =
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (X t)))) +
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (X t)))) := by
    congr 1
    · unfold timeL2 timeLp; congr 1
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
      have hR_ae : ∀ᵐ x ∂pipeMeasure Lz, compR_C (fl t) x = compR_C (X t) x :=
        (hf.1 ht).mono fun x hx => by unfold compR_C WfieldC; rw [hx]
      rw [scalar_weakDeriv_ae 2 hR_ae]
    · unfold timeL2 timeLp; congr 1
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
      have hZ_ae : ∀ᵐ x ∂pipeMeasure Lz, compZ_C (fl t) x = compZ_C (X t) x :=
        (hf.1 ht).mono fun x hx => by unfold compZ_C; rw [hx]
      rw [scalar_weakDeriv_ae 2 hZ_ae]
  exact ⟨K, V₀, Y, X, H_sig, U_sig, Z_sig, B_sig, hK_1, hK_vol, hC_ge,
    hHeatOrbit, hY0_eq_V0, hForcedOrbit, hForcedFields, hH_ae,
    hDamp_U, hDamp_Z, hB_norm, hVr_eq, hV_eq, hProd_eq, hDz_eq⟩

end HeatResponseProof

end Driven
end PipePoiseuille
