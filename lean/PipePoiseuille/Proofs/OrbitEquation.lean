-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.WeakGreen
public import PipePoiseuille.Proofs.OrbitGrowth
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The unweighted orbit identity from the evolution equation

Regard the given strong time difference quotients as derivatives of an
L²-valued function. Testing the equation against the solution then leaves
only the dissipative term and the radial–axial interaction.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology

theorem strong_orbit_deriv {Lz t : ℝ} (ht : 0 < t)
    {u : ℝ → Space3 → Space3C} {v : Space3 → Space3C}
    {U : ℝ → PipeVelocity Lz} {V : PipeVelocity Lz}
    (hU : ∀ s : ℝ, 0 ≤ s → ∀ᵐ x ∂pipeMeasure Lz, U s x = u s x)
    (hV : ∀ᵐ x ∂pipeMeasure Lz, V x = v x)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < |h| → |h| < δ → 0 ≤ t + h →
      normL2Pipe Lz (fun x => (h⁻¹ : ℝ) • (u (t + h) x - u t x) - v x) < ε) :
    HasDerivAt U V t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hl⟩ := hd ε hε
  refine ⟨min δ t, lt_min hδ ht, ?_⟩
  intro h hh hh0
  rw [Real.dist_eq,sub_zero] at hh0
  have hpos : 0 < |h| := abs_pos.mpr hh
  have hth : 0 ≤ t + h := by linarith only [(abs_lt.mp (lt_min_iff.mp hh0).2).1]
  have he : ∀ᵐ x ∂pipeMeasure Lz, (h⁻¹ • (U (t + h) - U t) - V) x =
      h⁻¹ • (u (t + h) x - u t x) - v x := by
    filter_upwards [hU (t + h) hth,hU t ht.le,hV,Lp.coeFn_sub (U (t + h)) (U t),
      Lp.coeFn_smul h⁻¹ (U (t + h) - U t),Lp.coeFn_sub (h⁻¹ • (U (t + h) - U t)) V]
      with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [h₆,Pi.sub_apply,h₅,Pi.smul_apply,h₄,h₁,h₂,h₃]
  rw [dist_eq_norm,pipe_norm_ae (f := fun x => h⁻¹ • (u (t + h) x - u t x) - v x) he]
  exact hl h hpos (lt_min_iff.mp hh0).1 hth

theorem differentiate_orbit {Lz t : ℝ} (ht : 0 < t)
    {u : ℝ → Space3 → Space3C} {v : Space3 → Space3C}
    (hm : ∀ s : ℝ, 0 ≤ s → MemLp (u s) 2 (pipeMeasure Lz))
    (hv : MemLp v 2 (pipeMeasure Lz))
    (hd : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < |h| → |h| < δ → 0 ≤ t + h →
      normL2Pipe Lz (fun x => (h⁻¹ : ℝ) • (u (t + h) x - u t x) - v x) < ε) :
    HasDerivAt (fun r => normL2Pipe Lz (u r) ^ 2)
      (2 * (∫ x, inner ℝ (u t x) (v x) ∂pipeMeasure Lz)) t := by
  let U : ℝ → PipeVelocity Lz := fun s => if h : 0 ≤ s then (hm s h).toLp _ else 0
  let V := hv.toLp v
  have hV : ∀ᵐ x ∂pipeMeasure Lz, V x = v x := hv.coeFn_toLp
  have hU (s : ℝ) (h : 0 ≤ s) : ∀ᵐ x ∂pipeMeasure Lz, U s x = u s x := by
    unfold U
    rw [dite_eq_left h]
    exact (hm s h).coeFn_toLp
  have hder := strong_orbit_deriv ht hU hV hd
  have hinner : inner ℝ (U t) V = ∫ x, inner ℝ (u t x) (v x) ∂pipeMeasure Lz := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU t ht.le,hV] with x h₁ h₂
    rw [h₁,h₂]
  rw [← hinner]
  apply hder.norm_sq.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  rw [pipe_norm_ae (hU r (le_of_lt hr))]

lemma radial_moment_identity (u : Space3 → Space3C) (x : Space3) :
    WfieldC u x = (rad3 x : ℂ) * compR_C u x := by
  unfold compR_C
  split
  · rename_i hx
    have he : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      have ha := Real.sq_sqrt (x := radSq3 x) (by unfold radSq3; positivity)
      change radSq3 x = 0
      rw [← ha, show Real.sqrt (radSq3 x) = 0 from hx]
      norm_num
    have h₁ : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have h₂ : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    simp [WfieldC,h₁,h₂]
  · exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by assumption))).symm

lemma cylindrical_mem {Lz : ℝ} {u : Space3 → Space3C} (h : MemLp u 2 (pipeMeasure Lz)) :
    MemLp (compR_C u) 2 (pipeMeasure Lz) ∧ MemLp (compZ_C u) 2 (pipeMeasure Lz) ∧
    MemLp (WfieldC u) 2 (pipeMeasure Lz) := by
  have hu (i : Fin 3) : AEStronglyMeasurable (fun x => u x i) (pipeMeasure Lz) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : Space3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable h.aestronglyMeasurable
  have hX (i : Fin 3) : Continuous (fun x : Space3 => (x i : ℂ)) := by fun_prop
  have hw : AEStronglyMeasurable (WfieldC u) (pipeMeasure Lz) :=
    ((hX 0).aestronglyMeasurable.mul (hu 0)).add ((hX 1).aestronglyMeasurable.mul (hu 1))
  have hr : AEStronglyMeasurable (compR_C u) (pipeMeasure Lz) := by
    have hc : Continuous rad3 := by unfold rad3 radSq3; fun_prop
    have hdiv := hw.aemeasurable.div (Complex.continuous_ofReal.comp hc).aemeasurable
    apply hdiv.aestronglyMeasurable.congr
    filter_upwards with x
    change WfieldC u x / (rad3 x : ℂ) = compR_C u x
    by_cases h0 : rad3 x = 0 <;> simp [compR_C,h0]
  have hR (x : Space3) : ‖compR_C u x‖ ≤ ‖u x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (cylindrical_sq u x)
  refine ⟨h.of_le hr (ae_of_all _ hR),h.of_le (hu 2) (ae_of_all _ fun x => PiLp.norm_apply_le (u x) 2),
    h.of_le hw ?_⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet (PipeFund Lz) by
    have hz : Measurable (fun x : Space3 => x 2) := by fun_prop
    have hr : Measurable (fun x : Space3 => x 0 ^ 2 + x 1 ^ 2) := by fun_prop
    exact (measurableSet_lt hr (measurable_const (a := (1 : ℝ)))).inter
      ((measurableSet_lt (measurable_const (a := (0 : ℝ))) hz).inter
        (measurableSet_lt hz (measurable_const (a := Lz)))))] with x hx
  have hrad : 0 ≤ rad3 x := Real.sqrt_nonneg _
  have hle : rad3 x ≤ 1 := Real.sqrt_le_one.mpr hx.1.le
  rw [radial_moment_identity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrad]
  exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (hR x)

lemma lift_work (u : Space3 → Space3C) (x : Space3) :
    inner ℝ (u x) (mkSpace3C 0 0 (-2 * WfieldC u x)) = -2 * inner ℝ (WfieldC u x) (compZ_C u x) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change inner ℝ (u x 0) 0 + inner ℝ (u x 1) 0 +
    inner ℝ (u x 2) (-2 * WfieldC u x) = _
  rw [inner_zero_right,inner_zero_right,zero_add,zero_add,
    show (-2 : ℂ) * WfieldC u x = (-2 : ℝ) • WfieldC u x by simp [Complex.real_smul],
    real_inner_smul_right, real_inner_comm]
  rfl

theorem equation_to_energy {Lz : ℝ} (hgreen : PipeGreen Lz) : OrbitEnergy Lz := by
  intro ν u₀ u _ _ hs t ht
  obtain ⟨hdom,v,P,hv,hP,_,hd,hpde⟩ := hs.2.2.2 t ht
  have hmem (s : ℝ) (h : 0 ≤ s) := (hs.1 s h).1.1
  have htime := differentiate_orbit ht hmem hv.1.1 hd
  obtain ⟨hr,hz,hw⟩ := cylindrical_mem (hmem t ht.le)
  let r := hr.toLp _
  let z := hz.toLp _
  let w := hw.toLp _
  have hr' : ∀ᵐ x ∂pipeMeasure Lz, r x = compR_C (u t) x := hr.coeFn_toLp
  have hz' : ∀ᵐ x ∂pipeMeasure Lz, z x = compZ_C (u t) x := hz.coeFn_toLp
  have hw' : ∀ᵐ x ∂pipeMeasure Lz, w x = WfieldC (u t) x := hw.coeFn_toLp
  refine ⟨r,z,hr'.and hz',w,?_,?_⟩
  · filter_upwards [hr',hw'] with x hx hy
    rw [hy,hx,radial_moment_identity]
  have hstep : ∀ᵐ x ∂pipeMeasure Lz, inner ℝ (u t x) (v x) =
      ν * inner ℝ (u t x) (weakLapPipe Lz (u t) x) -
      inner ℝ (u t x) ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (u t) x) +
      2 * inner ℝ (w x) (z x) - inner ℝ (u t x) (weakGradPipeC Lz P x) := by
    filter_upwards [hpde,hw',hz'] with x hx hwx hzx
    have h := congrArg (fun y => inner ℝ (u t x) y) hx
    rw [show (ν : ℂ) • weakLapPipe Lz (u t) x = ν • weakLapPipe Lz (u t) x
      by rw [Complex.coe_smul]] at h
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, lift_work, inner_zero_right] at h
    rw [hwx,hzx]
    linarith only [h]
  obtain ⟨⟨hLap,h₁⟩,⟨hAdv,h₂⟩,hgrad⟩ := hgreen (u t) hdom
  obtain ⟨hPress,h₃⟩ := hgrad P hP
  have hI : Integrable (fun x => inner ℝ (w x) (z x)) (pipeMeasure Lz) :=
    MeasureTheory.L2.integrable_inner w z
  have h₄ : (∫ x, inner ℝ (w x) (z x) ∂pipeMeasure Lz) = (inner ℂ w z).re := by
    rw [MeasureTheory.L2.inner_def (𝕜 := ℂ)]
    exact integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) w z)
  have hJ := (hLap.const_mul ν).sub hAdv
  rw [integral_congr_ae hstep] at htime
  erw [integral_sub (hJ.add (hI.const_mul 2)) hPress, integral_add hJ (hI.const_mul 2),
    integral_sub (hLap.const_mul ν) hAdv,integral_const_mul,integral_const_mul,h₁,h₂,h₃,h₄] at htime
  exact htime.congr_deriv (by ring)

theorem orbit_energy {Lz : ℝ} (hLz : 0 < Lz) :
    OrbitEnergy Lz := equation_to_energy (weak_green hLz)

end PipePoiseuille
