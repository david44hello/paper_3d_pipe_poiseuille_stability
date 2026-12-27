-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Energy
public import PipePoiseuille.Proofs.TransportPressure
public import PipePoiseuille.Proofs.AxialProjection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The pressure test of the drift, axial Poincaré pairing, and two-component contraction
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff Classical

def DriftEquation (Lz : ℝ) (law : StokesLaw) (ν μ : ℝ) : Prop :=
  ∀ ⦃Q dQ M N v d l a r q h G⦄, law Q dQ M N v d l a r q h G →
    (d - ν • l + a + q = μ • v + (2 : ℝ) • r + h) ∧
    inner ℝ (-a + (2 : ℝ) • r) dQ = -4 * inner ℝ N Q ∧
    |inner ℝ N Q| ≤ Lz * ‖N‖ * ‖dQ‖

/-- One-dimensional periodic mean-zero Poincaré pairing on `[0, Lz]` via FTC. -/
private lemma interval_poincare_pairing {Lz α : ℝ} (hL : 0 < Lz) (hα : 0 < α)
    {F F' P P' : ℝ → ℝ}
    (hF : ∀ s ∈ Icc 0 Lz, HasDerivAt F (F' s) s) (hF' : ContinuousOn F' (Icc 0 Lz))
    (hper : F Lz = F 0)
    (hP : ∀ s ∈ Icc 0 Lz, HasDerivAt P (P' s) s) (hP' : ContinuousOn P' (Icc 0 Lz)) :
    |∫ s in Ioo 0 Lz, F' s * P s| ≤
      (α / 2) * (∫ s in Ioo 0 Lz, F' s ^ 2) + (Lz ^ 2 / (2 * α)) * (∫ s in Ioo 0 Lz, P' s ^ 2) := by
  have hPc : ContinuousOn P (Icc 0 Lz) := fun s hs => (hP s hs).continuousAt.continuousWithinAt
  have hF'i : IntervalIntegrable F' volume 0 Lz := hF'.intervalIntegrable_of_Icc hL.le
  have hPi : IntervalIntegrable P volume 0 Lz := hPc.intervalIntegrable_of_Icc hL.le
  have hP'i : IntervalIntegrable P' volume 0 Lz := hP'.intervalIntegrable_of_Icc hL.le
  have hP'ai : IntervalIntegrable (fun r => |P' r|) volume 0 Lz :=
    (continuous_abs.comp_continuousOn hP').intervalIntegrable_of_Icc hL.le
  have hP'2i : IntervalIntegrable (fun r => P' r ^ 2) volume 0 Lz :=
    (hP'.pow 2).intervalIntegrable_of_Icc hL.le
  have hF'2i : IntervalIntegrable (fun r => F' r ^ 2) volume 0 Lz :=
    (hF'.pow 2).intervalIntegrable_of_Icc hL.le
  have hIeq (g : ℝ → ℝ) : (∫ s in Ioo 0 Lz, g s) = ∫ s in (0 : ℝ)..Lz, g s := by
    rw [intervalIntegral.integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIeq, hIeq, hIeq]
  set pbar : ℝ := Lz⁻¹ * ∫ s in (0 : ℝ)..Lz, P s
  have hF0 : (∫ s in (0 : ℝ)..Lz, F' s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hF s (by rwa [uIcc_of_le hL.le] at hs)) hF'i,
      hper, sub_self]
  have hshift : (∫ s in (0 : ℝ)..Lz, F' s * P s) = ∫ s in (0 : ℝ)..Lz, F' s * (P s - pbar) := by
    have h1 : IntervalIntegrable (fun s => F' s * P s) volume 0 Lz :=
      (hF'.mul hPc).intervalIntegrable_of_Icc hL.le
    have h2 : IntervalIntegrable (fun s => F' s * pbar) volume 0 Lz := hF'i.mul_const pbar
    calc (∫ s in (0 : ℝ)..Lz, F' s * P s)
        = (∫ s in (0 : ℝ)..Lz, F' s * P s) - (∫ s in (0 : ℝ)..Lz, F' s * pbar) := by
          rw [intervalIntegral.integral_mul_const, hF0, zero_mul, sub_zero]
      _ = ∫ s in (0 : ℝ)..Lz, F' s * (P s - pbar) := by
          rw [← intervalIntegral.integral_sub h1 h2]
          exact intervalIntegral.integral_congr fun s _ => by ring
  -- 1D Cauchy-Schwarz: `(∫ |P'|)^2 ≤ Lz * ∫ P'^2`
  have hCS : (∫ r in (0 : ℝ)..Lz, |P' r|) ^ 2 ≤ Lz * ∫ r in (0 : ℝ)..Lz, P' r ^ 2 := by
    set m : ℝ := Lz⁻¹ * ∫ r in (0 : ℝ)..Lz, |P' r|
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..Lz, (|P' r| - m) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun r _ => sq_nonneg _
    have hexp : (∫ r in (0 : ℝ)..Lz, (|P' r| - m) ^ 2) =
        (∫ r in (0 : ℝ)..Lz, P' r ^ 2) - 2 * m * (∫ r in (0 : ℝ)..Lz, |P' r|) + Lz * m ^ 2 := by
      have heq : (fun r => (|P' r| - m) ^ 2) = fun r => P' r ^ 2 - (2 * m) * |P' r| + m ^ 2 := by
        funext r; rw [sub_sq, sq_abs]; ring
      rw [heq, intervalIntegral.integral_add (hP'2i.sub (hP'ai.const_mul (2 * m))) intervalIntegrable_const,
        intervalIntegral.integral_sub hP'2i (hP'ai.const_mul (2 * m)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hmul : m * (∫ r in (0 : ℝ)..Lz, |P' r|) = Lz⁻¹ * (∫ r in (0 : ℝ)..Lz, |P' r|) ^ 2 := by
      dsimp only [m]; ring
    have hsq : Lz * m ^ 2 = Lz⁻¹ * (∫ r in (0 : ℝ)..Lz, |P' r|) ^ 2 := by
      dsimp only [m]; field_simp [hL.ne']
    have h0 : Lz⁻¹ * (∫ r in (0 : ℝ)..Lz, |P' r|) ^ 2 ≤ ∫ r in (0 : ℝ)..Lz, P' r ^ 2 := by
      linarith only [hnn, hexp, hmul, hsq]
    have h1 := mul_le_mul_of_nonneg_left h0 hL.le
    rwa [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at h1
  -- Pointwise oscillation bound: `|P s - pbar| ≤ ∫ |P'|`
  have hosc : ∀ s ∈ Icc 0 Lz, |P s - pbar| ≤ ∫ r in (0 : ℝ)..Lz, |P' r| := by
    intro s hs
    have hdiff : ∀ u ∈ Icc 0 Lz, |P s - P u| ≤ ∫ r in (0 : ℝ)..Lz, |P' r| := by
      intro u hu
      have hsub : uIcc u s ⊆ Icc 0 Lz := uIcc_subset_Icc hu hs
      have hftc : P s - P u = ∫ r in u..s, P' r :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hP r (hsub hr))
          (hP'.mono hsub |>.intervalIntegrable)).symm
      rw [hftc]
      rcases le_total u s with hus | hsu
      · calc |∫ r in u..s, P' r|
            ≤ ∫ r in u..s, |P' r| :=
              intervalIntegral.abs_integral_le_integral_abs hus
          _ ≤ ∫ r in (0 : ℝ)..Lz, |P' r| := by
              rw [intervalIntegral.integral_of_le hus, intervalIntegral.integral_of_le hL.le]
              exact setIntegral_mono_set hP'ai.1 (ae_of_all _ fun _ => abs_nonneg _)
                (ae_of_all _ (Ioc_subset_Ioc hu.1 hs.2))
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ r in s..u, P' r|
            ≤ ∫ r in s..u, |P' r| :=
              intervalIntegral.abs_integral_le_integral_abs hsu
          _ ≤ ∫ r in (0 : ℝ)..Lz, |P' r| := by
              rw [intervalIntegral.integral_of_le hsu, intervalIntegral.integral_of_le hL.le]
              exact setIntegral_mono_set hP'ai.1 (ae_of_all _ fun _ => abs_nonneg _)
                (ae_of_all _ (Ioc_subset_Ioc hs.1 hu.2))
    have hrepr : P s - pbar = Lz⁻¹ * ∫ u in (0 : ℝ)..Lz, (P s - P u) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hPi,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      dsimp only [pbar]
      field_simp [hL.ne']
    rw [hrepr, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    calc Lz⁻¹ * |∫ u in (0 : ℝ)..Lz, (P s - P u)|
        ≤ Lz⁻¹ * ∫ u in (0 : ℝ)..Lz, |P s - P u| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hL.le) (inv_nonneg.mpr hL.le)
      _ ≤ Lz⁻¹ * ∫ _u in (0 : ℝ)..Lz, (∫ r in (0 : ℝ)..Lz, |P' r|) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
          apply intervalIntegral.integral_mono_on hL.le
            ((continuous_abs.comp_continuousOn (continuousOn_const.sub hPc)).intervalIntegrable_of_Icc hL.le)
            intervalIntegrable_const hdiff
      _ = ∫ r in (0 : ℝ)..Lz, |P' r| := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
            inv_mul_cancel₀ hL.ne', one_mul]
  -- 1D Poincaré: `∫ (P - pbar)^2 ≤ Lz^2 * ∫ P'^2`
  have hPoinc : (∫ s in (0 : ℝ)..Lz, (P s - pbar) ^ 2) ≤ Lz ^ 2 * ∫ r in (0 : ℝ)..Lz, P' r ^ 2 := by
    have hsq : ∀ s ∈ Icc 0 Lz, (P s - pbar) ^ 2 ≤ Lz * ∫ r in (0 : ℝ)..Lz, P' r ^ 2 := by
      intro s hs
      have h1 : (P s - pbar) ^ 2 ≤ (∫ r in (0 : ℝ)..Lz, |P' r|) ^ 2 := by
        rw [← sq_abs (P s - pbar)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hosc s hs) 2
      exact h1.trans hCS
    calc (∫ s in (0 : ℝ)..Lz, (P s - pbar) ^ 2)
        ≤ ∫ _s in (0 : ℝ)..Lz, (Lz * ∫ r in (0 : ℝ)..Lz, P' r ^ 2) :=
          intervalIntegral.integral_mono_on hL.le
            (((hPc.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hL.le)
            intervalIntegrable_const hsq
      _ = Lz ^ 2 * ∫ r in (0 : ℝ)..Lz, P' r ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  -- Pointwise AM-GM and integrate
  rw [hshift]
  have hprod_i : IntervalIntegrable (fun s => |F' s * (P s - pbar)|) volume 0 Lz :=
    (continuous_abs.comp_continuousOn (hF'.mul (hPc.sub continuousOn_const))).intervalIntegrable_of_Icc hL.le
  have hP0_2i : IntervalIntegrable (fun s => (P s - pbar) ^ 2) volume 0 Lz :=
    (((hPc.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hL.le)
  have hamgm : ∀ s ∈ Icc 0 Lz, |F' s * (P s - pbar)| ≤
      (α / 2) * F' s ^ 2 + (1 / (2 * α)) * (P s - pbar) ^ 2 := by
    intro s _
    rw [abs_mul]
    have h0 : 0 ≤ (α * |F' s| - |P s - pbar|) ^ 2 := sq_nonneg _
    have h1 : 2 * α * (|F' s| * |P s - pbar|) ≤ α ^ 2 * F' s ^ 2 + (P s - pbar) ^ 2 := by
      nlinarith only [h0, sq_abs (F' s), sq_abs (P s - pbar)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * α)⁻¹ by positivity)
    have h3 : (2 * α)⁻¹ * (2 * α * (|F' s| * |P s - pbar|)) = |F' s| * |P s - pbar| := by
      field_simp [hα.ne']
    have h4 : (2 * α)⁻¹ * (α ^ 2 * F' s ^ 2 + (P s - pbar) ^ 2) =
        (α / 2) * F' s ^ 2 + (1 / (2 * α)) * (P s - pbar) ^ 2 := by
      field_simp [hα.ne']
    linarith only [h2, h3, h4]
  calc |∫ s in (0 : ℝ)..Lz, F' s * (P s - pbar)|
      ≤ ∫ s in (0 : ℝ)..Lz, |F' s * (P s - pbar)| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ s in (0 : ℝ)..Lz, ((α / 2) * F' s ^ 2 + (1 / (2 * α)) * (P s - pbar) ^ 2) :=
        intervalIntegral.integral_mono_on hL.le hprod_i
          ((hF'2i.const_mul _).add (hP0_2i.const_mul _)) hamgm
    _ = (α / 2) * (∫ s in (0 : ℝ)..Lz, F' s ^ 2) + (1 / (2 * α)) * (∫ s in (0 : ℝ)..Lz, (P s - pbar) ^ 2) := by
        rw [intervalIntegral.integral_add (hF'2i.const_mul _) (hP0_2i.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (α / 2) * (∫ s in (0 : ℝ)..Lz, F' s ^ 2) + (Lz ^ 2 / (2 * α)) * (∫ s in (0 : ℝ)..Lz, P' s ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hPoinc (show 0 ≤ 1 / (2 * α) by positivity)
        have h2 : 1 / (2 * α) * (Lz ^ 2 * ∫ r in (0 : ℝ)..Lz, P' r ^ 2) =
            Lz ^ 2 / (2 * α) * ∫ r in (0 : ℝ)..Lz, P' r ^ 2 := by ring
        linarith only [h1, h2]

/-- Slicewise axial Poincaré pairing on `PipeFund Lz` for any smooth periodic `z, p`. -/
lemma slice_poincare_pairing {Lz α : ℝ} (hL : 0 < Lz) (hα : 0 < α)
    {z : Space3 → Space3} {p : Space3 → ℝ}
    (hz : ContDiffOn ℝ ∞ z closedPipe) (hper : IsAxialPeriodic Lz z)
    (hp : ContDiffOn ℝ ∞ p closedPipe) :
    |∫ x, WfieldR (partial3 2 z) x * p x ∂pipeMeasure Lz| ≤
      (α / 2) * (∫ x, WfieldR (partial3 2 z) x ^ 2 ∂pipeMeasure Lz) +
      (Lz ^ 2 / (2 * α)) * (∫ x, ‖grad3R p x‖ ^ 2 ∂pipeMeasure Lz) := by
  let bz : Space3 → Space3 := fun x => fderivWithin ℝ z closedPipe x (basis3 2)
  let gp : Space3 → Space3 := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    fderivWithin ℝ p closedPipe x (basis3 i)
  have hbz_c : ContinuousOn bz closedPipe :=
    ((hz.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hgp_c : ContinuousOn gp closedPipe := by
    have hc (i : Fin 3) : ContinuousOn (fun x => fderivWithin ℝ p closedPipe x (basis3 i)) closedPipe :=
      ((hp.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have he : gp = fun x => ∑ i : Fin 3, fderivWithin ℝ p closedPipe x (basis3 i) • basis3 i := by
      funext x; ext j; fin_cases j <;> simp [gp, basis3, Fin.sum_univ_three]
    rw [he]
    exact continuousOn_finsetSum _ fun i _ => (hc i).smul continuousOn_const
  have hWb_c : ContinuousOn (WfieldR bz) closedPipe := by
    have h0 : ContinuousOn (fun x : Space3 => x 0 * bz x 0) closedPipe :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn).mul
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hbz_c)
    have h1 : ContinuousOn (fun x : Space3 => x 1 * bz x 1) closedPipe :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn).mul
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hbz_c)
    exact h0.add h1
  have hbz_eq : ∀ x ∈ PipeOpen, bz x = partial3 2 z x := fun x hx => by
    unfold bz partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hgp_eq : ∀ x ∈ PipeOpen, gp x = grad3R p x := fun x hx => by
    ext i
    change fderivWithin ℝ p closedPipe x (basis3 i) = partial3 i p x
    unfold partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hae_open : ∀ᵐ x ∂pipeMeasure Lz, x ∈ PipeOpen :=
    (ae_restrict_mem (fund_measurable Lz)).mono fun _ hx => hx.1
  have hI1 : (∫ x, WfieldR (partial3 2 z) x * p x ∂pipeMeasure Lz) =
      ∫ x, WfieldR bz x * p x ∂pipeMeasure Lz :=
    integral_congr_ae (hae_open.mono fun x hx => by simp only [WfieldR, hbz_eq x hx])
  have hI2 : (∫ x, WfieldR (partial3 2 z) x ^ 2 ∂pipeMeasure Lz) =
      ∫ x, WfieldR bz x ^ 2 ∂pipeMeasure Lz :=
    integral_congr_ae (hae_open.mono fun x hx => by simp only [WfieldR, hbz_eq x hx])
  have hI3 : (∫ x, ‖grad3R p x‖ ^ 2 ∂pipeMeasure Lz) =
      ∫ x, ‖gp x‖ ^ 2 ∂pipeMeasure Lz :=
    integral_congr_ae (hae_open.mono fun x hx => by simp only [hgp_eq x hx])
  rw [hI1, hI2, hI3]
  have hf1 : Integrable (fun x => WfieldR bz x * p x) (pipeMeasure Lz) :=
    continuous_pipe_integrable (hWb_c.mul hp.continuousOn)
  have hf2 : Integrable (fun x => WfieldR bz x ^ 2) (pipeMeasure Lz) :=
    continuous_pipe_integrable (hWb_c.pow 2)
  have hf3 : Integrable (fun x => ‖gp x‖ ^ 2) (pipeMeasure Lz) :=
    continuous_pipe_integrable ((hgp_c.norm).pow 2)
  have hmp := pipe_preserving Lz
  have h1c := (hmp.integrable_comp hf1.aestronglyMeasurable).mpr hf1
  have h2c := (hmp.integrable_comp hf2.aestronglyMeasurable).mpr hf2
  have h3c := (hmp.integrable_comp hf3.aestronglyMeasurable).mpr hf3
  rw [← hmp.integral_comp assemble.measurableEmbedding (fun x => WfieldR bz x * p x),
    ← hmp.integral_comp assemble.measurableEmbedding (fun x => WfieldR bz x ^ 2),
    ← hmp.integral_comp assemble.measurableEmbedding (fun x => ‖gp x‖ ^ 2)]
  erw [integral_prod _ h1c, integral_prod _ h2c, integral_prod _ h3c]
  dsimp only [Function.comp_apply]
  have hline : ∀ xh ∈ splitDisk,
      |∫ s in Ioo 0 Lz, WfieldR bz (assemble (xh, s)) * p (assemble (xh, s))| ≤
        (α / 2) * (∫ s in Ioo 0 Lz, WfieldR bz (assemble (xh, s)) ^ 2) +
        (Lz ^ 2 / (2 * α)) * (∫ s in Ioo 0 Lz, ‖gp (assemble (xh, s))‖ ^ 2) := by
    intro xh hxh
    let γ : ℝ → Space3 := fun s => assemble (xh, s)
    have hγ_open : ∀ s : ℝ, γ s ∈ PipeOpen := fun s => by
      change xh 0 ^ 2 + xh 1 ^ 2 < 1
      exact hxh
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (basis3 2) s := fun s => by
      have he : γ = fun s => xh 0 • basis3 0 + xh 1 • basis3 1 + s • basis3 2 := by
        funext r; ext i; fin_cases i <;> simp [γ, assemble_point, mkSpace3, basis3]
      rw [he]
      simpa using ((hasDerivAt_id s).smul_const (basis3 2)).const_add (xh 0 • basis3 0 + xh 1 • basis3 1)
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ_deriv s).continuousAt
    let F : ℝ → ℝ := fun s => WfieldR z (γ s)
    let F' : ℝ → ℝ := fun s => WfieldR bz (γ s)
    let P : ℝ → ℝ := fun s => p (γ s)
    let P' : ℝ → ℝ := fun s => partial3 2 p (γ s)
    have hF_deriv : ∀ s ∈ Icc 0 Lz, HasDerivAt F (F' s) s := fun s _ => by
      have hopen : γ s ∈ PipeOpen := hγ_open s
      have hzd : DifferentiableAt ℝ z (γ s) :=
        (hz.contDiffAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hopen) open_sub_closed)).differentiableAt (by simp)
      have hzγ : HasDerivAt (fun r => z (γ r)) (partial3 2 z (γ s)) s :=
        hzd.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
      have h0 : HasDerivAt (fun r => z (γ r) 0) (partial3 2 z (γ s) 0) s :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hzγ
      have h1 : HasDerivAt (fun r => z (γ r) 1) (partial3 2 z (γ s) 1) s :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hzγ
      have hcomb := (h0.const_mul (xh 0)).add (h1.const_mul (xh 1))
      have heF' : xh 0 * partial3 2 z (γ s) 0 + xh 1 * partial3 2 z (γ s) 1 = F' s := by
        dsimp only [F', WfieldR]
        rw [hbz_eq (γ s) hopen]
        simp [γ, assemble_point, mkSpace3]
      rw [heF'] at hcomb
      exact hcomb.congr_of_eventuallyEq (Eventually.of_forall fun r => by
        change F r = xh 0 * z (γ r) 0 + xh 1 * z (γ r) 1
        simp [F, WfieldR, γ, assemble_point, mkSpace3])
    have hF'_cont : ContinuousOn F' (Icc 0 Lz) :=
      hWb_c.comp hγ_cont.continuousOn fun s _ => open_sub_closed (hγ_open s)
    have hF_per : F Lz = F 0 := by
      have hsh : γ Lz = shiftZ Lz (γ 0) := by
        ext i; fin_cases i <;> simp [γ, assemble_point, shiftZ, mkSpace3]
      dsimp only [F, WfieldR]
      rw [hsh, hper (γ 0)]
      simp [shiftZ, mkSpace3]
    have hP_deriv : ∀ s ∈ Icc 0 Lz, HasDerivAt P (P' s) s := fun s _ => by
      have hopen : γ s ∈ PipeOpen := hγ_open s
      have hpd : DifferentiableAt ℝ p (γ s) :=
        (hp.contDiffAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hopen) open_sub_closed)).differentiableAt (by simp)
      exact hpd.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    have hP'_cont : ContinuousOn P' (Icc 0 Lz) := by
      have hc : ContinuousOn (fun s => gp (γ s) 2) (Icc 0 Lz) :=
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hgp_c).comp
          hγ_cont.continuousOn fun s _ => open_sub_closed (hγ_open s)
      exact hc.congr fun s _ => by dsimp only; rw [hgp_eq (γ s) (hγ_open s)]; rfl
    have h1d := interval_poincare_pairing hL hα hF_deriv hF'_cont hF_per hP_deriv hP'_cont
    have hle : (∫ s in Ioo 0 Lz, P' s ^ 2) ≤ ∫ s in Ioo 0 Lz, ‖gp (γ s)‖ ^ 2 := by
      have hi1 : IntegrableOn (fun s => P' s ^ 2) (Ioo 0 Lz) :=
        ((hP'_cont.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun s => ‖gp (γ s)‖ ^ 2) (Ioo 0 Lz) :=
        ((((hgp_c.norm).pow 2).comp hγ_cont.continuousOn fun s _ => open_sub_closed (hγ_open s)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      apply integral_mono_ae hi1 hi2
      refine ae_of_all _ fun s => ?_
      have he : P' s = gp (γ s) 2 := by rw [hgp_eq (γ s) (hγ_open s)]; rfl
      dsimp only
      rw [he, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (gp (γ s)) 2) 2
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ Lz ^ 2 / (2 * α) by positivity)
    exact h1d.trans (add_le_add le_rfl hmul)
  have hint_g1 : Integrable (fun xh => ∫ s in Ioo 0 Lz, WfieldR bz (assemble (xh, s)) * p (assemble (xh, s)))
      (volume.restrict splitDisk) := h1c.integral_prod_left
  have hint_g2 : Integrable (fun xh => ∫ s in Ioo 0 Lz, WfieldR bz (assemble (xh, s)) ^ 2)
      (volume.restrict splitDisk) := h2c.integral_prod_left
  have hint_g3 : Integrable (fun xh => ∫ s in Ioo 0 Lz, ‖gp (assemble (xh, s))‖ ^ 2)
      (volume.restrict splitDisk) := h3c.integral_prod_left
  calc |∫ xh in splitDisk, ∫ s in Ioo 0 Lz, WfieldR bz (assemble (xh, s)) * p (assemble (xh, s))|
      ≤ ∫ xh in splitDisk, |∫ s in Ioo 0 Lz, WfieldR bz (assemble (xh, s)) * p (assemble (xh, s))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ xh in splitDisk, ((α / 2) * (∫ s in Ioo 0 Lz, WfieldR bz (assemble (xh, s)) ^ 2) +
          (Lz ^ 2 / (2 * α)) * (∫ s in Ioo 0 Lz, ‖gp (assemble (xh, s))‖ ^ 2)) := by
        apply integral_mono_ae hint_g1.abs ((hint_g2.const_mul _).add (hint_g3.const_mul _))
        filter_upwards [ae_restrict_mem (isOpen_lt (by fun_prop) continuous_const).measurableSet] with xh hxh
        exact hline xh hxh
    _ = (α / 2) * (∫ xh in splitDisk, ∫ s in Ioo 0 Lz, WfieldR bz (assemble (xh, s)) ^ 2) +
        (Lz ^ 2 / (2 * α)) * (∫ xh in splitDisk, ∫ s in Ioo 0 Lz, ‖gp (assemble (xh, s))‖ ^ 2) := by
        rw [integral_add (hint_g2.const_mul _) (hint_g3.const_mul _),
          integral_const_mul, integral_const_mul]

theorem drift_equation {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T < Tmax) : DriftEquation Lz (stokesLaw Lz μ T u P) ν μ := by
  intro Q dQ M N v d l a r q h G htest
  refine ⟨(stokes_equation (μ := μ) hL hs hT htest).1, ?_, ?_⟩
  · let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
    obtain ⟨b,c,hb,_,hc,⟨hM,hfields⟩,hobs⟩ := htest
    obtain ⟨_,_,_,_,_,hreg,hjoint,heq⟩ := hs
    have hu : JointSmooth Tmax u := hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) open_sub_closed)
    have hw : ContDiffOn ℝ ∞ w (Tube Tmax) := (hu.sub (hu.mean Lz)).exp_weight μ
    have hdiv (y) (hy : y ∈ Tube Tmax) : div3R (timeSlice w y.1) y.2 = 0 :=
      fluctuation_div hL (hu.spatial hy.1) (hreg _ hy.1.1 hy.1.2).2.1
        (fun _ hx => (heq _ hy.1.1 hy.1.2 _ hx).2) μ y.1 hy.2
    let B := -a + (2 : ℝ) • r
    have hB : ∀ᵐ y, B y = -(a y) + (2 : ℝ) • r y := by
      filter_upwards [Lp.coeFn_add (-a) ((2 : ℝ) • r),Lp.coeFn_neg a,
        Lp.coeFn_smul (2 : ℝ) r] with y h₁ h₂ h₃
      simp only [B,h₁,h₂,h₃,Pi.add_apply,Pi.neg_apply,Pi.smul_apply]
    have h₁ := L2.integrable_inner (𝕜 := ℝ) B dQ
    have h₂ := (L2.integrable_inner (𝕜 := ℝ) N Q).const_mul (4 : ℝ)
    have hwork := restrict_slab (b := b) (c := c) (Lz := Lz) (h₁.add h₂) (by
      filter_upwards [hobs,hM,hB] with y hy h hB
      intro ht
      simp only [ht, ↓reduceIte] at hy
      obtain ⟨_,_,_,ha,hr,_,_,hG⟩ := hy
      simp [hB,ha,hr,h.2,hG])
    have hzero : ∀ᵐ t ∂volume.restrict (Ioo b c),
        (∫ x, inner ℝ (B (t,x)) (dQ (t,x)) + 4 * inner ℝ (N (t,x)) (Q (t,x)) ∂pipeMeasure Lz) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,hfields,ae_restrict_of_ae
        (Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (hobs.and (hM.and hB)))] with t ht hf he
      have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans_lt ht.1,ht.2.trans (hc.trans_lt hT)⟩
      obtain ⟨hsm,p,hp,hper',hq⟩ := hf
      let z := timeSlice w t
      have hper : IsAxialPeriodic Lz z := by
        intro x
        dsimp only [z,timeSlice,w,fluctuation,nonZeroAxialR]
        rw [(hreg t ht'.1 ht'.2).2.1]
        rfl
      have hwall (x) (hx : radSq3 x = 1) : z x = 0 := by
        have hu₀ := (hreg t ht'.1 ht'.2).2.2.2.2
        have he (s) : u t (mkSpace3 (x 0) (x 1) s) = 0 := hu₀ _ hx
        simp [z,timeSlice,w,fluctuation,nonZeroAxialR,axialMeanR,hu₀ x hx,he]
      have hdz (x) (hx : x ∈ PipeOpen) : div3R (partial3 2 z) x = 0 := by
        have hE : partial3 2 z =ᶠ[𝓝 x] timeSlice (tested (some Zdirection) w) t := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
          exact tube_axial hw (p := (t,y)) ⟨ht',hy⟩
        have hg (i : Fin 3) : (fun y => partial3 2 z y i) =ᶠ[𝓝 x]
            (fun y => timeSlice (tested (some Zdirection) w) t y i) :=
          hE.mono fun y h => congrArg (fun v : Space3 => v i) h
        have hd := tested_div hw hdiv (some Zdirection) (p := (t,x)) ⟨ht',hx⟩
        unfold div3R partial3 at hd ⊢
        refine Eq.trans (Finset.sum_congr rfl ?_) hd
        intro i _
        exact congrArg (fun d : Space3 →L[ℝ] ℝ => d (basis3 i)) ((hg i).fderiv_eq (𝕜 := ℝ))
      refine Eq.trans (integral_congr_ae ?_) (drift_pairing hL hsm hp hper hper' hwall hdz)
      filter_upwards [ae_restrict_mem (fund_measurable Lz),ae_restrict_of_ae he,hq] with x hx h hq
      obtain ⟨ho,⟨_,hN⟩,hB⟩ := h
      simp only [ht,hx,and_self, ↓reduceIte] at ho
      obtain ⟨_,_,_,ha,hr,_,_,hG⟩ := ho
      have hz : G (t,x) 2 = partial3 2 z x := Eq.symm (hG 2)
      have hl : r (t,x) = lift3 z x := Eq.symm hr
      have hs : a (t,x) = shear z x := Eq.symm ha
      rw [hB,hl,hs,hN,hz,hq.1,hq.2,Real.inner_apply]
      rfl
    erw [integral_add h₁ h₂,integral_const_mul,← L2.inner_def,← L2.inner_def] at hwork
    change inner ℝ B dQ = _
    linarith only [hwork.trans (integral_eq_zero_of_ae hzero)]
  · let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
    obtain ⟨b,c,hb,_,hc,⟨hM,hfields⟩,hobs⟩ := htest
    obtain ⟨_,_,_,_,_,hreg,_,_⟩ := hs
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hNQ_int : Integrable (fun y : ℝ × Space3 => inner ℝ (N y) (Q y)) :=
      L2.integrable_inner (𝕜 := ℝ) N Q
    have hN2_int : Integrable (fun y : ℝ × Space3 => ‖N y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable N)).mp (Lp.memLp N)
    have hdQ2_int : Integrable (fun y : ℝ × Space3 => ‖dQ y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable dQ)).mp (Lp.memLp dQ)
    have hNQ_slab : inner ℝ N Q = ∫ t in Ioo b c, ∫ x, N (t, x) * Q (t, x) ∂pipeMeasure Lz := by
      rw [L2.inner_def]
      refine (restrict_slab (b := b) (c := c) (Lz := Lz) hNQ_int ?_).trans ?_
      · filter_upwards [hobs, hM] with y hy h ht
        simp only [ht, ↓reduceIte] at hy
        simp [h.2, hy.2.2.2.2.2.2.2]
      · apply integral_congr_ae; refine ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [Real.inner_apply, mul_comm]
    have hN2_eq : (∫ t in Ioo b c, ∫ x, N (t, x) ^ 2 ∂pipeMeasure Lz) = ‖N‖ ^ 2 := by
      have h1 : (∫ y : ℝ × Space3, ‖N y‖ ^ 2) = ‖N‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (x := N), L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
      rw [← h1]
      symm
      refine (restrict_slab (b := b) (c := c) (Lz := Lz) hN2_int ?_).trans ?_
      · filter_upwards [hobs, hM] with y hy h ht
        simp only [ht, ↓reduceIte] at hy
        simp [h.2, hy.2.2.2.2.2.2.2]
      · apply integral_congr_ae; refine ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [Real.norm_eq_abs, sq_abs]
    have hdQ2_le : (∫ t in Ioo b c, ∫ x, ‖dQ (t, x)‖ ^ 2 ∂pipeMeasure Lz) ≤ ‖dQ‖ ^ 2 := by
      have h1 : (∫ y : ℝ × Space3, ‖dQ y‖ ^ 2) = ‖dQ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (x := dQ), L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
      rw [← h1]
      have hsub : (∫ t in Ioo b c, ∫ x, ‖dQ (t, x)‖ ^ 2 ∂pipeMeasure Lz) =
          ∫ y in (Ioo b c ×ˢ PipeFund Lz), ‖dQ y‖ ^ 2 := by
        have hfi : Integrable (fun y : ℝ × Space3 => ‖dQ y‖ ^ 2)
            ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) := by
          unfold pipeMeasure; rw [Measure.prod_restrict]; exact hdQ2_int.integrableOn
        rw [← integral_prod _ hfi]; unfold pipeMeasure; rw [Measure.prod_restrict]; rfl
      rw [hsub]
      exact setIntegral_le_integral hdQ2_int (ae_of_all _ fun _ => sq_nonneg _)
    have hα_bound : ∀ α : ℝ, 0 < α →
        |inner ℝ N Q| ≤ (α / 2) * ‖N‖ ^ 2 + (Lz ^ 2 / (2 * α)) * ‖dQ‖ ^ 2 := by
      intro α hα
      have hslice : ∀ᵐ t ∂volume.restrict (Ioo b c),
          |∫ x, N (t, x) * Q (t, x) ∂pipeMeasure Lz| ≤
            (α / 2) * (∫ x, N (t, x) ^ 2 ∂pipeMeasure Lz) +
            (Lz ^ 2 / (2 * α)) * (∫ x, ‖dQ (t, x)‖ ^ 2 ∂pipeMeasure Lz) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hfields, ae_restrict_of_ae
          (Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (hobs.and hM))] with t ht hf he
        have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans_lt ht.1, ht.2.trans (hc.trans_lt hT)⟩
        obtain ⟨hsm, p, hp, _, hq⟩ := hf
        let z := timeSlice w t
        have hper : IsAxialPeriodic Lz z := fun x => by
          dsimp only [z, timeSlice, w, fluctuation, nonZeroAxialR]
          rw [(hreg t ht'.1 ht'.2).2.1]
          rfl
        have hrep : ∀ᵐ x ∂pipeMeasure Lz,
            N (t, x) = WfieldR (partial3 2 z) x ∧ Q (t, x) = p x ∧ dQ (t, x) = grad3R p x := by
          filter_upwards [ae_restrict_mem (fund_measurable Lz), ae_restrict_of_ae he, hq] with x hx h hq'
          obtain ⟨ho, ⟨_, hN⟩⟩ := h
          simp only [ht, hx, and_self, ↓reduceIte] at ho
          have hz : G (t, x) 2 = partial3 2 z x := Eq.symm (ho.2.2.2.2.2.2.2 2)
          exact ⟨by rw [hN, hz]; rfl, hq'.1, hq'.2⟩
        have e1 : (∫ x, N (t, x) * Q (t, x) ∂pipeMeasure Lz) =
            ∫ x, WfieldR (partial3 2 z) x * p x ∂pipeMeasure Lz :=
          integral_congr_ae (hrep.mono fun x hx => by dsimp only; rw [hx.1, hx.2.1])
        have e2 : (∫ x, N (t, x) ^ 2 ∂pipeMeasure Lz) =
            ∫ x, WfieldR (partial3 2 z) x ^ 2 ∂pipeMeasure Lz :=
          integral_congr_ae (hrep.mono fun x hx => by dsimp only; rw [hx.1])
        have e3 : (∫ x, ‖dQ (t, x)‖ ^ 2 ∂pipeMeasure Lz) =
            ∫ x, ‖grad3R p x‖ ^ 2 ∂pipeMeasure Lz :=
          integral_congr_ae (hrep.mono fun x hx => by dsimp only; rw [hx.2.2])
        rw [e1, e2, e3]
        exact slice_poincare_pairing hL hα hsm hper hp
      have hfi_NQ : Integrable (fun y : ℝ × Space3 => N y * Q y)
          ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) := by
        have h' : Integrable (fun y : ℝ × Space3 => N y * Q y) :=
          hNQ_int.congr (ae_of_all _ fun y => by dsimp only; rw [Real.inner_apply, mul_comm])
        unfold pipeMeasure; rw [Measure.prod_restrict]; exact h'.integrableOn
      have hfi_N2 : Integrable (fun y : ℝ × Space3 => N y ^ 2)
          ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) := by
        have h' : Integrable (fun y : ℝ × Space3 => N y ^ 2) :=
          hN2_int.congr (ae_of_all _ fun y => by dsimp only; rw [Real.norm_eq_abs, sq_abs])
        unfold pipeMeasure; rw [Measure.prod_restrict]; exact h'.integrableOn
      have hfi_dQ2 : Integrable (fun y : ℝ × Space3 => ‖dQ y‖ ^ 2)
          ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) := by
        unfold pipeMeasure; rw [Measure.prod_restrict]; exact hdQ2_int.integrableOn
      have ht_NQ := hfi_NQ.integral_prod_left
      have ht_N2 := hfi_N2.integral_prod_left
      have ht_dQ2 := hfi_dQ2.integral_prod_left
      rw [hNQ_slab]
      calc |∫ t in Ioo b c, ∫ x, N (t, x) * Q (t, x) ∂pipeMeasure Lz|
          ≤ ∫ t in Ioo b c, |∫ x, N (t, x) * Q (t, x) ∂pipeMeasure Lz| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioo b c, ((α / 2) * (∫ x, N (t, x) ^ 2 ∂pipeMeasure Lz) +
              (Lz ^ 2 / (2 * α)) * (∫ x, ‖dQ (t, x)‖ ^ 2 ∂pipeMeasure Lz)) :=
            integral_mono_ae ht_NQ.abs ((ht_N2.const_mul _).add (ht_dQ2.const_mul _)) hslice
        _ = (α / 2) * (∫ t in Ioo b c, ∫ x, N (t, x) ^ 2 ∂pipeMeasure Lz) +
            (Lz ^ 2 / (2 * α)) * (∫ t in Ioo b c, ∫ x, ‖dQ (t, x)‖ ^ 2 ∂pipeMeasure Lz) := by
            rw [integral_add (ht_N2.const_mul _) (ht_dQ2.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (α / 2) * ‖N‖ ^ 2 + (Lz ^ 2 / (2 * α)) * ‖dQ‖ ^ 2 := by
            rw [hN2_eq]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdQ2_le (by positivity))
    rcases (norm_nonneg N).eq_or_lt with hN0 | hNpos
    · have hNzero : N = 0 := norm_eq_zero.mp hN0.symm
      simp [hNzero]
    · rcases (norm_nonneg dQ).eq_or_lt with hdQ0 | hdQpos
      · rw [← hdQ0, mul_zero]
        by_contra hlt
        push Not at hlt
        set α := |inner ℝ N Q| / ‖N‖ ^ 2
        have hα : 0 < α := div_pos hlt (sq_pos_of_pos hNpos)
        have hb' := hα_bound α hα
        rw [← hdQ0, zero_pow two_ne_zero, mul_zero, add_zero] at hb'
        have heq : α / 2 * ‖N‖ ^ 2 = |inner ℝ N Q| / 2 := by
          dsimp only [α]; field_simp [hNpos.ne']
        linarith only [hb', heq, hlt]
      · set α := Lz * ‖dQ‖ / ‖N‖
        have hα : 0 < α := div_pos (mul_pos hL hdQpos) hNpos
        have hb' := hα_bound α hα
        have heq : (α / 2) * ‖N‖ ^ 2 + (Lz ^ 2 / (2 * α)) * ‖dQ‖ ^ 2 = Lz * ‖N‖ * ‖dQ‖ := by
          dsimp only [α]; field_simp [hL.ne', hNpos.ne', hdQpos.ne']; ring
        linarith only [hb', heq]

lemma selectRZ_norm (x v : Space3) : ‖selectRZ x v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  change ‖compR_R (fun _ => v) x‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖v 2‖ ^ 2 ≤ _
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  apply add_le_add_left
  simp only [compR_R,WfieldR,Real.norm_eq_abs,sq_abs]
  split
  · simp; positivity
  · rename_i hn
    have hh : 0 < rad3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)
    rw [div_pow,div_le_iff₀ (by positivity),rad3,
      Real.sq_sqrt (by unfold radSq3; positivity),radSq3]
    nlinarith only [sq_nonneg (x 0 * v 1 - x 1 * v 0)]

lemma rz_contraction {A : SlabVector →ₗ[ℝ] SlabVector}
    (h : ∀ v, ∀ᵐ y, A v y = selectRZ y.2 (v y)) (v) : ‖A v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h v] with y hy
  rw [hy]
  exact selectRZ_norm _ _

private lemma selectRZ_add (x u v : Space3) : selectRZ x (u + v) = selectRZ x u + selectRZ x v := by
  ext i
  fin_cases i
  · change compR_R (fun _ => u + v) x = compR_R (fun _ => u) x + compR_R (fun _ => v) x
    unfold compR_R WfieldR
    split_ifs
    · simp
    · simp only [PiLp.add_apply]; ring
  · simp [selectRZ, mkSpace3]
  · simp [selectRZ, mkSpace3]

private lemma selectRZ_smul (x : Space3) (c : ℝ) (v : Space3) :
    selectRZ x (c • v) = c • selectRZ x v := by
  ext i
  fin_cases i
  · change compR_R (fun _ => c • v) x = c * compR_R (fun _ => v) x
    unfold compR_R WfieldR
    split_ifs
    · simp
    · simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · simp [selectRZ, mkSpace3]
  · simp [selectRZ, mkSpace3]

private lemma selectRZ_measurable :
    Measurable (fun p : Space3 × Space3 => selectRZ p.1 p.2) := by
  have he : (fun p : Space3 × Space3 => selectRZ p.1 p.2) =
      fun p => compR_R (fun _ => p.2) p.1 • basis3 0 + p.2 2 • basis3 2 := by
    funext p; ext i; fin_cases i <;> simp [selectRZ, mkSpace3, basis3]
  rw [he]
  have hrad : Measurable (fun p : Space3 × Space3 => rad3 p.1) := by
    unfold rad3 radSq3; fun_prop
  have hW : Measurable (fun p : Space3 × Space3 => WfieldR (fun _ => p.2) p.1) := by
    unfold WfieldR; fun_prop
  have hcompR : Measurable (fun p : Space3 × Space3 => compR_R (fun _ => p.2) p.1) := by
    unfold compR_R
    exact Measurable.ite (measurableSet_eq_fun hrad measurable_const) measurable_const (hW.div hrad)
  have hcompZ : Measurable (fun p : Space3 × Space3 => p.2 2) := by fun_prop
  exact (hcompR.smul measurable_const).add (hcompZ.smul measurable_const)

lemma slabRZ_memLp (v : SlabVector) :
    MemLp (fun y : ℝ × Space3 => selectRZ y.2 (v y)) 2 volume := by
  have hpair : AEStronglyMeasurable (fun y : ℝ × Space3 => (y.2, v y)) volume :=
    (measurable_snd.aestronglyMeasurable).prodMk (Lp.aestronglyMeasurable v)
  have hm : AEStronglyMeasurable (fun y : ℝ × Space3 => selectRZ y.2 (v y)) volume :=
    (selectRZ_measurable.comp_aemeasurable hpair.aemeasurable).aestronglyMeasurable
  exact (Lp.memLp v).mono hm (ae_of_all _ fun y => selectRZ_norm y.2 (v y))

def slabRZ : SlabVector →ₗ[ℝ] SlabVector where
  toFun v := (slabRZ_memLp v).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(slabRZ_memLp (u + v)).coeFn_toLp, Lp.coeFn_add ((slabRZ_memLp u).toLp _) ((slabRZ_memLp v).toLp _),
      (slabRZ_memLp u).coeFn_toLp, (slabRZ_memLp v).coeFn_toLp, Lp.coeFn_add u v] with y h1 h2 h3 h4 h5
    simp only [h1, h2, h3, h4, h5, Pi.add_apply, selectRZ_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(slabRZ_memLp (c • v)).coeFn_toLp, Lp.coeFn_smul c ((slabRZ_memLp v).toLp _),
      (slabRZ_memLp v).coeFn_toLp, Lp.coeFn_smul c v] with y h1 h2 h3 h4
    simp only [RingHom.id_apply, h1, h2, h3, h4, Pi.smul_apply, selectRZ_smul]

lemma slabRZ_ae (v : SlabVector) : ∀ᵐ y, slabRZ v y = selectRZ y.2 (v y) :=
  (slabRZ_memLp v).coeFn_toLp

lemma slabRZ_norm_eq (v : SlabVector) : ‖slabRZ v‖ = slabRZNorm v :=
  Lp.norm_toLp _ (slabRZ_memLp v)

lemma slabRZ_contraction (v : SlabVector) : ‖slabRZ v‖ ≤ ‖v‖ :=
  rz_contraction slabRZ_ae v

end PipePoiseuille
