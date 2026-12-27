-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PipeSobolevLinf
public import PipePoiseuille.Proofs.CylMeasure
public import PipePoiseuille.Proofs.StokesDataBuild
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The L⁶ estimate for smooth periodic fields with zero wall trace

One-dimensional integral estimates and the Loomis–Whitney inequality
give `pipe_loomis_zero` and then `pipe_L6_of_H1_zero`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Elementary Cauchy–Schwarz & 1D FTC helpers -/

/-- Cauchy–Schwarz for nonnegative integrable functions on a measure space. -/
lemma integral_sqrt_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) :
    ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ ≤
      Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
  have hmf : MemLp (fun x => Real.sqrt (f x)) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)]
    refine hf.congr ?_
    filter_upwards [hf0] with x hx
    change f x = ‖Real.sqrt (f x)‖ ^ 2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  have hmg : MemLp (fun x => Real.sqrt (g x)) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)]
    refine hg.congr ?_
    filter_upwards [hg0] with x hx
    change g x = ‖Real.sqrt (g x)‖ ^ 2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  have hcs := abs_real_inner_le_norm (hmf.toLp _) (hmg.toLp _)
  have hin : inner ℝ (hmf.toLp (fun x => Real.sqrt (f x))) (hmg.toLp (fun x => Real.sqrt (g x))) =
      ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmf.coeFn_toLp, hmg.coeFn_toLp] with x h1 h2
    rw [h1, h2, Real.inner_apply, mul_comm]
  have hn1 : ‖hmf.toLp (fun x => Real.sqrt (f x))‖ = Real.sqrt (∫ x, f x ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hmf.coeFn_toLp, hf0] with x h1 h2
    change inner ℝ ((hmf.toLp _) x) ((hmf.toLp _) x) = f x
    rw [h1, Real.inner_apply, ← sq, Real.sq_sqrt h2]
  have hn2 : ‖hmg.toLp (fun x => Real.sqrt (g x))‖ = Real.sqrt (∫ x, g x ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hmg.coeFn_toLp, hg0] with x h1 h2
    change inner ℝ ((hmg.toLp _) x) ((hmg.toLp _) x) = g x
    rw [h1, Real.inner_apply, ← sq, Real.sq_sqrt h2]
  rw [hin, hn1, hn2] at hcs
  exact (le_abs_self _).trans hcs

/-- Elementary 1D FTC bound on `[a, b]` with zero left endpoint. -/
lemma abs_le_integral_deriv_of_zero_left {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hga : g a = 0)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hi : IntegrableOn g' (Ioo a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    |g t| ≤ ∫ u in Ioo a b, |g' u| := by
  have hat : a ≤ t := ht.1
  have htb : t ≤ b := ht.2
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right htb
  have hsubo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right htb
  have hint_at : IntervalIntegrable g' volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mpr (hi.mono_set hsubo)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat (hg.mono hsub)
    (fun s hs => hd s (hsubo hs)) hint_at
  rw [hga, sub_zero, intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo] at hftc
  rw [← hftc]
  have hi_abs : IntegrableOn (fun u => |g' u|) (Ioo a b) := by
    change Integrable (fun u => |g' u|) (volume.restrict (Ioo a b))
    simpa only [Real.norm_eq_abs] using hi.norm
  have hnorm : |∫ u in Ioo a t, g' u| ≤ ∫ u in Ioo a t, |g' u| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioo a t)) g'
  exact hnorm.trans (setIntegral_mono_set hi_abs (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsubo))

/-- Elementary 1D FTC bound on `[a, b]` without boundary conditions. -/
lemma abs_le_avg_add_integral_deriv {a b : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hi : IntegrableOn g' (Ioo a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    |g t| ≤ (b - a)⁻¹ * (∫ s in Ioo a b, |g s|) + ∫ u in Ioo a b, |g' u| := by
  have hi_abs : IntegrableOn (fun u => |g' u|) (Ioo a b) := by
    change Integrable (fun u => |g' u|) (volume.restrict (Ioo a b))
    simpa only [Real.norm_eq_abs] using hi.norm
  have hpt : ∀ s ∈ Ioo a b, |g t| ≤ |g s| + ∫ u in Ioo a b, |g' u| := by
    intro s hs
    have hdiff : |g t - g s| ≤ ∫ u in Ioo a b, |g' u| := by
      rcases le_total s t with hst | hts
      · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1.le ht.2
        have hsubo : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo hs.1.le ht.2
        have hint : IntervalIntegrable g' volume s t :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr (hi.mono_set hsubo)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hg.mono hsub)
          (fun u hu => hd u (hsubo hu)) hint
        rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo] at hftc
        rw [← hftc]
        have hnorm : |∫ u in Ioo s t, g' u| ≤ ∫ u in Ioo s t, |g' u| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioo s t)) g'
        exact hnorm.trans (setIntegral_mono_set hi_abs (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsubo))
      · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2.le
        have hsubo : Ioo t s ⊆ Ioo a b := Ioo_subset_Ioo ht.1 hs.2.le
        have hint : IntervalIntegrable g' volume t s :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hts).mpr (hi.mono_set hsubo)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts (hg.mono hsub)
          (fun u hu => hd u (hsubo hu)) hint
        rw [intervalIntegral.integral_of_le hts, integral_Ioc_eq_integral_Ioo] at hftc
        rw [abs_sub_comm, ← hftc]
        have hnorm : |∫ u in Ioo t s, g' u| ≤ ∫ u in Ioo t s, |g' u| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioo t s)) g'
        exact hnorm.trans (setIntegral_mono_set hi_abs (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsubo))
    have htri : |g t| ≤ |g s| + |g t - g s| := by
      have := abs_add_le (g s) (g t - g s); simpa using this
    linarith
  have hg_int : IntegrableOn (fun s => |g s|) (Ioo a b) :=
    (hg.abs.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ => |g t|) (Ioo a b) := integrableOn_const (by simp)
  have hrhs_int : IntegrableOn (fun s : ℝ => |g s| + ∫ u in Ioo a b, |g' u|) (Ioo a b) :=
    hg_int.add (integrableOn_const (by simp))
  have hint_le := integral_mono_ae hconst_int hrhs_int
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hpt s hs)
  rw [setIntegral_const, integral_add hg_int (integrableOn_const (by simp)), setIntegral_const,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul, smul_eq_mul] at hint_le
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hba.le)
  rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at hmul
  exact hmul

/-- Helper: `MemLp (Real.sqrt ∘ f) 2 μ` for nonnegative integrable `f`. -/
private lemma memLp_sqrt_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)]
  refine hf.congr ?_
  filter_upwards [hf0] with x hx
  change f x = ‖Real.sqrt (f x)‖ ^ 2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]

/-- 3D Loomis–Whitney on a product of three finite-measure spaces:
if `h(x0, x1, x2)^2 ≤ f0(x1, x2) * f1(x0, x2) * f2(x0, x1)`, then
`∫ h ≤ √(∫ f0) * √(∫ f1) * √(∫ f2)`. -/
lemma loomis_whitney_3d {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μα : Measure α} {μβ : Measure β} {μγ : Measure γ}
    [IsFiniteMeasure μα] [IsFiniteMeasure μβ] [IsFiniteMeasure μγ]
    {h : α × β × γ → ℝ} {f0 : β × γ → ℝ} {f1 : α × γ → ℝ} {f2 : α × β → ℝ}
    (hh : Integrable h (μα.prod (μβ.prod μγ)))
    (hf0 : Integrable f0 (μβ.prod μγ)) (hf1 : Integrable f1 (μα.prod μγ)) (hf2 : Integrable f2 (μα.prod μβ))
    (hf0_nn : ∀ᵐ p ∂(μβ.prod μγ), 0 ≤ f0 p)
    (hf1_nn : ∀ᵐ p ∂(μα.prod μγ), 0 ≤ f1 p)
    (hf2_nn : ∀ᵐ p ∂(μα.prod μβ), 0 ≤ f2 p)
    (hle : ∀ᵐ p ∂(μα.prod (μβ.prod μγ)), h p ^ 2 ≤ f0 (p.2.1, p.2.2) * f1 (p.1, p.2.2) * f2 (p.1, p.2.1)) :
    ∫ p, h p ∂(μα.prod (μβ.prod μγ)) ≤
      Real.sqrt (∫ q, f0 q ∂(μβ.prod μγ)) *
      Real.sqrt (∫ q, f1 q ∂(μα.prod μγ)) *
      Real.sqrt (∫ q, f2 q ∂(μα.prod μβ)) := by
  have h1_int : Integrable (fun x => ∫ z, f1 (x, z) ∂μγ) μα := hf1.integral_prod_left
  have h2_int : Integrable (fun x => ∫ y, f2 (x, y) ∂μβ) μα := hf2.integral_prod_left
  have h1_nn : ∀ᵐ x ∂μα, 0 ≤ ∫ z, f1 (x, z) ∂μγ :=
    (Measure.ae_ae_of_ae_prod hf1_nn).mono fun x hx => integral_nonneg_of_ae hx
  have h2_nn : ∀ᵐ x ∂μα, 0 ≤ ∫ y, f2 (x, y) ∂μβ :=
    (Measure.ae_ae_of_ae_prod hf2_nn).mono fun x hx => integral_nonneg_of_ae hx
  have hslice : ∀ᵐ x ∂μα,
      ∫ q, h (x, q) ∂(μβ.prod μγ) ≤
        Real.sqrt (∫ q, f0 q ∂(μβ.prod μγ)) *
        (Real.sqrt (∫ z, f1 (x, z) ∂μγ) * Real.sqrt (∫ y, f2 (x, y) ∂μβ)) := by
    filter_upwards [hh.prod_right_ae, hf1.prod_right_ae, hf2.prod_right_ae,
      Measure.ae_ae_of_ae_prod hle, Measure.ae_ae_of_ae_prod hf1_nn,
      Measure.ae_ae_of_ae_prod hf2_nn] with x hhx hf1x hf2x hlex hf1x_nn hf2x_nn
    have hprod_int : Integrable (fun q : β × γ => f1 (x, q.2) * f2 (x, q.1)) (μβ.prod μγ) :=
      (hf2x.mul_prod hf1x).congr (ae_of_all _ fun q => mul_comm _ _)
    have hprod_nn : ∀ᵐ q ∂(μβ.prod μγ), 0 ≤ f1 (x, q.2) * f2 (x, q.1) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hf1x_nn,
        Measure.quasiMeasurePreserving_fst.ae hf2x_nn] with q h1 h2 using mul_nonneg h1 h2
    have hsqrt_int : Integrable (fun q : β × γ => Real.sqrt (f0 q) * Real.sqrt (f1 (x, q.2) * f2 (x, q.1))) (μβ.prod μγ) :=
      (memLp_sqrt_two hf0 hf0_nn).integrable_mul (memLp_sqrt_two hprod_int hprod_nn)
    have hpt : ∀ᵐ q ∂(μβ.prod μγ), h (x, q) ≤ Real.sqrt (f0 q) * Real.sqrt (f1 (x, q.2) * f2 (x, q.1)) := by
      filter_upwards [hlex, hf0_nn, hprod_nn] with q hq hf0q hpq
      rw [← Real.sqrt_mul hf0q]
      exact Real.le_sqrt_of_sq_le (by linarith [hq])
    have hcs := (integral_mono_ae hhx hsqrt_int hpt).trans (integral_sqrt_mul_le hf0 hprod_int hf0_nn hprod_nn)
    have hfact : ∫ q : β × γ, f1 (x, q.2) * f2 (x, q.1) ∂(μβ.prod μγ) =
        (∫ z, f1 (x, z) ∂μγ) * (∫ y, f2 (x, y) ∂μβ) := by
      rw [integral_prod _ hprod_int]
      simp_rw [integral_mul_const]
      rw [integral_const_mul]
    rw [hfact, Real.sqrt_mul (integral_nonneg_of_ae hf1x_nn)] at hcs
    exact hcs
  rw [integral_prod _ hh]
  have hrhs_int : Integrable (fun x => Real.sqrt (∫ q, f0 q ∂(μβ.prod μγ)) *
      (Real.sqrt (∫ z, f1 (x, z) ∂μγ) * Real.sqrt (∫ y, f2 (x, y) ∂μβ))) μα :=
    ((memLp_sqrt_two h1_int h1_nn).integrable_mul (memLp_sqrt_two h2_int h2_nn)).const_mul _
  calc ∫ x, ∫ q, h (x, q) ∂(μβ.prod μγ) ∂μα
      ≤ ∫ x, Real.sqrt (∫ q, f0 q ∂(μβ.prod μγ)) *
          (Real.sqrt (∫ z, f1 (x, z) ∂μγ) * Real.sqrt (∫ y, f2 (x, y) ∂μβ)) ∂μα :=
        integral_mono_ae hh.integral_prod_left hrhs_int hslice
    _ = Real.sqrt (∫ q, f0 q ∂(μβ.prod μγ)) *
          ∫ x, Real.sqrt (∫ z, f1 (x, z) ∂μγ) * Real.sqrt (∫ y, f2 (x, y) ∂μβ) ∂μα :=
        integral_const_mul _ _
    _ ≤ Real.sqrt (∫ q, f0 q ∂(μβ.prod μγ)) *
          (Real.sqrt (∫ x, ∫ z, f1 (x, z) ∂μγ ∂μα) * Real.sqrt (∫ x, ∫ y, f2 (x, y) ∂μβ ∂μα)) :=
        mul_le_mul_of_nonneg_left (integral_sqrt_mul_le h1_int h2_int h1_nn h2_nn) (Real.sqrt_nonneg _)
    _ = Real.sqrt (∫ q, f0 q ∂(μβ.prod μγ)) *
          Real.sqrt (∫ q, f1 q ∂(μα.prod μγ)) *
          Real.sqrt (∫ q, f2 q ∂(μα.prod μβ)) := by
        rw [← integral_prod _ hf1, ← integral_prod _ hf2, mul_assoc]

/-! ## 2. Product-measure associativity & swap helpers -/

lemma prodAssoc_preserving {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) [SFinite μα] [SFinite μβ] [SFinite μγ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ)
      ((μα.prod μβ).prod μγ) (μα.prod (μβ.prod μγ)) := by
  refine ⟨MeasurableEquiv.prodAssoc.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf MeasurableEquiv.prodAssoc.measurable,
    lintegral_prod (fun a : (α × β) × γ => f (MeasurableEquiv.prodAssoc a))
      (hf.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable,
    lintegral_prod f hf.aemeasurable]
  have hm1 : Measurable fun p : α × β => ∫⁻ c, f (p.1, p.2, c) ∂μγ :=
    (hf.comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  change (∫⁻ p : α × β, (∫⁻ c : γ, f (p.1, p.2, c) ∂μγ) ∂(μα.prod μβ)) = _
  rw [lintegral_prod (fun p : α × β => ∫⁻ c, f (p.1, p.2, c) ∂μγ) hm1.aemeasurable]
  refine lintegral_congr fun a => ?_
  symm
  exact lintegral_prod (fun q : β × γ => f (a, q))
    (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable

def swapFirstTwo (α β γ : Type*) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    (β × α × γ) ≃ᵐ (α × β × γ) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl γ)).trans MeasurableEquiv.prodAssoc)

lemma swapFirstTwo_preserving {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) [SFinite μα] [SFinite μβ] [SFinite μγ] :
    MeasurePreserving (swapFirstTwo α β γ) (μβ.prod (μα.prod μγ)) (μα.prod (μβ.prod μγ)) :=
  (prodAssoc_preserving μα μβ μγ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μγ)).comp
      (prodAssoc_preserving μβ μα μγ).symm)

/-! ## 3. Zero-BC 3D Pipe Loomis–Whitney (`L³` and `L⁶` from `H¹₀`) -/

private def cube3Equiv : (ℝ × ℝ × ℝ) ≃ᵐ Space3 :=
  { toFun := fun p => mkSpace3 p.1 p.2.1 p.2.2
    invFun := fun x => (x 0, x 1, x 2)
    left_inv := fun ⟨_, _, _⟩ => rfl
    right_inv := fun x => by ext i; fin_cases i <;> rfl
    measurable_toFun := by
      change Measurable (fun p : ℝ × ℝ × ℝ => mkSpace3 p.1 p.2.1 p.2.2)
      have he : (fun p : ℝ × ℝ × ℝ => mkSpace3 p.1 p.2.1 p.2.2) =
          fun p => p.1 • basis3 0 + p.2.1 • basis3 1 + p.2.2 • basis3 2 := by
        funext p; ext i; fin_cases i <;> simp [mkSpace3, basis3]
      rw [he]; fun_prop
    measurable_invFun := by
      change Measurable (fun x : Space3 => (x 0, x 1, x 2))
      have h0 : Measurable (fun x : Space3 => x 0) := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
      have h1 : Measurable (fun x : Space3 => x 1) := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable
      have h2 : Measurable (fun x : Space3 => x 2) := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable
      exact h0.prodMk (h1.prodMk h2) }

private lemma cube3_preserving : MeasurePreserving cube3Equiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) volume volume :=
    (prodAssoc_preserving (volume : Measure ℝ) volume volume).symm
  have h2 : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => (planeEquiv q.1, q.2)) volume volume :=
    plane_preserving.prod (MeasurePreserving.id volume)
  have hcomp := assemble_preserving.comp (h2.comp h1)
  have hfun : (assemble ∘ (fun q : (ℝ × ℝ) × ℝ => (planeEquiv q.1, q.2)) ∘
      (MeasurableEquiv.prodAssoc.symm : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ)) = cube3Equiv := by
    funext ⟨x0, x1, x2⟩; ext i
    fin_cases i <;> simp [cube3Equiv, assemble_point, planeEquiv_apply, mkSpace3, MeasurableEquiv.prodAssoc]
  rwa [hfun] at hcomp

private lemma pipe_chord_bound_0 {g : Space3 → ℝ}
    (hg_sm : ContDiffOn ℝ ∞ g closedPipe) (hg_nn : ∀ x ∈ closedPipe, 0 ≤ g x)
    (hg_wall : ∀ x, radSq3 x = 1 → g x = 0)
    {x0 x1 z : ℝ} (hpo : mkSpace3 x0 x1 z ∈ PipeOpen) :
    g (mkSpace3 x0 x1 z) ≤ ∫ s in Ioo (-1 : ℝ) 1,
      if mkSpace3 s x1 z ∈ PipeOpen then |partial3 0 g (mkSpace3 s x1 z)| else 0 := by
  have hpo_rad : x0 ^ 2 + x1 ^ 2 < 1 := hpo
  have hg0 : 0 ≤ g (mkSpace3 x0 x1 z) := hg_nn _ (open_sub_closed hpo)
  let a := Real.sqrt (1 - x1 ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith [hpo_rad, sq_nonneg x0])
  have ha_sq : a ^ 2 = 1 - x1 ^ 2 := Real.sq_sqrt (by nlinarith [hpo_rad, sq_nonneg x0])
  have hx0_in : x0 ∈ Icc (-a) a := ⟨by nlinarith, by nlinarith⟩
  have hpath_c : Continuous (fun s : ℝ => mkSpace3 s x1 z) := by
    have he : (fun s : ℝ => mkSpace3 s x1 z) = fun s => s • basis3 0 + x1 • basis3 1 + z • basis3 2 := by
      funext s; ext i; fin_cases i <;> simp [mkSpace3, basis3]
    rw [he]; fun_prop
  have hline_cont : ContinuousOn (fun s => g (mkSpace3 s x1 z)) (Icc (-a) a) :=
    hg_sm.continuousOn.comp hpath_c.continuousOn fun s hs => by
      change s ^ 2 + x1 ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq]
  have hline_zero : g (mkSpace3 (-a) x1 z) = 0 := hg_wall _ (by change (-a) ^ 2 + x1 ^ 2 = 1; nlinarith [ha_sq])
  have hline_deriv : ∀ s ∈ Ioo (-a) a, HasDerivAt (fun t => g (mkSpace3 t x1 z)) (partial3 0 g (mkSpace3 s x1 z)) s := by
    intro s hs
    have hmem : mkSpace3 s x1 z ∈ PipeOpen := by change s ^ 2 + x1 ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
    have hfd := ((hg_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hmem)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun t : ℝ => mkSpace3 t x1 z) (basis3 0) s := by
      have he : (fun t : ℝ => mkSpace3 t x1 z) = fun t => mkSpace3 0 x1 z + t • basis3 0 := by
        funext t; ext i; fin_cases i <;> simp [mkSpace3, basis3]
      rw [he]; simpa using ((hasDerivAt_id' s).smul_const (basis3 0)).const_add (mkSpace3 0 x1 z)
    exact hfd.hasFDerivAt.comp_hasDerivAt s hpath
  have hline_int : IntegrableOn (fun s => partial3 0 g (mkSpace3 s x1 z)) (Ioo (-a) a) := by
    let d0 : Space3 → ℝ := fun y => fderivWithin ℝ g closedPipe y (basis3 0)
    have hd0_c : ContinuousOn d0 closedPipe :=
      ((hg_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hi_d0 : IntegrableOn (fun s => d0 (mkSpace3 s x1 z)) (Ioo (-a) a) :=
      ((hd0_c.comp hpath_c.continuousOn fun s hs => by
        change s ^ 2 + x1 ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq]).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    refine hi_d0.congr_fun (fun s hs => ?_) measurableSet_Ioo
    have hmem : mkSpace3 s x1 z ∈ PipeOpen := by change s ^ 2 + x1 ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
    unfold d0 partial3
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 0))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hmem) open_sub_closed))
  have hftc := abs_le_integral_deriv_of_zero_left (by linarith : -a ≤ a) hline_cont hline_zero hline_deriv hline_int hx0_in
  rw [abs_of_nonneg hg0] at hftc
  refine hftc.trans ?_
  have hsub : Ioo (-a) a ⊆ Ioo (-1 : ℝ) 1 :=
    Ioo_subset_Ioo (by nlinarith [ha_sq, sq_nonneg x1]) (by nlinarith [ha_sq, sq_nonneg x1])
  have hline_abs : IntegrableOn (fun s => |partial3 0 g (mkSpace3 s x1 z)|) (Ioo (-a) a) := by
    change Integrable (fun s => |partial3 0 g (mkSpace3 s x1 z)|) (volume.restrict (Ioo (-a) a))
    simpa only [Real.norm_eq_abs] using hline_int.norm
  have hcongr : (∫ s in Ioo (-a) a, |partial3 0 g (mkSpace3 s x1 z)|) =
      ∫ s in Ioo (-a) a, (if mkSpace3 s x1 z ∈ PipeOpen then |partial3 0 g (mkSpace3 s x1 z)| else 0) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      have hmem : mkSpace3 s x1 z ∈ PipeOpen := by change s ^ 2 + x1 ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
      rw [ite_eq_left hmem]
  have hsub_ind : IntegrableOn (fun s => if mkSpace3 s x1 z ∈ PipeOpen then |partial3 0 g (mkSpace3 s x1 z)| else 0) (Ioo (-a) a) :=
    hline_abs.congr_fun (fun s hs => by
      have hmem : mkSpace3 s x1 z ∈ PipeOpen := by change s ^ 2 + x1 ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
      rw [ite_eq_left hmem]) measurableSet_Ioo
  have hI_int : IntegrableOn (fun s => if mkSpace3 s x1 z ∈ PipeOpen then |partial3 0 g (mkSpace3 s x1 z)| else 0) (Ioo (-1 : ℝ) 1) := by
    have hAE : ∀ s ∈ Ioo (-1 : ℝ) 1,
        (if mkSpace3 s x1 z ∈ PipeOpen then |partial3 0 g (mkSpace3 s x1 z)| else 0) =
        (Ioo (-a) a).indicator (fun s => if mkSpace3 s x1 z ∈ PipeOpen then |partial3 0 g (mkSpace3 s x1 z)| else 0) s := by
      intro s _
      by_cases hmem : s ∈ Ioo (-a) a
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]
        have hnot : mkSpace3 s x1 z ∉ PipeOpen := by
          change ¬(s ^ 2 + x1 ^ 2 < 1); intro hlt; apply hmem; constructor <;> nlinarith [ha_sq, hlt]
        rw [ite_eq_right hnot]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr hsub_ind).integrableOn.congr_fun
      (fun s hs => (hAE s hs).symm) measurableSet_Ioo
  rw [hcongr]
  exact setIntegral_mono_set hI_int (ae_of_all _ fun s => by dsimp only; split_ifs <;> positivity) (Eventually.of_forall hsub)

private lemma pipe_chord_bound_1 {g : Space3 → ℝ}
    (hg_sm : ContDiffOn ℝ ∞ g closedPipe) (hg_nn : ∀ x ∈ closedPipe, 0 ≤ g x)
    (hg_wall : ∀ x, radSq3 x = 1 → g x = 0)
    {x0 x1 z : ℝ} (hpo : mkSpace3 x0 x1 z ∈ PipeOpen) :
    g (mkSpace3 x0 x1 z) ≤ ∫ s in Ioo (-1 : ℝ) 1,
      if mkSpace3 x0 s z ∈ PipeOpen then |partial3 1 g (mkSpace3 x0 s z)| else 0 := by
  have hpo_rad : x0 ^ 2 + x1 ^ 2 < 1 := hpo
  have hg0 : 0 ≤ g (mkSpace3 x0 x1 z) := hg_nn _ (open_sub_closed hpo)
  let a := Real.sqrt (1 - x0 ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith [hpo_rad, sq_nonneg x1])
  have ha_sq : a ^ 2 = 1 - x0 ^ 2 := Real.sq_sqrt (by nlinarith [hpo_rad, sq_nonneg x1])
  have hx1_in : x1 ∈ Icc (-a) a := ⟨by nlinarith, by nlinarith⟩
  have hpath_c : Continuous (fun s : ℝ => mkSpace3 x0 s z) := by
    have he : (fun s : ℝ => mkSpace3 x0 s z) = fun s => x0 • basis3 0 + s • basis3 1 + z • basis3 2 := by
      funext s; ext i; fin_cases i <;> simp [mkSpace3, basis3]
    rw [he]; fun_prop
  have hline_cont : ContinuousOn (fun s => g (mkSpace3 x0 s z)) (Icc (-a) a) :=
    hg_sm.continuousOn.comp hpath_c.continuousOn fun s hs => by
      change x0 ^ 2 + s ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq]
  have hline_zero : g (mkSpace3 x0 (-a) z) = 0 := hg_wall _ (by change x0 ^ 2 + (-a) ^ 2 = 1; nlinarith [ha_sq])
  have hline_deriv : ∀ s ∈ Ioo (-a) a, HasDerivAt (fun t => g (mkSpace3 x0 t z)) (partial3 1 g (mkSpace3 x0 s z)) s := by
    intro s hs
    have hmem : mkSpace3 x0 s z ∈ PipeOpen := by change x0 ^ 2 + s ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
    have hfd := ((hg_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hmem)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun t : ℝ => mkSpace3 x0 t z) (basis3 1) s := by
      have he : (fun t : ℝ => mkSpace3 x0 t z) = fun t => mkSpace3 x0 0 z + t • basis3 1 := by
        funext t; ext i; fin_cases i <;> simp [mkSpace3, basis3]
      rw [he]; simpa using ((hasDerivAt_id' s).smul_const (basis3 1)).const_add (mkSpace3 x0 0 z)
    exact hfd.hasFDerivAt.comp_hasDerivAt s hpath
  have hline_int : IntegrableOn (fun s => partial3 1 g (mkSpace3 x0 s z)) (Ioo (-a) a) := by
    let d1 : Space3 → ℝ := fun y => fderivWithin ℝ g closedPipe y (basis3 1)
    have hd1_c : ContinuousOn d1 closedPipe :=
      ((hg_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hi_d1 : IntegrableOn (fun s => d1 (mkSpace3 x0 s z)) (Ioo (-a) a) :=
      ((hd1_c.comp hpath_c.continuousOn fun s hs => by
        change x0 ^ 2 + s ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq]).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    refine hi_d1.congr_fun (fun s hs => ?_) measurableSet_Ioo
    have hmem : mkSpace3 x0 s z ∈ PipeOpen := by change x0 ^ 2 + s ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
    unfold d1 partial3
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 1))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hmem) open_sub_closed))
  have hftc := abs_le_integral_deriv_of_zero_left (by linarith : -a ≤ a) hline_cont hline_zero hline_deriv hline_int hx1_in
  rw [abs_of_nonneg hg0] at hftc
  refine hftc.trans ?_
  have hsub : Ioo (-a) a ⊆ Ioo (-1 : ℝ) 1 :=
    Ioo_subset_Ioo (by nlinarith [ha_sq, sq_nonneg x0]) (by nlinarith [ha_sq, sq_nonneg x0])
  have hline_abs : IntegrableOn (fun s => |partial3 1 g (mkSpace3 x0 s z)|) (Ioo (-a) a) := by
    change Integrable (fun s => |partial3 1 g (mkSpace3 x0 s z)|) (volume.restrict (Ioo (-a) a))
    simpa only [Real.norm_eq_abs] using hline_int.norm
  have hcongr : (∫ s in Ioo (-a) a, |partial3 1 g (mkSpace3 x0 s z)|) =
      ∫ s in Ioo (-a) a, (if mkSpace3 x0 s z ∈ PipeOpen then |partial3 1 g (mkSpace3 x0 s z)| else 0) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      have hmem : mkSpace3 x0 s z ∈ PipeOpen := by change x0 ^ 2 + s ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
      rw [ite_eq_left hmem]
  have hsub_ind : IntegrableOn (fun s => if mkSpace3 x0 s z ∈ PipeOpen then |partial3 1 g (mkSpace3 x0 s z)| else 0) (Ioo (-a) a) :=
    hline_abs.congr_fun (fun s hs => by
      have hmem : mkSpace3 x0 s z ∈ PipeOpen := by change x0 ^ 2 + s ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
      rw [ite_eq_left hmem]) measurableSet_Ioo
  have hI_int : IntegrableOn (fun s => if mkSpace3 x0 s z ∈ PipeOpen then |partial3 1 g (mkSpace3 x0 s z)| else 0) (Ioo (-1 : ℝ) 1) := by
    have hAE : ∀ s ∈ Ioo (-1 : ℝ) 1,
        (if mkSpace3 x0 s z ∈ PipeOpen then |partial3 1 g (mkSpace3 x0 s z)| else 0) =
        (Ioo (-a) a).indicator (fun s => if mkSpace3 x0 s z ∈ PipeOpen then |partial3 1 g (mkSpace3 x0 s z)| else 0) s := by
      intro s _
      by_cases hmem : s ∈ Ioo (-a) a
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]
        have hnot : mkSpace3 x0 s z ∉ PipeOpen := by
          change ¬(x0 ^ 2 + s ^ 2 < 1); intro hlt; apply hmem; constructor <;> nlinarith [ha_sq, hlt]
        rw [ite_eq_right hnot]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr hsub_ind).integrableOn.congr_fun
      (fun s hs => (hAE s hs).symm) measurableSet_Ioo
  rw [hcongr]
  exact setIntegral_mono_set hI_int (ae_of_all _ fun s => by dsimp only; split_ifs <;> positivity) (Eventually.of_forall hsub)

private lemma pipe_chord_bound_2 {Lz : ℝ} (hL : 0 < Lz) {g : Space3 → ℝ}
    (hg_sm : ContDiffOn ℝ ∞ g closedPipe) (hg_nn : ∀ x ∈ closedPipe, 0 ≤ g x)
    {x0 x1 z : ℝ} (hpo : mkSpace3 x0 x1 z ∈ PipeOpen) (hz : z ∈ Ioo (0 : ℝ) Lz) :
    g (mkSpace3 x0 x1 z) ≤
      Lz⁻¹ * (∫ s in Ioo (0 : ℝ) Lz, if mkSpace3 x0 x1 s ∈ PipeOpen then g (mkSpace3 x0 x1 s) else 0) +
      ∫ s in Ioo (0 : ℝ) Lz, if mkSpace3 x0 x1 s ∈ PipeOpen then |partial3 2 g (mkSpace3 x0 x1 s)| else 0 := by
  have hg0 : 0 ≤ g (mkSpace3 x0 x1 z) := hg_nn _ (open_sub_closed hpo)
  have hpath_c : Continuous (fun s : ℝ => mkSpace3 x0 x1 s) := by
    have he : (fun s : ℝ => mkSpace3 x0 x1 s) = fun s => x0 • basis3 0 + x1 • basis3 1 + s • basis3 2 := by
      funext s; ext i; fin_cases i <;> simp [mkSpace3, basis3]
    rw [he]; fun_prop
  have hline_cont : ContinuousOn (fun s => g (mkSpace3 x0 x1 s)) (Icc 0 Lz) :=
    hg_sm.continuousOn.comp hpath_c.continuousOn fun _ _ => open_sub_closed hpo
  have hline_deriv : ∀ s ∈ Ioo 0 Lz, HasDerivAt (fun t => g (mkSpace3 x0 x1 t)) (partial3 2 g (mkSpace3 x0 x1 s)) s := by
    intro s _
    have hmem : mkSpace3 x0 x1 s ∈ PipeOpen := hpo
    have hfd := ((hg_sm.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hmem)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun t : ℝ => mkSpace3 x0 x1 t) (basis3 2) s := by
      have he : (fun t : ℝ => mkSpace3 x0 x1 t) = fun t => mkSpace3 x0 x1 0 + t • basis3 2 := by
        funext t; ext i; fin_cases i <;> simp [mkSpace3, basis3]
      rw [he]; simpa using ((hasDerivAt_id' s).smul_const (basis3 2)).const_add (mkSpace3 x0 x1 0)
    exact hfd.hasFDerivAt.comp_hasDerivAt s hpath
  have hline_int : IntegrableOn (fun s => partial3 2 g (mkSpace3 x0 x1 s)) (Ioo 0 Lz) := by
    let d2 : Space3 → ℝ := fun y => fderivWithin ℝ g closedPipe y (basis3 2)
    have hd2_c : ContinuousOn d2 closedPipe :=
      ((hg_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hi_d2 : IntegrableOn (fun s => d2 (mkSpace3 x0 x1 s)) (Ioo 0 Lz) :=
      ((hd2_c.comp hpath_c.continuousOn fun _ _ => open_sub_closed hpo).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    refine hi_d2.congr_fun (fun s _ => ?_) measurableSet_Ioo
    have hmem : mkSpace3 x0 x1 s ∈ PipeOpen := hpo
    unfold d2 partial3
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 2))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hmem) open_sub_closed))
  have hftc := abs_le_avg_add_integral_deriv hL hline_cont hline_deriv hline_int (Ioo_subset_Icc_self hz)
  rw [abs_of_nonneg hg0, sub_zero] at hftc
  have hc1 : (∫ s in Ioo (0 : ℝ) Lz, |g (mkSpace3 x0 x1 s)|) =
      ∫ s in Ioo (0 : ℝ) Lz, if mkSpace3 x0 x1 s ∈ PipeOpen then g (mkSpace3 x0 x1 s) else 0 :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ => by
      have hmem : mkSpace3 x0 x1 s ∈ PipeOpen := hpo
      rw [if_pos hmem, abs_of_nonneg (hg_nn _ (open_sub_closed hmem))]
  have hc2 : (∫ s in Ioo (0 : ℝ) Lz, |partial3 2 g (mkSpace3 x0 x1 s)|) =
      ∫ s in Ioo (0 : ℝ) Lz, if mkSpace3 x0 x1 s ∈ PipeOpen then |partial3 2 g (mkSpace3 x0 x1 s)| else 0 :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ => by
      have hmem : mkSpace3 x0 x1 s ∈ PipeOpen := hpo
      rw [if_pos hmem]
  rw [hc1, hc2] at hftc
  exact hftc

/-- Zero-BC 3D Loomis–Whitney on `PipeFund Lz` for any smooth nonnegative scalar `g` vanishing on `∂D`. -/
lemma pipe_loomis_zero {Lz : ℝ} (hL : 0 < Lz) {g : Space3 → ℝ}
    (hg_sm : ContDiffOn ℝ ∞ g closedPipe)
    (hg_nn : ∀ x ∈ closedPipe, 0 ≤ g x)
    (hg_wall : ∀ x, radSq3 x = 1 → g x = 0) :
    ∫ x in PipeFund Lz, g x ^ (3 / 2 : ℝ) ≤
      Real.sqrt (∫ x in PipeFund Lz, |partial3 0 g x|) *
      Real.sqrt (∫ x in PipeFund Lz, |partial3 1 g x|) *
      Real.sqrt (Lz⁻¹ * (∫ x in PipeFund Lz, g x) + ∫ x in PipeFund Lz, |partial3 2 g x|) := by
  let I := Ioo (-1 : ℝ) 1
  let Iz := Ioo (0 : ℝ) Lz
  let μ0 : Measure ℝ := volume.restrict I
  let μ1 : Measure ℝ := volume.restrict I
  let μ2 : Measure ℝ := volume.restrict Iz
  have hμ0 : IsFiniteMeasure μ0 := ⟨by simp [μ0, I]⟩
  have hμ1 : IsFiniteMeasure μ1 := ⟨by simp [μ1, I]⟩
  have hμ2 : IsFiniteMeasure μ2 := ⟨by simp [μ2, Iz]⟩
  let gE : Space3 → ℝ := fun x => if x ∈ PipeOpen then g x else 0
  let dE (i : Fin 3) : Space3 → ℝ := fun x => if x ∈ PipeOpen then |partial3 i g x| else 0
  have hpre_sub : cube3Equiv ⁻¹' PipeFund Lz ⊆ I ×ˢ (I ×ˢ Iz) := by
    intro p hp
    have h01 : p.1 ^ 2 + p.2.1 ^ 2 < 1 := by simpa [cube3Equiv, PipeFund, mkSpace3] using hp.1
    have h0 : p.1 ^ 2 < 1 := by linarith [h01, sq_nonneg p.2.1]
    have h1 : p.2.1 ^ 2 < 1 := by linarith [h01, sq_nonneg p.1]
    have hpz : 0 < p.2.2 ∧ p.2.2 < Lz := by simpa [cube3Equiv, PipeFund, mkSpace3] using hp.2
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨⟨by nlinarith, by nlinarith⟩, hpz⟩⟩
  have hcube_int (f : Space3 → ℝ) (hf : Integrable f (pipeMeasure Lz)) :
      Integrable (fun p : ℝ × ℝ × ℝ => if cube3Equiv p ∈ PipeOpen then f (cube3Equiv p) else 0)
        (μ0.prod (μ1.prod μ2)) ∧
      (∫ p, (if cube3Equiv p ∈ PipeOpen then f (cube3Equiv p) else 0) ∂(μ0.prod (μ1.prod μ2))) =
        ∫ x in PipeFund Lz, f x := by
    have hbox_meas : MeasurableSet (I ×ˢ (I ×ˢ Iz)) :=
      measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
    have hprod_eq : μ0.prod (μ1.prod μ2) = volume.restrict (I ×ˢ (I ×ˢ Iz)) := by
      simp only [μ0, μ1, μ2, Measure.prod_restrict]; rfl
    have hind : Integrable ((PipeFund Lz).indicator f) volume :=
      (integrable_indicator_iff (fund_measurable Lz)).mpr hf
    have hcomp := (cube3_preserving.integrable_comp hind.aestronglyMeasurable).mpr hind
    have hmatch : ∀ᵐ p ∂(μ0.prod (μ1.prod μ2)),
        ((PipeFund Lz).indicator f ∘ cube3Equiv) p =
          if cube3Equiv p ∈ PipeOpen then f (cube3Equiv p) else 0 := by
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem hbox_meas] with p hp
      dsimp only [Function.comp_apply]
      by_cases hpo : cube3Equiv p ∈ PipeOpen
      · have hpf : cube3Equiv p ∈ PipeFund Lz := ⟨hpo, hp.2.2⟩
        rw [indicator_of_mem hpf, if_pos hpo]
      · have hpf : cube3Equiv p ∉ PipeFund Lz := fun h => hpo h.1
        rw [indicator_of_notMem hpf, if_neg hpo]
    refine ⟨(hcomp.mono_measure (by rw [hprod_eq]; exact Measure.restrict_le_self)).congr hmatch, ?_⟩
    rw [← integral_congr_ae hmatch, hprod_eq]
    have hsub_ind : (I ×ˢ (I ×ˢ Iz)).indicator ((PipeFund Lz).indicator f ∘ cube3Equiv) =
        ((PipeFund Lz).indicator f ∘ cube3Equiv) := by
      funext p
      by_cases hp : p ∈ I ×ˢ (I ×ˢ Iz)
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp]
        have hnot : cube3Equiv p ∉ PipeFund Lz := fun h => hp (hpre_sub h)
        simp [indicator_of_notMem hnot]
    rw [← integral_indicator hbox_meas, hsub_ind]
    have hcov := cube3_preserving.integral_comp cube3Equiv.measurableEmbedding ((PipeFund Lz).indicator f)
    exact hcov.trans (integral_indicator (fund_measurable Lz))
  have hg_int : Integrable g (pipeMeasure Lz) := continuous_pipe_integrable hg_sm.continuousOn
  have hg32_int : Integrable (fun x => g x ^ (3 / 2 : ℝ)) (pipeMeasure Lz) :=
    continuous_pipe_integrable (hg_sm.continuousOn.rpow_const fun _ _ => Or.inr (by norm_num))
  have hd_int (i : Fin 3) : Integrable (fun x => |partial3 i g x|) (pipeMeasure Lz) := by
    simpa only [Real.norm_eq_abs] using (smooth_partial_integrable hg_sm i).norm
  obtain ⟨hh_int, hh_eq⟩ := hcube_int (fun x => g x ^ (3 / 2 : ℝ)) hg32_int
  obtain ⟨hg_cint, hg_ceq⟩ := hcube_int g hg_int
  obtain ⟨hd0_int, hd0_eq⟩ := hcube_int (fun x => |partial3 0 g x|) (hd_int 0)
  obtain ⟨hd1_int, hd1_eq⟩ := hcube_int (fun x => |partial3 1 g x|) (hd_int 1)
  obtain ⟨hd2_int, hd2_eq⟩ := hcube_int (fun x => |partial3 2 g x|) (hd_int 2)
  let h : ℝ × ℝ × ℝ → ℝ := fun p => if cube3Equiv p ∈ PipeOpen then g (cube3Equiv p) ^ (3 / 2 : ℝ) else 0
  let f0 : ℝ × ℝ → ℝ := fun q => ∫ x0 in I, dE 0 (mkSpace3 x0 q.1 q.2)
  let f1 : ℝ × ℝ → ℝ := fun q => ∫ x1 in I, dE 1 (mkSpace3 q.1 x1 q.2)
  let f2 : ℝ × ℝ → ℝ := fun q => Lz⁻¹ * (∫ z in Iz, gE (mkSpace3 q.1 q.2 z)) + ∫ z in Iz, dE 2 (mkSpace3 q.1 q.2 z)
  have hf0_int : Integrable f0 (μ1.prod μ2) := hd0_int.integral_prod_right
  have hmp_sw := swapFirstTwo_preserving μ0 μ1 μ2
  have hd1_sw := (hmp_sw.integrable_comp hd1_int.aestronglyMeasurable).mpr hd1_int
  have hf1_int : Integrable f1 (μ0.prod μ2) := hd1_sw.integral_prod_right
  have hmp_as := prodAssoc_preserving μ0 μ1 μ2
  have hg_as := (hmp_as.integrable_comp hg_cint.aestronglyMeasurable).mpr hg_cint
  have hd2_as := (hmp_as.integrable_comp hd2_int.aestronglyMeasurable).mpr hd2_int
  have hf2_int : Integrable f2 (μ0.prod μ1) := (hg_as.integral_prod_left.const_mul Lz⁻¹).add hd2_as.integral_prod_left
  have hf0_eq : (∫ q, f0 q ∂(μ1.prod μ2)) = ∫ x in PipeFund Lz, |partial3 0 g x| := by
    rw [← hd0_eq]
    exact (integral_prod_symm _ hd0_int).symm
  have hf1_eq : (∫ q, f1 q ∂(μ0.prod μ2)) = ∫ x in PipeFund Lz, |partial3 1 g x| := by
    rw [← hd1_eq]
    have h1 := hmp_sw.integral_comp (swapFirstTwo ℝ ℝ ℝ).measurableEmbedding
      (fun p : ℝ × ℝ × ℝ => if cube3Equiv p ∈ PipeOpen then |partial3 1 g (cube3Equiv p)| else 0)
    rw [← h1]
    exact (integral_prod_symm _ hd1_sw).symm
  have hf2_eq : (∫ q, f2 q ∂(μ0.prod μ1)) =
      Lz⁻¹ * (∫ x in PipeFund Lz, g x) + ∫ x in PipeFund Lz, |partial3 2 g x| := by
    rw [show (∫ q, f2 q ∂(μ0.prod μ1)) =
        (∫ q, Lz⁻¹ * (∫ z in Iz, gE (mkSpace3 q.1 q.2 z)) ∂(μ0.prod μ1)) +
        (∫ q, (∫ z in Iz, dE 2 (mkSpace3 q.1 q.2 z)) ∂(μ0.prod μ1)) from
        integral_add (hg_as.integral_prod_left.const_mul Lz⁻¹) hd2_as.integral_prod_left]
    rw [integral_const_mul]
    change Lz⁻¹ * (∫ q, (∫ z, ((fun p => if cube3Equiv p ∈ PipeOpen then g (cube3Equiv p) else 0) ∘
        MeasurableEquiv.prodAssoc) (q, z) ∂μ2) ∂(μ0.prod μ1)) +
      (∫ q, (∫ z, ((fun p => if cube3Equiv p ∈ PipeOpen then |partial3 2 g (cube3Equiv p)| else 0) ∘
        MeasurableEquiv.prodAssoc) (q, z) ∂μ2) ∂(μ0.prod μ1)) = _
    rw [← integral_prod _ hg_as, ← integral_prod _ hd2_as]
    have h1 := (prodAssoc_preserving μ0 μ1 μ2).integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding
      (fun p : ℝ × ℝ × ℝ => if cube3Equiv p ∈ PipeOpen then g (cube3Equiv p) else 0)
    have h2 := (prodAssoc_preserving μ0 μ1 μ2).integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding
      (fun p : ℝ × ℝ × ℝ => if cube3Equiv p ∈ PipeOpen then |partial3 2 g (cube3Equiv p)| else 0)
    dsimp only [Function.comp_apply]
    rw [h1, h2, hg_ceq, hd2_eq]
  have hle : ∀ᵐ p ∂(μ0.prod (μ1.prod μ2)), h p ^ 2 ≤ f0 (p.2.1, p.2.2) * f1 (p.1, p.2.2) * f2 (p.1, p.2.1) := by
    have hbox_meas : MeasurableSet (I ×ˢ (I ×ˢ Iz)) :=
      measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
    have hprod_eq : μ0.prod (μ1.prod μ2) = volume.restrict (I ×ˢ (I ×ˢ Iz)) := by
      simp only [μ0, μ1, μ2, Measure.prod_restrict]; rfl
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem hbox_meas] with p hp
    rcases p with ⟨x0, x1, z⟩
    by_cases hpo : mkSpace3 x0 x1 z ∈ PipeOpen
    · have hg0 : 0 ≤ g (mkSpace3 x0 x1 z) := hg_nn _ (open_sub_closed hpo)
      have hb0 : g (mkSpace3 x0 x1 z) ≤ f0 (x1, z) := pipe_chord_bound_0 hg_sm hg_nn hg_wall hpo
      have hb1 : g (mkSpace3 x0 x1 z) ≤ f1 (x0, z) := pipe_chord_bound_1 hg_sm hg_nn hg_wall hpo
      have hb2 : g (mkSpace3 x0 x1 z) ≤ f2 (x0, x1) := pipe_chord_bound_2 hL hg_sm hg_nn hpo hp.2.2
      have hh_sq : h (x0, x1, z) ^ 2 = g (mkSpace3 x0 x1 z) ^ 3 := by
        change (if mkSpace3 x0 x1 z ∈ PipeOpen then g (mkSpace3 x0 x1 z) ^ (3 / 2 : ℝ) else 0) ^ 2 = _
        rw [ite_eq_left hpo, ← Real.rpow_natCast (g _ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hg0]; norm_num
      rw [hh_sq]
      calc g (mkSpace3 x0 x1 z) ^ 3
          = g (mkSpace3 x0 x1 z) * g (mkSpace3 x0 x1 z) * g (mkSpace3 x0 x1 z) := by ring
        _ ≤ f0 (x1, z) * f1 (x0, z) * f2 (x0, x1) :=
            mul_le_mul (mul_le_mul hb0 hb1 hg0 (hg0.trans hb0)) hb2 hg0 (mul_nonneg (hg0.trans hb0) (hg0.trans hb1))
    · have hh0 : h (x0, x1, z) = 0 := by
        change (if mkSpace3 x0 x1 z ∈ PipeOpen then g (mkSpace3 x0 x1 z) ^ (3 / 2 : ℝ) else 0) = 0
        rw [ite_eq_right hpo]
      rw [hh0, zero_pow (by decide : 2 ≠ 0)]
      have h0 : 0 ≤ f0 (x1, z) := integral_nonneg fun s => by dsimp only [dE]; split_ifs <;> positivity
      have h1 : 0 ≤ f1 (x0, z) := integral_nonneg fun s => by dsimp only [dE]; split_ifs <;> positivity
      have h2 : 0 ≤ f2 (x0, x1) := add_nonneg
        (mul_nonneg (inv_nonneg.mpr hL.le) (integral_nonneg fun s => by
          dsimp only [gE]; split_ifs with h'
          · exact hg_nn _ (open_sub_closed h')
          · exact le_rfl))
        (integral_nonneg fun s => by dsimp only [dE]; split_ifs <;> positivity)
      positivity
  have hlw := loomis_whitney_3d hh_int hf0_int hf1_int hf2_int
    (ae_of_all _ fun q => integral_nonneg fun s => by dsimp only [dE]; split_ifs <;> positivity)
    (ae_of_all _ fun q => integral_nonneg fun s => by dsimp only [dE]; split_ifs <;> positivity)
    (ae_of_all _ fun q => add_nonneg
      (mul_nonneg (inv_nonneg.mpr hL.le) (integral_nonneg fun s => by
        dsimp only [gE]; split_ifs with h'
        · exact hg_nn _ (open_sub_closed h')
        · exact le_rfl))
      (integral_nonneg fun s => by dsimp only [dE]; split_ifs <;> positivity))
    hle
  rw [hh_eq, hf0_eq, hf1_eq, hf2_eq] at hlw
  exact hlw

/-- Helper: classical `L²` norm of `partial3 i f` vs `normGradL2Pipe Lz f`. -/
lemma pipe_classical_partial_le_grad {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) (i : Fin 3) :
    HasWeakDerivPipe Lz i f (partial3 i f) ∧
    normL2Pipe Lz (partial3 i f) ≤ normGradL2Pipe Lz f := by
  let di : Space3 → F := fun x => fderivWithin ℝ f closedPipe x (basis3 i)
  have hdi_c : ContinuousOn di closedPipe :=
    ((hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hdi_eq : ∀ x ∈ PipeOpen, partial3 i f x = di x := fun x hx => by
    unfold di partial3
    exact congrArg (fun L : Space3 →L[ℝ] F => L (basis3 i))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)).symm
  have hf_m : MemLp f 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hf.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.continuousOn.norm.pow 2))
  have hdi_m : MemLp di 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hdi_c.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hdi_c.norm.pow 2))
  have hae : di =ᵐ[pipeMeasure Lz] partial3 i f := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (hdi_eq x hx.1).symm
  have hpi_m : MemLp (partial3 i f) 2 (pipeMeasure Lz) := hdi_m.ae_eq hae
  have hwk : HasWeakDerivPipe Lz i f (partial3 i f) := by
    refine ⟨hf_m, hpi_m, fun φ hφ => ?_⟩
    obtain ⟨⟨hc, hper⟩, r, hr, hw⟩ := hφ
    apply ext_inner_left ℝ
    intro v
    have hi1 : Integrable (fun x => partial3 i φ x • f x) (pipeMeasure Lz) :=
      memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hc i) Lz).smul hf_m)
    have hi2 : Integrable (fun x => φ x • partial3 i f x) (pipeMeasure Lz) :=
      memLp_one_iff_integrable.mp ((pipe_continuous_l2 hc.continuous Lz).smul hpi_m)
    change inner ℝ v (∫ x, partial3 i φ x • f x ∂pipeMeasure Lz) =
      inner ℝ v (-(∫ x, φ x • partial3 i f x ∂pipeMeasure Lz))
    rw [inner_neg_right, ← integral_inner hi1 v, ← integral_inner hi2 v]
    have hprod_sm : ContDiffOn ℝ ∞ (fun x => φ x * inner ℝ v (f x)) closedPipe :=
      hc.contDiffOn.mul (contDiffOn_const.inner ℝ hf)
    have hzero := pipe_derivative_zero hL
      (fun x hx => by simp [hw x (by unfold rad3; rw [hx, Real.sqrt_one]; exact hr.le)])
      (fun x hx => by simp [hper x, hp x hx])
      hprod_sm.continuousOn ((hprod_sm.mono open_sub_closed).differentiableOn (by simp)) i
      (smooth_partial_integrable hprod_sm i)
    have hrule : ∀ᵐ x ∂pipeMeasure Lz,
        partial3 i (fun y => φ y * inner ℝ v (f y)) x =
          inner ℝ v (partial3 i φ x • f x) + inner ℝ v (φ x • partial3 i f x) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hd1 := hc.differentiable (by simp) x
      have hd2 := ((hf.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
      unfold partial3
      rw [fderiv_fun_mul hd1 ((differentiableAt_const v).inner ℝ hd2)]
      simp only [add_apply, smul_apply, smul_eq_mul, real_inner_smul_right,
        fderiv_inner_apply ℝ (differentiableAt_const v) hd2,
        fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, inner_zero_left, mul_zero, add_zero]
      ring
    have hsum := (integral_congr_ae hrule).symm.trans hzero
    rw [integral_add (hi1.const_inner v) (hi2.const_inner v)] at hsum
    linarith only [hsum]
  refine ⟨hwk, ?_⟩
  have hwd : weakDerivPipe Lz i f =ᵐ[pipeMeasure Lz] partial3 i f := by
    have hspec : HasWeakDerivPipe Lz i f (weakDerivPipe Lz i f) := by
      rw [weakDerivPipe, dite_eq_left ⟨_, hwk⟩]; exact (⟨_, hwk⟩ : ∃ g, HasWeakDerivPipe Lz i f g).choose_spec
    exact weak_unique hL hspec hwk
  rw [← normL2Pipe_congr_ae hwd]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => normL2Pipe Lz (weakDerivPipe Lz k f) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Helper: `L^p` norm power identity for bounded continuous functions on `PipeFund Lz`. -/
lemma pipe_normLp_pow_eq_integral {Lz : ℝ} {p : ℕ} (hp : 0 < p) {F : Type}
    [NormedAddCommGroup F] {f : Space3 → F} (hf : ContinuousOn f closedPipe) :
    (∫ x in PipeFund Lz, ‖f x‖ ^ p) = normLpPipe Lz p f ^ p := by
  have hp0 : ((p : ℝ≥0∞)) ≠ 0 := by exact_mod_cast hp.ne'
  have hpt : ((p : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top p
  unfold normLpPipe
  rw [eLpNorm_eq_eLpNorm' hp0 hpt]
  unfold eLpNorm'
  simp only [ENNReal.toReal_natCast, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ p, ← Real.rpow_mul ENNReal.toReal_nonneg]
  have hmul : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hp.ne')
  rw [hmul, Real.rpow_one]
  have hint : Integrable (fun x => ‖f x‖ ^ p) (pipeMeasure Lz) :=
    continuous_pipe_integrable (hf.norm.pow p)
  have hlin := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => pow_nonneg (norm_nonneg _) p)
    hint.aestronglyMeasurable
  change (∫ x, ‖f x‖ ^ p ∂pipeMeasure Lz) = _
  rw [hlin]; congr 1
  · apply lintegral_congr_ae; filter_upwards with x
    rw [enorm_eq_nnnorm, ENNReal.rpow_natCast, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
    simp [coe_nnnorm]
  · exact (hf.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)

/-- Zero-BC 3D Sobolev `H¹₀(Ω_L) ↪ L⁶(Ω_L)` inequality for smooth `Lz`-periodic vector fields. -/
theorem pipe_L6_of_H1_zero {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x)
    (hw : ∀ x, radSq3 x = 1 → f x = 0) :
    MemLp f 6 (pipeMeasure Lz) ∧
    normLpPipe Lz 6 f ≤ (4 + Lz⁻¹) * normH1Pipe Lz f := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hf_m6 : MemLp f 6 (pipeMeasure Lz) := by
    have hmeas : AEStronglyMeasurable f (pipeMeasure Lz) :=
      (hf.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    obtain ⟨M, hM⟩ := (compactPipe_isCompact Lz).bddAbove_image ((hf.continuousOn.mono fun _ h => h.1).norm)
    refine MemLp.of_bound hmeas (max M 0) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact (hM (mem_image_of_mem _ (pipeFund_subset_compactPipe Lz hx))).trans (le_max_left _ _)
  refine ⟨hf_m6, ?_⟩
  let g : Space3 → ℝ := fun x => ‖f x‖ ^ 4
  have hg_sm : ContDiffOn ℝ ∞ g closedPipe := by
    have he : g = fun x => (inner ℝ (f x) (f x)) ^ 2 := funext fun x => by
      dsimp only [g]; rw [real_inner_self_eq_norm_sq]; ring
    rw [he]; exact (hf.inner ℝ hf).pow 2
  have hg_nn : ∀ x ∈ closedPipe, 0 ≤ g x := fun x _ => by dsimp only [g]; positivity
  have hg_wall : ∀ x, radSq3 x = 1 → g x = 0 := fun x hx => by dsimp only [g]; rw [hw x hx]; simp
  have hlw := pipe_loomis_zero hL hg_sm hg_nn hg_wall
  have hdg_le (i : Fin 3) : ∀ x ∈ PipeOpen, |partial3 i g x| ≤ 4 * ‖f x‖ ^ 3 * ‖partial3 i f x‖ := by
    intro x hx
    have hfd := ((hf.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have he : g = fun y => (inner ℝ (f y) (f y)) ^ 2 := funext fun y => by
      dsimp only [g]; rw [real_inner_self_eq_norm_sq]; ring
    have hder : partial3 i g x = 4 * ‖f x‖ ^ 2 * inner ℝ (f x) (partial3 i f x) := by
      unfold partial3; rw [he]
      have h1 : HasFDerivAt (fun y => inner ℝ (f y) (f y))
          (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x)) x := by
        have hi := hfd.hasFDerivAt.inner ℝ hfd.hasFDerivAt
        refine hi.congr_fderiv ?_
        ext v; simp [real_inner_comm]; ring
      have h2 := h1.pow 2
      rw [h2.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
      ring
    rw [hder, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (sq_nonneg _)]
    calc 4 * ‖f x‖ ^ 2 * |inner ℝ (f x) (partial3 i f x)|
        ≤ 4 * ‖f x‖ ^ 2 * (‖f x‖ * ‖partial3 i f x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ = 4 * ‖f x‖ ^ 3 * ‖partial3 i f x‖ := by ring
  have hI6 : (∫ x in PipeFund Lz, ‖f x‖ ^ 6) = normLpPipe Lz 6 f ^ 6 :=
    pipe_normLp_pow_eq_integral (p := 6) (by decide) hf.continuousOn
  have hg32_eq : (∫ x in PipeFund Lz, g x ^ (3 / 2 : ℝ)) = normLpPipe Lz 6 f ^ 6 := by
    rw [← hI6]
    refine setIntegral_congr_fun (fund_measurable Lz) fun x _ => ?_
    dsimp only [g]
    rw [← Real.rpow_natCast ‖f x‖ 4, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  set N6 := normLpPipe Lz 6 f
  set H1 := normH1Pipe Lz f
  have hN6_nn : 0 ≤ N6 := ENNReal.toReal_nonneg
  have hH1_nn : 0 ≤ H1 := normH1Pipe_nonneg _ _
  have hdi_bd (i : Fin 3) : (∫ x in PipeFund Lz, |partial3 i g x|) ≤ 4 * N6 ^ 3 * H1 := by
    have hi_lhs : Integrable (fun x => |partial3 i g x|) (pipeMeasure Lz) := by
      simpa only [Real.norm_eq_abs] using (smooth_partial_integrable hg_sm i).norm
    have hi_f6 : Integrable (fun x => ‖f x‖ ^ 6) (pipeMeasure Lz) := continuous_pipe_integrable (hf.continuousOn.norm.pow 6)
    have hpi_wk := pipe_classical_partial_le_grad hL hf hp i
    have hi_d2 : Integrable (fun x => ‖partial3 i f x‖ ^ 2) (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm hpi_wk.1.2.1.aestronglyMeasurable).mp hpi_wk.1.2.1
    have hcs := integral_sqrt_mul_le hi_f6 hi_d2
      (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) 6) (ae_of_all _ fun _ => sq_nonneg _)
    have hpt : ∀ᵐ x ∂pipeMeasure Lz, |partial3 i g x| ≤ 4 * (Real.sqrt (‖f x‖ ^ 6) * Real.sqrt (‖partial3 i f x‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have h1 : Real.sqrt (‖f x‖ ^ 6) = ‖f x‖ ^ 3 := by
        rw [show ‖f x‖ ^ 6 = (‖f x‖ ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg (norm_nonneg _) 3)]
      have h2 : Real.sqrt (‖partial3 i f x‖ ^ 2) = ‖partial3 i f x‖ := Real.sqrt_sq (norm_nonneg _)
      rw [h1, h2]; exact (hdg_le i x hx.1).trans_eq (by ring)
    have hrhs_int : Integrable (fun x => 4 * (Real.sqrt (‖f x‖ ^ 6) * Real.sqrt (‖partial3 i f x‖ ^ 2))) (pipeMeasure Lz) :=
      ((memLp_sqrt_two hi_f6 (ae_of_all _ fun _ => by positivity)).integrable_mul
        (memLp_sqrt_two hi_d2 (ae_of_all _ fun _ => sq_nonneg _))).const_mul 4
    have hmono := (integral_mono_ae hi_lhs hrhs_int hpt).trans_eq (integral_const_mul 4 _)
    refine hmono.trans ((mul_le_mul_of_nonneg_left hcs (by norm_num)).trans ?_)
    have hs1 : Real.sqrt (∫ x, ‖f x‖ ^ 6 ∂pipeMeasure Lz) = N6 ^ 3 := by
      change Real.sqrt (∫ x in PipeFund Lz, ‖f x‖ ^ 6) = N6 ^ 3
      rw [hI6, show N6 ^ 6 = (N6 ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hN6_nn 3)]
    have hs2 : Real.sqrt (∫ x, ‖partial3 i f x‖ ^ 2 ∂pipeMeasure Lz) ≤ H1 := by
      rw [← normL2Pipe_sq_eq_integral hpi_wk.1.2.1, Real.sqrt_sq (show 0 ≤ normL2Pipe Lz (partial3 i f) from ENNReal.toReal_nonneg)]
      exact hpi_wk.2.trans (normGradL2Pipe_le_normH1Pipe f)
    rw [hs1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 (pow_nonneg hN6_nn 3)) (by norm_num)
  have hg_bd : (∫ x in PipeFund Lz, g x) ≤ N6 ^ 3 * H1 := by
    have hi_f6 : Integrable (fun x => ‖f x‖ ^ 6) (pipeMeasure Lz) := continuous_pipe_integrable (hf.continuousOn.norm.pow 6)
    have hf_m2 : MemLp f 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hf.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hf.continuousOn.norm.pow 2))
    have hi_f2 : Integrable (fun x => ‖f x‖ ^ 2) (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm hf_m2.aestronglyMeasurable).mp hf_m2
    have hcs := integral_sqrt_mul_le hi_f6 hi_f2
      (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) 6) (ae_of_all _ fun _ => sq_nonneg _)
    have heq : (∫ x in PipeFund Lz, g x) = ∫ x, Real.sqrt (‖f x‖ ^ 6) * Real.sqrt (‖f x‖ ^ 2) ∂pipeMeasure Lz := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [g]
      rw [show ‖f x‖ ^ 6 = (‖f x‖ ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg (norm_nonneg _) 3),
        Real.sqrt_sq (norm_nonneg _)]; ring
    rw [heq]
    refine hcs.trans ?_
    have hs1 : Real.sqrt (∫ x, ‖f x‖ ^ 6 ∂pipeMeasure Lz) = N6 ^ 3 := by
      change Real.sqrt (∫ x in PipeFund Lz, ‖f x‖ ^ 6) = N6 ^ 3
      rw [hI6, show N6 ^ 6 = (N6 ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hN6_nn 3)]
    have hs2 : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂pipeMeasure Lz) ≤ H1 := by
      rw [← normL2Pipe_sq_eq_integral hf_m2, Real.sqrt_sq (show 0 ≤ normL2Pipe Lz f from ENNReal.toReal_nonneg)]
      exact normL2Pipe_le_normH1Pipe f
    rw [hs1]
    exact mul_le_mul_of_nonneg_left hs2 (pow_nonneg hN6_nn 3)
  have hcomb : N6 ^ 6 ≤ (4 + Lz⁻¹) ^ (3 / 2 : ℝ) * (N6 ^ 3 * H1) ^ (3 / 2 : ℝ) := by
    rw [← hg32_eq]
    have h3 : Lz⁻¹ * (∫ x in PipeFund Lz, g x) + ∫ x in PipeFund Lz, |partial3 2 g x| ≤
        (4 + Lz⁻¹) * (N6 ^ 3 * H1) := by
      have h1 := mul_le_mul_of_nonneg_left hg_bd (inv_nonneg.mpr hL.le)
      have h2 := hdi_bd 2
      linarith
    have h0' : (∫ x in PipeFund Lz, |partial3 0 g x|) ≤ (4 + Lz⁻¹) * (N6 ^ 3 * H1) := by
      have h0 := hdi_bd 0
      have hnn : 0 ≤ Lz⁻¹ * (N6 ^ 3 * H1) := by positivity
      linarith only [h0, hnn]
    have h1' : (∫ x in PipeFund Lz, |partial3 1 g x|) ≤ (4 + Lz⁻¹) * (N6 ^ 3 * H1) := by
      have h1 := hdi_bd 1
      have hnn : 0 ≤ Lz⁻¹ * (N6 ^ 3 * H1) := by positivity
      linarith only [h1, hnn]
    have hr := hlw.trans (mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt h0') (Real.sqrt_le_sqrt h1')
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _) (by positivity))
    refine hr.trans_eq ?_
    have ha (x : ℝ) (hx : 0 ≤ x) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
      rcases hx.eq_or_lt with rfl | hpos
      · norm_num
      · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
    calc Real.sqrt ((4 + Lz⁻¹) * (N6 ^ 3 * H1)) * Real.sqrt ((4 + Lz⁻¹) * (N6 ^ 3 * H1)) *
            Real.sqrt ((4 + Lz⁻¹) * (N6 ^ 3 * H1))
        = ((4 + Lz⁻¹) * (N6 ^ 3 * H1)) ^ (1 / 2 : ℝ) * ((4 + Lz⁻¹) * (N6 ^ 3 * H1)) ^ (1 / 2 : ℝ) *
            ((4 + Lz⁻¹) * (N6 ^ 3 * H1)) ^ (1 / 2 : ℝ) := by simp only [Real.sqrt_eq_rpow]
      _ = ((4 + Lz⁻¹) * (N6 ^ 3 * H1)) ^ (3 / 2 : ℝ) := ha _ (by positivity)
      _ = (4 + Lz⁻¹) ^ (3 / 2 : ℝ) * (N6 ^ 3 * H1) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
  rcases hN6_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hpow : (N6 ^ 3 * H1) ^ (3 / 2 : ℝ) = N6 ^ (9 / 2 : ℝ) * H1 ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hH1_nn, ← Real.rpow_natCast N6 3, ← Real.rpow_mul hN6_nn]
      norm_num
    rw [hpow] at hcomb
    have hdiv : N6 ^ (3 / 2 : ℝ) ≤ (4 + Lz⁻¹) ^ (3 / 2 : ℝ) * H1 ^ (3 / 2 : ℝ) := by
      have hmul : N6 ^ (9 / 2 : ℝ) * N6 ^ (3 / 2 : ℝ) = N6 ^ 6 := by
        rw [← Real.rpow_add hpos]; norm_num
      have hpos9 : 0 < N6 ^ (9 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
      rw [← hmul] at hcomb
      exact le_of_mul_le_mul_left (hcomb.trans_eq (by ring)) hpos9
    rw [← Real.mul_rpow (by positivity : 0 ≤ 4 + Lz⁻¹) hH1_nn] at hdiv
    have h23 := Real.rpow_le_rpow (Real.rpow_nonneg hN6_nn _) hdiv (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul hN6_nn, ← Real.rpow_mul (by positivity : 0 ≤ (4 + Lz⁻¹) * H1)] at h23
    norm_num at h23
    exact h23

end PipePoiseuille
