-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AxialPairing
public import PipePoiseuille.Proofs.SlabEquation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constructing kinetic slabs from a strong perturbed Navier--Stokes solution

On any positive subinterval `[b, c] ⊆ (0, T]`, the weighted fluctuation `w` and all
terms in its momentum equation (as well as their axial and time derivatives) extend
smoothly to the compact cylinder `[b, c] × closedPipe`. This yields explicit `KineticSlab`
witnesses satisfying `kineticSlabLaw` for `none`, `some Zdirection`, and `some Tdirection`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Convex-domain smoothness of parametric integrals -/

lemma closedPipe_convex : Convex ℝ closedPipe := by
  intro x hx y hy a b ha hb hab
  have hs (s t : ℝ) : (a * s + b * t) ^ 2 ≤ a * s ^ 2 + b * t ^ 2 := by
    have h : a * s ^ 2 + b * t ^ 2 - (a * s + b * t) ^ 2 = a * b * (s - t) ^ 2 := by
      linear_combination -(a * s ^ 2 + b * t ^ 2) * hab
    exact sub_nonneg.mp (by rw [h]; positivity)
  change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤ 1
  apply le_trans (add_le_add (hs (x 0) (y 0)) (hs (x 1) (y 1)))
  change x 0 ^ 2 + x 1 ^ 2 ≤ 1 at hx
  change y 0 ^ 2 + y 1 ^ 2 ≤ 1 at hy
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb, hab]

def closedTube (T : ℝ) : Set (ℝ × Space3) := Ioo 0 T ×ˢ closedPipe

lemma closedTube_convex (T : ℝ) : Convex ℝ (closedTube T) :=
  (convex_Ioo (0 : ℝ) T).prod closedPipe_convex

lemma closedTube_unique (T : ℝ) : UniqueDiffOn ℝ (closedTube T) :=
  (uniqueDiffOn_Ioo (0 : ℝ) T).prod closedPipe_unique

lemma tube_sub_closedTube (T : ℝ) : Tube T ⊆ closedTube T :=
  Set.prod_mono (Set.Subset.refl _) open_sub_closed

/-- Differentiating an integral over `(0, L)` with respect to a parameter in a convex set `S`. -/
lemma hasFDerivWithinAt_integral_convex {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set E} (hS : Convex ℝ S) {L : ℝ} (hL : 0 ≤ L)
    {f : E → ℝ → F} {df : E → ℝ → E →L[ℝ] F}
    (hc : ∀ y ∈ S, ContinuousOn (f y) (Icc 0 L))
    (hdc : ContinuousOn (fun p : E × ℝ => df p.1 p.2) (S ×ˢ Icc 0 L))
    (hd : ∀ y ∈ S, ∀ z ∈ Icc 0 L, HasFDerivWithinAt (fun t => f t z) (df y z) S y)
    {x : E} (hx : x ∈ S) :
    HasFDerivWithinAt (fun y => ∫ z in Ioo 0 L, f y z) (∫ z in Ioo 0 L, df x z) S x := by
  have hdx_cont : ContinuousOn (df x) (Icc 0 L) :=
    hdc.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hx, hz⟩)
  have hdx_int : IntegrableOn (df x) (Ioo 0 L) :=
    hdx_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfx_int : IntegrableOn (f x) (Ioo 0 L) :=
    (hc x hx).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set η : ℝ := ε / (L + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hcover : ∀ z ∈ Icc (0 : ℝ) L, ∃ δ > 0, ∀ y ∈ S, ∀ w ∈ Icc (0 : ℝ) L,
      ‖y - x‖ < δ → |w - z| < δ → ‖df y w - df x z‖ < η / 2 := by
    intro z hz
    have hcont := hdc (x, z) ⟨hx, hz⟩
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont (η / 2) (half_pos hη)
    refine ⟨δ, hδ, fun y hy w hw hyx hwz => ?_⟩
    have hdist : dist (y, w) (x, z) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rwa [dist_eq_norm], by rwa [Real.dist_eq]⟩
    simpa [dist_eq_norm] using hball ⟨hy, hw⟩ hdist
  choose δ_fun hδ_pos hδ_bound using fun z : Icc (0 : ℝ) L => hcover z.1 z.2
  have hopen_cov : Icc (0 : ℝ) L ⊆ ⋃ z : Icc (0 : ℝ) L, Metric.ball z.1 (δ_fun z) := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hδ_pos ⟨w, hw⟩)⟩
  obtain ⟨t_fin, ht_cov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).elim_finite_subcover
    (fun z : Icc (0 : ℝ) L => Metric.ball z.1 (δ_fun z))
    (fun _ => Metric.isOpen_ball) hopen_cov
  have hne : t_fin.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) L := ⟨le_rfl, hL⟩
    have := ht_cov h0
    simp [h] at this
  set δ : ℝ := t_fin.inf' hne (fun z => δ_fun z)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun z _ => hδ_pos z
  have hunif : ∀ y ∈ S, ‖y - x‖ < δ → ∀ z ∈ Icc (0 : ℝ) L, ‖df y z - df x z‖ ≤ η := by
    intro y hy hyx z hz
    have hmem := ht_cov hz
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨u, hu_mem, hzu⟩ := hmem
    have hδ_le : δ ≤ δ_fun u := Finset.inf'_le (f := fun z => δ_fun z) hu_mem
    have hzu' : |z - u.1| < δ_fun u := by simpa [Real.dist_eq] using hzu
    have h1 := hδ_bound u y hy z hz (hyx.trans_le hδ_le) hzu'
    have h2 := hδ_bound u x hx z hz (by simpa using hδ_pos u) hzu'
    calc ‖df y z - df x z‖
        = ‖(df y z - df x u.1) - (df x z - df x u.1)‖ := by congr 1; abel
      _ ≤ ‖df y z - df x u.1‖ + ‖df x z - df x u.1‖ := norm_sub_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add h1.le h2.le
      _ = η := add_halves η
  rw [Filter.eventually_iff]
  have hnhds : {y : E | ‖y - x‖ < δ} ∈ 𝓝 x := by
    simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds x hδ
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with y hyx hyS
  have hyx' : ‖y - x‖ < δ := hyx
  have hfy_int : IntegrableOn (f y) (Ioo 0 L) :=
    (hc y hyS).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hdiff_int : IntegrableOn (fun z => f y z - f x z) (Ioo 0 L) := hfy_int.sub hfx_int
  have hlin_int : IntegrableOn (fun z => df x z (y - x)) (Ioo 0 L) :=
    ((hdx_cont.clm_apply continuousOn_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have happly : (∫ z in Ioo 0 L, df x z) (y - x) = ∫ z in Ioo 0 L, df x z (y - x) :=
    ContinuousLinearMap.integral_apply hdx_int (y - x)
  rw [happly, ← integral_sub hfy_int hfx_int, ← integral_sub hdiff_int hlin_int]
  have hpt : ∀ z ∈ Icc (0 : ℝ) L, ‖f y z - f x z - df x z (y - x)‖ ≤ η * ‖y - x‖ := by
    intro z hz
    let γ : ℝ → E := fun s => x + s • (y - x)
    let g : ℝ → F := fun s => f (γ s) z - s • df x z (y - x)
    have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S := fun s hs => by
      have heq : γ s = (1 - s) • x + s • y := by dsimp only [γ]; module
      rw [heq]
      exact hS hx hyS (by linarith [hs.2]) hs.1 (by ring)
    have hγ_dist : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s - x‖ < δ := fun s hs => by
      have heq : γ s - x = s • (y - x) := by dsimp only [γ]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hyx'
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt g ((df (γ s) z - df x z) (y - x)) (Icc 0 1) s := fun s hs => by
      have hγd : HasDerivWithinAt γ (y - x) (Icc 0 1) s := by
        simpa [γ] using (((hasDerivAt_id s).smul_const (y - x)).const_add x).hasDerivWithinAt
      have hf1 : HasDerivWithinAt (fun r => f (γ r) z) (df (γ s) z (y - x)) (Icc 0 1) s :=
        (hd (γ s) (hγ_mem s hs) z hz).comp_hasDerivWithinAt s hγd (fun r hr => hγ_mem r hr)
      have hf2 : HasDerivWithinAt (fun r => r • df x z (y - x)) (df x z (y - x)) (Icc 0 1) s := by
        simpa using ((hasDerivAt_id s).smul_const (df x z (y - x))).hasDerivWithinAt
      exact (hf1.sub hf2).congr_deriv (by simp)
    have hg_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖(df (γ s) z - df x z) (y - x)‖ ≤ η * ‖y - x‖ := fun s hs =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hunif (γ s) (hγ_mem s hs) (hγ_dist s hs) z hz) (norm_nonneg _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => hg_deriv s hs) (fun s hs => hg_bound s hs) (convex_Icc (0 : ℝ) 1)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    have hg10 : g 1 - g 0 = f y z - f x z - df x z (y - x) := by
      dsimp only [g, γ]
      simp only [one_smul, zero_smul, add_sub_cancel, add_zero, sub_zero]
      abel
    rw [hg10] at hmvt
    rw [sub_zero, norm_one, mul_one] at hmvt
    exact hmvt
  calc ‖∫ z in Ioo 0 L, (f y z - f x z - df x z (y - x))‖
      ≤ ∫ z in Ioo 0 L, ‖f y z - f x z - df x z (y - x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _z in Ioo 0 L, (η * ‖y - x‖) := by
        apply integral_mono_ae (hdiff_int.sub hlin_int).norm (integrableOn_const (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        exact hpt z (Ioo_subset_Icc_self hz)
    _ = L * (η * ‖y - x‖) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hL),
          sub_zero]
    _ ≤ ε * ‖y - x‖ := by
        have hLle : L * η ≤ ε := by
          dsimp only [η]
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith [hε]
        calc L * (η * ‖y - x‖) = (L * η) * ‖y - x‖ := by ring
          _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hLle (norm_nonneg _)

/-- `C^∞` smoothness of a parametric integral over `(0, L)` on any convex `UniqueDiffOn` set `S`. -/
theorem smooth_integral_convex {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set E} (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S) {L : ℝ} (hL : 0 ≤ L)
    {f : E × ℝ → F} (hf : ContDiffOn ℝ ∞ f (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ z in Ioo 0 L, f (x, z)) S := by
  have hind : ∀ (n : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (h : E × ℝ → G), ContDiffOn ℝ ∞ h (S ×ˢ univ) →
      ContDiffOn ℝ n (fun x => ∫ z in Ioo 0 L, h (x, z)) S := by
    intro n
    induction n with
    | zero =>
      intro G _ _ _ h hh
      let ι := ContinuousLinearMap.inl ℝ E ℝ
      let d : E × ℝ → E →L[ℝ] G := fun p => (fderivWithin ℝ h (S ×ˢ univ) p).comp ι
      have hSu' : UniqueDiffOn ℝ (S ×ˢ (univ : Set ℝ)) := hSu.prod uniqueDiffOn_univ
      have hd : ContDiffOn ℝ ∞ d (S ×ˢ univ) :=
        (hh.fderivWithin hSu' (m := ∞) (by simp)).clm_comp contDiffOn_const
      have hdiff : DifferentiableOn ℝ (fun x => ∫ z in Ioo 0 L, h (x, z)) S := fun x hx =>
        (hasFDerivWithinAt_integral_convex hS hL (f := fun y z => h (y, z)) (df := fun y z => d (y, z))
          (fun y hy => hh.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hy, mem_univ _⟩))
          (hd.continuousOn.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
          (fun y hy z _ => by
            have ha : HasFDerivWithinAt (fun t => (t, z)) ι S y :=
              (hasFDerivWithinAt_id y S).prodMk (hasFDerivWithinAt_const z y S)
            have hfu := (hh.differentiableOn (by simp) (y, z) ⟨hy, mem_univ _⟩).hasFDerivWithinAt
            exact hfu.comp y ha (show MapsTo (fun t => (t, z)) S (S ×ˢ univ) from fun t ht => ⟨ht, mem_univ _⟩))
          hx).differentiableWithinAt
      exact contDiffOn_zero.mpr hdiff.continuousOn
    | succ m ih =>
      intro G _ _ _ h hh
      let ι := ContinuousLinearMap.inl ℝ E ℝ
      let d : E × ℝ → E →L[ℝ] G := fun p => (fderivWithin ℝ h (S ×ˢ univ) p).comp ι
      have hSu' : UniqueDiffOn ℝ (S ×ˢ (univ : Set ℝ)) := hSu.prod uniqueDiffOn_univ
      have hd : ContDiffOn ℝ ∞ d (S ×ˢ univ) :=
        (hh.fderivWithin hSu' (m := ∞) (by simp)).clm_comp contDiffOn_const
      have hg : ∀ x ∈ S, HasFDerivWithinAt (fun y => ∫ z in Ioo 0 L, h (y, z))
          (∫ z in Ioo 0 L, d (x, z)) S x := fun x hx =>
        hasFDerivWithinAt_integral_convex hS hL (f := fun y z => h (y, z)) (df := fun y z => d (y, z))
          (fun y hy => hh.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hy, mem_univ _⟩))
          (hd.continuousOn.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
          (fun y hy z _ => by
            have ha : HasFDerivWithinAt (fun t => (t, z)) ι S y :=
              (hasFDerivWithinAt_id y S).prodMk (hasFDerivWithinAt_const z y S)
            have hfu := (hh.differentiableOn (by simp) (y, z) ⟨hy, mem_univ _⟩).hasFDerivWithinAt
            exact hfu.comp y ha (show MapsTo (fun t => (t, z)) S (S ×ˢ univ) from fun t ht => ⟨ht, mem_univ _⟩))
          hx
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hSu]
      refine ⟨fun x hx => (hg x hx).differentiableWithinAt, by simp, ?_⟩
      exact (ih d hd).congr fun y hy => (hg y hy).fderivWithin (hSu y hy)
  rw [contDiffOn_infty]
  exact fun n => hind n f hf

/-! ## 2. Closed-tube smooth extensions of the fluctuation and all PDE terms -/

def alongWithin (T : ℝ) (e : ℝ × Space3) (w : Field) : Field :=
  fun p => fderivWithin ℝ w (closedTube T) p e

lemma alongWithin_smooth {T : ℝ} {w : Field} (hw : ContDiffOn ℝ ∞ w (closedTube T)) (e : ℝ × Space3) :
    ContDiffOn ℝ ∞ (alongWithin T e w) (closedTube T) :=
  (hw.fderivWithin (closedTube_unique T) (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma alongWithin_eq_along {T : ℝ} {w : Field} {e p : ℝ × Space3} (hp : p ∈ Tube T) :
    alongWithin T e w p = along e w p := by
  unfold alongWithin along
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (tube_open.mem_nhds hp) (tube_sub_closedTube T))]

def testedWithin (T : ℝ) (dir : Option (ℝ × Space3)) (w : Field) : Field :=
  match dir with
  | none => w
  | some e => alongWithin T e w

lemma testedWithin_smooth {T : ℝ} {w : Field} (hw : ContDiffOn ℝ ∞ w (closedTube T))
    (dir : Option (ℝ × Space3)) : ContDiffOn ℝ ∞ (testedWithin T dir w) (closedTube T) := by
  cases dir with
  | none => exact hw
  | some e => exact alongWithin_smooth hw e

lemma testedWithin_eq_tested {T : ℝ} {w : Field} {dir : Option (ℝ × Space3)} {p : ℝ × Space3}
    (hp : p ∈ Tube T) : testedWithin T dir w p = tested dir w p := by
  cases dir with
  | none => rfl
  | some e => exact alongWithin_eq_along hp

lemma mean_closed_smooth {T Lz : ℝ} (hL : 0 ≤ Lz) {u : RealFlow}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube T)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => axialMeanR Lz (u p.1) p.2) (closedTube T) := by
  let g : (ℝ × Space3) × ℝ → ℝ × Space3 := fun p => (p.1.1, horizontalPart p.1.2 + p.2 • basis3 2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have he (p : (ℝ × Space3) × ℝ) : g p = (p.1.1, setAxial (p.1.2, p.2)) := by
    ext i
    · rfl
    · fin_cases i <;> simp [g, horizontalPart, setAxial, mkSpace3, basis3]
  have hmap : MapsTo g (closedTube T ×ˢ univ) (closedTube T) := by
    intro p hp
    rw [he]
    exact hp.1
  have hc := smooth_integral_convex (closedTube_convex T) (closedTube_unique T) hL
    (hu.comp hg.contDiffOn hmap)
  simp only [Function.comp_apply, he] at hc
  exact (contDiffOn_const (c := Lz⁻¹)).smul hc

lemma fluctuation_closed_smooth {T Lz : ℝ} (hL : 0 ≤ Lz) (μ : ℝ) {u : RealFlow}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube T)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => fluctuation Lz μ p.1 (u p.1) p.2) (closedTube T) := by
  have he : ContDiff ℝ ∞ (fun p : ℝ × Space3 => Real.exp (μ * p.1)) := by fun_prop
  exact he.contDiffOn.smul (hu.sub (mean_closed_smooth hL hu))

lemma scalar_mean_closed_smooth {Lz : ℝ} (hL : 0 ≤ Lz) {P : Space3 → ℝ}
    (hP : ContDiffOn ℝ ∞ P closedPipe) :
    ContDiffOn ℝ ∞ (fun x : Space3 => Lz⁻¹ * ∫ z in Ioo 0 Lz, P (setAxial (x, z))) closedPipe := by
  let g : Space3 × ℝ → Space3 := fun p => horizontalPart p.1 + p.2 • basis3 2
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have he (p : Space3 × ℝ) : g p = setAxial (p.1, p.2) := by
    ext i; fin_cases i <;> simp [g, horizontalPart, setAxial, mkSpace3, basis3]
  have hmap : MapsTo g (closedPipe ×ˢ univ) closedPipe := by
    intro p hp; rw [he]; exact hp.1
  have hc := smooth_integral_convex closedPipe_convex closedPipe_unique hL (hP.comp hg.contDiffOn hmap)
  simp only [Function.comp_apply, he] at hc
  exact contDiffOn_const.mul hc

/-- Smooth closed-tube extension of `advect3R (u t) (u t)`. -/
def advectWithin (T : ℝ) (u : RealFlow) : Field :=
  fun p => ∑ i : Fin 3, u p.1 p.2 i • alongWithin T (axisDir i) (fun q => u q.1 q.2) p

lemma advectWithin_smooth {T : ℝ} {u : RealFlow}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube T)) :
    ContDiffOn ℝ ∞ (advectWithin T u) (closedTube T) := by
  unfold advectWithin
  apply ContDiffOn.sum
  intro i _
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ i
  exact (e.contDiff.comp_contDiffOn hu).smul (alongWithin_smooth hu (axisDir i))

lemma advectWithin_eq {T : ℝ} {u : RealFlow}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube T))
    {p : ℝ × Space3} (hp : p ∈ Tube T) :
    advectWithin T u p = advect3R (u p.1) (u p.1) p.2 := by
  unfold advectWithin advect3R
  apply Finset.sum_congr rfl
  intro i _
  rw [alongWithin_eq_along hp, ← axis_slice (hu.mono (tube_sub_closedTube T)) hp i]
  rfl

/-- Smooth closed-tube extension of `-fluctuation Lz μ t (advect3R (u t) (u t))`. -/
def forcingWithin (Lz μ T : ℝ) (u : RealFlow) : Field :=
  fun p => -(Real.exp (μ * p.1) • (advectWithin T u p - axialMeanR Lz (fun x => advectWithin T u (p.1, x)) p.2))

lemma forcingWithin_smooth {Lz μ T : ℝ} (hL : 0 ≤ Lz) {u : RealFlow}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube T)) :
    ContDiffOn ℝ ∞ (forcingWithin Lz μ T u) (closedTube T) := by
  have he : ContDiff ℝ ∞ (fun p : ℝ × Space3 => Real.exp (μ * p.1)) := by fun_prop
  have ha := advectWithin_smooth hu
  exact (he.contDiffOn.smul (ha.sub (mean_closed_smooth hL (u := fun t x => advectWithin T u (t, x)) ha))).neg

lemma forcingWithin_eq {Lz μ T : ℝ} {u : RealFlow}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube T))
    {p : ℝ × Space3} (hp : p ∈ Tube T) :
    forcingWithin Lz μ T u p = -fluctuation Lz μ p.1 (advect3R (u p.1) (u p.1)) p.2 := by
  unfold forcingWithin fluctuation nonZeroAxialR axialMeanR
  congr 2
  rw [advectWithin_eq hu hp]
  congr 2
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hz : (p.1, mkSpace3 (p.2 0) (p.2 1) z) ∈ Tube T := ⟨hp.1, hp.2⟩
  exact advectWithin_eq hu hz

/-- Smooth closed-tube extension of `lap3R (w t)`. -/
def lapWithin (T : ℝ) (w : Field) : Field :=
  fun p => ∑ i : Fin 3, alongWithin T (axisDir i) (alongWithin T (axisDir i) w) p

lemma lapWithin_smooth {T : ℝ} {w : Field} (hw : ContDiffOn ℝ ∞ w (closedTube T)) :
    ContDiffOn ℝ ∞ (lapWithin T w) (closedTube T) :=
  ContDiffOn.sum fun i _ => alongWithin_smooth (alongWithin_smooth hw (axisDir i)) (axisDir i)

lemma lapWithin_eq {T : ℝ} {w : Field} (hw : ContDiffOn ℝ ∞ w (closedTube T))
    {p : ℝ × Space3} (hp : p ∈ Tube T) :
    lapWithin T w p = lap3R (timeSlice w p.1) p.2 := by
  rw [lap_along (hw.mono (tube_sub_closedTube T)) hp]
  apply Finset.sum_congr rfl
  intro i _
  have he : alongWithin T (axisDir i) w =ᶠ[𝓝 p] along (axisDir i) w := by
    filter_upwards [tube_open.mem_nhds hp] with y hy using alongWithin_eq_along hy
  rw [alongWithin_eq_along hp]
  unfold along
  exact congrArg (fun d : (ℝ × Space3) →L[ℝ] Space3 => d (axisDir i)) (he.fderiv_eq (𝕜 := ℝ))

lemma liftField_closed_smooth {T : ℝ} {w : Field} (hw : ContDiffOn ℝ ∞ w (closedTube T)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => mkSpace3 0 0 (WfieldR (timeSlice w p.1) p.2)) (closedTube T) := by
  have he : (fun p : ℝ × Space3 => mkSpace3 0 0 (WfieldR (timeSlice w p.1) p.2)) =
      fun p => (p.2 0 * w p 0 + p.2 1 * w p 1) • basis3 2 := by
    funext p; ext c; fin_cases c <;> simp [mkSpace3, basis3, WfieldR, timeSlice]
  rw [he]
  let e0 : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 0
  let e1 : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 1
  have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => e0 p.2) (closedTube T) :=
    (e0.contDiff.comp contDiff_snd).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => e1 p.2) (closedTube T) :=
    (e1.contDiff.comp contDiff_snd).contDiffOn
  have hw0 : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => e0 (w p)) (closedTube T) :=
    e0.contDiff.comp_contDiffOn hw
  have hw1 : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => e1 (w p)) (closedTube T) :=
    e1.contDiff.comp_contDiffOn hw
  exact ((h0.mul hw0).add (h1.mul hw1)).smul contDiffOn_const

lemma poiseuilleV_closed_smooth (T : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => poiseuilleV p.2) (closedTube T) := by
  let e0 : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 0
  let e1 : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ 1
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × Space3 => e0 p.2) := e0.contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × Space3 => e1 p.2) := e1.contDiff.comp contDiff_snd
  exact (contDiff_const.sub ((h0.pow 2).add (h1.pow 2))).contDiffOn

/-- Smooth closed-tube extension of `fluctuation Lz μ t (grad3R (P t))` from the PDE. -/
def pressureGradWithin (Lz ν μ T : ℝ) (u : RealFlow) : Field :=
  let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
  fun p => μ • w p + (2 : ℝ) • mkSpace3 0 0 (WfieldR (timeSlice w p.1) p.2) +
    forcingWithin Lz μ T u p - alongWithin T Tdirection w p +
    ν • lapWithin T w p - poiseuilleV p.2 • alongWithin T Zdirection w p

lemma pressureGradWithin_smooth {Lz ν μ T : ℝ} (hL : 0 ≤ Lz) {u : RealFlow}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube T)) :
    ContDiffOn ℝ ∞ (pressureGradWithin Lz ν μ T u) (closedTube T) := by
  have hw := fluctuation_closed_smooth hL μ hu
  have h1 := (contDiffOn_const (c := μ)).smul hw
  have h2 := (contDiffOn_const (c := (2 : ℝ))).smul (liftField_closed_smooth hw)
  have h3 := forcingWithin_smooth (Lz := Lz) (μ := μ) hL hu
  have h4 := alongWithin_smooth hw Tdirection
  have h5 := (contDiffOn_const (c := ν)).smul (lapWithin_smooth hw)
  have h6 := (poiseuilleV_closed_smooth T).smul (alongWithin_smooth hw Zdirection)
  exact ((((h1.add h2).add h3).sub h4).add h5).sub h6

lemma pressureGradWithin_eq {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    {p : ℝ × Space3} (hp : p ∈ Tube Tmax) :
    pressureGradWithin Lz ν μ Tmax u p = fluctuation Lz μ p.1 (grad3R (P p.1)) p.2 := by
  have hu : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => u q.1 q.2) (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hw_c : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => fluctuation Lz μ q.1 (u q.1) q.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hu
  have hw_o : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => fluctuation Lz μ q.1 (u q.1) q.2) (Tube Tmax) :=
    hw_c.mono (tube_sub_closedTube Tmax)
  have heq := fluctuation_equation (μ := μ) hL hs hp.1 hp.2
  dsimp only at heq
  have hdt : alongWithin Tmax Tdirection (fun q => fluctuation Lz μ q.1 (u q.1) q.2) p =
      deriv (fun s => fluctuation Lz μ s (u s) p.2) p.1 := by
    rw [alongWithin_eq_along hp, (tube_rate hw_o hp).deriv]
  have hlap : lapWithin Tmax (fun q => fluctuation Lz μ q.1 (u q.1) q.2) p =
      lap3R (fluctuation Lz μ p.1 (u p.1)) p.2 := lapWithin_eq hw_c hp
  have hdz : alongWithin Tmax Zdirection (fun q => fluctuation Lz μ q.1 (u q.1) q.2) p =
      partial3 2 (fluctuation Lz μ p.1 (u p.1)) p.2 := by
    rw [alongWithin_eq_along hp, ← tube_axial hw_o hp]
  have hf : forcingWithin Lz μ Tmax u p = -fluctuation Lz μ p.1 (advect3R (u p.1) (u p.1)) p.2 :=
    forcingWithin_eq hu hp
  have hlift : mkSpace3 0 0 (WfieldR (timeSlice (fun q => fluctuation Lz μ q.1 (u q.1) q.2) p.1) p.2) =
      pipeLift p.2 (fluctuation Lz μ p.1 (u p.1) p.2) := rfl
  unfold pressureGradWithin
  dsimp only
  rw [hdt, hlap, hdz, hf, hlift]
  have hsol_q : fluctuation Lz μ p.1 (grad3R (P p.1)) p.2 =
      μ • fluctuation Lz μ p.1 (u p.1) p.2 + (2 : ℝ) • pipeLift p.2 (fluctuation Lz μ p.1 (u p.1) p.2) -
        fluctuation Lz μ p.1 (advect3R (u p.1) (u p.1)) p.2 -
      (deriv (fun s => fluctuation Lz μ s (u s) p.2) p.1 - ν • lap3R (fluctuation Lz μ p.1 (u p.1)) p.2 +
        poiseuilleV p.2 • partial3 2 (fluctuation Lz μ p.1 (u p.1)) p.2) :=
    eq_sub_of_add_eq' heq
  rw [hsol_q]
  module

/-! ## 3. Periodic pressure potentials on `closedPipe` for all three directions -/

/-- The axial mean of a smooth periodic scalar pressure commutes with `grad3R`. -/
lemma grad_fluctuation_scalar {Lz μ t : ℝ} (hL : 0 < Lz) {P : Space3 → ℝ}
    (hP : ContDiffOn ℝ ∞ P closedPipe) (hper : IsAxialPeriodic Lz P) :
    let p : Space3 → ℝ := fun x => Real.exp (μ * t) * (P x - Lz⁻¹ * ∫ z in Ioo 0 Lz, P (setAxial (x, z)))
    ContDiffOn ℝ ∞ p closedPipe ∧ (∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) ∧
    ∀ x ∈ PipeOpen, fluctuation Lz μ t (grad3R P) x = grad3R p x := by
  intro p
  have hp_sm : ContDiffOn ℝ ∞ p closedPipe :=
    contDiffOn_const.mul (hP.sub (scalar_mean_closed_smooth hL.le hP))
  refine ⟨hp_sm, fun x _ => ?_, fun x hx => ?_⟩
  · dsimp only [p]
    rw [hper x]
    have hs (z : ℝ) : setAxial (shiftZ Lz x, z) = setAxial (x, z) := by
      ext i; fin_cases i <;> simp [setAxial, shiftZ, mkSpace3]
    simp_rw [hs]
  · have hPo : ContDiffOn ℝ ∞ P PipeOpen := hP.mono open_sub_closed
    have hmean_d : HasFDerivAt (fun y => Lz⁻¹ * ∫ z in Ioo 0 Lz, P (setAxial (y, z)))
        (Lz⁻¹ • ∫ z in Ioo 0 Lz, (fderiv ℝ P (setAxial (x, z))).comp horizontalPart) x := by
      have hcont : Continuous setAxial := by
        have h : setAxial = fun q => horizontalPart q.1 + q.2 • basis3 2 := by
          ext q i; fin_cases i <;> simp [horizontalPart, setAxial, mkSpace3, basis3]
        rw [h]; fun_prop
      have hm : MapsTo setAxial (PipeOpen ×ˢ (univ : Set ℝ)) PipeOpen := fun q hq => hq.1
      have h1 := integrate_slice_derivative pipeOpen_isOpen Lz hx
        (f := fun y z => P (setAxial (y, z)))
        (df := fun y z => (fderiv ℝ P (setAxial (y, z))).comp horizontalPart)
        (fun y hy => (hPo.continuousOn.comp hcont.continuousOn hm).comp_continuous
          (continuous_const.prodMk continuous_id) (fun _ => ⟨hy, mem_univ _⟩))
        (((hPo.continuousOn_fderiv_of_isOpen pipeOpen_isOpen (by simp)).comp hcont.continuousOn hm).clm_comp
          continuousOn_const)
        (fun y hy z => by
          have he : (fun r : Space3 => setAxial (r, z)) = (fun r => horizontalPart r + mkSpace3 0 0 z) := by
            ext r i; fin_cases i <;> simp [horizontalPart, setAxial, mkSpace3]
          have hset : HasFDerivAt (fun r => setAxial (r, z)) horizontalPart y := by
            rw [he]; exact horizontalPart.hasFDerivAt.add_const _
          exact ((hPo.contDiffAt (pipeOpen_isOpen.mem_nhds (show setAxial (y, z) ∈ PipeOpen from hy))).differentiableAt
            (by simp)).hasFDerivAt.comp y hset)
      exact h1.const_mul Lz⁻¹
    have hP_d : HasFDerivAt P (fderiv ℝ P x) x :=
      ((hPo.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hp_d : HasFDerivAt p (Real.exp (μ * t) • (fderiv ℝ P x -
        Lz⁻¹ • ∫ z in Ioo 0 Lz, (fderiv ℝ P (setAxial (x, z))).comp horizontalPart)) x :=
      (hP_d.sub hmean_d).const_mul (Real.exp (μ * t))
    have hdi_int : IntegrableOn (fun z => (fderiv ℝ P (setAxial (x, z))).comp horizontalPart) (Ioo 0 Lz) := by
      have hc : Continuous (fun z => (fderiv ℝ P (setAxial (x, z))).comp horizontalPart) := by
        have hcont : Continuous (fun z => setAxial (x, z)) := by
          have h : (fun z => setAxial (x, z)) = fun z => horizontalPart x + z • basis3 2 := by
            ext z i; fin_cases i <;> simp [horizontalPart, setAxial, mkSpace3, basis3]
          rw [h]; fun_prop
        exact ((hPo.continuousOn_fderiv_of_isOpen pipeOpen_isOpen (by simp)).comp_continuous hcont
          (fun _ => hx)).clm_comp continuous_const
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hg_int : IntegrableOn (fun z => grad3R P (setAxial (x, z))) (Ioo 0 Lz) :=
      axial_integrable Lz hx (grad_continuous hPo)
    ext i
    change Real.exp (μ * t) * (grad3R P x i - (Lz⁻¹ • ∫ z in Ioo 0 Lz, grad3R P (setAxial (x, z))) i) =
      partial3 i p x
    unfold partial3
    rw [hp_d.fderiv]
    simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply hdi_int (basis3 i)]
    congr 1
    have hproj : (Lz⁻¹ • ∫ z in Ioo 0 Lz, grad3R P (setAxial (x, z))) i =
        Lz⁻¹ * ∫ z in Ioo 0 Lz, partial3 i P (setAxial (x, z)) := by
      let ei : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ i
      change Lz⁻¹ * ei (∫ z in Ioo 0 Lz, grad3R P (setAxial (x, z))) = _
      rw [← ei.integral_comp_comm hg_int]
      rfl
    rw [hproj]
    congr 1
    fin_cases i
    · have hb : horizontalPart (basis3 0) = basis3 0 := by
        ext j; fin_cases j <;> simp [horizontalPart, basis3, mkSpace3]
      change Lz⁻¹ * ∫ z in Ioo 0 Lz, partial3 0 P (setAxial (x, z)) =
        Lz⁻¹ * ∫ z in Ioo 0 Lz, (fderiv ℝ P (setAxial (x, z))).comp horizontalPart (basis3 0)
      simp [hb, partial3]
    · have hb : horizontalPart (basis3 1) = basis3 1 := by
        ext j; fin_cases j <;> simp [horizontalPart, basis3, mkSpace3]
      change Lz⁻¹ * ∫ z in Ioo 0 Lz, partial3 1 P (setAxial (x, z)) =
        Lz⁻¹ * ∫ z in Ioo 0 Lz, (fderiv ℝ P (setAxial (x, z))).comp horizontalPart (basis3 1)
      simp [hb, partial3]
    · have hb : horizontalPart (basis3 2) = 0 := by
        ext j; fin_cases j <;> simp [horizontalPart, basis3, mkSpace3]
      change Lz⁻¹ * ∫ z in Ioo 0 Lz, partial3 2 P (setAxial (x, z)) =
        Lz⁻¹ * ∫ z in Ioo 0 Lz, (fderiv ℝ P (setAxial (x, z))).comp horizontalPart (basis3 2)
      simp only [ContinuousLinearMap.comp_apply, hb, map_zero, integral_zero, mul_zero]
      have hftc : (∫ z in Ioo 0 Lz, partial3 2 P (setAxial (x, z))) = 0 := by
        have hcont : Continuous (fun z => partial3 2 P (setAxial (x, z))) := by
          have h1 : Continuous (fun z => setAxial (x, z)) := by
            have h : (fun z => setAxial (x, z)) = fun z => horizontalPart x + z • basis3 2 := by
              ext z j; fin_cases j <;> simp [horizontalPart, setAxial, mkSpace3, basis3]
            rw [h]; fun_prop
          exact (partial3_smooth hPo 2).continuousOn.comp_continuous h1 (fun _ => hx)
        have hder : ∀ z ∈ uIcc (0 : ℝ) Lz, HasDerivAt (fun s => P (setAxial (x, s)))
            (partial3 2 P (setAxial (x, z))) z := fun z _ => by
          have hs : HasDerivAt (fun s => setAxial (x, s)) (basis3 2) z := by
            have h : (fun s => setAxial (x, s)) = fun s => horizontalPart x + s • basis3 2 := by
              ext s j; fin_cases j <;> simp [horizontalPart, setAxial, mkSpace3, basis3]
            rw [h]
            simpa using ((hasDerivAt_id z).smul_const (basis3 2)).const_add (horizontalPart x)
          exact ((hPo.contDiffAt (pipeOpen_isOpen.mem_nhds (show setAxial (x, z) ∈ PipeOpen from hx))).differentiableAt
            (by simp)).hasFDerivAt.comp_hasDerivAt z hs
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 Lz)]
        have hsh : setAxial (x, Lz) = shiftZ Lz (setAxial (x, 0)) := by
          ext j; fin_cases j <;> simp [setAxial, shiftZ, mkSpace3]
        rw [hsh, hper, sub_self]
      rw [hftc, mul_zero]

/-- Explicit Poincaré potential on the convex periodic cylinder `closedPipe` for a smooth,
periodic, curl-free vector field with zero axial line integral along the axis. -/
lemma pipe_poincare_potential {Lz : ℝ} (_hL : 0 < Lz) {F : Space3 → Space3}
    (hF : ContDiffOn ℝ ∞ F closedPipe)
    (hper : ∀ x ∈ PipeOpen, F (shiftZ Lz x) = F x)
    (hcurl : ∀ x ∈ PipeOpen, ∀ i j : Fin 3,
      partial3 i (fun y => F y j) x = partial3 j (fun y => F y i) x)
    (hmean : (∫ z in (0 : ℝ)..Lz, F (mkSpace3 0 0 z) 2) = 0) :
    ∃ p : Space3 → ℝ, ContDiffOn ℝ ∞ p closedPipe ∧
      (∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) ∧
      ∀ x ∈ PipeOpen, grad3R p x = F x := by
  let g1 : Space3 × ℝ → ℝ := fun q =>
    let pt := mkSpace3 (q.2 * q.1 0) (q.2 * q.1 1) (q.1 2)
    q.1 0 * F pt 0 + q.1 1 * F pt 1
  let p1 : Space3 → ℝ := fun x => ∫ s in Ioo (0 : ℝ) 1, g1 (x, s)
  let p2 : Space3 → ℝ := fun x => ∫ z in (0 : ℝ)..(x 2), F (mkSpace3 0 0 z) 2
  let p : Space3 → ℝ := fun x => p1 x + p2 x
  have hpt_sm : ContDiff ℝ ∞ (fun q : Space3 × ℝ => mkSpace3 (q.2 * q.1 0) (q.2 * q.1 1) (q.1 2)) := by
    have he : (fun q : Space3 × ℝ => mkSpace3 (q.2 * q.1 0) (q.2 * q.1 1) (q.1 2)) =
        fun q => (q.2 * q.1 0) • basis3 0 + (q.2 * q.1 1) • basis3 1 + q.1 2 • basis3 2 := by
      funext q; ext i; fin_cases i <;> simp [mkSpace3, basis3]
    rw [he]
    have h0 : ContDiff ℝ ∞ (fun q : Space3 × ℝ => q.1 0) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ (fun q : Space3 × ℝ => q.1 1) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun q : Space3 × ℝ => q.1 2) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
    exact (((contDiff_snd.mul h0).smul contDiff_const).add
      ((contDiff_snd.mul h1).smul contDiff_const)).add (h2.smul contDiff_const)
  have hpt_map : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedPipe,
      mkSpace3 (s * x 0) (s * x 1) (x 2) ∈ closedPipe := fun s hs x hx => by
    change (s * x 0) ^ 2 + (s * x 1) ^ 2 ≤ 1
    have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hx' : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
    calc (s * x 0) ^ 2 + (s * x 1) ^ 2 = s ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ ≤ 1 * 1 := mul_le_mul hsq hx' (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hSu' : UniqueDiffOn ℝ (closedPipe ×ˢ Icc (0 : ℝ) 1) :=
    closedPipe_unique.prod (uniqueDiffOn_Icc zero_lt_one)
  have hg1_sm : ContDiffOn ℝ ∞ g1 (closedPipe ×ˢ Icc 0 1) := by
    have hFcomp : ContDiffOn ℝ ∞ (fun q : Space3 × ℝ => F (mkSpace3 (q.2 * q.1 0) (q.2 * q.1 1) (q.1 2)))
        (closedPipe ×ˢ Icc 0 1) :=
      hF.comp hpt_sm.contDiffOn fun q hq => hpt_map q.2 hq.2 q.1 hq.1
    have h0 : ContDiffOn ℝ ∞ (fun q : Space3 × ℝ => q.1 0) (closedPipe ×ˢ Icc 0 1) :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun q : Space3 × ℝ => q.1 1) (closedPipe ×ˢ Icc 0 1) :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffOn
    have hF0 := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hFcomp
    have hF1 := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hFcomp
    exact (h0.mul hF0).add (h1.mul hF1)
  have hp1_sm : ContDiffOn ℝ ∞ p1 closedPipe := by
    have hind : ∀ (n : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
        (h : Space3 × ℝ → G), ContDiffOn ℝ ∞ h (closedPipe ×ˢ Icc 0 1) →
        ContDiffOn ℝ n (fun x => ∫ s in Ioo (0 : ℝ) 1, h (x, s)) closedPipe := by
      intro n
      induction n with
      | zero =>
        intro G _ _ _ h hh
        simp only [Nat.cast_zero]
        rw [contDiffOn_zero]
        have hdiff : DifferentiableOn ℝ (fun x => ∫ s in Ioo (0 : ℝ) 1, h (x, s)) closedPipe := by
          let ι := ContinuousLinearMap.inl ℝ Space3 ℝ
          let d : Space3 × ℝ → Space3 →L[ℝ] G := fun q => (fderivWithin ℝ h (closedPipe ×ˢ Icc 0 1) q).comp ι
          have hd : ContDiffOn ℝ ∞ d (closedPipe ×ˢ Icc 0 1) :=
            (hh.fderivWithin hSu' (m := ∞) (by simp)).clm_comp contDiffOn_const
          intro x hx
          refine (hasFDerivWithinAt_integral_convex closedPipe_convex zero_le_one
            (f := fun y s => h (y, s)) (df := fun y s => d (y, s))
            (fun y hy => hh.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hy, hs⟩))
            hd.continuousOn
            (fun y hy s hs => by
              have ha : HasFDerivWithinAt (fun t => (t, s)) ι closedPipe y :=
                (hasFDerivWithinAt_id y closedPipe).prodMk (hasFDerivWithinAt_const s y closedPipe)
              have hfu := (hh.differentiableOn (by simp) (y, s) ⟨hy, hs⟩).hasFDerivWithinAt
              exact hfu.comp y ha (show MapsTo (fun t => (t, s)) closedPipe (closedPipe ×ˢ Icc 0 1) from fun t ht => ⟨ht, hs⟩))
            hx).differentiableWithinAt
        exact hdiff.continuousOn
      | succ m ih =>
        intro G _ _ _ h hh
        let ι := ContinuousLinearMap.inl ℝ Space3 ℝ
        let d : Space3 × ℝ → Space3 →L[ℝ] G := fun q => (fderivWithin ℝ h (closedPipe ×ˢ Icc 0 1) q).comp ι
        have hd : ContDiffOn ℝ ∞ d (closedPipe ×ˢ Icc 0 1) :=
          (hh.fderivWithin hSu' (m := ∞) (by simp)).clm_comp contDiffOn_const
        have hg : ∀ x ∈ closedPipe, HasFDerivWithinAt (fun y => ∫ s in Ioo (0 : ℝ) 1, h (y, s))
            (∫ s in Ioo (0 : ℝ) 1, d (x, s)) closedPipe x := fun x hx =>
          hasFDerivWithinAt_integral_convex closedPipe_convex zero_le_one
            (f := fun y s => h (y, s)) (df := fun y s => d (y, s))
            (fun y hy => hh.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hy, hs⟩))
            hd.continuousOn
            (fun y hy s hs => by
              have ha : HasFDerivWithinAt (fun t => (t, s)) ι closedPipe y :=
                (hasFDerivWithinAt_id y closedPipe).prodMk (hasFDerivWithinAt_const s y closedPipe)
              have hfu := (hh.differentiableOn (by simp) (y, s) ⟨hy, hs⟩).hasFDerivWithinAt
              exact hfu.comp y ha (show MapsTo (fun t => (t, s)) closedPipe (closedPipe ×ˢ Icc 0 1) from fun t ht => ⟨ht, hs⟩))
            hx
        rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin closedPipe_unique]
        refine ⟨fun x hx => (hg x hx).differentiableWithinAt, by simp, ?_⟩
        exact (ih d hd).congr fun x hx => (hg x hx).fderivWithin (closedPipe_unique x hx)
    rw [contDiffOn_infty]
    exact fun n => hind n g1 hg1_sm
  have haxis_sm : ContDiff ℝ ∞ (fun z : ℝ => F (mkSpace3 0 0 z) 2) := by
    have hline : ContDiff ℝ ∞ (fun z : ℝ => mkSpace3 0 0 z) := by
      have he : (fun z : ℝ => mkSpace3 0 0 z) = fun z => z • basis3 2 := by
        funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
      rw [he]; exact contDiff_id.smul contDiff_const
    have hFline : ContDiff ℝ ∞ (fun z : ℝ => F (mkSpace3 0 0 z)) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      have hmem : mkSpace3 0 0 z ∈ PipeOpen := by change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1; norm_num
      have hFat : ContDiffAt ℝ ∞ F (mkSpace3 0 0 z) :=
        hF.contDiffAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hmem) open_sub_closed)
      exact hFat.comp z hline.contDiffAt
    exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff.comp hFline
  have hp2_sm : ContDiffOn ℝ ∞ p2 closedPipe := by
    have hprim : ContDiff ℝ ∞ (fun t : ℝ => ∫ z in (0 : ℝ)..t, F (mkSpace3 0 0 z) 2) := by
      rw [contDiff_infty]
      intro n
      cases n with
      | zero =>
        exact contDiff_zero.mpr (intervalIntegral.continuous_primitive
          (fun a b => haxis_sm.continuous.intervalIntegrable a b) 0)
      | succ m =>
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        have hd : ∀ t : ℝ, HasDerivAt (fun s => ∫ z in (0 : ℝ)..s, F (mkSpace3 0 0 z) 2)
            (F (mkSpace3 0 0 t) 2) t := fun t =>
          intervalIntegral.integral_hasDerivAt_right (haxis_sm.continuous.intervalIntegrable 0 t)
            (haxis_sm.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) haxis_sm.continuous.continuousAt
        refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
        have heq : deriv (fun s => ∫ z in (0 : ℝ)..s, F (mkSpace3 0 0 z) 2) =
            fun t => F (mkSpace3 0 0 t) 2 := funext fun t => (hd t).deriv
        rw [heq]
        exact haxis_sm.of_le (by simp)
    have h2 : ContDiff ℝ ∞ (fun x : Space3 => x 2) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff
    exact (hprim.comp h2).contDiffOn
  refine ⟨p, hp1_sm.add hp2_sm, fun x hx => ?_, fun x hx => ?_⟩
  · have hp1_per : p1 (shiftZ Lz x) = p1 x := by
      dsimp only [p1, g1]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hopen : mkSpace3 (s * x 0) (s * x 1) (x 2) ∈ PipeOpen := by
        change (s * x 0) ^ 2 + (s * x 1) ^ 2 < 1
        have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
        have hnn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hsq hnn]
      have hsh : mkSpace3 (s * shiftZ Lz x 0) (s * shiftZ Lz x 1) (shiftZ Lz x 2) =
          shiftZ Lz (mkSpace3 (s * x 0) (s * x 1) (x 2)) := by
        ext i; fin_cases i <;> simp [shiftZ, mkSpace3]
      have hx0 : shiftZ Lz x 0 = x 0 := rfl
      have hx1 : shiftZ Lz x 1 = x 1 := rfl
      rw [hsh, hper _ hopen, hx0, hx1]
    have hp2_per : p2 (shiftZ Lz x) = p2 x := by
      dsimp only [p2]
      have hsh2 : shiftZ Lz x 2 = x 2 + Lz := rfl
      rw [hsh2]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (haxis_sm.continuous.intervalIntegrable (μ := volume) 0 (x 2))
        (haxis_sm.continuous.intervalIntegrable (μ := volume) (x 2) (x 2 + Lz))
      rw [← hadd]
      have hper_f : Function.Periodic (fun z => F (mkSpace3 0 0 z) 2) Lz := fun z => by
        dsimp only
        have hmem : mkSpace3 0 0 z ∈ PipeOpen := by change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1; norm_num
        have he : mkSpace3 0 0 (z + Lz) = shiftZ Lz (mkSpace3 0 0 z) := by
          ext i; fin_cases i <;> simp [shiftZ, mkSpace3]
        rw [he, hper _ hmem]
      rw [hper_f.intervalIntegral_add_eq (x 2) 0, zero_add, hmean, add_zero]
    dsimp only [p]; rw [hp1_per, hp2_per]
  · have hFo : ContDiffOn ℝ ∞ F PipeOpen := hF.mono open_sub_closed
    have hpt_open : ∀ s ∈ Icc (0 : ℝ) 1, mkSpace3 (s * x 0) (s * x 1) (x 2) ∈ PipeOpen := fun s hs => by
      change (s * x 0) ^ 2 + (s * x 1) ^ 2 < 1
      have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
      have hnn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hsq hnn]
    have hF_d : ∀ y ∈ PipeOpen, DifferentiableAt ℝ F y := fun y hy =>
      (hFo.contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hp1_part (i : Fin 3) : partial3 i p1 x =
        ∫ s in Ioo (0 : ℝ) 1,
          ((if i = 0 then F (mkSpace3 (s * x 0) (s * x 1) (x 2)) 0 else 0) +
           (if i = 1 then F (mkSpace3 (s * x 0) (s * x 1) (x 2)) 1 else 0) +
           (if i = 2 then
              x 0 * partial3 2 (fun y => F y 0) (mkSpace3 (s * x 0) (s * x 1) (x 2)) +
              x 1 * partial3 2 (fun y => F y 1) (mkSpace3 (s * x 0) (s * x 1) (x 2))
            else
              s * (x 0 * partial3 i (fun y => F y 0) (mkSpace3 (s * x 0) (s * x 1) (x 2)) +
                   x 1 * partial3 i (fun y => F y 1) (mkSpace3 (s * x 0) (s * x 1) (x 2))))) := by
      let df : Space3 → ℝ → Space3 →L[ℝ] ℝ := fun y s =>
        (fderivWithin ℝ g1 (closedPipe ×ˢ Icc 0 1) (y, s)).comp (ContinuousLinearMap.inl ℝ Space3 ℝ)
      have hd_sm : ContDiffOn ℝ ∞ (fun q : Space3 × ℝ => df q.1 q.2) (closedPipe ×ˢ Icc 0 1) :=
        (hg1_sm.fderivWithin hSu' (m := ∞) (by simp)).clm_comp contDiffOn_const
      have hfp1 : HasFDerivWithinAt p1 (∫ s in Ioo (0 : ℝ) 1, df x s) closedPipe x :=
        hasFDerivWithinAt_integral_convex closedPipe_convex zero_le_one
          (f := fun y s => g1 (y, s)) (df := df)
          (fun y hy => hg1_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hy, hs⟩))
          hd_sm.continuousOn
          (fun y hy s hs => by
            have ha : HasFDerivWithinAt (fun t => (t, s)) (ContinuousLinearMap.inl ℝ Space3 ℝ) closedPipe y :=
              (hasFDerivWithinAt_id y closedPipe).prodMk (hasFDerivWithinAt_const s y closedPipe)
            have hfu := (hg1_sm.differentiableOn (by simp) (y, s) ⟨hy, hs⟩).hasFDerivWithinAt
            exact hfu.comp y ha (show MapsTo (fun t => (t, s)) closedPipe (closedPipe ×ˢ Icc 0 1) from fun t ht => ⟨ht, hs⟩))
          (open_sub_closed hx)
      have hfp1_at : HasFDerivAt p1 (∫ s in Ioo (0 : ℝ) 1, df x s) x :=
        hfp1.hasFDerivAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)
      have hdi_int : IntegrableOn (df x) (Ioo 0 1) :=
        (hd_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun s hs => ⟨open_sub_closed hx, hs⟩)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      unfold partial3
      rw [hfp1_at.fderiv, ContinuousLinearMap.integral_apply hdi_int (basis3 i)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      have hpt_in : mkSpace3 (s * x 0) (s * x 1) (x 2) ∈ PipeOpen := hpt_open s hsI
      have hline0 : HasDerivAt (fun r : ℝ => x + r • basis3 i) (basis3 i) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (basis3 i)).const_add x)
      have hdir_g1 : HasDerivAt (fun r : ℝ => g1 (x + r • basis3 i, s)) (df x s (basis3 i)) 0 := by
        have hline : HasDerivAt (fun r : ℝ => (x + r • basis3 i, s)) (basis3 i, (0 : ℝ)) 0 :=
          hline0.prodMk (hasDerivAt_const 0 s)
        have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), (x + r • basis3 i, s) ∈ closedPipe ×ˢ Icc (0 : ℝ) 1 := by
          have hc : Continuous (fun r : ℝ => x + r • basis3 i) := by fun_prop
          have h0 : x + (0 : ℝ) • basis3 i ∈ PipeOpen := by simpa using hx
          filter_upwards [hc.continuousAt.eventually (pipeOpen_isOpen.eventually_mem h0)] with r hr
          exact ⟨open_sub_closed hr, hsI⟩
        have hfu := (hg1_sm.differentiableOn (by simp) (x, s) ⟨open_sub_closed hx, hsI⟩).hasFDerivWithinAt
        change HasDerivAt (g1 ∘ fun r : ℝ => (x + r • basis3 i, s)) (df x s (basis3 i)) 0
        simpa [df] using hfu.comp_hasDerivAt_of_eq 0 hline hmem (by simp)
      let pt : ℝ → Space3 := fun r => mkSpace3 (s * (x + r • basis3 i) 0) (s * (x + r • basis3 i) 1) ((x + r • basis3 i) 2)
      let dirv : Space3 := if i = 2 then basis3 2 else s • basis3 i
      have hpt_d : HasDerivAt pt dirv 0 := by
        have he : pt = fun r => mkSpace3 (s * x 0) (s * x 1) (x 2) + r • dirv := by
          funext r; ext c
          fin_cases i <;> fin_cases c <;> simp [pt, dirv, mkSpace3, basis3] <;> ring
        rw [he]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dirv).const_add (mkSpace3 (s * x 0) (s * x 1) (x 2))
      have hF_c (c : Fin 3) : HasDerivAt (fun r => F (pt r) c)
          ((if i = 2 then partial3 2 (fun y => F y c) (pt 0)
            else s * partial3 i (fun y => F y c) (pt 0))) 0 := by
        have hFc : DifferentiableAt ℝ (fun y => F y c) (pt 0) :=
          (PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).differentiableAt.comp (pt 0)
            (hF_d (pt 0) (by simpa [pt] using hpt_in))
        have h1 := hFc.hasFDerivAt.comp_hasDerivAt 0 hpt_d
        refine h1.congr_deriv ?_
        dsimp only [dirv, partial3]
        split_ifs <;> simp
      have hcoord (c : Fin 3) : HasDerivAt (fun r : ℝ => (x + r • basis3 i) c) (if i = c then 1 else 0) 0 := by
        have h1 := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hline0
        change HasDerivAt ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ) ∘ fun r : ℝ => x + r • basis3 i)
          (if i = c then 1 else 0) 0
        refine h1.congr_deriv ?_
        fin_cases i <;> fin_cases c <;> simp [basis3]
      have hcomb := ((hcoord 0).mul (hF_c 0)).add ((hcoord 1).mul (hF_c 1))
      have heq_d := hdir_g1.unique hcomb
      rw [heq_d]
      simp only [pt, zero_smul, add_zero]
      match i with
      | 0 => simp [partial3, Fin.reduceEq]; ring
      | 1 => simp [partial3, Fin.reduceEq]; ring
      | 2 => simp [partial3, Fin.reduceEq]
    have hp2_part (i : Fin 3) : partial3 i p2 x = if i = 2 then F (mkSpace3 0 0 (x 2)) 2 else 0 := by
      have hd_prim : HasDerivAt (fun t => ∫ z in (0 : ℝ)..t, F (mkSpace3 0 0 z) 2)
          (F (mkSpace3 0 0 (x 2)) 2) (x 2) :=
        intervalIntegral.integral_hasDerivAt_right (haxis_sm.continuous.intervalIntegrable 0 (x 2))
          (haxis_sm.continuous.stronglyMeasurableAtFilter volume (𝓝 (x 2))) haxis_sm.continuous.continuousAt
      have he2 : HasFDerivAt (fun y : Space3 => y 2) (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2) x :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).hasFDerivAt
      have hp2d := hd_prim.comp_hasFDerivAt x he2
      unfold partial3
      change fderiv ℝ ((fun t => ∫ z in (0 : ℝ)..t, F (mkSpace3 0 0 z) 2) ∘ fun y : Space3 => y 2) x (basis3 i) = _
      rw [hp2d.fderiv]
      fin_cases i <;> simp [basis3]
    ext i
    change partial3 i p x = F x i
    have hp1d : DifferentiableAt ℝ p1 x :=
      (hp1_sm.contDiffAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)).differentiableAt (by simp)
    have hp2d : DifferentiableAt ℝ p2 x :=
      (hp2_sm.contDiffAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)).differentiableAt (by simp)
    have hp_add : partial3 i p x = partial3 i p1 x + partial3 i p2 x := by
      unfold partial3 p
      rw [fderiv_fun_add hp1d hp2d]
      rfl
    rw [hp_add, hp1_part i, hp2_part i]
    let γ : ℝ → Space3 := fun s => mkSpace3 (s * x 0) (s * x 1) (x 2)
    let v_rad : Space3 := mkSpace3 (x 0) (x 1) 0
    have hγ_d (s : ℝ) : HasDerivAt γ v_rad s := by
      have he : γ = fun r => mkSpace3 0 0 (x 2) + r • v_rad := by
        funext r; ext c; fin_cases c <;> simp [γ, v_rad, mkSpace3]
      rw [he]
      simpa using ((hasDerivAt_id s).smul_const v_rad).const_add (mkSpace3 0 0 (x 2))
    have hFc_rad (c : Fin 3) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun r => F (γ r) c)
          (x 0 * partial3 0 (fun y => F y c) (γ s) + x 1 * partial3 1 (fun y => F y c) (γ s)) s := by
      have hFc : DifferentiableAt ℝ (fun y => F y c) (γ s) :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).differentiableAt.comp (γ s)
          (hF_d (γ s) (hpt_open s hs))
      have h1 := hFc.hasFDerivAt.comp_hasDerivAt s (hγ_d s)
      refine h1.congr_deriv ?_
      have hv : v_rad = x 0 • basis3 0 + x 1 • basis3 1 := by
        ext j; fin_cases j <;> simp [v_rad, mkSpace3, basis3]
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rfl
    have hpart_cont (k c : Fin 3) : ContinuousOn (fun s => partial3 k (fun y => F y c) (γ s)) (Icc 0 1) := by
      have h1 : ContDiffOn ℝ ∞ (fun y => F y c) PipeOpen :=
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hFo
      exact (partial3_smooth h1 k).continuousOn.comp
        (continuous_iff_continuousAt.mpr fun s => (hγ_d s).continuousAt).continuousOn (fun s hs => hpt_open s hs)
    have hF_cont (c : Fin 3) : ContinuousOn (fun s => F (γ s) c) (Icc 0 1) :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hFo.continuousOn).comp
        (continuous_iff_continuousAt.mpr fun s => (hγ_d s).continuousAt).continuousOn (fun s hs => hpt_open s hs)
    match i with
    | 0 =>
      simp only [↓reduceIte, Fin.reduceEq, add_zero]
      have hider : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => r * F (γ r) 0)
          (F (γ s) 0 + s * (x 0 * partial3 0 (fun y => F y 0) (γ s) +
            x 1 * partial3 0 (fun y => F y 1) (γ s))) s := fun s hs => by
        have h1 := (hasDerivAt_id s).mul (hFc_rad 0 s hs)
        refine h1.congr_deriv ?_
        simp only [id_eq, one_mul]
        rw [hcurl (γ s) (hpt_open s hs) 1 0]
      have hint : IntervalIntegrable (fun s => F (γ s) 0 + s * (x 0 * partial3 0 (fun y => F y 0) (γ s) +
          x 1 * partial3 0 (fun y => F y 1) (γ s))) volume 0 1 :=
        ((hF_cont 0).add (continuousOn_id.mul ((continuousOn_const.mul (hpart_cont 0 0)).add
          (continuousOn_const.mul (hpart_cont 0 1))))).intervalIntegrable_of_Icc zero_le_one
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hider s (by rwa [uIcc_of_le zero_le_one] at hs)) hint
      have hγ1 : γ 1 = x := by ext c; fin_cases c <;> simp [γ, mkSpace3]
      simpa [hγ1] using hftc
    | 1 =>
      simp only [↓reduceIte, Fin.reduceEq, zero_add, add_zero]
      have hider : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => r * F (γ r) 1)
          (F (γ s) 1 + s * (x 0 * partial3 1 (fun y => F y 0) (γ s) +
            x 1 * partial3 1 (fun y => F y 1) (γ s))) s := fun s hs => by
        have h1 := (hasDerivAt_id s).mul (hFc_rad 1 s hs)
        refine h1.congr_deriv ?_
        simp only [id_eq, one_mul]
        rw [hcurl (γ s) (hpt_open s hs) 0 1]
      have hint : IntervalIntegrable (fun s => F (γ s) 1 + s * (x 0 * partial3 1 (fun y => F y 0) (γ s) +
          x 1 * partial3 1 (fun y => F y 1) (γ s))) volume 0 1 :=
        ((hF_cont 1).add (continuousOn_id.mul ((continuousOn_const.mul (hpart_cont 1 0)).add
          (continuousOn_const.mul (hpart_cont 1 1))))).intervalIntegrable_of_Icc zero_le_one
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hider s (by rwa [uIcc_of_le zero_le_one] at hs)) hint
      have hγ1 : γ 1 = x := by ext c; fin_cases c <;> simp [γ, mkSpace3]
      simpa [hγ1] using hftc
    | 2 =>
      simp only [↓reduceIte, Fin.reduceEq, zero_add]
      have hider : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => F (γ r) 2)
          (x 0 * partial3 2 (fun y => F y 0) (γ s) + x 1 * partial3 2 (fun y => F y 1) (γ s)) s := fun s hs => by
        refine (hFc_rad 2 s hs).congr_deriv ?_
        rw [hcurl (γ s) (hpt_open s hs) 2 0, hcurl (γ s) (hpt_open s hs) 2 1]
      have hint : IntervalIntegrable (fun s => x 0 * partial3 2 (fun y => F y 0) (γ s) +
          x 1 * partial3 2 (fun y => F y 1) (γ s)) volume 0 1 :=
        ((continuousOn_const.mul (hpart_cont 2 0)).add
          (continuousOn_const.mul (hpart_cont 2 1))).intervalIntegrable_of_Icc zero_le_one
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hider s (by rwa [uIcc_of_le zero_le_one] at hs)) hint
      have hγ1 : γ 1 = x := by ext c; fin_cases c <;> simp [γ, mkSpace3]
      have hγ0 : γ 0 = mkSpace3 0 0 (x 2) := by ext c; fin_cases c <;> simp [γ, mkSpace3]
      rw [hftc, hγ1, hγ0]; ring

lemma tested_eq_testedWithin_closed {Tmax : ℝ} {w : Field}
    (hw : ContDiffOn ℝ ∞ w (closedTube Tmax))
    (hwall : ∀ t ∈ Ioo (0 : ℝ) Tmax, ∀ x, radSq3 x = 1 → w (t, x) = 0)
    {dir : Option (ℝ × Space3)} (hdir : axialOrTemporal dir)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ closedPipe) :
    tested dir w (t, x) = testedWithin Tmax dir w (t, x) := by
  cases dir with
  | none => rfl
  | some e =>
    rcases (show radSq3 x ≤ 1 from hx).eq_or_lt with h1 | ho
    · have hL : tested (some e) w (t, x) = 0 := tested_wall hdir hwall ht h1
      have hR : alongWithin Tmax e w (t, x) = 0 := by
        have ha : HasDerivAt (fun r : ℝ => (t, x) + r • e) e 0 := by
          simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add (t, x))
        have hh := hdir e rfl
        have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), (t, x) + r • e ∈ closedTube Tmax := by
          have hm : ∀ᶠ r in 𝓝 (0 : ℝ), t + r * e.1 ∈ Ioo 0 Tmax :=
            (by fun_prop : Continuous (fun r : ℝ => t + r * e.1)).continuousAt.eventually
              (isOpen_Ioo.eventually_mem (by simpa using ht : t + 0 * e.1 ∈ Ioo 0 Tmax))
          filter_upwards [hm] with r hr
          exact ⟨hr, by change radSq3 (x + r • e.2) ≤ 1; simpa [radSq3, hh.1, hh.2] using h1.le⟩
        have hfd := (hw.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
        have hg : HasDerivAt (fun r : ℝ => w ((t, x) + r • e)) (alongWithin Tmax e w (t, x)) 0 :=
          hfd.comp_hasDerivAt_of_eq 0 ha hmem (by simp)
        have heq : (fun r : ℝ => w ((t, x) + r • e)) =ᶠ[𝓝 0] (fun _ => (0 : Space3)) := by
          have hm : ∀ᶠ r in 𝓝 (0 : ℝ), t + r * e.1 ∈ Ioo 0 Tmax :=
            (by fun_prop : Continuous (fun r : ℝ => t + r * e.1)).continuousAt.eventually
              (isOpen_Ioo.eventually_mem (by simpa using ht : t + 0 * e.1 ∈ Ioo 0 Tmax))
          filter_upwards [hm] with r hr
          exact hwall _ hr (x + r • e.2) (by simpa [radSq3, hh.1, hh.2] using h1)
        exact (hg.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const _ _)
      exact hL.trans hR.symm
    · exact (testedWithin_eq_tested (p := (t, x)) ⟨ht, ho⟩).symm

private lemma shiftZ_mem_pipeOpen {Lz : ℝ} {x : Space3} (hx : x ∈ PipeOpen) :
    shiftZ Lz x ∈ PipeOpen := by
  change (shiftZ Lz x) 0 ^ 2 + (shiftZ Lz x) 1 ^ 2 < 1
  have h0 : (shiftZ Lz x) 0 = x 0 := rfl
  have h1 : (shiftZ Lz x) 1 = x 1 := rfl
  rw [h0, h1]
  exact hx

private lemma partial3_periodic_open {Lz : ℝ} {f : Space3 → ℝ}
    (hper : ∀ y ∈ PipeOpen, f (shiftZ Lz y) = f y) {x : Space3} (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i f (shiftZ Lz x) = partial3 i f x := by
  have hl : (fun y => f (y + mkSpace3 0 0 Lz)) =ᶠ[𝓝 x] f := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
    have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    rw [hsh]; exact hper y hy
  have hf := hl.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hf
  have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
  rw [hsh] at hf
  exact congrArg (fun d : Space3 →L[ℝ] ℝ => d (basis3 i)) hf

private lemma build_kinetic_spatial_time {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    {Q : Field} (hQ_c : ContDiffOn ℝ ∞ Q (closedTube Tmax))
    (hQ_eq : ∀ p ∈ Tube Tmax, Q p = fluctuation Lz μ p.1 (grad3R (P p.1)) p.2)
    {t : ℝ} (htm : t ∈ Ioo (0 : ℝ) Tmax) :
    ∃ p : Space3 → ℝ, ContDiffOn ℝ ∞ p closedPipe ∧
      (∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) ∧
      ∀ x ∈ PipeOpen, Observed (some Tdirection) (t, x)
        (fun y => fluctuation Lz μ y.1 (grad3R (P y.1)) y.2) (grad3R p x) := by
  have hreg := hs.2.2.2.2.2.1
  have hjoint := hs.2.2.2.2.2.2.1
  have hQ_o : ContDiffOn ℝ ∞ Q (Tube Tmax) := hQ_c.mono (tube_sub_closedTube Tmax)
  let F : Space3 → Space3 := fun x => alongWithin Tmax Tdirection Q (t, x)
  have hF_sm : ContDiffOn ℝ ∞ F closedPipe :=
    (alongWithin_smooth hQ_c Tdirection).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨htm, hx⟩)
  have hF_eq : ∀ x ∈ PipeOpen, F x = along Tdirection Q (t, x) := fun x hx =>
    alongWithin_eq_along ⟨htm, hx⟩
  have hQ_per : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen, Q (s, shiftZ Lz x) = Q (s, x) := fun s hsm x hx => by
    obtain ⟨_, hp_per, hp_grad⟩ :=
      grad_fluctuation_scalar (μ := μ) (t := s) hL (hjoint.2 s hsm).2.2 (hreg s hsm.1 hsm.2).2.2.2.1
    rw [hQ_eq (s, x) ⟨hsm, hx⟩, hQ_eq (s, shiftZ Lz x) ⟨hsm, shiftZ_mem_pipeOpen hx⟩,
      hp_grad x hx, hp_grad (shiftZ Lz x) (shiftZ_mem_pipeOpen hx)]
    ext i
    exact partial3_periodic_open hp_per hx i
  have hF_per : ∀ x ∈ PipeOpen, F (shiftZ Lz x) = F x := fun x hx => by
    have hx' : shiftZ Lz x ∈ PipeOpen := shiftZ_mem_pipeOpen hx
    rw [hF_eq (shiftZ Lz x) hx', hF_eq x hx]
    have h1 : HasDerivAt (fun s => Q (s, shiftZ Lz x)) (along Tdirection Q (t, shiftZ Lz x)) t :=
      tube_rate hQ_o (show (t, shiftZ Lz x) ∈ Tube Tmax from ⟨htm, hx'⟩)
    have h2 : HasDerivAt (fun s => Q (s, x)) (along Tdirection Q (t, x)) t :=
      tube_rate hQ_o (show (t, x) ∈ Tube Tmax from ⟨htm, hx⟩)
    have hev : (fun s => Q (s, shiftZ Lz x)) =ᶠ[𝓝 t] (fun s => Q (s, x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds htm] with s hsm using hQ_per s hsm x hx
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  have hF_curl : ∀ x ∈ PipeOpen, ∀ i j : Fin 3,
      partial3 i (fun y => F y j) x = partial3 j (fun y => F y i) x := fun x hx i j => by
    have hQ_curl (s : ℝ) (hsm : s ∈ Ioo (0 : ℝ) Tmax) :
        along (axisDir i) Q (s, x) j = along (axisDir j) Q (s, x) i := by
      obtain ⟨hp_sm, _, hp_grad⟩ :=
        grad_fluctuation_scalar (μ := μ) (t := s) hL (hjoint.2 s hsm).2.2 (hreg s hsm.1 hsm.2).2.2.2.1
      let p_s : Space3 → ℝ := fun y => Real.exp (μ * s) * (P s y - Lz⁻¹ * ∫ z in Ioo 0 Lz, P s (setAxial (y, z)))
      have hp_at : ContDiffAt ℝ ∞ p_s x :=
        hp_sm.contDiffAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)
      have hsymm := hp_at.isSymmSndFDerivAt (by simp)
      have hfd := (hp_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      have he (k : Fin 3) : (fun y => Q (s, y) k) =ᶠ[𝓝 x] partial3 k p_s := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
        rw [hQ_eq (s, y) ⟨hsm, hy⟩, hp_grad y hy]; rfl
      have hcomp (a b : Fin 3) : along (axisDir a) Q (s, x) b = partial3 a (partial3 b p_s) x := by
        rw [← axis_slice hQ_o (p := (s, x)) ⟨hsm, hx⟩ a]
        have hQ_d := ((section_smooth hQ_o hsm).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
        rw [← component_partial hQ_d a b]
        dsimp only [timeSlice]
        unfold partial3
        rw [(he b).fderiv_eq (𝕜 := ℝ)]
        rfl
      rw [hcomp i j, hcomp j i]
      unfold partial3
      rw [fderiv_clm_apply hfd (differentiableAt_const (basis3 j)),
        fderiv_clm_apply hfd (differentiableAt_const (basis3 i))]
      simpa using hsymm (basis3 i) (basis3 j)
    have hside (a b : Fin 3) : partial3 a (fun y => F y b) x =
        along Tdirection (along (axisDir a) Q) (t, x) b := by
      have hF_nhds : F =ᶠ[𝓝 x] timeSlice (along Tdirection Q) t := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hF_eq y hy
      have hF_d := ((section_smooth (along_smooth hQ_o Tdirection) htm).contDiffAt
        (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
      have heq_b : (fun y => F y b) =ᶠ[𝓝 x] (fun y => timeSlice (along Tdirection Q) t y b) :=
        hF_nhds.mono fun y hy => congrArg (fun v : Space3 => v b) hy
      unfold partial3
      rw [heq_b.fderiv_eq (𝕜 := ℝ)]
      change partial3 a (fun y => timeSlice (along Tdirection Q) t y b) x = _
      rw [component_partial hF_d a b, axis_slice (along_smooth hQ_o Tdirection) (p := (t, x)) ⟨htm, hx⟩ a,
        along_commute hQ_o ⟨htm, hx⟩ (axisDir a) Tdirection]
    rw [hside i j, hside j i]
    have hdi : HasDerivAt (fun s => along (axisDir i) Q (s, x) j)
        (along Tdirection (along (axisDir i) Q) (t, x) j) t :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (tube_rate (along_smooth hQ_o (axisDir i)) (p := (t, x)) ⟨htm, hx⟩)
    have hdj : HasDerivAt (fun s => along (axisDir j) Q (s, x) i)
        (along Tdirection (along (axisDir j) Q) (t, x) i) t :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (tube_rate (along_smooth hQ_o (axisDir j)) (p := (t, x)) ⟨htm, hx⟩)
    have hev : (fun s => along (axisDir i) Q (s, x) j) =ᶠ[𝓝 t]
        (fun s => along (axisDir j) Q (s, x) i) := by
      filter_upwards [isOpen_Ioo.mem_nhds htm] with s hsm using hQ_curl s hsm
    exact (hdi.congr_of_eventuallyEq hev.symm).unique hdj
  have hF_mean : (∫ z in (0 : ℝ)..Lz, F (mkSpace3 0 0 z) 2) = 0 := by
    have hopen0 (z : ℝ) : mkSpace3 0 0 z ∈ PipeOpen := by change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1; norm_num
    have hQ_zero (s : ℝ) (hsm : s ∈ Ioo (0 : ℝ) Tmax) :
        (∫ z in Ioo (0 : ℝ) Lz, Q (s, mkSpace3 0 0 z) 2) = 0 := by
      obtain ⟨hp_sm, hp_per, hp_grad⟩ :=
        grad_fluctuation_scalar (μ := μ) (t := s) hL (hjoint.2 s hsm).2.2 (hreg s hsm.1 hsm.2).2.2.2.1
      let p_s : Space3 → ℝ := fun y => Real.exp (μ * s) * (P s y - Lz⁻¹ * ∫ z in Ioo 0 Lz, P s (setAxial (y, z)))
      have hder : ∀ z ∈ uIcc (0 : ℝ) Lz, HasDerivAt (fun r => p_s (mkSpace3 0 0 r))
          (Q (s, mkSpace3 0 0 z) 2) z := fun z _ => by
        rw [hQ_eq (s, mkSpace3 0 0 z) ⟨hsm, hopen0 z⟩, hp_grad _ (hopen0 z)]
        have hline : HasDerivAt (fun r => mkSpace3 0 0 r) (basis3 2) z := by
          have he : (fun r : ℝ => mkSpace3 0 0 r) = fun r => r • basis3 2 := by
            funext r; ext c; fin_cases c <;> simp [mkSpace3, basis3]
          rw [he]; simpa using (hasDerivAt_id z).smul_const (basis3 2)
        have hpd := (hp_sm.contDiffAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds (hopen0 z)) open_sub_closed)).differentiableAt (by simp)
        exact hpd.hasFDerivAt.comp_hasDerivAt z hline
      have hcont : Continuous (fun z => Q (s, mkSpace3 0 0 z) 2) := by
        have hline : Continuous (fun z : ℝ => (s, mkSpace3 0 0 z)) := by
          have he (z : ℝ) : mkSpace3 0 0 z = z • basis3 2 := by
            ext c; fin_cases c <;> simp [mkSpace3, basis3]
          simp_rw [he]; fun_prop
        exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
          hQ_o.continuousOn).comp_continuous hline (fun z => ⟨hsm, hopen0 z⟩)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 Lz)]
      have hsh : mkSpace3 0 0 Lz = shiftZ Lz (mkSpace3 0 0 0) := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh]
      exact sub_eq_zero.mpr (hp_per _ (hopen0 0))
    let f_ax : ℝ → ℝ → ℝ := fun s z => Q (s, mkSpace3 0 0 z) 2
    let df_ax : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun s z =>
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).comp (fderiv ℝ Q (s, mkSpace3 0 0 z))).comp
        (ContinuousLinearMap.inl ℝ ℝ Space3)
    have hline2 : Continuous (fun p : ℝ × ℝ => (p.1, mkSpace3 0 0 p.2)) := by
      have he (z : ℝ) : mkSpace3 0 0 z = z • basis3 2 := by
        ext c; fin_cases c <;> simp [mkSpace3, basis3]
      simp_rw [he]; fun_prop
    have hdiff_int := integrate_slice_derivative isOpen_Ioo Lz htm (f := f_ax) (df := df_ax)
      (fun s hsm => ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
        hQ_o.continuousOn).comp_continuous (hline2.comp (continuous_const.prodMk continuous_id))
        (fun z => ⟨hsm, hopen0 z⟩))
      (by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ Q (p.1, mkSpace3 0 0 p.2)) (Ioo 0 Tmax ×ˢ univ) :=
          (hQ_o.continuousOn_fderiv_of_isOpen tube_open (by simp)).comp hline2.continuousOn
            (fun p hp => ⟨hp.1, hopen0 p.2⟩)
        exact ((continuousOn_const.clm_comp h1).clm_comp continuousOn_const))
      (fun s hsm z => by
        have ha : HasFDerivAt (fun r => (r, mkSpace3 0 0 z)) (ContinuousLinearMap.inl ℝ ℝ Space3) s :=
          (hasFDerivAt_id s).prodMk (hasFDerivAt_const _ _)
        have hQd := ((hQ_o.contDiffAt (tube_open.mem_nhds (show (s, mkSpace3 0 0 z) ∈ Tube Tmax from ⟨hsm, hopen0 z⟩))).differentiableAt (by simp)).hasFDerivAt
        exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).hasFDerivAt.comp (s, mkSpace3 0 0 z) hQd).comp s ha)
    have hderiv0 : (∫ z in Ioo 0 Lz, df_ax t z) 1 = 0 := by
      have h1 : HasDerivAt (fun s => ∫ z in Ioo 0 Lz, f_ax s z) ((∫ z in Ioo 0 Lz, df_ax t z) 1) t :=
        hdiff_int.hasDerivAt
      have hev : (fun s => ∫ z in Ioo 0 Lz, f_ax s z) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds htm] with s hsm using hQ_zero s hsm
      exact (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t (0 : ℝ))
    have hdi_int : IntegrableOn (df_ax t) (Ioo 0 Lz) := by
      have h1 : Continuous (fun z => df_ax t z) := by
        have h2 : Continuous (fun z : ℝ => (t, mkSpace3 0 0 z)) :=
          hline2.comp (continuous_const.prodMk continuous_id)
        have h3 : Continuous (fun z => fderiv ℝ Q (t, mkSpace3 0 0 z)) :=
          (hQ_o.continuousOn_fderiv_of_isOpen tube_open (by simp)).comp_continuous h2 (fun z => ⟨htm, hopen0 z⟩)
        exact (continuous_const.clm_comp h3).clm_comp continuous_const
      exact h1.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [ContinuousLinearMap.integral_apply hdi_int 1] at hderiv0
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans hderiv0
    rw [hF_eq _ (hopen0 z)]
    rfl
  obtain ⟨p, hp_sm, hp_per, hp_grad⟩ := pipe_poincare_potential hL hF_sm hF_per hF_curl hF_mean
  refine ⟨p, hp_sm, hp_per, fun x hx => ?_⟩
  rw [hp_grad x hx, hF_eq x hx]
  have hobs_Q : Observed (some Tdirection) (t, x) Q (along Tdirection Q (t, x)) :=
    observed_value hQ_o ⟨htm, hx⟩
  have hev : (fun r : ℝ => fluctuation Lz μ ((t, x) + r • Tdirection).1
      (grad3R (P ((t, x) + r • Tdirection).1)) ((t, x) + r • Tdirection).2) =ᶠ[𝓝 0]
      (fun r : ℝ => Q ((t, x) + r • Tdirection)) := by
    have hc : Continuous (fun r : ℝ => (t, x) + r • Tdirection) := by fun_prop
    have h0 : (t, x) + (0 : ℝ) • Tdirection ∈ Tube Tmax := by simpa using (⟨htm, hx⟩ : (t, x) ∈ Tube Tmax)
    filter_upwards [hc.continuousAt.eventually (tube_open.eventually_mem h0)] with r hr
    exact (hQ_eq _ hr).symm
  exact hobs_Q.congr_of_eventuallyEq hev

/-- Constructing `KineticSpatial` for all three directions (`none`, `some Zdirection`, `some Tdirection`). -/
theorem build_kinetic_spatial {Lz ν μ Tmax b c : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hb : 0 < b) (hc : c < Tmax) (dir : Option (ℝ × Space3))
    (hdir : dir = none ∨ dir = some Zdirection ∨ dir = some Tdirection) :
    KineticSpatial Lz μ b c (fun p => fluctuation Lz μ p.1 (u p.1) p.2) P dir := by
  have hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hreg := hs.2.2.2.2.2.1
  have hjoint := hs.2.2.2.2.2.2.1
  let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
  have hw_c : ContDiffOn ℝ ∞ w (closedTube Tmax) := fluctuation_closed_smooth hL.le μ hu
  have hQ_c := pressureGradWithin_smooth (Lz := Lz) (ν := ν) (μ := μ) hL.le hu
  have hQ_o : ContDiffOn ℝ ∞ (pressureGradWithin Lz ν μ Tmax u) (Tube Tmax) :=
    hQ_c.mono (tube_sub_closedTube Tmax)
  have hwall : ∀ t ∈ Ioo (0 : ℝ) Tmax, ∀ x, radSq3 x = 1 → w (t, x) = 0 := fun t ht x hx => by
    have hu₀ := (hreg t ht.1 ht.2).2.2.2.2
    have he (s : ℝ) : u t (mkSpace3 (x 0) (x 1) s) = 0 := hu₀ _ hx
    simp [w, fluctuation, nonZeroAxialR, axialMeanR, hu₀ x hx, he]
  have hax_or_t : axialOrTemporal dir := by
    rcases hdir with rfl | rfl | rfl <;> simp [axialOrTemporal, Zdirection, Tdirection, basis3]
  intro t ht
  have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans hc⟩
  have hz_c : ContDiffOn ℝ ∞ (fun x => tested dir w (t, x)) closedPipe := by
    have h1 : ContDiffOn ℝ ∞ (fun x => testedWithin Tmax dir w (t, x)) closedPipe :=
      (testedWithin_smooth hw_c dir).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨htm, hx⟩)
    exact h1.congr fun x hx => tested_eq_testedWithin_closed hw_c hwall hax_or_t htm hx
  refine ⟨hz_c, ?_⟩
  rcases hdir with rfl | rfl | rfl
  · -- Case `dir = none`
    obtain ⟨hp_sm, hp_per, hp_grad⟩ :=
      grad_fluctuation_scalar (μ := μ) (t := t) hL (hjoint.2 t htm).2.2 (hreg t htm.1 htm.2).2.2.2.1
    exact ⟨_, hp_sm, hp_per, fun x hx => hp_grad x hx⟩
  · -- Case `dir = some Zdirection`
    obtain ⟨hp0_sm, hp0_per, hp0_grad⟩ :=
      grad_fluctuation_scalar (μ := μ) (t := t) hL (hjoint.2 t htm).2.2 (hreg t htm.1 htm.2).2.2.2.1
    let p0 : Space3 → ℝ := fun x => Real.exp (μ * t) * (P t x - Lz⁻¹ * ∫ z in Ioo 0 Lz, P t (setAxial (x, z)))
    let p : Space3 → ℝ := fun x => fderivWithin ℝ p0 closedPipe x (basis3 2)
    have hp_sm : ContDiffOn ℝ ∞ p closedPipe :=
      (hp0_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hp_eq : ∀ x ∈ PipeOpen, p x = partial3 2 p0 x := fun x hx => by
      unfold p partial3
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    have hp_per : ∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x := fun x hx => by
      rw [hp_eq x hx, hp_eq (shiftZ Lz x) hx]
      have hl : (fun y => p0 (y + mkSpace3 0 0 Lz)) =ᶠ[𝓝 x] p0 := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
        have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
        rw [hsh]; exact hp0_per y hy
      have hf := hl.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp_add_right] at hf
      have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
      rw [hsh] at hf
      exact congrArg (fun d : Space3 →L[ℝ] ℝ => d (basis3 2)) hf
    refine ⟨p, hp_sm, hp_per, fun x hx => ?_⟩
    have hgrad_eq : grad3R p x = along Zdirection (pressureGradWithin Lz ν μ Tmax u) (t, x) := by
      have hp0_at : ContDiffAt ℝ ∞ p0 x :=
        hp0_sm.contDiffAt (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)
      have hsymm := hp0_at.isSymmSndFDerivAt (by simp)
      have hp_nhds : p =ᶠ[𝓝 x] partial3 2 p0 := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hp_eq y hy
      ext i
      change partial3 i p x = along Zdirection (pressureGradWithin Lz ν μ Tmax u) (t, x) i
      have h1 : partial3 i p x = partial3 2 (partial3 i p0) x := by
        unfold partial3
        rw [hp_nhds.fderiv_eq (𝕜 := ℝ)]
        change fderiv ℝ (fun y => fderiv ℝ p0 y (basis3 2)) x (basis3 i) =
          fderiv ℝ (fun y => fderiv ℝ p0 y (basis3 i)) x (basis3 2)
        have hfd := (hp0_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
        rw [fderiv_clm_apply hfd (differentiableAt_const (basis3 2)),
          fderiv_clm_apply hfd (differentiableAt_const (basis3 i))]
        simpa using hsymm (basis3 i) (basis3 2)
      have h2 : partial3 i p0 =ᶠ[𝓝 x] fun y => pressureGradWithin Lz ν μ Tmax u (t, y) i := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
        rw [pressureGradWithin_eq hL hs ⟨htm, hy⟩, hp0_grad y hy]
        rfl
      rw [h1]
      change fderiv ℝ (partial3 i p0) x (basis3 2) = _
      rw [h2.fderiv_eq (𝕜 := ℝ)]
      have hQ_s : HasFDerivAt (fun y => pressureGradWithin Lz ν μ Tmax u (t, y))
          ((fderiv ℝ (pressureGradWithin Lz ν μ Tmax u) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Space3)) x := by
        have hf := ((hQ_o.contDiffAt (tube_open.mem_nhds (show (t, x) ∈ Tube Tmax from ⟨htm, hx⟩))).differentiableAt (by simp)).hasFDerivAt
        exact hf.comp x ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x))
      have hei := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x hQ_s
      change fderiv ℝ ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ) ∘ fun y => pressureGradWithin Lz ν μ Tmax u (t, y)) x (basis3 2) = _
      rw [hei.fderiv]
      rfl
    rw [hgrad_eq]
    have hobs_Q : Observed (some Zdirection) (t, x) (pressureGradWithin Lz ν μ Tmax u)
        (along Zdirection (pressureGradWithin Lz ν μ Tmax u) (t, x)) :=
      observed_value hQ_o ⟨htm, hx⟩
    have hev : (fun r : ℝ => fluctuation Lz μ ((t, x) + r • Zdirection).1
        (grad3R (P ((t, x) + r • Zdirection).1)) ((t, x) + r • Zdirection).2) =ᶠ[𝓝 0]
        (fun r : ℝ => pressureGradWithin Lz ν μ Tmax u ((t, x) + r • Zdirection)) := by
      have hc : Continuous (fun r : ℝ => (t, x) + r • Zdirection) := by fun_prop
      have h0 : (t, x) + (0 : ℝ) • Zdirection ∈ Tube Tmax := by simpa using (⟨htm, hx⟩ : (t, x) ∈ Tube Tmax)
      filter_upwards [hc.continuousAt.eventually (tube_open.eventually_mem h0)] with r hr
      exact (pressureGradWithin_eq hL hs hr).symm
    exact hobs_Q.congr_of_eventuallyEq hev
  · -- Case `dir = some Tdirection`
    exact build_kinetic_spatial_time hL hs hQ_c (fun _ hp => pressureGradWithin_eq hL hs hp) htm

/-! ## 4. Constructing `SlabVector` / `SlabTensor` and `KineticSlab` on `[b, c] ⊆ (0, T]` -/

lemma slabBox_compact (b c Lz : ℝ) :
    IsCompact (Icc b c ×ˢ (closedPipe ∩ {x : Space3 | 0 ≤ x 2 ∧ x 2 ≤ Lz})) := by
  refine isCompact_Icc.prod ?_
  have hclosed : IsClosed (closedPipe ∩ {x : Space3 | 0 ≤ x 2 ∧ x 2 ≤ Lz}) := by
    refine closed_rad.inter ?_
    have hc : Continuous (fun x : Space3 => x 2) := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).continuous
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hbdd : Bornology.IsBounded (closedPipe ∩ {x : Space3 | 0 ≤ x 2 ∧ x 2 ≤ Lz}) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Space3)]
    refine ⟨Real.sqrt (1 + max 0 Lz ^ 2), fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hrad : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx.1
    have hz : x 2 ^ 2 ≤ max 0 Lz ^ 2 := by
      have h1 : 0 ≤ x 2 := hx.2.1
      have h2 : x 2 ≤ max 0 Lz := hx.2.2.trans (le_max_right 0 Lz)
      nlinarith
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

lemma slab_memLp_of_continuousOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b c Lz : ℝ} {f : ℝ × Space3 → E}
    (hf : ContinuousOn f (Icc b c ×ˢ closedPipe)) :
    MemLp ((Ioo b c ×ˢ PipeFund Lz).indicator f) 2 (volume : Measure (ℝ × Space3)) := by
  let S := Ioo b c ×ˢ PipeFund Lz
  have hSm : MeasurableSet S := measurableSet_Ioo.prod (fund_measurable Lz)
  have hS_sub : S ⊆ Icc b c ×ˢ (closedPipe ∩ {x : Space3 | 0 ≤ x 2 ∧ x 2 ≤ Lz}) := fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1, open_sub_closed hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩
  have hS_sub2 : Icc b c ×ˢ (closedPipe ∩ {x : Space3 | 0 ≤ x 2 ∧ x 2 ≤ Lz}) ⊆ Icc b c ×ˢ closedPipe :=
    Set.prod_mono Set.Subset.rfl Set.inter_subset_left
  obtain ⟨M, hM⟩ := (slabBox_compact b c Lz).exists_bound_of_continuousOn (hf.mono hS_sub2)
  have hfin : (volume : Measure (ℝ × Space3)) S < ⊤ := by
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have h1 : (volume : Measure (ℝ × Space3)) S = volume (Ioo b c) * volume (PipeFund Lz) := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_prod (Ioo b c) (PipeFund Lz)
    rw [h1]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top (measure_lt_top (pipeMeasure Lz) univ |> fun h => by
      simpa [pipeMeasure] using h)
  have : IsFiniteMeasure ((volume : Measure (ℝ × Space3)).restrict S) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  rw [memLp_indicator_iff_restrict hSm.nullMeasurableSet]
  refine MemLp.of_bound ((hf.mono (hS_sub.trans hS_sub2)).aestronglyMeasurable hSm) (max M 0) ?_
  filter_upwards [ae_restrict_mem hSm] with p hp
  exact (hM p (hS_sub hp)).trans (le_max_left M 0)

def slabLp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b c Lz : ℝ} {f : ℝ × Space3 → E}
    (hf : ContinuousOn f (Icc b c ×ˢ closedPipe)) : Lp E 2 (volume : Measure (ℝ × Space3)) :=
  (slab_memLp_of_continuousOn (b := b) (c := c) (Lz := Lz) hf).toLp _

lemma slabLp_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b c Lz : ℝ} {f : ℝ × Space3 → E}
    (hf : ContinuousOn f (Icc b c ×ˢ closedPipe)) :
    ∀ᵐ p : ℝ × Space3, if p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz then slabLp (b := b) (c := c) (Lz := Lz) hf p = f p
      else slabLp (b := b) (c := c) (Lz := Lz) hf p = 0 := by
  filter_upwards [(slab_memLp_of_continuousOn (b := b) (c := c) (Lz := Lz) hf).coeFn_toLp] with p hp
  by_cases h : p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz
  · simp only [h, ↓reduceIte]
    exact hp.trans (indicator_of_mem (show p ∈ Ioo b c ×ˢ PipeFund Lz from h) f)
  · simp only [h, ↓reduceIte]
    exact hp.trans (indicator_of_notMem (show p ∉ Ioo b c ×ˢ PipeFund Lz from h) f)

lemma slabLp_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b c Lz : ℝ} {f : ℝ × Space3 → E}
    (hf : ContinuousOn f (Icc b c ×ˢ closedPipe)) :
    ‖slabLp (b := b) (c := c) (Lz := Lz) hf‖ ^ 2 =
      ∫ t in Ioo b c, ∫ x, ‖f (t, x)‖ ^ 2 ∂pipeMeasure Lz := by
  have hint : Integrable (fun p : ℝ × Space3 => ‖slabLp (b := b) (c := c) (Lz := Lz) hf p‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have h1 : ‖slabLp (b := b) (c := c) (Lz := Lz) hf‖ ^ 2 =
      ∫ p : ℝ × Space3, ‖slabLp (b := b) (c := c) (Lz := Lz) hf p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := slabLp (b := b) (c := c) (Lz := Lz) hf), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [h1]
  refine (restrict_slab (b := b) (c := c) (Lz := Lz) hint ?_).trans ?_
  · filter_upwards [slabLp_ae (b := b) (c := c) (Lz := Lz) hf] with p hp hn
    simp only [hn, ↓reduceIte] at hp
    simp [hp]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
        (slabLp_ae (b := b) (c := c) (Lz := Lz) hf))] with t ht hpx
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (fund_measurable Lz), ae_restrict_of_ae hpx] with x hx h
    simp only [ht, hx, and_self, ↓reduceIte] at h
    rw [h]

/-- Construct a `KineticSlab` on `[b, c] ⊆ (0, T]` directly from `IsStrongPertNSSolOn`,
for any of the three directions (`none`, `some Zdirection`, `some Tdirection`). -/
theorem build_kinetic_slab {Lz ν μ T Tmax b c : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hb : 0 < b) (hbc : b ≤ c) (hcT : c ≤ T) (hT : T < Tmax)
    (dir : Option (ℝ × Space3))
    (hdir : dir = none ∨ dir = some Zdirection ∨ dir = some Tdirection) :
    ∃ s : KineticSlab ν μ,
      kineticSlabLaw Lz μ T u P dir s.initial s.final s.v s.dt s.lap s.adv s.lift s.gradP s.h s.G ∧
      s.initial = normL2Pipe Lz (fun x => tested dir (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (b, x)) ∧
      s.final = normL2Pipe Lz (fun x => tested dir (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (c, x)) ∧
      ‖s.v‖ ^ 2 = ∫ t in Ioo b c, ∫ x, ‖tested dir (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (t, x)‖ ^ 2 ∂pipeMeasure Lz ∧
      ‖s.G‖ ^ 2 = ∫ t in Ioo b c, ∫ x, ∑ i : Fin 3,
        ‖partial3 i (timeSlice (tested dir (fun p => fluctuation Lz μ p.1 (u p.1) p.2)) t) x‖ ^ 2 ∂pipeMeasure Lz ∧
      ‖s.h‖ ^ 2 = ∫ t in Ioo b c, ∫ x, ‖testedWithin Tmax dir (forcingWithin Lz μ Tmax u) (t, x)‖ ^ 2 ∂pipeMeasure Lz ∧
      slabRZNorm s.v ^ 2 = ∫ t in Ioo b c, ∫ x,
        ‖selectRZ x (tested dir (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (t, x))‖ ^ 2 ∂pipeMeasure Lz := by
  have hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hreg := hs.2.2.2.2.2.1
  let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
  have hw_c : ContDiffOn ℝ ∞ w (closedTube Tmax) := fluctuation_closed_smooth hL.le μ hu
  have hw_o : ContDiffOn ℝ ∞ w (Tube Tmax) := hw_c.mono (tube_sub_closedTube Tmax)
  have hsub_tube : Icc b c ×ˢ closedPipe ⊆ closedTube Tmax :=
    Set.prod_mono (fun t ht => ⟨hb.trans_le ht.1, ht.2.trans_lt (hcT.trans_lt hT)⟩) Set.Subset.rfl
  have hwall : ∀ t ∈ Ioo (0 : ℝ) Tmax, ∀ x, radSq3 x = 1 → w (t, x) = 0 := fun t ht x hx => by
    have hu₀ := (hreg t ht.1 ht.2).2.2.2.2
    have he (s : ℝ) : u t (mkSpace3 (x 0) (x 1) s) = 0 := hu₀ _ hx
    simp [w, fluctuation, nonZeroAxialR, axialMeanR, hu₀ x hx, he]
  have hax_or_t : axialOrTemporal dir := by
    rcases hdir with rfl | rfl | rfl <;> simp [axialOrTemporal, Zdirection, Tdirection, basis3]
  -- Smooth closed-tube extensions of all 8 fields
  let fv : Field := testedWithin Tmax dir w
  let fd : Field := testedWithin Tmax dir (alongWithin Tmax Tdirection w)
  let fl : Field := testedWithin Tmax dir (lapWithin Tmax w)
  let fa : Field := testedWithin Tmax dir (fun p => poiseuilleV p.2 • alongWithin Tmax Zdirection w p)
  let fr : Field := testedWithin Tmax dir (fun p => mkSpace3 0 0 (WfieldR (timeSlice w p.1) p.2))
  let fq : Field := testedWithin Tmax dir (pressureGradWithin Lz ν μ Tmax u)
  let fh : Field := testedWithin Tmax dir (forcingWithin Lz μ Tmax u)
  let fG : ℝ × Space3 → PiLp 2 (fun _ : Fin 3 => Space3) :=
    fun p => WithLp.toLp 2 (fun i : Fin 3 => testedWithin Tmax dir (alongWithin Tmax (axisDir i) w) p)
  have hfv_c : ContinuousOn fv (Icc b c ×ˢ closedPipe) := (testedWithin_smooth hw_c dir).continuousOn.mono hsub_tube
  have hfd_c : ContinuousOn fd (Icc b c ×ˢ closedPipe) :=
    (testedWithin_smooth (alongWithin_smooth hw_c Tdirection) dir).continuousOn.mono hsub_tube
  have hfl_c : ContinuousOn fl (Icc b c ×ˢ closedPipe) :=
    (testedWithin_smooth (lapWithin_smooth hw_c) dir).continuousOn.mono hsub_tube
  have hfa_c : ContinuousOn fa (Icc b c ×ˢ closedPipe) :=
    (testedWithin_smooth ((poiseuilleV_closed_smooth Tmax).smul (alongWithin_smooth hw_c Zdirection)) dir).continuousOn.mono hsub_tube
  have hfr_c : ContinuousOn fr (Icc b c ×ˢ closedPipe) :=
    (testedWithin_smooth (liftField_closed_smooth hw_c) dir).continuousOn.mono hsub_tube
  have hfq_c : ContinuousOn fq (Icc b c ×ˢ closedPipe) :=
    (testedWithin_smooth (pressureGradWithin_smooth (Lz := Lz) (ν := ν) (μ := μ) hL.le hu) dir).continuousOn.mono hsub_tube
  have hfh_c : ContinuousOn fh (Icc b c ×ˢ closedPipe) :=
    (testedWithin_smooth (forcingWithin_smooth (Lz := Lz) (μ := μ) hL.le hu) dir).continuousOn.mono hsub_tube
  have hfG_c : ContinuousOn fG (Icc b c ×ˢ closedPipe) := by
    have hcomp (i : Fin 3) : ContinuousOn (fun p => testedWithin Tmax dir (alongWithin Tmax (axisDir i) w) p)
        (Icc b c ×ˢ closedPipe) :=
      (testedWithin_smooth (alongWithin_smooth hw_c (axisDir i)) dir).continuousOn.mono hsub_tube
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => Space3)).comp_continuousOn (continuousOn_pi.mpr hcomp)
  let s : KineticSlab ν μ := {
    v := slabLp (b := b) (c := c) (Lz := Lz) hfv_c
    dt := slabLp (b := b) (c := c) (Lz := Lz) hfd_c
    lap := slabLp (b := b) (c := c) (Lz := Lz) hfl_c
    adv := slabLp (b := b) (c := c) (Lz := Lz) hfa_c
    lift := slabLp (b := b) (c := c) (Lz := Lz) hfr_c
    gradP := slabLp (b := b) (c := c) (Lz := Lz) hfq_c
    h := slabLp (b := b) (c := c) (Lz := Lz) hfh_c
    G := slabLp (b := b) (c := c) (Lz := Lz) hfG_c
    initial := normL2Pipe Lz (fun x => tested dir w (b, x))
    final := normL2Pipe Lz (fun x => tested dir w (c, x))
  }
  -- Helper: `kineticTrace` at any `t ∈ Ioo 0 Tmax`
  have htrace (t : ℝ) (htm : t ∈ Ioo (0 : ℝ) Tmax) :
      kineticTrace Lz t (normL2Pipe Lz (fun x => tested dir w (t, x))) (tested dir w) := by
    have hcont : ContinuousOn (fun x => tested dir w (t, x)) closedPipe :=
      ((testedWithin_smooth hw_c dir).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => ⟨htm, hx⟩)).congr fun x hx => tested_eq_testedWithin_closed hw_c hwall hax_or_t htm hx
    have hint : Integrable (fun x => ‖tested dir w (t, x)‖ ^ 2) (pipeMeasure Lz) :=
      continuous_pipe_integrable (hcont.norm.pow 2)
    refine ⟨hint, ?_⟩
    have hmeas : AEStronglyMeasurable (fun x => tested dir w (t, x)) (pipeMeasure Lz) :=
      (hcont.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
    have hmem : MemLp (fun x => tested dir w (t, x)) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
    let g := hmem.toLp (fun x => tested dir w (t, x))
    have hgn : ‖g‖ = normL2Pipe Lz (fun x => tested dir w (t, x)) := Lp.norm_toLp _ hmem
    rw [← hgn, ← real_inner_self_eq_norm_sq (x := g), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [real_inner_self_eq_norm_sq, hx]
  -- Helper: `Observed` from agreement with a `ContDiffOn` function on `Tube Tmax`
  have hobs_of_eq {g_phys g_ext : Field} (hg_c : ContDiffOn ℝ ∞ g_ext (closedTube Tmax))
      (heq : ∀ y ∈ Tube Tmax, g_phys y = g_ext y) {p : ℝ × Space3} (hp : p ∈ Tube Tmax) :
      Observed dir p g_phys (testedWithin Tmax dir g_ext p) := by
    rw [testedWithin_eq_tested hp]
    have h1 := observed_value (dir := dir) (hg_c.mono (tube_sub_closedTube Tmax)) hp
    cases dir with
    | none => exact (heq p hp).trans h1
    | some e =>
      have hc : Continuous (fun r : ℝ => p + r • e) := by fun_prop
      have h0 : p + (0 : ℝ) • e ∈ Tube Tmax := by simpa using hp
      have hev : (fun r : ℝ => g_phys (p + r • e)) =ᶠ[𝓝 0] (fun r : ℝ => g_ext (p + r • e)) := by
        filter_upwards [hc.continuousAt.eventually (tube_open.eventually_mem h0)] with r hr using heq _ hr
      exact h1.congr_of_eventuallyEq hev
  refine ⟨s, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · -- `kineticSlabLaw`
    refine ⟨b, c, hb.le, hbc, hcT, ⟨hb, htrace b ⟨hb, (hbc.trans hcT).trans_lt hT⟩,
      htrace c ⟨hb.trans_le hbc, hcT.trans_lt hT⟩,
      build_kinetic_spatial hL hs hb (hcT.trans_lt hT) dir hdir⟩, ?_⟩
    filter_upwards [slabLp_ae (b := b) (c := c) (Lz := Lz) hfv_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfd_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfl_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfa_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfr_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfq_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfh_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfG_c] with p hv hd hl ha hr hq hh hG
    by_cases hp : p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz
    · simp only [hp] at hv hd hl ha hr hq hh hG ⊢
      have hpt : p ∈ Tube Tmax := ⟨⟨hb.trans hp.1.1, hp.1.2.trans (hcT.trans_lt hT)⟩, hp.2.1⟩
      rw [hv, hd, hl, ha, hr, hq, hh, hG]
      refine ⟨hobs_of_eq hw_c (fun _ _ => rfl) hpt,
        hobs_of_eq (alongWithin_smooth hw_c Tdirection)
          (fun y hy => ((tube_rate hw_o hy).deriv).trans (alongWithin_eq_along hy).symm) hpt,
        hobs_of_eq (lapWithin_smooth hw_c) (fun y hy => (lapWithin_eq hw_c hy).symm) hpt,
        hobs_of_eq ((poiseuilleV_closed_smooth Tmax).smul (alongWithin_smooth hw_c Zdirection))
          (fun y hy => by
            change poiseuilleV y.2 • partial3 2 (fluctuation Lz μ y.1 (u y.1)) y.2 =
              poiseuilleV y.2 • alongWithin Tmax Zdirection w y
            rw [alongWithin_eq_along hy, ← tube_axial hw_o hy]) hpt,
        hobs_of_eq (liftField_closed_smooth hw_c) (fun _ _ => rfl) hpt,
        hobs_of_eq (pressureGradWithin_smooth (Lz := Lz) (ν := ν) (μ := μ) hL.le hu)
          (fun y hy => (pressureGradWithin_eq hL hs hy).symm) hpt,
        hobs_of_eq (forcingWithin_smooth (Lz := Lz) (μ := μ) hL.le hu)
          (fun y hy => (forcingWithin_eq hu hy).symm) hpt,
        fun i => hobs_of_eq (alongWithin_smooth hw_c (axisDir i))
          (fun y hy => (axis_slice hw_o hy i).trans (alongWithin_eq_along hy).symm) hpt⟩
    · simp only [hp] at hv hd hl ha hr hq hh hG ⊢
      exact ⟨hv, hd, hl, ha, hr, hq, hh, hG⟩
  · -- `‖s.v‖ ^ 2`
    rw [slabLp_norm_sq hfv_c]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hT)⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    dsimp only [fv]
    rw [testedWithin_eq_tested (p := (t, x)) ⟨htm, hx.1⟩]
  · -- `‖s.G‖ ^ 2`
    rw [slabLp_norm_sq hfG_c]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hT)⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    change ‖testedWithin Tmax dir (alongWithin Tmax (axisDir i) w) (t, x)‖ ^ 2 = _
    have h1 : testedWithin Tmax dir (alongWithin Tmax (axisDir i) w) (t, x) =
        partial3 i (timeSlice (tested dir w) t) x := by
      have hobs_i := hobs_of_eq (alongWithin_smooth hw_c (axisDir i))
        (fun y hy => (axis_slice hw_o hy i).trans (alongWithin_eq_along hy).symm)
        (show (t, x) ∈ Tube Tmax from ⟨htm, hx.1⟩)
      exact observed_gradient hw_o (show (t, x) ∈ Tube Tmax from ⟨htm, hx.1⟩) hobs_i
    rw [h1]
  · -- `‖s.h‖ ^ 2`
    exact slabLp_norm_sq hfh_c
  · -- `slabRZNorm s.v ^ 2`
    rw [← slabRZ_norm_eq s.v]
    have hrz_int : Integrable (fun p : ℝ × Space3 => ‖slabRZ s.v p‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have h1 : ‖slabRZ s.v‖ ^ 2 = ∫ p : ℝ × Space3, ‖slabRZ s.v p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (x := slabRZ s.v), L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [h1]
    refine (restrict_slab (b := b) (c := c) (Lz := Lz) hrz_int ?_).trans ?_
    · filter_upwards [slabRZ_ae s.v, slabLp_ae (b := b) (c := c) (Lz := Lz) hfv_c] with p hrz hv hn
      simp only [hn, ↓reduceIte] at hv
      rw [hrz, hv]
      have h0 : selectRZ p.2 0 = 0 := by ext i; fin_cases i <;> simp [selectRZ, mkSpace3, compR_R, WfieldR]
      simp [h0]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
          ((slabRZ_ae s.v).and (slabLp_ae (b := b) (c := c) (Lz := Lz) hfv_c)))] with t ht hpx
      have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hT)⟩
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (fund_measurable Lz), ae_restrict_of_ae hpx] with x hx h
      obtain ⟨hrz, hv⟩ := h
      simp only [ht, hx, and_self, ↓reduceIte] at hv
      dsimp only [fv] at hv
      rw [hrz, hv, testedWithin_eq_tested (p := (t, x)) ⟨htm, hx.1⟩]

end PipePoiseuille
