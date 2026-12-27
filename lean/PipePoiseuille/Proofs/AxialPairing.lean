-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LiftPairing
public import PipePoiseuille.Proofs.KineticEquation
public import PipePoiseuille.Proofs.DriftFields

/-!
# The work of the differentiated lift term

A field which is smooth up to the wall has its classical derivatives as weak
derivatives. So the axial derivatives in the energy test are those bounded in
Proposition 4.1.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open scoped ContDiff

variable {Lz μ T : ℝ}

lemma mean_continuous (Lz : ℝ) {f : Space3 → Space3} (hf : ContinuousOn f closedPipe) : ContinuousOn (axialMeanR Lz f) closedPipe := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hg : Continuous (fun p : closedPipe × ℝ => f (mkSpace3 (p.1.val 0) (p.1.val 1) p.2)) := by
    refine hf.comp_continuous ?_ fun p => ?_
    · have he : (fun p : closedPipe × ℝ => mkSpace3 (p.1.val 0) (p.1.val 1) p.2) =
          fun p => (p.1.val 0) • basis3 0 + (p.1.val 1) • basis3 1 + p.2 • basis3 2 := by
        funext p
        ext c
        fin_cases c <;> simp [mkSpace3,basis3]
      rw [he]
      fun_prop
    · exact p.1.property
  have : LocallyCompactSpace closedPipe := (closed_rad : IsClosed closedPipe).locallyCompactSpace
  have hi := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (x : closedPipe) (z : ℝ) => f (mkSpace3 (x.val 0) (x.val 1) z)) hg (isCompact_Icc (a := (0 : ℝ)) (b := Lz))
  refine (hi.const_smul (Lz⁻¹ : ℝ)).congr fun x => ?_
  change _ = (Lz⁻¹ : ℝ) • ∫ z in Ioo (0 : ℝ) Lz, f (mkSpace3 (x.val 0) (x.val 1) z)
  rw [← integral_Icc_eq_integral_Ioo]
  rfl

lemma continuous_mem {f : Space3 → ℝ} (hf : ContinuousOn f closedPipe) : MemLp (fun x => (f x : ℂ)) 2 (pipeMeasure Lz) := by
  have hm : AEStronglyMeasurable (fun x => (f x : ℂ)) (pipeMeasure Lz) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (continuous_pipe_integrable hf).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (continuous_pipe_integrable (Lz := Lz) (hf.pow 2)).congr (ae_of_all _ fun x => ?_)
  change f x ^ 2 = ‖(f x : ℂ)‖ ^ 2
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- A classical derivative which is continuous up to the wall is a weak one. -/
lemma scalar_classical (hL : 0 < Lz) {f g : Space3 → ℝ} (hf : ContinuousOn f closedPipe) (hd : DifferentiableOn ℝ f PipeOpen)
    (hg : ContinuousOn g closedPipe) {i : Fin 3} (he : ∀ x ∈ PipeOpen, partial3 i f x = g x) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    HasWeakDerivPipe Lz i (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) := by
  refine ⟨continuous_mem hf,continuous_mem hg,fun φ hφ => ?_⟩
  obtain ⟨⟨hc,hper⟩,r,hr,hw⟩ := hφ
  have hder (x : Space3) (hx : x ∈ PipeOpen) : partial3 i (fun x => φ x * f x) x = partial3 i φ x * f x + φ x * g x := by
    have h₁ : DifferentiableAt ℝ φ x := hc.differentiable (by simp) x
    have h₂ : DifferentiableAt ℝ f x := hd.differentiableAt (pipeOpen_isOpen.mem_nhds hx)
    rw [← he x hx]
    unfold partial3
    rw [show fderiv ℝ (fun x => φ x * f x) x = _ from (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv]
    simp
    ring
  have hae : ∀ᵐ x ∂pipeMeasure Lz, partial3 i (fun x => φ x * f x) x = partial3 i φ x * f x + φ x * g x := by
    filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx using hder x hx.1
  have h₁ : Integrable (fun x => partial3 i φ x * f x) (pipeMeasure Lz) :=
    continuous_pipe_integrable ((test_partial_continuous hc i).continuousOn.mul hf)
  have h₂ : Integrable (fun x => φ x * g x) (pipeMeasure Lz) := continuous_pipe_integrable (hc.continuous.continuousOn.mul hg)
  have hz := pipe_derivative_zero hL (f := fun x => φ x * f x)
    (fun x hx => by
      have h : rad3 x = 1 := by rw [rad3,hx,Real.sqrt_one]
      simp only [hw x (h ▸ hr.le),zero_mul])
    (fun x hx => by simp only [hper x,hp x hx]) (hc.continuous.continuousOn.mul hf)
    (fun x hx => ((hc.differentiable (by simp) x).mul (hd.differentiableAt (pipeOpen_isOpen.mem_nhds hx))).differentiableWithinAt)
    i ((h₁.add h₂).congr (hae.mono fun x hx => hx.symm))
  rw [integral_congr_ae hae,integral_add h₁ h₂] at hz
  have hr₁ : ∫ x in PipeFund Lz, partial3 i φ x • (f x : ℂ) = ((∫ x, partial3 i φ x * f x ∂pipeMeasure Lz : ℝ) : ℂ) := by
    refine Eq.trans ?_ integral_complex_ofReal
    exact integral_congr_ae (ae_of_all _ fun x => by simp)
  have hr₂ : ∫ x in PipeFund Lz, φ x • (g x : ℂ) = ((∫ x, φ x * g x ∂pipeMeasure Lz : ℝ) : ℂ) := by
    refine Eq.trans ?_ integral_complex_ofReal
    exact integral_congr_ae (ae_of_all _ fun x => by simp)
  rw [hr₁,hr₂,← Complex.ofReal_neg]
  congr 1
  linarith only [hz]

lemma vector_classical (hL : 0 < Lz) {f g : Space3 → Space3} (hf : ContinuousOn f closedPipe) (hd : DifferentiableOn ℝ f PipeOpen)
    (hg : ContinuousOn g closedPipe) {i : Fin 3} (he : ∀ x ∈ PipeOpen, partial3 i f x = g x) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    HasWeakDerivPipe Lz i (fun x => realToComplex (f x)) (fun x => realToComplex (g x)) := by
  have hj (v : Space3 → Space3) : (fun x => realToComplex (v x)) = joinComp fun c x => (v x c : ℂ) := by
    funext x
    ext c
    fin_cases c <;> rfl
  rw [hj f,hj g]
  apply join_weak
  intro c
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) c
  refine scalar_classical hL (e.continuous.comp_continuousOn hf) (fun x hx => e.differentiableAt.comp_differentiableWithinAt x (hd x hx))
    (e.continuous.comp_continuousOn hg) (fun x hx => ?_) (fun x hx => congrArg (fun v : Space3 => v c) (hp x hx))
  have hx' := (hd.differentiableAt (pipeOpen_isOpen.mem_nhds hx)).hasFDerivAt
  change partial3 i (fun y => f y c) x = g x c
  rw [← he x hx]
  unfold partial3
  rw [show fderiv ℝ (fun y => f y c) x = _ from (e.hasFDerivAt.comp x hx').fderiv]
  rfl

/-- The lift of the axial derivative. -/
lemma lift_axial {w : Field} {p : ℝ × Space3} {a r : Space3} (hw : Observed (some Zdirection) p w a)
    (hr : Observed (some Zdirection) p (fun y => mkSpace3 0 0 (WfieldR (fun x => w (y.1,x)) y.2)) r) :
    r = mkSpace3 0 0 (p.2 0 * a 0 + p.2 1 * a 1) := by
  have hw' : HasDerivAt (fun s : ℝ => w (p + s • Zdirection)) a 0 := hw
  have hc (c : Fin 3) : HasDerivAt (fun s : ℝ => w (p + s • Zdirection) c) (a c) 0 :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hw'
  have hm (q : ℝ) : mkSpace3 0 0 q = q • basis3 2 := by
    ext c
    fin_cases c <;> simp [mkSpace3,basis3]
  have h₁ := (((hc 0).const_mul (p.2 0)).add ((hc 1).const_mul (p.2 1))).smul_const (basis3 2)
  rw [hm]
  refine HasDerivAt.unique hr (h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  have e₀ : (p + s • Zdirection).2 0 = p.2 0 := by simp [Zdirection,basis3]
  have e₁ : (p + s • Zdirection).2 1 = p.2 1 := by simp [Zdirection,basis3]
  change mkSpace3 0 0 ((p + s • Zdirection).2 0 * w (p + s • Zdirection) 0 + (p + s • Zdirection).2 1 * w (p + s • Zdirection) 1) = _
  rw [hm,e₀,e₁]
  rfl

/-- The product of the norms of the two components on (0,T) bounds the work of
the axial derivative of the lift term. -/
theorem axial_lift (hL : 0 < Lz) {ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T < Tmax) {X : TimeL2 (PipeVelocity Lz)}
    (hX : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → ∀ᵐ x ∂pipeMeasure Lz, X t x = realToComplex (fluctuation Lz μ t (u t) x))
    (hr : MemLp (componentRate compR_C X) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hz : MemLp (componentRate compZ_C X) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {i f : ℝ} {v d l a r q h : SlabVector} {G : SlabTensor}
    (ht : kineticSlabLaw Lz μ T u P (some Zdirection) i f v d l a r q h G) :
    inner ℝ r v ≤ timeL2 T (componentRate compR_C X) * timeL2 T (componentRate compZ_C X) := by
  obtain ⟨b,c,hb,_,hc,⟨_,_,_,hsp⟩,hobs⟩ := ht
  obtain ⟨_,_,_,_,_,hreg,hjoint,_⟩ := hs
  let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
  have hu : JointSmooth Tmax u := hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) open_sub_closed)
  have hw : ContDiffOn ℝ ∞ w (Tube Tmax) := (hu.sub (hu.mean Lz)).exp_weight μ
  obtain ⟨L₀,hW⟩ := lift_map Lz
  obtain ⟨R₀,hR⟩ := radial_map Lz
  obtain ⟨Z₀,hZ⟩ := axial_map Lz
  let F : ℝ → ℝ := fun t => ∫ x, inner ℝ (r (t,x)) (v (t,x)) ∂pipeMeasure Lz
  let N : ℝ → ℝ := fun t => componentRate compR_C X t * componentRate compZ_C X t
  have hN (t : ℝ) : 0 ≤ N t := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hslice : ∀ᵐ t : ℝ, t ∈ Ioo b c → F t ≤ N t := by
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space3)) hobs,hX] with t h₁ h₂ hm
    have ht' : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans_lt hm.1,hm.2.trans_le hc⟩
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht'.1,ht'.2.trans hT⟩
    let g : Space3 → Space3 := fun x => along Zdirection w (t,x)
    have hgc : ContinuousOn g closedPipe := (hsp t hm).1.continuousOn
    have hut : ContinuousOn (u t) closedPipe := hjoint.1.continuousOn.comp (f := fun x => (t,x)) (by fun_prop) (fun x hx => ⟨htm,hx⟩)
    have hwc : ContinuousOn (fun x => w (t,x)) closedPipe := (hut.sub (mean_continuous Lz hut)).const_smul (Real.exp (μ * t))
    have hwd : DifferentiableOn ℝ (fun x => w (t,x)) PipeOpen :=
      (hw.comp (f := fun x => (t,x)) (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨htm,hx⟩)).differentiableOn (by simp)
    have hwp (x : Space3) (_ : x ∈ PipeOpen) : w (t,shiftZ Lz x) = w (t,x) := by
      dsimp only [w,fluctuation,nonZeroAxialR]
      rw [(hreg t htm.1 htm.2).2.1]
      rfl
    have hd := vector_classical hL hwc hwd hgc (fun x hx => tube_axial hw (p := (t,x)) ⟨htm,hx⟩) hwp
    have hdX := weak_congr hd ((h₂ ht').mono fun x hx => hx.symm) (ae_of_all _ fun _ => rfl)
    let Y : PipeVelocity Lz := hd.2.1.toLp _
    have hY : ∀ᵐ x ∂pipeMeasure Lz, Y x = realToComplex (g x) := hd.2.1.coeFn_toLp
    have e₁ : componentRate compR_C X t = ‖R₀ Y‖ := by
      unfold componentRate
      rw [axial_value hL ((radial_component Lz).2 _ _ hdX) (ae_of_all _ fun _ => rfl),pipe_norm_ae (hR _ _ hY)]
    have e₂ : componentRate compZ_C X t = ‖Z₀ Y‖ := by
      unfold componentRate
      rw [axial_value hL ((axial_component Lz).2 _ _ hdX) (ae_of_all _ fun _ => rfl),pipe_norm_ae (hZ _ _ hY)]
    have e₃ : F t = ∫ x in PipeFund Lz, WfieldR g x * g x 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae h₁,ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hx'
      rw [ite_eq_left ⟨hm,hx'⟩] at hx
      have ho : Observed (some Zdirection) (t,x) w (g x) := observed_value (dir := some Zdirection) hw ⟨htm,hx'.1⟩
      have hv : v (t,x) = g x := HasDerivAt.unique hx.1 ho
      rw [hv,lift_axial ho hx.2.2.2.2.1,PiLp.inner_apply,Fin.sum_univ_three]
      simp [mkSpace3,WfieldR,mul_comm]
    change F t ≤ componentRate compR_C X t * componentRate compZ_C X t
    rw [e₃,slice_lift hW hZ hY,e₁,e₂]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (lift_le hW hR Y) (norm_nonneg _)))
  have h₀ : inner ℝ r v = ∫ t in Ioo b c, F t := by
    rw [L2.inner_def]
    refine restrict_slab (L2.integrable_inner (𝕜 := ℝ) r v) (hobs.mono fun p hp hn => ?_)
    rw [ite_eq_right hn] at hp
    rw [hp.1,inner_zero_right]
  have hNi : IntegrableOn N (Ioo 0 T) := hr.integrable_mul hz
  have hsub : Ioo b c ⊆ Ioo 0 T := Ioo_subset_Ioo hb hc
  have h₁ : ∫ t in Ioo b c, F t ≤ ∫ t in Ioo b c, N t := by
    by_cases hI : IntegrableOn F (Ioo b c)
    · apply integral_mono_ae hI (hNi.mono_set hsub)
      filter_upwards [ae_restrict_of_ae hslice,ae_restrict_mem measurableSet_Ioo] with t h₂ h₃ using h₂ h₃
    · rw [integral_undef hI]
      exact integral_nonneg hN
  have h₂ : ∫ t in Ioo b c, N t ≤ ∫ t in Ioo 0 T, N t :=
    setIntegral_mono_set hNi (ae_of_all _ hN) (ae_of_all _ hsub)
  have h₃ : ∫ t in Ioo 0 T, N t = inner ℝ (hz.toLp _) (hr.toLp _) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr.coeFn_toLp,hz.coeFn_toLp] with t h₄ h₅
    rw [h₄,h₅]
    rfl
  rw [h₀]
  refine (h₁.trans h₂).trans (h₃.le.trans ((real_inner_le_norm _ _).trans_eq ?_))
  rw [Lp.norm_toLp,Lp.norm_toLp,mul_comm]
  rfl

/-- The bound for the axial derivative with the data of the heat response. -/
theorem heat_axial_lift (hL : 0 < Lz) {ν Tmax C a₀ Vr V Prod Dz : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    {F : TimeL2 (PipeJet Lz)} (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T < Tmax) (hf : HeatResponse u Lz ν μ T C a₀ Vr V Prod Dz F)
    (hm : ∀ X : TimeL2 (PipeVelocity Lz), (∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → ∀ᵐ x ∂pipeMeasure Lz, X t x = realToComplex (fluctuation Lz μ t (u t) x)) →
      MemLp (componentRate compR_C X) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧ MemLp (componentRate compZ_C X) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (i f : ℝ) (v d l a r q h : SlabVector) (G : SlabTensor)
    (ht : kineticSlabLaw Lz μ T u P (some Zdirection) i f v d l a r q h G) : inner ℝ r v ≤ 1 * Dz ^ 2 := by
  obtain ⟨K,V₀,Y,X,H,U,Z,B,_,_,_,_,_,_,hX,_,_,_,_,_,_,_,hd⟩ := hf
  have hX' := hX.mono fun t ht => ht.1
  have hb := axial_lift hL hs hT hX' (hm X hX').1 (hm X hX').2 ht
  have h₁ : 0 ≤ timeL2 T (componentRate compR_C X) := ENNReal.toReal_nonneg
  have h₂ : 0 ≤ timeL2 T (componentRate compZ_C X) := ENNReal.toReal_nonneg
  have hd' : Dz = timeL2 T (componentRate compR_C X) + timeL2 T (componentRate compZ_C X) := hd
  rw [hd',one_mul]
  nlinarith only [hb,h₁,h₂,mul_nonneg h₁ h₂]

/-- The lift of the time derivative. -/
lemma lift_time {w : Field} {p : ℝ × Space3} {a r : Space3} (hw : Observed (some Tdirection) p w a)
    (hr : Observed (some Tdirection) p (fun y => mkSpace3 0 0 (WfieldR (fun x => w (y.1,x)) y.2)) r) :
    r = mkSpace3 0 0 (p.2 0 * a 0 + p.2 1 * a 1) := by
  have hw' : HasDerivAt (fun s : ℝ => w (p + s • Tdirection)) a 0 := hw
  have hc (c : Fin 3) : HasDerivAt (fun s : ℝ => w (p + s • Tdirection) c) (a c) 0 :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hw'
  have hm (q : ℝ) : mkSpace3 0 0 q = q • basis3 2 := by
    ext c
    fin_cases c <;> simp [mkSpace3,basis3]
  have h₁ := (((hc 0).const_mul (p.2 0)).add ((hc 1).const_mul (p.2 1))).smul_const (basis3 2)
  rw [hm]
  refine HasDerivAt.unique hr (h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  have e₀ : (p + s • Tdirection).2 0 = p.2 0 := by simp [Tdirection]
  have e₁ : (p + s • Tdirection).2 1 = p.2 1 := by simp [Tdirection]
  change mkSpace3 0 0 ((p + s • Tdirection).2 0 * w (p + s • Tdirection) 0 + (p + s • Tdirection).2 1 * w (p + s • Tdirection) 1) = _
  rw [hm,e₀,e₁]
  rfl

/-- The radial-axial norm of the time derivative bounds the work of its lift term. -/
theorem time_lift {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (i f : ℝ) (v d l a r q h : SlabVector) (G : SlabTensor)
    (ht : kineticSlabLaw Lz μ T u P (some Tdirection) i f v d l a r q h G) :
    inner ℝ r v ≤ (1 / 2 : ℝ) * slabRZNorm v ^ 2 := by
  obtain ⟨b, c, _, _, _, _, hobs⟩ := ht
  have hnorm : (∫ p : ℝ × Space3, ‖slabRZ v p‖ ^ 2) = slabRZNorm v ^ 2 := by
    rw [← slabRZ_norm_eq v, ← real_inner_self_eq_norm_sq (x := slabRZ v), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hrz_int : Integrable (fun p : ℝ × Space3 => ‖slabRZ v p‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (slabRZ v))).mp (Lp.memLp (slabRZ v))
  rw [L2.inner_def, ← hnorm, ← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) r v) (hrz_int.const_mul _)
  filter_upwards [hobs, slabRZ_ae v] with p hp hrz
  rw [hrz]
  have hsq : ‖selectRZ p.2 (v p)‖ ^ 2 = compR_R (fun _ => v p) p.2 ^ 2 + (v p 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖compR_R (fun _ => v p) p.2‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖v p 2‖ ^ 2 = _
    simp [Real.norm_eq_abs, sq_abs]
  split at hp
  · rename_i hpt
    have hr : r p = mkSpace3 0 0 (WfieldR (fun _ => v p) p.2) :=
      lift_time hp.1 hp.2.2.2.2.1
    have hinner : inner ℝ (r p) (v p) = WfieldR (fun _ => v p) p.2 * v p 2 := by
      rw [hr, PiLp.inner_apply, Fin.sum_univ_three]
      simp [mkSpace3, mul_comm]
    rw [hinner, hsq]
    by_cases hrad : rad3 p.2 = 0
    · have h0 : radSq3 p.2 = 0 := by
        have := congrArg (· ^ 2) hrad
        rwa [rad3, Real.sq_sqrt (by unfold radSq3; positivity), zero_pow two_ne_zero] at this
      have hx0 : p.2 0 = 0 := by
        have : p.2 0 ^ 2 = 0 := by unfold radSq3 at h0; nlinarith [sq_nonneg (p.2 0), sq_nonneg (p.2 1)]
        exact sq_eq_zero_iff.mp this
      have hx1 : p.2 1 = 0 := by
        have : p.2 1 ^ 2 = 0 := by unfold radSq3 at h0; nlinarith [sq_nonneg (p.2 0), sq_nonneg (p.2 1)]
        exact sq_eq_zero_iff.mp this
      simp only [WfieldR, hx0, hx1, zero_mul, add_zero]
      positivity
    · have hrad_pos : 0 < rad3 p.2 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hrad)
      have hrad_le : rad3 p.2 ≤ 1 := by
        rw [rad3]; exact Real.sqrt_le_one.mpr hpt.2.1.le
      have hW : WfieldR (fun _ => v p) p.2 = rad3 p.2 * compR_R (fun _ => v p) p.2 := by
        simp only [compR_R, ite_eq_right hrad]
        field_simp [hrad]
      have hWabs : |WfieldR (fun _ => v p) p.2| ≤ |compR_R (fun _ => v p) p.2| := by
        rw [hW, abs_mul, abs_of_pos hrad_pos]
        exact mul_le_of_le_one_left (abs_nonneg _) hrad_le
      have h1 : WfieldR (fun _ => v p) p.2 * v p 2 ≤ |compR_R (fun _ => v p) p.2| * |v p 2| := by
        calc WfieldR (fun _ => v p) p.2 * v p 2
            ≤ |WfieldR (fun _ => v p) p.2 * v p 2| := le_abs_self _
          _ = |WfieldR (fun _ => v p) p.2| * |v p 2| := abs_mul _ _
          _ ≤ |compR_R (fun _ => v p) p.2| * |v p 2| := mul_le_mul_of_nonneg_right hWabs (abs_nonneg _)
      nlinarith only [h1, sq_nonneg (|compR_R (fun _ => v p) p.2| - |v p 2|),
        sq_abs (compR_R (fun _ => v p) p.2), sq_abs (v p 2)]
  · rw [hp.1, inner_zero_right]
    positivity

end PipePoiseuille
