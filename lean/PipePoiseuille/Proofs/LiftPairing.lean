-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import all PipePoiseuille.Proofs.CylindricalMaps
public import PipePoiseuille.Proofs.CylindricalMaps
public import PipePoiseuille.Proofs.HeatTransfer
public import PipePoiseuille.Defs.Testing

/-!
# The lift term as a sum over the modes

Polarization of Parseval's identity writes the work of the lift term as a sum
over the frequencies. Multiplication by the radius does not increase the norm
of a coefficient, so the sum of the products of norms on (0,T) bounds it.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

/-- Parseval's identity for the inner product of two vectors. -/
lemma parseval_inner {ι E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : ι → E →L[ℂ] F) {c : ℝ} (h : ∀ x, HasSum (fun i => c * ‖A i x‖ ^ 2) (‖x‖ ^ 2)) (x y : E) :
    HasSum (fun i => (c : ℂ) * inner ℂ (A i x) (A i y)) (inner ℂ x y) := by
  have pol {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (u v : V) : inner ℂ u v =
      (((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ) +
        (((‖u - Complex.I • v‖ ^ 2 : ℝ) : ℂ) - ((‖u + Complex.I • v‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4 := by
    simp only [Complex.ofReal_pow]
    exact inner_eq_sum_norm_sq_div_four u v
  have k (z : E) : HasSum (fun i => ((c * ‖A i z‖ ^ 2 : ℝ) : ℂ)) ((‖z‖ ^ 2 : ℝ) : ℂ) := Complex.hasSum_ofReal.mpr (h z)
  have s := (((k (x + y)).sub (k (x - y))).add (((k (x - Complex.I • y)).sub (k (x + Complex.I • y))).mul_right Complex.I)).div_const 4
  convert s using 1
  · funext i
    rw [pol (A i x) (A i y)]
    simp only [map_add,map_sub,map_smul,Complex.ofReal_mul]
    ring
  · exact pol x y

variable {Lz μ T : ℝ}

/-- The product of the radius and the radial velocity as a bounded map. -/
theorem lift_map (Lz : ℝ) : ∃ P, RepresentsComponent Lz WfieldC P := by
  let c : (Space3 → Space3C) → Space3 → ℂ := fun u x => if rad3 x ≤ 1 then (rad3 x : ℂ) * compR_C u x else 0
  have hc : ∀ᵐ x ∂pipeMeasure Lz, ∀ u, c u x = WfieldC u x := by
    filter_upwards [rad_unit (Lz := Lz)] with x hx u
    unfold c
    rw [ite_eq_left hx.2.le,radial_moment_identity]
  obtain ⟨P,hP⟩ : ∃ P, RepresentsComponent Lz c P := by
    apply component_exists c
    · exact fun u => (cylindrical_mem (Lp.memLp u)).2.2.ae_eq (hc.mono fun x hx => (hx u).symm)
    · intro u v x h
      simp only [c,compR_C,WfieldC,h]
    · intro u v
      funext x
      by_cases h : rad3 x = 0 <;> by_cases h' : rad3 x ≤ 1 <;> simp [c,compR_C,WfieldC,h,h']
      ring
    · intro a u
      funext x
      by_cases h : rad3 x = 0 <;> by_cases h' : rad3 x ≤ 1 <;> simp [c,compR_C,WfieldC,h,h']
      ring
    · intro u x
      unfold c
      split_ifs with h
      · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ rad3 x from Real.sqrt_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (radial_le u x)
      · rw [norm_zero]
        exact norm_nonneg _
  refine ⟨P,fun u f h => ?_⟩
  filter_upwards [hP u f h,hc] with x h₁ h₂
  rw [h₁,h₂]

/-- The coefficient of the lift is the radius times the radial coefficient. -/
lemma lift_coefficient (hL : 0 < Lz) {L₀ R₀ : PipeVelocity Lz →L[ℂ] PipeScalar Lz} (hW : RepresentsComponent Lz WfieldC L₀)
    (hR : RepresentsComponent Lz compR_C R₀) {M : ℤ × ℤ → PipeScalar Lz →L[ℂ] RadialData} (hM : ComputesModes Lz M)
    (p : ℤ × ℤ) (X : PipeVelocity Lz) : ‖M p (L₀ X)‖ ≤ ‖M p (R₀ X)‖ := by
  rw [(mode_value hW hM (ae_of_all _ fun _ => rfl) p).2,(mode_value hR hM (ae_of_all _ fun _ => rfl) p).2]
  have hm := cylindrical_mem (Lp.memLp X)
  have h₁ := coeff_finite hL hm.2.2 p.1 p.2
  have h₂ := coeff_finite hL hm.1 p.1 p.2
  rw [rad_norm h₁.aestronglyMeasurable,rad_norm h₂.aestronglyMeasurable]
  apply ENNReal.toReal_mono h₂.ne
  apply eLpNorm_mono_ae h₁.aestronglyMeasurable
  filter_upwards [radial_unit] with r hr
  have he : fourierCoeffCyl Lz (WfieldC X) p.1 p.2 r = (r : ℂ) * fourierCoeffCyl Lz (compR_C X) p.1 p.2 r := by
    unfold fourierCoeffCyl
    simp_rw [radial_moment_identity,rad_cyl hr.1.le,mul_assoc,integral_const_mul]
    rw [mul_smul_comm]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le

/-- The work of the lift on one time slice. -/
lemma slice_lift {L₀ Z₀ : PipeVelocity Lz →L[ℂ] PipeScalar Lz} (hW : RepresentsComponent Lz WfieldC L₀) (hZ : RepresentsComponent Lz compZ_C Z₀)
    {g : Space3 → Space3} {Y : PipeVelocity Lz} (hY : ∀ᵐ x ∂pipeMeasure Lz, Y x = realToComplex (g x)) :
    ∫ x in PipeFund Lz, WfieldR g x * g x 2 = (inner ℂ (L₀ Y) (Z₀ Y)).re := by
  rw [L2.inner_def]
  refine Eq.trans ?_ (integral_re (L2.integrable_inner (𝕜 := ℂ) (L₀ Y) (Z₀ Y)))
  apply integral_congr_ae
  filter_upwards [hW Y _ hY,hZ Y _ hY] with x h₉ h₁₀
  rw [h₉,h₁₀]
  simp only [WfieldR,WfieldC,compZ_C,realToComplex,mkSpace3C,WithLp.equiv_symm_apply,PiLp.toLp_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_add,RCLike.inner_apply]
  simp [mul_comm]

/-- The work of the lift on a subinterval is an inner product of two complex signals. -/
lemma slab_work {X : TimeL2 (PipeVelocity Lz)} {u : RealFlow} {P : ℝ → Space3 → ℝ} {bounds : ℝ → ℝ → Prop}
    {L₀ Z₀ : PipeVelocity Lz →L[ℂ] PipeScalar Lz} (hW : RepresentsComponent Lz WfieldC L₀) (hZ : RepresentsComponent Lz compZ_C Z₀)
    (hX : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → ∀ᵐ x ∂pipeMeasure Lz, X t x = realToComplex (fluctuation Lz μ t (u t) x))
    {v d l a r q h : SlabVector} {G : SlabTensor} (hs : flowSlab Lz μ T u P none bounds v d l a r q h G) :
    ∃ S : TimeL2 (PipeVelocity Lz), (∀ᵐ t : ℝ, (t ∈ Ioo (0 : ℝ) T ∧ S t = X t) ∨ S t = 0) ∧
      inner ℝ r v = (inner ℂ (L₀.compLp S) (Z₀.compLp S)).re := by
  obtain ⟨b,c,hb,_,hcT,_,hp⟩ := hs
  have hm := (Lp.memLp X).indicator (measurableSet_Ioo (a := b) (b := c)).nullMeasurableSet
  let S : TimeL2 (PipeVelocity Lz) := hm.toLp _
  have hS : ∀ᵐ t : ℝ, S t = (Ioo b c).indicator (fun t => X t) t := hm.coeFn_toLp
  have hsub : Ioo b c ⊆ Ioo 0 T := Ioo_subset_Ioo hb hcT
  refine ⟨S,?_,?_⟩
  · filter_upwards [hS] with t ht
    by_cases hi : t ∈ Ioo b c
    · exact Or.inl ⟨hsub hi,by rw [ht,indicator_of_mem hi]⟩
    · exact Or.inr (by rw [ht,indicator_of_notMem hi])
  · have hi : Integrable (fun p : ℝ × Space3 => inner ℝ (r p) (v p)) ((volume : Measure ℝ).prod (volume : Measure Space3)) :=
      L2.integrable_inner (𝕜 := ℝ) r v
    have h₁ : inner ℝ r v = ∫ t : ℝ, ∫ x : Space3, inner ℝ (r (t,x)) (v (t,x)) := by
      rw [L2.inner_def]
      exact integral_prod _ hi
    have h₂ : (inner ℂ (L₀.compLp S) (Z₀.compLp S)).re = ∫ t : ℝ, (inner ℂ ((L₀.compLp S) t) ((Z₀.compLp S) t)).re := by
      rw [L2.inner_def]
      exact (integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)).symm
    rw [h₁,h₂]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space3)) hp,hS,hX,L₀.coeFn_compLp S,Z₀.coeFn_compLp S] with t h₃ h₄ h₅ h₆ h₇
    rw [h₆,h₇,h₄]
    by_cases ht : t ∈ Ioo b c
    · rw [indicator_of_mem ht,← slice_lift hW hZ (h₅ (hsub ht))]
      have e₁ : ∫ x : Space3, inner ℝ (r (t,x)) (v (t,x)) =
          ∫ x in PipeFund Lz, WfieldR (fluctuation Lz μ t (u t)) x * fluctuation Lz μ t (u t) x 2 := by
        rw [← integral_indicator (pipeFund_open Lz).measurableSet]
        apply integral_congr_ae
        filter_upwards [h₃] with x hx
        by_cases hx' : x ∈ PipeFund Lz
        · rw [ite_eq_left ⟨ht,hx'⟩] at hx
          have hv : fluctuation Lz μ t (u t) x = v (t,x) := hx.1
          have hr : mkSpace3 0 0 (WfieldR (fluctuation Lz μ t (u t)) x) = r (t,x) := hx.2.2.2.2.1
          rw [indicator_of_mem hx',← hv,← hr,PiLp.inner_apply,Fin.sum_univ_three]
          simp [mkSpace3,mul_comm]
        · rw [ite_eq_right fun h => hx' h.2] at hx
          rw [indicator_of_notMem hx',hx.1,inner_zero_right]
      exact e₁
    · rw [indicator_of_notMem ht,map_zero,inner_zero_left,Complex.zero_re]
      apply integral_eq_zero_of_ae
      filter_upwards [h₃] with x hx
      rw [ite_eq_right fun h => ht h.1] at hx
      rw [hx.1,inner_zero_right]
      rfl

/-- The modal bound for the work of the lift term, with Parseval's constant. -/
theorem lift_modal_work (hL : 0 < Lz) {X : TimeL2 (PipeVelocity Lz)} {u : RealFlow} {P : ℝ → Space3 → ℝ} {bounds : ℝ → ℝ → Prop}
    (hX : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → ∀ᵐ x ∂pipeMeasure Lz, X t x = realToComplex (fluctuation Lz μ t (u t) x))
    {v d l a r q h : SlabVector} {G : SlabTensor} (hs : flowSlab Lz μ T u P none bounds v d l a r q h G) :
    inner ℝ r v ≤ 2 * Real.pi * Lz * ∑' p : ℤ × ℤ, ∫ t in Ioo (0 : ℝ) T,
      radL2Norm (modeHatR Lz (X t) p.1 p.2) * radL2Norm (modeHatZ Lz (X t) p.1 p.2) := by
  obtain ⟨L₀,hW⟩ := lift_map Lz
  obtain ⟨R₀,hR⟩ := radial_map Lz
  obtain ⟨Z₀,hZ⟩ := axial_map Lz
  obtain ⟨M,hM⟩ := mode_maps hL
  obtain ⟨S,hS,he⟩ := slab_work hW hZ hX hs
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  let g (p : ℤ × ℤ) (t : ℝ) : ℝ := ‖(M p).compLp (R₀.compLp X) t‖ * ‖(M p).compLp (Z₀.compLp X) t‖
  let k (p : ℤ × ℤ) : ℝ := ∫ t in Ioo (0 : ℝ) T, g p t
  have hg (p : ℤ × ℤ) : Integrable (g p) := (Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm
  have hk (p : ℤ × ℤ) : k p = ∫ t in Ioo (0 : ℝ) T, radL2Norm (modeHatR Lz (X t) p.1 p.2) * radL2Norm (modeHatZ Lz (X t) p.1 p.2) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ((M p).coeFn_compLp (R₀.compLp X)),ae_restrict_of_ae ((M p).coeFn_compLp (Z₀.compLp X)),
      ae_restrict_of_ae (R₀.coeFn_compLp X),ae_restrict_of_ae (Z₀.coeFn_compLp X)] with t h₁ h₂ h₃ h₄
    change ‖(M p).compLp (R₀.compLp X) t‖ * ‖(M p).compLp (Z₀.compLp X) t‖ = _
    rw [h₁,h₂,h₃,h₄,(mode_value hR hM (ae_of_all _ fun _ => rfl) p).1,(mode_value hZ hM (ae_of_all _ fun _ => rfl) p).2]
    rfl
  have hsum : Summable k := by
    have b₁ := (signal_bessel hL hM (R₀.compLp X) le_rfl).1
    have b₂ := (signal_bessel hL hM (Z₀.compLp X) le_rfl).1
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun p => ?_) (b₁.add b₂)
    have h₁ := setIntegral_le_integral (s := Ioo (0 : ℝ) T) (hg p) (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h₂ := time_cauchy_schwarz ((M p).compLp (R₀.compLp X)) ((M p).compLp (Z₀.compLp X))
    refine (h₁.trans h₂).trans ?_
    nlinarith only [sq_nonneg (‖(M p).compLp (R₀.compLp X)‖ - ‖(M p).compLp (Z₀.compLp X)‖),
      sq_nonneg ‖(M p).compLp (R₀.compLp X)‖,sq_nonneg ‖(M p).compLp (Z₀.compLp X)‖]
  have hpar := parseval_inner (fun p => (M p).compLpL 2 volume) (signal_parseval hL hM) (L₀.compLp S) (Z₀.compLp S)
  have hterm (p : ℤ × ℤ) : ‖((2 * Real.pi * Lz : ℝ) : ℂ) * inner ℂ ((M p).compLp (L₀.compLp S)) ((M p).compLp (Z₀.compLp S))‖ ≤
      2 * Real.pi * Lz * k p := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hA.le]
    apply mul_le_mul_of_nonneg_left _ hA.le
    rw [L2.inner_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    unfold k
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℂ) _ _).norm ((hg p).indicator measurableSet_Ioo)
    filter_upwards [hS,(M p).coeFn_compLp (L₀.compLp S),(M p).coeFn_compLp (Z₀.compLp S),L₀.coeFn_compLp S,Z₀.coeFn_compLp S,
      (M p).coeFn_compLp (R₀.compLp X),(M p).coeFn_compLp (Z₀.compLp X),R₀.coeFn_compLp X,Z₀.coeFn_compLp X] with t h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [h₁,h₂,h₃,h₄]
    rcases h₀ with ⟨ht,h₀⟩ | h₀
    · rw [indicator_of_mem ht,h₀]
      change _ ≤ ‖(M p).compLp (R₀.compLp X) t‖ * ‖(M p).compLp (Z₀.compLp X) t‖
      rw [h₅,h₆,h₇,h₈]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (lift_coefficient hL hW hR hM p (X t)) (norm_nonneg _))
    · rw [h₀,map_zero,map_zero,inner_zero_left,norm_zero]
      exact indicator_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
  rw [he]
  refine (Complex.re_le_norm _).trans ((hpar.norm_le_of_bounded (hsum.hasSum.mul_left _) hterm).trans_eq ?_)
  congr 1
  exact tsum_congr hk

/-- Cutting to a subinterval gives at most the local norm. -/
lemma cut_norm {X S : TimeL2 (PipeVelocity Lz)} (hS : ∀ᵐ t : ℝ, (t ∈ Ioo (0 : ℝ) T ∧ S t = X t) ∨ S t = 0)
    {A B : PipeVelocity Lz →L[ℂ] PipeScalar Lz} (h : ∀ Y, ‖A Y‖ ≤ ‖B Y‖) : ‖A.compLp S‖ ≤ localNorm T (B.compLp X) := by
  have hm := (Lp.memLp (B.compLp X)).indicator (measurableSet_Ioo (a := (0 : ℝ)) (b := T)).nullMeasurableSet
  have hn : ‖hm.toLp _‖ = localNorm T (B.compLp X) := by
    rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
    unfold localNorm timeL2 timeLp
    rw [eLpNorm_norm _ ((Lp.aestronglyMeasurable (B.compLp X)).mono_measure Measure.restrict_le_self)]
  rw [← hn]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hS,hm.coeFn_toLp,A.coeFn_compLp S,B.coeFn_compLp X] with t h₀ h₁ h₂ h₃
  rw [h₂]
  rcases h₀ with ⟨ht,h₀⟩ | h₀
  · rw [h₁,indicator_of_mem ht,h₃,h₀]
    exact h _
  · rw [h₀,map_zero,norm_zero]
    exact norm_nonneg _

lemma lift_le {L₀ R₀ : PipeVelocity Lz →L[ℂ] PipeScalar Lz} (hW : RepresentsComponent Lz WfieldC L₀) (hR : RepresentsComponent Lz compR_C R₀)
    (Y : PipeVelocity Lz) : ‖L₀ Y‖ ≤ ‖R₀ Y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hW Y Y (ae_of_all _ fun _ => rfl),hR Y Y (ae_of_all _ fun _ => rfl),rad_unit (Lz := Lz)] with x h₁ h₂ h₃
  rw [h₁,h₂,radial_moment_identity,norm_mul,Complex.norm_real,Real.norm_of_nonneg h₃.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) h₃.2.le

/-- The direct bound for the work of the lift term in the H¹ argument. -/
theorem forced_lift {u : RealFlow} {P : ℝ → Space3 → ℝ} {ν a₀ Vrz V : ℝ} {F : TimeL2 (Lp Space3 2 (pipeMeasure Lz))}
    (hf : ForcedResponse u Lz ν μ T a₀ Vrz V F) (i f : ℝ) (v d l a r q h : SlabVector) (G : SlabTensor)
    (hs : kineticSlabLaw Lz μ T u P none i f v d l a r q h G) : inner ℝ r v ≤ 1 * Vrz ^ 2 := by
  obtain ⟨V₀,X,H,_,hX,_,hv,_⟩ := hf
  obtain ⟨L₀,hW⟩ := lift_map Lz
  obtain ⟨R₀,hR⟩ := radial_map Lz
  obtain ⟨Z₀,hZ⟩ := axial_map Lz
  obtain ⟨S,hS,he⟩ := slab_work hW hZ (hX.mono fun t ht => ht.1) hs
  have h₁ := cut_norm hS (lift_le hW hR)
  have h₂ := cut_norm hS (A := Z₀) (B := Z₀) fun _ => le_rfl
  rw [← component_local hR] at h₁
  rw [← component_local hZ] at h₂
  have h₃ : 0 ≤ timeL2 T (fun s => normL2Pipe Lz (compR_C (X s))) := ENNReal.toReal_nonneg
  have h₄ : 0 ≤ timeL2 T (fun s => normL2Pipe Lz (compZ_C (X s))) := ENNReal.toReal_nonneg
  rw [he,hv,one_mul]
  refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ((mul_le_mul h₁ h₂ (norm_nonneg _) h₃).trans ?_)
  nlinarith only [h₃,h₄,mul_nonneg h₃ h₄]

/-- The heat response contains the trajectory needed for the modal bound. -/
theorem heat_lift (hL : 0 < Lz) {u : RealFlow} {P : ℝ → Space3 → ℝ} {ν C a₀ Vr V Prod Dz : ℝ} {F : TimeL2 (PipeJet Lz)}
    (hf : HeatResponse u Lz ν μ T C a₀ Vr V Prod Dz F) (i f : ℝ) (v d l a r q h : SlabVector) (G : SlabTensor)
    (hs : kineticSlabLaw Lz μ T u P none i f v d l a r q h G) : inner ℝ r v ≤ 2 * Real.pi * Lz * Prod := by
  obtain ⟨K,V₀,Y,X,H,U,Z,B,_,_,_,_,_,_,hX,_,_,_,_,_,_,hp,_⟩ := hf
  rw [hp]
  exact lift_modal_work hL (hX.mono fun t ht => ht.1) hs

end PipePoiseuille
