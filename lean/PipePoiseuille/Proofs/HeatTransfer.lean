-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HeatSlices
public import PipePoiseuille.Proofs.HeatRemainder
public import PipePoiseuille.Proofs.ModeSignal
public import PipePoiseuille.Proofs.CylindricalMaps
public import PipePoiseuille.Proofs.StokesHeat
public import PipePoiseuille.Proofs.RestoreHeat
public import PipePoiseuille.Proofs.Theorem11Main

/-!
# Proof of the quantitative transfer in Proposition 4.1

The identities used here concern the heat evolution, the remainder with
zero initial value and the spatial projections. The spectral line is the
one in the resolvent theorem. Both occurrences of its temporal frequency
are independently quantified in the product estimate.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

def H2Resolvent (Lz ν μ Mr M P D : ℝ) : Prop :=
  ∀ (s : ℂ) (f u : Space3 → Space3C), -μ ≤ s.re → InH2Pipe Lz f →
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) → IsResolventSol Lz ν s f u →
    normL2Pipe Lz (compR_C u) ≤ Mr * normH2Pipe Lz f ∧ normL2Pipe Lz u ≤ M * normH2Pipe Lz f ∧
    normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) + normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ≤
      D * normH2Pipe Lz f ∧ CrossModeBound Lz ν μ P f u

section Pieces
variable {Lz ν μ T : ℝ}

/-- A cylindrical component does not increase the norm of a signal. -/
lemma component_signal {c : (Space3 → Space3C) → Space3 → ℂ} {P : PipeVelocity Lz →L[ℂ] PipeScalar Lz}
    (hP : RepresentsComponent Lz c P) (hc : ∀ u x, ‖c u x‖ ≤ ‖u x‖) :
    (∀ X, ‖P X‖ ≤ ‖X‖) ∧ ∀ S : TimeL2 (PipeVelocity Lz), ‖P.compLp S‖ ≤ ‖S‖ := by
  have h (X : PipeVelocity Lz) : ‖P X‖ ≤ ‖X‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hP X X (ae_of_all _ fun _ => rfl)] with x hx
    rw [hx]
    exact hc _ x
  refine ⟨h,fun S => Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [P.coeFn_compLp S] with t ht
  rw [ht]
  exact h _

lemma radial_le (u : Space3 → Space3C) (x : Space3) : ‖compR_C u x‖ ≤ ‖u x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans (cylindrical_sq u x))

lemma axial_le (u : Space3 → Space3C) (x : Space3) : ‖compZ_C u x‖ ≤ ‖u x‖ := PiLp.norm_apply_le (u x) 2

/-- The components commute with the axial derivative. -/
def AxialComponent (Lz : ℝ) (c : (Space3 → Space3C) → Space3 → ℂ) : Prop :=
  (∀ u x, ‖c u x‖ ≤ ‖u x‖) ∧ ∀ u g, HasWeakDerivPipe Lz 2 u g → HasWeakDerivPipe Lz 2 (c u) (c g)

lemma radial_component (Lz : ℝ) : AxialComponent Lz compR_C := ⟨radial_le,fun _ _ h => radial_axial h⟩
lemma axial_component (Lz : ℝ) : AxialComponent Lz compZ_C := ⟨axial_le,fun _ _ h => vecComp_weak h 2⟩

lemma axial_value (hL : 0 < Lz) {φ ψ g : Space3 → ℂ} (h : HasWeakDerivPipe Lz 2 φ g) (he : ∀ᵐ x ∂pipeMeasure Lz, φ x = ψ x) :
    normL2Pipe Lz (weakDerivPipe Lz 2 ψ) = normL2Pipe Lz g := by
  have hw := weak_congr h he (ae_of_all _ fun _ => rfl)
  exact norm_congr (weak_unique hL (weak_choice ⟨g,hw⟩) hw)

/-- The norm of the axial derivative of one component as a function of time. -/
def componentRate (c : (Space3 → Space3C) → Space3 → ℂ) (X : TimeL2 (PipeVelocity Lz)) (t : ℝ) : ℝ :=
  normL2Pipe Lz (weakDerivPipe Lz 2 (c (X t)))

/-- Restrict the sum of a measurable function and a signal norm to (0,T). -/
lemma time_split {E : Type} [NormedAddCommGroup E] {n a : ℝ → ℝ} {S : TimeL2 E} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → |n t| ≤ a t + ‖S t‖) (hb : eLpNorm a 2 volume ≤ ENNReal.ofReal A)
    (hn : AEStronglyMeasurable n (volume.restrict (Ioo (0 : ℝ) T))) :
    MemLp n 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧ timeL2 T n ≤ A + ‖S‖ := by
  have hS := Lp.aestronglyMeasurable S
  have h₁ : eLpNorm n 2 (volume.restrict (Ioo (0 : ℝ) T)) ≤ ENNReal.ofReal A + ‖S‖ₑ := by
    calc
      _ ≤ eLpNorm (fun t => a t + ‖S t‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
        apply eLpNorm_mono_ae hn
        filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae h] with t ht hh
        exact (hh ht).trans (le_abs_self _)
      _ ≤ eLpNorm (fun t => a t + ‖S t‖) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm a 2 volume + eLpNorm (fun t => ‖S t‖) 2 volume := eLpNorm_add_le (f := a) (g := fun t => ‖S t‖) (by norm_num)
      _ ≤ _ := by
        rw [eLpNorm_norm _ hS,Lp.enorm_def]
        exact add_le_add hb le_rfl
  have hf := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top (r := A),enorm_ne_top (x := S)⟩
  refine ⟨memLp_iff.mpr (h₁.trans_lt (lt_top_iff_ne_top.mpr hf)),?_⟩
  have h₂ := ENNReal.toReal_mono hf h₁
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top enorm_ne_top,ENNReal.toReal_ofReal hA,toReal_enorm] at h₂

/-- Bound the axial derivative of one component on (0,T). -/
lemma axial_time (hL : 0 < Lz) {c : (Space3 → Space3C) → Space3 → ℂ} (hc : AxialComponent Lz c) {P : PipeVelocity Lz →L[ℂ] PipeScalar Lz}
    (hP : RepresentsComponent Lz c P) {W X : TimeL2 (PipeVelocity Lz)} {Z : TimeL2 (H2Data Lz)} {G : TimeL2 (H2Data Lz)} {N : ℝ} (hN : 0 ≤ N)
    (hW : ∀ᵐ t : ℝ, ∃ g, HasWeakDerivPipe Lz 2 (W t) g)
    (hX : ∀ᵐ t : ℝ, HasWeakDerivPipe Lz 2 (X t - W t : PipeVelocity Lz) (Z t none))
    (hf : ∀ᵐ ξ : ℝ, ∃ v, InH1Pipe Lz v ∧ (∀ᵐ x ∂pipeMeasure Lz, (𝓕 W) ξ x = v x) ∧
      normL2Pipe Lz (weakDerivPipe Lz 2 (c v)) ≤ N * ‖(𝓕 G) ξ‖) :
    MemLp (componentRate c X) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧ timeL2 T (componentRate c X) ≤ N * ‖G‖ + ‖Z‖ := by
  have hs : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, c (W t) x = (P.compLp W) t x := by
    filter_upwards [P.coeFn_compLp W] with t ht
    rw [ht]
    exact (hP (W t) (W t) (ae_of_all _ fun _ => rfl)).mono fun x hx => hx.symm
  have hb := axial_transfer hL (S := P.compLp W) (G := G) hN
    (by
      filter_upwards [hW,hs] with t ht he
      obtain ⟨g,hg⟩ := ht
      exact ⟨_,weak_congr (hc.2 _ _ hg) he (ae_of_all _ fun _ => rfl)⟩)
    (by
      filter_upwards [hf,fourier_map_signal P W] with ξ hξ he
      obtain ⟨v,hv,hw,hn⟩ := hξ
      have hd := hc.2 _ _ (hv.weak 2)
      have ha : ∀ᵐ x ∂pipeMeasure Lz, c v x = (𝓕 (P.compLp W)) ξ x := by
        rw [he]
        exact (hP _ _ hw).mono fun x hx => hx.symm
      refine ⟨⟨_,weak_congr hd ha (ae_of_all _ fun _ => rfl)⟩,?_⟩
      unfold axialNorm
      rwa [axial_value hL hd ha,← axial_value hL hd (ae_of_all _ fun _ => rfl)])
  have hsum : ∀ᵐ t : ℝ, ∀ g, HasWeakDerivPipe Lz 2 (W t) g → HasWeakDerivPipe Lz 2 (X t) (g + (Z t none : Space3 → Space3C)) := by
    filter_upwards [hX] with t hx g hg
    refine weak_congr (hg.add hx) ?_ (ae_of_all _ fun _ => rfl)
    filter_upwards [Lp.coeFn_sub (X t) (W t)] with x h₁
    rw [Pi.add_apply,h₁,Pi.sub_apply,add_sub_cancel]
  have hmeas : AEStronglyMeasurable (componentRate c X) volume := by
    obtain ⟨M,hM⟩ := mode_maps hL
    have hsX : ∀ᵐ t : ℝ, ∃ g, HasWeakDerivPipe Lz 2 (P.compLp X t) g ∧ normL2Pipe Lz g = componentRate c X t := by
      filter_upwards [hW,hsum,P.coeFn_compLp X] with t ht hx he
      obtain ⟨g,hg⟩ := ht
      have hd := hc.2 _ _ (hx g hg)
      refine ⟨_,weak_congr hd ?_ (ae_of_all _ fun _ => rfl),(axial_value hL hd (ae_of_all _ fun _ => rfl)).symm⟩
      rw [he]
      exact (hP (X t) (X t) (ae_of_all _ fun _ => rfl)).mono fun x hx => hx.symm
    refine (axial_energy hL hM (P.compLp X) (hsX.mono fun t ht => ⟨_,ht.choose_spec.1⟩)).1.congr ?_
    filter_upwards [hsX] with t ht
    obtain ⟨g,h₁,h₂⟩ := ht
    rw [← h₂]
    exact axial_value hL h₁ (ae_of_all _ fun _ => rfl)
  refine time_split (by positivity) ?_ hb hmeas.restrict
  filter_upwards [hW,hs,hsum] with t ht he hx _
  obtain ⟨g,hg⟩ := ht
  have hd := hc.2 _ _ (hx g hg)
  let D : PipeVelocity Lz := hg.2.1.toLp g
  have hD : ∀ᵐ x ∂pipeMeasure Lz, (D + Z t none) x = (g + (Z t none : Space3 → Space3C)) x := by
    filter_upwards [Lp.coeFn_add D (Z t none),hg.2.1.coeFn_toLp] with x h₁ h₂
    rw [h₁,Pi.add_apply,Pi.add_apply,h₂]
  have h₁ : componentRate c X t = ‖P (D + Z t none)‖ := by
    unfold componentRate
    rw [axial_value hL hd (ae_of_all _ fun _ => rfl),pipe_norm_ae (hP _ _ hD)]
  have h₂ : axialNorm Lz (P.compLp W) t = ‖P D‖ := by
    unfold axialNorm
    rw [axial_value hL (hc.2 _ _ hg) he,pipe_norm_ae (hP _ _ hg.2.1.coeFn_toLp)]
  rw [h₁,h₂,abs_of_nonneg (norm_nonneg _),map_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (((component_signal hP hc.1).1 _).trans (PiLp.norm_apply_le (Z t) none)))

/-- The coefficient norms of one component of a signal. -/
lemma mode_value {c : (Space3 → Space3C) → Space3 → ℂ} {P : PipeVelocity Lz →L[ℂ] PipeScalar Lz} (hP : RepresentsComponent Lz c P)
    {M : ℤ × ℤ → PipeScalar Lz →L[ℂ] RadialData} (hM : ComputesModes Lz M) {X : PipeVelocity Lz} {f : Space3 → Space3C}
    (hX : ∀ᵐ x ∂pipeMeasure Lz, X x = f x) (p : ℤ × ℤ) :
    ‖M p (P X)‖ = radL2Norm (reflectNoSlip (fourierCoeffCyl Lz (c f) p.1 p.2)) ∧
      ‖M p (P X)‖ = radL2Norm (fourierCoeffCyl Lz (c f) p.1 p.2) := by
  rw [hat_norm]
  exact ⟨hM p _ _ (hP _ _ hX),hM p _ _ (hP _ _ hX)⟩

end Pieces

private lemma linear_heat_absorb {K C m x : ℝ} (hK : 1 ≤ K) (hc : 32 * K ^ 6 ≤ C)
    (hm : 1 ≤ m) (hx : 0 ≤ x) :
    2 * (m * (4 * K ^ 3 * x) + K ^ 2 * x) ≤ C * m * x := by
  have hm0 := zero_le_one.trans hm
  have hK0 := zero_le_one.trans hK
  calc
    _ ≤ 2 * (m * (4 * K ^ 6 * x) + m * (K ^ 6 * x)) := by
      have h₂ : K ^ 2 * x ≤ m * (K ^ 6 * x) :=
        (show K ^ 2 * x ≤ K ^ 6 * x by gcongr; norm_num).trans (le_mul_of_one_le_left (by positivity) hm)
      gcongr
      norm_num
    _ = 10 * K ^ 6 * m * x := by ring
    _ ≤ C * m * x := by
      have h₀ : 10 * K ^ 6 ≤ C := (by gcongr; norm_num : 10 * K ^ 6 ≤ 32 * K ^ 6).trans hc
      gcongr

private lemma product_heat_absorb {K C P x d : ℝ} (hK : 1 ≤ K) (hc : 32 * K ^ 6 ≤ C)
    (hP : 1 ≤ P) (hx : 0 ≤ x) (hdK : d ≤ K) :
    P * (4 * K ^ 3 * x) ^ 2 +
      d * (2 * (P * (4 * K ^ 3 * x)) * (K ^ 2 * x) + (K ^ 2 * x) ^ 2) ≤ C * P * x ^ 2 := by
  have hp := zero_le_one.trans hP
  have hk := zero_le_one.trans hK
  have h₀ : (K ^ 2 * x) ^ 2 ≤ P * (K ^ 3 * x) * (K ^ 2 * x) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((show K ^ 2 * x ≤ K ^ 3 * x by gcongr; norm_num).trans
      (le_mul_of_one_le_left (by positivity) hP)) (by positivity)
  calc
    _ ≤ P * (4 * K ^ 3 * x) ^ 2 +
        K * (2 * (P * (4 * K ^ 3 * x)) * (K ^ 2 * x) + P * (K ^ 3 * x) * (K ^ 2 * x)) :=
      add_le_add le_rfl (mul_le_mul hdK (add_le_add le_rfl h₀) (by positivity) hk)
    _ = 25 * K ^ 6 * P * x ^ 2 := by ring
    _ ≤ C * P * x ^ 2 := by
      have h₁ : 25 * K ^ 6 ≤ C := (by gcongr; norm_num : 25 * K ^ 6 ≤ 32 * K ^ 6).trans hc
      gcongr

theorem transfer_H2 {u : RealFlow} {T : ℝ} {Lz ν μ Mr M P N a h Vr V Prod Dz C : ℝ} {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : μ ≤ 1 / 2) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hk : ∀ v, IsResolventSol Lz ν ((-μ : ℝ) : ℂ) 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    (hMr : 1 ≤ Mr) (hM : 1 ≤ M) (hP : 1 ≤ P) (hN : 1 ≤ N) (hm : M ≤ P)
    {F : TimeL2 (PipeJet Lz)} (hF : h = ‖F‖)
    (hw : ∀ᵐ t : ℝ, ∀ y : H2Data Lz, (∀ i, ∀ᵐ x ∂pipeMeasure Lz, y i x = -realToComplex (F t i x)) → JetData Lz y)
    (hf : HeatResponse u Lz ν μ T C a Vr V Prod Dz F) (hres : H2Resolvent Lz ν μ Mr M P N) :
    Vr ≤ C * Mr * (a + h) ∧ V ≤ C * M * (a + h) ∧
    Prod ≤ C * P * (a + h) ^ 2 ∧ Dz ≤ C * N * (a + h) ∧
    ∀ X' : TimeL2 (PipeVelocity Lz), (∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → ∀ᵐ x ∂pipeMeasure Lz, X' t x = realToComplex (fluctuation Lz μ t (u t) x)) →
      MemLp (componentRate compR_C X') 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧ MemLp (componentRate compZ_C X') 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  obtain ⟨K,V₀,Y,X,H,U,Z,B,hK,hdK,hc,horb,h₀,hforced,hphys,hjets,hU,hZ,hB,hvr,hv,hprod,hdz⟩ := hf
  let U₀ : TimeL2 (PipeVelocity Lz) := (firstEntry Lz).compLp U
  let W : TimeL2 (PipeVelocity Lz) := X - U₀
  let G : TimeL2 (H2Data Lz) := H + U - B
  have hXW : X = W + U₀ := (sub_add_cancel X U₀).symm
  have hU₀ : ‖U₀‖ ≤ ‖U‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(firstEntry Lz).coeFn_compLp U] with t ht
    rw [ht]
    exact PiLp.norm_apply_le _ _
  have hfreq : ∀ᵐ ξ : ℝ, ∃ (f v : Space3 → Space3C), InH2Pipe Lz f ∧ (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) ∧
      IsResolventSol Lz ν (verticalLine μ ξ) f v ∧ ‖(𝓕 G) ξ‖ = normH2Pipe Lz f ∧ (∀ p : ℤ × ℤ, modeNormH2 Lz ((𝓕 G) ξ none) p.1 p.2 = modeNormH2 Lz f p.1 p.2) ∧
      ∀ᵐ x ∂pipeMeasure Lz, (𝓕 W) ξ x = v x := by
    filter_upwards [remainder_transform HL hν hk horb h₀ hforced (by filter_upwards [hw,hjets] with t h₁ h₂ using h₁ _ h₂)] with ξ hξ
    obtain ⟨hj,v,h₁,h₂,h₃⟩ := hξ
    exact ⟨_,v,hj.regular hL,h₁,h₂,hj.norm hL,fun _ => rfl,h₃⟩
  obtain ⟨R₀,hR₀⟩ := radial_map Lz
  obtain ⟨Z₀,hZ₀⟩ := axial_map Lz
  obtain ⟨Q,hQ⟩ := mode_maps hL
  have line (ξ : ℝ) : -μ ≤ (verticalLine μ ξ).re := by simp [verticalLine]
  have hR : ‖R₀.compLp W‖ ≤ Mr * ‖G‖ := by
    apply time_plancherel_bound
    filter_upwards [hfreq,fourier_map_signal R₀ W] with ξ hξ h₁
    obtain ⟨f,v,hf₂,hax,hs,hg,_,hw⟩ := hξ
    rw [h₁,pipe_norm_ae (hR₀ _ _ hw),hg]
    exact (hres _ f v (line ξ) hf₂ hax hs).1
  have hW : ‖W‖ ≤ M * ‖G‖ := by
    apply time_plancherel_bound
    filter_upwards [hfreq] with ξ hξ
    obtain ⟨f,v,hf₂,hax,hs,hg,_,hw⟩ := hξ
    rw [pipe_norm_ae hw,hg]
    exact (hres _ f v (line ξ) hf₂ hax hs).2.1
  have hN₀ := zero_le_one.trans hN
  have hWt : ∀ᵐ t : ℝ, ∃ g, HasWeakDerivPipe Lz 2 (W t) g := by
    filter_upwards [remainder_equation HL hν horb hforced,Lp.coeFn_sub X U₀,(firstEntry Lz).coeFn_compLp U] with t h₁ h₂ h₃
    have he : W t = X t - U t none := by
      change (X - U₀) t = _
      rw [h₂,Pi.sub_apply]
      exact congrArg (X t - ·) h₃
    rw [he]
    rcases le_or_gt t 0 with hp | hp
    · rw [(h₁.1 hp).1]
      exact ⟨_,(jetSpace Lz).zero_mem.1 2⟩
    · obtain ⟨h₄,f,_,_,h₅⟩ := h₁.2 hp
      rw [h₄]
      exact ⟨_,h₅.1.1.1.weak 2⟩
  have hXt : ∀ᵐ t : ℝ, HasWeakDerivPipe Lz 2 (X t - W t : PipeVelocity Lz) (Z t none) := by
    filter_upwards [horb.2.2.2,Lp.coeFn_sub X U₀,(firstEntry Lz).coeFn_compLp U] with t h₁ h₂ h₃
    have e₁ : X t - W t = U t none := by
      have e₂ : W t = X t - U t none := by
        change (X - U₀) t = _
        rw [h₂,Pi.sub_apply]
        exact congrArg (X t - ·) h₃
      rw [e₂,sub_sub_cancel]
    rw [e₁]
    rcases le_or_gt t 0 with hp | hp
    · rw [ite_eq_right (not_lt.mpr hp)] at h₁
      rw [h₁.1,h₁.2.1]
      exact (jetSpace Lz).zero_mem.1 2
    rw [ite_eq_left hp] at h₁
    obtain ⟨_,_,_,_,hj⟩ := h₁
    have he : U t none = V₀ t := Lp.ext ((hj none).mono fun x hx => hx.1)
    rw [he]
    exact weak_congr ((horb.2.2.1 t hp).2.1.1.1.weak 2) (ae_of_all _ fun _ => rfl) ((hj none).mono fun x hx => hx.2.1.symm)
  obtain ⟨hmR,hD⟩ : MemLp (componentRate compR_C X) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧ timeL2 T (componentRate compR_C X) ≤ N * ‖G‖ + ‖Z‖ := by
    refine axial_time hL (radial_component Lz) hR₀ hN₀ hWt hXt ?_
    filter_upwards [hfreq] with ξ hξ
    obtain ⟨f,v,hf₂,hax,hs,hg,_,hw⟩ := hξ
    refine ⟨v,hs.1.1.1,hw,?_⟩
    rw [hg]
    exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hres _ f v (line ξ) hf₂ hax hs).2.2.1
  obtain ⟨hmZ,hE⟩ : MemLp (componentRate compZ_C X) 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧ timeL2 T (componentRate compZ_C X) ≤ N * ‖G‖ + ‖Z‖ := by
    refine axial_time hL (axial_component Lz) hZ₀ hN₀ hWt hXt ?_
    filter_upwards [hfreq] with ξ hξ
    obtain ⟨f,v,hf₂,hax,hs,hg,_,hw⟩ := hξ
    refine ⟨v,hs.1.1.1,hw,?_⟩
    rw [hg]
    exact (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hres _ f v (line ξ) hf₂ hax hs).2.2.1
  have hp₀ := zero_le_one.trans hP
  obtain ⟨hsum,hpr⟩ := weighted_bilinear (fun p => (Q p).compLp (R₀.compLp W)) (fun p => (Q p).compLp (Z₀.compLp W)) G
    (fun p ξ => modeNormH2 Lz ((𝓕 G) ξ none) p.1 p.2) (C := 2 * Real.pi * Lz * P) (A := (2 * Real.pi * Lz)⁻¹) (by positivity) (by positivity)
    (fun _ _ => Real.sqrt_nonneg _)
    (by
      filter_upwards [hfreq] with ξ hξ s
      obtain ⟨f,v,hf₂,_,_,hg,hmode,_⟩ := hξ
      have hA : 0 < 2 * Real.pi * Lz := by positivity
      have hs := (mode_h2_sum hL hf₂).summable.sum_le_tsum s (fun _ _ => by positivity)
      rw [(mode_h2_sum hL hf₂).tsum_eq,← Finset.mul_sum] at hs
      simp_rw [hmode]
      rwa [hg,← div_eq_inv_mul,le_div_iff₀ hA,mul_comm])
    (fun p => by
      have hr₁ := fourier_map_signal (Q p) (R₀.compLp W)
      have hr₂ := fourier_map_signal R₀ W
      have hz₁ := fourier_map_signal (Q p) (Z₀.compLp W)
      have hz₂ := fourier_map_signal Z₀ W
      filter_upwards [hfreq,hr₁,hr₂] with ξ hξ h₁ h₂
      filter_upwards [hfreq,hz₁,hz₂] with η hη h₃ h₄
      obtain ⟨f,v,hf₂,hax,hs,_,hmode,hw⟩ := hξ
      obtain ⟨f',v',hf₂',hax',hs',_,hmode',hw'⟩ := hη
      rw [h₁,h₂,h₃,h₄,(mode_value hR₀ hQ hw p).1,(mode_value hZ₀ hQ hw' p).2,hmode,hmode']
      exact (hres _ f v (line ξ) hf₂ hax hs).2.2.2 _ f' v' (line η) hf₂' hax' hs' p.1 p.2)
  have hpr' : modalProduct (fun p => (Q p).compLp (R₀.compLp W)) (fun p => (Q p).compLp (Z₀.compLp W)) ≤ P * ‖G‖ ^ 2 := by
    refine hpr.trans_eq ?_
    field_simp
  have cR := component_signal hR₀ radial_le
  have cZ := component_signal hZ₀ axial_le
  have hF' : ‖H‖ ≤ h := (heat_force hjets).trans_eq hF.symm
  have hs := stokes_heat_integral U hν hμ hK ha hU
  have ht := stokes_heat_integral Z hν hμ hK ha hZ
  have hsrc := heat_source G H U B Z hK ha hh ht hF' hs hB rfl
  have hx := add_nonneg ha hh
  have hk := zero_le_one.trans hK
  have hS := hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) (sq_nonneg _))
  have hT := ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) (sq_nonneg _))
  have hR' := hR.trans (mul_le_mul_of_nonneg_left hsrc (zero_le_one.trans hMr))
  have hW' := hW.trans (mul_le_mul_of_nonneg_left hsrc (zero_le_one.trans hM))
  have hD' := hD.trans (add_le_add (mul_le_mul_of_nonneg_left hsrc hN₀) hT)
  have hE' := hE.trans (add_le_add (mul_le_mul_of_nonneg_left hsrc hN₀) hT)
  have split (A : PipeVelocity Lz →L[ℂ] PipeScalar Lz) : A.compLp X = A.compLp W + A.compLp U₀ := by
    rw [hXW]
    exact map_add (A.compLpL 2 volume) W U₀
  refine ⟨?_,?_,?_,?_,fun X' hX' => ?_⟩
  · apply le_trans _ (linear_heat_absorb hK hc hMr hx)
    have h₂ := (hvr.trans (component_local hR₀ X)).le.trans (localNorm_le T _)
    rw [split] at h₂
    linarith only [h₂,norm_add_le (R₀.compLp W) (R₀.compLp U₀),hR',cR.2 U₀,hU₀,hS,norm_nonneg (R₀.compLp W),norm_nonneg U]
  · apply le_trans _ (linear_heat_absorb hK hc hM hx)
    have h₂ := hv.le.trans (localNorm_le T _)
    rw [hXW] at h₂
    linarith only [h₂,norm_add_le W U₀,hW',hU₀,hS,norm_nonneg W,norm_nonneg U]
  · have hrest := restore_product (fun p => (Q p).compLp (R₀.compLp W)) (fun p => (Q p).compLp (Z₀.compLp W))
      (fun p => (Q p).compLp (R₀.compLp U₀)) (fun p => (Q p).compLp (Z₀.compLp U₀)) hL (norm_nonneg W) (norm_nonneg U)
      (signal_bessel hL hQ _ (cR.2 W)) (signal_bessel hL hQ _ (cZ.2 W)) (signal_bessel hL hQ _ ((cR.2 U₀).trans hU₀))
      (signal_bessel hL hQ _ ((cZ.2 U₀).trans hU₀)) hsum hpr'
    have hwhole : Prod ≤ P * ‖G‖ ^ 2 + (2 * Real.pi * Lz)⁻¹ * (2 * ‖W‖ * ‖U‖ + ‖U‖ ^ 2) := by
      rw [hprod]
      refine Real.tsum_le_of_sum_le (fun p => integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun s => ?_
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hrest s)
      have e₁ : (Q p).compLp (R₀.compLp W) + (Q p).compLp (R₀.compLp U₀) = (Q p).compLp (R₀.compLp X) := by
        rw [split]
        exact (map_add ((Q p).compLpL 2 volume) _ _).symm
      have e₂ : (Q p).compLp (Z₀.compLp W) + (Q p).compLp (Z₀.compLp U₀) = (Q p).compLp (Z₀.compLp X) := by
        rw [split]
        exact (map_add ((Q p).compLpL 2 volume) _ _).symm
      rw [e₁,e₂]
      have hi : Integrable (fun t : ℝ => ‖((Q p).compLp (R₀.compLp X)) t‖ * ‖((Q p).compLp (Z₀.compLp X)) t‖) :=
        (Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm
      refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := Ioo (0 : ℝ) T) hi (ae_of_all _ fun _ => by positivity))
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae ((Q p).coeFn_compLp (R₀.compLp X)),ae_restrict_of_ae ((Q p).coeFn_compLp (Z₀.compLp X)),
        ae_restrict_of_ae (R₀.coeFn_compLp X),ae_restrict_of_ae (Z₀.coeFn_compLp X)] with t h₁ h₂ h₃ h₄
      rw [h₁,h₂,h₃,h₄,(mode_value hR₀ hQ (ae_of_all _ fun _ => rfl) p).1,(mode_value hZ₀ hQ (ae_of_all _ fun _ => rfl) p).2]
      rfl
    refine hwhole.trans (le_trans ?_ (product_heat_absorb hK hc hP hx hdK))
    have hwP := hW'.trans (mul_le_mul_of_nonneg_right hm (by positivity))
    gcongr
  · apply le_trans _ (linear_heat_absorb hK hc hN hx)
    have hdz' : Dz = timeL2 T (componentRate compR_C X) + timeL2 T (componentRate compZ_C X) := hdz
    linarith only [hdz'.le,hD',hE']
  · have he : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), X t = X' t := by
      filter_upwards [ae_restrict_of_ae hphys,ae_restrict_of_ae hX',ae_restrict_mem measurableSet_Ioo] with t h₁ h₂ h₃
      apply Lp.ext
      filter_upwards [h₁.1 h₃,h₂ h₃] with x h₄ h₅ using h₄.trans h₅.symm
    exact ⟨hmR.ae_eq (he.mono fun t ht => by unfold componentRate; rw [ht]),hmZ.ae_eq (he.mono fun t ht => by unfold componentRate; rw [ht])⟩

end PipePoiseuille
