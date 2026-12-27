-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeProject

/-!
# One frequency of a resolvent solution solves the projected equation
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz ν : ℝ} {s : ℂ} {φ ψ P : Space3 → ℂ} {f g u v w : Space3 → Space3C}

lemma lap_mem (hu : InH2Pipe Lz u) : MemLp (weakLapPipe Lz u) 2 (pipeMeasure Lz) :=
  memLp_finsetSum _ fun i _ => ((hu.2 i).weak i).2.1

lemma gradient_mem (hP : InH1Pipe Lz P) : MemLp (weakGradPipeC Lz P) 2 (pipeMeasure Lz) :=
  join_mem fun i => (hP.weak i).2.1

theorem vecAvg_lap (hL : 0 < Lz) (hu : InH2Pipe Lz u) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz (vecAvg Lz n k u) x = vecAvg Lz n k (weakLapPipe Lz u) x := by
  filter_upwards [ae_all_iff.mpr fun i => vecAvg_deriv₂ hL hu n k i i,trace_avg (hessComp_mem hu) n k] with x h₁ h₂
  ext c
  have hs : weakLapPipe Lz (vecAvg Lz n k u) x c = ∑ i, hessFrame.avg Lz n k (hessComp Lz u) (i,(i,c)) x := by
    unfold weakLapPipe
    simp only [h₁]
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    rfl
  rw [hs,h₂ c]
  change Frame.vector.avg Lz n k _ c x = Frame.vector.avg Lz n k (vecComp (weakLapPipe Lz u)) c x
  have he : (fun (γ : Fin 3) y => ∑ i, hessComp Lz u (i,(i,γ)) y) = vecComp (weakLapPipe Lz u) := by
    funext γ y
    simp only [vecComp,weakLapPipe,hessComp]
    rw [WithLp.ofLp_sum,Finset.sum_apply]
  rw [he]

theorem pressure_mode (hL : 0 < Lz) (hP : InH1Pipe Lz P) (n k : ℤ) : InH1Pipe Lz (modeAvg Lz P n k) ∧
    ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz (modeAvg Lz P n k) x = vecAvg Lz n k (weakGradPipeC Lz P) x := by
  have hw := fun i => mode_weak hL hP.weak n k i
  have h₁ : InH1Pipe Lz (modeAvg Lz P n k) := ⟨(hw 0).1,fun i => ⟨_,hw i⟩⟩
  refine ⟨h₁,?_⟩
  filter_upwards [ae_all_iff.mpr fun i => weak_unique hL (h₁.weak i) (hw i)] with x hx
  ext c
  exact hx c

lemma join_apply (T : Fin 3 → Space3 → ℂ) (x : Space3) (c : Fin 3) : joinComp T x c = T c x := rfl

lemma vecAvg_dz (hL : 0 < Lz) (hu : HasWeakDerivPipe Lz 2 u g) (n k : ℤ) :
    HasWeakDerivPipe Lz 2 (vecAvg Lz n k u) (fun x => (Complex.I * (axialWave Lz k : ℂ)) • vecAvg Lz n k u x) ∧
    ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k g x = (Complex.I * (axialWave Lz k : ℂ)) • vecAvg Lz n k u x := by
  have hc (α : Fin 3) : HasWeakDerivPipe Lz 2 (Frame.vector.comp (vecComp u) α) (Frame.vector.comp (vecComp g) α) :=
    Frame.weak_sum (fun γ => vecComp_weak hu γ) (Frame.vector.C α)
  constructor
  · have h := join_weak fun c => Frame.weak_sum
      (fun α => axial_weak_mode hL (hc α).1 (n + spin α) k) (fun α => star (circ α c))
    have he : (fun x => (Complex.I * (axialWave Lz k : ℂ)) • vecAvg Lz n k u x) = joinComp fun c x =>
        ∑ α, star (circ α c) * (Complex.I * (axialWave Lz k : ℂ) *
          modeAvg Lz (Frame.vector.comp (vecComp u) α) (n + spin α) k x) := by
      funext x
      ext c
      rw [join_apply,PiLp.smul_apply,smul_eq_mul,vecAvg_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [he]
    exact h
  · filter_upwards [ae_all_iff.mpr fun α => axial_mode_eq hL (hc α) (n + spin α) k] with x hx
    ext c
    rw [PiLp.smul_apply,vecAvg_apply,vecAvg_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [hx α]; ring

lemma join_smooth {T : Fin 3 → Space3 → ℂ} (h : ∀ i, ContDiff ℝ ∞ (T i)) : ContDiff ℝ ∞ (joinComp T) := by
  rw [show joinComp T = fun x => ∑ i, T i x • unitC i from funext (join_sum T)]
  exact ContDiff.sum fun i _ => (h i).smul contDiff_const

lemma frame_smooth (hf : ContDiff ℝ ∞ f) (α : Fin 3) : ContDiff ℝ ∞ (Frame.vector.comp (vecComp f) α) :=
  ContDiff.sum fun j _ => contDiff_const.mul (((projC j).restrictScalars ℝ).contDiff.comp hf)

lemma vecAvg_smooth (hf : ContDiff ℝ ∞ f) (n k : ℤ) : ContDiff ℝ ∞ (vecAvg Lz n k f) :=
  join_smooth fun _ => ContDiff.sum fun α _ => contDiff_const.mul (modeAvg_smooth (frame_smooth hf α) Lz _ k)

lemma vecAvg_periodic (hL : 0 < Lz) (f : Space3 → Space3C) (n k : ℤ) : IsAxialPeriodic Lz (vecAvg Lz n k f) := by
  intro x
  ext c
  rw [vecAvg_apply,vecAvg_apply]
  exact Finset.sum_congr rfl fun α _ => by rw [modeAvg_periodic hL _ _ k x]

lemma vecAvg_vanish {x : Space3} (h : ∀ θ z, f (probe x θ z) = 0) (n k : ℤ) : vecAvg Lz n k f x = 0 := by
  ext c
  rw [vecAvg_apply]
  apply Finset.sum_eq_zero
  intro α _
  have hz (θ z : ℝ) : Frame.vector.comp (vecComp f) α (probe x θ z) = 0 := by simp [Frame.comp,vecComp,h]
  simp [modeAvg,hz]

theorem vecAvg_test (hL : 0 < Lz) (hw : IsSmoothPeriodicPipeTest Lz w) (n k : ℤ) :
    IsSmoothPeriodicPipeTest Lz (vecAvg Lz n k w) := by
  obtain ⟨⟨hc,_⟩,r,hr,hz⟩ := hw
  refine ⟨⟨vecAvg_smooth hc n k,vecAvg_periodic hL w n k⟩,r,hr,fun x hx => vecAvg_vanish (fun θ z => ?_) n k⟩
  apply hz
  rwa [rad3,probe_rad]

lemma normH1_congr (h : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) : normH1Pipe Lz u = normH1Pipe Lz v := by
  unfold normH1Pipe normGradL2Pipe
  rw [norm_congr h]
  simp_rw [weak_derivative_ae _ h]

lemma normH2_congr (h : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) : normH2Pipe Lz u = normH2Pipe Lz v := by
  unfold normH2Pipe normHessL2Pipe
  rw [normH1_congr h]
  simp_rw [weak_derivative_ae _ h]

lemma vecAvg_h1_le (hL : 0 < Lz) (hu : InH1Pipe Lz u) (n k : ℤ) : normH1Pipe Lz (vecAvg Lz n k u) ≤ normH1Pipe Lz u := by
  have h := mode_h1_sum hL hu
  have hs := le_hasSum h (n,k) fun p _ => by positivity
  rw [modeNormH1_avg hL hu.1] at hs
  exact le_of_sq_le_sq hs (Real.sqrt_nonneg _)

theorem vecAvg_h10 (hL : 0 < Lz) (hu : InH10Pipe Lz u) (n k : ℤ) : InH10Pipe Lz (vecAvg Lz n k u) := by
  refine ⟨vecAvg_h1 hL hu.1 n k,fun ε hε => ?_⟩
  obtain ⟨w,hw,he⟩ := hu.2 ε hε
  refine ⟨vecAvg Lz n k w,vecAvg_test hL hw n k,lt_of_le_of_lt ?_ he⟩
  have hw₁ := hw.1.h1 hL
  have hd := vecAvg_linear hu.1.1 hw₁.1 1 (-1) n k
  have hc : ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k u x - vecAvg Lz n k w x = vecAvg Lz n k (u-w) x := by
    filter_upwards [hd] with x hx
    simpa only [one_smul,neg_smul,← sub_eq_add_neg] using hx.symm
  rw [normH1_congr hc]
  exact vecAvg_h1_le hL (hu.1.sub hw₁) n k

lemma conj_avg (Lz : ℝ) (φ : Space3 → ℂ) (m k : ℤ) (x : Space3) :
    star (modeAvg Lz φ m k x) = modeAvg Lz (fun y => star (φ y)) (-m) (-k) x := by
  have hw (θ z : ℝ) : star (cylWave Lz m k (θ,z)) = cylWave Lz (-m) (-k) (θ,z) := by
    rw [wave_neg]
    unfold cylWave
    change (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj]
    simp
  have hp : star (axialPhase Lz k x) = axialPhase Lz (-k) x := by
    have hk : axialWave Lz (-k) = -axialWave Lz k := by unfold axialWave; push_cast; ring
    unfold axialPhase
    change (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj,hk]
    simp
  have ht (K : ℝ → ℝ → ℂ) : star (torusAvg Lz K) = torusAvg Lz fun θ z => star (K θ z) := by
    unfold torusAvg
    rw [star_smul,star_trivial]
    congr 1
    change (starRingEnd ℂ) _ = _
    rw [← integral_conj]
    congr 1
    funext θ
    exact integral_conj.symm
  rw [modeAvg_split,modeAvg_split,star_mul,hp,ht,mul_comm]
  congr 2
  funext θ z
  rw [star_mul,hw,mul_comm]

lemma avg_selfadjoint (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) (hψ : MemLp ψ 2 (pipeMeasure Lz)) (m k : ℤ) :
    ∫ x, star (modeAvg Lz φ m k x) * ψ x ∂pipeMeasure Lz = ∫ x, star (φ x) * modeAvg Lz ψ m k x ∂pipeMeasure Lz := by
  simp_rw [conj_avg]
  have h := modeAvg_dual hL hφ.star hψ (-m) (-k)
  rw [neg_neg,neg_neg] at h
  exact h

/-- The frequency projection is self-adjoint. -/
theorem vecAvg_adjoint (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) (n k : ℤ) :
    ∫ x, inner ℂ (vecAvg Lz n k f x) (g x) ∂pipeMeasure Lz = ∫ x, inner ℂ (f x) (vecAvg Lz n k g x) ∂pipeMeasure Lz := by
  have hF (α : Fin 3) := Frame.comp_mem (F := Frame.vector) (vecComp_mem hf) α
  have hG (α : Fin 3) := Frame.comp_mem (F := Frame.vector) (vecComp_mem hg) α
  have hin (a b : Space3C) : inner ℂ a b = ∑ c, star (a c) * b c := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have e₁ (x : Space3) : inner ℂ (vecAvg Lz n k f x) (g x) =
      ∑ α, star (modeAvg Lz (Frame.vector.comp (vecComp f) α) (n + spin α) k x) * Frame.vector.comp (vecComp g) α x := by
    rw [hin]
    simp_rw [vecAvg_apply,star_sum,star_mul,star_star,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    simp only [Frame.comp,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [mul_assoc]; rfl
  have e₂ (x : Space3) : inner ℂ (f x) (vecAvg Lz n k g x) =
      ∑ α, star (Frame.vector.comp (vecComp f) α x) * modeAvg Lz (Frame.vector.comp (vecComp g) α) (n + spin α) k x := by
    rw [hin]
    simp_rw [vecAvg_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    simp only [Frame.comp,star_sum,star_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [mul_assoc]; rfl
  have i₁ (α : Fin 3) : Integrable (fun x => star (modeAvg Lz (Frame.vector.comp (vecComp f) α) (n + spin α) k x) *
      Frame.vector.comp (vecComp g) α x) (pipeMeasure Lz) :=
    pipe_product_integrable (modeAvg_mem hL (hF α) _ k).star (hG α)
  have i₂ (α : Fin 3) : Integrable (fun x => star (Frame.vector.comp (vecComp f) α x) *
      modeAvg Lz (Frame.vector.comp (vecComp g) α) (n + spin α) k x) (pipeMeasure Lz) :=
    pipe_product_integrable (hF α).star (modeAvg_mem hL (hG α) _ k)
  simp_rw [e₁,e₂]
  rw [integral_finsetSum _ fun α _ => i₁ α,integral_finsetSum _ fun α _ => i₂ α]
  exact Finset.sum_congr rfl fun α _ => avg_selfadjoint hL (hF α) (hG α) _ k

lemma gradient_avg (hL : 0 < Lz) (hφ : IsSmoothPeriodicPipe Lz φ) (n k : ℤ) (x : Space3) :
    vecAvg Lz n k (grad3C φ) x = grad3C (modeAvg Lz φ n k) x := by
  ext c
  rw [vecAvg_apply]
  change _ = partial3 c (modeAvg Lz φ n k) x
  rw [← circ_inverse (fun j => partial3 j (modeAvg Lz φ n k) x) c]
  exact Finset.sum_congr rfl fun α _ => congrArg _ (modeAvg_circ hφ.1 hL hφ.2 n k α x).symm

theorem vecAvg_solenoidal (hL : 0 < Lz) (hu : IsSolenoidalPipeC Lz u) (n k : ℤ) : IsSolenoidalPipeC Lz (vecAvg Lz n k u) := by
  refine ⟨vecAvg_mem hL hu.1 n k,fun φ hφ => ?_⟩
  have h := vecAvg_adjoint hL hu.1 (pipe_continuous_l2 (gradient_continuous hφ.1) Lz) n k
  simp_rw [gradient_avg hL hφ] at h
  exact h.trans (hu.2 _ ⟨modeAvg_smooth hφ.1 Lz n k,modeAvg_periodic hL φ n k⟩)

lemma phase_mean (hL : 0 < Lz) {k : ℤ} (hk : k ≠ 0) :
    ∫ z in Ioo (0 : ℝ) Lz, Complex.exp (Complex.I * ((axialWave Lz k * z : ℝ) : ℂ)) = 0 := by
  have hl : axialWave Lz k ≠ 0 := mul_ne_zero (div_ne_zero (by positivity) hL.ne') (Int.cast_ne_zero.mpr hk)
  have hc : Complex.I * (axialWave Lz k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)
  have he : (fun z : ℝ => Complex.exp (Complex.I * ((axialWave Lz k * z : ℝ) : ℂ))) =
      fun z : ℝ => Complex.exp (Complex.I * (axialWave Lz k : ℂ) * z) := by
    funext z
    congr 1
    push_cast
    ring
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hL.le,he,integral_exp_mul_complex hc]
  have hp : Complex.exp (Complex.I * (axialWave Lz k : ℂ) * (Lz : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨k,?_⟩
    have hne : (Lz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    unfold axialWave
    push_cast
    field_simp
  rw [hp,Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_self,zero_div]

theorem vecAvg_mean (hL : 0 < Lz) (f : Space3 → Space3C) (n : ℤ) {k : ℤ} (hk : k ≠ 0) (x : Space3) :
    axialMeanC Lz (vecAvg Lz n k f) x = 0 := by
  have h (z : ℝ) : vecAvg Lz n k f (mkSpace3 (x 0) (x 1) z) =
      Complex.exp (Complex.I * ((axialWave Lz k * z : ℝ) : ℂ)) • vecAvg Lz n k f (mkSpace3 (x 0) (x 1) 0) := by
    ext c
    rw [PiLp.smul_apply,vecAvg_apply,vecAvg_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    have h₀ : axialPhase Lz k (mkSpace3 (x 0) (x 1) 0) = 1 := by
      unfold axialPhase
      rw [show (mkSpace3 (x 0) (x 1) 0) 2 = 0 from rfl,mul_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    rw [modeAvg_split,modeAvg_split,h₀,one_mul]
    change _ * (Complex.exp (Complex.I * ((axialWave Lz k * z : ℝ) : ℂ)) * _) = _ * (_ * _)
    exact mul_left_comm _ _ _
  unfold axialMeanC
  have he : (fun z => vecAvg Lz n k f (mkSpace3 (x 0) (x 1) z)) = fun z =>
      Complex.exp (Complex.I * ((axialWave Lz k * z : ℝ) : ℂ)) • vecAvg Lz n k f (mkSpace3 (x 0) (x 1) 0) := funext h
  rw [he,integral_smul_const,phase_mean hL hk,zero_smul,smul_zero]

theorem vecAvg_state (hL : 0 < Lz) (hu : InHPipeC Lz u) (n : ℤ) {k : ℤ} (hk : k ≠ 0) : InHPipeC Lz (vecAvg Lz n k u) :=
  ⟨vecAvg_solenoidal hL hu.1 n k,ae_of_all _ (vecAvg_mean hL u n hk)⟩

theorem vecAvg_domain (hL : 0 < Lz) (hu : InDomainLnu Lz u) (n k : ℤ) : InDomainLnu Lz (vecAvg Lz n k u) :=
  ⟨vecAvg_h2 hL hu.1 n k,vecAvg_h10 hL hu.2.1 n k,vecAvg_solenoidal hL hu.2.2 n k⟩

lemma closed_rad : IsClosed {x : Space3 | radSq3 x ≤ 1} := by
  apply isClosed_le _ continuous_const
  unfold radSq3
  fun_prop

lemma torusAvg_continuous {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {K : X → ℝ → ℝ → ℂ} (hK : Continuous fun p : (X × ℝ) × ℝ => K p.1.1 p.1.2 p.2) (Lz : ℝ) :
    Continuous fun x => torusAvg Lz (K x) := by
  have h₁ : Continuous (fun p : X × ℝ => ∫ z in Icc (0 : ℝ) Lz, K p.1 p.2 z) :=
    continuous_parametric_integral_of_continuous (f := fun (p : X × ℝ) z => K p.1 p.2 z) hK isCompact_Icc
  have h₂ : Continuous (fun x : X => ∫ θ in Icc (0 : ℝ) (2 * Real.pi), ∫ z in Icc (0 : ℝ) Lz, K x θ z) :=
    continuous_parametric_integral_of_continuous (f := fun x θ => ∫ z in Icc (0 : ℝ) Lz, K x θ z) h₁ isCompact_Icc
  have h₃ := h₂.const_smul ((2 * Real.pi * Lz)⁻¹ : ℝ)
  simp_rw [integral_Icc_eq_integral_Ioo] at h₃
  exact h₃

lemma probe_continuous {X : Type} [TopologicalSpace X] {a : X → Space3} {b c : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun p => probe (a p) (b p) (c p) :=
  probe_smooth.continuous.comp ((ha.prodMk hb).prodMk hc)

lemma wave_continuous {X : Type} [TopologicalSpace X] {b c : X → ℝ} (m k : ℤ)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun p => cylWave Lz m k (b p,c p) :=
  (cylWave_continuous Lz m k).comp (hb.prodMk hc)

/-- The average uses only values on the closed pipe. -/
lemma modeAvg_continuous (hφ : ContinuousOn φ {x | radSq3 x ≤ 1}) (m k : ℤ) :
    ContinuousOn (modeAvg Lz φ m k) {x | radSq3 x ≤ 1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : LocallyCompactSpace {x : Space3 | radSq3 x ≤ 1} := closed_rad.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hv : Continuous fun p : ({x : Space3 | radSq3 x ≤ 1} × ℝ) × ℝ => (p.1.1 : Space3) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hθ : Continuous fun p : ({x : Space3 | radSq3 x ≤ 1} × ℝ) × ℝ => p.1.2 := continuous_snd.comp continuous_fst
  have hp := probe_continuous hv hθ continuous_snd
  have hw := wave_continuous (Lz := Lz) m k hθ continuous_snd
  have hq : Continuous fun p : ({x : Space3 | radSq3 x ≤ 1} × ℝ) × ℝ =>
      φ (probe p.1.1 p.1.2 p.2) * cylWave Lz m k (p.1.2,p.2) := by
    refine (hφ.comp_continuous hp fun p => ?_).mul hw
    change radSq3 _ ≤ 1
    rw [probe_rad]
    exact p.1.1.2
  exact ((axial_phase_smooth Lz k).continuous.comp continuous_subtype_val).mul
    (torusAvg_continuous (K := fun x : {x : Space3 | radSq3 x ≤ 1} => fun θ z => φ (probe x θ z) * cylWave Lz m k (θ,z)) hq Lz)

lemma vecAvg_continuous (hf : ContinuousOn f {x | radSq3 x ≤ 1}) (n k : ℤ) :
    ContinuousOn (vecAvg Lz n k f) {x | radSq3 x ≤ 1} := by
  rw [show vecAvg Lz n k f = fun x => ∑ c, Frame.vector.avg Lz n k (vecComp f) c x • unitC c from funext (join_sum _)]
  apply continuousOn_finsetSum
  intro c _
  refine ContinuousOn.smul (continuousOn_finsetSum _ fun α _ => continuousOn_const.mul (modeAvg_continuous ?_ _ k)) continuousOn_const
  exact continuousOn_finsetSum _ fun γ _ => continuousOn_const.mul ((projC γ).continuous.comp_continuousOn hf)

lemma vecAvg_wall (hf : ∀ x, radSq3 x = 1 → f x = 0) (n k : ℤ) (x : Space3) (hx : radSq3 x = 1) : vecAvg Lz n k f x = 0 :=
  vecAvg_vanish (fun θ z => hf _ (by rw [probe_rad,hx])) n k

/-- The Laplacian, transport and pressure terms before adding the zeroth-order term. -/
def pipeTerms (Lz ν : ℝ) (b : ℂ) (u : Space3 → Space3C) (P : Space3 → ℂ) : Space3 → Space3C :=
  ((-(ν : ℂ)) • weakLapPipe Lz u + b • driftField Lz u) + weakGradPipeC Lz P

lemma pipeTerms_mem (hu : InDomainLnu Lz u) (hP : InH1Pipe Lz P) (b : ℂ) : MemLp (pipeTerms Lz ν b u P) 2 (pipeMeasure Lz) :=
  (((lap_mem hu.1).const_smul _).add ((drift_mem hu).const_smul b)).add (gradient_mem hP)

lemma vecAvg_drift (hL : 0 < Lz) (hu : InDomainLnu Lz u) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k (driftField Lz u) x = driftField Lz (vecAvg Lz n k u) x := by
  have hb : MemLp (fun y => (poiseuilleV y : ℂ) • weakDerivPipe Lz 2 u y) 2 (pipeMeasure Lz) := by
    rw [show (fun y => (poiseuilleV y : ℂ) • weakDerivPipe Lz 2 u y) = poiseuilleV • weakDerivPipe Lz 2 u from
      funext fun y => Complex.coe_smul _ _]
    exact base_product_l2 (hu.1.1.weak 2).2.1
  obtain ⟨hd,he⟩ := vecAvg_dz hL (hu.1.1.weak 2) n k
  filter_upwards [vecAvg_linear hb (lift_l2 hu.1.1.1) 1 1 n k,vecAvg_lift hu.1.1.1 n k,he,
    weak_unique hL ((vecAvg_h1 hL hu.1.1 n k).weak 2) hd] with x h₁ h₂ h₃ h₄
  have hs : driftField Lz u = (1 : ℂ) • (fun y => (poiseuilleV y : ℂ) • weakDerivPipe Lz 2 u y) + (1 : ℂ) • liftField u := by
    funext y
    simp [driftField]
  rw [hs,h₁,one_smul,one_smul,vecAvg_base,h₂,h₃,driftField,h₄]

theorem vecAvg_terms (hL : 0 < Lz) (hu : InDomainLnu Lz u) (hP : InH1Pipe Lz P) (b : ℂ) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k (pipeTerms Lz ν b u P) x = pipeTerms Lz ν b (vecAvg Lz n k u) (modeAvg Lz P n k) x := by
  have h₁ := (lap_mem hu.1)
  have h₂ := drift_mem hu
  have h₃ := (h₁.const_smul (-(ν : ℂ))).add (h₂.const_smul b)
  filter_upwards [vecAvg_linear h₁ h₂ (-(ν : ℂ)) b n k,vecAvg_linear h₃ (gradient_mem hP) 1 1 n k,
    vecAvg_lap hL hu.1 n k,vecAvg_drift hL hu n k,(pressure_mode hL hP n k).2] with x e₁ e₂ e₃ e₄ e₅
  rw [one_smul,one_smul,one_smul,one_smul] at e₂
  unfold pipeTerms
  rw [e₂,e₁,← e₃,e₄,← e₅]
  rfl

theorem project_equation (hL : 0 < Lz) (hu : InDomainLnu Lz u) (hP : InH1Pipe Lz P) (b : ℂ)
    (he : ∀ᵐ x ∂pipeMeasure Lz, s • u x + pipeTerms Lz ν b u P x = f x) (n k : ℤ) :
    MemLp f 2 (pipeMeasure Lz) ∧ ∀ᵐ x ∂pipeMeasure Lz,
      s • vecAvg Lz n k u x + pipeTerms Lz ν b (vecAvg Lz n k u) (modeAvg Lz P n k) x = vecAvg Lz n k f x := by
  have ht := pipeTerms_mem (ν := ν) hu hP b
  have hF : MemLp f 2 (pipeMeasure Lz) := ((hu.1.1.1.const_smul s).add ht).ae_eq he
  refine ⟨hF,?_⟩
  have he' : ∀ᵐ x ∂pipeMeasure Lz, (s • u + (1 : ℂ) • pipeTerms Lz ν b u P) x = f x := by
    filter_upwards [he] with x hx
    simpa using hx
  filter_upwards [vecAvg_linear hu.1.1.1 ht s 1 n k,vecAvg_congr he' n k,vecAvg_terms (ν := ν) hL hu hP b n k] with x h₁ h₂ h₃
  rw [← h₂,h₁,one_smul,h₃]

lemma resolvent_terms (x : Space3) : s • u x - (ν : ℂ) • weakLapPipe Lz u x + (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x +
    mkSpace3C 0 0 (-2 * WfieldC u x) + weakGradPipeC Lz P x = s • u x + pipeTerms Lz ν 1 u P x := by
  simp only [pipeTerms,Pi.add_apply,Pi.smul_apply,driftField,liftField]
  module

lemma stokes_terms (x : Space3) : s • u x - (ν : ℂ) • weakLapPipe Lz u x + weakGradPipeC Lz P x =
    s • u x + pipeTerms Lz ν 0 u P x := by
  simp only [pipeTerms,Pi.add_apply,Pi.smul_apply]
  module

lemma IsResolventSol.force_mem (hL : 0 < Lz) (h : IsResolventSol Lz ν s f u) : MemLp f 2 (pipeMeasure Lz) := by
  obtain ⟨hd,_,_,_,_,P,hP,_,he⟩ := h
  exact (project_equation hL hd hP 1 (he.mono fun x hx => (resolvent_terms x).symm.trans hx) 0 0).1

/-- A physical resolvent solution remains a solution after projection. -/
theorem IsResolventSol.project (hL : 0 < Lz) (h : IsResolventSol Lz ν s f u) (n : ℤ) {k : ℤ} (hk : k ≠ 0) :
    IsResolventSol Lz ν s (vecAvg Lz n k f) (vecAvg Lz n k u) := by
  obtain ⟨hd,hH,hc,_,hw,P,hP,_,he⟩ := h
  refine ⟨vecAvg_domain hL hd n k,vecAvg_state hL hH n hk,vecAvg_continuous hc n k,vecAvg_periodic hL u n k,
    vecAvg_wall hw n k,modeAvg Lz P n k,(pressure_mode hL hP n k).1,modeAvg_periodic hL P n k,?_⟩
  exact ((project_equation hL hd hP 1 (he.mono fun x hx => (resolvent_terms x).symm.trans hx) n k).2).mono
    fun x hx => (resolvent_terms x).trans hx

theorem ShiftedStokes.project (hL : 0 < Lz) (h : ShiftedStokes Lz ν s f u) (n : ℤ) {k : ℤ} (hk : k ≠ 0) :
    ShiftedStokes Lz ν s (vecAvg Lz n k f) (vecAvg Lz n k u) := by
  obtain ⟨hd,hH,hc,_,hw,P,hP,_,he⟩ := h
  refine ⟨vecAvg_domain hL hd n k,vecAvg_state hL hH n hk,vecAvg_continuous hc n k,vecAvg_periodic hL u n k,
    vecAvg_wall hw n k,modeAvg Lz P n k,(pressure_mode hL hP n k).1,modeAvg_periodic hL P n k,?_⟩
  exact ((project_equation hL hd hP 0 (he.mono fun x hx => (stokes_terms x).symm.trans hx) n k).2).mono
    fun x hx => (stokes_terms x).trans hx

end PipePoiseuille
