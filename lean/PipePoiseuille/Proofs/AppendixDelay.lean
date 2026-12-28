-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointTheorems
public import PipePoiseuille.Proofs.Theorem13
public import PipePoiseuille.Proofs.JointAssembly
public import PipePoiseuille.Proofs.TransportConclusion

/-!
# Appendix E. Delayed fast decay for data of order ν⁴

Translate the given global solution, apply Theorem 1.3 at the translated
initial time, and use uniqueness to estimate the original fluctuation.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille

open MeasureTheory Set
open scoped ContDiff

/-- Translating both fields by any nonnegative time preserves the global
strong solution property, with the actual velocity at that time as datum. -/
theorem appendix_delay_restart {Lz ν T : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hu : IsGlobalStrongPertNSSol Lz ν u₀ u P) (hT : 0 ≤ T) :
    IsGlobalStrongPertNSSol Lz ν (u T) (fun s => u (s + T)) (fun s => P (s + T)) := by
  intro S hS
  obtain ⟨_, hs, _, hc, hi, hr, ⟨hj, hk⟩, hp⟩ := hu (S + T) (add_pos_of_pos_of_nonneg hS hT)
  refine ⟨hS, fun t ht ht' => hs _ (add_nonneg ht hT) (add_lt_add_left ht' T),
    by simp, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro s hs0 hsS ε hε
    obtain ⟨δ, hd, hδ⟩ := hc _ (add_nonneg hs0 hT) (add_lt_add_left hsS T) ε hε
    refine ⟨δ, hd, fun t ht ht' h => hδ _ (add_nonneg ht hT) (add_lt_add_left ht' T) ?_⟩
    rwa [add_sub_add_right_eq_sub]
  · intro b hb hbS
    have hi' := hi (b + T) (add_pos_of_pos_of_nonneg hb hT) (add_lt_add_left hbS T)
    have hm := (measurePreserving_add_right volume T).restrict_preimage_emb
      (Homeomorph.addRight T).toMeasurableEquiv.measurableEmbedding (Ioo 0 (b + T))
    have h := (hm.integrable_comp hi'.aestronglyMeasurable).mpr hi'
    exact IntegrableOn.mono_set h fun t ht =>
      ⟨add_pos_of_pos_of_nonneg ht.1 hT, add_lt_add_left ht.2 T⟩
  · exact fun t ht ht' => hr _ (add_pos_of_pos_of_nonneg ht hT) (add_lt_add_left ht' T)
  · exact hj.comp (f := fun p : ℝ × Space3 => (p.1 + T, p.2))
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun p hp' => ⟨⟨add_pos_of_pos_of_nonneg hp'.1.1 hT, add_lt_add_left hp'.1.2 T⟩, hp'.2⟩)
  · exact fun t ht => hk _ ⟨add_pos_of_pos_of_nonneg ht.1 hT, add_lt_add_left ht.2 T⟩
  · intro t ht ht' x hx
    have hd : deriv (fun s => u (s + T) x) t = deriv (fun s => u s x) (t + T) := by
      unfold deriv
      rw [fderiv_comp_add_right (f := fun s => u s x)]
    rw [hd]
    exact hp _ (add_pos_of_pos_of_nonneg ht hT) (add_lt_add_left ht' T) x hx

/-- Equality a.e. on the pipe gives equality of the axial averages a.e.
by slicing, hence also of the nonzero modes. -/
lemma appendix_delay_nonzero_ae {Lz : ℝ} {f g : Space3 → Space3}
    (he : f =ᵐ[pipeMeasure Lz] g) :
    nonZeroAxialR Lz f =ᵐ[pipeMeasure Lz] nonZeroAxialR Lz g := by
  have hp := pipe_preserving Lz
  have hs := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae he)
  have hm : ∀ᵐ p ∂(volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)),
      axialMeanR Lz f (assemble p) = axialMeanR Lz g (assemble p) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with p h
    rcases p with ⟨x,z⟩
    rw [assemble_point]
    unfold axialMeanR
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with y hy
    change f (assemble (x, y)) = g (assemble (x, y)) at hy
    rw [assemble_point] at hy
    exact hy
  have hmean : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz f x = axialMeanR Lz g x := by
    simpa only [MeasurableEquiv.apply_symm_apply] using (hp.symm assemble).quasiMeasurePreserving.ae hm
  exact he.sub (show axialMeanR Lz f =ᵐ[pipeMeasure Lz] axialMeanR Lz g from hmean)

/-- Waiting time in Appendix E for the viscous rate ν/4. -/
def appendixDelayTime (ν K : ℝ) : ℝ :=
  (79 / 24 * Real.log (1 / ν) + K) / (1 / 4 * ν)

lemma appendix_delay_time_eq {ν : ℝ} (hν : 0 < ν) (K : ℝ) :
    1 / 4 * ν * appendixDelayTime ν K = 79 / 24 * Real.log (1 / ν) + K := by
  unfold appendixDelayTime
  exact mul_div_cancel₀ _ (by positivity)

lemma appendix_delay_time_nonneg {ν K : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hK : 0 ≤ K) :
    0 ≤ appendixDelayTime ν K := by
  have hlog := Real.log_nonneg ((one_le_div hν).mpr hν1)
  unfold appendixDelayTime
  positivity

/-- Choose the additive delay before choosing viscosity or data. -/
private lemma delay_choose_K {C ε₂ ε₁ : ℝ} (hC : 0 < C) (h₂ : 0 < ε₂) (h₁ : 0 < ε₁) :
    ∃ K : ℝ, 0 ≤ K ∧ C * Real.exp (-K) * ε₂ ≤ ε₁ := by
  let K := C * ε₂ / ε₁
  have hpos : 0 < K := by unfold K; positivity
  have hle : K ≤ Real.exp K := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp K)
  refine ⟨K, hpos.le, ?_⟩
  rw [Real.exp_neg, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm ε₁]
  exact (div_le_iff₀ h₁).mp hle

/-- At the waiting time, the viscous estimate gains the power 13/8. -/
lemma appendix_delay_gain {ν : ℝ} (hν : 0 < ν) (K : ℝ) :
    ν ^ (-(5 / 3 : ℝ)) * Real.exp (-(1 / 4 * ν * appendixDelayTime ν K)) =
      Real.exp (-K) * ν ^ (13 / 8 : ℝ) := by
  rw [appendix_delay_time_eq hν, one_div, Real.log_inv, Real.rpow_def_of_pos hν,
    Real.rpow_def_of_pos hν, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma delay_small {ν d C ε₂ ε₁ K : ℝ} (hν : 0 < ν) (hC : 0 < C)
    (hK : C * Real.exp (-K) * ε₂ ≤ ε₁) (hd : d ≤ ε₂ * ν ^ (4 : ℕ)) :
    C * Real.exp (-K) * ν ^ (13 / 8 : ℝ) * d ≤ ε₁ * ν ^ (45 / 8 : ℝ) := by
  calc
    _ ≤ C * Real.exp (-K) * ν ^ (13 / 8 : ℝ) * (ε₂ * ν ^ (4 : ℕ)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = C * Real.exp (-K) * ε₂ * ν ^ (45 / 8 : ℝ) := by
      rw [show (45 / 8 : ℝ) = 13 / 8 + (4 : ℕ) by norm_num, Real.rpow_add hν, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)

private lemma delay_combine {ν : ℝ} (hν : 0 < ν) (C₁ C K E d : ℝ) :
    C₁ * ν ^ (-(131 / 48 : ℝ)) * E * (C * Real.exp (-K) * ν ^ (13 / 8 : ℝ) * d) =
      (C₁ * (C * Real.exp (-K))) * ν ^ (-(53 / 48 : ℝ)) * E * d := by
  rw [show -(53 / 48 : ℝ) = -(131 / 48 : ℝ) + 13 / 8 by norm_num, Real.rpow_add hν]
  ring

/-- Both stages of the fast estimate for the given velocity. The first
uses Theorem 1.3 with datum at T. The second uses the original datum. -/
def AppendixDelayEstimate (cStar Lz ν K ε₁ C₁ C' : ℝ) (u₀ : Space3 → Space3)
    (u : RealFlow) (P : ℝ → Space3 → ℝ) : Prop :=
  let T := appendixDelayTime ν K
  let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
  0 ≤ T ∧ 1 / 4 * ν * T = 79 / 24 * Real.log (1 / ν) + K ∧
  InH10SigmaPipeR Lz (u T) ∧ normH1Pipe Lz (u T) ≤ ε₁ * ν ^ (45 / 8 : ℝ) ∧
  IsGlobalStrongPertNSSol Lz ν (u T) (fun s => u (s + T)) (fun s => P (s + T)) ∧
  (∀ t ≥ T, normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤
    C₁ * ν ^ (-(131 / 48 : ℝ)) * Real.exp (-μ * (t - T)) * normH1Pipe Lz (u T)) ∧
  ∀ t ≥ T, normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤
    C' * ν ^ (-(53 / 48 : ℝ)) * Real.exp (-μ * (t - T)) * normH1Pipe Lz u₀

/-- Appendix E, final paragraph. The fast rate constant is universal.
The cutoff, threshold and fast estimate constant come from Theorem 1.3.
For any constants in the viscous estimate and the order-four condition,
the delay parameter and the final constant are independent of ν and the solution. -/
theorem appendix_delay (hCWZ : CWZ2023Inputs) :
    ∃ cStar : ℝ, 0 < cStar ∧
    ∀ (Lz : ℝ) (hL : 0 < Lz) (_HL : LowInputs Lz hL),
    ∃ ν₀ ε₁ C₁ : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε₁ ∧ 0 < C₁ ∧
    ∀ C ε₂ : ℝ, 0 < C → 0 < ε₂ →
    ∃ K C' : ℝ, 0 ≤ K ∧ 0 < C' ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ (u₀ : Space3 → Space3) (u : RealFlow) (P : ℝ → Space3 → ℝ),
      normH1Pipe Lz u₀ ≤ ε₂ * ν ^ (4 : ℕ) →
      IsGlobalStrongPertNSSol Lz ν u₀ u P →
      (∀ t ≥ 0, normH1Pipe Lz (u t) ≤
        C * ν ^ (-(5 / 3 : ℝ)) * Real.exp (-(1 / 4 * ν * t)) * normH1Pipe Lz u₀) →
      AppendixDelayEstimate cStar Lz ν K ε₁ C₁ C' u₀ u P := by
  obtain ⟨cStar, _, _, hStar, _, hfast⟩ := theorem_1_3_proof hCWZ
  refine ⟨cStar, hStar, ?_⟩
  intro Lz hL HL
  obtain ⟨_, ν₀, ε₁, C₁, hν₀, hν₁, hε₁, hC₁, h13⟩ := hfast Lz hL HL
  refine ⟨ν₀, ε₁, C₁, hν₀, hν₁, hε₁, hC₁, ?_⟩
  intro C ε₂ hC hε₂
  obtain ⟨K, hK, hgain⟩ := delay_choose_K hC hε₂ hε₁
  refine ⟨K, C₁ * (C * Real.exp (-K)), hK, by positivity, ?_⟩
  intro ν hν hcut u₀ u P hsmall hu hvisc
  let T := appendixDelayTime ν K
  let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
  have hT : 0 ≤ T := appendix_delay_time_nonneg hν (hcut.trans hν₁.le) hK
  have hσ : InH10SigmaPipeR Lz (u T) :=
    (hu (T + 1) (by linarith)).2.1 T hT (by linarith)
  have hbound : normH1Pipe Lz (u T) ≤
      C * Real.exp (-K) * ν ^ (13 / 8 : ℝ) * normH1Pipe Lz u₀ := by
    apply (hvisc T hT).trans_eq
    rw [mul_assoc C (ν ^ (-(5 / 3 : ℝ))), appendix_delay_gain hν K, ← mul_assoc]
  have hsmallT := hbound.trans (delay_small hν hC hgain hsmall)
  have hshift := appendix_delay_restart hu hT
  obtain ⟨v, Q, _, huniq, hv⟩ := h13 ν hν hcut (u T) hσ hsmallT
  have hrestart (t : ℝ) (ht : T ≤ t) :
      normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤
        C₁ * ν ^ (-(131 / 48 : ℝ)) * Real.exp (-μ * (t - T)) * normH1Pipe Lz (u T) := by
    have hs := sub_nonneg.mpr ht
    have he := huniq (fun s => u (s + T)) (fun s => P (s + T))
      (fun S hS => Or.inl (hshift S hS)) (t - T) hs
    rw [sub_add_cancel] at he
    have ht0 := hT.trans ht
    have hf : InH1Pipe Lz (u t) :=
      ((hu (t + 1) (by linarith)).2.1 t ht0 (by linarith)).1.1
    have hnz : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hL hf.1).1,
        fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hf i⟩⟩
    rw [normH1Pipe_congr_ae hL hnz (appendix_delay_nonzero_ae he)]
    exact (hv (t - T) hs).2.1
  refine ⟨hT, appendix_delay_time_eq hν K, hσ, hsmallT, hshift, hrestart, ?_⟩
  intro t ht
  exact (hrestart t ht).trans ((mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ C₁ * ν ^ (-(131 / 48 : ℝ)) * Real.exp (-μ * (t - T)))).trans_eq
      (delay_combine hν C₁ C K _ _))

/-- Applying the preceding result to the solution supplied by the rough
theorem uses the smaller of the two viscosity cutoffs. -/
theorem appendix_delay_of_rough (hCWZ : CWZ2023Inputs) :
    ∃ cStar : ℝ, 0 < cStar ∧
    ∀ (Lz : ℝ) (hL : 0 < Lz) (_HL : LowInputs Lz hL),
    RoughConclusion (1 / 4) Lz →
    ∃ ν₀ ε₂ K ε₁ C₁ C' : ℝ,
      0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε₂ ∧ 0 ≤ K ∧ 0 < ε₁ ∧ 0 < C₁ ∧ 0 < C' ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
      ∀ u₀ : Space3 → Space3, InH10SigmaPipeR Lz u₀ →
        normH1Pipe Lz u₀ ≤ ε₂ * ν ^ (4 : ℕ) →
        ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
          JointUnique Lz ν u₀ u ∧ AppendixDelayEstimate cStar Lz ν K ε₁ C₁ C' u₀ u P := by
  obtain ⟨cStar, hStar, hfast⟩ := appendix_delay hCWZ
  refine ⟨cStar, hStar, ?_⟩
  intro Lz hL HL hrough
  obtain ⟨ν₁, ε₁, C₁, hν₁, hν₁', hε₁, hC₁, hd⟩ := hfast Lz hL HL
  obtain ⟨ν₂, ε₂, C, hν₂, _, hε₂, hC, hr⟩ := hrough
  obtain ⟨K, C', hK, hC', hdelay⟩ := hd C ε₂ hC hε₂
  refine ⟨min ν₁ ν₂, ε₂, K, ε₁, C₁, C', lt_min hν₁ hν₂,
    (min_le_left _ _).trans_lt hν₁', hε₂, hK, hε₁, hC₁, hC', ?_⟩
  intro ν hν hcut u₀ hσ hsmall
  obtain ⟨hcut₁, hcut₂⟩ := le_min_iff.mp hcut
  obtain ⟨u, P, hu, huniq, hvisc⟩ := hr ν hν hcut₂ u₀ hσ hsmall
  exact ⟨u, P, hu, huniq, hdelay ν hν hcut₁ u₀ u P hsmall hu (fun t ht => (hvisc t ht).2)⟩

open Filter Topology

/-- Last sentence of Appendix E. Removing the delay from the exponential
would introduce a factor that grows faster than every power of 1/ν. -/
theorem appendix_delay_superpolynomial {cStar Lz K : ℝ} (hStar : 0 < cStar)
    (hL : 0 < Lz) (hK : 0 ≤ K) (p : ℝ) :
    Tendsto (fun ν : ℝ =>
      Real.exp (cStar * (ν / Lz) ^ (1 / 2 : ℝ) * appendixDelayTime ν K) / (1 / ν) ^ p)
      (𝓝[>] 0) atTop := by
  let M := |p| + 1
  have hM : 0 < M := by unfold M; positivity
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    Ioc_mem_nhdsGT (show 0 < cStar ^ 2 / (M ^ 2 * Lz) by positivity),
    Ioc_mem_nhdsGT (show 0 < 1 / (|b| + 1) by positivity)] with ν hν hcut hb
  have hν0 := hν.1
  have hlog := Real.log_nonneg ((one_le_div hν0).mpr hν.2)
  have hT := appendix_delay_time_nonneg hν0 hν.2 hK
  have hr : M * ν ≤ cStar * (ν / Lz) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← div_le_iff₀' hStar]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) hL]
    have h := (le_div_iff₀ (by positivity : 0 < M ^ 2 * Lz)).mp hcut.2
    calc
      _ = ν * (ν * (M ^ 2 * Lz)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hν0.le
  have hw : Real.log (1 / ν) ≤ ν * appendixDelayTime ν K := by
    linarith only [appendix_delay_time_eq hν0 K, hlog, hK]
  have hexp : Real.log (1 / ν) * (p + 1) ≤
      cStar * (ν / Lz) ^ (1 / 2 : ℝ) * appendixDelayTime ν K := by
    calc
      _ ≤ Real.log (1 / ν) * M := mul_le_mul_of_nonneg_left
        (add_le_add_left (le_abs_self p) 1) hlog
      _ ≤ ν * appendixDelayTime ν K * M := mul_le_mul_of_nonneg_right hw hM.le
      _ = M * ν * appendixDelayTime ν K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr hT
  have hb' : b ≤ 1 / ν := by
    apply (le_abs_self b).trans
    refine (le_add_of_nonneg_right zero_le_one).trans ?_
    rw [le_div_iff₀ hν0, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < |b| + 1)).mp hb.2
  apply hb'.trans
  rw [le_div_iff₀ (by positivity), mul_comm, ← Real.rpow_add_one (by positivity : (1 / ν : ℝ) ≠ 0),
    Real.rpow_def_of_pos (by positivity)]
  exact Real.exp_le_exp.mpr hexp

/-- The delayed estimate at the fourth-power threshold from the same
background hypotheses used for Theorem 1.4. -/
theorem delayed_stability (hCWZ : CWZ2023Inputs) :
    ∃ cStar : ℝ, 0 < cStar ∧
    ∀ (Lz : ℝ) (hL : 0 < Lz) (_HL : LowInputs Lz hL) (_tr : TransportRegularity Lz),
    ∃ ν₀ ε₂ K ε₁ C₁ C' : ℝ,
      0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε₂ ∧ 0 ≤ K ∧ 0 < ε₁ ∧ 0 < C₁ ∧ 0 < C' ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
      ∀ u₀ : Space3 → Space3, InH10SigmaPipeR Lz u₀ →
        normH1Pipe Lz u₀ ≤ ε₂ * ν ^ (4 : ℕ) →
        ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
          JointUnique Lz ν u₀ u ∧ AppendixDelayEstimate cStar Lz ν K ε₁ C₁ C' u₀ u P := by
  obtain ⟨c, hc, h⟩ := appendix_delay_of_rough hCWZ
  refine ⟨c, hc, ?_⟩
  intro Lz hL HL tr
  apply h Lz hL HL
  have hd := (viscous_transfers hCWZ hL HL.toLinearInputs
    (two_factors hCWZ hL HL.toLinearInputs tr)).1
  have he := rough_reduction hL HL.toLinearInputs HL.toLocalTheory hd
  have hc₀ : c0Const = 1/4 := by
    unfold c0Const; rw [min_eq_right (by linarith only [HL.lambda1_disk_gt])]; ring
  rwa [hc₀] at he

end PipePoiseuille
