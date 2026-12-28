-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointTheorems
public import PipePoiseuille.Proofs.JointResponses
public import PipePoiseuille.Proofs.JointDifference
public import PipePoiseuille.Proofs.JointTriangle

/-! The proof for the larger data ranges. The forced component has zero initial value, so only its force pays the less favorable loss. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


private lemma add_responses {x a b D ν d H p q : ℝ}
    (hn : 0 < ν) (hx : x ≤ 2 * (a+b))
    (ha : a ≤ D * ν ^ (-p) * d) (hb : b ≤ D * ν ^ (-q) * H) :
    x ≤ (2*D) * (ν ^ (-p) * d + ν ^ (-q) * H) := by
  exact (hx.trans (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num))).trans_eq (by ring)

private lemma slow_source {ν a f D x H : ℝ} (hn : 0 < ν) (haf : a + 1/2 = f)
    (hx : x ≤ D * ν ^ (-a) * viscousSize ν 0 H) :
    x ≤ D * ν ^ (-f) * H := by
  unfold viscousSize at hx
  rw [zero_add, ← mul_assoc, mul_assoc D, ← Real.rpow_add hn,
    show -a + -(1/2:ℝ) = -f by linarith only [haf]] at hx
  exact hx

private lemma slow_combined {ν a f D x d H : ℝ} (hn : 0 < ν) (haf : a + 1/2 = f)
    (hx : x ≤ D * ν ^ (-a) * viscousSize ν d H) :
    x ≤ D * (ν ^ (-a) * d + ν ^ (-f) * H) := by
  unfold viscousSize at hx
  rw [mul_add, ← mul_assoc (D * _), mul_assoc D _ (ν ^ _), ← Real.rpow_add hn,
    show -a + -(1/2:ℝ) = -f by linarith only [haf],mul_assoc,mul_assoc D] at hx
  exact hx.trans_eq (mul_add _ _ _).symm

section
variable {Lz ν μ D K : ℝ} {u₀ : Space3 → Space3}

theorem rough_transfer (hL : 0 < Lz) (hn : 0 < ν)
    (fac : TwoFactors Lz ν K) (est : ResponseEstimates Lz ν μ K D) :
    JointTransfer roughViscous Lz ν (c0Const*ν) D (normH1Pipe Lz u₀) u₀ := by
  intro Tmax u P sol T ht
  obtain ⟨h₀,h₁⟩ := est.slow fac sol (driven_self sol) ht
  exact ⟨slow_combined hn (by norm_num [roughViscous]) h₀,
    slow_combined hn (by norm_num [roughViscous]) h₁⟩

theorem smooth_fast_transfer (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (reg : LinearRegularity Lz) (hn : 0 < ν)
    (est : ResponseEstimates Lz ν μ K D) (h3 : InH3Pipe Lz u₀) (hu : InH10SigmaPipeR Lz u₀) :
    JointTransfer smoothFast Lz ν μ (2*D) (normH3Pipe Lz u₀) u₀ := by
  intro Tmax u P sol
  obtain ⟨v,Q,hv⟩ := reg ν hn u₀ h3 hu Tmax sol.1
  have hd := joint_difference hL hn sol hv
  have hm := (mul_nonneg (c0Const_pos_and_lt HL).1.le hn.le).trans est.margin
  intro T ht
  obtain ⟨hx,hy⟩ := joint_triangle hL hn hm sol hv hd ht
  obtain ⟨ha,hb⟩ := est.data h3 hv ht
  obtain ⟨hc,he⟩ := est.fast sol hd ht
  exact ⟨add_responses hn hx ha hc,add_responses hn hy hb he⟩

theorem smooth_slow_transfer (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (reg : LinearRegularity Lz) (hn : 0 < ν)
    (fac : TwoFactors Lz ν K) (est : ResponseEstimates Lz ν μ K D)
    (h3 : InH3Pipe Lz u₀) (hu : InH10SigmaPipeR Lz u₀) :
    JointTransfer smoothViscous Lz ν (c0Const*ν) (2*D) (normH3Pipe Lz u₀) u₀ := by
  intro Tmax u P sol
  obtain ⟨v,Q,hv⟩ := reg ν hn u₀ h3 hu Tmax sol.1
  have hd := joint_difference hL hn sol hv
  have hm := mul_nonneg (c0Const_pos_and_lt HL).1.le hn.le
  intro T ht
  obtain ⟨hx,hy⟩ := joint_triangle hL hn hm sol hv hd ht
  obtain ⟨ha,hb⟩ := est.data h3 hv ht
  obtain ⟨ha',hb'⟩ := joint_driven_weight hL hn hm est.margin hv ht
  have hforced := est.slow fac sol hd ht
  dsimp only at hforced
  rw [Driven.zero_h1 hL] at hforced
  have hc := slow_source (f := 3/2) hn (by norm_num : (1:ℝ) + 1/2 = 3/2) hforced.1
  have he := slow_source (f := 13/6) hn (by norm_num : (5/3:ℝ) + 1/2 = 13/6) hforced.2
  exact ⟨add_responses hn hx (ha'.trans ha) hc,add_responses hn hy (hb'.trans hb) he⟩

end

theorem viscous_transfers (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (factors : ViscousFactors Lz) :
    RoughLinear Lz ∧ (LinearRegularity Lz → SmoothLinear cwz Lz) := by
  obtain ⟨ν₀,K,hν₀,hK,hfac⟩ := factors
  obtain ⟨D,hD,hest⟩ := response_estimates cwz hL HL hK
  have hn := nu0Of_pos_and_lt_one cwz hL HL
  let ε := min ν₀ (nu0Of cwz Lz)
  have he : 0 < ε := lt_min hν₀ hn.1
  have he' : ε < 1 := (min_le_right _ _).trans_lt hn.2
  constructor
  · refine ⟨ε,D,he,he',zero_le_one.trans hD,?_⟩
    intro ν hν hv u₀ _
    exact rough_transfer hL hν (hfac ν hν (hv.trans (min_le_left _ _)))
      (hest ν hν (hv.trans (min_le_right _ _)))
  intro reg
  refine ⟨ε,2*D,he,he',by linarith only [hD],?_⟩
  intro ν hν hv
  have est := hest ν hν (hv.trans (min_le_right _ _))
  have fac : TwoFactors Lz ν K := hfac ν hν (hv.trans (min_le_left _ _))
  exact ⟨est.margin, fun _ h3 hu =>
    ⟨smooth_slow_transfer hL HL reg hν fac est h3 hu, smooth_fast_transfer hL HL reg hν est h3 hu⟩⟩

/-- The small-data fast case does not use the viscous two-factor lemma. -/
theorem smooth_fast_global (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (loc : LocalTheory Lz) (reg : LinearRegularity Lz) :
    ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ u₀ : Space3 → Space3, InH3Pipe Lz u₀ → InH10SigmaPipeR Lz u₀ →
    normH3Pipe Lz u₀ ≤ ε * ν ^ (25/6:ℝ) →
    ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
      JointUnique Lz ν u₀ u ∧ ∀ t ≥ 0,
        JointPoint smoothFast Lz ν (muOf cwz Lz ν) C (normH3Pipe Lz u₀) u t := by
  obtain ⟨D,hD,hest⟩ := response_estimates cwz hL HL le_rfl
  have hn := nu0Of_pos_and_lt_one cwz hL HL
  have hc := jointCost_one hL HL (2*D)
  refine ⟨_,_,_,hn.1,hn.2,jointSmall_pos hc (δ_low_pos Lz hL HL),jointOut_pos (Lz := Lz) hc,?_⟩
  intro ν hν hv u₀ h3 hu hsmall
  have est := hest ν hν hv
  have hd : normH1Pipe Lz u₀ ≤ normH3Pipe Lz u₀ :=
    (normH1Pipe_le_normH2Pipe _).trans (normH2Pipe_le_normH3Pipe _)
  obtain ⟨u,P,hg,hq,_,hp⟩ := joint_global (p := smoothFast) hL HL loc hν (hv.trans hn.2.le)
    est.margin (by linarith only [hD] : 0 ≤ 2*D) hu hd hsmall
    (smooth_fast_transfer hL HL reg hν est h3 hu)
  exact ⟨u,P,hg,hq,hp⟩

end PipePoiseuille
