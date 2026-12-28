-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointGlobal

/-! Reduction of the two larger-data theorems to the specified linear estimates. These estimates are paper steps. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


/-- Theorem 1.4, using the same viscous rate as the axial mean. -/
def RoughConclusion (c : ℝ) (Lz : ℝ) : Prop :=
  ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
  ∀ u₀ : Space3 → Space3, InH10SigmaPipeR Lz u₀ →
    normH1Pipe Lz u₀ ≤ ε * ν ^ (4 : ℕ) →
    ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
      JointUnique Lz ν u₀ u ∧ ∀ t ≥ 0,
      normL2Pipe Lz (u t) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c*ν*t)) * normH1Pipe Lz u₀ ∧
      normH1Pipe Lz (u t) ≤ C * ν ^ (-(5/3 : ℝ)) * Real.exp (-(c*ν*t)) * normH1Pipe Lz u₀

/-- Theorem 1.5. One choice of constants and one solution for both conclusions. -/
def SmoothConclusion (cStar c₀ Lz : ℝ) : Prop :=
  ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
  let μ := cStar * (ν/Lz) ^ (1/2 : ℝ)
  ∀ u₀ : Space3 → Space3, InH3Pipe Lz u₀ → InH10SigmaPipeR Lz u₀ →
    normH3Pipe Lz u₀ ≤ ε * ν ^ (173/48 : ℝ) →
    ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
      JointUnique Lz ν u₀ u ∧
      (∀ t ≥ 0,
        normL2Pipe Lz (u t) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀ ∧
        normH1Pipe Lz (u t) ≤ C * ν ^ (-(5/4 : ℝ)) * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀) ∧
      (normH3Pipe Lz u₀ ≤ ε * ν ^ (25/6 : ℝ) → ∀ t ≥ 0,
        normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤
          C * ν ^ (-(5/8 : ℝ)) * Real.exp (-μ*t) * normH3Pipe Lz u₀ ∧
        normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤
          C * ν ^ (-(5/4 : ℝ)) * Real.exp (-μ*t) * normH3Pipe Lz u₀ ∧
        normH1Disk (zeroModeHoriz Lz (u t)) ≤
          C * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀ ∧
        normH1Disk (zeroModeAxial Lz (u t)) ≤
          C * ν ^ (-(1 : ℝ)) * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀)

def RoughLinear (Lz : ℝ) : Prop :=
  ∃ ν₀ D : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 ≤ D ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ u₀ : Space3 → Space3, InH10SigmaPipeR Lz u₀ →
    JointTransfer roughViscous Lz ν (c0Const*ν) D (normH1Pipe Lz u₀) u₀

def SmoothLinear (cwz : CWZ2023Inputs) (Lz : ℝ) : Prop :=
  ∃ ν₀ D : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 ≤ D ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → c0Const*ν ≤ muOf cwz Lz ν ∧
    ∀ u₀ : Space3 → Space3, InH3Pipe Lz u₀ → InH10SigmaPipeR Lz u₀ →
    JointTransfer smoothViscous Lz ν (c0Const*ν) D (normH3Pipe Lz u₀) u₀ ∧
    JointTransfer smoothFast Lz ν (muOf cwz Lz ν) D (normH3Pipe Lz u₀) u₀

lemma jointOut_pos {Lz C : ℝ} (hc : 1 ≤ C) : 0 < jointOut Lz C :=
  one_pos.trans_le (hc.trans ((jointCost_le_cube hc).trans (jointOut_ge hc)))

theorem rough_reduction {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (loc : LocalTheory Lz) (lin : RoughLinear Lz) : RoughConclusion c0Const Lz := by
  obtain ⟨ν₀,D,hn₀,hn₁,hD,hlin⟩ := lin
  let C := jointCost Lz hL HL D
  have hc : 1 ≤ C := jointCost_one hL HL D
  refine ⟨ν₀, jointSmall C (δ_low Lz hL HL), jointOut Lz C, hn₀, hn₁,
    jointSmall_pos hc (δ_low_pos Lz hL HL), jointOut_pos hc, ?_⟩
  intro ν hn hv u₀ hu hsmall
  have hs : normH1Pipe Lz u₀ ≤ jointSmall C (δ_low Lz hL HL) * ν ^ roughViscous.b := by
    simpa only [roughViscous, ← Real.rpow_natCast, Nat.cast_ofNat] using hsmall
  obtain ⟨u,P,hg,hq,_,hp⟩ := joint_global hL HL loc hn (hv.trans hn₁.le)
    le_rfl hD hu le_rfl hs (hlin ν hn hv u₀ hu)
  exact ⟨u,P,hg,hq,fun t ht => (hp t ht).2.2.2.2⟩

lemma fast_implies_smooth {ν ε d : ℝ} (hn : 0 < ν) (hn1 : ν ≤ 1) (he : 0 ≤ ε)
    (hd : d ≤ ε * ν ^ (25/6 : ℝ)) : d ≤ ε * ν ^ (173/48 : ℝ) :=
  hd.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hn hn1 (by norm_num)) he)

theorem smooth_reduction {cwz : CWZ2023Inputs} {Lz : ℝ} (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (loc : LocalTheory Lz) (lin : SmoothLinear cwz Lz) :
    SmoothConclusion (cStarOf cwz) c0Const Lz := by
  obtain ⟨ν₀,D,hn₀,hn₁,hD,hlin⟩ := lin
  let C := jointCost Lz hL HL D
  have hc : 1 ≤ C := jointCost_one hL HL D
  refine ⟨ν₀, jointSmall C (δ_low Lz hL HL), jointOut Lz C, hn₀, hn₁,
    jointSmall_pos hc (δ_low_pos Lz hL HL), jointOut_pos hc, ?_⟩
  intro ν hn hv μ u₀ hu₃ hu hsmall
  obtain ⟨hσ, hdata⟩ := hlin ν hn hv
  obtain ⟨lv,lf⟩ := hdata u₀ hu₃ hu
  have hd : normH1Pipe Lz u₀ ≤ normH3Pipe Lz u₀ :=
    (normH1Pipe_le_normH2Pipe _).trans (normH2Pipe_le_normH3Pipe _)
  have hn1 := hv.trans hn₁.le
  obtain ⟨u,P,hg,hq,_,hp⟩ := joint_global (p := smoothViscous) hL HL loc hn hn1
    le_rfl hD hu hd hsmall lv
  refine ⟨u,P,hg,hq,fun t ht => (hp t ht).2.2.2.2,?_⟩
  intro hf t ht
  have sol := hg (t+2) (by linarith)
  have hT : t+1 ∈ Ioo (0 : ℝ) (t+2) := ⟨by linarith, by linarith⟩
  have he := joint_energy (p := smoothFast) hL HL hn hn1 hσ hD hd hf sol (lf sol) hT
  have hp' := joint_decay hL HL hn hn1 hσ hc (normH3Pipe_nonneg Lz u₀) sol hT he
    (t := t) ⟨ht, by linarith⟩
  exact ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1⟩

/-- Conditional larger-data results. The two linear transfer hypotheses
are the additional obligations of the Appendix E proof. -/
theorem joint_theorems (cwz : CWZ2023Inputs) :
    ∃ cStar c₀ : ℝ, 0 < cStar ∧ 0 < c₀ ∧
    ∀ (Lz : ℝ) (hL : 0 < Lz) (_HL : LinearInputs Lz hL) (_loc : LocalTheory Lz),
      c₀ < 1/4 * lambda1Disk ∧
      (RoughLinear Lz → RoughConclusion c₀ Lz) ∧
      (SmoothLinear cwz Lz → SmoothConclusion cStar c₀ Lz) := by
  refine ⟨cStarOf cwz, 1/4, cStarOf_pos cwz, by norm_num, ?_⟩
  intro Lz hL HL loc
  have heq : c0Const = 1/4 := by
    unfold c0Const
    rw [min_eq_right (by linarith only [HL.lambda1_disk_gt])]
    ring
  refine ⟨by linarith only [HL.lambda1_disk_gt], ?_, ?_⟩
  · rw [← heq]; exact rough_reduction hL HL loc
  · rw [← heq]; exact smooth_reduction hL HL loc

end PipePoiseuille
