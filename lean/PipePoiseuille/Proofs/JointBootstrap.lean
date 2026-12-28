-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointPhysical
public import PipePoiseuille.Proofs.JointRegime
public import PipePoiseuille.Proofs.JointAlgebra

/-! The joint continuation argument for the three larger-data estimates. The only linear estimates used here are displayed in JointLinear. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


def jointCost (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) (D : ℝ) : ℝ :=
  max 1 (max (2*D) (C_low Lz hL HL))

lemma jointCost_one {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) (D : ℝ) :
    1 ≤ jointCost Lz hL HL D := le_max_left _ _

lemma jointCost_le_cube {C : ℝ} (hC : 1 ≤ C) : C ≤ 2*C^3 := by
  linarith only [le_self_pow₀ hC (by decide : (3 : ℕ) ≠ 0), hC]

def jointForce (C ν k A : ℝ) : ℝ := 5 * C^5 * ν^(-k) * A^2

def JointBounds (p : JointRegime) (Lz ν σ C A : ℝ) (u : RealFlow) (T : ℝ) : Prop :=
  jointE0 Lz ν σ u T ≤ C * ν ^ (-p.a₀) * A ∧
  jointE1 Lz ν σ u T ≤ C * ν ^ (-p.a₁) * A ∧
  zeroRollEnergy Lz ν c0Const u T ≤ 2*C^3*A ∧
  zeroStreakEnergy Lz ν c0Const u T ≤ 2*C^3*ν^(-(1:ℝ))*A ∧
  lowForcingNorm Lz σ u T ≤ jointForce C ν p.k A

section
variable {Lz ν σ Tmax D d A : ℝ} {p : JointRegime} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}

theorem joint_step (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    (hD : 0 ≤ D) (hd : normH1Pipe Lz u₀ ≤ d) (ha : d ≤ A)
    (hsmall : A ≤ jointSmall (jointCost Lz hL HL D) (δ_low Lz hL HL) * ν ^ p.b)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (lin : JointLinear p Lz ν σ D d u Tmax)
    {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hfor : lowForcingNorm Lz σ u T ≤ 2 * jointForce (jointCost Lz hL HL D) ν p.k A)
    (hr : zeroRollEnergy Lz ν c0Const u T ≤ δ_low Lz hL HL * ν) :
    JointBounds p Lz ν σ (jointCost Lz hL HL D) A u T := by
  let C := jointCost Lz hL HL D
  have hc : 1 ≤ C := jointCost_one hL HL D
  have hDC : 2*D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCL : C_low Lz hL HL ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hd₀ := normH1Pipe_nonneg Lz u₀
  have hA := (hd₀.trans hd).trans ha
  obtain ⟨hs₀, hs₁, _⟩ := jointSmall_bounds (p := p) hn hn1 hc (δ_low_pos Lz hL HL) hsmall
  obtain ⟨e₀,e₁⟩ := lin T ht
  have b₀ := e₀.trans (joint_gain hn hn1 hc hD hDC hA ha p.gain₀ hs₁ hfor)
  have b₁ := e₁.trans (joint_gain hn hn1 hc hD hDC hA ha p.gain₁ hs₁ hfor)
  obtain ⟨r,z,f⟩ := joint_physical hL HL hn hn1 hs sol ht hr
  have hn₀ : 0 ≤ jointE0 Lz ν σ u T := Real.sqrt_nonneg _
  have hn₁ : 0 ≤ jointE1 Lz ν σ u T := Real.sqrt_nonneg _
  have hr₀ := zeroRollEnergy_nonneg Lz ν c0Const u T
  have hz₀ := zeroStreakEnergy_nonneg Lz ν c0Const u T
  refine ⟨b₀, b₁, joint_algebra hn hn1 hd₀ (hd.trans ha) hc hn₀ hn₁ hr₀ hz₀
    p.high p.cost hs₀ b₀ b₁ ?_ ?_ ?_⟩
  · exact r.trans (mul_le_mul_of_nonneg_right hCL (by positivity))
  · exact z.trans (mul_le_mul_of_nonneg_right hCL (by positivity))
  · exact f.trans (mul_le_mul_of_nonneg_right hCL (by positivity))

theorem joint_bootstrap (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    (hD : 0 ≤ D) (hd : normH1Pipe Lz u₀ ≤ d) (ha : d ≤ A) (hA : 0 < A)
    (hsmall : A ≤ jointSmall (jointCost Lz hL HL D) (δ_low Lz hL HL) * ν ^ p.b)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (lin : JointLinear p Lz ν σ D d u Tmax) :
    ∀ T ∈ Ioo (0 : ℝ) Tmax, JointBounds p Lz ν σ (jointCost Lz hL HL D) A u T := by
  let C := jointCost Lz hL HL D
  let η := δ_low Lz hL HL
  let X := lowForcingNorm Lz σ u
  let R := zeroRollEnergy Lz ν c0Const u
  let B := jointForce C ν p.k A
  have hc : 1 ≤ C := jointCost_one hL HL D
  have hc' : 0 < C := one_pos.trans_le hc
  have he : 0 < η := δ_low_pos Lz hL HL
  have hb : 0 < B := by unfold B jointForce; positivity
  have hCL : C_low Lz hL HL ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hinit := joint_initial hL HL hn hn1 hs sol
  have hsmallR := (jointSmall_bounds (p := p) hn hn1 hc he hsmall).2.2
  have hinit' : R 0 ≤ η*ν/2 :=
    hinit.trans ((mul_le_mul (hCL.trans (jointCost_le_cube hc)) (hd.trans ha)
      (normH1Pipe_nonneg Lz u₀) (by positivity)).trans hsmallR)
  have hc₀ := (c0Const_pos_and_lt HL).1.le
  have hxc : ContinuousOn X (Ico 0 Tmax) :=
    lowForcingNorm_continuousOn hL ((mul_nonneg hc₀ hn.le).trans hs) sol
  have hrc : ContinuousOn R (Ico 0 Tmax) := (zeroRollEnergy_properties hL hn hc₀ sol).1
  have hlim : ∀ T ∈ Ico (0 : ℝ) Tmax, X T ≤ 2 * B ∧ R T ≤ 2 * (η*ν/2) := by
    apply continuity_bootstrap_coupled sol.1 hb (by positivity) hxc hrc
    · unfold X
      rw [lowForcingNorm_zero]
      positivity
    · exact hinit'.trans_lt (by linarith only [mul_pos he hn])
    intro T ht hprev
    obtain ⟨hx, hr⟩ := hprev T ⟨ht.1.le, le_rfl⟩
    rw [show 2 * (η*ν/2) = η*ν by ring] at hr
    obtain ⟨_,_,hr',_,hx'⟩ := joint_step hL HL hn hn1 hs hD hd ha hsmall sol lin ht hx hr
    exact ⟨hx'.trans (by change B ≤ _; linarith only [hb]),
      (hr'.trans hsmallR).trans (by change η*ν/2 ≤ _; linarith only [mul_pos he hn])⟩
  intro T ht
  obtain ⟨hx,hr⟩ := hlim T ⟨ht.1.le, ht.2⟩
  apply joint_step hL HL hn hn1 hs hD hd ha hsmall sol lin ht hx
  exact hr.trans_eq (by unfold η; ring)

end

end PipePoiseuille
