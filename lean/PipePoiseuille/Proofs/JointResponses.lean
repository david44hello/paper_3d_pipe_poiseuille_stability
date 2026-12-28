-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ViscousDriven
public import PipePoiseuille.Proofs.ViscousPoincare
public import PipePoiseuille.Proofs.DrivenSmooth

/-! Combining the proven resolvent estimates with the driven energy estimates. The viscous two-factor estimate is needed only for the slow rate. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


open Driven

/-- The three response bounds on a fixed viscosity slice. -/
structure ResponseEstimates (Lz ν μ K D : ℝ) : Prop where
  margin : c0Const * ν ≤ μ
  data : ∀ {Tmax T : ℝ} {u₀ : Space3 → Space3} {v : RealFlow} {P : ℝ → Space3 → ℝ},
    InH3Pipe Lz u₀ → DrivenOn 0 Lz ν u₀ Tmax v P → T ∈ Ioo (0 : ℝ) Tmax →
    jointE0 Lz ν μ v T ≤ D * ν ^ (-(5/8:ℝ)) * normH3Pipe Lz u₀ ∧
    jointE1 Lz ν μ v T ≤ D * ν ^ (-(5/4:ℝ)) * normH3Pipe Lz u₀
  fast : ∀ {Tmax T : ℝ} {u₀ : Space3 → Space3} {u v : RealFlow} {P Q : ℝ → Space3 → ℝ},
    IsStrongPertNSSolOn Lz ν u₀ Tmax u P → DrivenOn u Lz ν 0 Tmax v Q → T ∈ Ioo (0 : ℝ) Tmax →
    jointE0 Lz ν μ v T ≤ D * ν ^ (-(33/16:ℝ)) * lowForcingNorm Lz μ u T ∧
    jointE1 Lz ν μ v T ≤ D * ν ^ (-(131/48:ℝ)) * lowForcingNorm Lz μ u T
  slow : TwoFactors Lz ν K →
    ∀ {Tmax T : ℝ} {u₀ v₀ : Space3 → Space3} {u v : RealFlow} {P Q : ℝ → Space3 → ℝ},
    IsStrongPertNSSolOn Lz ν u₀ Tmax u P → DrivenOn u Lz ν v₀ Tmax v Q → T ∈ Ioo (0 : ℝ) Tmax →
    let A := viscousSize ν (normH1Pipe Lz v₀) (lowForcingNorm Lz (c0Const*ν) u T)
    jointE0 Lz ν (c0Const*ν) v T ≤ D * ν ^ (-(1:ℝ)) * A ∧
    jointE1 Lz ν (c0Const*ν) v T ≤ D * ν ^ (-(5/3:ℝ)) * A

set_option maxHeartbeats 1200000 in
theorem response_estimates (hCWZ : CWZ2023Inputs) {Lz K : ℝ} (hLz : 0 < Lz)
    (HL : LinearInputs Lz hLz) (hK : 1 ≤ K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ν : ℝ, 0 < ν → ν ≤ nu0Of hCWZ Lz →
      ResponseEstimates Lz ν (muOf hCWZ Lz ν) K D := by
  obtain ⟨C_lin,hClin,hThm11⟩ := theorem_1_1_at_cStar hCWZ Lz hLz HL
  let Ds := smoothCost hCWZ Lz hLz HL C_lin
  let Df := fastCost hCWZ Lz hLz HL C_lin
  let Dv := viscousCost (stokesConst Lz hLz HL) K
  let D := max (max 1 Ds) (max Df Dv)
  have hs : Ds ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hf : Df ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hv : Dv ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro ν hν0 hν_le
  have hν1 := (hν_le.trans_lt (nu0Of_pos_and_lt_one hCWZ hLz HL).2).le
  let μ := muOf hCWZ Lz ν
  let σ := c0Const * ν
  have hσ : 0 < σ := mul_pos (c0Const_pos_and_lt HL).1 hν0
  have hσμ : σ ≤ μ := (nu0_properties hCWZ hLz HL hν0 hν_le (l := 2 * Real.pi / Lz)
    (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hLz)])).2.2.2.1
  have hker2 : ∀ (s : ℂ), -2 * muOf hCWZ Lz ν ≤ s.re → ∀ (v : Space3 → Space3C),
      IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0 :=
    fun s hs v hv => lemma_3_4_spectral_margin hCWZ hLz HL hν0 hν_le s hs v hv
  have hres1 : H2Resolvent Lz ν (muOf hCWZ Lz ν)
      (C_lin * ν ^ (-(5 / 8 : ℝ))) (C_lin * ν ^ (-(27 / 32 : ℝ)))
      (C_lin * ν ^ (-(5 / 4 : ℝ))) (C_lin * ν ^ (-(17 / 16 : ℝ))) := by
    intro s f v hs hf hax hv
    obtain ⟨b1, b2, _, _, b5, cross⟩ := ((hThm11 ν hν0 hν_le).1 s f hs hf hax).2 v hv
    exact ⟨b1, b2, b5, cross⟩
  have hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -muOf hCWZ Lz ν ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ C_lin * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ C_lin * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g := fun s g v hs hg hv =>
    ((hThm11 ν hν0 hν_le).2.1 s g hs hg).2 v hv
  have mono {a b z x : ℝ} (h : a ≤ b) (hz : 0 ≤ z) (hx : 0 ≤ x) :
      a * z * x ≤ b * z * x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hz) hx
  refine ⟨hσμ, ?_, ?_, ?_⟩
  · intro Tmax T u₀ v P h3 hsol ht
    have he := smooth_energy hCWZ hLz HL hν0 hν_le hClin hker2 hres1 hres2 h3 hsol ht
    have ha := normH3Pipe_nonneg Lz u₀
    exact ⟨he.1.trans (mono hs (by positivity) ha),he.2.trans (mono hs (by positivity) ha)⟩
  · intro Tmax T u₀ u v P Q sol hsol ht
    obtain ⟨F, p, q, r, hF, hp⟩ := joint_slices hLz hν0 (hσ.le.trans hσμ) sol ht
    have he := fast_energy hCWZ hLz HL hν0 hν_le hClin hker2 hres2 hsol sol.2.2.2.2.2.2.1.1 ht hF hp
    dsimp only at he
    rw [zero_h1 hLz, zero_add] at he
    have ha := lowForcingNorm_nonneg Lz μ u T
    exact ⟨he.1.trans (mono hf (by positivity) ha),he.2.trans (mono hf (by positivity) ha)⟩
  · intro hfac Tmax T u₀ v₀ u v P Q sol hsol ht A
    obtain ⟨F, p, q, r, hF, hp⟩ := joint_slices hLz hν0 hσ.le sol ht
    have he := viscous_energy hLz HL hν0 hν1 hK hfac
      (fun s g w hl => hres2 s g w ((neg_le_neg hσμ).trans hl)) hsol sol.2.2.2.2.2.2.1.1
      ht hF hp (viscous_poincare hLz hsol ht)
    have ha : 0 ≤ A := add_nonneg (normH1Pipe_nonneg _ _) (mul_nonneg (by positivity)
      (lowForcingNorm_nonneg _ _ _ _))
    exact ⟨he.1.trans (mono hv (by positivity) ha),he.2.trans (mono hv (by positivity) ha)⟩

end PipePoiseuille
