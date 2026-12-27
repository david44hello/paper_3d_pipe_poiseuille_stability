-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighJetSup
public import PipePoiseuille.Proofs.HighJetTime

/-!
# Continuous forcing signals for the high estimates
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set

private lemma high_interval_signals {Lz ν μ c0 T Tmax C δ p q r : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hi : HighInterval Lz ν μ c0 T Tmax C δ u₀ u P p q r) :
    ∃ (F : TimeL2 (PipeJet Lz)) (dF : TimeL2 (PipeSlice Lz)),
      jetSlices Lz T (forcingField Lz μ u) F dF ∧ p = ‖F‖ ∧ q = ‖dF‖ ∧
        r = (eLpNormEssSup (fun t => F t none) volume).toReal := by
  rcases hi with ⟨_, _, _, _, _, _, _, _, _, F, _, hp, _, _, _, _, _, _, hu, _⟩
  rcases hu with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dF, hj,
    _, _, _, _, _, _, _, _, _, _, _, _, hq, hr, _⟩
  exact ⟨F, dF, hj, hp, hq, hr⟩

/-- Choose continuous forcing norms that realize the interval estimates simultaneously. -/
theorem high_signal_build {Lz ν μ c0 Tmax C δ : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hi : ∀ T ∈ Ioo (0 : ℝ) Tmax, ∃ p q r : ℝ, HighInterval Lz ν μ c0 T Tmax C δ u₀ u P p q r) :
    ∃ p q r : ℝ → ℝ, ContinuousOn p (Ico 0 Tmax) ∧ ContinuousOn q (Ico 0 Tmax) ∧ ContinuousOn r (Ico 0 Tmax) ∧
      p 0 = 0 ∧ q 0 = 0 ∧ (∀ t ∈ Ico 0 Tmax, 0 ≤ p t ∧ 0 ≤ q t ∧ 0 ≤ r t) ∧
      ∀ T ∈ Ioo (0 : ℝ) Tmax, HighInterval Lz ν μ c0 T Tmax C δ u₀ u P (p T) (q T) (r T) := by
  have hh : ∀ T ∈ Ioo (0 : ℝ) Tmax, ∃ (F : TimeL2 (PipeJet Lz)) (dF : TimeL2 (PipeSlice Lz)),
      jetSlices Lz T (forcingField Lz μ u) F dF := by
    intro T hT
    obtain ⟨_, _, _, h⟩ := hi T hT
    obtain ⟨F, dF, hj, _⟩ := high_interval_signals h
    exact ⟨F, dF, hj⟩
  obtain ⟨p, q, hpc, hqc, hp0, hq0, hpq, ht⟩ := high_jet_time hh
  obtain ⟨r, hrc, hr, hsup⟩ := high_jet_sup hL hs hh
  refine ⟨p, q, r, hpc, hqc, hrc, hp0, hq0,
    fun t h => ⟨(hpq t h).1, (hpq t h).2, hr t h⟩, ?_⟩
  intro T hT
  obtain ⟨a, b, c, h⟩ := hi T hT
  obtain ⟨F, dF, hj, ha, hb, hc⟩ := high_interval_signals h
  obtain ⟨hp, hq⟩ := ht T hT F dF hj
  rw [hp.trans ha.symm, hq.trans hb.symm, (hsup T hT F dF hj).trans hc.symm]
  exact h

end PipePoiseuille
