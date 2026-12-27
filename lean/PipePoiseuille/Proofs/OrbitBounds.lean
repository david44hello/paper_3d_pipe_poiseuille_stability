-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.GraphTransfer
public import PipePoiseuille.Proofs.PipeGraph

/-!
# The weighted Plancherel estimate for the physical orbit
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma input_signal_norm {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (μ : ℝ) (U : ℝ → E) :
    ‖startSignal μ U t‖ = Real.exp (μ * t) * ‖U t‖ := by
  rw [startSignal,indicator_of_mem ht,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma tail_signal_norm {t : ℝ} (ht : 1 ≤ t) (μ : ℝ) (U : ℝ → E) (P : E →L[ℂ] F) :
    ‖rampSignal μ U t‖ = Real.exp (μ * t) * ‖U t‖ ∧
    ‖P (rampSignal μ U t)‖ = Real.exp (μ * t) * ‖P (U t)‖ := by
  rw [rampSignal,indicator_of_mem (mem_Ioi.mpr (zero_lt_one.trans_le ht)),min_eq_right ht,
    one_smul,P.map_smul_of_tower,norm_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ⟨rfl,rfl⟩

end

theorem orbit_signals {Lz ν μ M N : ℝ} {hL : 0 < Lz}
    (H : LinearInputs Lz hL) (hν : 0 < ν)
    {u₀ : Space3 → Space3C} {u : ℝ → Space3 → Space3C}
    (hu : IsSemigroupSol Lz ν u₀ u)
    (hres : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re →
      InHPipeC Lz g → IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    {q : ℝ} (hq : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      normL2Pipe Lz (u t) ≤ C * Real.exp (-q * t))
    {ρ : ℝ} (hρ : ρ ≤ μ) (hgap : ρ < q) :
    ∃ (g w : TimeSignal (PipeVelocity Lz)) (r z : TimeSignal (PipeScalar Lz)),
      (∀ᵐ t : ℝ, ‖g t‖ = (Ioc (0 : ℝ) 1).indicator
        (fun s => Real.exp (ρ * s) * normL2Pipe Lz (u s)) t) ∧
      (∀ᵐ t : ℝ, 1 ≤ t → ‖w t‖ = Real.exp (ρ * t) * normL2Pipe Lz (u t) ∧
        ‖r t‖ = Real.exp (ρ * t) * normL2Pipe Lz (compR_C (u t)) ∧
        ‖z t‖ = Real.exp (ρ * t) * normL2Pipe Lz (compZ_C (u t))) ∧
      (∀ᵐ ξ : ℝ, ‖(𝓕 w) ξ‖ ≤ M * ‖(𝓕 g) ξ‖ ∧
        ‖(𝓕 r) ξ‖ + ‖(𝓕 z) ξ‖ ≤ N * ‖(𝓕 g) ξ‖) := by
  obtain ⟨U,hU,hc⟩ := lift_orbit hu
  obtain ⟨C,hb⟩ := hq
  obtain ⟨R,hr⟩ := radial_map Lz
  obtain ⟨Z,hz⟩ := axial_map Lz
  have hdec (r : ℝ) (hr' : 0 ≤ r) : ‖U r‖ ≤ C * Real.exp (-q * r) := by
    rw [pipe_norm_ae (hU r hr')]
    exact hb r hr'
  have hs (ξ : ℝ) : ∃ S : Submodule ℂ (PipeVelocity Lz × PipeVelocity Lz),
      (∀ r : ℝ, 0 < r → ∃ D, HasDerivAt U D r ∧ (verticalLine ρ ξ • U r - D, U r) ∈ S) ∧
      ∀ p ∈ S, ‖p.2‖ ≤ M * ‖p.1‖ ∧ ‖R p.2‖ + ‖Z p.2‖ ≤ N * ‖p.1‖ := by
    have hp := strong_resolvent_pair hu hU (verticalLine ρ ξ)
    obtain ⟨D,_,h₁⟩ := hp 1 zero_lt_one
    refine ⟨resolventGraph hL h₁,hp,fun p h => ?_⟩
    exact ResolventPair.estimate H hν hr hz
      (fun g v => hres (verticalLine ρ ξ) g v (by simpa [verticalLine] using hρ)) h
  obtain ⟨g,w,r,z,htime,hfreq⟩ := graph_signals R Z hc hgap hdec hs
  refine ⟨g,w,r,z,?_,?_,hfreq⟩
  · filter_upwards [htime] with t ht
    rw [ht.1]
    by_cases hm : t ∈ Ioc (0 : ℝ) 1
    · rw [input_signal_norm hm,indicator_of_mem hm,
        pipe_norm_ae (hU t hm.1.le)]
    simp [startSignal,hm]
  · filter_upwards [htime] with t ht ht1
    have ht0 := zero_lt_one.trans_le ht1
    obtain ⟨hw,hr'⟩ := tail_signal_norm ht1 ρ U R
    have hz' := (tail_signal_norm ht1 ρ U Z).2
    have he := hU t ht0.le
    rw [ht.2.1,ht.2.2.1,ht.2.2.2,hw,hr',hz',pipe_norm_ae he,
      pipe_norm_ae (hr _ _ he),pipe_norm_ae (hz _ _ he)]
    exact ⟨rfl,rfl,rfl⟩

/-- Controlled energy with the endpoint weight once faster decay is known. -/
theorem orbit_graph_transfer {Lz ν μ M N : ℝ} {hL : 0 < Lz}
    (H : LinearInputs Lz hL) (hν : 0 < ν)
    {u₀ : Space3 → Space3C} {u : ℝ → Space3 → Space3C}
    (hu : IsSemigroupSol Lz ν u₀ u)
    (hres : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re →
      InHPipeC Lz g → IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    {q : ℝ} (hq : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      normL2Pipe Lz (u t) ≤ C * Real.exp (-q * t)) (hgap : μ < q)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2) (h₀ : InHPipeC Lz u₀)
    (T : ℝ) (hT : 0 ≤ T) :
    (Real.exp (μ * T) * normL2Pipe Lz (u T)) ^ 2 ≤
      cutoffConstant * (1 + μ * M ^ 2 + N ^ 2) * normL2Pipe Lz u₀ ^ 2 := by
  obtain ⟨g,w,r,z,hg,hw,hfreq⟩ := orbit_signals H hν hu hres hq le_rfl hgap
  exact cutoff_pointwise (fun t => normL2Pipe Lz (u t))
    (fun t => normL2Pipe Lz (compR_C (u t))) (fun t => normL2Pipe Lz (compZ_C (u t)))
    hμ.le hμ1 ENNReal.toReal_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    (orbit_growth (orbit_energy hL) hν h₀ hu)
    (orbit_energy_deriv (orbit_energy hL) hν h₀ hu) g w r z hg hw hfreq T hT

end PipePoiseuille
