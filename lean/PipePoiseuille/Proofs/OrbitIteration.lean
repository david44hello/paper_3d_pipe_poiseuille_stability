-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.OrbitBounds
public import PipePoiseuille.Proofs.TimeImprovement

/-!
# Semigroup decay directly from uniform resolvent bounds
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

/-- Restart the given strong solution at an arbitrary nonnegative time. -/
lemma restart {Lz ν : ℝ} {u₀ : Space3 → Space3C} {u : ℝ → Space3 → Space3C}
    (hu : IsSemigroupSol Lz ν u₀ u) {r : ℝ} (hr : 0 ≤ r) :
    IsSemigroupSol Lz ν (u r) (fun t => u (r+t)) := by
  refine ⟨fun t ht => hu.1 _ (add_nonneg hr ht),by simp,?_,?_⟩
  · intro t ht ε hε
    obtain ⟨δ,hδ,hd⟩ := hu.2.2.1 _ (add_nonneg hr ht) ε hε
    refine ⟨δ,hδ,fun a ha h => hd _ (add_nonneg hr ha) ?_⟩
    rwa [add_sub_add_left_eq_sub]
  intro t ht
  obtain ⟨hd,v,p,hv,hp,hper,hdv,he⟩ := hu.2.2.2 _ (add_pos_of_nonneg_of_pos hr ht)
  refine ⟨hd,v,p,hv,hp,hper,?_,he⟩
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := hdv ε hε
  refine ⟨δ,hδ,fun a ha haδ ht' => ?_⟩
  simpa only [add_assoc] using hh a ha haδ (show 0 ≤ r+t+a by rw [add_assoc]; exact add_nonneg hr ht')

/-- A qualitative bound uniform in time, with no prescribed prefactor. -/
def OrbitRate (Lz ν q : ℝ) : Prop :=
  ∀ (u₀ : Space3 → Space3C) (u : ℝ → Space3 → Space3C),
    InHPipeC Lz u₀ → IsSemigroupSol Lz ν u₀ u →
    ∃ C : ℝ, ∀ t, 0 ≤ t → normL2Pipe Lz (u t) ≤ C * Real.exp (-q * t)

/-- Uniform L² transfer gains a fixed amount in the exponential weight.
The initial bound comes from the kinetic energy, so this argument does
not require an identification of the spectral and growth bounds. -/
theorem faster_rate {Lz ν μ M N : ℝ} {hL : 0 < Lz}
    (H : LinearInputs Lz hL) (hν : 0 < ν)
    (hres : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re →
      InHPipeC Lz g → IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2) : OrbitRate Lz ν (μ + rateStep M) := by
  refine rate_iteration (P := OrbitRate Lz ν) (rateStep_pos M) hμ ?_ ?_
  · intro u₀ u h₀ hu
    refine ⟨normL2Pipe Lz u₀, fun t ht => ?_⟩
    rw [neg_neg,one_mul,mul_comm]
    exact orbit_growth (orbit_energy hL) hν h₀ hu t ht
  intro q ρ hq hρ hgap u₀ u _ hu
  let V := fun t => normL2Pipe Lz (u t)
  have hg (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : V (s+t) ≤ Real.exp t * V s :=
    orbit_growth (orbit_energy hL) hν (hu.1 s hs) (restart hu hs) t ht
  have hd (s : ℝ) (hs : 0 ≤ s) : ∃ r : ℝ, 1 ≤ r ∧ r ≤ dropTime M ∧
      Real.exp ((ρ + rateStep M) * r) * V (s+r) ≤ V s := by
    have h := restart hu hs
    obtain ⟨g,w,_,_,hi,hj,hf⟩ := orbit_signals H hν h hres (hq _ _ (hu.1 s hs) h) hρ hgap
    obtain ⟨r,hr,hT,hhalf⟩ := half_time (U := fun t => V (s+t)) (a := V s) (M := M)
      (hρ.trans hμ1) ENNReal.toReal_nonneg (fun t ht => hg s t hs ht)
      g w hi (hj.mono (fun _ hx ht => (hx ht).1)) (hf.mono (fun _ hx => hx.1))
    exact ⟨r,hr,hT,gain_step (U := fun t => V (s+t)) hhalf hT ENNReal.toReal_nonneg⟩
  exact ⟨_,propagate_drop (dropTime_one M).le (fun _ _ => ENNReal.toReal_nonneg) hg hd⟩

/-- Theorem 3.6(ii), for any strong orbit. The growth estimate, faster
decay needed for Fourier integration, and both Plancherel transfers are
deductions from the equation and the two static bounds. -/
theorem orbit_transfer {Lz ν μ M N : ℝ} {hL : 0 < Lz}
    (H : LinearInputs Lz hL) (hν : 0 < ν)
    {u₀ : Space3 → Space3C} {u : ℝ → Space3 → Space3C}
    (hu : IsSemigroupSol Lz ν u₀ u)
    (hres : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re →
      InHPipeC Lz g → IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2) (h₀ : InHPipeC Lz u₀)
    (T : ℝ) (hT : 0 ≤ T) :
    (Real.exp (μ * T) * normL2Pipe Lz (u T)) ^ 2 ≤
      cutoffConstant * (1 + μ * M ^ 2 + N ^ 2) * normL2Pipe Lz u₀ ^ 2 := by
  have hq := faster_rate H hν hres hμ hμ1 u₀ u h₀ hu
  exact orbit_graph_transfer H hν hu hres hq (lt_add_of_pos_right _ (rateStep_pos M))
    hμ hμ1 h₀ T hT

end PipePoiseuille
