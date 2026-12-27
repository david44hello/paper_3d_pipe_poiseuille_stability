-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Semigroup
public import PipePoiseuille.Proofs.LaplaceLinear
public import PipePoiseuille.Proofs.OrbitDifference

/-!
# Realizing strong orbits on the state space
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

abbrev PipeState (Lz : ℝ) := ↥(stateSpace Lz)

variable {Lz ν μ C : ℝ}

lemma state_mem (hL : 0 < Lz) (X : PipeState Lz) : InHPipeC Lz X.val :=
  (state_iff hL (X := X.val) (f := X.val) (ae_of_all _ fun _ => rfl)).mp X.property

/-- A choice of strong solutions, with their L² representatives. -/
structure StrongFamily (Lz ν μ C : ℝ) where
  u : PipeState Lz → ℝ → Space3 → Space3C
  U : ℝ → PipeState Lz → PipeState Lz
  physical : ∀ X, IsSemigroupSol Lz ν X.val (u X)
  agrees : ∀ t, 0 ≤ t → ∀ X, ∀ᵐ x ∂pipeMeasure Lz, (U t X).val x = u X t x
  cont : ∀ X, ContinuousOn (fun t => (U t X).val) (Ici 0)
  bound : ∀ t, 0 ≤ t → ∀ X, ‖U t X‖ ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ*t) * ‖X‖

theorem strong_family (hL : 0 < Lz)
    (horb : ∀ u₀, InHPipeC Lz u₀ → ∃ u, IsSemigroupSol Lz ν u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → normL2Pipe Lz (u t) ≤ C * ν ^ (-(33 / 16 : ℝ)) *
        Real.exp (-μ * t) * normL2Pipe Lz u₀) : Nonempty (StrongFamily Lz ν μ C) := by
  choose u hu hb using fun X : PipeState Lz => horb X.val (state_mem hL X)
  choose V hv hc using fun X => lift_orbit (hu X)
  let W (t : ℝ) (X : PipeState Lz) : PipeState Lz := if h : 0 ≤ t then
    ⟨V X t,(state_iff hL (hv X t h)).2 ((hu X).1 t h)⟩ else 0
  have he (t : ℝ) (h : 0 ≤ t) (X : PipeState Lz) : (W t X).val = V X t := by
    simp [W,h]
  refine ⟨⟨u,W,hu,?_,?_,?_⟩⟩
  · intro t ht X
    rw [he t ht]
    exact hv X t ht
  · intro X
    exact (hc X).congr fun t ht => he t ht X
  intro t ht X
  change ‖(W t X).val‖ ≤ _ * ‖X.val‖
  rw [he t ht,pipe_norm_ae (hv X t ht),
    pipe_norm_ae (v := X.val) (f := X.val) (ae_of_all _ fun _ => rfl)]
  exact hb X t ht

namespace StrongFamily

variable (F : StrongFamily Lz ν μ C)

lemma initial (X : PipeState Lz) : F.U 0 X = X := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [F.agrees 0 le_rfl X,(F.physical X).2.1] with x hx hy using hx.trans hy

lemma compose (hL : 0 < Lz) (hν : 0 < ν) (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (X : PipeState Lz) : F.U (r+t) X = F.U r (F.U t X) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := restart (F.physical X) ht
  have h : IsSemigroupSol Lz ν (F.U t X).val (fun a => F.u X (t+a)) := by
    refine ⟨h₁,?_,h₃,h₄⟩
    filter_upwards [h₂,F.agrees t ht X] with x hx hy using hx.trans hy.symm
  have he := orbit_unique (orbit_energy hL) (difference_orbit hL) hν (state_mem hL _)
    h (F.physical (F.U t X)) r hr
  rw [add_comm]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [F.agrees _ (add_nonneg ht hr) X,he,F.agrees r hr (F.U t X)]
    with x hx hy hz using hx.trans (hy.trans hz.symm)

lemma laplace {hL : 0 < Lz} (H : LinearInputs Lz hL) (hν : 0 < ν)
    {s : ℂ} (hk : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    {R : PipeVelocity Lz →L[ℂ] PipeVelocity Lz} (hr : PhysicalInverse Lz ν s R)
    {q : ℝ} (hgap : -s.re < q) (hq : OrbitRate Lz ν q) (X : PipeState Lz) :
    LaplaceAt (fun t => (F.U t X).val) s (R X.val) := by
  obtain ⟨D,hD⟩ := hq _ _ (state_mem hL X) (F.physical X)
  have hb (t : ℝ) (ht : 0 ≤ t) : ‖(F.U t X).val‖ ≤ D * Real.exp (-q * t) := by
    rw [pipe_norm_ae (F.agrees _ ht _)]
    exact hD t ht
  have hi := F.cont X
  have he : R X.val = R (F.U 0 X).val := by rw [F.initial]
  rw [he]
  apply laplace_identity hi hb hgap
  intro t ht
  obtain ⟨A,ha,hg⟩ := strong_resolvent_pair (F.physical X) (fun r h => F.agrees r h X) s t ht
  exact ⟨A,ha,PhysicalInverse.on_graph H hν hr hk hg⟩

end StrongFamily

end PipePoiseuille
