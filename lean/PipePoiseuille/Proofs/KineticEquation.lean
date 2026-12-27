-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Energy
public import PipePoiseuille.Proofs.SlabGreen

/-!
# Kinetic identities for the solution and its derivatives

On positive subintervals all three tests satisfy the time integration
and periodic transport identities. The endpoint fields are evaluated
before passing to the initial time.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff Classical

def KineticEquation (law : ℝ → ℝ → SlabLaw) (ν μ : ℝ) : Prop :=
  ∀ ⦃i f v d l a r q h G⦄, law i f v d l a r q h G →
    (d - ν • l + a + q = μ • v + (2 : ℝ) • r + h) ∧
    inner ℝ d v = (f ^ 2 - i ^ 2) / 2 ∧ inner ℝ a v = 0 ∧
    inner ℝ l v = -‖G‖ ^ 2 ∧ inner ℝ q v = 0

theorem kinetic_equation {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T < Tmax) (dir : Option (ℝ × Space3)) (hdir : axialOrTemporal dir) :
    KineticEquation (kineticSlabLaw Lz μ T u P dir) ν μ := by
  intro i f v d l a r q h G htest
  let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
  let z := tested dir w
  let bounds := fun b c => 0 < b ∧ kineticTrace Lz b i z ∧ kineticTrace Lz c f z ∧
    KineticSpatial Lz μ b c w P dir
  refine ⟨physical_slab (μ := μ) hL hs hT dir bounds htest, ?_⟩
  obtain ⟨b,c,hb,hbc,hc,⟨hb',hi,hf,hsp⟩,hobs⟩ := htest
  obtain ⟨_,_,_,_,_,hreg,hjoint,heq⟩ := hs
  have hu : JointSmooth Tmax u := hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) open_sub_closed)
  have hw : ContDiffOn ℝ ∞ w (Tube Tmax) := (hu.sub (hu.mean Lz)).exp_weight μ
  have hz := tested_smooth hw dir
  have hp (t) (ht : t ∈ Ioo (0 : ℝ) Tmax) : IsAxialPeriodic Lz (fun x => w (t,x)) := by
    intro x
    dsimp only [w,fluctuation,nonZeroAxialR]
    rw [(hreg t ht.1 ht.2).2.1]
    rfl
  have hv : ∀ᵐ p : ℝ × Space3, if p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz then
      v p = z p ∧ d p = along Tdirection z p ∧ a p = poiseuilleV p.2 • along Zdirection z p
    else v p = 0 ∧ d p = 0 ∧ a p = 0 := by
    filter_upwards [hobs] with p hp
    split at hp
    · rename_i hpt
      simp only [hpt]
      have hy : p ∈ Tube Tmax := ⟨⟨hb.trans_lt hpt.1.1,hpt.1.2.trans (hc.trans_lt hT)⟩,hpt.2.1⟩
      exact ⟨hp.1.eq (observed_value hw hy) (EventuallyEq.rfl),observed_rate hw hy hp.2.1,
        observed_transport hw hy hdir hp.2.2.2.1⟩
    · rename_i hpt
      simp only [hpt, ↓reduceIte]
      exact ⟨hp.1,hp.2.1,hp.2.2.2.1⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨he,hint⟩ := slab_inner (b := b) (c := c) (Lz := Lz) (v := v) (d := d)
      (f := along Tdirection z) (g := z) (by
        filter_upwards [hv] with p hp
        split <;> rename_i hpt <;> simp only [hpt, ↓reduceIte] at hp <;> exact ⟨hp.2.1,hp.1⟩)
    rw [he,time_work hz hb' hbc (hc.trans_lt hT) hint hi.1 hf.1,hf.2,hi.2]
  · obtain ⟨he,hint⟩ := slab_inner (b := b) (c := c) (Lz := Lz) (v := v) (d := a)
      (f := fun p => poiseuilleV p.2 • along Zdirection z p) (g := z) (by
        filter_upwards [hv] with p hp
        split <;> rename_i hpt <;> simp only [hpt, ↓reduceIte] at hp <;> exact ⟨hp.2.2,hp.1⟩)
    exact he.trans (transport_work hL hz (fun _ ht => tested_periodic dir hp ht) hb (hc.trans hT.le) hint)
  · have hwall (t) (ht : t ∈ Ioo (0 : ℝ) Tmax) (x) (hx : radSq3 x = 1) : w (t,x) = 0 := by
      have hu₀ := (hreg t ht.1 ht.2).2.2.2.2
      have he (s) : u t (mkSpace3 (x 0) (x 1) s) = 0 := hu₀ _ hx
      simp [w,fluctuation,nonZeroAxialR,axialMeanR,hu₀ x hx,he]
    have hdiv (y) (hy : y ∈ Tube Tmax) : div3R (timeSlice w y.1) y.2 = 0 :=
      fluctuation_div hL (hu.spatial hy.1) (hreg _ hy.1.1 hy.1.2).2.1
        (fun _ hx => (heq _ hy.1.1 hy.1.2 _ hx).2) μ y.1 hy.2
    apply slab_green hL hb (hc.trans hT.le) hw hp hwall hdiv hdir hsp
    filter_upwards [hobs] with p hp
    split at hp
    · rename_i hpt
      simp only [hpt]
      exact ⟨hp.1,hp.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.2⟩
    · rename_i hpt
      simp only [hpt, ↓reduceIte]
      exact ⟨hp.1,hp.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.2⟩

end PipePoiseuille
