-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Generator
public import PipePoiseuille.Proofs.ProjectedResolvent

/-!
# The operator semigroup, decay bound and Laplace representation on H
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν μ C : ℝ}

def ResolventControl (Lz ν μ C : ℝ) : Prop :=
  ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re →
    InHPipeC Lz g → IsResolventSol Lz ν s g v →
    normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤
      (C * ν ^ (-(33 / 16 : ℝ))) * normL2Pipe Lz g ∧
    normL2Pipe Lz v ≤ (C * ν ^ (-(37 / 16 : ℝ))) * normL2Pipe Lz g

lemma ResolventControl.kernel (hres : ResolventControl Lz ν μ C)
    (s : ℂ) (hs : -μ ≤ s.re) (v) (hv : IsResolventSol Lz ν s 0 v) :
    ∀ᵐ x ∂pipeMeasure Lz, v x = 0 := by
  have h0 : InHPipeC Lz 0 := ⟨⟨MemLp.zero,fun _ _ => by simp⟩,by simp [axialMeanC]⟩
  have h := (hres s 0 v hs h0 hv).2
  have hm := hv.2.1.1.1
  rw [← pipe_norm_ae hm.coeFn_toLp,show normL2Pipe Lz (0 : Space3 → Space3C) = 0 by
    simp [normL2Pipe,normLpPipe],mul_zero] at h
  have he : hm.toLp v = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  filter_upwards [hm.coeFn_toLp,Lp.coeFn_zero Space3C 2 (pipeMeasure Lz)] with x hx hz
  rw [← hx,he,hz,Pi.zero_apply]

theorem semigroup_bound {hL : 0 < Lz} (H : LinearInputs Lz hL) (hν : 0 < ν)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2) (hC : 0 < C) (hres : ResolventControl Lz ν μ C)
    (horb : ∀ u₀, InHPipeC Lz u₀ → ∃ u, IsSemigroupSol Lz ν u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → normL2Pipe Lz (u t) ≤ C * ν ^ (-(33 / 16 : ℝ)) *
        Real.exp (-μ * t) * normL2Pipe Lz u₀) :
    SemigroupBound Lz ν μ C := by
  obtain ⟨F⟩ := strong_family hL horb
  let M := C * ν ^ (-(37 / 16 : ℝ))
  let q := μ + rateStep M
  have hrate : OrbitRate Lz ν q := faster_rate H hν hres hμ hμ1
  have hgap (s : ℂ) (hs : -μ ≤ s.re) : -s.re < q :=
    lt_of_le_of_lt (by linarith only [hs]) (lt_add_of_pos_right μ (rateStep_pos M))
  have hlin (a b : ℂ) (X Y : PipeState Lz) (t : ℝ) (ht : 0 ≤ t) :
      F.U t (a • X + b • Y) = a • F.U t X + b • F.U t Y := by
    apply Subtype.ext
    apply laplace_linear (F.cont X) (F.cont Y) (F.cont (a • X + b • Y)) a b _ _ t ht
    · rw [F.initial,F.initial,F.initial]
      rfl
    intro s hs
    have hsr : -μ ≤ s.re := by linarith
    have hk := hres.kernel s hsr
    obtain ⟨R,hr⟩ := inverse_on_pipe H hν hk
    refine ⟨R,?_⟩
    simp only [F.initial]
    exact ⟨F.laplace H hν hk hr (hgap s hsr) hrate X,F.laplace H hν hk hr (hgap s hsr) hrate Y,
      F.laplace H hν hk hr (hgap s hsr) hrate _⟩
  let A (t : ℝ) (ht : 0 ≤ t) : PipeState Lz →ₗ[ℂ] PipeState Lz :=
    { toFun := F.U t
      map_add' := fun X Y => by simpa using hlin 1 1 X Y t ht
      map_smul' := fun a X => by simpa using hlin a 0 X X t ht }
  let S (t : ℝ) : PipeState Lz →L[ℂ] PipeState Lz :=
    if ht : 0 ≤ t then (A t ht).mkContinuous _ (F.bound t ht) else 0
  have hS (t : ℝ) (ht : 0 ≤ t) (X : PipeState Lz) : S t X = F.U t X := by
    rw [show S t = (A t ht).mkContinuous _ (F.bound t ht) by simp [S,ht]]
    rfl
  have hzero : S 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro X
    rw [hS _ le_rfl,F.initial]
    rfl
  have hmul (r t) (hr : 0 ≤ r) (ht : 0 ≤ t) : S (r+t) = S r * S t := by
    apply ContinuousLinearMap.ext
    intro X
    change S (r+t) X = S r (S t X)
    rw [hS _ (add_nonneg hr ht),hS t ht,hS r hr,F.compose hL hν r t hr ht]
  have hc (X : PipeState Lz) : ContinuousOn (fun t => S t X) (Ici 0) := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (F.cont X).congr (fun t ht => congrArg Subtype.val (hS t ht X))
  refine ⟨stateSpace Lz,stateSpace_closed Lz,fun X => state_iff hL (ae_of_all _ fun _ => rfl),S,hzero,hmul,?_,?_,?_⟩
  · intro t ht
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro X
    rw [hS t ht]
    exact F.bound t ht X
  · intro X
    refine ⟨hc X,F.u X,F.physical X,fun t ht => ?_⟩
    rw [hS t ht]
    exact F.agrees t ht X
  intro s hs
  have hk := hres.kernel s hs
  obtain ⟨R,hr⟩ := inverse_on_pipe H hν hk
  have hh (X : PipeState Lz) := hr X.val X.val (ae_of_all _ fun _ => rfl) (state_mem hL X).2
  have hmem (X : PipeState Lz) : R X.val ∈ stateSpace Lz := by
    obtain ⟨v,hv,he⟩ := hh X
    exact (state_iff hL he).mpr hv.2.1
  let B := (R.comp (stateSpace Lz).subtypeL).codRestrict (stateSpace Lz) hmem
  have hgraph (X W : PipeState Lz) : B X = W ↔ SobolevResolvent Lz ν s X.val W.val := by
    constructor
    · rintro rfl
      obtain ⟨v,hv,he⟩ := hh X
      exact hv.sobolev.congr (state_mem hL _) (he.mono fun _ h => h.symm)
    · intro h
      apply Subtype.ext
      exact PhysicalInverse.on_graph H hν hr hk (X := X.val) (Y := W.val)
        ⟨_,_,state_mem hL X,h,ae_of_all _ fun _ => rfl,ae_of_all _ fun _ => rfl⟩
  have hLap (X : PipeState Lz) : LaplaceAt (fun t => (S t X).val) s (B X).val := by
    have he : (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • (F.U t X).val) =ᵐ[volume.restrict (Ioi 0)]
        (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • (S t X).val) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hS t (le_of_lt ht)]
    have hl := F.laplace H hν hk hr (hgap s hs) hrate X
    exact ⟨hl.1.congr he,(integral_congr_ae he.symm).trans hl.2⟩
  refine ⟨B,?_,?_,?_,fun X => ⟨hh X,(hLap X).1,(hLap X).2,fun W => ⟨hgraph X W,?_⟩⟩⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro X
    obtain ⟨v,hv,he⟩ := hh X
    change ‖R X.val‖ ≤ _ * ‖X.val‖
    rw [pipe_norm_ae he,pipe_norm_ae (v := X.val) (f := X.val) (ae_of_all _ fun _ => rfl)]
    exact (hres s _ _ hs (state_mem hL X) hv).2
  · intro f hf u hu
    obtain ⟨X,hx,hv⟩ := projected_solution H hν hf hu
    have hm := hu.2.1.1.1
    let W : PipeState Lz := ⟨hm.toLp u,(state_iff hL hm.coeFn_toLp).mpr hu.2.1⟩
    have he : ∀ᵐ x ∂pipeMeasure Lz, W.val x = u x := hm.coeFn_toLp
    have hB := (hgraph X W).mpr (hv.congr (state_mem hL W) (he.mono fun _ h => h.symm))
    exact ⟨X,hx,by rw [hB]; exact he⟩
  · intro W
    constructor
    · intro hd
      obtain ⟨X,hX⟩ := domain_forcing H hν s W hd
      exact ⟨X,(hgraph X W).mpr hX⟩
    · rintro ⟨X,hX⟩
      exact ((hgraph X W).mp hX).1
  exact generator_iff hzero hmul hc (fun V => laplace_subspace (U := fun t => S t V) (hLap V)) X W

end PipePoiseuille
