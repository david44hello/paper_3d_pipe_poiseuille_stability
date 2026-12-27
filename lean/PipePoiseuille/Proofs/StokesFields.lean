-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ShearFlux
public import PipePoiseuille.Proofs.SlabGreen

/-!
# The Stokes work identity on an actual time subinterval
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff Classical

def StokesEquation (law : StokesLaw) (ν μ : ℝ) : Prop :=
  ∀ ⦃Q dQ M N v d l a r q h G⦄, law Q dQ M N v d l a r q h G →
    (d - ν • l + a + q = μ • v + (2 : ℝ) • r + h) ∧
    inner ℝ v (-l + dQ) = ‖G‖ ^ 2 ∧ ‖M‖ ≤ ‖G‖ ∧
    inner ℝ a (-l + dQ) = -2 * inner ℝ M G + 2 * inner ℝ N Q

lemma shear_work_on_slab {Lz b c : ℝ} {w : Field} {v l a dQ : SlabVector}
    {M G : SlabTensor} {Q N : SlabScalar}
    (hL : 0 < Lz) (hfields : StokesBounds Lz b c w Q dQ M N G)
    (hper : ∀ t ∈ Ioo b c, IsAxialPeriodic Lz (timeSlice w t))
    (hwall : ∀ t ∈ Ioo b c, ∀ x, radSq3 x = 1 → w (t,x) = 0)
    (hd : ∀ t ∈ Ioo b c, ∀ x ∈ PipeOpen, div3R (timeSlice w t) x = 0 ∧
      div3R (partial3 2 (timeSlice w t)) x = 0)
    (ho : ∀ᵐ p : ℝ × Space3, if p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz then
        v p = w p ∧ a p = shear (timeSlice w p.1) p.2 ∧ l p = lap3R (timeSlice w p.1) p.2 ∧
        G p = gradArray (timeSlice w p.1) p.2
      else v p = 0 ∧ a p = 0 ∧ G p = 0) :
    inner ℝ v (-l + dQ) = ‖G‖ ^ 2 ∧ ‖M‖ ≤ ‖G‖ ∧
    inner ℝ a (-l + dQ) = -2 * inner ℝ M G + 2 * inner ℝ N Q := by
  let A := -l + dQ
  have hA : ∀ᵐ y, A y = -(l y) + dQ y := by
    filter_upwards [Lp.coeFn_add (-l) dQ,Lp.coeFn_neg l] with y h₁ h₂
    simp only [A,h₁,h₂,Pi.add_apply,Pi.neg_apply]
  have hm : ‖M‖ ≤ ‖G‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ho,hfields.1] with y hy he
    rw [he.1]
    split at hy
    · rename_i ht
      exact shearTensor_bound (x := y.2) ht.2.1 _
    · simp [hy.2.2]
      rfl
  have hG : Integrable (fun y => ‖G y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have h₁ := L2.integrable_inner (𝕜 := ℝ) A v
  have h₂ := L2.integrable_inner (𝕜 := ℝ) a A
  have h₃ := (L2.integrable_inner (𝕜 := ℝ) M G).const_mul (2 : ℝ)
  have h₄ := (L2.integrable_inner (𝕜 := ℝ) N Q).const_mul (2 : ℝ)
  have hwork := restrict_slab (b := b) (c := c) (Lz := Lz) (hG.sub h₁) (by
    filter_upwards [ho] with y hy
    intro ht
    simp only [ht, ↓reduceIte] at hy
    simp [hy.1,hy.2.2])
  have hshear := restrict_slab (b := b) (c := c) (Lz := Lz) ((h₂.add h₃).sub h₄) (by
    filter_upwards [ho,hfields.1] with y hy h
    intro ht
    simp only [ht, ↓reduceIte] at hy
    simp [hy.2.1,h.2,hy.2.2])
  have hboth : ∀ᵐ t ∂volume.restrict (Ioo b c),
      (∫ x, ‖G (t,x)‖ ^ 2 - inner ℝ (A (t,x)) (v (t,x)) ∂pipeMeasure Lz) = 0 ∧
      (∫ x, inner ℝ (a (t,x)) (A (t,x)) + 2 * inner ℝ (M (t,x)) (G (t,x)) -
        2 * inner ℝ (N (t,x)) (Q (t,x)) ∂pipeMeasure Lz) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hfields.2,ae_restrict_of_ae
      (Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (ho.and (hfields.1.and hA)))] with t ht hreg he
    let z := timeSlice w t
    obtain ⟨hsm,p,hp,hper',hq⟩ := hreg
    have hrep : ∀ᵐ x ∂pipeMeasure Lz, v (t,x) = z x ∧ a (t,x) = shear z x ∧
        G (t,x) = gradArray z x ∧ M (t,x) = shearTensor x (partial3 2 z x) ∧
        N (t,x) = WfieldR (partial3 2 z) x ∧ A (t,x) = -lap3R z x + grad3R p x ∧ Q (t,x) = p x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz),ae_restrict_of_ae he,hq] with x hx h hq
      obtain ⟨hr,⟨hm,hn⟩,hA⟩ := h
      simp only [ht,hx,and_self, ↓reduceIte] at hr
      rw [hr.2.2.2] at hm hn
      exact ⟨hr.1,hr.2.1,hr.2.2.2,hm,hn,by rw [hA,hr.2.2.1,hq.2],hq.1⟩
    have hdv : ∀ x ∈ PipeOpen, div3R z x = 0 := fun x hx => (hd t ht x hx).1
    have hdz : ∀ x ∈ PipeOpen, div3R (partial3 2 z) x = 0 := fun x hx => (hd t ht x hx).2
    constructor
    · have hzero := lap_work_zero hL hsm (hper t ht) (hwall t ht)
      have hpzero := pressure_work_zero hL hsm (hper t ht) (hwall t ht) hdv hp hper'
      let F := fun x => ‖gradArray z x‖ ^ 2 + inner ℝ (lap3R z x) (z x)
      let B := fun x => inner ℝ (grad3R p x) (z x)
      have hF : Integrable F (pipeMeasure Lz) := by
        exact hzero.1
      have hB : Integrable B (pipeMeasure Lz) := by
        exact hpzero.1
      refine Eq.trans (integral_congr_ae (g := fun x => F x - B x) ?_) ?_
      · filter_upwards [hrep] with x h
        obtain ⟨hv,_,hg,_,_,ha,_⟩ := h
        rw [hv,hg,ha,inner_add_left,inner_neg_left]
        unfold F B
        ring
      rw [integral_sub hF hB]
      exact (congrArg₂ (· - ·) hzero.2 hpzero.2).trans (sub_zero _)
    · refine Eq.trans (integral_congr_ae ?_) (shear_work_zero hL hsm hp (hper t ht) hper' hdz)
      filter_upwards [hrep] with x h
      obtain ⟨_,ha,hg,hm,hn,hA,hq⟩ := h
      rw [ha,hg,hm,hn,hA,hq,Real.inner_apply]
      rfl
  erw [integral_sub hG h₁] at hwork
  erw [integral_sub (h₂.add h₃) h₄,integral_add h₂ h₃,integral_const_mul,integral_const_mul] at hshear
  have he : (∫ y, ‖G y‖ ^ 2) = ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := G),L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [he,← L2.inner_def] at hwork
  rw [← L2.inner_def,← L2.inner_def,← L2.inner_def] at hshear
  have hw := hwork.trans (integral_eq_zero_of_ae (hboth.mono fun _ h => h.1))
  have hs := hshear.trans (integral_eq_zero_of_ae (hboth.mono fun _ h => h.2))
  change inner ℝ v A = _ ∧ _ ∧ inner ℝ a A = _
  exact ⟨(real_inner_comm _ _).trans (sub_eq_zero.mp hw).symm,hm,by linarith only [hs]⟩

theorem stokes_equation {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T < Tmax) : StokesEquation (stokesLaw Lz μ T u P) ν μ := by
  intro Q dQ M N v d l a r q h G htest
  let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
  let bounds := fun b c => StokesBounds Lz b c w Q dQ M N G
  refine ⟨physical_slab (μ := μ) hL hs hT none bounds htest, ?_⟩
  obtain ⟨b,c,hb,_,hc,hfields,hobs⟩ := htest
  obtain ⟨_,_,_,_,_,hreg,hjoint,heq⟩ := hs
  have hu : JointSmooth Tmax u := hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) open_sub_closed)
  have hw : ContDiffOn ℝ ∞ w (Tube Tmax) := (hu.sub (hu.mean Lz)).exp_weight μ
  have hsub : Ioo b c ⊆ Ioo (0 : ℝ) Tmax := Ioo_subset_Ioo hb (hc.trans hT.le)
  refine shear_work_on_slab hL hfields ?_ ?_ ?_ ?_
  · intro t ht x
    dsimp only [timeSlice,w,fluctuation,nonZeroAxialR]
    rw [(hreg t (hsub ht).1 (hsub ht).2).2.1]
    rfl
  · intro t ht x hx
    have hu₀ := (hreg t (hsub ht).1 (hsub ht).2).2.2.2.2
    have he (s) : u t (mkSpace3 (x 0) (x 1) s) = 0 := hu₀ _ hx
    simp [fluctuation,nonZeroAxialR,axialMeanR,hu₀ x hx,he]
  · intro t ht x hx
    have hdiv (y) (hy : y ∈ Tube Tmax) : div3R (timeSlice w y.1) y.2 = 0 :=
      fluctuation_div hL (hu.spatial hy.1) (hreg _ hy.1.1 hy.1.2).2.1
        (fun _ hx => (heq _ hy.1.1 hy.1.2 _ hx).2) μ y.1 hy.2
    refine ⟨hdiv (t,x) ⟨hsub ht,hx⟩,?_⟩
    have he : partial3 2 (timeSlice w t) =ᶠ[𝓝 x] timeSlice (tested (some Zdirection) w) t := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      exact tube_axial hw (p := (t,y)) ⟨hsub ht,hy⟩
    have hg (i : Fin 3) : (fun y => partial3 2 (timeSlice w t) y i) =ᶠ[𝓝 x]
        (fun y => timeSlice (tested (some Zdirection) w) t y i) :=
      he.mono fun y h => congrArg (fun v : Space3 => v i) h
    have hd := tested_div hw hdiv (some Zdirection) (p := (t,x)) ⟨hsub ht,hx⟩
    unfold div3R partial3 at hd ⊢
    refine Eq.trans (Finset.sum_congr rfl ?_) hd
    intro i _
    exact congrArg (fun d : Space3 →L[ℝ] ℝ => d (basis3 i)) ((hg i).fderiv_eq (𝕜 := ℝ))
  · filter_upwards [hobs] with p hp
    split at hp
    · rename_i ht
      simp only [ht]
      exact ⟨Eq.symm hp.1,Eq.symm hp.2.2.2.1,Eq.symm hp.2.2.1,PiLp.ext fun i => Eq.symm (hp.2.2.2.2.2.2.2 i)⟩
    · rename_i ht
      simp only [ht, ↓reduceIte]
      exact ⟨hp.1,hp.2.2.2.1,hp.2.2.2.2.2.2.2⟩

end PipePoiseuille
