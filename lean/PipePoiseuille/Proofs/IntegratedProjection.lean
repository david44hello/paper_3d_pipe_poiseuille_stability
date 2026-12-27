-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JetProjection

/-!
# Projection of all spatial entries and the time derivative

Use orthogonality in space on each time slice before integrating.
The same comparison on the undifferentiated component controls the
essential supremum in time.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

lemma ae_in_pipe (Lz : ℝ) : ∀ᵐ x ∂pipeMeasure Lz, x ∈ PipeOpen := by
  have hsub : PipeFund Lz ⊆ PipeOpen := fun _ h => h.1
  exact (ae_restrict_mem (μ := volume) pipeOpen_isOpen.measurableSet).filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))

lemma projected_three {Lz : ℝ} (hL : 0 < Lz)
    {f g a b c : Space3 → Space3} {F A B C : Lp Space3 2 (pipeMeasure Lz)}
    (hf : ∀ᵐ x ∂pipeMeasure Lz, F x = f x)
    (ha : ∀ᵐ x ∂pipeMeasure Lz, A x = a x)
    (hb : ∀ᵐ x ∂pipeMeasure Lz, B x = b x)
    (hc : ∀ᵐ x ∂pipeMeasure Lz, C x = c x)
    (he : ∀ x ∈ PipeOpen, f x = nonZeroAxialR Lz g x)
    (hg : ∀ x ∈ PipeOpen, g x = a x + b x + c x) : ‖F‖ ≤ ‖A + B + C‖ := by
  apply projection_comparison (mean_orthogonal hL) (u := g)
  filter_upwards [ae_in_pipe Lz,hf,ha,hb,hc,Lp.coeFn_add A B,Lp.coeFn_add (A+B) C]
    with x hx h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨by simp only [h₆,Pi.add_apply,h₅,h₂,h₃,h₄,hg x hx], h₁.trans (he x hx)⟩

lemma jet_norm_le {Lz : ℝ} {A B : PipeJet Lz} (h : ∀ i, ‖A i‖ ≤ ‖B i‖) : ‖A‖ ≤ ‖B‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

theorem integrated_projection {Lz ν μ T Tmax : ℝ} {u : RealFlow} {u₀ : Space3 → Space3}
    {P : ℝ → Space3 → ℝ} {p q s F : TimeL2 (PipeJet Lz)}
    {dp dq ds dF : TimeL2 (Lp Space3 2 (pipeMeasure Lz))}
    (hL : 0 < Lz) (hT : T < Tmax) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hf : jetSlices Lz T (forcingField Lz μ u) F dF)
    (h₁ : jetSlices Lz T (weightedSelf Lz μ u) p dp)
    (h₂ : jetSlices Lz T (meanCross Lz μ u (streakField Lz u)) q dq)
    (h₃ : jetSlices Lz T (meanCross Lz μ u (rollField Lz u)) s ds) :
    ‖F‖ ≤ ‖p + q + s‖ ∧ ‖dF‖ ≤ ‖dp + dq + ds‖ ∧
    ∀ᵐ t : ℝ, ‖F t none‖ ≤ ‖p t none + q t none + s t none‖ := by
  obtain ⟨_,_,_,_,_,hreg,hjoint,_⟩ := hs
  have hu : JointSmooth Tmax u := hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) open_sub_closed)
  obtain ⟨ha,hb,hc⟩ := smooth_products Lz μ hu
  have hdata : ∀ᵐ t : ℝ, (∀ i, ‖F t i‖ ≤ ‖(p + q + s) t i‖) ∧
      ‖dF t‖ ≤ ‖(dp + dq + ds) t‖ ∧ ‖F t none‖ ≤ ‖p t none + q t none + s t none‖ := by
    filter_upwards [hf,h₁,h₂,h₃,Lp.coeFn_add p q,Lp.coeFn_add (p+q) s,
      Lp.coeFn_add dp dq,Lp.coeFn_add (dp+dq) ds] with t hF hp hq hs hpq hpqs hdq hdqs
    simp only [hpqs,Pi.add_apply,hpq,hdqs,hdq]
    by_cases ht : t ∈ Ioo (0 : ℝ) T
    · simp only [ht, ↓reduceIte] at hF hp hq hs
      have ht' : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1,ht.2.trans hT⟩
      have hper := (hreg t ht'.1 ht'.2).2.1
      have hsp (i : JetIndex) : ‖F t i‖ ≤ ‖p t i + q t i + s t i‖ := by
        refine projected_three hL (hF.1 i) (hp.1 i) (hq.1 i) (hs.1 i)
          (fun x hx => forcing_jet hL hu hper ht' hx i) ?_
        intro x hx
        exact (jet_sum ((ha.add hb).spatial ht') (hc.spatial ht') hx i).trans
          (congrArg (· + _) (jet_sum (ha.spatial ht') (hb.spatial ht') hx i))
      refine ⟨hsp,?_,hsp none⟩
      refine projected_three hL (f := timeField (forcingField Lz μ u) t)
        (a := timeField (weightedSelf Lz μ u) t)
        (b := timeField (meanCross Lz μ u (streakField Lz u)) t)
        (c := timeField (meanCross Lz μ u (rollField Lz u)) t)
        hF.2 hp.2 hq.2 hs.2 (fun x hx => forcing_time hL hu ht' hx) ?_
      intro x hx
      exact (time_sum (ha.add hb) hc ht' hx).trans (congrArg (· + _) (time_sum ha hb ht' hx))
    · simp only [ht, ↓reduceIte] at hF hp hq hs
      simp [hF.1,hF.2]
  exact ⟨Lp.norm_le_norm_of_ae_le (hdata.mono fun _ h => jet_norm_le h.1),
    Lp.norm_le_norm_of_ae_le (hdata.mono fun _ h => h.2.1),hdata.mono fun _ h => h.2.2⟩

end PipePoiseuille
