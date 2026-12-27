-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StateSpace
public import PipePoiseuille.Proofs.OrbitIteration
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The Laplace integral is the physical resolvent
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {s : ℂ}

def PhysicalInverse (Lz ν : ℝ) (s : ℂ) (R : PipeVelocity Lz →L[ℂ] PipeVelocity Lz) : Prop :=
  ∀ (X : PipeVelocity Lz) (f : Space3 → Space3C), (∀ᵐ x ∂pipeMeasure Lz, X x = f x) →
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      ∃ v, IsResolventSol Lz ν s f v ∧ ∀ᵐ x ∂pipeMeasure Lz, R X x = v x

theorem PhysicalInverse.on_graph {hL : 0 < Lz} (H : LinearInputs Lz hL) (hν : 0 < ν)
    {R : PipeVelocity Lz →L[ℂ] PipeVelocity Lz} (hr : PhysicalInverse Lz ν s R)
    (hk : ∀ v, IsResolventSol Lz ν s 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    {X Y : PipeVelocity Lz} (hp : ResolventPair Lz ν s (X,Y)) : R X = Y := by
  obtain ⟨f,v,hf,hv,hx,hy⟩ := hp
  obtain ⟨w,hw,he⟩ := hr X f hx hf.2
  have hm : ∀ a, IsResolventSol Lz ν s f a → ∀ᵐ x ∂pipeMeasure Lz, a x = w x := by
    intro a ha
    have h := ha.sub hL hw
    rw [sub_self] at h
    filter_upwards [hk _ h] with x h' using sub_eq_zero.mp h'
  have hv' := sobolev_unique H hν hf.1.1 hf.2 hm hv
  apply Lp.ext
  filter_upwards [hy,he,hv'] with x h₁ h₂ h₃ using h₂.trans (h₁.trans h₃).symm

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → E} {q C : ℝ}

omit [CompleteSpace E] in
private lemma laplace_bound (hb : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-q*t))
    (s : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ‖Complex.exp (-s * (t : ℂ)) • U t‖ ≤ C * Real.exp ((-s.re-q)*t) := by
  rw [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact weighted_bound hb _ t ht

theorem laplace_identity (hc : ContinuousOn U (Ici 0))
    (hb : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-q*t))
    (hgap : -s.re < q) (R : E →L[ℂ] E)
    (hd : ∀ t : ℝ, 0 < t → ∃ D, HasDerivAt U D t ∧ R (s • U t - D) = U t) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • U t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • U t) = R (U 0) := by
  let w := fun t : ℝ => Complex.exp (-s * (t : ℂ))
  let f := fun t => w t • U t
  let g := fun t => w t • R (U t)
  have hw : Continuous w := by unfold w; fun_prop
  have hf : IntegrableOn f (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr hgap) 0).const_mul C).mono'
      ((hw.continuousOn.smul (hc.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using laplace_bound hb s t ht.le
  have hl : Tendsto f atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => C * Real.exp ((-s.re - q) * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hgap))).const_mul C
    refine squeeze_zero_norm' ?_ he
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht using laplace_bound hb s t ht
  have hl' : Tendsto g atTop (𝓝 0) := by
    simpa [Function.comp_def,f,g] using (R.continuous.tendsto 0).comp hl
  have hg : ContinuousOn g (Ici 0) := hw.continuousOn.smul (R.continuous.comp_continuousOn hc)
  have dh (t) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt g ((-f) t) t := by
    obtain ⟨D,hD,he⟩ := hd t ht
    have dw : HasDerivAt w (w t * -s) t := by
      simpa only [w,Complex.ofReal_one,mul_one] using!
        (((hasDerivAt_id' t).ofReal_comp.const_mul (-s)).cexp)
    have hv : HasDerivAt (fun x => R (U x)) (R D) t :=
      (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hD
    apply (dw.smul hv).congr_deriv
    rw [map_sub,map_smul] at he
    rw [mul_smul,neg_smul,← smul_add,← sub_eq_add_neg,← neg_sub,he,smul_neg]
    rfl
  have he := integral_Ioi_of_hasDerivAt_of_tendsto (hg 0 le_rfl) dh hf.neg hl'
  refine ⟨hf,?_⟩
  change (∫ t in Ioi (0 : ℝ), -(f t)) = 0 - g 0 at he
  rw [integral_neg] at he
  simpa [g,f,w] using he

end

end PipePoiseuille
