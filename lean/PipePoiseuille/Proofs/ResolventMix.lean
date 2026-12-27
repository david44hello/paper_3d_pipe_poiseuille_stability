-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DomainMix
public import PipePoiseuille.Proofs.WeakRepresentatives

/-!
# Linear operations on Sobolev resolvent solutions
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {s : ℂ} {u v f g : Space3 → Space3C}

lemma lap_mix (hL : 0 < Lz) (hu : InH2Pipe Lz u) (hv : InH2Pipe Lz v) (a b : ℂ) :
    ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz (a • u + b • v) x =
      a • weakLapPipe Lz u x + b • weakLapPipe Lz v x := by
  have hh (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (weakDerivPipe Lz i (a • u + b • v)) x =
      a • weakDerivPipe Lz i (weakDerivPipe Lz i u) x + b • weakDerivPipe Lz i (weakDerivPipe Lz i v) x := by
    have he : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (a • u + b • v) x =
        (a • weakDerivPipe Lz i u + b • weakDerivPipe Lz i v) x := weak_mix hL hu.1 hv.1 a b i
    rw [weak_derivative_ae i he]
    exact weak_mix hL (hu.2 i) (hv.2 i) a b i
  filter_upwards [ae_all_iff.mpr hh] with x hx
  simp only [weakLapPipe,hx,Finset.sum_add_distrib,← Finset.smul_sum]

lemma grad_mix (hL : 0 < Lz) {p q : Space3 → ℂ} (hp : InH1Pipe Lz p) (hq : InH1Pipe Lz q)
    (a b : ℂ) : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz (a • p + b • q) x =
      a • weakGradPipeC Lz p x + b • weakGradPipeC Lz q x := by
  filter_upwards [ae_all_iff.mpr (weak_mix hL hp hq a b)] with x hx
  exact PiLp.ext fun i => hx i

lemma lift_mix (u v : Space3 → Space3C) (a b : ℂ) (x : Space3) :
    mkSpace3C 0 0 (-2 * WfieldC (a • u + b • v) x) =
    a • mkSpace3C 0 0 (-2 * WfieldC u x) + b • mkSpace3C 0 0 (-2 * WfieldC v x) := by
  ext i
  fin_cases i <;> simp [mkSpace3C,WfieldC]
  ring

lemma SobolevResolvent.mix (hL : 0 < Lz) (hu : SobolevResolvent Lz ν s f u)
    (hv : SobolevResolvent Lz ν s g v) (a b : ℂ) :
    SobolevResolvent Lz ν s (a • f + b • g) (a • u + b • v) := by
  obtain ⟨du,hu,p,hp,hper,he⟩ := hu
  obtain ⟨dv,hv,q,hq,hqper,hg⟩ := hv
  refine ⟨du.mix hL dv a b,hu.mix hv a b,_,hp.mix hq a b,?_,?_⟩
  · intro x
    simp only [Pi.add_apply,Pi.smul_apply,hper x,hqper x]
  filter_upwards [he,hg,lap_mix hL du.1 dv.1 a b,grad_mix hL hp hq a b,
    weak_mix hL du.1.1 dv.1.1 a b 2] with x hx hy hl hd hz
  rw [hl,hd,hz,lift_mix,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.add_apply,
    Pi.smul_apply,Pi.smul_apply,← hx,← hy]
  module

lemma IsResolventSol.sobolev (hu : IsResolventSol Lz ν s f u) :
    SobolevResolvent Lz ν s f u := ⟨hu.1,hu.2.1,hu.2.2.2.2.2⟩

lemma SobolevResolvent.shift (hu : SobolevResolvent Lz ν s f u) (r : ℂ) :
    SobolevResolvent Lz ν r (f + (r-s) • u) u := by
  obtain ⟨hd,hH,p,hp,hper,he⟩ := hu
  refine ⟨hd,hH,p,hp,hper,?_⟩
  filter_upwards [he] with x hx
  rw [Pi.add_apply,Pi.smul_apply,← hx]
  module

lemma SobolevResolvent.represented (hu : SobolevResolvent Lz ν s f u)
    (hd : InDomainLnu Lz v) (hh : InHPipeC Lz v)
    (hc : ContinuousOn v {x | radSq3 x ≤ 1}) (hp : IsAxialPeriodic Lz v)
    (hw : ∀ x, radSq3 x = 1 → v x = 0) (he : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) :
    IsResolventSol Lz ν s f v := by
  obtain ⟨_,_,p,h₁,h₂,h₃⟩ := hu
  have hl (x) : weakLapPipe Lz u x = weakLapPipe Lz v x := by
    unfold weakLapPipe
    exact Finset.sum_congr rfl fun i _ => by rw [weak_derivative_ae i he]
  refine ⟨hd,hh,hc,hp,hw,p,h₁,h₂,?_⟩
  filter_upwards [he,h₃] with x hx hy
  unfold WfieldC at hy ⊢
  rwa [hl,weak_derivative_ae 2 he,hx] at hy

lemma IsResolventSol.sub (hL : 0 < Lz) (hu : IsResolventSol Lz ν s f u)
    (hv : IsResolventSol Lz ν s g v) : IsResolventSol Lz ν s (f-g) (u-v) := by
  have hd : SobolevResolvent Lz ν s (f-g) (u-v) := by
    simpa only [one_smul,neg_smul,← sub_eq_add_neg] using hu.sobolev.mix hL hv.sobolev 1 (-1)
  refine hd.represented hd.1 hd.2.1 (hu.2.2.1.sub hv.2.2.1) ?_ ?_ (ae_of_all _ fun _ => rfl)
  · intro x
    rw [Pi.sub_apply,Pi.sub_apply,hu.2.2.2.1 x,hv.2.2.2.1 x]
  · intro x hx
    rw [Pi.sub_apply,hu.2.2.2.2.1 x hx,hv.2.2.2.2.1 x hx,sub_zero]

end PipePoiseuille
