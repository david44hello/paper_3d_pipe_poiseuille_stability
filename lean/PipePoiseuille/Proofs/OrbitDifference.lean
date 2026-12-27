-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ResolventMix

/-!
# Differences of strong semigroup solutions
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {u v : Space3 → Space3C}

lemma InHPipeC.sub (hu : InHPipeC Lz u) (hv : InHPipeC Lz v) : InHPipeC Lz (u-v) := by
  simpa only [one_smul,neg_smul,← sub_eq_add_neg] using hu.mix hv 1 (-1)

private lemma sub_norm_le (hu : MemLp u 2 (pipeMeasure Lz)) (hv : MemLp v 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (u-v) ≤ normL2Pipe Lz u + normL2Pipe Lz v := by
  have he : ∀ᵐ x ∂pipeMeasure Lz, (u - v) x = (1 : ℂ) • u x + (-1 : ℂ) • v x := by
    simp [sub_eq_add_neg]
  simpa using linear_norm_bound hu hv 1 (-1) he

private lemma resolvent_rate {d : Space3 → Space3C} {p : Space3 → ℂ}
    (hd : InDomainLnu Lz u) (hu : InHPipeC Lz u) (hp : InH1Pipe Lz p) (hper : IsAxialPeriodic Lz p)
    (he : ∀ᵐ x ∂pipeMeasure Lz, d x - (ν : ℂ) • weakLapPipe Lz u x +
      (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x +
      mkSpace3C 0 0 (-2 * WfieldC u x) + weakGradPipeC Lz p x = 0) :
    SobolevResolvent Lz ν 0 (-d) u := by
  refine ⟨hd,hu,p,hp,hper,?_⟩
  filter_upwards [he] with x hx
  rw [zero_smul,Pi.neg_apply]
  exact sub_eq_zero.mp (by rw [zero_sub]; exact Eq.trans (by abel) hx)

theorem difference_orbit (hL : 0 < Lz) : OrbitSubtraction Lz := by
  intro ν u₀ U V _ _ hU hV
  refine ⟨fun t ht => (hU.1 t ht).sub (hV.1 t ht),?_,?_,?_⟩
  · filter_upwards [hU.2.1,hV.2.1] with x hx hy
    simp only [Pi.sub_apply,hx,hy,sub_self,Pi.zero_apply]
  · intro r hr ε hε
    obtain ⟨a,ha,hu⟩ := hU.2.2.1 r hr (ε/2) (half_pos hε)
    obtain ⟨b,hb,hv⟩ := hV.2.2.1 r hr (ε/2) (half_pos hε)
    refine ⟨min a b,lt_min ha hb,fun t ht htr => ?_⟩
    change normL2Pipe Lz (U t - V t - (U r - V r)) < ε
    rw [show U t - V t - (U r - V r) = (U t - U r) - (V t - V r) by abel]
    have h := sub_norm_le ((hU.1 t ht).1.1.sub (hU.1 r hr).1.1) ((hV.1 t ht).1.1.sub (hV.1 r hr).1.1)
    exact h.trans_lt ((add_lt_add (hu t ht (lt_min_iff.mp htr).1)
      (hv t ht (lt_min_iff.mp htr).2)).trans_eq (add_halves ε))
  intro t ht
  obtain ⟨du,w,p,hw,hp,hper,hder,he⟩ := hU.2.2.2 t ht
  obtain ⟨dv,z,q,hz,hq,hqper,hder',he'⟩ := hV.2.2.2 t ht
  have hu := resolvent_rate du (hU.1 t ht.le) hp hper he
  have hv := resolvent_rate dv (hV.1 t ht.le) hq hqper he'
  have hd : SobolevResolvent Lz ν 0 (-(w-z)) (U t - V t) := by
    simpa only [neg_smul,one_smul,← sub_eq_add_neg,neg_sub,neg_sub_neg] using hu.mix hL hv 1 (-1)
  obtain ⟨hdom,_,P,hP,hperiod,hEq⟩ := hd
  refine ⟨hdom,w-z,P,hw.sub hz,hP,hperiod,?_,?_⟩
  · intro ε hε
    obtain ⟨a,ha,ha'⟩ := hder (ε/2) (half_pos hε)
    obtain ⟨b,hb,hb'⟩ := hder' (ε/2) (half_pos hε)
    refine ⟨min a b,lt_min ha hb,fun r hr hrt hr' => ?_⟩
    change normL2Pipe Lz (r⁻¹ • ((U (t+r) - V (t+r)) - (U t - V t)) - (w-z)) < ε
    rw [show r⁻¹ • ((U (t+r) - V (t+r)) - (U t - V t)) - (w-z) =
        (r⁻¹ • (U (t+r) - U t) - w) - (r⁻¹ • (V (t+r) - V t) - z) by
          simp only [smul_sub]; abel]
    have h := sub_norm_le ((((hU.1 (t+r) hr').1.1.sub (hU.1 t ht.le).1.1).const_smul r⁻¹).sub hw.1.1)
      ((((hV.1 (t+r) hr').1.1.sub (hV.1 t ht.le).1.1).const_smul r⁻¹).sub hz.1.1)
    exact h.trans_lt ((add_lt_add (ha' r hr (lt_min_iff.mp hrt).1 hr')
      (hb' r hr (lt_min_iff.mp hrt).2 hr')).trans_eq (add_halves ε))
  filter_upwards [hEq] with x hx
  rw [zero_smul,Pi.neg_apply] at hx
  change (w-z) x - (ν : ℂ) • weakLapPipe Lz (U t - V t) x +
    (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U t - V t) x +
    mkSpace3C 0 0 (-2 * WfieldC (U t - V t) x) + weakGradPipeC Lz P x = 0
  rw [← neg_neg ((w-z) x),← hx]
  abel

end PipePoiseuille
