-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointDefs

/-!
# Integration of the upper energy inequality in Appendix E

The derivative of the energy is continuous only at positive times. Integrate
first away from zero, then use continuity of the energy and integrability of
its majorant to pass to the trace. The terminal point can be included since
the physical solution is defined on a larger time interval.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace AppendixUpper
open MeasureTheory Set Filter Topology

private lemma sub_le_integral {E d f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hE : ContinuousOn E (Icc 0 c)) (hd : ContinuousOn d (Ioc 0 c))
    (he : ∀ t ∈ Ioc 0 c, HasDerivAt E (d t) t)
    (hf : IntegrableOn f (Ioo 0 c))
    (hle : ∀ᵐ t ∂volume.restrict (Ioo 0 c), d t ≤ f t) :
    E c - E 0 ≤ ∫ t in Ioo 0 c, f t := by
  have hb : (0 : ℝ) ∈ closure (Ioo 0 c) := by
    rw [closure_Ioo hc.ne]
    exact ⟨le_rfl, hc.le⟩
  obtain ⟨b, hm, hb₀⟩ := mem_closure_iff_seq_limit.mp hb
  have hEb : Tendsto (fun n => E (b n)) atTop (𝓝 (E 0)) :=
    (hE 0 ⟨le_rfl, hc.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb₀
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hm n)))
  have hlim := tendsto_setIntegral_Ioo_left hc hf (fun n => (hm n).1)
    (fun n => (hm n).2.le) hb₀
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hEb) hlim
    (Eventually.of_forall fun n => ?_)
  have hs : Icc (b n) c ⊆ Ioc 0 c := fun _ h => ⟨(hm n).1.trans_le h.1,h.2⟩
  have ht : Ioo (b n) c ⊆ Ioo 0 c := Ioo_subset_Ioo (hm n).1.le le_rfl
  have hd' := hd.mono hs
  have hftc : (∫ t in Ioo (b n) c, d t) = E c - E (b n) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hm n).2.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t h => he t (hs (by rwa [uIcc_of_le (hm n).2.le] at h)))
      (hd'.intervalIntegrable_of_Icc (hm n).2.le)
  exact hftc.symm.le.trans (integral_mono_ae
    (hd'.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (hf.mono_set ht)
    (ae_mono (Measure.restrict_mono ht le_rfl) hle))

lemma memLp_of_continuous {g : ℝ → ℝ} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  rw [memLp_two_iff_integrable_sq_norm
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact (hg.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma sq_integrable {T : ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    IntegrableOn (fun t => g t ^ 2) (Ioo 0 T) :=
  ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).congr
    (ae_of_all _ fun _ => by simp [Real.norm_eq_abs])

/-- Integrate the squared gradient estimate through any positive endpoint c ≤ T.
D is the H² norm, R the radial moment and H the force norm. -/
theorem integrated {G D R H d : ℝ → ℝ} {T c ν K M : ℝ}
    (hn : 0 < ν) (hM : 0 ≤ M) (hc : c ∈ Ioc 0 T)
    (hG : ContinuousOn G (Icc 0 T)) (hd : ContinuousOn d (Ioc 0 T))
    (he : ∀ t ∈ Ioc 0 T, HasDerivAt (fun s => G s ^ 2) (d t) t)
    (hD : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hR : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hle : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      d t + (ν / K ^ 2) * D t ^ 2 ≤ M * (ν ^ (-(1/3:ℝ)) * G t ^ 2 +
        ν⁻¹ * R t ^ 2 + ν⁻¹ * H t ^ 2)) :
    G c ^ 2 + (ν / K ^ 2) * (∫ s in Ioo 0 c, D s ^ 2) ≤
      G 0 ^ 2 + M * (ν ^ (-(1/3:ℝ)) * timeL2 T G ^ 2 +
        ν⁻¹ * timeL2 T R ^ 2 + ν⁻¹ * timeL2 T H ^ 2) := by
  have hsub : Ioo (0 : ℝ) c ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hc.2
  have hioc : Ioc (0 : ℝ) c ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl hc.2
  have hg := memLp_of_continuous hG
  have ig := ((sq_integrable hg).mono_set hsub).const_mul (ν ^ (-(1/3:ℝ)))
  have ir := ((sq_integrable hR).mono_set hsub).const_mul ν⁻¹
  have ih := ((sq_integrable hH).mono_set hsub).const_mul ν⁻¹
  have iD := ((sq_integrable hD).mono_set hsub).const_mul (ν / K ^ 2)
  have iF := ((ig.add ir).add ih).const_mul M
  have hx := sub_le_integral hc.1 ((hG.pow 2).mono (Icc_subset_Icc le_rfl hc.2))
    (hd.mono hioc) (fun t ht => he t (hioc ht)) (iF.sub iD)
    (by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hle] with t ht
      exact le_sub_iff_add_le.mpr ht)
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply] at hx
  erw [integral_sub iF iD, integral_const_mul, integral_const_mul,
    integral_add (ig.add ir) ih, integral_add ig ir,
    integral_const_mul, integral_const_mul, integral_const_mul] at hx
  have hr := integral_Ioo_le_timeL2_sq (le_refl 0) hc.2 hR
  have hh := integral_Ioo_le_timeL2_sq (le_refl 0) hc.2 hH
  have hgg := integral_Ioo_le_timeL2_sq (le_refl 0) hc.2 hg
  have hi := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hgg (Real.rpow_nonneg hn.le (-(1/3:ℝ))))
      (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hn.le)))
    (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn.le))) hM
  linarith only [hx, hi]

end AppendixUpper
end PipePoiseuille
