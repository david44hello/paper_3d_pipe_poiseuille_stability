-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import PipePoiseuille.Proofs.KineticDataBuild

/-! # Time slices of a Sobolev strong competitor -/
@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {L ν a b T : ℝ}

variable {u₀ : V} {v : RealFlow} {q : ℝ → Space3 → ℝ}

private lemma split_at {f : ℝ → Space3} {t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (hf : IntegrableOn f (Ioo 0 T)) :
    (∫ s in Ioo 0 a, f s) + (∫ s in Ioo a t, f s) = ∫ s in Ioo 0 t, f s := by
  have hi : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr
      (hf.mono_set (Ioo_subset_Ioo le_rfl (hat.trans ht)))
  have hj : IntervalIntegrable f volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mpr
      (hf.mono_set (Ioo_subset_Ioo ha ht))
  simpa only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hat,
    intervalIntegral.integral_of_le (ha.trans hat), integral_Ioc_eq_integral_Ioo]
    using intervalIntegral.integral_add_adjacent_intervals hi hj

theorem sobolev_on (hv : SobolevStrongOn L ν u₀ T v q)
    (ha : 0 < a) (hb : b < T) (hab : a < b) :
    ∃ e : RealFlow, Trace L a b v e ∧ ∀ᵐ t ∂volume.restrict (Ioo a b),
      At L ν (v t) (e t) (q t) (-adv L (v t) (v t)) := by
  obtain ⟨_,hs,_,_,e,he,htrace,heq⟩ := hv
  haveI : IsFiniteMeasure (pipeMeasure L) := pipe_finite L
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := by
    exact ⟨by simp [Real.volume_Ioo]⟩
  have hsub : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha.le hb.le
  have hsub' : Icc a b ⊆ Ico 0 T := fun t ht => ⟨ha.le.trans ht.1, ht.2.trans_lt hb⟩
  refine ⟨e, ⟨fun t ht => (hs t (hsub' ht)).2.1,
    he.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl), ?_⟩, ?_⟩
  · intro t ht
    filter_upwards [htrace t (hsub' ht), htrace a (hsub' (left_mem_Icc.mpr hab.le)),
      (he.integrable (by norm_num)).prod_left_ae] with x hx hy hz
    change IntegrableOn (fun s => e s x) (Ioo 0 T) at hz
    rw [hx, hy, add_assoc, split_at ha.le ht.1 (ht.2.trans hb.le) hz]
  · have hl : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), MemLp (e t) 2 (pipeMeasure L) := by
      filter_upwards [he.aestronglyMeasurable.prodMk_left, ((memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he).prod_right_ae]
        with t ht hi
      exact (memLp_two_iff_integrable_sq_norm ht).mpr hi
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub heq, ae_restrict_of_ae_restrict_of_subset hsub hl]
      with t ht hh hm
    exact ⟨hs t (hsub' (Ioo_subset_Icc_self ht)), hh.1, hh.2.1, hm, hh.2.2⟩

theorem sobolev_initial (hv : SobolevStrongOn L ν u₀ T v q) : v 0 =ᵐ[pipeMeasure L] u₀ := by
  obtain ⟨ht,_,_,_,e,_,htrace,_⟩ := hv
  filter_upwards [htrace 0 ⟨le_rfl,ht⟩] with x hx
  simpa using hx

end PipePoiseuille.WeakNS
