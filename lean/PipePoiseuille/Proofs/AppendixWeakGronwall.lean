-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import PipePoiseuille.Proofs.KineticDataBuild
public import PipePoiseuille.Proofs.AppendixGronwall

/-! # Uniqueness with locally absolutely continuous energy at positive times

The coefficient is integrable down to zero. No time derivative of the
initial data is needed. We integrate first on [a,b] for a > 0 and then
take the limit at the initial trace.
-/
@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {L ν a b T : ℝ}

variable {E A : ℝ → ℝ}

private lemma factor_ac (hi : IntervalIntegrable A volume a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (-(∫ s in a..t, A s))) a b := by
  have hp := (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg
  have hl : LocallyLipschitz Real.exp := (Real.contDiff_exp (n := 1)).locallyLipschitz
  obtain ⟨_, hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hp.continuousOn) hl.locallyLipschitzOn
  exact hk.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hp

private lemma factor_deriv {x : ℝ} (hd : DifferentiableAt ℝ E x)
    (ha : HasDerivAt (fun t => ∫ s in a..t, A s) (A x) x) :
    HasDerivAt (fun t => Real.exp (-(∫ s in a..t, A s)) * E t)
      (Real.exp (-(∫ s in a..x, A s)) * (deriv E x - A x * E x)) x := by
  apply (ha.neg.exp.mul hd.hasDerivAt).congr_deriv
  simp only [Pi.neg_apply]
  ring

private lemma factor_bound (hab : a ≤ b) (he : AbsolutelyContinuousOnInterval E a b)
    (hi : IntegrableOn A (Ioo a b))
    (hb : ∀ᵐ x ∂volume.restrict (Ioo a b), deriv E x ≤ A x * E x) :
    Real.exp (-(∫ s in Ioo a b, A s)) * E b ≤ E a := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hi
  have hw := (factor_ac hint).fun_mul he
  have hn : (∫ t in a..b, deriv (fun x => Real.exp (-(∫ s in a..x, A s)) * E x) t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hb, ae_restrict_of_ae he.ae_differentiableAt,
      ae_restrict_of_ae hint.ae_hasDerivAt_integral] with x hx hbx hdx hax
    have hxu : x ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact Ioo_subset_Icc_self hx
    rw [(factor_deriv (hdx hxu) (hax hxu a left_mem_uIcc)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hbx)
  rw [hw.integral_deriv_eq_sub] at hn
  simpa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] using sub_nonpos.mp hn

theorem zero_energy (hb : 0 < b) (he0 : E 0 = 0) (he : ContinuousWithinAt E (Icc 0 b) 0)
    (hp : 0 ≤ E b) (hi : IntegrableOn A (Ioo 0 b))
    (hloc : ∀ a ∈ Ioo 0 b, AbsolutelyContinuousOnInterval E a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), deriv E t ≤ A t * E t) : E b = 0 := by
  have hcl : (0 : ℝ) ∈ closure (Ioo 0 b) := by
    rw [closure_Ioo hb.ne]
    exact ⟨le_rfl, hb.le⟩
  obtain ⟨a, ha, ha0⟩ := mem_closure_iff_seq_limit.mp hcl
  have hint := tendsto_setIntegral_Ioo_left hb hi (fun n => (ha n).1)
    (fun n => (ha n).2.le) ha0
  have hlim : Tendsto (fun n => E (a n)) atTop (𝓝 (E 0)) :=
    he.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha0
      (Eventually.of_forall fun n => Ioo_subset_Icc_self (ha n)))
  have hw := le_of_tendsto_of_tendsto (hint.neg.rexp.mul_const (E b)) hlim
    (Eventually.of_forall fun n => factor_bound (ha n).2.le (hloc _ (ha n)).1
      (hi.mono_set (Ioo_subset_Ioo (ha n).1.le le_rfl)) (hloc _ (ha n)).2)
  rw [he0] at hw
  exact le_antisymm (nonpos_of_mul_nonpos_right hw (Real.exp_pos _)) hp

end PipePoiseuille.WeakNS
