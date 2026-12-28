-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import PipePoiseuille.Proofs.AppendixWeakTrace
public import PipePoiseuille.Proofs.AppendixWeakSmooth
public import PipePoiseuille.Proofs.AppendixWeakTime
public import PipePoiseuille.Proofs.AppendixWeakRate
public import PipePoiseuille.Proofs.AppendixWeakGronwall
public import PipePoiseuille.Proofs.AppendixUnique

/-! # Full velocity uniqueness for the nonlinear conclusions

The second velocity can have only a Sobolev time derivative, with no
assumption of smoothness at positive times. The coefficient of the
energy inequality depends on the first velocity alone.
-/
@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {L ν a b T : ℝ}

variable {u₀ : V} {u v : RealFlow} {p q : ℝ → Space3 → ℝ}

private lemma continuous_velocity (hm : ∀ t ∈ Ico (0 : ℝ) T, InH10SigmaPipeR L (u t))
    (hc : ∀ s ∈ Ico (0 : ℝ) T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Ico (0 : ℝ) T, |t - s| < δ → normH1Pipe L (u t - u s) < ε) :
    Continuous (fun t : Ico (0 : ℝ) T => (hm t t.2).2.1.toLp (u t)) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨δ, hδ, h⟩ := hc s s.2 ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  exact (normL2Pipe_le_normH1Pipe (Lz := L) (u t - u s)).trans_lt
    (h t t.2 (by simpa only [Subtype.dist_eq, Real.dist_eq] using ht))

private lemma energy_continuous (hu : IsStrongPertNSSolOn L ν u₀ T u p)
    (hv : SobolevStrongOn L ν u₀ T v q) :
    ContinuousOn (fun t => normL2Pipe L (u t - v t) ^ 2) (Ico (0 : ℝ) T) := by
  have hc := continuous_velocity (u := u) (T := T) (L := L) (fun t ht => hu.2.1 t ht.1 ht.2)
    (by
      intro s hs ε hε
      obtain ⟨δ,hδ,h⟩ := hu.2.2.2.1 s hs.1 hs.2 ε hε
      exact ⟨δ,hδ,fun t ht => h t ht.1 ht.2⟩)
  have hd := continuous_velocity hv.2.1 hv.2.2.1
  apply ContinuousOn.pow
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hc.sub hd).norm.congr fun t => ?_
  rw [Pi.sub_apply, ← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

private lemma smooth_slice (hu : IsStrongPertNSSolOn L ν u₀ T u p) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContDiffOn ℝ ∞ (u t) closedPipe :=
  hu.2.2.2.2.2.2.1.1.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hx => ⟨ht,hx⟩

theorem sobolev_unique (hL : 0 < L) (hn : 0 < ν) (hu : IsStrongPertNSSolOn L ν u₀ T u p)
    (hv : SobolevStrongOn L ν u₀ T v q) :
    ∀ t ∈ Ico (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure L, u t x = v t x := by
  let E := fun s => normL2Pipe L (u s - v s) ^ 2
  let A := fun s => 2 + (sobolevLinfConst L * normH2Pipe L (u s)) ^ 2 / ν
  have hzero : E 0 = 0 := by
    have hz : u 0 - v 0 =ᵐ[pipeMeasure L] 0 := by
      filter_upwards [hu.2.2.1, sobolev_initial hv] with x hx hy
      exact sub_eq_zero.mpr (hx.trans hy.symm)
    unfold E
    rw [normL2Pipe_congr_ae hz]
    simp [normL2Pipe, normLpPipe]
  intro b hb
  have he : E b = 0 := by
    rcases hb.1.eq_or_lt with h | h
    · rw [← h]; exact hzero
    have hi : IntegrableOn A (Ioo 0 b) := by
      have hF := (appendix_unique_time hL hu hu (sobolevLinfConst L)).2.2.2.1 b ⟨h,hb.2⟩
      exact (integrableOn_const measure_Ioo_lt_top.ne).add (hF.div_const ν)
    refine zero_energy h hzero ((energy_continuous hu hv).mono
      (Icc_subset_Ico_right hb.2) 0 (left_mem_Icc.mpr h.le)) (sq_nonneg _) hi ?_
    intro a ha
    obtain ⟨d,hd,hd'⟩ := smooth_on hL hu ha.1 hb.2 ha.2
    obtain ⟨e,he,he'⟩ := sobolev_on hv ha.1 hb.2 ha.2
    obtain ⟨hac,hder⟩ := energy_time ha.2 hd he
    refine ⟨hac, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hder, hd', he'] with t ht hdt ht₁ ht₂
    have hT : t ∈ Ioo 0 T := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    unfold E
    rw [hdt]
    exact rate hL hn (smooth_slice hu hT) (hu.2.2.2.2.2.1 t hT.1 hT.2).2.1 ht₁ ht₂
  have hm := (hu.2.1 b hb.1 hb.2).2.1.sub (hv.2.1 b hb).2.1
  have hz : eLpNorm (u b - v b) 2 (pipeMeasure L) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (sq_eq_zero_iff.mp he)).resolve_right hm.eLpNorm_lt_top.ne
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).mp hz] with x hx
  exact sub_eq_zero.mp hx

/-- Strong uniqueness, including competitors with only weak derivatives. -/
theorem strong_unique (hL : 0 < L) (hn : 0 < ν) (hv : StrongCompetitor L ν u₀ T v q)
    (hu : IsStrongPertNSSolOn L ν u₀ T u p) :
    ∀ t : ℝ, 0 ≤ t → t < T → ∀ᵐ x ∂pipeMeasure L, v t x = u t x := by
  intro t ht ht'
  rcases hv with hv | hv
  · exact appendix_unique hL hn hv hu t ⟨ht, ht'⟩
  · exact (sobolev_unique hL hn hu hv t ⟨ht,ht'⟩).mono fun _ hx => hx.symm

end PipePoiseuille.WeakNS
