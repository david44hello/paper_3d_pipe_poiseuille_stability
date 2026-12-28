-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.TransportEnergy
public import PipePoiseuille.Proofs.TransportPlancherel
public import PipePoiseuille.Proofs.TransportSubtract
public import PipePoiseuille.Proofs.ViscousResolvent
public import PipePoiseuille.Proofs.ViscousFactors

/-! Assembly of the two mean-free velocity factors at the viscous weight. The auxiliary evolution supplies no quantitative bounds. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


open Filter Topology

private lemma initial_mean_free {Lz ν σ T : ℝ} {V : ℝ → PipeVelocity Lz}
    {U H : TimeL2 (PipeVelocity Lz)} (hL : 0 < Lz)
    (ho : ForcedOrbit Lz ν σ T V U H) : InHPipeC Lz (V 0) := by
  have hp := orbit_state hL ho.1 (U := U) (ho.2.2.2.mono fun t h ht =>
    ⟨(h.2 ht).1,(h.2 ht).2.2.1⟩)
  have ht : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 (V 0)) :=
    (ho.1 0 le_rfl).mono Ioi_subset_Ici_self
  apply (state_iff hL (ae_of_all _ fun _ => rfl)).mp
  exact (stateSpace_closed Lz).mem_of_tendsto ht
    (by filter_upwards [self_mem_nhdsWithin] with t h using hp t h)

private lemma force_mean_free {Lz ν σ T : ℝ} {V : ℝ → PipeVelocity Lz}
    {U H : TimeL2 (PipeVelocity Lz)} (hL : 0 < Lz)
    (ho : ForcedOrbit Lz ν σ T V U H) :
    ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H t) x = 0 := by
  filter_upwards [ho.2.2.2] with t ht
  rcases le_or_gt t 0 with hn | hp
  · rw [(ht.1 hn).2]
    exact (meanFree_iff (X := 0) hL (ae_of_all _ fun _ => rfl)).mp (meanFree Lz).zero_mem
  · exact (ht.2 hp).2.2.2.1

theorem two_factors (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (reg : TransportRegularity Lz) : ViscousFactors Lz := by
  obtain ⟨K,hK,hres⟩ := viscous_resolvent cwz hL HL
  have hn₀ := nu0Of_pos_and_lt_one cwz hL HL
  refine ⟨nu0Of cwz Lz,136*K,hn₀.1,by linarith only [hK],?_⟩
  intro ν hn hv T ht V U H ho htr W Z hW hZ
  let σ := c0Const * ν
  have hn1 := hv.trans hn₀.2.le
  have hσ : σ ≤ ν/4 := by
    have hc : c0Const ≤ 1/4 :=
      mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1)
    unfold σ; linarith only [mul_le_mul_of_nonneg_right hc hn.le]
  have hmargin : σ ≤ muOf cwz Lz ν :=
    (nu0_properties cwz hL HL hn hv (le_abs_self (2 * Real.pi / Lz))).2.2.2.1
  have hk := lemma_3_4_spectral_margin cwz hL HL hn hv ((-σ : ℝ) : ℂ)
    (by rw [Complex.ofReal_re]
        have hp : 0 < σ := mul_pos (c0Const_pos_and_lt HL).1 hn
        linarith only [hmargin,hp])
  obtain ⟨E,J,he,h₀⟩ := reg ν σ T hn ht (V 0) (initial_mean_free hL ho) H
    htr (force_mean_free hL ho)
  obtain ⟨Y,hy,hbound⟩ := transport_energy hL hn hσ he
  have hjet : ∀ᵐ t : ℝ, TransportJet Lz (Y t) := by
    filter_upwards [hy,he.field] with t ht' h
    rw [ht']
    rcases le_or_gt t 0 with hs | hs
    · rw [h.1 hs]
      exact (transportJetSpace Lz).zero_mem
    · obtain ⟨_,_,_,h₁,h₂,_⟩ := h.2 hs
      exact ⟨h₁,h₂⟩
  obtain ⟨A,hA⟩ := viscous_lift_map Lz
  have hζ := transport_subtract hL HL hn hk ho he h₀ hy hA
  have hpl := transport_plancherel hL hn hn1 hK (hres ν hn hv) hjet hA hζ W Z hW hZ
  have hK' := one_pos.trans_le hK
  rw [h₀] at hbound
  refine hpl.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_)
  have hhalf : ν ^ (-(1/2:ℝ)) * ν ^ (-(1/2:ℝ)) = ν⁻¹ := by
    rw [← Real.rpow_add hn, show -(1/2:ℝ) + -(1/2:ℝ) = -1 by norm_num,Real.rpow_neg_one]
  unfold viscousSize
  nth_rw 1 [← hhalf]
  ring

end PipePoiseuille
