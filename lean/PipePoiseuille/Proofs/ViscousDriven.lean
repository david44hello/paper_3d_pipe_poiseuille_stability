-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ViscousFactors
public import PipePoiseuille.Proofs.DrivenFast

/-! The viscous energy of an actual response from the two-factor estimate and the transverse Poincaré bound. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


namespace Driven

set_option maxHeartbeats 900000 in
theorem viscous_energy {Lz ν T Tmax K M N : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hk : 1 ≤ K) (hf : TwoFactors Lz ν K)
    (hres : ∀ (s : ℂ) (g v : Space3 → Space3C), -(c0Const*ν) ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    {u₀ : Space3 → Space3} {carrier u : RealFlow} {P : ℝ → Space3 → ℝ}
    (sol : DrivenOn carrier Lz ν u₀ Tmax u P) (hcar : CarrierSmooth Tmax carrier)
    (ht : T ∈ Ioo (0 : ℝ) Tmax)
    {F : TimeL2 (PipeSlice Lz)} {p q r : TimeL2 ℝ}
    (hF : lowForcingNorm Lz (c0Const*ν) carrier T = ‖F‖)
    (hs : ProductSlices Lz (c0Const*ν) T carrier p q r F)
    (hp : timeL2 T (fun s => normL2Pipe Lz (fluctuation Lz (c0Const*ν) s (u s))) ≤
      timeL2 T (fun s => normGradL2Pipe Lz (fluctuation Lz (c0Const*ν) s (u s)))) :
    let D := viscousCost (stokesConst Lz hL HL) K
    let A := viscousSize ν (normH1Pipe Lz u₀) (lowForcingNorm Lz (c0Const*ν) carrier T)
    jointE0 Lz ν (c0Const*ν) u T ≤ D * ν ^ (-(1:ℝ)) * A ∧
    jointE1 Lz ν (c0Const*ν) u T ≤ D * ν ^ (-(5/3:ℝ)) * A := by
  intro D A
  let σ := c0Const * ν
  let w := fun s => fluctuation Lz σ s (u s)
  let a := normH1Pipe Lz u₀
  have ha : 0 ≤ a := normH1Pipe_nonneg _ _
  have hσ : 0 < σ := mul_pos (c0Const_pos_and_lt HL).1 hn
  have hσ' : σ ≤ ν / 4 := by
    have hc : c0Const ≤ 1/4 :=
      mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1)
    unfold σ; linarith only [mul_le_mul_of_nonneg_right hc hn.le]
  have hhalf : σ ≤ 1/2 := by linarith only [hσ',hn1]
  have hrep := productSlices_force hs
  obtain ⟨V,U,H,_,hu₀,hfields,ho⟩ :=
    build_forced_orbit HL hn hσ hhalf hres sol hcar ht F hrep
  obtain ⟨W,hW⟩ := lift_map Lz
  obtain ⟨Z,hZ⟩ := axial_map Lz
  have hU := hf ht.1 ho (truncated_force hL ht.2 hcar hfields hrep) W Z hW hZ
  have hX : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → ∀ᵐ x ∂pipeMeasure Lz,
      U t x = realToComplex (w t x) := hfields.mono fun _ h => h.1
  have hN : viscousSize ν ‖V 0‖ ‖H‖ ≤ viscousSize ν a ‖F‖ :=
    add_le_add (hu₀.trans (normL2Pipe_le_normH1Pipe _))
      (mul_le_mul_of_nonneg_left (force_bound hfields) (Real.rpow_nonneg hn.le _))
  have hfactor := hU.trans (mul_le_mul_of_nonneg_left hN (by positivity))
  have hzr := (le_add_of_nonneg_left (norm_nonneg _)).trans hfactor
  have hwr := (le_add_of_nonneg_right (norm_nonneg _)).trans hfactor
  let R := fun t => ‖W.compLp U t‖
  have hR : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp _).norm.restrict _
  have hRae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (WfieldR (w t)) ≤ R t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hX,
      ae_restrict_of_ae (W.coeFn_compLp U)] with t htx hx hw
    unfold R
    rw [hw]
    exact (lift_slice_real hW (hx htx)).le
  have hFae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ∀ᵐ x ∂pipeMeasure Lz, F t x = nonZeroAxialR Lz (weightedConvection σ t (carrier t)) x := by
    filter_upwards [hrep] with t hr ht'
    rw [ite_eq_left ht'] at hr
    exact hr
  have hst := stokes_energy_W hL HL hn hn1 hσ.le hhalf sol ht hFae hR hRae
  let G := timeL2 T (fun s => normGradL2Pipe Lz (w s))
  let B := ‖W.compLp U‖ * ‖Z.compLp U‖
  let L := sSup ((fun s => normL2Pipe Lz (w s)) '' Icc 0 T)
  have hkin := build_kinetic_data_none (K := 1) (C := 32) (a := a) (B := B) (H := ‖F‖)
    hL hn hσ.le sol hcar ht le_rfl (by norm_num) 1 le_rfl
    (by rw [one_mul]; exact normL2Pipe_le_normH1Pipe _) ha le_rfl hFae
  have hpc : 2*ν*timeL2 T (fun s => normL2Pipe Lz (w s))^2 ≤ 2*(L^2+ν*G^2) := by
    have hf' := pow_le_pow_left₀ (show 0 ≤ timeL2 T (fun s => normL2Pipe Lz (w s))
      from ENNReal.toReal_nonneg) hp 2
    linarith only [mul_le_mul_of_nonneg_left hf' hn.le, sq_nonneg L]
  have he := viscous_work hn hσ.le hσ' (by unfold B; positivity) (norm_nonneg F) hkin
    (kinetic_equation hL sol hcar ht.2 none (by simp [axialOrTemporal]))
    (viscous_lift hW hZ hX) hpc
  have heq : jointE0 Lz ν σ u T ^ 2 = 2*(L^2+ν*G^2) := Real.sq_sqrt (by positivity)
  have hg : ν * G^2 ≤ jointE0 Lz ν σ u T ^ 2 := by
    rw [heq]; linarith only [sq_nonneg L, mul_nonneg hn.le (sq_nonneg G)]
  dsimp only [D,A]
  rw [hF]
  apply viscous_algebra hn hn1 ha (norm_nonneg F) (stokesConst_ge_one Lz hL HL) hk
    (norm_nonneg (W.compLp U)) (norm_nonneg (Z.compLp U)) hwr hzr (heq.le.trans he) hg
  unfold jointE1
  dsimp only
  rw [Real.sq_sqrt (by positivity)]
  refine hst.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (stokesConst_ge_one Lz hL HL)))
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ timeL2 T R from ENNReal.toReal_nonneg)
      (localNorm_le T (W.compLp U)) 2) (Real.rpow_nonneg hn.le _))) le_rfl

end Driven
end PipePoiseuille
