-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighSignals
public import PipePoiseuille.Proofs.HighRoll
public import PipePoiseuille.Proofs.HighComparisons
public import PipePoiseuille.Proofs.HighStokesSup
public import PipePoiseuille.Proofs.HighAgmonSup

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace


/-! Assemble the estimates for the H³ interval. The remaining data are
provided separately on each slab. The time signals, initial bounds,
undifferentiated roll estimate, pipe H² estimate and physical norm
comparisons are derived here. -/

set_option maxHeartbeats 750000 in
theorem high_interval_estimates {Lz ν μ c0 Tmax C_pde c_ns : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hc0 : 0 < c0) (hc0' : c0 ≤ (1 / 4 : ℝ) * min lambda1Disk 1) (hμ0 : c0 * ν ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hH2_all : ∀ t : ℝ, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0 : ℝ, 0 ≤ t0 → t0 < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hi : ∀ T ∈ Ioo (0 : ℝ) Tmax, ∃ p q r : ℝ, HighInterval Lz ν μ c0 T Tmax C_pde c_ns u_in u P p q r) :
      ∃ (h_L2H2 dth_L2L2 h_LinfL2 E0h : ℝ → ℝ),
        ContinuousOn h_L2H2 (Set.Ico 0 Tmax) ∧ ContinuousOn dth_L2L2 (Set.Ico 0 Tmax) ∧
        ContinuousOn h_LinfL2 (Set.Ico 0 Tmax) ∧ ContinuousOn E0h (Set.Ico 0 Tmax) ∧
        h_L2H2 0 = 0 ∧ dth_L2L2 0 = 0 ∧ E0h 0 ≤ Lz ^ (-(1 / 2 : ℝ)) * normH3Pipe Lz u_in ∧
        (∀ T ∈ Set.Ico 0 Tmax, 0 ≤ h_L2H2 T ∧ 0 ≤ dth_L2L2 T ∧ 0 ≤ h_LinfL2 T ∧ 0 ≤ E0h T) ∧
        ∀ T ∈ Set.Ioo (0 : ℝ) Tmax,
          ∃ (v_LinfH2 v_L2H3
             v_LinfLinf dv_LinfL4 dv_L2L4 d2v_L2L4 dv_L2Linf
             E0h_dt wh_H2 wh_H3 E0z2 dtuz : ℝ) (F : TimeL2 (PipeJet Lz)),
            (0 ≤ v_LinfH2 ∧ 0 ≤ v_L2H3 ∧ 0 ≤ v_LinfLinf ∧ 0 ≤ dv_LinfL4 ∧
             0 ≤ dv_L2L4 ∧ 0 ≤ d2v_L2L4 ∧ 0 ≤ dv_L2Linf ∧ 0 ≤ E0h_dt ∧ 0 ≤ wh_H2 ∧ 0 ≤ wh_H3 ∧
             0 ≤ E0z2 ∧ 0 ≤ dtuz) ∧
            let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
            let dtW : ℝ → Space3 → Space3 := fun t x => deriv (fun s => w s x) t
            let v_LinfL2 := sSup ((fun t => normL2Pipe Lz (w t)) '' Set.Icc 0 T)
            let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Set.Icc 0 T)
            let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
            let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
            let dzv_LinfL2 := sSup ((fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (w t))) '' Set.Icc 0 T)
            let grad_dzv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)))
            let dtv_L2 := timeL2 T (fun t => normL2Pipe Lz (dtW t))
            let dtv_LinfL2 := sSup ((fun t => normL2Pipe Lz (dtW t)) '' Set.Ioo 0 T)
            let grad_dtv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (dtW t))
            h_L2H2 T = ‖F‖ ∧
            (( (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), normL2Pipe Lz (forcingField Lz μ u t) ≤ h_LinfL2 T) →
              BddAbove ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T) →
              ν * v_LinfH2 ≤ stokesConst Lz hL HL * (dtv_LinfL2 + dzv_LinfL2 + v_LinfL2 + h_LinfL2 T)) ∧
              ∃ K, 1 ≤ K ∧ 4 * K ^ 2 ≤ C_pde ∧
              EllipticTest PipeFirst K ν μ (dtv_L2 + grad_dtv_L2) gradv_L2L2 grad_dzv_L2 gradv_L2L2 (h_L2H2 T) v_L2H3) ∧
            v_LinfLinf ≤ Real.sqrt (agmonConst Lz) * v_LinfH1 ^ (1 / 2 : ℝ) * v_LinfH2 ^ (1 / 2 : ℝ) ∧
            dv_LinfL4 ≤ C_pde * v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ) ∧
            dv_L2L4 ≤ C_pde * gradv_L2L2 ^ (1 / 4 : ℝ) * v_L2H2 ^ (3 / 4 : ℝ) ∧
            d2v_L2L4 ≤ C_pde * v_L2H2 ^ (1 / 4 : ℝ) * v_L2H3 ^ (3 / 4 : ℝ) ∧
            dv_L2Linf ≤ C_pde * v_L2H2 ^ (1 / 2 : ℝ) * v_L2H3 ^ (1 / 2 : ℝ) ∧
            (∃ K U₀, DiskConstants K C_pde c_ns ∧
              (8 * diskTestsConst Lz hL HL ^ 3 * E0h T ≤ ν →
                E0h T ≤ 8 * diskTestsConst Lz hL HL ^ 3 *
                  (normH3Pipe Lz u_in + ν ^ (-(1 / 2 : ℝ)) * (v_LinfLinf * gradv_L2L2))) ∧
              DiskTests (diskLaw .rollTime Lz (c0 * ν) T u P) K ν c0 (ν * normH3Pipe Lz u_in + normH3Pipe Lz u_in ^ 2)
                (μ * (v_LinfLinf * gradv_L2L2) + (dtv_LinfL2 * dv_L2Linf + v_LinfLinf * grad_dtv_L2) +
                  c0 * ν ^ (1 / 2 : ℝ) * E0h T ^ 2) (E0h T) U₀ ∧
              0 ≤ U₀ ∧ U₀ ≤ E0h_dt ∧ E0h_dt ≤ U₀ + c0 * ν * E0h T ∧
              (ZeroStreakTrace Lz Tmax u → DiskTests (diskLaw .streakGradient Lz (c0 * ν) T u P) K ν c0 (normH3Pipe Lz u_in)
                (ν ^ (-(1 / 2 : ℝ)) * E0h T + (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4)) (E0h T) E0z2) ∧
              EllipticTest DiskSlice K ν (c0 * ν) E0h_dt (E0h T) (E0h T * wh_H2) 0 (v_LinfLinf * v_LinfH1) wh_H2 ∧
              EllipticTest DiskFirst K ν (c0 * ν) (ν ^ (-(1 / 2 : ℝ)) * E0h_dt) (ν ^ (-(1 / 2 : ℝ)) * E0h T)
                (ν ^ (-(1 / 2 : ℝ)) * E0h T * wh_H2) 0 (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) wh_H3 ∧
              StreakRate Lz T u K ν (E0h T) E0z2 (v_LinfLinf * v_L2H2 + dv_LinfL4 * dv_L2L4) dtuz) ∧
            UpperProducts u T Lz F C_pde ν μ v_LinfLinf dv_LinfL4 wh_H2 v_L2H3 d2v_L2L4 dv_L2Linf wh_H3 E0z2
              gradv_L2L2 grad_dtv_L2 dtuz E0h_dt dtv_LinfL2 v_LinfH1 (dth_L2L2 T) (h_LinfL2 T) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              Real.exp (μ * t) * normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ v_LinfH2 ∧
              Real.exp (c0 * ν * t) * normH1Disk (zeroModeHoriz Lz (u t)) ≤ E0h T ∧
              Real.exp (c0 * ν * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2 ∧
              normH1Pipe Lz (u t) ≤ (1 + Real.sqrt Lz) * (v_LinfH1 + E0h T + E0z2) ∧
              normLinfPipe Lz (u t) ≤ 100 * (Real.exp (-(c0 * ν * t)) * (wh_H2 + E0z2) + Real.exp (-μ * t) * v_LinfLinf) := by
  obtain ⟨p,q,r,hp,hq,hr,hp0,hq0,hn,ht⟩ := high_signal_build hL hs hi
  obtain ⟨hR,hR0,hRh,_⟩ := zeroRollEnergy_properties hL hν hc0.le hs
  have hu : normH1Pipe Lz u_in ≤ normH3Pipe Lz u_in :=
    (normH1Pipe_le_normH2Pipe _).trans (normH2Pipe_le_normH3Pipe _)
  refine ⟨p,q,r,zeroRollEnergy Lz ν c0 u,hp,hq,hr,hR,hp0,hq0,
    hR0.trans (mul_le_mul_of_nonneg_left hu (by positivity)), fun t h => ?_, ?_⟩
  · exact ⟨(hn t h).1, (hn t h).2.1, (hn t h).2.2, Real.sqrt_nonneg _⟩
  intro T hT
  let w := fun t => fluctuation Lz μ t (u t)
  let V := sSup ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T)
  let A := sSup ((fun t => normLinfPipe Lz (w t)) '' Ioo 0 T)
  let D := sSup ((fun t => Real.exp (c0 * ν * t) * normH2Disk (zeroModeHoriz Lz (u t))) '' Icc 0 T)
  let G := timeL2 T (fun t => normGradL2Pipe Lz (w t))
  have hV : 0 ≤ V := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
  have hA : 0 ≤ A := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
  have hD : 0 ≤ D := Real.sSup_nonneg (by
    rintro _ ⟨_, _, rfl⟩; exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  obtain ⟨M,B,J,Q,W,N,R,Z,Y,F,⟨hM,hB,hJ,hQ,hW,hN,hR',hZ,hY⟩,heq,hell,
    hi1,hi2,hi3,hi4,⟨K,U,hK,hdiff,hU,hUb,hUc,hst,h2,h3,hz⟩,hsec,hpt⟩ := ht T hT
  obtain ⟨hfl, hv, hagm⟩ := high_agmon_sup (μ := μ) hL hs hT hH2_all hH2_cont
  have hcomp := high_solution_comparisons hL hμ.le (mul_nonneg hc0.le hν.le) hs hT hH2_all hH2_cont
    (zeroRollEnergy_nonneg _ _ _ _ _) hZ hA (hRh T hT) hpt hfl
  refine ⟨V,M,A,B,J,Q,W,N,D,R,Z,Y,F,⟨hV,hM,hA,hB,hJ,hQ,hW,hN,hD,hR',hZ,hY⟩,
    heq,⟨?_,hell⟩,hagm,hi1,hi2,hi3,hi4,⟨K,U,hK,?_,hdiff,hU,hUb,hUc,hst,h2,h3,hz⟩,hsec,
    fun t h => ⟨hv t h, hRh T hT t h, hpt t h, by simpa only [neg_mul] using hcomp t h⟩⟩
  · intro hforce hdt
    exact high_stokes_sup (μ := μ) hL HL hν hμ.le (by linarith only [hμ1]) hs hT hH2_all hH2_cont
      hforce (hn T ⟨hT.1.le,hT.2⟩).2.2 hdt
  · intro hsmall
    have hc : c0 ≤ 1 / 4 := by linarith only [hc0', min_le_right lambda1Disk 1]
    have hroll := high_roll_bound hL HL hν hc0.le hc hμ0 hs hT le_rfl hsmall hA
      (show 0 ≤ G from ENNReal.toReal_nonneg) hfl le_rfl
    have hk : 1 ≤ diskTestsConst Lz hL HL := diskTestsConst_ge_one Lz hL HL
    exact hroll.trans (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (by positivity))

end PipePoiseuille
