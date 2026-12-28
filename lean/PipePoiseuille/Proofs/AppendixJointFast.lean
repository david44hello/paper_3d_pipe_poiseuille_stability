-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixJointEnergy
public import PipePoiseuille.Proofs.DrivenFast

/-!
# Appendix E.8, fast weight and H¹ data

Theorem 1.3 supplies a global solution. We apply the driven linear estimate
to the solution itself and close the coupled argument on the actual energies.
No decomposition into a homogeneous and a zero-data response is needed here
because both terms have the same losses in this row.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set

namespace AppendixJoint

variable {Lz ν σ D C η ε Tmax T d A : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}

private def FastLinear (Lz ν σ D d : ℝ) (u : RealFlow) (Tmax : ℝ) : Prop :=
  ∀ T ∈ Ioo (0:ℝ) Tmax,
    let Y := d + lowForcingNorm Lz σ u T
    jointE0 Lz ν σ u T ≤ D * ν ^ (-(33/16:ℝ)) * Y ∧
    jointE1 Lz ν σ u T ≤ D * ν ^ (-(131/48:ℝ)) * Y

private theorem fast_linear (cwz : CWZ2023Inputs) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    ∃ D : ℝ, 1 ≤ D ∧ C_low Lz hL HL ≤ D ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ nu0Of cwz Lz →
      c0Const * ν ≤ muOf cwz Lz ν ∧
      ∀ {Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ},
        IsStrongPertNSSolOn Lz ν u₀ Tmax u P →
        FastLinear Lz ν (muOf cwz Lz ν) D (normH1Pipe Lz u₀) u Tmax := by
  obtain ⟨K,hK,hres⟩ := theorem_1_1_at_cStar cwz Lz hL HL
  let F := Driven.fastCost cwz Lz hL HL K
  let M := max 1 (max (C_low Lz hL HL) F)
  have hf : F ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro ν hn hv
  have hs : c0Const * ν ≤ muOf cwz Lz ν :=
    (nu0_properties cwz hL HL hn hv (l := 2 * Real.pi / Lz)
      (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hL)])).2.2.2.1
  refine ⟨hs,?_⟩
  intro Tmax u₀ u P sol T ht
  have hμ := (mul_nonneg (c0Const_pos_and_lt HL).1.le hn.le).trans hs
  obtain ⟨H,p,q,r,hH,hp⟩ := joint_slices hL hn hμ sol ht
  obtain ⟨hx,hy⟩ := Driven.fast_energy cwz hL HL hn hv hK
    (fun s h v hsol => lemma_3_4_spectral_margin cwz hL HL hn hv s h v hsol)
    (fun s g v h hg hsol => ((hres ν hn hv).2.1 s g h hg).2 v hsol)
    (driven_self sol) sol.2.2.2.2.2.2.1.1 ht hH hp
  have hY := add_nonneg (normH1Pipe_nonneg Lz u₀)
    (lowForcingNorm_nonneg Lz (muOf cwz Lz ν) u T)
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf
    (Real.rpow_nonneg hn.le _)) hY), hy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hn.le _)) hY)⟩

private lemma cost_le (hD : 1 ≤ D) : D ≤ 4 * D ^ 5 ∧ D ^ 3 ≤ 4 * D ^ 5 := by
  have h₁ : D ≤ D ^ 3 := le_self_pow₀ hD (by decide)
  have h₂ : D ^ 3 ≤ D ^ 5 := pow_le_pow_right₀ hD (by decide)
  constructor <;> linarith only [h₁,h₂,hD]

/-- A comparison amplitude A also handles the case of vanishing data. -/
private theorem step (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    (hD : 1 ≤ D) (hlo : C_low Lz hL HL ≤ D)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (lin : FastLinear Lz ν σ D (normH1Pipe Lz u₀) u Tmax)
    (ht : T ∈ Ioo (0:ℝ) Tmax) (ha : normH1Pipe Lz u₀ ≤ A)
    (hr : zeroRollEnergy Lz ν c0Const u T ≤ δ_low Lz hL HL * ν) :
    let Y := A + lowForcingNorm Lz σ u T
    let B := 4 * D ^ 5
    zeroRollEnergy Lz ν c0Const u T ≤ B * (A + ν ^ (-(49/8:ℝ)) * Y ^ 2) ∧
    zeroStreakEnergy Lz ν c0Const u T ≤ B * (ν ^ (-(1:ℝ)) * A + ν ^ (-(57/8:ℝ)) * Y ^ 2) ∧
    lowForcingNorm Lz σ u T ≤ B * (ν ^ (-(45/8:ℝ)) * Y ^ 2 +
      ν ^ (-(187/48:ℝ)) * A * Y + ν ^ (-(481/48:ℝ)) * Y ^ 3) := by
  intro Y B
  have hd := normH1Pipe_nonneg Lz u₀
  have hA := hd.trans ha
  have hY : 0 ≤ Y := add_nonneg hA (lowForcingNorm_nonneg _ _ _ _)
  have hle : normH1Pipe Lz u₀ + lowForcingNorm Lz σ u T ≤ Y := add_le_add ha le_rfl
  have hx : 0 ≤ jointE0 Lz ν σ u T := Real.sqrt_nonneg _
  have hy : 0 ≤ jointE1 Lz ν σ u T := Real.sqrt_nonneg _
  have hR := zeroRollEnergy_nonneg Lz ν c0Const u T
  have hZ := zeroStreakEnergy_nonneg Lz ν c0Const u T
  obtain ⟨x,y⟩ := lin T ht
  obtain ⟨a,b,f⟩ := joint_physical hL HL hn hn1 hs sol ht hr
  obtain ⟨ha',hb',hf⟩ := route1_nonlinear_derivation hn hn1 hA hY hD hx hy
    (x.trans (mul_le_mul_of_nonneg_left hle (by positivity)))
    (y.trans (mul_le_mul_of_nonneg_left hle (by positivity)))
    (a.trans (by gcongr)) (b.trans (by gcongr))
    (f.trans (mul_le_mul_of_nonneg_right hlo (by positivity)))
  have hB : D^3 ≤ B := (cost_le hD).2
  exact ⟨ha'.trans (mul_le_mul_of_nonneg_right hB (by positivity)),
    hb'.trans (mul_le_mul_of_nonneg_right hB (by positivity)),hf⟩

private structure Small (B η ε : ℝ) : Prop where
  pos : 0 < ε
  quarter : 4*ε ≤ 1
  force : B * (4*ε + 2*ε + 8*ε^2) ≤ 1/2
  roll : B * (ε + 4*ε^2) ≤ η/2

private lemma small_exists (hC : 1 ≤ C) (hη : 0 < η) : ∃ ε, Small C η ε := by
  let e := min (1 / (32*C)) (η / (16*C))
  have he : 0 < e := lt_min (div_pos one_pos (by positivity)) (div_pos hη (by positivity))
  have h₁ : 32*C*e ≤ 1 := (le_div_iff₀' (by positivity : 0 < 32*C)).mp (min_le_left _ _)
  have h₂ : 16*C*e ≤ η := (le_div_iff₀' (by positivity : 0 < 16*C)).mp (min_le_right _ _)
  have h₃ : 4*e ≤ 1 := by linarith only [h₁,le_mul_of_one_le_left he.le hC,he]
  have h₄ : C*e^2 ≤ C*e :=
    mul_le_mul_of_nonneg_left (by nlinarith only [h₃,he]) (zero_le_one.trans hC)
  exact ⟨e,he,h₃,by linarith only [h₁,h₄],by linarith only [h₂,h₄,hη]⟩

private theorem control (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    (hD : 1 ≤ D) (hlo : C_low Lz hL HL ≤ D)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (lin : FastLinear Lz ν σ D (normH1Pipe Lz u₀) u Tmax)
    (he : Small (4*D^5) (δ_low Lz hL HL) ε)
    (hd : normH1Pipe Lz u₀ ≤ ε * ν ^ (45/8:ℝ))
    (ht : T ∈ Ioo (0:ℝ) Tmax) :
    lowForcingNorm Lz σ u T ≤ normH1Pipe Lz u₀ ∧
    zeroRollEnergy Lz ν c0Const u T ≤ δ_low Lz hL HL * ν := by
  let B := 4*D^5
  let η := δ_low Lz hL HL
  let H := lowForcingNorm Lz σ u
  let R := zeroRollEnergy Lz ν c0Const u
  let m := ε * ν ^ (45/8:ℝ)
  have hη : 0 < η := δ_low_pos _ _ _
  have hB : 1 ≤ B := hD.trans (cost_le hD).1
  have hm : 0 < m := mul_pos he.pos (Real.rpow_pos_of_pos hn _)
  have hc := (c0Const_pos_and_lt HL).1.le
  have hH : ContinuousOn H (Ico 0 Tmax) :=
    lowForcingNorm_continuousOn hL ((mul_nonneg hc hn.le).trans hs) sol
  have hR : ContinuousOn R (Ico 0 Tmax) := (zeroRollEnergy_properties hL hn hc sol).1
  have compare (a : ℝ) (ha : 0 < a) (hda : normH1Pipe Lz u₀ ≤ a) (ham : a ≤ m) :
      H T ≤ a ∧ R T ≤ η*ν := by
    let Y := fun t => a + H t
    have hY : ContinuousOn Y (Ico 0 Tmax) := continuousOn_const.add hH
    have close := fun {y : ℝ} (hy : 0 ≤ y) (hle : y ≤ 2*a) =>
      route1_bootstrap_closure_algebra hn hn1 hB he.pos hη ha.le ham hy hle he.force he.roll
    have hi : R 0 ≤ B*a := (joint_initial hL HL hn hn1 hs sol).trans
      (mul_le_mul (hlo.trans (cost_le hD).1) hda (normH1Pipe_nonneg _ _) (zero_le_one.trans hB))
    have hstart : B*a ≤ η*ν/2 := by
      have h := (close (le_refl (0:ℝ)) (by positivity)).2
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hb : 0 < η*ν/2 := by positivity
    have boot : ∀ t ∈ Ico (0:ℝ) Tmax, Y t ≤ 2*a ∧ R t ≤ 2*(η*ν/2) := by
      apply continuity_bootstrap_coupled sol.1 ha hb hY hR
      · unfold Y H
        rw [lowForcingNorm_zero]
        linarith only [ha]
      · linarith only [hi,hstart,hb]
      intro t htm prev
      obtain ⟨hy,hr⟩ := prev t ⟨htm.1.le,le_rfl⟩
      have hr' : R t ≤ η*ν := by linarith only [hr]
      obtain ⟨hroll,_,hforce⟩ := step hL HL hn hn1 hs hD hlo sol lin htm hda hr'
      have hy₀ : 0 ≤ Y t := add_nonneg ha.le (lowForcingNorm_nonneg _ _ _ _)
      obtain ⟨h₁,h₂⟩ := close hy₀ hy
      exact ⟨(add_le_add (le_refl a) hforce).trans h₁,
        (hroll.trans h₂).trans (by linarith only [hb])⟩
    obtain ⟨hy,hr⟩ := boot T ⟨ht.1.le, ht.2⟩
    unfold Y at hy
    exact ⟨by linarith only [hy], by linarith only [hr]⟩
  refine ⟨?_,(compare m hm hd le_rfl).2⟩
  -- Taking positive comparison amplitudes down to the norm includes d = 0.
  by_contra! h
  obtain ⟨a,ha,hlt⟩ := exists_between h
  have hp : 0 < a := (normH1Pipe_nonneg _ _).trans_lt ha
  exact (not_lt_of_ge ((compare (min a m) (lt_min hp hm) (le_min ha.le hd)
    (min_le_right _ _)).1.trans (min_le_left _ _))) hlt

private lemma mean_scale {Y : ℝ} (hn : 0 < ν) (hn1 : ν ≤ 1)
    (hd : 0 ≤ d) (hε : 4*ε ≤ 1) (hs : d ≤ ε * ν ^ (45/8:ℝ))
    (hy : 0 ≤ Y) (hY : Y ≤ 2*d) :
    d + ν ^ (-(49/8:ℝ)) * Y^2 ≤ 2 * ν ^ (-(1/2:ℝ)) * d := by
  have h₀ := le_mul_of_one_le_left hd (rpow_one_le_of_nonpos hn hn1
    (by norm_num : 0 ≤ (1/2:ℝ)))
  have h₁ : ν ^ (-(49/8:ℝ)) * Y^2 ≤ ν ^ (-(1/2:ℝ)) * d := by
    calc
      _ ≤ ν ^ (-(49/8:ℝ)) * (2*d)^2 := by gcongr
      _ = ν ^ (-(49/8:ℝ)) * (4*d) * d := by ring
      _ ≤ ν ^ (-(49/8:ℝ)) * ν ^ (45/8:ℝ) * d := by
        have h : 4*d ≤ ν ^ (45/8:ℝ) := by
          linarith only [hs, mul_le_of_le_one_left (Real.rpow_nonneg hn.le (45/8:ℝ)) hε]
        gcongr
      _ = _ := by rw [← Real.rpow_add hn]; norm_num
  linarith only [h₀,h₁]

private lemma scale_streak {Y : ℝ} (hn : 0 < ν) :
    ν * (C * (ν ^ (-(1:ℝ)) * d + ν ^ (-(57/8:ℝ)) * Y^2)) =
      C * (d + ν ^ (-(49/8:ℝ)) * Y^2) := by
  have h : ν * ν ^ (-(57/8:ℝ)) = ν ^ (-(49/8:ℝ)) := by
    conv_lhs => lhs; rw [← Real.rpow_one ν]
    rw [← Real.rpow_add hn]; norm_num
  rw [Real.rpow_neg_one, mul_left_comm, mul_add, ← mul_assoc, mul_inv_cancel₀ hn.ne',
    one_mul, ← mul_assoc ν, h]

private theorem fast_bounds (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    (hD : 1 ≤ D) (hlo : C_low Lz hL HL ≤ D)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (lin : FastLinear Lz ν σ D (normH1Pipe Lz u₀) u Tmax)
    (he : Small (4*D^5) (δ_low Lz hL HL) ε)
    (hd : normH1Pipe Lz u₀ ≤ ε * ν ^ (45/8:ℝ))
    (ht : T ∈ Ioo (0:ℝ) Tmax) :
    let d := normH1Pipe Lz u₀
    let C := 2 * (4*D^5)
    jointE0 Lz ν σ u T ≤ C * ν ^ (-(33/16:ℝ)) * d ∧
    jointE1 Lz ν σ u T ≤ C * ν ^ (-(131/48:ℝ)) * d ∧
    zeroRollEnergy Lz ν c0Const u T ≤ C * ν ^ (-(1/2:ℝ)) * d ∧
    ν * zeroStreakEnergy Lz ν c0Const u T ≤ C * ν ^ (-(1/2:ℝ)) * d := by
  intro d C
  let B := 4*D^5
  let Y := d + lowForcingNorm Lz σ u T
  have hd₀ : 0 ≤ d := normH1Pipe_nonneg _ _
  have hy : 0 ≤ Y := add_nonneg hd₀ (lowForcingNorm_nonneg _ _ _ _)
  obtain ⟨hf,hr⟩ := control hL HL hn hn1 hs hD hlo sol lin he hd ht
  have hY : Y ≤ 2*d := by rw [two_mul]; exact add_le_add le_rfl hf
  have enlarge (a : ℝ) : D * ν ^ (-a) * Y ≤ C * ν ^ (-a) * d := by
    have hDB : D ≤ B := (cost_le hD).1
    have hB := hD.trans hDB
    calc
      _ ≤ B * ν ^ (-a) * (2*d) := by gcongr
      _ = _ := by change _ = 2*B * ν ^ (-a) * d; ring
  obtain ⟨hx,hy'⟩ := lin T ht
  obtain ⟨ha,hb,_⟩ := step hL HL hn hn1 hs hD hlo sol lin ht le_rfl hr
  have hmean : B * (d + ν ^ (-(49/8:ℝ)) * Y^2) ≤ C * ν ^ (-(1/2:ℝ)) * d :=
    (mul_le_mul_of_nonneg_left (mean_scale hn hn1 hd₀ he.quarter hd hy hY)
      (by unfold B; positivity : 0 ≤ B)).trans_eq (by change _ = 2*B * _ * d; ring)
  exact ⟨hx.trans (enlarge _),hy'.trans (enlarge _),ha.trans hmean,
    (mul_le_mul_of_nonneg_left hb hn.le).trans ((scale_streak hn).le.trans hmean)⟩

/-- A priori version for any given global solution. All constants are fixed
before choosing the viscosity, initial field, solution or time horizon. -/
theorem fast_h1_estimates (cwz : CWZ2023Inputs) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ nu0Of cwz Lz →
    ∀ u₀ : Space3 → Space3, normH1Pipe Lz u₀ ≤ ε * ν ^ (45/8:ℝ) →
    ∀ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P →
    ∀ T ≥ 0, AppendixJointEnergy Lz ν (muOf cwz Lz ν) C (normH1Pipe Lz u₀)
      (33/16) (131/48) (-(1/2)) u T := by
  obtain ⟨M,hM,hlo,hlin⟩ := fast_linear cwz hL HL
  obtain ⟨ε,he⟩ := small_exists (hM.trans (cost_le hM).1) (δ_low_pos Lz hL HL)
  let K := 2 * (4*M^5)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨ε,2*K,he.pos,by positivity,?_⟩
  intro ν hn hv u₀ hd u P hg
  have hn1 := hv.trans (nu0Of_pos_and_lt_one cwz hL HL).2.le
  obtain ⟨hs,lin⟩ := hlin ν hn hv
  apply pack hL hn (c0Const_pos_and_lt HL).1.le hK.le (normH1Pipe_nonneg _ _) hg
  intro T ht
  have sol := hg (T+1) (by linarith)
  rw [min_eq_right (by norm_num : -(1/2:ℝ) ≤ 0)]
  exact fast_bounds hL HL hn hn1 hs hM hlo sol (lin sol) he hd (T := T) ⟨ht, by linarith⟩

end AppendixJoint

/-- Proposition E.8, fast H¹ row. Here b = k = 45/8 and r = -1/2.
The individual losses are ν^(-1/2) for the rolls and ν^(-3/2) for the streak. -/
theorem appendix_joint_fast_h1 (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (low : LowInputs Lz hL) :
    ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ u₀ : Space3 → Space3, InH10SigmaPipeR Lz u₀ →
    normH1Pipe Lz u₀ ≤ ε * ν ^ (45/8:ℝ) →
    ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
      JointUnique Lz ν u₀ u ∧
      ∀ T ≥ 0, AppendixJointEnergy Lz ν (muOf cwz Lz ν) C (normH1Pipe Lz u₀)
        (33/16) (131/48) (-(1/2)) u T := by
  obtain ⟨_,_,_,_,_,thm⟩ := theorem_1_3_proof cwz
  obtain ⟨_,N,e,_,hN,hN',he,_,exist⟩ := thm Lz hL low
  obtain ⟨ε,C,hε,hC,est⟩ := AppendixJoint.fast_h1_estimates cwz hL low.toLinearInputs
  have hn₀ := (nu0Of_pos_and_lt_one cwz hL low.toLinearInputs).1
  refine ⟨min N (nu0Of cwz Lz), min e ε, C, lt_min hN hn₀,
    (min_le_left _ _).trans_lt hN', lt_min he hε, hC, ?_⟩
  intro ν hn hv u₀ hu hd
  have hp := Real.rpow_nonneg hn.le (45/8:ℝ)
  obtain ⟨u,P,hg,hq,_⟩ := exist ν hn (hv.trans (min_le_left _ _)) u₀ hu
    (hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp))
  exact ⟨u,P,hg,hq,est ν hn (hv.trans (min_le_right _ _)) u₀
    (hd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp)) u P hg⟩

end PipePoiseuille
