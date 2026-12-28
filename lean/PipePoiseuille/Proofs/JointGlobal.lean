-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointSharp
public import PipePoiseuille.Proofs.JointTotal

/-! Recombination, exclusion of finite-time blow-up and uniqueness for the joint estimates. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


section
variable {Lz ν σ Tmax D d C : ℝ} {p : JointRegime} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ}

theorem joint_decay (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    (hc : 1 ≤ C) (hd : 0 ≤ d)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) Tmax) (he : JointEnergy p Lz ν σ C d u T)
    {t : ℝ} (htt : t ∈ Icc (0 : ℝ) T) :
    JointPoint p Lz ν σ (jointOut Lz C) d u t := by
  obtain ⟨hx, hy, hr, hz⟩ := joint_pointwise hL HL hn hn1 hs sol ht htt
  have hx' := hx.trans he.1
  have hy' := hy.trans he.2.1
  have hr' := hr.trans he.2.2.1
  have hz' := hz.trans he.2.2.2
  have hu := (sol.2.1 t htt.1 (htt.2.trans_lt ht.2)).1.1
  obtain ⟨htot₀,htot₁⟩ := joint_total hL hs htt.1 hu
  have hK : 2*C^3 ≤ jointOut Lz C := jointOut_ge hc
  have hC := (jointCost_le_cube hc).trans hK
  have hm₀ := joint_unweight (htot₀.trans (joint_sum hn hn1 hc hd p.low le_rfl hx' hr' hz'))
  have hm₁ := joint_unweight (htot₁.trans (joint_sum hn hn1 hc hd le_rfl p.high hy' hr' hz'))
  refine ⟨?_, ?_, ?_, ?_, hm₀, hm₁⟩
  · rw [neg_mul]; exact (joint_unweight hx').trans (by gcongr)
  · rw [neg_mul]; exact (joint_unweight hy').trans (by gcongr)
  · exact (joint_unweight hr').trans (by gcongr)
  · exact (joint_unweight hz').trans (by gcongr)

/-- The hypothesis in this reduction is exactly the two finite-interval
linear bounds in Appendix E applied with the actual force. -/
def JointTransfer (p : JointRegime) (Lz ν σ D d : ℝ) (u₀ : Space3 → Space3) : Prop :=
  ∀ {Tmax : ℝ} {u : RealFlow} {P : ℝ → Space3 → ℝ},
    IsStrongPertNSSolOn Lz ν u₀ Tmax u P → JointLinear p Lz ν σ D d u Tmax

theorem joint_global (hL : 0 < Lz) (HL : LinearInputs Lz hL) (loc : LocalTheory Lz)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    (hD : 0 ≤ D) (hu : InH10SigmaPipeR Lz u₀) (hd : normH1Pipe Lz u₀ ≤ d)
    (hsmall : d ≤ jointSmall (jointCost Lz hL HL D) (δ_low Lz hL HL) * ν ^ p.b)
    (lin : JointTransfer p Lz ν σ D d u₀) :
    let C := jointCost Lz hL HL D
    ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ),
      IsGlobalStrongPertNSSol Lz ν u₀ u P ∧ JointUnique Lz ν u₀ u ∧
      (∀ T > 0, JointEnergy p Lz ν σ C d u T) ∧
      ∀ t ≥ 0, JointPoint p Lz ν σ (jointOut Lz C) d u t := by
  intro C
  have hc : 1 ≤ C := jointCost_one hL HL D
  have hd' := (normH1Pipe_nonneg _ _).trans hd
  have hC : 0 < jointOut Lz C := one_pos.trans_le
    (hc.trans ((jointCost_le_cube hc).trans (jointOut_ge hc)))
  have ha {Tmax : ℝ} {u : RealFlow} {P : ℝ → Space3 → ℝ}
      (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) Tmax) :
      JointEnergy p Lz ν σ C d u T :=
    joint_energy hL HL hn hn1 hs hD hd hsmall sol (lin sol) ht
  have hp {Tmax : ℝ} {u : RealFlow} {P : ℝ → Space3 → ℝ}
      (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) Tmax) :
      JointPoint p Lz ν σ (jointOut Lz C) d u t := by
    obtain ⟨T,htT,hTm⟩ := exists_between ht.2
    have hm : T ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1.trans_lt htT, hTm⟩
    exact joint_decay hL HL hn hn1 hs hc hd' sol hm (ha sol hm) ⟨ht.1, htT.le⟩
  obtain ⟨huq,hmax,_⟩ := loc.ns_local_wellposedness ν hn
  obtain ⟨u,P,htop⟩ := hmax u₀ hu
  have glob : IsGlobalStrongPertNSSol Lz ν u₀ u P := by
    rcases htop with hg | ⟨Tmax, _, sol, blow⟩
    · exact hg
    exfalso
    obtain ⟨t, ht, htm, hl⟩ := blow (jointOut Lz C * ν ^ (-p.a₁) * d)
    have he := (hp sol ⟨ht, htm⟩).2.2.2.2.2
    have htime := mul_nonneg (mul_nonneg (c0Const_pos_and_lt HL).1.le hn.le) ht
    have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr htime)
    exact (not_lt_of_ge (he.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hexp) hd'))) hl
  refine ⟨u,P,glob,?_,?_,?_⟩
  · intro v Q hv t ht
    exact huq u₀ (t+1) v u Q P (hv _ (by linarith)) (glob _ (by linarith)) t ht (by linarith)
  · intro T ht
    exact ha (glob (T+1) (by linarith)) ⟨ht, by linarith⟩
  · intro t ht
    exact hp (glob (t+1) (by linarith)) ⟨ht, by linarith⟩

end

end PipePoiseuille
