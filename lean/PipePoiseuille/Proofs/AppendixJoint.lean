-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixJointFast
public import PipePoiseuille.Proofs.JointAssembly
public import PipePoiseuille.Proofs.TransportConclusion

/-! # Appendix E.8, uniform estimates in the three cases of the table -/

@[expose] public section
noncomputable section
namespace PipePoiseuille

open MeasureTheory Set

/-- Sum of a supremum and the viscosity-weighted time norm, as in Appendix E.
The closed-interval supremum includes both endpoint traces. -/
def appendixEnergySum (ν T : ℝ) (f g : ℝ → ℝ) : ℝ :=
  sSup (f '' Icc 0 T) + Real.sqrt ν * timeL2 T g

/-- The four additive norms in the order E₀, E₁, E₀,h and E₀,z. -/
def AppendixJointSums (Lz ν σ C d a₀ a₁ r : ℝ) (u : RealFlow) (T : ℝ) : Prop :=
  let w := fun t => fluctuation Lz σ t (u t)
  let ρ := fun t => Real.exp (c0Const * ν * t)
  AppendixJointBounds ν C d a₀ a₁ r
    (appendixEnergySum ν T (fun t => normL2Pipe Lz (w t)) (fun t => normGradL2Pipe Lz (w t)))
    (appendixEnergySum ν T (fun t => normH1Pipe Lz (w t)) (fun t => normH2Pipe Lz (w t)))
    (appendixEnergySum ν T (fun t => ρ t * normH1Disk (zeroModeHoriz Lz (u t)))
      (fun t => ρ t * normH2Disk (zeroModeHoriz Lz (u t))))
    (appendixEnergySum ν T (fun t => ρ t * normH1Disk (zeroModeAxial Lz (u t)))
      (fun t => ρ t * normH2Disk (zeroModeAxial Lz (u t))))

section
variable {Lz ν σ C d a₀ a₁ r T : ℝ} {u : RealFlow}

private lemma sum_le_double (hn : 0 < ν) (x y : ℝ) :
    x + Real.sqrt ν * y ≤ 2 * Real.sqrt (x^2 + ν*y^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h := sq_nonneg (x - Real.sqrt ν * y)
  have hy := mul_nonneg hn.le (sq_nonneg y)
  nlinarith only [h,hy,sq_nonneg x,congrArg (fun z => z*y^2) (Real.sq_sqrt hn.le)]

/-- Conversion to the paper's sum convention costs a universal factor of two,
also for the combined mean estimate. -/
theorem AppendixJointEnergy.sums (hn : 0 < ν)
    (h : AppendixJointEnergy Lz ν σ C d a₀ a₁ r u T) :
    AppendixJointSums Lz ν σ (2*C) d a₀ a₁ r u T := by
  obtain ⟨hx,hy,ha,hb,hm⟩ := h
  have h₀ (x y : ℝ) : x + Real.sqrt ν * y ≤ 2 * Real.sqrt (2 * (x^2 + ν*y^2)) :=
    (sum_le_double hn x y).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (by norm_num))
  have twice {x K : ℝ} (h : x ≤ K) : 2*x ≤ 2*K := mul_le_mul_of_nonneg_left h (by norm_num)
  unfold AppendixJointSums appendixEnergySum
  dsimp only
  refine ⟨(h₀ _ _).trans ((twice hx).trans_eq (by ring)),
    (sum_le_double hn _ _).trans ((twice hy).trans_eq (by ring)),
    (sum_le_double hn _ _).trans ((twice ha).trans_eq (by ring)),
    (sum_le_double hn _ _).trans ((twice hb).trans_eq (by ring)),?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left (sum_le_double hn _ _) hn.le)
    (sum_le_double hn _ _)).trans ?_
  rw [mul_left_comm ν, ← mul_add]
  exact (twice hm).trans_eq (by ring)

theorem AppendixJointEnergy.mono {K : ℝ} (hn : 0 < ν) (hd : 0 ≤ d) (hC : C ≤ K)
    (h : AppendixJointEnergy Lz ν σ C d a₀ a₁ r u T) :
    AppendixJointEnergy Lz ν σ K d a₀ a₁ r u T := by
  obtain ⟨hx,hy,ha,hb,hm⟩ := h
  exact ⟨hx.trans (by gcongr),hy.trans (by gcongr),ha.trans (by gcongr),
    hb.trans (by gcongr),hm.trans (by gcongr)⟩

end

/-- The same constants work in both norm conventions and for all finite T. -/
def AppendixJointUniform (Lz ν σ C d a₀ a₁ r : ℝ) (u : RealFlow) : Prop :=
  ∀ T ≥ 0, AppendixJointEnergy Lz ν σ C d a₀ a₁ r u T ∧
    AppendixJointSums Lz ν σ C d a₀ a₁ r u T

private theorem uniform_of_energy {Lz ν σ C K d a₀ a₁ r : ℝ} {u : RealFlow}
    (hn : 0 < ν) (hd : 0 ≤ d) (hK : 0 ≤ K) (hle : C ≤ K)
    (h : ∀ T ≥ 0, AppendixJointEnergy Lz ν σ C d a₀ a₁ r u T) :
    AppendixJointUniform Lz ν σ (2*K) d a₀ a₁ r u := by
  intro T ht
  have he := AppendixJointEnergy.mono hn hd hle (h T ht)
  exact ⟨AppendixJointEnergy.mono hn hd (by linarith only [hK]) he,
    AppendixJointEnergy.sums hn he⟩

/-- The fast H¹ row with the additive norms as well as the project's energies. -/
theorem appendix_joint_fast_h1_uniform (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (low : LowInputs Lz hL) :
    ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ u₀ : Space3 → Space3, InH10SigmaPipeR Lz u₀ →
    normH1Pipe Lz u₀ ≤ ε * ν ^ (45/8:ℝ) →
    ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
      JointUnique Lz ν u₀ u ∧
      AppendixJointUniform Lz ν (muOf cwz Lz ν) C (normH1Pipe Lz u₀) (33/16) (131/48) (-(1/2)) u := by
  obtain ⟨N,e,K,hN,hN',he,hK,h⟩ := appendix_joint_fast_h1 cwz hL low
  refine ⟨N,e,2*K,hN,hN',he,by positivity,?_⟩
  intro ν hn hv u₀ hu hd
  obtain ⟨u,P,hg,hq,hb⟩ := h ν hn hv u₀ hu hd
  exact ⟨u,P,hg,hq,uniform_of_energy hn (normH1Pipe_nonneg _ _) hK.le le_rfl hb⟩

/-- The larger-data argument already estimates the actual energies on (0,∞).
Here we keep them, add T = 0 and express the mean gain in the table notation. -/
private theorem larger_energy {Lz ν σ C d : ℝ} {p : JointRegime}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hn : 0 < ν) (hc : 0 ≤ c0Const) (hC : 1 ≤ C) (hd : 0 ≤ d)
    (hg : IsGlobalStrongPertNSSol Lz ν u₀ u P)
    (h : ∀ T > 0, JointEnergy p Lz ν σ C d u T) :
    ∀ T ≥ 0, AppendixJointEnergy Lz ν σ (2*(2*C^3)) d p.a₀ p.a₁ (p.b-p.k-1/2) u T := by
  apply AppendixJoint.pack hL hn hc (by positivity) hd hg
  intro T ht
  have hr : 0 ≤ p.b-p.k-1/2 := by linarith only [p.small]
  rw [min_eq_left hr, Real.rpow_zero, mul_one]
  obtain ⟨hx,hy,ha,hb⟩ := h T ht
  have hle := jointCost_le_cube hC
  refine ⟨hx.trans (by gcongr),hy.trans (by gcongr),ha,?_⟩
  refine (mul_le_mul_of_nonneg_left hb hn.le).trans_eq ?_
  rw [Real.rpow_neg_one]
  field_simp

/-- Proposition E.8 with one set of constants. In the smooth case the stronger
smallness condition gives the fast estimate for the very same solution. -/
def AppendixJointTable (cwz : CWZ2023Inputs) (Lz : ℝ) : Prop :=
  ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    (∀ u₀ : Space3 → Space3, InH10SigmaPipeR Lz u₀ →
      normH1Pipe Lz u₀ ≤ ε * ν ^ (45/8:ℝ) →
      ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
        JointUnique Lz ν u₀ u ∧
        AppendixJointUniform Lz ν (muOf cwz Lz ν) C (normH1Pipe Lz u₀)
          (33/16) (131/48) (-(1/2)) u) ∧
    (∀ u₀ : Space3 → Space3, InH3Pipe Lz u₀ → InH10SigmaPipeR Lz u₀ →
      normH3Pipe Lz u₀ ≤ ε * ν ^ (173/48:ℝ) →
      ∃ (u : RealFlow) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
        JointUnique Lz ν u₀ u ∧
        AppendixJointUniform Lz ν (c0Const*ν) C (normH3Pipe Lz u₀) (5/8) (5/4) (5/12) u ∧
        (normH3Pipe Lz u₀ ≤ ε * ν ^ (25/6:ℝ) →
          AppendixJointUniform Lz ν (muOf cwz Lz ν) C (normH3Pipe Lz u₀) (5/8) (5/4) (47/48) u))

/-- The two smooth transfers of JointAssembly suffice to add both H³ rows
to the fast H¹ estimate. -/
theorem appendix_joint_of_smooth_linear (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (low : LowInputs Lz hL) (smooth : SmoothLinear cwz Lz) : AppendixJointTable cwz Lz := by
  obtain ⟨N,e,K,hN,hN',he,hK,h₁⟩ := appendix_joint_fast_h1 cwz hL low
  obtain ⟨M,D,hM,hM',hD,lin⟩ := smooth
  let HL := low.toLinearInputs
  let C := jointCost Lz hL HL D
  let s := jointSmall C (δ_low Lz hL HL)
  let B := max K (2*(2*C^3))
  have hC : 1 ≤ C := jointCost_one hL HL D
  have hs : 0 < s := jointSmall_pos hC (δ_low_pos Lz hL HL)
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  have hc := (c0Const_pos_and_lt HL).1.le
  refine ⟨min N M,min e s,2*B,lt_min hN hM,(min_le_left _ _).trans_lt hN',
    lt_min he hs,by positivity,?_⟩
  intro ν hn hv
  have hv' := hv.trans (min_le_right _ _)
  have hn1 := hv'.trans hM'.le
  constructor
  · intro u₀ hu hd
    obtain ⟨u,P,hg,hq,hb⟩ := h₁ ν hn (hv.trans (min_le_left _ _)) u₀ hu
      (hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
    exact ⟨u,P,hg,hq,uniform_of_energy hn (normH1Pipe_nonneg _ _) hB.le (le_max_left _ _) hb⟩
  intro u₀ hu₃ hu hd
  have hnorm : normH1Pipe Lz u₀ ≤ normH3Pipe Lz u₀ :=
    (normH1Pipe_le_normH2Pipe _).trans (normH2Pipe_le_normH3Pipe _)
  have hd₀ := normH3Pipe_nonneg Lz u₀
  have small {b : ℝ} (h : normH3Pipe Lz u₀ ≤ min e s * ν ^ b) :
      normH3Pipe Lz u₀ ≤ s * ν ^ b :=
    h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  obtain ⟨hμ,hdata⟩ := lin ν hn hv'
  obtain ⟨lv,lf⟩ := hdata u₀ hu₃ hu
  obtain ⟨u,P,hg,hq,hev,_⟩ := joint_global (p := smoothViscous) hL HL low.toLocalTheory
    hn hn1 le_rfl hD hu hnorm (small hd) lv
  have hle : 2*(2*C^3) ≤ B := le_max_right _ _
  refine ⟨u,P,hg,hq,?_,?_⟩
  · rw [show (5/12:ℝ) = smoothViscous.b - smoothViscous.k - 1/2 by norm_num [smoothViscous]]
    exact uniform_of_energy hn hd₀ hB.le hle (larger_energy hL hn hc hC hd₀ hg hev)
  intro hf
  have hef : ∀ T > 0, JointEnergy smoothFast Lz ν (muOf cwz Lz ν) C (normH3Pipe Lz u₀) u T := by
    intro T ht
    have sol := hg (T+1) (by linarith)
    exact joint_energy hL HL hn hn1 hμ hD hnorm (small hf) sol (lf sol) ⟨ht, by linarith⟩
  rw [show (47/48:ℝ) = smoothFast.b - smoothFast.k - 1/2 by norm_num [smoothFast]]
  exact uniform_of_energy hn hd₀ hB.le hle (larger_energy hL hn hc hC hd₀ hg hef)

/-- All three rows using the existing smooth-data hypotheses of JointAssembly.
The separate H¹ result above uses neither of these two hypotheses. -/
theorem appendix_joint (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (low : LowInputs Lz hL) (factors : ViscousFactors Lz) (reg : LinearRegularity Lz) :
    AppendixJointTable cwz Lz :=
  appendix_joint_of_smooth_linear cwz hL low
    ((viscous_transfers cwz hL low.toLinearInputs factors).2 reg)

/-- Proposition E.8 in uniform finite-interval form. All three rows use one
choice of cutoff and constants. The two-factor estimate comes from the
qualitative transport theory and the proved radial analysis. -/
theorem proposition_E_8 (cwz : CWZ2023Inputs) {Lz : ℝ} (hL : 0 < Lz)
    (low : LowInputs Lz hL) (tr : TransportRegularity Lz)
    (reg : LinearRegularity Lz) : AppendixJointTable cwz Lz :=
  appendix_joint cwz hL low (two_factors cwz hL low.toLinearInputs tr) reg

end PipePoiseuille
