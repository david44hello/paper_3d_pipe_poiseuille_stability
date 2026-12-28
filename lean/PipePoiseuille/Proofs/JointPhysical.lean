-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Theorem13
public import PipePoiseuille.Proofs.JointDefs
public import PipePoiseuille.Proofs.EllipticBounds

/-!
# Nonlinear interval estimates for Appendix E, Proposition `prop:joint`

The fluctuation may have any weight at least `c0Const * ν`. The axial mean
keeps the viscous weight throughout.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set

/-- Combine the disk dissipation estimates with the bound on the quadratic forcing. -/
private lemma joint_disk_bounds {K C δ ν a P R E F : ℝ}
    (hk : DiskConstants K C δ) (hn : 0 < ν) (hn1 : ν ≤ 1)
    (ha : 0 ≤ a) (hP : 0 ≤ P) (hsrc : F ≤ ν ^ (-(1 / 2 : ℝ)) * (K * P))
    (hr₀ : R ≤ 8 * K ^ 3 * (a + ν ^ (-(1 / 2 : ℝ)) * F))
    (hstreak : E ≤ 8 * K ^ 3 * (a + ν ^ (-(1 / 2 : ℝ)) * (ν ^ (-(1 / 2 : ℝ)) * R + F))) :
    R ≤ C * (a + ν ^ (-(1 : ℝ)) * P) ∧
    E ≤ C * (ν ^ (-(1 : ℝ)) * a + ν ^ (-(2 : ℝ)) * P) := by
  let M := 8 * K ^ 3
  have hM : 1 ≤ M := by unfold M; linarith only [one_le_pow₀ hk.1 (n := 3)]
  have hhalf : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) = ν ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hn]; norm_num
  have hz₀ : E ≤ M * (a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 / 2 : ℝ)) * F) :=
    hstreak.trans_eq (by rw [← hhalf]; unfold M; ring)
  have hsource := mul_le_mul_of_nonneg_left hsrc (Real.rpow_nonneg hn.le (-(1 / 2 : ℝ)))
  rw [← mul_assoc, hhalf] at hsource
  have hroll := hr₀.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsource) (zero_le_one.trans hM))
  have hz := hz₀.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsource) (zero_le_one.trans hM))
  have hpow : ν ^ (-(1 : ℝ)) * ν ^ (-(1 : ℝ)) = ν ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hn]; norm_num
  have hKM : K ≤ M := by
    have h₀ : K ≤ K ^ 3 := le_self_pow₀ hk.1 (by decide)
    unfold M
    linarith only [h₀,hk.1]
  have hC : 4 * M ^ 2 * K ≤ C := by
    have h₀ := mul_le_mul_of_nonneg_left hKM (by positivity : 0 ≤ M ^ 2)
    have hcM2' : 16 * M ^ 3 ≤ C := hk.2.2
    linarith only [h₀,hcM2',show 0 ≤ M ^ 3 by positivity]
  have hK := hk.1
  have hK0 := zero_le_one.trans hK
  let Y := a + ν ^ (-(1 : ℝ)) * (K * P)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hY : Y ≤ K * (a + ν ^ (-(1 : ℝ)) * P) := by
    unfold Y
    linarith only [le_mul_of_one_le_left ha hK]
  refine ⟨hroll.trans ((mul_le_mul_of_nonneg_left hY (zero_le_one.trans hM)).trans ?_), ?_⟩
  · have hMC : M * K ≤ C := (mul_le_mul_of_nonneg_right
      (show M ≤ 4 * M ^ 2 by nlinarith only [hM]) hK0).trans hC
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMC (by positivity)
  have hnv : 1 ≤ ν ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; exact one_le_inv₀ hn |>.mpr hn1
  have h₁ : Y ≤ ν ^ (-(1 : ℝ)) * Y := le_mul_of_one_le_left hy hnv
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ ν ^ (-(1 : ℝ)) * Y) hM
  have h₃ : ν ^ (-(1 : ℝ)) * R ≤ ν ^ (-(1 : ℝ)) * (M * Y) :=
    mul_le_mul_of_nonneg_left hroll (by positivity)
  have h₄ : a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 : ℝ)) * (K * P) ≤ 4 * M * (ν ^ (-(1 : ℝ)) * Y) := by
    rw [show a + ν ^ (-(1 : ℝ)) * R + ν ^ (-(1 : ℝ)) * (K * P) = Y + ν ^ (-(1 : ℝ)) * R by unfold Y; ring]
    linarith only [h₁,h₂,h₃,hy]
  refine hz.trans ((mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hM)).trans ?_)
  rw [← hpow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 4 * M ^ 2 * ν ^ (-(1 : ℝ)))]

/-- Extract the supremum and time-integrated bounds from either square sum. -/
private lemma joint_energy_components {ν X Y A : ℝ} (hn : 0 < ν)
    (h : X ^ 2 + ν * Y ^ 2 ≤ A) :
    X ≤ Real.sqrt A ∧ Y ≤ ν ^ (-(1 / 2 : ℝ)) * Real.sqrt A := by
  refine ⟨Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans h), ?_⟩
  have hY : ν ^ (1 / 2 : ℝ) * Y ≤ Real.sqrt A := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, ← Real.rpow_natCast (ν ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    exact (le_add_of_nonneg_left (sq_nonneg X)).trans h
  have h' := mul_le_mul_of_nonneg_left hY (Real.rpow_nonneg hn.le (-(1 / 2 : ℝ)))
  rwa [← mul_assoc, ← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero, one_mul] at h'

lemma joint_fluctuation_bounds {Lz ν σ Tmax T : ℝ} (hL : 0 < Lz) (hn : 0 < ν)
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (ht : T ∈ Ioo (0 : ℝ) Tmax) :
    let w := fun s => fluctuation Lz σ s (u s)
    let E0 := jointE0 Lz ν σ u T
    let E1 := jointE1 Lz ν σ u T
    (∀ t ∈ Icc (0 : ℝ) T, normL2Pipe Lz (w t) ≤ E0) ∧
    timeL2 T (fun s => normGradL2Pipe Lz (w s)) ≤ ν ^ (-(1 / 2 : ℝ)) * E0 ∧
    (∀ t ∈ Icc (0 : ℝ) T, normH1Pipe Lz (w t) ≤ E1) ∧
    timeL2 T (fun s => normH2Pipe Lz (w s)) ≤ ν ^ (-(1 / 2 : ℝ)) * E1 := by
  intro w E0 E1
  let X₀ := sSup ((fun s => normL2Pipe Lz (w s)) '' Icc 0 T)
  let Y₀ := timeL2 T (fun s => normGradL2Pipe Lz (w s))
  let X₁ := sSup ((fun s => normH1Pipe Lz (w s)) '' Icc 0 T)
  let Y₁ := timeL2 T (fun s => normH2Pipe Lz (w s))
  have h₀ : X₀ ≤ E0 ∧ Y₀ ≤ ν ^ (-(1 / 2 : ℝ)) * E0 :=
    joint_energy_components (X := X₀) (Y := Y₀) hn
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2))
  have h₁ : X₁ ≤ E1 ∧ Y₁ ≤ ν ^ (-(1 / 2 : ℝ)) * E1 :=
    joint_energy_components (X := X₁) (Y := Y₁) hn le_rfl
  refine ⟨?_, h₀.2, ?_, h₁.2⟩
  · intro t htt
    have hc := fluctuation_normL2_continuousOn (μ := σ) hL sol ht.2
    exact (le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove ⟨t, htt, rfl⟩).trans h₀.1
  · intro t htt
    have hc := fluctuation_normH1_continuousOn (μ := σ) hL sol ht.2
    exact (le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove ⟨t, htt, rfl⟩).trans h₁.1

/-- Initial roll bound for the continuity argument. -/
theorem joint_initial {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    {ν σ Tmax : ℝ} (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    zeroRollEnergy Lz ν c0Const u 0 ≤ C_low Lz hL HL * normH1Pipe Lz u₀ := by
  -- The trace estimate is independent of the fluctuation weight and upper viscosity bound.
  clear hn1 hs
  have hinit := (zeroRollEnergy_properties hL hn (c0Const_pos_and_lt HL).1.le sol).2.1
  have hLdisk : Lz ^ (-(1 / 2 : ℝ)) ≤ diskTestsConst Lz hL HL := by
    refine le_trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) ?_
    exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hdisk : diskTestsConst Lz hL HL ≤ K_low Lz hL HL :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hKC := (disk_constant_bounds (diskConstants_low Lz hL HL)).2
  exact hinit.trans (mul_le_mul_of_nonneg_right (hLdisk.trans (hdisk.trans hKC))
    (normH1Pipe_nonneg _ _))

/-- Weighted fluctuation, roll and streak bounds, including both endpoints. -/
theorem joint_pointwise {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    {ν σ Tmax : ℝ} (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) Tmax)
    {t : ℝ} (htt : t ∈ Icc (0 : ℝ) T) :
    let C := C_low Lz hL HL
    let E0 := jointE0 Lz ν σ u T
    let E1 := jointE1 Lz ν σ u T
    let R := zeroRollEnergy Lz ν c0Const u T
    let Z := zeroStreakEnergy Lz ν c0Const u T
    let d := normH1Pipe Lz u₀
    Real.exp (σ * t) * normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ E0 ∧
    Real.exp (σ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ E1 ∧
    Real.exp (c0Const * ν * t) * normH1Disk (zeroModeHoriz Lz (u t)) ≤ R ∧
    Real.exp (c0Const * ν * t) * normH1Disk (zeroModeAxial Lz (u t)) ≤ Z := by
  intro _ E0 E1 R Z _
  clear hn1 hs
  obtain ⟨hL2, _, hH1, _⟩ := joint_fluctuation_bounds (σ := σ) hL hn sol ht
  have hmean := zeroRollEnergy_properties hL hn (c0Const_pos_and_lt HL).1.le sol
  refine ⟨?_, ?_, hmean.2.2.1 T ht t htt, hmean.2.2.2 T ht t htt⟩
  · have h := hL2 t htt
    unfold fluctuation at h
    rwa [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)] at h
  · have hu : InH1Pipe Lz (u t) := (sol.2.1 t htt.1 (htt.2.trans_lt ht.2)).1.1
    have hnz : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hL hu.1).1,
        fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu i⟩⟩
    have h := hH1 t htt
    unfold fluctuation at h
    rwa [normH1Pipe_smul hL _ hnz, abs_of_pos (Real.exp_pos _)] at h

/-- Roll, streak and projected forcing estimates before applying any linear estimate. -/
theorem joint_physical {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    {ν σ Tmax : ℝ} (hn : 0 < ν) (hn1 : ν ≤ 1) (hs : c0Const * ν ≤ σ)
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hr : zeroRollEnergy Lz ν c0Const u T ≤ δ_low Lz hL HL * ν) :
    let C := C_low Lz hL HL
    let E0 := jointE0 Lz ν σ u T
    let E1 := jointE1 Lz ν σ u T
    let R := zeroRollEnergy Lz ν c0Const u T
    let Z := zeroStreakEnergy Lz ν c0Const u T
    let d := normH1Pipe Lz u₀
    R ≤ C * (d + ν ^ (-(1 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ)) ∧
    Z ≤ C * (ν ^ (-(1 : ℝ)) * d + ν ^ (-(2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ)) ∧
    lowForcingNorm Lz σ u T ≤ C * (ν ^ (-(1 / 2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (3 / 2 : ℝ) +
      (R + Z) * ν ^ (-(1 / 2 : ℝ)) * E0 ^ (1 / 2 : ℝ) * E1 ^ (1 / 2 : ℝ)) := by
  intro C E0 E1 R Z d
  let K := K_low Lz hL HL
  have hk : DiskConstants K C (δ_low Lz hL HL) := diskConstants_low Lz hL HL
  have hc : 0 ≤ c0Const := (c0Const_pos_and_lt HL).1.le
  have hc' : c0Const ≤ 1 / 4 :=
    mul_le_of_le_one_right (by norm_num) (min_le_right lambda1Disk 1)
  have hσ : 0 ≤ σ := (mul_nonneg hc hn.le).trans hs
  have h₀ : 0 ≤ E0 := Real.sqrt_nonneg _
  have h₁ : 0 ≤ E1 := Real.sqrt_nonneg _
  have hR : 0 ≤ R := zeroRollEnergy_nonneg _ _ _ _ _
  have hZ : 0 ≤ Z := zeroStreakEnergy_nonneg _ _ _ _ _
  -- Use the same product slices for the projected force and the disk source.
  obtain ⟨_, hgrad, hH1, hH2⟩ := joint_fluctuation_bounds (σ := σ) hL hn sol ht
  have hmean := zeroRollEnergy_properties hL hn hc sol
  obtain ⟨H, p, q, r, hforcing, hslices, hlow, _⟩ :=
    build_low_products (K := K) hL hn hσ hc sol ht (le_max_left _ _)
      hgrad hH1 hH2 (hmean.2.2.1 T ht) (hmean.2.2.2 T ht)
  have hsum := hforcing.le.trans (integrate_interactions hL ht.2 sol hslices)
  have hk2 : 2 * K ^ 2 ≤ C := by
    linarith only [(disk_constant_bounds hk).1, sq_nonneg K]
  obtain ⟨_, hsrc, hforce⟩ := low_products_bound hn hk.1 hk2 h₀ h₁ hR hZ hlow hσ hslices hsum
  -- Absorb the roll transport and substitute the quadratic source estimate.
  have hsmall : 8 * K ^ 3 * R ≤ ν := by
    have hK := hk.1
    calc
      _ ≤ 8 * K ^ 3 * (δ_low Lz hL HL * ν) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ ν := by rw [← mul_assoc]; exact mul_le_of_le_one_left hn.le hk.2.1
  obtain ⟨hr₀, hz₀⟩ := disk_H1_dissipation (K := K) hL HL hn hc hc' hs sol ht
    ((le_max_left _ _).trans (le_max_right _ _)) hslices hsmall
  obtain ⟨hroll, hstreak⟩ := joint_disk_bounds hk hn hn1 (normH1Pipe_nonneg _ _)
    (by positivity) hsrc hr₀ hz₀
  rw [← mul_assoc (ν ^ (-(1 : ℝ)))] at hroll
  rw [← mul_assoc (ν ^ (-(2 : ℝ)))] at hstreak
  exact ⟨hroll, hstreak, hforce⟩

end PipePoiseuille
