-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixUpperRegularity

/-!
# The integrated upper estimate for regular physical responses

Use the second energy inequality of Lemma E.2 with the gradient as
majorant for the differentiated radial moment. This gives the same
integrated estimate for the viscous and fast choices of the weight.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace AppendixUpper
open MeasureTheory Set AppendixTest
open scoped ContDiff

variable {F u : RealFlow} {Lz ν σ T Tmax : ℝ} {u₀ : Space3 → Space3}
  {P : ℝ → Space3 → ℝ}

lemma h1_initial (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P) :
    normH1Pipe Lz (fluctuation Lz σ 0 (u 0)) ≤ normH1Pipe Lz u₀ := by
  have hu : InH1Pipe Lz (u 0) := (hs.2.1 0 le_rfl hs.1).1.1
  have he : fluctuation Lz σ 0 (u 0) = nonZeroAxialR Lz (u 0) := by
    funext x
    simp [fluctuation]
  rw [he]
  exact (nonZeroAxialR_normH1_le hL hu).trans_eq (normH1Pipe_congr_ae hL hu hs.2.2.1)

lemma h1_of_gradient (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let v := fluctuation Lz σ t (u t)
    normH1Pipe Lz v ^ 2 ≤ (1 + Lz ^ 2) * normGradL2Pipe Lz v ^ 2 := by
  intro v
  have hv : ContDiffOn ℝ ∞ v closedPipe :=
    (fluctuation_closed_smooth hL.le σ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hp : IsAxialPeriodic Lz v := hs.fluctuation_periodic σ ht
  have hzero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, v (mkSpace3 (x 0) (x 1) z) = 0 :=
    fun _ hx => fluctuation_zero_axial hL (hs.2.2.2.2.2.1 t ht.1 ht.2).1.continuousOn hx
  have hpoin := pipe_axial_poincare_vec hL hv hp hzero
  have hsq : normL2Pipe Lz v ^ 2 ≤ Lz ^ 2 * normGradL2Pipe Lz v ^ 2 :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hpoin 2).trans_eq (mul_pow _ _ _)
  unfold normH1Pipe
  rw [Real.sq_sqrt (by positivity)]
  linarith only [hsq]

lemma dz_W_bound (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let v := fluctuation Lz σ t (u t)
    normL2Pipe Lz (WfieldR (partial3 2 v)) ≤ normGradL2Pipe Lz v := by
  intro v
  have hv : ContDiffOn ℝ ∞ v closedPipe :=
    (fluctuation_closed_smooth hL.le σ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  obtain ⟨hwd, hle⟩ := pipe_classical_partial_le_grad hL hv
    (fun x _ => hs.fluctuation_periodic σ ht x) 2
  exact (Wfield_bound hwd.2.1).2.trans hle

private lemma simplify_rhs {g r h m : ℝ} (hn : 0 < ν) (hn1 : ν ≤ 1)
    (hm : 0 ≤ m) (hg : 0 ≤ g) :
    m * (g ^ 2 + ν ^ (-(1/3:ℝ)) * g ^ (4/3:ℝ) * g ^ (2/3:ℝ) +
      ν ^ (-(1:ℝ)) * r ^ 2 + ν ^ (-(1:ℝ)) * h ^ 2) ≤
    8 * m * (ν ^ (-(1/3:ℝ)) * g ^ 2 + ν⁻¹ * r ^ 2 + ν⁻¹ * h ^ 2) := by
  have he : g ^ (4/3:ℝ) * g ^ (2/3:ℝ) = g ^ 2 := by
    rw [← Real.rpow_add' hg (by norm_num)]
    norm_num
  rw [mul_assoc (ν ^ (-(1/3:ℝ))), he, Real.rpow_neg_one, mul_comm 8 m, mul_assoc m 8]
  refine mul_le_mul_of_nonneg_left ?_ hm
  have h₁ : 1 ≤ ν ^ (-(1/3:ℝ)) := rpow_one_le_of_nonpos hn hn1 (by norm_num)
  linarith only [le_mul_of_one_le_left (sq_nonneg g) h₁, sq_nonneg g,
    show 0 ≤ ν⁻¹ * r ^ 2 by positivity, show 0 ≤ ν⁻¹ * h ^ 2 by positivity]

/-- The integrated upper estimate with arbitrary L² majorants for the two
source terms. All solution regularity, including time integrability of the
H² norm of the weighted fluctuation, comes from GeneralOn. -/
theorem stokes_energy_W_bound (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hσ : σ ∈ Icc (0 : ℝ) (1/2))
    (hs : GeneralOn F Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {R H : ℝ → ℝ}
    (hR : MemLp R 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hr : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (WfieldR (fluctuation Lz σ t (u t))) ≤ R t)
    (hh : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (weightedForce Lz σ F t) ≤ H t) :
    let G := fun t => normGradL2Pipe Lz (fluctuation Lz σ t (u t))
    jointE1 Lz ν σ u T ^ 2 ≤ stokesConst Lz hL HL *
      (normH1Pipe Lz u₀ ^ 2 + ν ^ (-(1/3:ℝ)) * timeL2 T G ^ 2 +
        ν⁻¹ * timeL2 T R ^ 2 + ν⁻¹ * timeL2 T H ^ 2) := by
  intro G
  let w := fun s => fluctuation Lz σ s (u s)
  let D := fun s => normH2Pipe Lz (w s)
  let S := fun s => normH1Pipe Lz (w s)
  let d := fun s => 2 * gradWork Lz Tmax w s
  let K := stokesKe Lz hL HL
  let m := 16 + 2 * stokesCp Lz hL HL
  let a := normH1Pipe Lz u₀
  let B := ν ^ (-(1/3:ℝ)) * timeL2 T G ^ 2 + ν⁻¹ * timeL2 T R ^ 2 + ν⁻¹ * timeL2 T H ^ 2
  let Y := a ^ 2 + 8 * m * B
  have hK : 0 < K := one_pos.trans_le (stokesKe_ge_one Lz hL HL)
  have hm : 1 ≤ m := by unfold m; linarith only [stokesCp_nonneg Lz hL HL]
  have hm₀ := zero_le_one.trans hm
  have hB : 0 ≤ B := by unfold B; positivity
  have haY : a ^ 2 ≤ Y := le_add_of_nonneg_right (by positivity)
  have hY : 0 ≤ Y := (sq_nonneg _).trans haY
  have hG : ContinuousOn G (Icc 0 T) := fluctuation_normGrad_continuousOn hL hs hT.2
  have hD : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (fluctuation_normH2_memLp hL hσ.1 hs hT).2
  have hsub : Ioc (0 : ℝ) T ⊆ Ioo 0 Tmax := fun _ ht => ⟨ht.1, ht.2.trans_lt hT.2⟩
  have hd : ContinuousOn d (Ioc 0 T) :=
    continuousOn_const.mul ((gradWork_continuousOn (w := w)
      (fluctuation_closed_smooth hL.le σ hs.2.2.2.2.2.2.1.1)).mono hsub)
  have he : ∀ t ∈ Ioc 0 T, HasDerivAt (fun s => G s ^ 2) (d t) t :=
    fun _ ht => (stokes_slice_ineq hL HL hν hσ hs (hsub ht) le_rfl le_rfl le_rfl).1
  have hle : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      d t + (ν / K ^ 2) * D t ^ 2 ≤ 8 * m * (ν ^ (-(1/3:ℝ)) * G t ^ 2 +
        ν⁻¹ * R t ^ 2 + ν⁻¹ * H t ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hr,hh] with t ht hrt hht
    have ht' := hsub (Ioo_subset_Ioc_self ht)
    exact (stokes_slice_ineq hL HL hν hσ hs ht'
      (dz_W_bound (σ := σ) hL hs ht') hrt hht).2.2.trans
      (simplify_rhs hν hν1 hm₀ (Real.sqrt_nonneg _))
  have hS₀ : S 0 ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1_initial hL hs) 2
  have hG₀ : G 0 ^ 2 ≤ a ^ 2 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (normGradL2Pipe_le_normH1Pipe (Lz := Lz) (w 0)) 2).trans hS₀
  have hbound (c : ℝ) (hc : c ∈ Ioc 0 T) :
      G c ^ 2 + (ν / K ^ 2) * (∫ s in Ioo 0 c, D s ^ 2) ≤ Y :=
    (integrated hν (by positivity : 0 ≤ 8 * m) hc hG hd he hD hR hH hle).trans
      (add_le_add hG₀ le_rfl)
  have hsup : sSup (S '' Icc 0 T) ^ 2 ≤ (1 + Lz ^ 2) * Y := by
    have hpt (t : ℝ) (ht : t ∈ Icc 0 T) : S t ^ 2 ≤ (1 + Lz ^ 2) * Y := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]
        exact (hS₀.trans haY).trans (le_mul_of_one_le_left hY (by nlinarith [sq_nonneg Lz]))
      have ht' : t ∈ Ioc 0 T := ⟨h,ht.2⟩
      have hcost : 0 ≤ (ν / K ^ 2) * ∫ s in Ioo 0 t, D s ^ 2 :=
        mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
      exact (h1_of_gradient (σ := σ) hL hs (hsub ht')).trans
        (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right hcost).trans (hbound t ht')) (by positivity))
    have hnn : 0 ≤ sSup (S '' Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
    have hu : sSup (S '' Icc 0 T) ≤ Real.sqrt ((1 + Lz ^ 2) * Y) := by
      refine csSup_le ⟨S 0,0,⟨le_rfl,hT.1.le⟩,rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact Real.le_sqrt_of_sq_le (hpt t ht)
    exact (pow_le_pow_left₀ hnn hu 2).trans_eq (Real.sq_sqrt (by positivity))
  have hcost : ν * timeL2 T D ^ 2 ≤ K ^ 2 * Y := by
    have hi := (le_add_of_nonneg_left (sq_nonneg _)).trans (hbound T ⟨hT.1, le_rfl⟩)
    rw [← timeL2_sq_eq_integral hD] at hi
    have heq : K ^ 2 * (ν / K ^ 2 * timeL2 T D ^ 2) = ν * timeL2 T D ^ 2 := by
      field_simp
    exact heq.symm.le.trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
  have hbudget : Y ≤ 8 * m * (a ^ 2 + B) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hm])) le_rfl
  have heq : jointE1 Lz ν σ u T ^ 2 = sSup (S '' Icc 0 T) ^ 2 + ν * timeL2 T D ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [heq]
  refine (add_le_add hsup hcost).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_left hbudget (by positivity : 0 ≤ 1 + Lz ^ 2 + K ^ 2)).trans_eq ?_
  unfold stokesConst K m a B
  ring

/-- The standalone upper estimate in the actual finite-time norms. -/
theorem stokes_energy_W (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hσ : σ ∈ Icc (0 : ℝ) (1/2))
    (hs : GeneralOn F Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH : MemLp (fun t => normL2Pipe Lz (weightedForce Lz σ F t)) 2
      (volume.restrict (Ioo (0 : ℝ) T))) :
    let w := fun t => fluctuation Lz σ t (u t)
    let G := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let R := timeL2 T (fun t => normL2Pipe Lz (WfieldR (w t)))
    let H := timeL2 T (fun t => normL2Pipe Lz (weightedForce Lz σ F t))
    jointE1 Lz ν σ u T ^ 2 ≤ stokesConst Lz hL HL *
      (normH1Pipe Lz u₀ ^ 2 + ν ^ (-(1/3:ℝ)) * G ^ 2 + ν⁻¹ * R ^ 2 + ν⁻¹ * H ^ 2) :=
  stokes_energy_W_bound hL HL hν hν1 hσ hs hT
    (fluctuation_W_memLp (μ := σ) hL hs hT.2) hH
    (ae_of_all _ fun _ => le_rfl) (ae_of_all _ fun _ => le_rfl)

end AppendixUpper
end PipePoiseuille
