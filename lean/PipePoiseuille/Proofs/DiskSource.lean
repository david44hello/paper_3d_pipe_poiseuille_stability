-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskEnergy

/-!
# Smoothness and forcing estimates for the disk zero modes
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ContDiff

/-- Both components of the axial mean are smooth up to the wall and vanish there. -/
lemma disk_mean_smooth {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => zeroModeHoriz Lz (u q.1) q.2) (Ioo 0 Tmax ×ˢ ClosedDisk) ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => zeroModeAxial Lz (u q.1) q.2) (Ioo 0 Tmax ×ˢ ClosedDisk) ∧
    ∀ t ∈ Ioo 0 Tmax, ∀ y : Space2, radSq2 y = 1 →
      zeroModeHoriz Lz (u t) y = 0 ∧ zeroModeAxial Lz (u t) y = 0 := by
  let emb : ℝ × Space2 → ℝ × Space3 := fun q => (q.1, embedDisk q.2)
  have he : ContDiff ℝ ∞ emb := contDiff_fst.prodMk (embedDisk.contDiff.comp contDiff_snd)
  have hmap : MapsTo emb (Ioo 0 Tmax ×ˢ ClosedDisk) (Ioo 0 Tmax ×ˢ closedPipe) :=
    fun _ hq => ⟨hq.1, hq.2⟩
  have hm := (mean_closed_smooth hL.le hs.2.2.2.2.2.2.1.1).comp he.contDiffOn hmap
  let horiz : Space3 →L[ℝ] Space2 :=
    ({ toFun := fun v => mkSpace2 (v 0) (v 1)
       map_add' := by intro a b; ext i; fin_cases i <;> simp [mkSpace2]
       map_smul' := by intro r a; ext i; fin_cases i <;> simp [mkSpace2] } :
      Space3 →ₗ[ℝ] Space2).toContinuousLinearMap
  let axial : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
  refine ⟨horiz.contDiff.comp_contDiffOn hm, axial.contDiff.comp_contDiffOn hm, ?_⟩
  intro t ht y hy
  have hz (z : ℝ) : u t (mkSpace3 (y 0) (y 1) z) = 0 :=
    (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.2.2 _ hy
  have hwall : axialMeanR Lz (u t) (embedDisk y) = 0 := by
    change (Lz⁻¹ : ℝ) • (∫ z in Ioo (0 : ℝ) Lz, u t (mkSpace3 (y 0) (y 1) z)) = 0
    simp [hz]
  change horiz (axialMeanR Lz (u t) (embedDisk y)) = 0 ∧
    axial (axialMeanR Lz (u t) (embedDisk y)) = 0
  rw [hwall, map_zero, map_zero]
  exact ⟨rfl, rfl⟩

/-- The first product slice controls both disk projections of the fluctuation self-advection. -/
theorem disk_source_bound {Lz ν μ α T Tmax : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hc0μ : α ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {p q r : TimeL2 ℝ} {H : TimeL2 (PipeSlice Lz)}
    (hslices : ProductSlices Lz μ T u p q r H) :
    ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      Real.exp (α * t) * normL2Disk (zeroModeHoriz Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t)))) ≤
        Lz ^ (-(1 / 2 : ℝ)) * ‖p t‖ ∧
      Real.exp (α * t) * normL2Disk (zeroModeAxial Lz (advect3R (nonZeroAxialR Lz (u t)) (nonZeroAxialR Lz (u t)))) ≤
        Lz ^ (-(1 / 2 : ℝ)) * ‖p t‖ := by
  filter_upwards [hslices] with t ht ht_in
  rw [ite_eq_left ht_in] at ht
  obtain ⟨Pt, _, _, hPt, _, _, hxe⟩ := ht
  have hu := (hs.2.2.2.2.2.1 t ht_in.1 (ht_in.2.trans hT.2)).1
  let n := nonZeroAxialR Lz (u t)
  -- Differentiation in space leaves the exponential factor constant.
  have hpt_adv : (fun x => Real.exp (μ * t) • advect3R n n x) =ᵐ[pipeMeasure Lz] Pt := by
    filter_upwards [hxe, ae_restrict_mem (fund_measurable Lz)] with x hx hx_m
    have hx_o : x ∈ PipeOpen := hx_m.1
    have hd : DifferentiableAt ℝ n x :=
      ((hu.contDiffAt (pipeOpen_isOpen.mem_nhds hx_o)).differentiableAt (by simp)).sub
        (mean_derivative Lz hu hx_o).differentiableAt
    rw [hx.2.1]
    simp only [advect3R, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsm : partial3 i (fluctuation Lz μ t (u t)) x =
        Real.exp (μ * t) • partial3 i n x := by
      unfold partial3 fluctuation
      erw [fderiv_fun_const_smul hd (Real.exp (μ * t))]
      rfl
    have hv : fluctuation Lz μ t (u t) x i = Real.exp (μ * t) * n x i := rfl
    rw [hsm, hv, Real.exp_neg, mul_smul, inv_smul_smul₀ (Real.exp_pos _).ne', smul_comm]
  have hadv : MemLp (advect3R n n) 2 (pipeMeasure Lz) := by
    refine ((Lp.memLp Pt).const_smul (Real.exp (μ * t))⁻¹).ae_eq ?_
    filter_upwards [hpt_adv] with x hx
    rw [Pi.smul_apply, ← hx, inv_smul_smul₀ (Real.exp_pos _).ne']
  have hnorm : Real.exp (μ * t) * normL2Pipe Lz (advect3R n n) = ‖p t‖ := by
    rw [← hPt, Lp.norm_def]
    change _ = normL2Pipe Lz Pt
    rw [← normL2Pipe_congr_ae hpt_adv, normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (α * t) ≤ Real.exp (μ * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc0μ ht_in.1.le)
  have bound {a : ℝ} (ha : 0 ≤ a)
      (hb : a ≤ Lz ^ (-(1 / 2 : ℝ)) * normL2Pipe Lz (advect3R n n)) :
      Real.exp (α * t) * a ≤ Lz ^ (-(1 / 2 : ℝ)) * ‖p t‖ := by
    refine (mul_le_mul hexp hb ha (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, hnorm]
  obtain ⟨hh, hz⟩ := disk_norm_axialMeanR_le hL hadv
  exact ⟨bound ENNReal.toReal_nonneg hh, bound ENNReal.toReal_nonneg hz⟩

end PipePoiseuille
