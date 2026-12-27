-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskStokesRegularity

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace


section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]

omit [CompleteSpace F] [FiniteDimensional ℝ F] in
lemma disk_norm_smul {a : ℝ} (ha : 0 ≤ a) (f : Space2 → F) :
    normL2Disk (fun x => a • f x) = a * normL2Disk f := by
  unfold normL2Disk normLpDisk
  change (eLpNorm (a • f) 2 diskMeasure).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg a),
    Real.norm_eq_abs, abs_of_nonneg ha]

private lemma disk_smul_partial {f g : Space2 → F} {a : ℝ}
    (hf : InH1Disk f) (he : g =ᵐ[diskMeasure] fun x => a • f x) (i : Fin 2) :
    weakDerivDisk i g =ᵐ[diskMeasure] fun x => a • weakDerivDisk i f x := by
  have hs : HasWeakDerivDisk i f (weakDerivDisk i f) := by
    rw [weakDerivDisk, dite_eq_left (hf.2 i)]
    exact (hf.2 i).choose_spec
  have h : HasWeakDerivDisk i g (fun x => a • weakDerivDisk i f x) := by
    refine ⟨(hf.1.const_smul a).ae_eq he.symm, hs.2.1.const_smul a, fun φ hφ => ?_⟩
    have hl : (fun x => partial2 i φ x • g x) =ᵐ[diskMeasure] fun x => a • (partial2 i φ x • f x) := by
      filter_upwards [he] with x hx
      rw [hx, smul_comm]
    have hr : (fun x => φ x • a • weakDerivDisk i f x) = fun x => a • φ x • weakDerivDisk i f x :=
      funext fun _ => smul_comm _ _ _
    unfold diskMeasure at hl
    dsimp only
    rw [integral_congr_ae hl, hr, integral_smul, integral_smul, hs.2.2 φ hφ, smul_neg]
  have hex : ∃ v, HasWeakDerivDisk i g v := ⟨_, h⟩
  rw [weakDerivDisk, dite_eq_left hex]
  exact disk_weak_unique hex.choose_spec h

private lemma disk_smooth_h2 {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    InH2Disk f := by
  refine ⟨⟨disk_memLp_two hf.continuousOn, fun i => ⟨_, disk_classical_weakDeriv hf i⟩⟩, fun i => ?_⟩
  let d : Space2 → F := fun x => fderivWithin ℝ f ClosedDisk x (basis2 i)
  have hd : ContDiffOn ℝ ∞ d ClosedDisk :=
    (hf.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have he : weakDerivDisk i f =ᵐ[diskMeasure] d := by
    filter_upwards [disk_weakDeriv_eq_ae hf i, ae_restrict_mem disk_isOpen.measurableSet] with x he hx
    rw [he]; unfold partial2 d
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed)]
  have hm := (disk_memLp_two hd.continuousOn).ae_eq he.symm
  refine ⟨hm, fun j => ⟨partial2 j d, hm, (disk_classical_weakDeriv hd j).2.1, fun φ hφ => ?_⟩⟩
  refine (integral_congr_ae ?_).trans ((disk_classical_weakDeriv hd j).2.2 φ hφ)
  filter_upwards [he] with x hx
  rw [hx]

lemma disk_weight_norms {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk)
    {a : ℝ} (ha : 0 ≤ a) :
    normGradL2Disk (fun x => a • f x) = a * normGradL2Disk f ∧
    normH1Disk (fun x => a • f x) = a * normH1Disk f ∧
    normH2Disk (fun x => a • f x) = a * normH2Disk f := by
  have hu := disk_smooth_h2 hf
  have h1 (i : Fin 2) := disk_smul_partial (a := a) hu.1 EventuallyEq.rfl i
  have h2 (i j : Fin 2) := disk_smul_partial (hu.2 j) (h1 j) i
  have hd (i : Fin 2) : normL2Disk (weakDerivDisk i (fun x => a • f x)) =
      a * normL2Disk (weakDerivDisk i f) :=
    (normL2Disk_congr_ae (h1 i)).trans (disk_norm_smul ha _)
  have hdd (i j : Fin 2) :
      normL2Disk (weakDerivDisk i (weakDerivDisk j (fun x => a • f x))) =
      a * normL2Disk (weakDerivDisk i (weakDerivDisk j f)) :=
    (normL2Disk_congr_ae (h2 i j)).trans (disk_norm_smul ha _)
  have hG : normGradL2Disk (fun x => a • f x) = a * normGradL2Disk f := by
    unfold normGradL2Disk
    simp_rw [hd, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have hH : normHessL2Disk (fun x => a • f x) = a * normHessL2Disk f := by
    unfold normHessL2Disk
    simp_rw [hdd, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have hN : normH1Disk (fun x => a • f x) = a * normH1Disk f := by
    unfold normH1Disk
    rw [disk_norm_smul ha, hG, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  refine ⟨hG, hN, ?_⟩
  unfold normH2Disk
  rw [hN, hH, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

omit [CompleteSpace F] [FiniteDimensional ℝ F] in
lemma disk_transport_mem {u : Space2 → Space2} {v : Space2 → F}
    (hu : ContDiffOn ℝ ∞ u ClosedDisk) (hv : ContDiffOn ℝ ∞ v ClosedDisk) :
    MemLp (fun x => ∑ i : Fin 2, u x i • partial2 i v x) 2 diskMeasure := by
  let d (i : Fin 2) (x : Space2) := fderivWithin ℝ v ClosedDisk x (basis2 i)
  have hd (i : Fin 2) : ContDiffOn ℝ ∞ (d i) ClosedDisk :=
    (hv.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hc : ContinuousOn (fun x => ∑ i : Fin 2, u x i • d i x) ClosedDisk :=
    continuousOn_finsetSum _ fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn
        hu.continuousOn).smul (hd i).continuousOn
  refine (disk_memLp_two hc).ae_eq ?_
  filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
  unfold d partial2
  simp only [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed)]

end

lemma disk_lap_mem {φ : Space2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk) :
    MemLp (lap2R φ) 2 diskMeasure := by
  let d1 (i : Fin 2) : Space2 → ℝ := fun x => fderivWithin ℝ φ ClosedDisk x (basis2 i)
  let d2 (i : Fin 2) : Space2 → ℝ := fun x => fderivWithin ℝ (d1 i) ClosedDisk x (basis2 i)
  have hc : ContinuousOn (fun x => d2 0 x + d2 1 x) ClosedDisk :=
    ((((hφ.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).fderivWithin
      closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn.add
    ((((hφ.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).fderivWithin
      closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  refine (disk_memLp_two hc).ae_eq ?_
  filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
  unfold lap2R; rw [Fin.sum_univ_two]
  have h1 (i : Fin 2) : d2 i x = partial2 i (partial2 i φ) x := by
    have hev : d1 i =ᶠ[𝓝 x] partial2 i φ := by
      filter_upwards [disk_isOpen.mem_nhds hx] with y hy
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
    change fderivWithin ℝ (d1 i) ClosedDisk x (basis2 i) = fderiv ℝ (partial2 i φ) x (basis2 i)
    rw [fderivWithin_of_mem_nhds (s := ClosedDisk) (f := d1 i)
      (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed), hev.fderiv_eq]
  rw [h1 0, h1 1]

lemma disk_grad_split {u : Space2 → Space2} (hu : ContDiffOn ℝ ∞ u ClosedDisk) :
    normGradL2Disk u ^ 2 = normGradL2Disk (fun x => u x 0) ^ 2 + normGradL2Disk (fun x => u x 1) ^ 2 := by
  have hc (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => u x j) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  have hGrad : normGradL2Disk u ^ 2 = normGradL2Disk (fun x => u x 0) ^ 2 + normGradL2Disk (fun x => u x 1) ^ 2 := by
    rw [normGradL2Disk_sq_eq_classical hu, normGradL2Disk_sq_eq_classical (hc 0), normGradL2Disk_sq_eq_classical (hc 1)]
    have hi (j : Fin 2) : Integrable (fun x => ∑ i : Fin 2, ‖partial2 i (fun y => u y j) x‖ ^ 2) diskMeasure :=
      integrable_finsetSum _ fun i _ =>
        (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv (hc j) i).2.1.aestronglyMeasurable).mp
          (disk_classical_weakDeriv (hc j) i).2.1
    change (∫ x, ∑ i : Fin 2, ‖partial2 i u x‖ ^ 2 ∂diskMeasure) =
      (∫ x, ∑ i : Fin 2, ‖partial2 i (fun y => u y 0) x‖ ^ 2 ∂diskMeasure) +
      (∫ x, ∑ i : Fin 2, ‖partial2 i (fun y => u y 1) x‖ ^ 2 ∂diskMeasure)
    rw [← integral_add (hi 0) (hi 1)]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => ?_
    have hd := ((hu.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hcomp (i j : Fin 2) : partial2 i u x j = partial2 i (fun y => u y j) x := by
      unfold partial2
      have := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) this.symm
    simp only [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, hcomp]
    ring
  exact hGrad

end PipePoiseuille
