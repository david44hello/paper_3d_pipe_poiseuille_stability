-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.LowSobolev
public import PipePoiseuille.Proofs.LowSobolevPart2
public import PipePoiseuille.Proofs.LowAgmon
public import PipePoiseuille.Proofs.DiskAnalysis
public import PipePoiseuille.Proofs.StokesDataBuild
public import PipePoiseuille.Proofs.LowHolder
public import PipePoiseuille.Proofs.ConvectionSplit
public import PipePoiseuille.Proofs.MeanSmooth

/-!
# The three spatial products in the H¹ argument

We compare the pipe and disk norms of the axial mean, prove continuity
of the projected forcing norm and construct time signals for the three
products. The L⁶, L³ and Agmon estimates give `LowSpatial` under the
energy bounds in `build_low_products`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Norm identities for `derivativeField`, `axialMeanR`, `zeroModeHoriz` and `zeroModeAxial` -/

/-- Explicit spatial constant for `LowSpatial` (`PhysicalLow` + Agmon + `L³` GN + `L⁶` Sobolev). -/
def lowSpatialConst (Lz : ℝ) : ℝ :=
  max 1 (max (Real.sqrt (agmonConst Lz))
    (max (Real.sqrt (pipeL3Const Lz)) ((4 + Lz⁻¹) * Real.sqrt Lz + Real.sqrt Lz)))

lemma lowSpatialConst_ge_one (Lz : ℝ) : 1 ≤ lowSpatialConst Lz := le_max_left _ _

lemma lowSpatialConst_pos (Lz : ℝ) : 0 < lowSpatialConst Lz :=
  lt_of_lt_of_le one_pos (lowSpatialConst_ge_one Lz)

/-- Smooth extension of `derivativeField f` to `closedPipe` using `fderivWithin`. -/
def derivativeFieldClosed (f : Space3 → Space3) (x : Space3) : PiLp 2 (fun _ : Fin 3 => Space3) :=
  WithLp.toLp 2 (fun i : Fin 3 => fderivWithin ℝ f closedPipe x (basis3 i))

lemma derivativeFieldClosed_smooth {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe) :
    ContDiffOn ℝ ∞ (derivativeFieldClosed f) closedPipe := by
  have hd (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ f closedPipe x (basis3 i)) closedPipe :=
    (hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  let e : (Fin 3 → Space3) →L[ℝ] PiLp 2 (fun _ : Fin 3 => Space3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → Space3)).symm.toLinearMap.toContinuousLinearMap
  have he : derivativeFieldClosed f = fun x => e (fun i => fderivWithin ℝ f closedPipe x (basis3 i)) := rfl
  rw [he]
  exact e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => hd i)

lemma derivativeFieldClosed_eq {f : Space3 → Space3} {x : Space3} (hx : x ∈ PipeOpen) :
    derivativeFieldClosed f x = derivativeField f x := by
  refine PiLp.ext fun i => ?_
  change fderivWithin ℝ f closedPipe x (basis3 i) = partial3 i f x
  unfold partial3
  exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i))
    (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed))

lemma derivativeFieldClosed_periodic {Lz : ℝ} {f : Space3 → Space3}
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    ∀ x ∈ PipeOpen, derivativeFieldClosed f (shiftZ Lz x) = derivativeFieldClosed f x := by
  intro x hx
  have hsx : shiftZ Lz x ∈ PipeOpen := hx
  rw [derivativeFieldClosed_eq hsx, derivativeFieldClosed_eq hx]
  refine PiLp.ext fun i => ?_
  change partial3 i f (shiftZ Lz x) = partial3 i f x
  have hev : (fun y => f (shiftZ Lz y)) =ᶠ[𝓝 x] f := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hp y hy
  have hsh : shiftZ Lz = fun y => y + Lz • basis3 2 := by
    funext y; ext c; fin_cases c <;> simp [shiftZ, mkSpace3, basis3]
  unfold partial3
  rw [← hev.fderiv_eq, hsh, fderiv_comp_add_right]

/-- `‖derivativeField f‖_{L²(Ω_L)} = normGradL2Pipe Lz f` and `‖derivativeField f‖_{H¹(Ω_L)} ≤ normH2Pipe Lz f`. -/
lemma derivativeField_norms {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    MemLp (derivativeField f) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (derivativeField f) = normGradL2Pipe Lz f ∧
    normH1Pipe Lz (derivativeFieldClosed f) ≤ normH2Pipe Lz f := by
  have hDc := derivativeFieldClosed_smooth hf
  have hD_ae : derivativeFieldClosed f =ᵐ[pipeMeasure Lz] derivativeField f := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using derivativeFieldClosed_eq hx.1
  have hDc_m2 : MemLp (derivativeFieldClosed f) 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hDc.continuousOn.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hDc.continuousOn.norm.pow 2))
  have hD_m2 : MemLp (derivativeField f) 2 (pipeMeasure Lz) := hDc_m2.ae_eq hD_ae
  have hL2_eq : normL2Pipe Lz (derivativeField f) = normGradL2Pipe Lz f := by
    apply le_antisymm <;> apply le_of_sq_le_sq _ (by first | exact Real.sqrt_nonneg _ | exact ENNReal.toReal_nonneg)
    all_goals
      rw [normL2Pipe_sq_eq_integral hD_m2]
      unfold normGradL2Pipe; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hterm (j : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz j f) ^ 2 = ∫ x in PipeFund Lz, ‖partial3 j f x‖ ^ 2 := by
        have hwk := pipe_classical_partial_le_grad hL hf hp j
        have hwd : weakDerivPipe Lz j f =ᵐ[pipeMeasure Lz] partial3 j f := by
          have hex : ∃ g, HasWeakDerivPipe Lz j f g := ⟨_, hwk.1⟩
          have hspec : HasWeakDerivPipe Lz j f (weakDerivPipe Lz j f) := by
            change HasWeakDerivPipe Lz j f (if h : ∃ g, HasWeakDerivPipe Lz j f g then Classical.choose h else 0)
            rw [dite_eq_left hex]; exact Classical.choose_spec hex
          exact weak_unique hL hspec hwk.1
        rw [normL2Pipe_congr_ae hwd, normL2Pipe_sq_eq_integral hwk.1.2.1]; rfl
      simp_rw [hterm]
      have hsum_eq : (∑ j : Fin 3, ∫ x in PipeFund Lz, ‖partial3 j f x‖ ^ 2) =
          ∫ x in PipeFund Lz, ∑ j : Fin 3, ‖partial3 j f x‖ ^ 2 :=
        (integral_finsetSum _ fun j _ =>
          (memLp_two_iff_integrable_sq_norm (pipe_classical_partial_le_grad hL hf hp j).1.2.1.aestronglyMeasurable).mp
            (pipe_classical_partial_le_grad hL hf hp j).1.2.1).symm
      have hcongr : (∫ x in PipeFund Lz, ‖derivativeField f x‖ ^ 2) = ∫ x in PipeFund Lz, ∑ j : Fin 3, ‖partial3 j f x‖ ^ 2 :=
        setIntegral_congr_fun (fund_measurable Lz) fun x _ => by rw [PiLp.norm_sq_eq_of_L2]; rfl
      try (change (∫ x in PipeFund Lz, ‖derivativeField f x‖ ^ 2) ≤ _; rw [hsum_eq, ← hcongr])
      try (change _ ≤ ∫ x in PipeFund Lz, ‖derivativeField f x‖ ^ 2; rw [hsum_eq, ← hcongr])
  have hH1_le : normH1Pipe Lz (derivativeFieldClosed f) ≤ normH2Pipe Lz f := by
    apply le_of_sq_le_sq _ (by unfold normH2Pipe; exact Real.sqrt_nonneg _)
    have h1 : normH1Pipe Lz (derivativeFieldClosed f) ^ 2 =
        normL2Pipe Lz (derivativeFieldClosed f) ^ 2 + normGradL2Pipe Lz (derivativeFieldClosed f) ^ 2 := by
      unfold normH1Pipe; rw [Real.sq_sqrt (by positivity)]
    have h2 : normH2Pipe Lz f ^ 2 = normL2Pipe Lz f ^ 2 + normGradL2Pipe Lz f ^ 2 + normHessL2Pipe Lz f ^ 2 := by
      unfold normH2Pipe normH1Pipe; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [h1, h2, normL2Pipe_congr_ae hD_ae, hL2_eq]
    have hGrad_eq : normGradL2Pipe Lz (derivativeFieldClosed f) ^ 2 = normHessL2Pipe Lz f ^ 2 := by
      unfold normGradL2Pipe normHessL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hwkD := pipe_classical_partial_le_grad hL hDc (derivativeFieldClosed_periodic hp) i
      have hwdD : weakDerivPipe Lz i (derivativeFieldClosed f) =ᵐ[pipeMeasure Lz] partial3 i (derivativeFieldClosed f) := by
        have hex : ∃ g, HasWeakDerivPipe Lz i (derivativeFieldClosed f) g := ⟨_, hwkD.1⟩
        have hspec : HasWeakDerivPipe Lz i (derivativeFieldClosed f) (weakDerivPipe Lz i (derivativeFieldClosed f)) := by
          change HasWeakDerivPipe Lz i (derivativeFieldClosed f)
            (if h : ∃ g, HasWeakDerivPipe Lz i (derivativeFieldClosed f) g then Classical.choose h else 0)
          rw [dite_eq_left hex]; exact Classical.choose_spec hex
        exact weak_unique hL hspec hwkD.1
      rw [normL2Pipe_congr_ae hwdD, normL2Pipe_sq_eq_integral hwkD.1.2.1]
      have hcomp (j : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j f)) ^ 2 =
          ∫ x in PipeFund Lz, ‖partial3 i (derivativeFieldClosed f) x j‖ ^ 2 := by
        let dj : Space3 → Space3 := fun y => fderivWithin ℝ f closedPipe y (basis3 j)
        have hdj_sm : ContDiffOn ℝ ∞ dj closedPipe := (hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
        have hdj_per : ∀ y ∈ PipeOpen, dj (shiftZ Lz y) = dj y := fun y hy => by
          have h := derivativeFieldClosed_periodic hp y hy
          exact congrArg (fun v : PiLp 2 (fun _ : Fin 3 => Space3) => v j) h
        have hwk_j := pipe_classical_partial_le_grad hL hf hp j
        have hwd_j : weakDerivPipe Lz j f =ᵐ[pipeMeasure Lz] dj := by
          have hex : ∃ g, HasWeakDerivPipe Lz j f g := ⟨_, hwk_j.1⟩
          have hspec : HasWeakDerivPipe Lz j f (weakDerivPipe Lz j f) := by
            change HasWeakDerivPipe Lz j f (if h : ∃ g, HasWeakDerivPipe Lz j f g then Classical.choose h else 0)
            rw [dite_eq_left hex]; exact Classical.choose_spec hex
          filter_upwards [weak_unique hL hspec hwk_j.1, ae_restrict_mem (fund_measurable Lz)] with y h1 hy
          rw [h1]; exact congrArg (fun v : PiLp 2 (fun _ : Fin 3 => Space3) => v j) (derivativeFieldClosed_eq hy.1).symm
        have hwk_ij := pipe_classical_partial_le_grad hL hdj_sm hdj_per i
        have hwk_ij' : HasWeakDerivPipe Lz i (weakDerivPipe Lz j f) (partial3 i dj) :=
          weak_congr hwk_ij.1 hwd_j.symm EventuallyEq.rfl
        have hwd_ij : weakDerivPipe Lz i (weakDerivPipe Lz j f) =ᵐ[pipeMeasure Lz] partial3 i dj := by
          have hex : ∃ g, HasWeakDerivPipe Lz i (weakDerivPipe Lz j f) g := ⟨_, hwk_ij'⟩
          have hspec : HasWeakDerivPipe Lz i (weakDerivPipe Lz j f) (weakDerivPipe Lz i (weakDerivPipe Lz j f)) := by
            change HasWeakDerivPipe Lz i (weakDerivPipe Lz j f)
              (if h : ∃ g, HasWeakDerivPipe Lz i (weakDerivPipe Lz j f) g then Classical.choose h else 0)
            rw [dite_eq_left hex]; exact Classical.choose_spec hex
          exact weak_unique hL hspec hwk_ij'
        rw [normL2Pipe_congr_ae hwd_ij, normL2Pipe_sq_eq_integral hwk_ij.1.2.1]
        refine setIntegral_congr_fun (fund_measurable Lz) fun x hx => ?_
        have hdD := ((hDc.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
        have hproj : partial3 i (derivativeFieldClosed f) x j = partial3 i dj x := by
          unfold partial3
          have := ((PiLp.proj 2 (fun _ : Fin 3 => Space3) j : PiLp 2 (fun _ : Fin 3 => Space3) →L[ℝ] Space3).hasFDerivAt.comp x
            hdD.hasFDerivAt).fderiv
          exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) this.symm
        rw [hproj]
      simp_rw [hcomp]
      rw [← integral_finsetSum _ fun j _ => by
        have hm := ((PiLp.proj 2 (fun _ : Fin 3 => Space3) j : PiLp 2 (fun _ : Fin 3 => Space3) →L[ℝ] Space3).comp_memLp' hwkD.1.2.1)
        exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm]
      exact setIntegral_congr_fun (fund_measurable Lz) fun x _ => by rw [PiLp.norm_sq_eq_of_L2]
    rw [hGrad_eq]; linarith [sq_nonneg (normL2Pipe Lz f)]
  exact ⟨hD_m2, hL2_eq, hH1_le⟩

/-- `L³` Gagliardo–Nirenberg for `derivativeField f`: `‖∇ f‖_{L³}² ≤ pipeL3Const Lz * ‖∇ f‖_{L²} * ‖f‖_{H²}`. -/
lemma derivativeField_L3_sq_le {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    MemLp (derivativeField f) 3 (pipeMeasure Lz) ∧
    normLpPipe Lz 3 (derivativeField f) ^ 2 ≤
      pipeL3Const Lz * (normL2Pipe Lz (derivativeField f) * normH2Pipe Lz f) := by
  have hDc := derivativeFieldClosed_smooth hf
  have hD_ae : derivativeFieldClosed f =ᵐ[pipeMeasure Lz] derivativeField f := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using derivativeFieldClosed_eq hx.1
  obtain ⟨hm3, hL3⟩ := pipe_L3_sq_le_L2_H1 hL hDc (derivativeFieldClosed_periodic hp)
  obtain ⟨_, _, hH1_le⟩ := derivativeField_norms hL hf hp
  refine ⟨hm3.ae_eq hD_ae, ?_⟩
  have hn3 : normLpPipe Lz 3 (derivativeField f) = normLpPipe Lz 3 (derivativeFieldClosed f) := by
    unfold normLpPipe; rw [eLpNorm_congr_ae hD_ae.symm]
  rw [hn3, ← normL2Pipe_congr_ae hD_ae]
  exact hL3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH1_le ENNReal.toReal_nonneg) (by unfold pipeL3Const; positivity))

/-- `L²` advection bound `‖u · ∇ v‖_{L²}² ≤ (4 + Lz⁻¹)² * pipeL3Const Lz * ‖u‖_{H¹}² * ‖∇v‖_{L²} * ‖v‖_{H²}`
for smooth `Lz`-periodic `u, v` with `u|_{∂Ω} = 0`. -/
lemma advect_L2_sq_le_H1_H2 {Lz : ℝ} (hL : 0 < Lz) {u v : Space3 → Space3}
    (hu : ContDiffOn ℝ ∞ u closedPipe) (hup : ∀ x ∈ PipeOpen, u (shiftZ Lz x) = u x)
    (huw : ∀ x, radSq3 x = 1 → u x = 0)
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hvp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) :
    MemLp (advect3R u v) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (advect3R u v) ^ 2 ≤
      (4 + Lz⁻¹) ^ 2 * pipeL3Const Lz * normH1Pipe Lz u ^ 2 * (normGradL2Pipe Lz v * normH2Pipe Lz v) := by
  have hm_u6 := pipe_L6_of_H1_zero hL hu hup huw
  obtain ⟨hm_v3, hv3⟩ := derivativeField_L3_sq_le hL hv hvp
  obtain ⟨_, hv_grad, _⟩ := derivativeField_norms hL hv hvp
  have hadv_m2 : MemLp (advect3R u v) 2 (pipeMeasure Lz) := by
    have hDc := derivativeFieldClosed_smooth hv
    have hcl_c : ContinuousOn (fun x => ∑ i : Fin 3, u x i • derivativeFieldClosed v x i) closedPipe :=
      continuousOn_finsetSum _ fun i _ =>
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hu.continuousOn).smul
          ((PiLp.proj 2 (fun _ : Fin 3 => Space3) i : PiLp 2 (fun _ : Fin 3 => Space3) →L[ℝ] Space3).continuous.comp_continuousOn
            hDc.continuousOn)
    have hm_cl : MemLp (fun x => ∑ i : Fin 3, u x i • derivativeFieldClosed v x i) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hcl_c.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hcl_c.norm.pow 2))
    refine hm_cl.ae_eq ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    unfold advect3R; refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivativeFieldClosed_eq hx.1]; rfl
  refine ⟨hadv_m2, ?_⟩
  have := holder_six_three
  have hprod := product_bound (F := hadv_m2.toLp (advect3R u v)) hm_u6.1 hm_v3
    (by filter_upwards [hadv_m2.coeFn_toLp] with x hx; rw [hx])
  rw [Lp.norm_toLp _ hadv_m2] at hprod
  have hsq : normL2Pipe Lz (advect3R u v) ^ 2 ≤ normLpPipe Lz 6 u ^ 2 * normLpPipe Lz 3 (derivativeField v) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg hprod 2
  rw [hv_grad] at hv3
  have hu6_sq : normLpPipe Lz 6 u ^ 2 ≤ (4 + Lz⁻¹) ^ 2 * normH1Pipe Lz u ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg hm_u6.2 2
  calc normL2Pipe Lz (advect3R u v) ^ 2
      ≤ normLpPipe Lz 6 u ^ 2 * normLpPipe Lz 3 (derivativeField v) ^ 2 := hsq
    _ ≤ ((4 + Lz⁻¹) ^ 2 * normH1Pipe Lz u ^ 2) *
        (pipeL3Const Lz * (normGradL2Pipe Lz v * normH2Pipe Lz v)) :=
        mul_le_mul hu6_sq hv3 (sq_nonneg _) (by positivity)
    _ = (4 + Lz⁻¹) ^ 2 * pipeL3Const Lz * normH1Pipe Lz u ^ 2 * (normGradL2Pipe Lz v * normH2Pipe Lz v) := by ring

/-! ## 2. Exact Fubini `L²` / `H¹` / `H²` Identities Between `axialMeanR` and `(zeroModeHoriz, zeroModeAxial)` -/

/-- Exact Fubini identity for a `z`-independent field `x ↦ g (mkSpace2 (x 0) (x 1))` on `Ω_L`. -/
lemma pipe_disk_fubini_memLp {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : Space2 → F} (hg : MemLp (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) 2 (pipeMeasure Lz)) :
    MemLp g 2 diskMeasure ∧
    normL2Pipe Lz (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) ^ 2 = Lz * normL2Disk g ^ 2 := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hmp := pipe_preserving Lz
  let eD : Horizontal ≃ᵐ Space2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hmpD : MeasurePreserving eD (volume.restrict splitDisk) diskMeasure := by
    have h1 : MeasurePreserving eD volume volume := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _
    have hpre : eD ⁻¹' Disk = splitDisk := by ext xh; rfl
    rw [← hpre]; exact h1.restrict_preimage_emb eD.measurableEmbedding Disk
  have hint_p : Integrable (fun x : Space3 => ‖g (mkSpace2 (x 0) (x 1))‖ ^ 2) (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hcomp_m : AEStronglyMeasurable (fun p : Horizontal × ℝ => g (eD p.1)) ((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz))) := by
    have h1 := hg.aestronglyMeasurable.comp_measurePreserving hmp
    refine h1.congr (ae_of_all _ fun ⟨xh, z⟩ => ?_)
    dsimp only [Function.comp_apply]
    congr 1; rw [assemble_point]; ext c; fin_cases c <;> simp [eD, mkSpace3, mkSpace2]
  -- Pick a `z0 ∈ Ioo 0 Lz` where the slice `xh ↦ g (eD xh)` is AEStronglyMeasurable on `splitDisk`
  have hg_meas : AEStronglyMeasurable g diskMeasure := by
    have hne : (volume.restrict (Ioo (0 : ℝ) Lz)) ≠ 0 := by
      intro h0
      have := congrArg (fun m : Measure ℝ => m univ) h0
      simp [Real.volume_Ioo] at this
      linarith
    have hmeas_h : AEStronglyMeasurable (fun xh : Horizontal => g (eD xh)) (volume.restrict splitDisk) := by
      obtain ⟨g1, hg1_m, hg1_ae⟩ := hcomp_m
      have hswap := (Measure.measurePreserving_swap (μ := volume.restrict (Ioo (0 : ℝ) Lz))
        (ν := volume.restrict splitDisk)).quasiMeasurePreserving.ae hg1_ae
      have hae2 := Measure.ae_ae_of_ae_prod hswap
      obtain ⟨z0, hz0⟩ := (ae_neBot.mpr hne).nonempty_of_mem hae2
      have hz0' : ∀ᵐ xh ∂volume.restrict splitDisk, (fun p => g (eD p.1)) (z0, xh).swap = g1 (z0, xh).swap := hz0
      exact (hg1_m.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr (hz0'.mono fun _ h => h.symm)
    have h2 := hmeas_h.comp_measurePreserving hmpD.symm
    refine h2.congr (ae_of_all _ fun y => ?_)
    simp [Function.comp_apply]
  have hcomp_i := (hmp.integrable_comp hint_p.aestronglyMeasurable).mpr hint_p
  have hi_left := hcomp_i.integral_prod_left
  have hconst_i (xh : Horizontal) : (∫ _ : ℝ in Ioo (0 : ℝ) Lz, ‖g (eD xh)‖ ^ 2) = Lz * ‖g (eD xh)‖ ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
  have harg_eq (xh : Horizontal) (z : ℝ) : mkSpace2 (assemble (xh, z) 0) (assemble (xh, z) 1) = eD xh := by
    rw [assemble_point]; ext c; fin_cases c <;> simp [eD, mkSpace3, mkSpace2]
  have hi_h : Integrable (fun xh : Horizontal => ‖g (eD xh)‖ ^ 2) (volume.restrict splitDisk) := by
    have h1 : Integrable (fun xh : Horizontal => Lz * ‖g (eD xh)‖ ^ 2) (volume.restrict splitDisk) :=
      hi_left.congr (ae_of_all _ fun xh => by
        dsimp only; rw [← hconst_i xh]
        refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
        dsimp only [Function.comp_apply]; rw [harg_eq xh z])
    simpa [inv_mul_cancel_left₀ hL.ne'] using h1.const_mul Lz⁻¹
  have hg_int : Integrable (fun y : Space2 => ‖g y‖ ^ 2) diskMeasure :=
    (hmpD.integrable_comp (hg_meas.norm.pow 2)).mp hi_h
  have hg_m2 : MemLp g 2 diskMeasure := (memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_int
  refine ⟨hg_m2, ?_⟩
  rw [normL2Pipe_sq_eq_integral hg, normL2Disk_sq_eq_integral hg_m2]
  change (∫ x, ‖g (mkSpace2 (x 0) (x 1))‖ ^ 2 ∂pipeMeasure Lz) = Lz * ∫ y, ‖g y‖ ^ 2 ∂diskMeasure
  rw [← hmp.integral_comp assemble.measurableEmbedding (fun x => ‖g (mkSpace2 (x 0) (x 1))‖ ^ 2)]
  change (∫ p, ((fun x => ‖g (mkSpace2 (x 0) (x 1))‖ ^ 2) ∘ assemble) p ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)))) = _
  rw [integral_prod _ hcomp_i]
  have hinner (xh : Horizontal) : (∫ z in Ioo (0 : ℝ) Lz, ‖g (mkSpace2 (assemble (xh, z) 0) (assemble (xh, z) 1))‖ ^ 2) =
      Lz * ‖g (eD xh)‖ ^ 2 := by
    have heq (z : ℝ) : ‖g (mkSpace2 (assemble (xh, z) 0) (assemble (xh, z) 1))‖ ^ 2 = ‖g (eD xh)‖ ^ 2 := by
      rw [harg_eq xh z]
    simp_rw [heq]; exact hconst_i xh
  simp_rw [Function.comp_apply, hinner, integral_const_mul]
  congr 1
  exact hmpD.integral_comp eD.measurableEmbedding (fun y => ‖g y‖ ^ 2)

/-- Exact Fubini integral identity for `z`-independent integrable fields on `Ω_L`. -/
lemma pipe_disk_fubini_integral {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Space2 → F} (hg : Integrable (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) (pipeMeasure Lz)) :
    (∫ x in PipeFund Lz, g (mkSpace2 (x 0) (x 1))) = Lz • ∫ y in Disk, g y := by
  have hmp := pipe_preserving Lz
  let eD : Horizontal ≃ᵐ Space2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hmpD : MeasurePreserving eD (volume.restrict splitDisk) diskMeasure := by
    have h1 : MeasurePreserving eD volume volume := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _
    have hpre : eD ⁻¹' Disk = splitDisk := by ext xh; rfl
    rw [← hpre]; exact h1.restrict_preimage_emb eD.measurableEmbedding Disk
  have hcomp := (hmp.integrable_comp hg.aestronglyMeasurable).mpr hg
  change (∫ x, g (mkSpace2 (x 0) (x 1)) ∂pipeMeasure Lz) = Lz • ∫ y, g y ∂diskMeasure
  rw [← hmp.integral_comp assemble.measurableEmbedding (fun x => g (mkSpace2 (x 0) (x 1)))]
  change (∫ p, ((fun x => g (mkSpace2 (x 0) (x 1))) ∘ assemble) p ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)))) = _
  rw [integral_prod _ hcomp]
  have hinner (xh : Horizontal) : (∫ z in Ioo (0 : ℝ) Lz, g (mkSpace2 (assemble (xh, z) 0) (assemble (xh, z) 1))) =
      Lz • g (eD xh) := by
    have heq (z : ℝ) : g (mkSpace2 (assemble (xh, z) 0) (assemble (xh, z) 1)) = g (eD xh) := by
      congr 1; rw [assemble_point]; ext c; fin_cases c <;> simp [eD, mkSpace3, mkSpace2]
    simp_rw [heq, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
  simp_rw [Function.comp_apply, hinner, integral_smul]
  congr 1
  exact hmpD.integral_comp eD.measurableEmbedding g

/-- Any `HasWeakDerivPipe` of `axialMeanR Lz u` descends to `HasWeakDerivDisk` of `zeroModeHoriz` and `zeroModeAxial`. -/
lemma pipe_weakDeriv_to_disk {Lz : ℝ} (hL : 0 < Lz) {u g : Space3 → Space3}
    (i : Fin 2) (hwk : HasWeakDerivPipe Lz i.castSucc (axialMeanR Lz u) (axialMeanR Lz g)) :
    HasWeakDerivDisk i (zeroModeHoriz Lz u) (zeroModeHoriz Lz g) ∧
    HasWeakDerivDisk i (zeroModeAxial Lz u) (zeroModeAxial Lz g) := by
  let pH : Space3 →L[ℝ] Space2 :=
    ({ toFun := fun v => mkSpace2 (v 0) (v 1)
       map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace2]
       map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace2] } : Space3 →ₗ[ℝ] Space2).toContinuousLinearMap
  let pZ : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
  have hproj_H (f : Space3 → Space3) (x : Space3) : pH (axialMeanR Lz f x) = zeroModeHoriz Lz f (mkSpace2 (x 0) (x 1)) := by
    ext c; fin_cases c <;> simp [pH, zeroModeHoriz, axialMeanR, mkSpace2, mkSpace3]
  have hproj_Z (f : Space3 → Space3) (x : Space3) : pZ (axialMeanR Lz f x) = zeroModeAxial Lz f (mkSpace2 (x 0) (x 1)) := by
    simp [pZ, zeroModeAxial, axialMeanR, mkSpace2, mkSpace3]
  have hmuH : MemLp (zeroModeHoriz Lz u) 2 diskMeasure :=
    (pipe_disk_fubini_memLp hL ((pH.comp_memLp' hwk.1).ae_eq (ae_of_all _ (hproj_H u)))).1
  have hmgH : MemLp (zeroModeHoriz Lz g) 2 diskMeasure :=
    (pipe_disk_fubini_memLp hL ((pH.comp_memLp' hwk.2.1).ae_eq (ae_of_all _ (hproj_H g)))).1
  have hmuZ : MemLp (zeroModeAxial Lz u) 2 diskMeasure :=
    (pipe_disk_fubini_memLp hL ((pZ.comp_memLp' hwk.1).ae_eq (ae_of_all _ (hproj_Z u)))).1
  have hmgZ : MemLp (zeroModeAxial Lz g) 2 diskMeasure :=
    (pipe_disk_fubini_memLp hL ((pZ.comp_memLp' hwk.2.1).ae_eq (ae_of_all _ (hproj_Z g)))).1
  -- Lift any `IsSmoothDiskTest φ` to `Φ(x) = φ(mkSpace2 (x 0) (x 1))`
  have hlift (φ : Space2 → ℝ) (hφ : IsSmoothDiskTest φ) :
      let Φ : Space3 → ℝ := fun x => φ (mkSpace2 (x 0) (x 1))
      IsSmoothPeriodicPipeTest Lz Φ ∧ ∀ x : Space3, partial3 i.castSucc Φ x = partial2 i φ (mkSpace2 (x 0) (x 1)) := by
    intro Φ
    let proj2 : Space3 →L[ℝ] Space2 := pH
    have hΦ_sm : ContDiff ℝ ∞ Φ := hφ.1.comp proj2.contDiff
    have hΦ_per : IsAxialPeriodic Lz Φ := fun x => by simp [Φ, shiftZ, mkSpace3, mkSpace2]
    obtain ⟨r0, hr0_nn, hr0_lt, hvan⟩ := hφ.2
    have hΦ_test : IsSmoothPeriodicPipeTest Lz Φ :=
      ⟨⟨hΦ_sm, hΦ_per⟩, r0, hr0_lt, fun x hx => hvan (mkSpace2 (x 0) (x 1)) (by
        have hsq : r0 ^ 2 ≤ rad3 x ^ 2 := pow_le_pow_left₀ hr0_nn hx 2
        rw [rad3, Real.sq_sqrt (by unfold radSq3; positivity)] at hsq
        simpa [mkSpace2, radSq3] using hsq)⟩
    refine ⟨hΦ_test, fun x => ?_⟩
    have hfd := (hφ.1.differentiable (by simp) (proj2 x)).hasFDerivAt.comp x proj2.hasFDerivAt
    have hpb : proj2 (basis3 i.castSucc) = basis2 i := by
      ext c; fin_cases i <;> fin_cases c <;> simp [proj2, pH, basis3, basis2, mkSpace2]
    unfold partial3 partial2
    change fderiv ℝ (φ ∘ proj2) x (basis3 i.castSucc) = _
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, hpb]; rfl
  refine ⟨⟨hmuH, hmgH, fun φ hφ => ?_⟩, ⟨hmuZ, hmgZ, fun φ hφ => ?_⟩⟩
  · obtain ⟨hΦ_test, hΦ_der⟩ := hlift φ hφ
    have hpair := congrArg pH (hwk.2.2 (fun x => φ (mkSpace2 (x 0) (x 1))) hΦ_test)
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hi1 : Integrable (fun x => φ (mkSpace2 (x 0) (x 1)) • axialMeanR Lz g x) (pipeMeasure Lz) :=
      memLp_one_iff_integrable.mp ((pipe_continuous_l2 hΦ_test.1.1.continuous Lz).smul hwk.2.1)
    have hi2 : Integrable (fun x => partial3 i.castSucc (fun y => φ (mkSpace2 (y 0) (y 1))) x • axialMeanR Lz u x) (pipeMeasure Lz) :=
      memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hΦ_test.1.1 i.castSucc) Lz).smul hwk.1)
    change pH (∫ x, partial3 i.castSucc (fun y => φ (mkSpace2 (y 0) (y 1))) x • axialMeanR Lz u x ∂pipeMeasure Lz) =
      pH (-(∫ x, φ (mkSpace2 (x 0) (x 1)) • axialMeanR Lz g x ∂pipeMeasure Lz)) at hpair
    rw [map_neg, ← pH.integral_comp_comm hi1, ← pH.integral_comp_comm hi2] at hpair
    have hl : (∫ x, pH (φ (mkSpace2 (x 0) (x 1)) • axialMeanR Lz g x) ∂pipeMeasure Lz) =
        Lz • ∫ y in Disk, φ y • zeroModeHoriz Lz g y := by
      have he : (fun x => pH (φ (mkSpace2 (x 0) (x 1)) • axialMeanR Lz g x)) =
          fun x => φ (mkSpace2 (x 0) (x 1)) • zeroModeHoriz Lz g (mkSpace2 (x 0) (x 1)) :=
        funext fun x => by rw [map_smul, hproj_H]
      rw [he]; exact pipe_disk_fubini_integral hL (g := fun y => φ y • zeroModeHoriz Lz g y) (he ▸ pH.integrable_comp hi1)
    have hr : (∫ x, pH (partial3 i.castSucc (fun y => φ (mkSpace2 (y 0) (y 1))) x • axialMeanR Lz u x) ∂pipeMeasure Lz) =
        Lz • ∫ y in Disk, partial2 i φ y • zeroModeHoriz Lz u y := by
      have he : (fun x => pH (partial3 i.castSucc (fun y => φ (mkSpace2 (y 0) (y 1))) x • axialMeanR Lz u x)) =
          fun x => partial2 i φ (mkSpace2 (x 0) (x 1)) • zeroModeHoriz Lz u (mkSpace2 (x 0) (x 1)) :=
        funext fun x => by rw [map_smul, hΦ_der, hproj_H]
      rw [he]; exact pipe_disk_fubini_integral hL (g := fun y => partial2 i φ y • zeroModeHoriz Lz u y) (he ▸ pH.integrable_comp hi2)
    rw [hl, hr, ← smul_neg] at hpair
    exact smul_right_injective Space2 hL.ne' hpair
  · obtain ⟨hΦ_test, hΦ_der⟩ := hlift φ hφ
    have hpair := congrArg pZ (hwk.2.2 (fun x => φ (mkSpace2 (x 0) (x 1))) hΦ_test)
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hi1 : Integrable (fun x => φ (mkSpace2 (x 0) (x 1)) • axialMeanR Lz g x) (pipeMeasure Lz) :=
      memLp_one_iff_integrable.mp ((pipe_continuous_l2 hΦ_test.1.1.continuous Lz).smul hwk.2.1)
    have hi2 : Integrable (fun x => partial3 i.castSucc (fun y => φ (mkSpace2 (y 0) (y 1))) x • axialMeanR Lz u x) (pipeMeasure Lz) :=
      memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hΦ_test.1.1 i.castSucc) Lz).smul hwk.1)
    change pZ (∫ x, partial3 i.castSucc (fun y => φ (mkSpace2 (y 0) (y 1))) x • axialMeanR Lz u x ∂pipeMeasure Lz) =
      pZ (-(∫ x, φ (mkSpace2 (x 0) (x 1)) • axialMeanR Lz g x ∂pipeMeasure Lz)) at hpair
    rw [map_neg, ← pZ.integral_comp_comm hi1, ← pZ.integral_comp_comm hi2] at hpair
    have hl : (∫ x, pZ (φ (mkSpace2 (x 0) (x 1)) • axialMeanR Lz g x) ∂pipeMeasure Lz) =
        Lz • ∫ y in Disk, φ y • zeroModeAxial Lz g y := by
      have he : (fun x => pZ (φ (mkSpace2 (x 0) (x 1)) • axialMeanR Lz g x)) =
          fun x => φ (mkSpace2 (x 0) (x 1)) • zeroModeAxial Lz g (mkSpace2 (x 0) (x 1)) :=
        funext fun x => by rw [map_smul, hproj_Z]
      rw [he]; exact pipe_disk_fubini_integral hL (g := fun y => φ y • zeroModeAxial Lz g y) (he ▸ pZ.integrable_comp hi1)
    have hr : (∫ x, pZ (partial3 i.castSucc (fun y => φ (mkSpace2 (y 0) (y 1))) x • axialMeanR Lz u x) ∂pipeMeasure Lz) =
        Lz • ∫ y in Disk, partial2 i φ y • zeroModeAxial Lz u y := by
      have he : (fun x => pZ (partial3 i.castSucc (fun y => φ (mkSpace2 (y 0) (y 1))) x • axialMeanR Lz u x)) =
          fun x => partial2 i φ (mkSpace2 (x 0) (x 1)) • zeroModeAxial Lz u (mkSpace2 (x 0) (x 1)) :=
        funext fun x => by rw [map_smul, hΦ_der, hproj_Z]
      rw [he]; exact pipe_disk_fubini_integral hL (g := fun y => partial2 i φ y • zeroModeAxial Lz u y) (he ▸ pZ.integrable_comp hi2)
    rw [hl, hr, ← smul_neg] at hpair
    exact smul_right_injective ℝ hL.ne' hpair

/-- Exact `L²` splitting of `axialMeanR Lz u` into `(zeroModeHoriz Lz u, zeroModeAxial Lz u)`. -/
lemma axialMeanR_normL2_sq_eq_disk {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3}
    (hu : MemLp u 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (axialMeanR Lz u) ^ 2 =
      Lz * (normL2Disk (zeroModeHoriz Lz u) ^ 2 + normL2Disk (zeroModeAxial Lz u) ^ 2) := by
  have hm := (axialMeanR_memLp_and_norm_le hL hu).1
  let g : Space2 → Space3 := fun y => mkSpace3 (zeroModeHoriz Lz u y 0) (zeroModeHoriz Lz u y 1) (zeroModeAxial Lz u y)
  have hge (x : Space3) : axialMeanR Lz u x = g (mkSpace2 (x 0) (x 1)) := by
    ext c; fin_cases c <;> simp [g, zeroModeHoriz, zeroModeAxial, axialMeanR, mkSpace2, mkSpace3]
  have hm' : MemLp (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) 2 (pipeMeasure Lz) :=
    hm.ae_eq (ae_of_all _ hge)
  obtain ⟨hg_m2, hfub⟩ := pipe_disk_fubini_memLp hL hm'
  rw [normL2Pipe_congr_ae (ae_of_all _ hge), hfub]
  congr 1
  let pH : Space3 →L[ℝ] Space2 :=
    ({ toFun := fun v => mkSpace2 (v 0) (v 1)
       map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace2]
       map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace2] } : Space3 →ₗ[ℝ] Space2).toContinuousLinearMap
  let pZ : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
  have hH : MemLp (zeroModeHoriz Lz u) 2 diskMeasure :=
    (pH.comp_memLp' hg_m2).ae_eq (ae_of_all _ fun y => by ext c; fin_cases c <;> simp [pH, g, mkSpace2, mkSpace3])
  have hZ : MemLp (zeroModeAxial Lz u) 2 diskMeasure :=
    (pZ.comp_memLp' hg_m2).ae_eq (ae_of_all _ fun y => by simp [pZ, g, mkSpace3])
  rw [normL2Disk_sq_eq_integral hg_m2, normL2Disk_sq_eq_integral hH, normL2Disk_sq_eq_integral hZ]
  change (∫ y, ‖g y‖ ^ 2 ∂diskMeasure) = (∫ y, ‖zeroModeHoriz Lz u y‖ ^ 2 ∂diskMeasure) + ∫ y, ‖zeroModeAxial Lz u y‖ ^ 2 ∂diskMeasure
  rw [← integral_add ((memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).mp hH)
    ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [g, mkSpace3]

/-- Exact `H¹` identities between `axialMeanR Lz u` and `(zeroModeHoriz Lz u, zeroModeAxial Lz u)` for ANY `InH1Pipe Lz u`! -/
lemma zeroMode_H1_identities {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3} (hu : InH1Pipe Lz u) :
    InH1Disk (zeroModeHoriz Lz u) ∧ InH1Disk (zeroModeAxial Lz u) ∧
    Lz * (normH1Disk (zeroModeHoriz Lz u) ^ 2 + normH1Disk (zeroModeAxial Lz u) ^ 2) =
      normH1Pipe Lz (axialMeanR Lz u) ^ 2 ∧
    normH1Pipe Lz (axialMeanR Lz u) ≤
      Real.sqrt Lz * (normH1Disk (zeroModeHoriz Lz u) + normH1Disk (zeroModeAxial Lz u)) ∧
    normH1Disk (zeroModeHoriz Lz u) ≤ Lz ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz u ∧
    normH1Disk (zeroModeAxial Lz u) ≤ Lz ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz u := by
  have hwk_m (i : Fin 3) := axialMeanR_hasWeakDerivPipe hL hu i
  have hwk_d (i : Fin 2) := pipe_weakDeriv_to_disk hL i (hwk_m i.castSucc)
  have hH1_H : InH1Disk (zeroModeHoriz Lz u) :=
    ⟨(hwk_d 0).1.1, fun i => ⟨_, (hwk_d i).1⟩⟩
  have hH1_Z : InH1Disk (zeroModeAxial Lz u) :=
    ⟨(hwk_d 0).2.1, fun i => ⟨_, (hwk_d i).2⟩⟩
  -- `weakDerivPipe Lz 2 (axialMeanR Lz u) =ᵐ 0` because `axialMeanR` is `z`-independent!
  have hwd2_zero : weakDerivPipe Lz 2 (axialMeanR Lz u) =ᵐ[pipeMeasure Lz] 0 := by
    have hwk2 : HasWeakDerivPipe Lz 2 (axialMeanR Lz u) 0 := by
      refine ⟨(axialMeanR_memLp_and_norm_le hL hu.1).1, MemLp.zero, fun φ hφ => ?_⟩
      simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero]
      have hmp := pipe_preserving Lz
      have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
      have hi : Integrable (fun x => partial3 2 φ x • axialMeanR Lz u x) (pipeMeasure Lz) :=
        memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 2) Lz).smul
          (axialMeanR_memLp_and_norm_le hL hu.1).1)
      have hcomp := (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
      change (∫ x, partial3 2 φ x • axialMeanR Lz u x ∂pipeMeasure Lz) = 0
      rw [← hmp.integral_comp assemble.measurableEmbedding (fun x => partial3 2 φ x • axialMeanR Lz u x)]
      change (∫ p, ((fun x => partial3 2 φ x • axialMeanR Lz u x) ∘ assemble) p ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)))) = 0
      rw [integral_prod _ hcomp]
      refine setIntegral_eq_zero_of_forall_eq_zero fun xh hxh => ?_
      have hconst (z : ℝ) : axialMeanR Lz u (assemble (xh, z)) = axialMeanR Lz u (assemble (xh, 0)) := by
        unfold axialMeanR; simp [assemble_point, mkSpace3]
      simp_rw [Function.comp_apply, hconst]
      rw [integral_smul_const]
      have hper : (∫ z in Ioo (0 : ℝ) Lz, partial3 2 φ (assemble (xh, z))) = 0 := by
        have h := (axial_periodic_derivative (x := mkSpace2 (xh 0) (xh 1)) hxh hφ.1.1.contDiffOn hφ.1.2).2
        rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at h
        refine (setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_).trans h
        congr 1; ext c; fin_cases c <;> simp [assemble_point, axialLine, mkSpace3, mkSpace2]
      rw [hper, zero_smul]
    exact weak_unique hL (real_weak ⟨(axialMeanR_memLp_and_norm_le hL hu.1).1, fun i => ⟨_, hwk_m i⟩⟩ 2) hwk2
  have hwd_H (i : Fin 2) : weakDerivDisk i (zeroModeHoriz Lz u) =ᵐ[diskMeasure] zeroModeHoriz Lz (weakDerivPipe Lz i.castSucc u) := by
    have hex : ∃ g, HasWeakDerivDisk i (zeroModeHoriz Lz u) g := ⟨_, (hwk_d i).1⟩
    have hspec : HasWeakDerivDisk i (zeroModeHoriz Lz u) (weakDerivDisk i (zeroModeHoriz Lz u)) := by
      change HasWeakDerivDisk i (zeroModeHoriz Lz u) (if h : ∃ g, HasWeakDerivDisk i (zeroModeHoriz Lz u) g then Classical.choose h else 0)
      rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact disk_weak_unique hspec (hwk_d i).1
  have hwd_Z (i : Fin 2) : weakDerivDisk i (zeroModeAxial Lz u) =ᵐ[diskMeasure] zeroModeAxial Lz (weakDerivPipe Lz i.castSucc u) := by
    have hex : ∃ g, HasWeakDerivDisk i (zeroModeAxial Lz u) g := ⟨_, (hwk_d i).2⟩
    have hspec : HasWeakDerivDisk i (zeroModeAxial Lz u) (weakDerivDisk i (zeroModeAxial Lz u)) := by
      change HasWeakDerivDisk i (zeroModeAxial Lz u) (if h : ∃ g, HasWeakDerivDisk i (zeroModeAxial Lz u) g then Classical.choose h else 0)
      rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact disk_weak_unique hspec (hwk_d i).2
  have hwd_m (i : Fin 3) : weakDerivPipe Lz i (axialMeanR Lz u) =ᵐ[pipeMeasure Lz] axialMeanR Lz (weakDerivPipe Lz i u) :=
    real_weakDerivPipe_eq_ae hL (hwk_m i)
  have hH1_id : Lz * (normH1Disk (zeroModeHoriz Lz u) ^ 2 + normH1Disk (zeroModeAxial Lz u) ^ 2) =
      normH1Pipe Lz (axialMeanR Lz u) ^ 2 := by
    have h1 : normH1Disk (zeroModeHoriz Lz u) ^ 2 = normL2Disk (zeroModeHoriz Lz u) ^ 2 + normGradL2Disk (zeroModeHoriz Lz u) ^ 2 := by
      unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
    have h2 : normH1Disk (zeroModeAxial Lz u) ^ 2 = normL2Disk (zeroModeAxial Lz u) ^ 2 + normGradL2Disk (zeroModeAxial Lz u) ^ 2 := by
      unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
    have h3 : normH1Pipe Lz (axialMeanR Lz u) ^ 2 = normL2Pipe Lz (axialMeanR Lz u) ^ 2 + normGradL2Pipe Lz (axialMeanR Lz u) ^ 2 := by
      unfold normH1Pipe; rw [Real.sq_sqrt (by positivity)]
    rw [h1, h2, h3, axialMeanR_normL2_sq_eq_disk hL hu.1]
    have hG : Lz * (normGradL2Disk (zeroModeHoriz Lz u) ^ 2 + normGradL2Disk (zeroModeAxial Lz u) ^ 2) =
        normGradL2Pipe Lz (axialMeanR Lz u) ^ 2 := by
      unfold normGradL2Disk normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_three]
      have hpart (i : Fin 2) : normL2Pipe Lz (weakDerivPipe Lz i.castSucc (axialMeanR Lz u)) ^ 2 =
          Lz * (normL2Disk (weakDerivDisk i (zeroModeHoriz Lz u)) ^ 2 + normL2Disk (weakDerivDisk i (zeroModeAxial Lz u)) ^ 2) := by
        rw [normL2Pipe_congr_ae (hwd_m i.castSucc), normL2Disk_congr_ae (hwd_H i), normL2Disk_congr_ae (hwd_Z i)]
        exact axialMeanR_normL2_sq_eq_disk hL (real_weak hu i.castSucc).2.1
      have h0 := hpart 0; have h1' := hpart 1
      have h2z : normL2Pipe Lz (weakDerivPipe Lz 2 (axialMeanR Lz u)) = 0 := by
        rw [normL2Pipe_congr_ae hwd2_zero]; unfold normL2Pipe normLpPipe; simp
      change Lz * ((normL2Disk (weakDerivDisk 0 (zeroModeHoriz Lz u)) ^ 2 + normL2Disk (weakDerivDisk 1 (zeroModeHoriz Lz u)) ^ 2) +
          (normL2Disk (weakDerivDisk 0 (zeroModeAxial Lz u)) ^ 2 + normL2Disk (weakDerivDisk 1 (zeroModeAxial Lz u)) ^ 2)) =
        normL2Pipe Lz (weakDerivPipe Lz (0 : Fin 2).castSucc (axialMeanR Lz u)) ^ 2 +
        normL2Pipe Lz (weakDerivPipe Lz (1 : Fin 2).castSucc (axialMeanR Lz u)) ^ 2 +
        normL2Pipe Lz (weakDerivPipe Lz 2 (axialMeanR Lz u)) ^ 2
      rw [h0, h1', h2z]; ring
    linarith
  have hm_le_u : normH1Pipe Lz (axialMeanR Lz u) ≤ normH1Pipe Lz u := by
    apply le_of_sq_le_sq _ (normH1Pipe_nonneg _ _)
    unfold normH1Pipe; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hL2 : normL2Pipe Lz (axialMeanR Lz u) ^ 2 ≤ normL2Pipe Lz u ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (axialMeanR_memLp_and_norm_le hL hu.1).2 2
    have hG : normGradL2Pipe Lz (axialMeanR Lz u) ^ 2 ≤ normGradL2Pipe Lz u ^ 2 := by
      unfold normGradL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [normL2Pipe_congr_ae (hwd_m i)]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (axialMeanR_memLp_and_norm_le hL (real_weak hu i).2.1).2 2
    linarith
  have hsum_le : normH1Pipe Lz (axialMeanR Lz u) ≤
      Real.sqrt Lz * (normH1Disk (zeroModeHoriz Lz u) + normH1Disk (zeroModeAxial Lz u)) := by
    apply le_of_sq_le_sq _ (show 0 ≤ Real.sqrt Lz * (normH1Disk (zeroModeHoriz Lz u) + normH1Disk (zeroModeAxial Lz u)) from
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    rw [← hH1_id, mul_pow, Real.sq_sqrt hL.le]
    have hnn : 0 ≤ 2 * normH1Disk (zeroModeHoriz Lz u) * normH1Disk (zeroModeAxial Lz u) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    nlinarith [hL, hnn]
  have hLz_inv : (Lz ^ (-(1 / 2 : ℝ))) ^ 2 = Lz⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le, show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hH_le : normH1Disk (zeroModeHoriz Lz u) ≤ Lz ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz u := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hL.le _) (normH1Pipe_nonneg _ _))
    rw [mul_pow, hLz_inv]
    have h1 : Lz * normH1Disk (zeroModeHoriz Lz u) ^ 2 ≤ normH1Pipe Lz u ^ 2 := by
      have hsq := pow_le_pow_left₀ (normH1Pipe_nonneg _ _) hm_le_u 2
      nlinarith [hH1_id, sq_nonneg (normH1Disk (zeroModeAxial Lz u)), hL]
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
    rwa [inv_mul_cancel_left₀ hL.ne'] at this
  have hZ_le : normH1Disk (zeroModeAxial Lz u) ≤ Lz ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz u := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hL.le _) (normH1Pipe_nonneg _ _))
    rw [mul_pow, hLz_inv]
    have h1 : Lz * normH1Disk (zeroModeAxial Lz u) ^ 2 ≤ normH1Pipe Lz u ^ 2 := by
      have hsq := pow_le_pow_left₀ (normH1Pipe_nonneg _ _) hm_le_u 2
      nlinarith [hH1_id, sq_nonneg (normH1Disk (zeroModeHoriz Lz u)), hL]
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
    rwa [inv_mul_cancel_left₀ hL.ne'] at this
  exact ⟨hH1_H, hH1_Z, hH1_id, hsum_le, hH_le, hZ_le⟩

/-- `H²(D)` norms of `zeroModeHoriz` and `zeroModeAxial` are bounded by `Lz^{-1/2} * normH2Pipe Lz u`. -/
lemma zeroMode_H2_le_pipe {Lz : ℝ} (hL : 0 < Lz) {u : Space3 → Space3} (hu : InH2Pipe Lz u) :
    normH2Disk (zeroModeHoriz Lz u) ≤ Lz ^ (-(1 / 2 : ℝ)) * normH2Pipe Lz u ∧
    normH2Disk (zeroModeAxial Lz u) ≤ Lz ^ (-(1 / 2 : ℝ)) * normH2Pipe Lz u := by
  have h1 := zeroMode_H1_identities hL hu.1
  have hwk_m (j : Fin 2) := axialMeanR_hasWeakDerivPipe hL hu.1 j.castSucc
  have hwk_d (j : Fin 2) := pipe_weakDeriv_to_disk hL j (hwk_m j)
  have hwd_H (j : Fin 2) : weakDerivDisk j (zeroModeHoriz Lz u) =ᵐ[diskMeasure] zeroModeHoriz Lz (weakDerivPipe Lz j.castSucc u) := by
    have hex : ∃ g, HasWeakDerivDisk j (zeroModeHoriz Lz u) g := ⟨_, (hwk_d j).1⟩
    have hspec : HasWeakDerivDisk j (zeroModeHoriz Lz u) (weakDerivDisk j (zeroModeHoriz Lz u)) := by
      change HasWeakDerivDisk j (zeroModeHoriz Lz u) (if h : ∃ g, HasWeakDerivDisk j (zeroModeHoriz Lz u) g then Classical.choose h else 0)
      rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact disk_weak_unique hspec (hwk_d j).1
  have hwd_Z (j : Fin 2) : weakDerivDisk j (zeroModeAxial Lz u) =ᵐ[diskMeasure] zeroModeAxial Lz (weakDerivPipe Lz j.castSucc u) := by
    have hex : ∃ g, HasWeakDerivDisk j (zeroModeAxial Lz u) g := ⟨_, (hwk_d j).2⟩
    have hspec : HasWeakDerivDisk j (zeroModeAxial Lz u) (weakDerivDisk j (zeroModeAxial Lz u)) := by
      change HasWeakDerivDisk j (zeroModeAxial Lz u) (if h : ∃ g, HasWeakDerivDisk j (zeroModeAxial Lz u) g then Classical.choose h else 0)
      rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact disk_weak_unique hspec (hwk_d j).2
  have hhess (i j : Fin 2) :
      Lz * (normL2Disk (weakDerivDisk i (weakDerivDisk j (zeroModeHoriz Lz u))) ^ 2 +
        normL2Disk (weakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz u))) ^ 2) ≤
      normL2Pipe Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc u)) ^ 2 := by
    have hwk_j2 := axialMeanR_hasWeakDerivPipe hL (hu.2 j.castSucc) i.castSucc
    have hwk_d2 := pipe_weakDeriv_to_disk hL i hwk_j2
    have hcongr_H : HasWeakDerivDisk i (weakDerivDisk j (zeroModeHoriz Lz u))
        (zeroModeHoriz Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc u))) := by
      refine ⟨(hwk_d2.1).1.ae_eq (hwd_H j).symm, (hwk_d2.1).2.1, fun φ hφ => ?_⟩
      change (∫ y, partial2 i φ y • weakDerivDisk j (zeroModeHoriz Lz u) y ∂diskMeasure) = _
      rw [integral_congr_ae ((hwd_H j).mono fun y hy => by rw [hy])]
      exact (hwk_d2.1).2.2 φ hφ
    have hcongr_Z : HasWeakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz u))
        (zeroModeAxial Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc u))) := by
      refine ⟨(hwk_d2.2).1.ae_eq (hwd_Z j).symm, (hwk_d2.2).2.1, fun φ hφ => ?_⟩
      change (∫ y, partial2 i φ y • weakDerivDisk j (zeroModeAxial Lz u) y ∂diskMeasure) = _
      rw [integral_congr_ae ((hwd_Z j).mono fun y hy => by rw [hy])]
      exact (hwk_d2.2).2.2 φ hφ
    have hwd2_H : weakDerivDisk i (weakDerivDisk j (zeroModeHoriz Lz u)) =ᵐ[diskMeasure]
        zeroModeHoriz Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc u)) := by
      have hex : ∃ g, HasWeakDerivDisk i (weakDerivDisk j (zeroModeHoriz Lz u)) g := ⟨_, hcongr_H⟩
      have hspec : HasWeakDerivDisk i (weakDerivDisk j (zeroModeHoriz Lz u)) (weakDerivDisk i (weakDerivDisk j (zeroModeHoriz Lz u))) := by
        change HasWeakDerivDisk i (weakDerivDisk j (zeroModeHoriz Lz u))
          (if h : ∃ g, HasWeakDerivDisk i (weakDerivDisk j (zeroModeHoriz Lz u)) g then Classical.choose h else 0)
        rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact disk_weak_unique hspec hcongr_H
    have hwd2_Z : weakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz u)) =ᵐ[diskMeasure]
        zeroModeAxial Lz (weakDerivPipe Lz i.castSucc (weakDerivPipe Lz j.castSucc u)) := by
      have hex : ∃ g, HasWeakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz u)) g := ⟨_, hcongr_Z⟩
      have hspec : HasWeakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz u)) (weakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz u))) := by
        change HasWeakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz u))
          (if h : ∃ g, HasWeakDerivDisk i (weakDerivDisk j (zeroModeAxial Lz u)) g then Classical.choose h else 0)
        rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact disk_weak_unique hspec hcongr_Z
    rw [normL2Disk_congr_ae hwd2_H, normL2Disk_congr_ae hwd2_Z,
      ← axialMeanR_normL2_sq_eq_disk hL (real_weak (hu.2 j.castSucc) i.castSucc).2.1]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (axialMeanR_memLp_and_norm_le hL (real_weak (hu.2 j.castSucc) i.castSucc).2.1).2 2
  have hHess_sum : Lz * (normHessL2Disk (zeroModeHoriz Lz u) ^ 2 + normHessL2Disk (zeroModeAxial Lz u) ^ 2) ≤
      normHessL2Pipe Lz u ^ 2 := by
    unfold normHessL2Disk normHessL2Pipe
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    have h00 := hhess 0 0; have h01 := hhess 0 1; have h10 := hhess 1 0; have h11 := hhess 1 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h00 h01 h10 h11
    have hnn : 0 ≤ normL2Pipe Lz (weakDerivPipe Lz 0 (weakDerivPipe Lz 2 u)) ^ 2 +
        normL2Pipe Lz (weakDerivPipe Lz 1 (weakDerivPipe Lz 2 u)) ^ 2 +
        (normL2Pipe Lz (weakDerivPipe Lz 2 (weakDerivPipe Lz 0 u)) ^ 2 +
        normL2Pipe Lz (weakDerivPipe Lz 2 (weakDerivPipe Lz 1 u)) ^ 2 +
        normL2Pipe Lz (weakDerivPipe Lz 2 (weakDerivPipe Lz 2 u)) ^ 2) := by positivity
    change Lz * (((normL2Disk (weakDerivDisk 0 (weakDerivDisk 0 (zeroModeHoriz Lz u))) ^ 2 +
        normL2Disk (weakDerivDisk 0 (weakDerivDisk 1 (zeroModeHoriz Lz u))) ^ 2) +
        (normL2Disk (weakDerivDisk 1 (weakDerivDisk 0 (zeroModeHoriz Lz u))) ^ 2 +
        normL2Disk (weakDerivDisk 1 (weakDerivDisk 1 (zeroModeHoriz Lz u))) ^ 2)) +
        ((normL2Disk (weakDerivDisk 0 (weakDerivDisk 0 (zeroModeAxial Lz u))) ^ 2 +
        normL2Disk (weakDerivDisk 0 (weakDerivDisk 1 (zeroModeAxial Lz u))) ^ 2) +
        (normL2Disk (weakDerivDisk 1 (weakDerivDisk 0 (zeroModeAxial Lz u))) ^ 2 +
        normL2Disk (weakDerivDisk 1 (weakDerivDisk 1 (zeroModeAxial Lz u))) ^ 2))) ≤ _
    linarith
  have hH1_sum : Lz * (normH1Disk (zeroModeHoriz Lz u) ^ 2 + normH1Disk (zeroModeAxial Lz u) ^ 2) ≤ normH1Pipe Lz u ^ 2 := by
    rw [h1.2.2.1]
    have hm_le : normH1Pipe Lz (axialMeanR Lz u) ^ 2 ≤ normH1Pipe Lz u ^ 2 := by
      unfold normH1Pipe; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hL2 : normL2Pipe Lz (axialMeanR Lz u) ^ 2 ≤ normL2Pipe Lz u ^ 2 :=
        pow_le_pow_left₀ (show 0 ≤ normL2Pipe Lz (axialMeanR Lz u) from ENNReal.toReal_nonneg)
          (axialMeanR_memLp_and_norm_le hL hu.1.1).2 2
      have hG : normGradL2Pipe Lz (axialMeanR Lz u) ^ 2 ≤ normGradL2Pipe Lz u ^ 2 := by
        unfold normGradL2Pipe
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (axialMeanR_hasWeakDerivPipe hL hu.1 i))]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg (axialMeanR_memLp_and_norm_le hL (real_weak hu.1 i).2.1).2 2
      linarith
    exact hm_le
  have hH2_tot : Lz * (normH2Disk (zeroModeHoriz Lz u) ^ 2 + normH2Disk (zeroModeAxial Lz u) ^ 2) ≤ normH2Pipe Lz u ^ 2 := by
    have hH2H : normH2Disk (zeroModeHoriz Lz u) ^ 2 = normH1Disk (zeroModeHoriz Lz u) ^ 2 + normHessL2Disk (zeroModeHoriz Lz u) ^ 2 := by
      unfold normH2Disk; rw [Real.sq_sqrt (by positivity)]
    have hH2Z : normH2Disk (zeroModeAxial Lz u) ^ 2 = normH1Disk (zeroModeAxial Lz u) ^ 2 + normHessL2Disk (zeroModeAxial Lz u) ^ 2 := by
      unfold normH2Disk; rw [Real.sq_sqrt (by positivity)]
    have hH2P : normH2Pipe Lz u ^ 2 = normH1Pipe Lz u ^ 2 + normHessL2Pipe Lz u ^ 2 := by
      unfold normH2Pipe; rw [Real.sq_sqrt (by positivity)]
    rw [hH2H, hH2Z, hH2P]; linarith
  have hLz_inv : (Lz ^ (-(1 / 2 : ℝ))) ^ 2 = Lz⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le, show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hL.le _) (Real.sqrt_nonneg _))
    rw [mul_pow, hLz_inv]
    have h1' : Lz * normH2Disk (zeroModeHoriz Lz u) ^ 2 ≤ normH2Pipe Lz u ^ 2 := by
      nlinarith [hH2_tot, sq_nonneg (normH2Disk (zeroModeAxial Lz u)), hL]
    have := mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hL.le)
    rwa [inv_mul_cancel_left₀ hL.ne'] at this
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hL.le _) (Real.sqrt_nonneg _))
    rw [mul_pow, hLz_inv]
    have h1' : Lz * normH2Disk (zeroModeAxial Lz u) ^ 2 ≤ normH2Pipe Lz u ^ 2 := by
      nlinarith [hH2_tot, sq_nonneg (normH2Disk (zeroModeHoriz Lz u)), hL]
    have := mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hL.le)
    rwa [inv_mul_cancel_left₀ hL.ne'] at this

/-- Helper: `InH1Pipe` is closed under addition and subtraction, and satisfies the triangle inequality. -/
private lemma inH1Pipe_add {Lz : ℝ} {u v : Space3 → Space3} (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) :
    InH1Pipe Lz (fun x => u x + v x) := by
  refine ⟨hu.1.add hv.1, fun i => ?_⟩
  have hwu := real_weak hu i; have hwv := real_weak hv i
  refine ⟨fun x => weakDerivPipe Lz i u x + weakDerivPipe Lz i v x, hu.1.add hv.1, hwu.2.1.add hwv.2.1, fun φ hφ => ?_⟩
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hi1a : Integrable (fun x => φ x • weakDerivPipe Lz i u x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ.1.1.continuous Lz).smul hwu.2.1)
  have hi1b : Integrable (fun x => φ x • weakDerivPipe Lz i v x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ.1.1.continuous Lz).smul hwv.2.1)
  have hi2a : Integrable (fun x => partial3 i φ x • u x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz).smul hu.1)
  have hi2b : Integrable (fun x => partial3 i φ x • v x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz).smul hv.1)
  simp_rw [smul_add]
  change (∫ x, (partial3 i φ x • u x + partial3 i φ x • v x) ∂pipeMeasure Lz) =
    -(∫ x, (φ x • weakDerivPipe Lz i u x + φ x • weakDerivPipe Lz i v x) ∂pipeMeasure Lz)
  rw [integral_add hi2a hi2b, integral_add hi1a hi1b]
  change (∫ x in PipeFund Lz, partial3 i φ x • u x) + (∫ x in PipeFund Lz, partial3 i φ x • v x) =
    -((∫ x in PipeFund Lz, φ x • weakDerivPipe Lz i u x) + (∫ x in PipeFund Lz, φ x • weakDerivPipe Lz i v x))
  rw [hwu.2.2 φ hφ, hwv.2.2 φ hφ]; abel

private lemma inH1Pipe_sub {Lz : ℝ} {u v : Space3 → Space3} (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) :
    InH1Pipe Lz (fun x => u x - v x) := by
  refine ⟨hu.1.sub hv.1, fun i => ?_⟩
  have hwu := real_weak hu i; have hwv := real_weak hv i
  refine ⟨fun x => weakDerivPipe Lz i u x - weakDerivPipe Lz i v x, hu.1.sub hv.1, hwu.2.1.sub hwv.2.1, fun φ hφ => ?_⟩
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hi1a : Integrable (fun x => φ x • weakDerivPipe Lz i u x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ.1.1.continuous Lz).smul hwu.2.1)
  have hi1b : Integrable (fun x => φ x • weakDerivPipe Lz i v x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ.1.1.continuous Lz).smul hwv.2.1)
  have hi2a : Integrable (fun x => partial3 i φ x • u x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz).smul hu.1)
  have hi2b : Integrable (fun x => partial3 i φ x • v x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz).smul hv.1)
  simp_rw [smul_sub]
  change (∫ x, (partial3 i φ x • u x - partial3 i φ x • v x) ∂pipeMeasure Lz) =
    -(∫ x, (φ x • weakDerivPipe Lz i u x - φ x • weakDerivPipe Lz i v x) ∂pipeMeasure Lz)
  rw [integral_sub hi2a hi2b, integral_sub hi1a hi1b]
  change (∫ x in PipeFund Lz, partial3 i φ x • u x) - (∫ x in PipeFund Lz, partial3 i φ x • v x) =
    -((∫ x in PipeFund Lz, φ x • weakDerivPipe Lz i u x) - (∫ x in PipeFund Lz, φ x • weakDerivPipe Lz i v x))
  rw [hwu.2.2 φ hφ, hwv.2.2 φ hφ]; abel

private lemma normH1Pipe_add_le {Lz : ℝ} (hL : 0 < Lz) {u v : Space3 → Space3}
    (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) :
    normH1Pipe Lz (fun x => u x + v x) ≤ normH1Pipe Lz u + normH1Pipe Lz v := by
  have hL2 : normL2Pipe Lz (fun x => u x + v x) ≤ normL2Pipe Lz u + normL2Pipe Lz v := by
    have h1 := norm_add_le (hu.1.toLp u) (hv.1.toLp v)
    have heq : ‖hu.1.toLp u + hv.1.toLp v‖ = normL2Pipe Lz (fun x => u x + v x) := by
      rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_add (hu.1.toLp u) (hv.1.toLp v), hu.1.coeFn_toLp, hv.1.coeFn_toLp] with x h1' h2' h3'
      rw [h1', Pi.add_apply, h2', h3']
    rw [heq, Lp.norm_toLp _ hu.1, Lp.norm_toLp _ hv.1] at h1; exact h1
  have hGi (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i (fun x => u x + v x)) ≤
      normL2Pipe Lz (weakDerivPipe Lz i u) + normL2Pipe Lz (weakDerivPipe Lz i v) := by
    have hwu := real_weak hu i; have hwv := real_weak hv i
    have hwuv : HasWeakDerivPipe Lz i (fun x => u x + v x) (fun x => weakDerivPipe Lz i u x + weakDerivPipe Lz i v x) := by
      refine ⟨hu.1.add hv.1, hwu.2.1.add hwv.2.1, fun φ hφ => ?_⟩
      have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
      have hi1a : Integrable (fun x => φ x • weakDerivPipe Lz i u x) (pipeMeasure Lz) :=
        memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ.1.1.continuous Lz).smul hwu.2.1)
      have hi1b : Integrable (fun x => φ x • weakDerivPipe Lz i v x) (pipeMeasure Lz) :=
        memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ.1.1.continuous Lz).smul hwv.2.1)
      have hi2a : Integrable (fun x => partial3 i φ x • u x) (pipeMeasure Lz) :=
        memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz).smul hu.1)
      have hi2b : Integrable (fun x => partial3 i φ x • v x) (pipeMeasure Lz) :=
        memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz).smul hv.1)
      simp_rw [smul_add]
      change (∫ x, (partial3 i φ x • u x + partial3 i φ x • v x) ∂pipeMeasure Lz) =
        -(∫ x, (φ x • weakDerivPipe Lz i u x + φ x • weakDerivPipe Lz i v x) ∂pipeMeasure Lz)
      rw [integral_add hi2a hi2b, integral_add hi1a hi1b]
      change (∫ x in PipeFund Lz, partial3 i φ x • u x) + (∫ x in PipeFund Lz, partial3 i φ x • v x) =
        -((∫ x in PipeFund Lz, φ x • weakDerivPipe Lz i u x) + (∫ x in PipeFund Lz, φ x • weakDerivPipe Lz i v x))
      rw [hwu.2.2 φ hφ, hwv.2.2 φ hφ]; abel
    rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL hwuv)]
    have h1 := norm_add_le (hwu.2.1.toLp _) (hwv.2.1.toLp _)
    have heq : ‖hwu.2.1.toLp _ + hwv.2.1.toLp _‖ = normL2Pipe Lz (fun x => weakDerivPipe Lz i u x + weakDerivPipe Lz i v x) := by
      rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_add (hwu.2.1.toLp _) (hwv.2.1.toLp _), hwu.2.1.coeFn_toLp, hwv.2.1.coeFn_toLp] with x h1' h2' h3'
      rw [h1', Pi.add_apply, h2', h3']
    rw [heq, Lp.norm_toLp _ hwu.2.1, Lp.norm_toLp _ hwv.2.1] at h1; exact h1
  apply le_of_sq_le_sq _ (add_nonneg (normH1Pipe_nonneg _ _) (normH1Pipe_nonneg _ _))
  have hsq (f : Space3 → Space3) : normH1Pipe Lz f ^ 2 = normL2Pipe Lz f ^ 2 +
      (normL2Pipe Lz (weakDerivPipe Lz 0 f) ^ 2 + normL2Pipe Lz (weakDerivPipe Lz 1 f) ^ 2 + normL2Pipe Lz (weakDerivPipe Lz 2 f) ^ 2) := by
    unfold normH1Pipe normGradL2Pipe
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_three]
  rw [add_sq, hsq (fun x => u x + v x), hsq u, hsq v]
  set a0 := normL2Pipe Lz u; set a1 := normL2Pipe Lz (weakDerivPipe Lz 0 u)
  set a2 := normL2Pipe Lz (weakDerivPipe Lz 1 u); set a3 := normL2Pipe Lz (weakDerivPipe Lz 2 u)
  set b0 := normL2Pipe Lz v; set b1 := normL2Pipe Lz (weakDerivPipe Lz 0 v)
  set b2 := normL2Pipe Lz (weakDerivPipe Lz 1 v); set b3 := normL2Pipe Lz (weakDerivPipe Lz 2 v)
  have hcs : a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 ≤ normH1Pipe Lz u * normH1Pipe Lz v := by
    apply le_of_sq_le_sq _ (mul_nonneg (normH1Pipe_nonneg _ _) (normH1Pipe_nonneg _ _))
    rw [mul_pow, hsq u, hsq v]
    nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0), sq_nonneg (a0 * b3 - a3 * b0),
      sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]
  have hp0 : normL2Pipe Lz (fun x => u x + v x) ^ 2 ≤ (a0 + b0) ^ 2 :=
    pow_le_pow_left₀ (show 0 ≤ normL2Pipe Lz (fun x => u x + v x) from ENNReal.toReal_nonneg) hL2 2
  have hp1 : normL2Pipe Lz (weakDerivPipe Lz 0 (fun x => u x + v x)) ^ 2 ≤ (a1 + b1) ^ 2 :=
    pow_le_pow_left₀ (show 0 ≤ normL2Pipe Lz (weakDerivPipe Lz 0 (fun x => u x + v x)) from ENNReal.toReal_nonneg) (hGi 0) 2
  have hp2 : normL2Pipe Lz (weakDerivPipe Lz 1 (fun x => u x + v x)) ^ 2 ≤ (a2 + b2) ^ 2 :=
    pow_le_pow_left₀ (show 0 ≤ normL2Pipe Lz (weakDerivPipe Lz 1 (fun x => u x + v x)) from ENNReal.toReal_nonneg) (hGi 1) 2
  have hp3 : normL2Pipe Lz (weakDerivPipe Lz 2 (fun x => u x + v x)) ^ 2 ≤ (a3 + b3) ^ 2 :=
    pow_le_pow_left₀ (show 0 ≤ normL2Pipe Lz (weakDerivPipe Lz 2 (fun x => u x + v x)) from ENNReal.toReal_nonneg) (hGi 2) 2
  nlinarith

private lemma normH1Pipe_sub_le {Lz : ℝ} (hL : 0 < Lz) {u v : Space3 → Space3}
    (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) :
    normH1Pipe Lz u ≤ normH1Pipe Lz v + normH1Pipe Lz (fun x => u x - v x) := by
  have heq : u = fun x => v x + (u x - v x) := funext fun x => by abel
  conv_lhs => rw [heq]
  exact normH1Pipe_add_le hL hv (inH1Pipe_sub hu hv)

/-- Continuity of `t ↦ normH1Disk (zeroModeHoriz Lz (u t))` and `t ↦ normH1Disk (zeroModeAxial Lz (u t))` on `[0, Tmax)`. -/
lemma zeroMode_H1_continuousOn {Lz ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContinuousOn (fun t => normH1Disk (zeroModeHoriz Lz (u t))) (Ico 0 Tmax) ∧
    ContinuousOn (fun t => normH1Disk (zeroModeAxial Lz (u t))) (Ico 0 Tmax) := by
  -- Reverse triangle inequality for `normH1Disk` via 4-line Cauchy-Schwarz!
  have hrev_disk {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
      {f g : Space2 → F} (hf : InH1Disk f) (hg : InH1Disk g) :
      |normH1Disk f - normH1Disk g| ≤ normH1Disk (fun y => f y - g y) := by
    have htri (a b : Space2 → F) (ha : InH1Disk a) (hb : InH1Disk b) :
        normH1Disk a ≤ normH1Disk b + normH1Disk (fun y => a y - b y) := by
      have hab_m : MemLp (fun y => a y - b y) 2 diskMeasure := ha.1.sub hb.1
      have hL2 : normL2Disk a ≤ normL2Disk b + normL2Disk (fun y => a y - b y) := by
        have h1 := norm_add_le (hb.1.toLp b) (hab_m.toLp (fun y => a y - b y))
        have heq : ‖hb.1.toLp b + hab_m.toLp (fun y => a y - b y)‖ = normL2Disk a := by
          rw [Lp.norm_def]; unfold normL2Disk normLpDisk; congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_add (hb.1.toLp b) (hab_m.toLp (fun y => a y - b y)),
            hb.1.coeFn_toLp, hab_m.coeFn_toLp] with y h1' h2' h3'
          rw [h1', Pi.add_apply, h2', h3', add_sub_cancel]
        rw [heq, Lp.norm_toLp _ hb.1, Lp.norm_toLp _ hab_m] at h1; exact h1
      have hGi (i : Fin 2) : normL2Disk (weakDerivDisk i a) ≤
          normL2Disk (weakDerivDisk i b) + normL2Disk (weakDerivDisk i (fun y => a y - b y)) := by
        have hwa : HasWeakDerivDisk i a (weakDerivDisk i a) := by
          have hex := ha.2 i
          change HasWeakDerivDisk i a (if h : ∃ g, HasWeakDerivDisk i a g then Classical.choose h else 0)
          rw [dite_eq_left hex]; exact Classical.choose_spec hex
        have hwb : HasWeakDerivDisk i b (weakDerivDisk i b) := by
          have hex := hb.2 i
          change HasWeakDerivDisk i b (if h : ∃ g, HasWeakDerivDisk i b g then Classical.choose h else 0)
          rw [dite_eq_left hex]; exact Classical.choose_spec hex
        have hwab_m : MemLp (fun y => weakDerivDisk i a y - weakDerivDisk i b y) 2 diskMeasure := hwa.2.1.sub hwb.2.1
        have hwab : HasWeakDerivDisk i (fun y => a y - b y) (fun y => weakDerivDisk i a y - weakDerivDisk i b y) := by
          refine ⟨hab_m, hwab_m, fun φ hφ => ?_⟩
          have : IsFiniteMeasure diskMeasure := disk_finite
          have hφ_p : Continuous (partial2 i φ) := ((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
          have hi1a : Integrable (fun x => φ x • weakDerivDisk i a x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ.1.continuous.continuousOn).smul hwa.2.1)
          have hi1b : Integrable (fun x => φ x • weakDerivDisk i b x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ.1.continuous.continuousOn).smul hwb.2.1)
          have hi2a : Integrable (fun x => partial2 i φ x • a x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ_p.continuousOn).smul ha.1)
          have hi2b : Integrable (fun x => partial2 i φ x • b x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ_p.continuousOn).smul hb.1)
          simp_rw [smul_sub]
          change (∫ x, (partial2 i φ x • a x - partial2 i φ x • b x) ∂diskMeasure) =
            -(∫ x, (φ x • weakDerivDisk i a x - φ x • weakDerivDisk i b x) ∂diskMeasure)
          rw [integral_sub hi2a hi2b, integral_sub hi1a hi1b]
          change (∫ x in Disk, partial2 i φ x • a x) - (∫ x in Disk, partial2 i φ x • b x) =
            -((∫ x in Disk, φ x • weakDerivDisk i a x) - (∫ x in Disk, φ x • weakDerivDisk i b x))
          rw [hwa.2.2 φ hφ, hwb.2.2 φ hφ]; abel
        have hae : weakDerivDisk i (fun y => a y - b y) =ᵐ[diskMeasure] fun y => weakDerivDisk i a y - weakDerivDisk i b y := by
          have hex : ∃ g, HasWeakDerivDisk i (fun y => a y - b y) g := ⟨_, hwab⟩
          have hspec : HasWeakDerivDisk i (fun y => a y - b y) (weakDerivDisk i (fun y => a y - b y)) := by
            change HasWeakDerivDisk i (fun y => a y - b y)
              (if h : ∃ g, HasWeakDerivDisk i (fun y => a y - b y) g then Classical.choose h else 0)
            rw [dite_eq_left hex]; exact Classical.choose_spec hex
          exact disk_weak_unique hspec hwab
        rw [normL2Disk_congr_ae hae]
        have h1 := norm_add_le (hwb.2.1.toLp _) (hwab_m.toLp _)
        have heq : ‖hwb.2.1.toLp _ + hwab_m.toLp _‖ = normL2Disk (weakDerivDisk i a) := by
          rw [Lp.norm_def]; unfold normL2Disk normLpDisk; congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_add (hwb.2.1.toLp _) (hwab_m.toLp _),
            hwb.2.1.coeFn_toLp, hwab_m.coeFn_toLp] with y h1' h2' h3'
          rw [h1', Pi.add_apply, h2', h3', add_sub_cancel]
        rw [heq, Lp.norm_toLp _ hwb.2.1, Lp.norm_toLp _ hwab_m] at h1; exact h1
      apply le_of_sq_le_sq _ (show 0 ≤ normH1Disk b + normH1Disk (fun y => a y - b y) from
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hsq (v : Space2 → F) : normH1Disk v ^ 2 = normL2Disk v ^ 2 +
          (normL2Disk (weakDerivDisk 0 v) ^ 2 + normL2Disk (weakDerivDisk 1 v) ^ 2) := by
        unfold normH1Disk normGradL2Disk
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
      rw [add_sq, hsq a, hsq b, hsq (fun y => a y - b y)]
      set b0 := normL2Disk b; set b1 := normL2Disk (weakDerivDisk 0 b); set b2 := normL2Disk (weakDerivDisk 1 b)
      set c0 := normL2Disk (fun y => a y - b y); set c1 := normL2Disk (weakDerivDisk 0 (fun y => a y - b y))
      set c2 := normL2Disk (weakDerivDisk 1 (fun y => a y - b y))
      have hcs : b0 * c0 + b1 * c1 + b2 * c2 ≤ normH1Disk b * normH1Disk (fun y => a y - b y) := by
        apply le_of_sq_le_sq _ (show 0 ≤ normH1Disk b * normH1Disk (fun y => a y - b y) from
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        rw [mul_pow, hsq b, hsq (fun y => a y - b y)]
        nlinarith [sq_nonneg (b0 * c1 - b1 * c0), sq_nonneg (b0 * c2 - b2 * c0), sq_nonneg (b1 * c2 - b2 * c1)]
      have hp0 : normL2Disk a ^ 2 ≤ (b0 + c0) ^ 2 :=
        pow_le_pow_left₀ (show 0 ≤ normL2Disk a from ENNReal.toReal_nonneg) hL2 2
      have hp1 : normL2Disk (weakDerivDisk 0 a) ^ 2 ≤ (b1 + c1) ^ 2 :=
        pow_le_pow_left₀ (show 0 ≤ normL2Disk (weakDerivDisk 0 a) from ENNReal.toReal_nonneg) (hGi 0) 2
      have hp2 : normL2Disk (weakDerivDisk 1 a) ^ 2 ≤ (b2 + c2) ^ 2 :=
        pow_le_pow_left₀ (show 0 ≤ normL2Disk (weakDerivDisk 1 a) from ENNReal.toReal_nonneg) (hGi 1) 2
      nlinarith
    have hL2_rev (p q : Space2 → F) (hp : MemLp p 2 diskMeasure) (hq : MemLp q 2 diskMeasure) :
        normL2Disk (fun y => p y - q y) = normL2Disk (fun y => q y - p y) := by
      have hm1 : MemLp (fun y => p y - q y) 2 diskMeasure := hp.sub hq
      have hm2 : MemLp (fun y => q y - p y) 2 diskMeasure := hq.sub hp
      apply le_antisymm <;> apply le_of_sq_le_sq _ (show 0 ≤ normL2Disk _ from ENNReal.toReal_nonneg) <;>
        rw [normL2Disk_sq_eq_integral hm1, normL2Disk_sq_eq_integral hm2]
      · exact (integral_congr_ae (ae_of_all _ fun y => by rw [norm_sub_rev])).le
      · exact (integral_congr_ae (ae_of_all _ fun y => by rw [norm_sub_rev])).le
    have hneg_eq : normH1Disk (fun y => g y - f y) = normH1Disk (fun y => f y - g y) := by
      have hL2 : normL2Disk (fun y => g y - f y) = normL2Disk (fun y => f y - g y) := hL2_rev g f hg.1 hf.1
      have hG (i : Fin 2) : normL2Disk (weakDerivDisk i (fun y => g y - f y)) = normL2Disk (weakDerivDisk i (fun y => f y - g y)) := by
        have hwf : HasWeakDerivDisk i f (weakDerivDisk i f) := by
          have hex := hf.2 i
          change HasWeakDerivDisk i f (if h : ∃ g, HasWeakDerivDisk i f g then Classical.choose h else 0)
          rw [dite_eq_left hex]; exact Classical.choose_spec hex
        have hwg : HasWeakDerivDisk i g (weakDerivDisk i g) := by
          have hex := hg.2 i
          change HasWeakDerivDisk i g (if h : ∃ g', HasWeakDerivDisk i g g' then Classical.choose h else 0)
          rw [dite_eq_left hex]; exact Classical.choose_spec hex
        have hw1 : HasWeakDerivDisk i (fun y => f y - g y) (fun y => weakDerivDisk i f y - weakDerivDisk i g y) := by
          refine ⟨hf.1.sub hg.1, hwf.2.1.sub hwg.2.1, fun φ hφ => ?_⟩
          have : IsFiniteMeasure diskMeasure := disk_finite
          have hφ_p : Continuous (partial2 i φ) := ((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
          have hi1a : Integrable (fun x => φ x • weakDerivDisk i f x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ.1.continuous.continuousOn).smul hwf.2.1)
          have hi1b : Integrable (fun x => φ x • weakDerivDisk i g x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ.1.continuous.continuousOn).smul hwg.2.1)
          have hi2a : Integrable (fun x => partial2 i φ x • f x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ_p.continuousOn).smul hf.1)
          have hi2b : Integrable (fun x => partial2 i φ x • g x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ_p.continuousOn).smul hg.1)
          simp_rw [smul_sub]
          change (∫ x, (partial2 i φ x • f x - partial2 i φ x • g x) ∂diskMeasure) =
            -(∫ x, (φ x • weakDerivDisk i f x - φ x • weakDerivDisk i g x) ∂diskMeasure)
          rw [integral_sub hi2a hi2b, integral_sub hi1a hi1b]
          change (∫ x in Disk, partial2 i φ x • f x) - (∫ x in Disk, partial2 i φ x • g x) =
            -((∫ x in Disk, φ x • weakDerivDisk i f x) - (∫ x in Disk, φ x • weakDerivDisk i g x))
          rw [hwf.2.2 φ hφ, hwg.2.2 φ hφ]; abel
        have hw2 : HasWeakDerivDisk i (fun y => g y - f y) (fun y => weakDerivDisk i g y - weakDerivDisk i f y) := by
          refine ⟨hg.1.sub hf.1, hwg.2.1.sub hwf.2.1, fun φ hφ => ?_⟩
          have : IsFiniteMeasure diskMeasure := disk_finite
          have hφ_p : Continuous (partial2 i φ) := ((hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
          have hi1a : Integrable (fun x => φ x • weakDerivDisk i g x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ.1.continuous.continuousOn).smul hwg.2.1)
          have hi1b : Integrable (fun x => φ x • weakDerivDisk i f x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ.1.continuous.continuousOn).smul hwf.2.1)
          have hi2a : Integrable (fun x => partial2 i φ x • g x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ_p.continuousOn).smul hg.1)
          have hi2b : Integrable (fun x => partial2 i φ x • f x) diskMeasure :=
            memLp_one_iff_integrable.mp ((disk_memLp_two hφ_p.continuousOn).smul hf.1)
          simp_rw [smul_sub]
          change (∫ x, (partial2 i φ x • g x - partial2 i φ x • f x) ∂diskMeasure) =
            -(∫ x, (φ x • weakDerivDisk i g x - φ x • weakDerivDisk i f x) ∂diskMeasure)
          rw [integral_sub hi2a hi2b, integral_sub hi1a hi1b]
          change (∫ x in Disk, partial2 i φ x • g x) - (∫ x in Disk, partial2 i φ x • f x) =
            -((∫ x in Disk, φ x • weakDerivDisk i g x) - (∫ x in Disk, φ x • weakDerivDisk i f x))
          rw [hwg.2.2 φ hφ, hwf.2.2 φ hφ]; abel
        have hae1 : weakDerivDisk i (fun y => f y - g y) =ᵐ[diskMeasure] fun y => weakDerivDisk i f y - weakDerivDisk i g y := by
          have hex : ∃ d, HasWeakDerivDisk i (fun y => f y - g y) d := ⟨_, hw1⟩
          have hspec : HasWeakDerivDisk i (fun y => f y - g y) (weakDerivDisk i (fun y => f y - g y)) := by
            change HasWeakDerivDisk i (fun y => f y - g y) (if h : ∃ d, HasWeakDerivDisk i (fun y => f y - g y) d then Classical.choose h else 0)
            rw [dite_eq_left hex]; exact Classical.choose_spec hex
          exact disk_weak_unique hspec hw1
        have hae2 : weakDerivDisk i (fun y => g y - f y) =ᵐ[diskMeasure] fun y => weakDerivDisk i g y - weakDerivDisk i f y := by
          have hex : ∃ d, HasWeakDerivDisk i (fun y => g y - f y) d := ⟨_, hw2⟩
          have hspec : HasWeakDerivDisk i (fun y => g y - f y) (weakDerivDisk i (fun y => g y - f y)) := by
            change HasWeakDerivDisk i (fun y => g y - f y) (if h : ∃ d, HasWeakDerivDisk i (fun y => g y - f y) d then Classical.choose h else 0)
            rw [dite_eq_left hex]; exact Classical.choose_spec hex
          exact disk_weak_unique hspec hw2
        rw [normL2Disk_congr_ae hae1, normL2Disk_congr_ae hae2]
        exact hL2_rev (weakDerivDisk i g) (weakDerivDisk i f) hwg.2.1 hwf.2.1
      unfold normH1Disk normGradL2Disk; rw [hL2, Fin.sum_univ_two, Fin.sum_univ_two, hG 0, hG 1]
    exact abs_sub_le_iff.mpr ⟨by linarith [htri f g hf hg], by linarith [htri g f hg hf, hneg_eq]⟩
  have hsub_u (t s : ℝ) (ht : t ∈ Ico 0 Tmax) (hs' : s ∈ Ico 0 Tmax) :
      InH1Pipe Lz (fun x => u t x - u s x) :=
    inH1Pipe_sub (hs.2.1 t ht.1 ht.2).1.1 (hs.2.1 s hs'.1 hs'.2).1.1
  have hzm_sub_H (t s : ℝ) (ht : t ∈ Ico 0 Tmax) (hs' : s ∈ Ico 0 Tmax) :
      (fun y => zeroModeHoriz Lz (u t) y - zeroModeHoriz Lz (u s) y) =ᵐ[diskMeasure]
        zeroModeHoriz Lz (fun x => u t x - u s x) := by
    have hmp := pipe_preserving Lz
    let eD : Horizontal ≃ᵐ Space2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
    have hmpD : MeasurePreserving eD (volume.restrict splitDisk) diskMeasure := by
      have h1 : MeasurePreserving eD volume volume := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _
      have hpre : eD ⁻¹' Disk = splitDisk := by ext xh; rfl
      rw [← hpre]; exact h1.restrict_preimage_emb eD.measurableEmbedding Disk
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hit := (hmp.integrable_comp ((hs.2.1 t ht.1 ht.2).1.1.1.integrable one_le_two).aestronglyMeasurable).mpr
      ((hs.2.1 t ht.1 ht.2).1.1.1.integrable one_le_two)
    have his := (hmp.integrable_comp ((hs.2.1 s hs'.1 hs'.2).1.1.1.integrable one_le_two).aestronglyMeasurable).mpr
      ((hs.2.1 s hs'.1 hs'.2).1.1.1.integrable one_le_two)
    have hae_h : ∀ᵐ xh ∂volume.restrict splitDisk,
        IntegrableOn (fun z => u t (mkSpace3 (xh 0) (xh 1) z)) (Ioo 0 Lz) ∧
        IntegrableOn (fun z => u s (mkSpace3 (xh 0) (xh 1) z)) (Ioo 0 Lz) := by
      filter_upwards [hit.prod_right_ae, his.prod_right_ae] with xh h1 h2
      exact ⟨h1.congr (ae_of_all _ fun z => by simp [Function.comp_apply, assemble_point, mkSpace3]),
             h2.congr (ae_of_all _ fun z => by simp [Function.comp_apply, assemble_point, mkSpace3])⟩
    have hae_y : ∀ᵐ y ∂diskMeasure,
        IntegrableOn (fun z => u t (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz) ∧
        IntegrableOn (fun z => u s (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz) := by
      have h1 := hmpD.symm.quasiMeasurePreserving.ae hae_h
      filter_upwards [h1] with y hy
      exact hy
    filter_upwards [hae_y] with y ⟨h1, h2⟩
    ext c; fin_cases c
    · change (Lz⁻¹ • ∫ z in Ioo 0 Lz, u t (mkSpace3 (y 0) (y 1) z)) 0 - (Lz⁻¹ • ∫ z in Ioo 0 Lz, u s (mkSpace3 (y 0) (y 1) z)) 0 =
        (Lz⁻¹ • ∫ z in Ioo 0 Lz, (u t (mkSpace3 (y 0) (y 1) z) - u s (mkSpace3 (y 0) (y 1) z))) 0
      rw [integral_sub h1 h2, smul_sub]; rfl
    · change (Lz⁻¹ • ∫ z in Ioo 0 Lz, u t (mkSpace3 (y 0) (y 1) z)) 1 - (Lz⁻¹ • ∫ z in Ioo 0 Lz, u s (mkSpace3 (y 0) (y 1) z)) 1 =
        (Lz⁻¹ • ∫ z in Ioo 0 Lz, (u t (mkSpace3 (y 0) (y 1) z) - u s (mkSpace3 (y 0) (y 1) z))) 1
      rw [integral_sub h1 h2, smul_sub]; rfl
  have hzm_sub_Z (t s : ℝ) (ht : t ∈ Ico 0 Tmax) (hs' : s ∈ Ico 0 Tmax) :
      (fun y => zeroModeAxial Lz (u t) y - zeroModeAxial Lz (u s) y) =ᵐ[diskMeasure]
        zeroModeAxial Lz (fun x => u t x - u s x) := by
    have hmp := pipe_preserving Lz
    let eD : Horizontal ≃ᵐ Space2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
    have hmpD : MeasurePreserving eD (volume.restrict splitDisk) diskMeasure := by
      have h1 : MeasurePreserving eD volume volume := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _
      have hpre : eD ⁻¹' Disk = splitDisk := by ext xh; rfl
      rw [← hpre]; exact h1.restrict_preimage_emb eD.measurableEmbedding Disk
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hit := (hmp.integrable_comp ((hs.2.1 t ht.1 ht.2).1.1.1.integrable one_le_two).aestronglyMeasurable).mpr
      ((hs.2.1 t ht.1 ht.2).1.1.1.integrable one_le_two)
    have his := (hmp.integrable_comp ((hs.2.1 s hs'.1 hs'.2).1.1.1.integrable one_le_two).aestronglyMeasurable).mpr
      ((hs.2.1 s hs'.1 hs'.2).1.1.1.integrable one_le_two)
    have hae_h : ∀ᵐ xh ∂volume.restrict splitDisk,
        IntegrableOn (fun z => u t (mkSpace3 (xh 0) (xh 1) z)) (Ioo 0 Lz) ∧
        IntegrableOn (fun z => u s (mkSpace3 (xh 0) (xh 1) z)) (Ioo 0 Lz) := by
      filter_upwards [hit.prod_right_ae, his.prod_right_ae] with xh h1 h2
      exact ⟨h1.congr (ae_of_all _ fun z => by simp [Function.comp_apply, assemble_point, mkSpace3]),
             h2.congr (ae_of_all _ fun z => by simp [Function.comp_apply, assemble_point, mkSpace3])⟩
    have hae_y : ∀ᵐ y ∂diskMeasure,
        IntegrableOn (fun z => u t (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz) ∧
        IntegrableOn (fun z => u s (mkSpace3 (y 0) (y 1) z)) (Ioo 0 Lz) :=
      hmpD.symm.quasiMeasurePreserving.ae hae_h
    filter_upwards [hae_y] with y ⟨h1, h2⟩
    change (Lz⁻¹ • ∫ z in Ioo 0 Lz, u t (mkSpace3 (y 0) (y 1) z)) 2 - (Lz⁻¹ • ∫ z in Ioo 0 Lz, u s (mkSpace3 (y 0) (y 1) z)) 2 =
      (Lz⁻¹ • ∫ z in Ioo 0 Lz, (u t (mkSpace3 (y 0) (y 1) z) - u s (mkSpace3 (y 0) (y 1) z))) 2
    rw [integral_sub h1 h2, smul_sub]; rfl
  have hnorm_ae_H1 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
      {f g : Space2 → F} (hf : InH1Disk f) (hg : InH1Disk g) (hae : f =ᵐ[diskMeasure] g) :
      normH1Disk f = normH1Disk g := by
    have hL2 : normL2Disk f = normL2Disk g := normL2Disk_congr_ae hae
    have hG (i : Fin 2) : normL2Disk (weakDerivDisk i f) = normL2Disk (weakDerivDisk i g) := by
      have hwf : HasWeakDerivDisk i f (weakDerivDisk i f) := by
        have hex := hf.2 i
        change HasWeakDerivDisk i f (if h : ∃ d, HasWeakDerivDisk i f d then Classical.choose h else 0)
        rw [dite_eq_left hex]; exact Classical.choose_spec hex
      have hwg : HasWeakDerivDisk i g (weakDerivDisk i g) := by
        have hex := hg.2 i
        change HasWeakDerivDisk i g (if h : ∃ d, HasWeakDerivDisk i g d then Classical.choose h else 0)
        rw [dite_eq_left hex]; exact Classical.choose_spec hex
      have hwf' : HasWeakDerivDisk i g (weakDerivDisk i f) :=
        ⟨hg.1, hwf.2.1, fun φ hφ =>
          (integral_congr_ae (hae.symm.mono fun y hy => by rw [hy])).trans (hwf.2.2 φ hφ)⟩
      exact normL2Disk_congr_ae (disk_weak_unique hwf' hwg)
    unfold normH1Disk normGradL2Disk; rw [hL2, Fin.sum_univ_two, Fin.sum_univ_two, hG 0, hG 1]
  have hsub_H1_H (t s : ℝ) (ht : t ∈ Ico 0 Tmax) (hs' : s ∈ Ico 0 Tmax) :
      |normH1Disk (zeroModeHoriz Lz (u t)) - normH1Disk (zeroModeHoriz Lz (u s))| ≤
        Lz ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz (fun x => u t x - u s x) := by
    have hid_t := zeroMode_H1_identities hL (hs.2.1 t ht.1 ht.2).1.1
    have hid_s := zeroMode_H1_identities hL (hs.2.1 s hs'.1 hs'.2).1.1
    have hid_sub := zeroMode_H1_identities hL (hsub_u t s ht hs')
    have h1 := hrev_disk hid_t.1 hid_s.1
    have hsub_d : InH1Disk (fun y => zeroModeHoriz Lz (u t) y - zeroModeHoriz Lz (u s) y) := by
      refine ⟨hid_sub.1.1.ae_eq (hzm_sub_H t s ht hs').symm, fun i => ?_⟩
      obtain ⟨d, hd⟩ := hid_sub.1.2 i
      exact ⟨d, hid_sub.1.1.ae_eq (hzm_sub_H t s ht hs').symm, hd.2.1, fun φ hφ =>
        (integral_congr_ae ((hzm_sub_H t s ht hs').mono fun y hy => congrArg (partial2 i φ y • ·) hy)).trans (hd.2.2 φ hφ)⟩
    rw [hnorm_ae_H1 hsub_d hid_sub.1 (hzm_sub_H t s ht hs')] at h1
    exact h1.trans hid_sub.2.2.2.2.1
  have hsub_H1_Z (t s : ℝ) (ht : t ∈ Ico 0 Tmax) (hs' : s ∈ Ico 0 Tmax) :
      |normH1Disk (zeroModeAxial Lz (u t)) - normH1Disk (zeroModeAxial Lz (u s))| ≤
        Lz ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz (fun x => u t x - u s x) := by
    have hid_t := zeroMode_H1_identities hL (hs.2.1 t ht.1 ht.2).1.1
    have hid_s := zeroMode_H1_identities hL (hs.2.1 s hs'.1 hs'.2).1.1
    have hid_sub := zeroMode_H1_identities hL (hsub_u t s ht hs')
    have h1 := hrev_disk hid_t.2.1 hid_s.2.1
    have hsub_d : InH1Disk (fun y => zeroModeAxial Lz (u t) y - zeroModeAxial Lz (u s) y) := by
      refine ⟨hid_sub.2.1.1.ae_eq (hzm_sub_Z t s ht hs').symm, fun i => ?_⟩
      obtain ⟨d, hd⟩ := hid_sub.2.1.2 i
      exact ⟨d, hid_sub.2.1.1.ae_eq (hzm_sub_Z t s ht hs').symm, hd.2.1, fun φ hφ =>
        (integral_congr_ae ((hzm_sub_Z t s ht hs').mono fun y hy => congrArg (partial2 i φ y • ·) hy)).trans (hd.2.2 φ hφ)⟩
    rw [hnorm_ae_H1 hsub_d hid_sub.2.1 (hzm_sub_Z t s ht hs')] at h1
    exact h1.trans hid_sub.2.2.2.2.2
  constructor
  · intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hc_pos : 0 < Lz ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL _
    obtain ⟨δ, hδ, hclose⟩ := hs.2.2.2.1 t ht.1 ht.2 (ε / Lz ^ (-(1 / 2 : ℝ))) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun s hs' hdist => ?_⟩
    rw [Real.dist_eq]
    have h1 := hsub_H1_H s t hs' ht
    have h2 : normH1Pipe Lz (fun x => u s x - u t x) < ε / Lz ^ (-(1 / 2 : ℝ)) :=
      hclose s hs'.1 hs'.2 (by rwa [← Real.dist_eq])
    exact h1.trans_lt ((mul_lt_mul_of_pos_left h2 hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne'))
  · intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hc_pos : 0 < Lz ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL _
    obtain ⟨δ, hδ, hclose⟩ := hs.2.2.2.1 t ht.1 ht.2 (ε / Lz ^ (-(1 / 2 : ℝ))) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun s hs' hdist => ?_⟩
    rw [Real.dist_eq]
    have h1 := hsub_H1_Z s t hs' ht
    have h2 : normH1Pipe Lz (fun x => u s x - u t x) < ε / Lz ^ (-(1 / 2 : ℝ)) :=
      hclose s hs'.1 hs'.2 (by rwa [← Real.dist_eq])
    exact h1.trans_lt ((mul_lt_mul_of_pos_left h2 hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne'))

/-! ## 3. Continuity of `lowForcingNorm` (`h_L2L2`) and Construction of `ProductSlices` + `LowSpatial` -/

/-- The `L²_t L²_x` forcing norm `h_L2L2 T` for Theorem 1.3. -/
def lowForcingNorm (Lz μ : ℝ) (u : ℝ → Space3 → Space3) (T : ℝ) : ℝ :=
  timeL2 T (fun s => normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ s (u s))))

lemma lowForcingNorm_zero (Lz μ : ℝ) (u : ℝ → Space3 → Space3) :
    lowForcingNorm Lz μ u 0 = 0 := by
  unfold lowForcingNorm timeL2 timeLp
  simp

lemma lowForcingNorm_nonneg (Lz μ : ℝ) (u : ℝ → Space3 → Space3) (T : ℝ) :
    0 ≤ lowForcingNorm Lz μ u T := ENNReal.toReal_nonneg

private lemma low_spatial_partial {Tmax : ℝ} (f : ℝ × Space3 → Space3) (hf : ContDiffOn ℝ ∞ f (Ioo 0 Tmax ×ˢ closedPipe)) (i : Fin 3)
    {s : ℝ} (hs_m : s ∈ Ioo 0 Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
    fderivWithin ℝ f (Ioo 0 Tmax ×ˢ closedPipe) (s, x) (0, basis3 i) = partial3 i (fun y => f (s, y)) x := by
  have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
  have hfw := fderivWithin_of_mem_nhds (𝕜 := ℝ) (s := Ioo 0 Tmax ×ˢ closedPipe) (f := f) (x := (s, x))
    (Filter.mem_of_superset (hopen.mem_nhds ⟨hs_m, hx⟩) (Set.prod_mono Subset.rfl open_sub_closed))
  rw [hfw]
  have hfd := ((hf.mono (Set.prod_mono Subset.rfl open_sub_closed)).contDiffAt (x := (s, x)) (hopen.mem_nhds ⟨hs_m, hx⟩)).differentiableAt (by simp)
  have hcomp := hfd.hasFDerivAt.comp x (hasFDerivAt_const s x |>.prodMk (hasFDerivAt_id x))
  exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) hcomp.fderiv.symm

private lemma low_forcing_representative {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ∃ F : ℝ × Space3 → Space3, ContinuousOn F (Ioo 0 Tmax ×ˢ closedPipe) ∧
      ∀ s ∈ Ioo 0 Tmax,
        nonZeroAxialR Lz (weightedConvection μ s (u s)) =ᵐ[pipeMeasure Lz] fun x => F (s, x) := by
  have hu_j : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) := hs.2.2.2.2.2.2.1.1
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) := isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
  let advUU : ℝ × Space3 → Space3 := fun q => Real.exp (μ * q.1) •
    ∑ i : Fin 3, u q.1 q.2 i • fderivWithin ℝ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) q (0, basis3 i)
  have hadvUU_j : ContDiffOn ℝ ∞ advUU (Ioo 0 Tmax ×ˢ closedPipe) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn).smul
      (ContDiffOn.sum fun i _ =>
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_j).smul
          ((hu_j.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const))
  let nzUU : ℝ × Space3 → Space3 := fun q => advUU q - axialMeanR Lz (fun y => advUU (q.1, y)) q.2
  have hnzUU_c : ContinuousOn nzUU (Ioo 0 Tmax ×ˢ closedPipe) :=
    (hadvUU_j.sub (mean_closed_smooth hL.le (u := fun t x => advUU (t, x)) hadvUU_j)).continuousOn
  refine ⟨nzUU, hnzUU_c, fun s hs_m => ?_⟩
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  have hpt (y : Space3) (hy : y ∈ PipeOpen) : weightedConvection μ s (u s) y = advUU (s, y) := by
    unfold weightedConvection advect3R advUU
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [low_spatial_partial _ hu_j i hs_m hy]
  unfold nonZeroAxialR nzUU
  rw [hpt x hx.1]; congr 1
  unfold axialMeanR; congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun z _ => hpt _ hx.1

/-- Joint smoothness of `nonZeroAxialR Lz (weightedConvection μ s (u s))` and the three interactions on `(0, Tmax) × closedPipe`. -/
lemma low_forcing_continuousOn_time {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    let w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
    let m : ℝ → Space3 → Space3 := fun s => axialMeanR Lz (u s)
    ContinuousOn (fun s => normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ s (u s)))) (Ioo 0 Tmax) ∧
    ContinuousOn (fun s => normL2Pipe Lz (Real.exp (-(μ * s)) • advect3R (w s) (w s))) (Ioo 0 Tmax) ∧
    ContinuousOn (fun s => normL2Pipe Lz (advect3R (m s) (w s))) (Ioo 0 Tmax) ∧
    ContinuousOn (fun s => normL2Pipe Lz (advect3R (w s) (m s))) (Ioo 0 Tmax) ∧
    ContinuousOn (fun s => normLinfPipe Lz (w s)) (Ioo 0 Tmax) ∧
    ContinuousOn (fun s => normLpPipe Lz 3 (derivativeField (w s))) (Ioo 0 Tmax) := by
  intro w m
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hu_j : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) := hs.2.2.2.2.2.2.1.1
  have hm_j : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => m p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) :=
    mean_closed_smooth hL.le hu_j
  have hw_j : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) :=
    fluctuation_closed_smooth hL.le μ hu_j
  have htu : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) := isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
  -- Helper: spatial `fderivWithin` of a jointly smooth function on `(0, Tmax) × closedPipe`
  have hpart_j (f : ℝ × Space3 → Space3) (hf : ContDiffOn ℝ ∞ f (Ioo 0 Tmax ×ˢ closedPipe)) (i : Fin 3) :
      ContDiffOn ℝ ∞ (fun q => fderivWithin ℝ f (Ioo 0 Tmax ×ˢ closedPipe) q (0, basis3 i)) (Ioo 0 Tmax ×ˢ closedPipe) :=
    (hf.fderivWithin htu (m := ∞) (by simp)).clm_apply contDiffOn_const
  -- Helper: `ContinuousOn (fun s => ∫ x in PipeFund Lz, ‖F (s, x)‖ ^ p)` for `F` continuous on `(0, Tmax) × closedPipe`
  have hcont_pow {E : Type} [NormedAddCommGroup E] (p : ℕ)
      (F : ℝ × Space3 → E) (hF : ContinuousOn F (Ioo 0 Tmax ×ˢ closedPipe)) :
      ContinuousOn (fun s => ∫ x in PipeFund Lz, ‖F (s, x)‖ ^ p) (Ioo 0 Tmax) := by
    intro t0 ht0
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
    set ε := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hcb : Metric.closedBall t0 ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
      rw [Metric.mem_closedBall] at hs_m; exact hsub (show dist s t0 < δ by linarith [hδ, show ε = δ / 2 from rfl])
    have hK_comp : IsCompact (Metric.closedBall t0 ε ×ˢ compactPipe Lz) :=
      (isCompact_closedBall t0 ε).prod (compactPipe_isCompact Lz)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      ((hF.norm.pow p).mono (Set.prod_mono hcb fun _ hx => hx.1))
    have hca : ContinuousAt (fun s => ∫ x, ‖F (s, x)‖ ^ p ∂pipeMeasure Lz) t0 := by
      refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
        have hsm := hcb (Metric.ball_subset_closedBall hs_b)
        exact ((hF.norm.pow p).comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hsm, hx⟩).mono
          (fun _ hx => open_sub_closed hx.1) |>.aestronglyMeasurable (fund_measurable Lz)
      · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hs_b
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact (hM (s, x) ⟨Metric.ball_subset_closedBall hs_b, pipeFund_subset_compactPipe Lz hx⟩).trans (le_max_left M 0)
      · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        exact ((hF.norm.pow p).comp (continuousOn_id.prodMk continuousOn_const) fun s hs_m =>
          ⟨hs_m, open_sub_closed hx.1⟩).continuousAt (isOpen_Ioo.mem_nhds ht0)
    exact hca.continuousWithinAt
  have hadv_j (a b : ℝ × Space3 → Space3) (ha : ContDiffOn ℝ ∞ a (Ioo 0 Tmax ×ˢ closedPipe))
      (hb : ContDiffOn ℝ ∞ b (Ioo 0 Tmax ×ˢ closedPipe)) :
      ContDiffOn ℝ ∞ (fun q => ∑ i : Fin 3, a q i • fderivWithin ℝ b (Ioo 0 Tmax ×ˢ closedPipe) q (0, basis3 i))
        (Ioo 0 Tmax ×ˢ closedPipe) :=
    ContDiffOn.sum fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn ha).smul (hpart_j b hb i)
  have hL2_of_j (G : ℝ → Space3 → Space3) (F : ℝ × Space3 → Space3)
      (hF : ContinuousOn F (Ioo 0 Tmax ×ˢ closedPipe))
      (heq : ∀ s ∈ Ioo 0 Tmax, ∀ᵐ x ∂pipeMeasure Lz, G s x = F (s, x)) :
      ContinuousOn (fun s => normL2Pipe Lz (G s)) (Ioo 0 Tmax) := by
    have hsq : ContinuousOn (fun s => Real.sqrt (∫ x in PipeFund Lz, ‖F (s, x)‖ ^ 2)) (Ioo 0 Tmax) :=
      (hcont_pow 2 F hF).sqrt
    refine hsq.congr fun s hs_m => ?_
    have hFm : MemLp (fun x => F (s, x)) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ h => ⟨hs_m, h⟩).mono
          (fun _ h => open_sub_closed h.1) |>.aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable ((hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ h => ⟨hs_m, h⟩).norm.pow 2))
    dsimp only
    rw [normL2Pipe_congr_ae (heq s hs_m)]
    have hsq_eq : normL2Pipe Lz (fun x => F (s, x)) ^ 2 = ∫ x in PipeFund Lz, ‖F (s, x)‖ ^ 2 :=
      normL2Pipe_sq_eq_integral hFm
    rw [← hsq_eq, Real.sqrt_sq (show 0 ≤ normL2Pipe Lz (fun x => F (s, x)) from ENNReal.toReal_nonneg)]
  -- 1. `nonZeroAxialR Lz (weightedConvection μ s (u s))`
  obtain ⟨nzUU, hnzUU_c, hnzUU_eq⟩ := low_forcing_representative (μ := μ) hL hs
  have hc1 : ContinuousOn (fun s => normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ s (u s)))) (Ioo 0 Tmax) :=
    hL2_of_j _ nzUU hnzUU_c hnzUU_eq
  -- 2. `e^{-μ s} advect3R (w s) (w s)`
  let advWW : ℝ × Space3 → Space3 := fun q => Real.exp (-(μ * q.1)) •
    ∑ i : Fin 3, w q.1 q.2 i • fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) q (0, basis3 i)
  have hadvWW_j : ContDiffOn ℝ ∞ advWW (Ioo 0 Tmax ×ˢ closedPipe) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst).neg).contDiffOn).smul (hadv_j _ _ hw_j hw_j)
  have hc2 : ContinuousOn (fun s => normL2Pipe Lz (Real.exp (-(μ * s)) • advect3R (w s) (w s))) (Ioo 0 Tmax) := by
    refine hL2_of_j _ advWW hadvWW_j.continuousOn fun s hs_m => ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    change Real.exp (-(μ * s)) • advect3R (w s) (w s) x = advWW (s, x)
    unfold advect3R advWW; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [low_spatial_partial _ hw_j i hs_m hx.1]
  -- 3. `advect3R (m s) (w s)`
  let advMW : ℝ × Space3 → Space3 := fun q =>
    ∑ i : Fin 3, m q.1 q.2 i • fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) q (0, basis3 i)
  have hc3 : ContinuousOn (fun s => normL2Pipe Lz (advect3R (m s) (w s))) (Ioo 0 Tmax) := by
    refine hL2_of_j _ advMW (hadv_j _ _ hm_j hw_j).continuousOn fun s hs_m => ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    unfold advect3R advMW; exact Finset.sum_congr rfl fun i _ => by rw [low_spatial_partial _ hw_j i hs_m hx.1]
  -- 4. `advect3R (w s) (m s)`
  let advWM : ℝ × Space3 → Space3 := fun q =>
    ∑ i : Fin 3, w q.1 q.2 i • fderivWithin ℝ (fun p : ℝ × Space3 => m p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) q (0, basis3 i)
  have hc4 : ContinuousOn (fun s => normL2Pipe Lz (advect3R (w s) (m s))) (Ioo 0 Tmax) := by
    refine hL2_of_j _ advWM (hadv_j _ _ hw_j hm_j).continuousOn fun s hs_m => ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    unfold advect3R advWM; exact Finset.sum_congr rfl fun i _ => by rw [low_spatial_partial _ hm_j i hs_m hx.1]
  -- 5. `normLinfPipe Lz (w s)` via uniform continuity on `[t0 - ε, t0 + ε] × compactPipe Lz`!
  have hc5 : ContinuousOn (fun s => normLinfPipe Lz (w s)) (Ioo 0 Tmax) := by
    intro t0 ht0
    obtain ⟨δ0, hδ0, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
    set r0 := δ0 / 2
    have hr0 : 0 < r0 := half_pos hδ0
    have hcb : Metric.closedBall t0 r0 ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
      rw [Metric.mem_closedBall] at hs_m; exact hsub (show dist s t0 < δ0 by linarith [hδ0, show r0 = δ0 / 2 from rfl])
    have hK_comp : IsCompact (Metric.closedBall t0 r0 ×ˢ compactPipe Lz) :=
      (isCompact_closedBall t0 r0).prod (compactPipe_isCompact Lz)
    have huc := hK_comp.uniformContinuousOn_of_continuous
      (hw_j.continuousOn.mono (Set.prod_mono hcb fun _ hx => hx.1))
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ1, hδ1, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨min r0 δ1, lt_min hr0 hδ1, fun s _ hdist => ?_⟩
    have hs_cb : s ∈ Metric.closedBall t0 r0 := by
      rw [Metric.mem_closedBall]; exact (lt_of_lt_of_le hdist (min_le_left _ _)).le
    have hpt_diff (x : Space3) (hx : x ∈ PipeFund Lz) : ‖w s x - w t0 x‖ < ε / 2 := by
      have hx_k : x ∈ compactPipe Lz := pipeFund_subset_compactPipe Lz hx
      have hd : dist (s, x) (t0, x) < δ1 := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact lt_of_lt_of_le hdist (min_le_right _ _)
      have h := hclose (s, x) ⟨hs_cb, hx_k⟩ (t0, x) ⟨Metric.mem_closedBall_self hr0.le, hx_k⟩ hd
      rwa [dist_eq_norm] at h
    have hm_s : MemLp (w s) ∞ (pipeMeasure Lz) := by
      obtain ⟨M, hM⟩ := (compactPipe_isCompact Lz).exists_bound_of_continuousOn
        ((hw_j.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ h => ⟨hcb hs_cb, h.1⟩))
      refine MemLp.of_bound ((hw_j.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ h => ⟨hcb hs_cb, open_sub_closed h.1⟩).aestronglyMeasurable (fund_measurable Lz)) (max M 0) ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM x (pipeFund_subset_compactPipe Lz hx)).trans (le_max_left _ _)
    have hm_t0 : MemLp (w t0) ∞ (pipeMeasure Lz) := by
      obtain ⟨M, hM⟩ := (compactPipe_isCompact Lz).exists_bound_of_continuousOn
        ((hw_j.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ h => ⟨ht0, h.1⟩))
      refine MemLp.of_bound ((hw_j.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ h => ⟨ht0, open_sub_closed h.1⟩).aestronglyMeasurable (fund_measurable Lz)) (max M 0) ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      exact (hM x (pipeFund_subset_compactPipe Lz hx)).trans (le_max_left _ _)
    have hdiff_le : normLinfPipe Lz (fun x => w s x - w t0 x) ≤ ε / 2 := by
      unfold normLinfPipe normLpPipe
      have hle : eLpNorm (fun x => w s x - w t0 x) ∞ (pipeMeasure Lz) ≤ ENNReal.ofReal (ε / 2) :=
        (eLpNorm_le_of_ae_bound (hm_s.aestronglyMeasurable.sub hm_t0.aestronglyMeasurable) (C := ε / 2) (by
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx; exact (hpt_diff x hx).le)).trans_eq
          (by simp)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)
    rw [Real.dist_eq]
    have hrev : |normLinfPipe Lz (w s) - normLinfPipe Lz (w t0)| ≤ normLinfPipe Lz (fun x => w s x - w t0 x) := by
      have h1 := abs_norm_sub_norm_le (hm_s.toLp (w s)) (hm_t0.toLp (w t0))
      rw [Lp.norm_toLp _ hm_s, Lp.norm_toLp _ hm_t0] at h1
      have hsub_n : ‖hm_s.toLp (w s) - hm_t0.toLp (w t0)‖ = normLinfPipe Lz (fun x => w s x - w t0 x) := by
        rw [Lp.norm_def]; unfold normLinfPipe normLpPipe; congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hm_s.toLp (w s)) (hm_t0.toLp (w t0)), hm_s.coeFn_toLp, hm_t0.coeFn_toLp] with x ha hb hc
        rw [ha, Pi.sub_apply, hb, hc]
      rw [hsub_n] at h1; exact h1
    exact (hrev.trans hdiff_le).trans_lt (half_lt_self hε)
  -- 6. `normLpPipe Lz 3 (derivativeField (w s))`
  let DW : ℝ × Space3 → PiLp 2 (fun _ : Fin 3 => Space3) := fun q =>
    WithLp.toLp 2 (fun i : Fin 3 => fderivWithin ℝ (fun p : ℝ × Space3 => w p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) q (0, basis3 i))
  have hDW_c : ContinuousOn DW (Ioo 0 Tmax ×ˢ closedPipe) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => Space3)).comp_continuousOn
      (continuousOn_pi.mpr fun i => (hpart_j _ hw_j i).continuousOn)
  have hc6 : ContinuousOn (fun s => normLpPipe Lz 3 (derivativeField (w s))) (Ioo 0 Tmax) := by
    have hpow := (hcont_pow 3 DW hDW_c).rpow_const (p := (1 / 3 : ℝ)) fun _ _ => Or.inr (by norm_num)
    refine hpow.congr fun s hs_m => ?_
    have hDW_ae : derivativeField (w s) =ᵐ[pipeMeasure Lz] fun x => DW (s, x) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      refine PiLp.ext fun i => (low_spatial_partial _ hw_j i hs_m hx.1).symm
    have hL3_eq : normLpPipe Lz 3 (fun x => DW (s, x)) ^ 3 = ∫ x in PipeFund Lz, ‖DW (s, x)‖ ^ 3 :=
      (pipe_normLp_pow_eq_integral (p := 3) (by decide)
        (hDW_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ h => ⟨hs_m, h⟩)).symm
    have hn3 : normLpPipe Lz 3 (derivativeField (w s)) = normLpPipe Lz 3 (fun x => DW (s, x)) := by
      unfold normLpPipe; rw [eLpNorm_congr_ae hDW_ae]
    dsimp only
    rw [hn3, ← hL3_eq, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (show 0 ≤ normLpPipe Lz 3 (fun x => DW (s, x)) from ENNReal.toReal_nonneg)]
    norm_num
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩

private lemma low_forcing_integrable_sq {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (T1 : ℝ) (hT1 : T1 ∈ Ioo (0 : ℝ) Tmax) :
    IntegrableOn (fun s => normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ s (u s))) ^ 2)
      (Ioo 0 T1) := by
  let g : ℝ → ℝ := fun s => normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ s (u s)))
  have hg_cont : ContinuousOn g (Ioo 0 Tmax) := (low_forcing_continuousOn_time hL hs).1
  have hH1_cont : ContinuousOn (fun s => normH1Pipe Lz (u s)) (Icc 0 T1) := by
    have h1 : ContinuousOn (fun s => normH1Pipe Lz (u s)) (Ico 0 Tmax) := by
      intro t ht
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ := hs.2.2.2.1 t ht.1 ht.2 ε hε
      refine ⟨δ, hδ, fun s hs' hdist => ?_⟩
      rw [Real.dist_eq]
      have htri : |normH1Pipe Lz (u s) - normH1Pipe Lz (u t)| ≤ normH1Pipe Lz (fun x => u s x - u t x) := by
        have h1 := normH1Pipe_sub_le hL (hs.2.1 s hs'.1 hs'.2).1.1 (hs.2.1 t ht.1 ht.2).1.1
        have h2 := normH1Pipe_sub_le hL (hs.2.1 t ht.1 ht.2).1.1 (hs.2.1 s hs'.1 hs'.2).1.1
        have hrev : normH1Pipe Lz (fun x => u t x - u s x) = normH1Pipe Lz (fun x => u s x - u t x) := by
          have heq : (fun x => u t x - u s x) = fun x => (-1 : ℝ) • (u s x - u t x) := funext fun x => by simp
          rw [heq, normH1Pipe_smul hL (-1) (inH1Pipe_sub (hs.2.1 s hs'.1 hs'.2).1.1 (hs.2.1 t ht.1 ht.2).1.1)]
          simp
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact htri.trans_lt (hclose s hs'.1 hs'.2 (by rwa [← Real.dist_eq]))
    exact h1.mono (Icc_subset_Ico_right hT1.2)
  obtain ⟨M1, hM1⟩ := isCompact_Icc.bddAbove_image hH1_cont
  set M := max M1 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ s ∈ Ioo (0 : ℝ) T1, normH1Pipe Lz (u s) ≤ M := fun s hs' =>
    (hM1 (mem_image_of_mem _ (Ioo_subset_Icc_self hs'))).trans (le_max_left _ _)
  let C : ℝ := Real.exp (2 * μ * T1) * ((4 + Lz⁻¹) ^ 2 * pipeL3Const Lz * M ^ 3)
  have hdom : IntegrableOn (fun s => C * (1 + normH2Pipe Lz (u s) ^ 2)) (Ioo 0 T1) :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
      (hs.2.2.2.2.1 T1 hT1.1 hT1.2)).const_mul C
  refine hdom.mono' ((hg_cont.mono (Ioo_subset_Ioo le_rfl hT1.2.le)).pow 2 |>.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
  have hs_tm : s ∈ Ioo (0 : ℝ) Tmax := ⟨hs'.1, hs'.2.trans hT1.2⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hu_sm : ContDiffOn ℝ ∞ (u s) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hs_tm, hx⟩
  have hu_per : ∀ x ∈ PipeOpen, u s (shiftZ Lz x) = u s x := fun x _ => (hs.2.2.2.2.2.1 s hs_tm.1 hs_tm.2).2.1 x
  have hu_wall : ∀ x, radSq3 x = 1 → u s x = 0 := (hs.2.2.2.2.2.1 s hs_tm.1 hs_tm.2).2.2.2.2
  obtain ⟨hadv_m2, hadv_bd⟩ := advect_L2_sq_le_H1_H2 hL hu_sm hu_per hu_wall hu_sm hu_per
  have hwc_m2 : MemLp (weightedConvection μ s (u s)) 2 (pipeMeasure Lz) := hadv_m2.const_smul (Real.exp (μ * s))
  have hnz_le : normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ s (u s))) ≤
      Real.exp (μ * s) * normL2Pipe Lz (advect3R (u s) (u s)) := by
    have h1 := (nonZeroAxialR_memLp_and_norm_le hL hwc_m2).2
    have h2 : normL2Pipe Lz (weightedConvection μ s (u s)) = Real.exp (μ * s) * normL2Pipe Lz (advect3R (u s) (u s)) := by
      unfold weightedConvection; rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
    exact h1.trans_eq h2
  have hgsq : g s ^ 2 ≤ Real.exp (2 * μ * T1) * normL2Pipe Lz (advect3R (u s) (u s)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (show 0 ≤ g s from ENNReal.toReal_nonneg) hnz_le 2
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith [hμ, hs'.2])
  have hH1_s : normH1Pipe Lz (u s) ≤ M := hM_bd s hs'
  have hG_s : normGradL2Pipe Lz (u s) ≤ M := (normGradL2Pipe_le_normH1Pipe (u s)).trans hH1_s
  have hH2_lin : normH2Pipe Lz (u s) ≤ 1 + normH2Pipe Lz (u s) ^ 2 := by
    nlinarith [sq_nonneg (normH2Pipe Lz (u s) - 1)]
  have hbd2 : normL2Pipe Lz (advect3R (u s) (u s)) ^ 2 ≤
      (4 + Lz⁻¹) ^ 2 * pipeL3Const Lz * M ^ 3 * (1 + normH2Pipe Lz (u s) ^ 2) := by
    have h1 : normH1Pipe Lz (u s) ^ 2 * (normGradL2Pipe Lz (u s) * normH2Pipe Lz (u s)) ≤
        M ^ 3 * (1 + normH2Pipe Lz (u s) ^ 2) := by
      calc normH1Pipe Lz (u s) ^ 2 * (normGradL2Pipe Lz (u s) * normH2Pipe Lz (u s))
          ≤ M ^ 2 * (M * (1 + normH2Pipe Lz (u s) ^ 2)) :=
            mul_le_mul (pow_le_pow_left₀ (normH1Pipe_nonneg _ _) hH1_s 2)
              (mul_le_mul hG_s hH2_lin (Real.sqrt_nonneg _) hM_nn)
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg M)
        _ = M ^ 3 * (1 + normH2Pipe Lz (u s) ^ 2) := by ring
    have hpl3_nn : 0 ≤ (4 + Lz⁻¹) ^ 2 * pipeL3Const Lz := by unfold pipeL3Const; positivity
    calc normL2Pipe Lz (advect3R (u s) (u s)) ^ 2
        ≤ (4 + Lz⁻¹) ^ 2 * pipeL3Const Lz * (normH1Pipe Lz (u s) ^ 2 * (normGradL2Pipe Lz (u s) * normH2Pipe Lz (u s))) := by
          linarith only [hadv_bd]
      _ ≤ (4 + Lz⁻¹) ^ 2 * pipeL3Const Lz * (M ^ 3 * (1 + normH2Pipe Lz (u s) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hpl3_nn
      _ = (4 + Lz⁻¹) ^ 2 * pipeL3Const Lz * M ^ 3 * (1 + normH2Pipe Lz (u s) ^ 2) := by ring
  exact hgsq.trans ((mul_le_mul_of_nonneg_left hbd2 (Real.exp_pos _).le).trans_eq (by dsimp only [C]; ring))

/-- Integrability of `s ↦ normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ s (u s))) ^ 2` on `Ioo 0 T`
and continuity of `lowForcingNorm Lz μ u` on `Ico 0 Tmax`. -/
theorem lowForcingNorm_continuousOn {Lz ν μ Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) :
    ContinuousOn (lowForcingNorm Lz μ u) (Ico 0 Tmax) := by
  let g : ℝ → ℝ := fun s => normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ s (u s)))
  have hg_cont : ContinuousOn g (Ioo 0 Tmax) := (low_forcing_continuousOn_time hL hs).1
  have hg_int := low_forcing_integrable_sq hL hμ hs
  -- Continuity on `Ico 0 Tmax` via continuity of `T ↦ √(∫ s in 0..T, g s ^ 2)` on `[0, T1]` for every `T1 < Tmax`!
  intro t0 ht0
  obtain ⟨T1, ht0_lt, hT1_lt⟩ := exists_between ht0.2
  have hT1_pos : 0 < T1 := lt_of_le_of_lt ht0.1 ht0_lt
  have hint_uicc : IntegrableOn (fun s => g s ^ 2) (uIcc 0 T1) volume := by
    rw [uIcc_of_le hT1_pos.le]
    exact (hg_int T1 ⟨hT1_pos, hT1_lt⟩).congr_set_ae Ioo_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun T => Real.sqrt (∫ s in (0 : ℝ)..T, g s ^ 2)) (Icc 0 T1) :=
    (intervalIntegral.continuousOn_primitive_interval hint_uicc).sqrt.mono (by rw [uIcc_of_le hT1_pos.le])
  have heq : EqOn (lowForcingNorm Lz μ u) (fun T => Real.sqrt (∫ s in (0 : ℝ)..T, g s ^ 2)) (Icc 0 T1) := by
    intro T hT
    rcases hT.1.eq_or_lt with rfl | hTpos
    · dsimp only; rw [lowForcingNorm_zero, intervalIntegral.integral_same, Real.sqrt_zero]
    · have hg_m2 : MemLp g 2 (volume.restrict (Ioo 0 T)) :=
        (memLp_two_iff_integrable_sq_norm
          ((hg_cont.mono (Ioo_subset_Ioo le_rfl (hT.2.trans_lt hT1_lt).le)).aestronglyMeasurable measurableSet_Ioo)).mpr
          ((hg_int T1 ⟨hT1_pos, hT1_lt⟩).mono_set (Ioo_subset_Ioo le_rfl hT.2) |>.congr (ae_of_all _ fun s => by
            dsimp only; rw [Real.norm_eq_abs, sq_abs]))
      have hsq : timeL2 T g ^ 2 = ∫ s in Ioo (0 : ℝ) T, g s ^ 2 := by
        unfold timeL2 timeLp
        have h1 := hg_m2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
        rw [h1, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        simp only [ENNReal.toReal_ofNat]
        rw [show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
        rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
      dsimp only
      rw [intervalIntegral.integral_of_le hTpos.le, integral_Ioc_eq_integral_Ioo, ← hsq,
        Real.sqrt_sq (show 0 ≤ timeL2 T g from ENNReal.toReal_nonneg)]; rfl
  have hcont_t0 : ContinuousWithinAt (lowForcingNorm Lz μ u) (Icc 0 T1) t0 :=
    (hprim.congr heq) t0 ⟨ht0.1, ht0_lt.le⟩
  refine hcont_t0.mono_of_mem_nhdsWithin ?_
  have hmem : Iio T1 ∈ 𝓝 t0 := isOpen_Iio.mem_nhds ht0_lt
  exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hmem))
    fun s ⟨hs1, hs2⟩ => ⟨hs1.1, hs2.le⟩

-- The gradient is uniformly bounded and the H² norm is square integrable in time.
private lemma low_linear_bound {a C g b M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hg : g ≤ M) (hb : 0 ≤ b) (ha : a ^ 2 ≤ C * (g * b)) :
    a ≤ Real.sqrt C * (M + 1) * (1 + b) := by
  apply le_of_sq_le_sq _ (by positivity)
  have hg' : g ≤ (M + 1) ^ 2 := hg.trans (by nlinarith only [hM, sq_nonneg M])
  have hb' : b ≤ (1 + b) ^ 2 := by nlinarith only [hb, sq_nonneg b]
  rw [mul_pow, mul_pow, Real.sq_sqrt hC, mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul hg' hb' hb (sq_nonneg _)) hC)

private lemma low_timeL2_of_bound {T : ℝ} {b : ℝ → ℝ}
    (hb : MemLp b 2 (volume.restrict (Ioo 0 T))) (hb_nn : ∀ s, 0 ≤ b s)
    (f : ℝ → ℝ) (hf_nn : ∀ s, 0 ≤ f s) (hf_c : ContinuousOn f (Ioo 0 T))
    (C : ℝ) (hC_nn : 0 ≤ C) (hbd : ∀ s ∈ Ioo (0 : ℝ) T, f s ≤ C * (1 + b s)) :
    ∃ F : TimeL2 ℝ, (∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) T → ‖F s‖ = f s) ∧
      (∀ᵐ s : ℝ, s ∉ Ioo (0 : ℝ) T → F s = 0) ∧ ‖F‖ = timeL2 T f := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hm_ioo : MemLp f 2 (volume.restrict (Ioo 0 T)) := by
    have hdom : MemLp (fun s => C * (1 + b s)) 2 (volume.restrict (Ioo 0 T)) :=
      ((memLp_const (1 : ℝ)).add hb).const_mul C
    refine hdom.mono (hf_c.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
    rw [Real.norm_of_nonneg (hf_nn s),
      Real.norm_of_nonneg (show 0 ≤ C * (1 + b s) from
        mul_nonneg hC_nn (add_nonneg zero_le_one (hb_nn s)))]
    exact hbd s hs'
  have hI : NullMeasurableSet (Ioo (0 : ℝ) T) volume := measurableSet_Ioo.nullMeasurableSet
  have hm_raw : MemLp ((Ioo 0 T).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hI).mpr hm_ioo
  refine ⟨hm_raw.toLp ((Ioo 0 T).indicator f), ?_, ?_, ?_⟩
  · filter_upwards [hm_raw.coeFn_toLp] with s hs1 hs2
    rw [hs1, indicator_of_mem hs2, Real.norm_of_nonneg (hf_nn s)]
  · filter_upwards [hm_raw.coeFn_toLp] with s hs1 hs2
    rw [hs1, indicator_of_notMem hs2]
  · rw [Lp.norm_toLp _ hm_raw, eLpNorm_indicator_eq_eLpNorm_restrict hI]
    rfl

private lemma low_forcing_timeL2 {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    ∃ H : TimeL2 (PipeSlice Lz), lowForcingNorm Lz μ u T = ‖H‖ ∧
      ∀ᵐ s : ℝ, if s ∈ Ioo (0 : ℝ) T then
        ∀ᵐ x ∂pipeMeasure Lz, H s x = nonZeroAxialR Lz (weightedConvection μ s (u s)) x
      else H s = 0 := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  obtain ⟨nzUU, hnzUU_c, hnzUU_eq⟩ := low_forcing_representative (μ := μ) hL hs
  have hH_slice_mem (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) :
      MemLp (nonZeroAxialR Lz (weightedConvection μ s (u s))) 2 (pipeMeasure Lz) := by
    have hs_tm : s ∈ Ioo (0 : ℝ) Tmax := ⟨hs'.1, hs'.2.trans hT.2⟩
    have hc : ContinuousOn (fun x => nzUU (s, x)) closedPipe :=
      hnzUU_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hs_tm, hx⟩
    have hm : MemLp (fun x => nzUU (s, x)) 2 (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm
        ((hc.mono fun _ h => open_sub_closed h.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hc.norm.pow 2))
    exact hm.ae_eq (hnzUU_eq s hs_tm).symm
  let H_raw : ℝ → PipeSlice Lz := fun s =>
    if hs' : s ∈ Ioo (0 : ℝ) T then (hH_slice_mem s hs').toLp (nonZeroAxialR Lz (weightedConvection μ s (u s))) else 0
  have hraw_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : ∀ᵐ x ∂pipeMeasure Lz, H_raw t x = nzUU (t, x) := by
    dsimp only [H_raw]; rw [dite_eq_left ht]
    exact (hH_slice_mem t ht).coeFn_toLp.trans (hnzUU_eq t ⟨ht.1, ht.2.trans hT.2⟩)
  have hnorm (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) :
      ‖H_raw s‖ = normL2Pipe Lz (nonZeroAxialR Lz (weightedConvection μ s (u s))) := by
    dsimp only [H_raw]; rw [dite_eq_left hs', Lp.norm_toLp]; rfl
  have hH_cont : ContinuousOn H_raw (Ioo 0 T) := by
    intro t0 ht0
    obtain ⟨δ0, hδ0, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
    set r0 := δ0 / 2
    have hr0 : 0 < r0 := half_pos hδ0
    have hcb : Metric.closedBall t0 r0 ⊆ Ioo (0 : ℝ) T := fun s hs_m => by
      rw [Metric.mem_closedBall] at hs_m; exact hsub (show dist s t0 < δ0 by linarith [hδ0, show r0 = δ0 / 2 from rfl])
    have hK_comp : IsCompact (Metric.closedBall t0 r0 ×ˢ compactPipe Lz) :=
      (isCompact_closedBall t0 r0).prod (compactPipe_isCompact Lz)
    have huc := hK_comp.uniformContinuousOn_of_continuous
      (hnzUU_c.mono (Set.prod_mono (hcb.trans (Ioo_subset_Ioo le_rfl hT.2.le)) fun _ hx => hx.1))
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hvol_pos : 0 < Real.sqrt (volume.real (PipeFund Lz)) + 1 := by positivity
    obtain ⟨δ1, hδ1, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1))
      (div_pos hε hvol_pos)
    refine ⟨min r0 δ1, lt_min hr0 hδ1, fun s hs_in hdist => ?_⟩
    have hs_cb : s ∈ Metric.closedBall t0 r0 := by
      rw [Metric.mem_closedBall]; exact (lt_of_lt_of_le hdist (min_le_left _ _)).le
    rw [dist_eq_norm]
    have hsq : ‖H_raw s - H_raw t0‖ ^ 2 ≤ (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) ^ 2 * volume.real (PipeFund Lz) := by
      have hm_diff := Lp.memLp (H_raw s - H_raw t0)
      rw [Lp.norm_def]; change normL2Pipe Lz (H_raw s - H_raw t0) ^ 2 ≤ _
      rw [normL2Pipe_sq_eq_integral hm_diff]
      have hpt : ∀ᵐ x ∂pipeMeasure Lz, ‖(H_raw s - H_raw t0) x‖ ^ 2 ≤ (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (H_raw s) (H_raw t0), hraw_eq s hs_in, hraw_eq t0 ht0, ae_restrict_mem (fund_measurable Lz)]
          with x ha hb hc hx
        rw [ha, Pi.sub_apply, hb, hc]
        have hx_k : x ∈ compactPipe Lz := pipeFund_subset_compactPipe Lz hx
        have hd : dist (s, x) (t0, x) < δ1 := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact lt_of_lt_of_le hdist (min_le_right _ _)
        have hcl := hclose (s, x) ⟨hs_cb, hx_k⟩ (t0, x) ⟨Metric.mem_closedBall_self hr0.le, hx_k⟩ hd
        rw [dist_eq_norm] at hcl
        exact pow_le_pow_left₀ (norm_nonneg _) hcl.le 2
      refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm hm_diff.aestronglyMeasurable).mp hm_diff)
        (integrable_const _) hpt).trans_eq ?_
      unfold pipeMeasure; rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hle : ‖H_raw s - H_raw t0‖ ≤ (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) * Real.sqrt (volume.real (PipeFund Lz)) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt measureReal_nonneg]; exact hsq
    calc ‖H_raw s - H_raw t0‖
        ≤ (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) * Real.sqrt (volume.real (PipeFund Lz)) := hle
      _ < (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) * (Real.sqrt (volume.real (PipeFund Lz)) + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hvol_pos)
      _ = ε := div_mul_cancel₀ ε hvol_pos.ne'
  have hI : NullMeasurableSet (Ioo (0 : ℝ) T) volume := measurableSet_Ioo.nullMeasurableSet
  have hH_ind : H_raw = (Ioo 0 T).indicator H_raw := by
    funext s; by_cases hs' : s ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem hs']
    · rw [indicator_of_notMem hs']; dsimp only [H_raw]; rw [dite_eq_right hs']
  have hH_mem : MemLp H_raw 2 volume := by
    rw [hH_ind, memLp_indicator_iff_restrict hI]
    refine (memLp_two_iff_integrable_sq_norm (hH_cont.aestronglyMeasurable measurableSet_Ioo)).mpr ?_
    exact (low_forcing_integrable_sq hL hμ hs T hT).congr_fun
      (fun s hs' => congrArg (fun a : ℝ => a ^ 2) (hnorm s hs').symm) measurableSet_Ioo
  refine ⟨hH_mem.toLp H_raw, ?_, ?_⟩
  · unfold lowForcingNorm timeL2 timeLp
    rw [Lp.norm_toLp _ hH_mem, hH_ind, eLpNorm_indicator_eq_eLpNorm_restrict hI,
      ← eLpNorm_norm H_raw (hH_cont.aestronglyMeasurable measurableSet_Ioo)]
    congr 1
    exact eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs' => (hnorm s hs').symm)
  · filter_upwards [hH_mem.coeFn_toLp] with s hHs
    rw [hHs]
    dsimp only [H_raw]
    split_ifs with hs'
    · exact (hH_slice_mem s hs').coeFn_toLp
    · rfl

set_option maxHeartbeats 800000 in
/-- Constructs `H`, `p, q, r`, `ProductSlices`, `LowSpatial`, and the pointwise `H¹` bound directly from `IsStrongPertNSSolOn`. -/
theorem build_low_products {Lz ν μ c0 T Tmax E0 E1 R Z K : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 ≤ μ) (hc0 : 0 ≤ c0)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hK : lowSpatialConst Lz ≤ K)
    (hE0_grad : timeL2 T (fun s => normGradL2Pipe Lz (fluctuation Lz μ s (u s))) ≤ ν ^ (-(1 / 2 : ℝ)) * E0)
    (hE1_H1 : ∀ t ∈ Icc (0 : ℝ) T, normH1Pipe Lz (fluctuation Lz μ t (u t)) ≤ E1)
    (hE1_H2 : timeL2 T (fun s => normH2Pipe Lz (fluctuation Lz μ s (u s))) ≤ ν ^ (-(1 / 2 : ℝ)) * E1)
    (hR_H1 : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (c0 * ν * t) * normH1Disk (zeroModeHoriz Lz (u t)) ≤ R)
    (hZ_H1 : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (c0 * ν * t) * normH1Disk (zeroModeAxial Lz (u t)) ≤ Z) :
    ∃ (H : TimeL2 (PipeSlice Lz)) (p q r : TimeL2 ℝ),
      lowForcingNorm Lz μ u T = ‖H‖ ∧
      ProductSlices Lz μ T u p q r H ∧
      LowSpatial Lz μ T u K ν E0 E1 R Z ‖p‖ p q r ∧
      (∀ t ∈ Icc (0 : ℝ) T, normH1Pipe Lz (u t) ≤ (1 + Real.sqrt Lz) * (E1 + R + Z)) := by
  set w : ℝ → Space3 → Space3 := fun s => fluctuation Lz μ s (u s)
  set m : ℝ → Space3 → Space3 := fun s => axialMeanR Lz (u s)
  obtain ⟨_, hc_p, hc_q, hc_r, hc_v, hc_d⟩ := low_forcing_continuousOn_time (μ := μ) hL hs
  obtain ⟨hc_H2, hm_H2_Ioo⟩ := fluctuation_normH2_memLp hL hμ hs hT
  have hc_g : ContinuousOn (fun s => normGradL2Pipe Lz (w s)) (Icc 0 T) :=
    fluctuation_normGrad_continuousOn (μ := μ) hL hs hT.2
  have hR_nn : 0 ≤ R := (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans (hR_H1 0 ⟨le_rfl, hT.1.le⟩)
  have hZ_nn : 0 ≤ Z := (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans (hZ_H1 0 ⟨le_rfl, hT.1.le⟩)
  have hE1_nn : 0 ≤ E1 := (normH1Pipe_nonneg _ _).trans (hE1_H1 0 ⟨le_rfl, hT.1.le⟩)
  -- Per-slice smoothness and bounds on `Ioo 0 T`
  have hu_sm_t (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : ContDiffOn ℝ ∞ (u s) closedPipe :=
    hs.2.2.2.2.2.2.1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨⟨hs'.1, hs'.2.trans hT.2⟩, hx⟩
  have hu_per_all (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : IsAxialPeriodic Lz (u s) :=
    (hs.2.2.2.2.2.1 s hs'.1 (hs'.2.trans hT.2)).2.1
  have hu_wall_t (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : ∀ x, radSq3 x = 1 → u s x = 0 :=
    (hs.2.2.2.2.2.1 s hs'.1 (hs'.2.trans hT.2)).2.2.2.2
  have hm_sm_t (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : ContDiffOn ℝ ∞ (m s) closedPipe :=
    (mean_closed_smooth hL.le hs.2.2.2.2.2.2.1.1).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hx => ⟨⟨hs'.1, hs'.2.trans hT.2⟩, hx⟩
  have hm_per_all (s : ℝ) : IsAxialPeriodic Lz (m s) := fun x => by
    unfold m axialMeanR; simp [shiftZ, mkSpace3]
  have hm_per_t (s : ℝ) : ∀ x ∈ PipeOpen, m s (shiftZ Lz x) = m s x := fun x _ => hm_per_all s x
  have hm_wall_t (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : ∀ x, radSq3 x = 1 → m s x = 0 := fun x hx => by
    unfold m axialMeanR
    have hz : ∀ z : ℝ, u s (mkSpace3 (x 0) (x 1) z) = 0 := fun z => hu_wall_t s hs' _ hx
    simp [hz]
  have hw_sm_t (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : ContDiffOn ℝ ∞ (w s) closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hx => ⟨⟨hs'.1, hs'.2.trans hT.2⟩, hx⟩
  have hw_per_all (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : IsAxialPeriodic Lz (w s) := fun x => by
    change Real.exp (μ * s) • (u s (shiftZ Lz x) - m s (shiftZ Lz x)) = Real.exp (μ * s) • (u s x - m s x)
    rw [hu_per_all s hs' x, hm_per_all s x]
  have hw_per_t (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : ∀ x ∈ PipeOpen, w s (shiftZ Lz x) = w s x := fun x _ => hw_per_all s hs' x
  have hw_wall_t (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : ∀ x, radSq3 x = 1 → w s x = 0 := fun x hx => by
    change Real.exp (μ * s) • (u s x - m s x) = 0
    rw [hu_wall_t s hs' x hx, hm_wall_t s hs' x hx, sub_self, smul_zero]
  have hw_zm_t (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) (x : Space3) (hx : x ∈ PipeOpen) :
      ∫ z in Ioo (0 : ℝ) Lz, w s (mkSpace3 (x 0) (x 1) z) = 0 := by
    have hi_u : IntegrableOn (fun z : ℝ => u s (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) :=
      axial_integrable Lz hx ((hu_sm_t s hs').continuousOn.mono open_sub_closed)
    have hconst (z : ℝ) : axialMeanR Lz (u s) (mkSpace3 (x 0) (x 1) z) = axialMeanR Lz (u s) x := by
      unfold axialMeanR; simp [mkSpace3]
    unfold w fluctuation nonZeroAxialR
    simp_rw [hconst]
    rw [integral_smul, integral_sub hi_u (integrableOn_const (by simp)), setIntegral_const,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
    unfold axialMeanR
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_self, smul_zero]
  -- Helper: bound `normH1Pipe Lz (m s) ≤ √Lz * (R + Z)` for `s ∈ Icc 0 T`
  have hm_H1_le (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) T) : normH1Pipe Lz (m s) ≤ Real.sqrt Lz * (R + Z) := by
    have hid := zeroMode_H1_identities hL (hs.2.1 s hs'.1 (hs'.2.trans_lt hT.2)).1.1
    have h1 : normH1Disk (zeroModeHoriz Lz (u s)) ≤ R := by
      have hexp : 1 ≤ Real.exp (c0 * ν * s) := Real.one_le_exp (mul_nonneg (mul_nonneg hc0 hν.le) hs'.1)
      calc normH1Disk (zeroModeHoriz Lz (u s))
          ≤ Real.exp (c0 * ν * s) * normH1Disk (zeroModeHoriz Lz (u s)) := le_mul_of_one_le_left (Real.sqrt_nonneg _) hexp
        _ ≤ R := hR_H1 s hs'
    have h2 : normH1Disk (zeroModeAxial Lz (u s)) ≤ Z := by
      have hexp : 1 ≤ Real.exp (c0 * ν * s) := Real.one_le_exp (mul_nonneg (mul_nonneg hc0 hν.le) hs'.1)
      calc normH1Disk (zeroModeAxial Lz (u s))
          ≤ Real.exp (c0 * ν * s) * normH1Disk (zeroModeAxial Lz (u s)) := le_mul_of_one_le_left (Real.sqrt_nonneg _) hexp
        _ ≤ Z := hZ_H1 s hs'
    exact hid.2.2.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.sqrt_nonneg _))
  have hb_nn (s : ℝ) : 0 ≤ normH2Pipe Lz (w s) := Real.sqrt_nonneg _
  have hg_le (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) : normGradL2Pipe Lz (w s) ≤ E1 :=
    (normGradL2Pipe_le_normH1Pipe (w s)).trans (hE1_H1 s (Ioo_subset_Icc_self hs'))
  have hmk_timeL2 := low_timeL2_of_bound hm_H2_Ioo hb_nn
  -- 1. Build `g, b, v, d : TimeL2 ℝ`
  have hpl3_nn : 0 ≤ pipeL3Const Lz := by unfold pipeL3Const; positivity
  have hag_nn : 0 ≤ agmonConst Lz := by unfold agmonConst; positivity
  obtain ⟨g, hg_in, hg_out, hg_norm⟩ := hmk_timeL2 (fun s => normGradL2Pipe Lz (w s))
    (fun _ => Real.sqrt_nonneg _) (hc_g.mono Ioo_subset_Icc_self) E1 hE1_nn
    (fun s hs' => (hg_le s hs').trans
      (le_mul_of_one_le_right hE1_nn (le_add_of_nonneg_right (hb_nn s))))
  obtain ⟨b, hb_in, hb_out, hb_norm⟩ := hmk_timeL2 (fun s => normH2Pipe Lz (w s))
    (fun _ => Real.sqrt_nonneg _) (hc_H2.mono (Ioo_subset_Ioo le_rfl hT.2.le)) 1 zero_le_one
    (fun s _ => by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one)
  have hv_bd (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) :
      normLinfPipe Lz (w s) ^ 2 ≤ agmonConst Lz * (normGradL2Pipe Lz (w s) * normH2Pipe Lz (w s)) :=
    (pipe_Linf_sq_le_grad_H2 hL (hw_sm_t s hs') (hw_per_all s hs') (hw_wall_t s hs') (hw_zm_t s hs')).2
  have hv_le (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) :
      normLinfPipe Lz (w s) ≤ Real.sqrt (agmonConst Lz) * (E1 + 1) * (1 + normH2Pipe Lz (w s)) :=
    low_linear_bound hag_nn hE1_nn (hg_le s hs') (hb_nn s) (hv_bd s hs')
  obtain ⟨v, hv_in, hv_out, _⟩ := hmk_timeL2 (fun s => normLinfPipe Lz (w s))
    (fun _ => ENNReal.toReal_nonneg) (hc_v.mono (Ioo_subset_Ioo le_rfl hT.2.le))
    (Real.sqrt (agmonConst Lz) * (E1 + 1)) (by positivity) hv_le
  have hd_bd (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) :
      normLpPipe Lz 3 (derivativeField (w s)) ^ 2 ≤
        pipeL3Const Lz * (normGradL2Pipe Lz (w s) * normH2Pipe Lz (w s)) := by
    have h1 := (derivativeField_L3_sq_le hL (hw_sm_t s hs') (hw_per_t s hs')).2
    rwa [(derivativeField_norms hL (hw_sm_t s hs') (hw_per_t s hs')).2.1] at h1
  obtain ⟨d, hd_in, hd_out, _⟩ := hmk_timeL2 (fun s => normLpPipe Lz 3 (derivativeField (w s)))
    (fun _ => ENNReal.toReal_nonneg) (hc_d.mono (Ioo_subset_Ioo le_rfl hT.2.le))
    (Real.sqrt (pipeL3Const Lz) * (E1 + 1)) (by positivity)
    (fun s hs' => low_linear_bound hpl3_nn hE1_nn (hg_le s hs') (hb_nn s) (hd_bd s hs'))
  -- 2. Build `p, q, r : TimeL2 ℝ`
  let A := (4 + Lz⁻¹) ^ 2 * pipeL3Const Lz
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) hpl3_nn
  have hadv_le (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) {a : Space3 → Space3} {U : ℝ}
      (hau : normH1Pipe Lz a ≤ U)
      (hadv : normL2Pipe Lz (advect3R a (w s)) ^ 2 ≤
        A * normH1Pipe Lz a ^ 2 * (normGradL2Pipe Lz (w s) * normH2Pipe Lz (w s))) :
      normL2Pipe Lz (advect3R a (w s)) ≤ Real.sqrt (A * U ^ 2) * (E1 + 1) * (1 + normH2Pipe Lz (w s)) :=
    low_linear_bound (mul_nonneg hA (sq_nonneg U)) hE1_nn (hg_le s hs') (hb_nn s)
      (hadv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normH1Pipe_nonneg _ _) hau 2) hA)
        (mul_nonneg (Real.sqrt_nonneg _) (hb_nn s))))
  obtain ⟨p, hp_in, hp_out, _⟩ := hmk_timeL2 (fun s => normL2Pipe Lz (Real.exp (-(μ * s)) • advect3R (w s) (w s)))
    (fun _ => ENNReal.toReal_nonneg) (hc_p.mono (Ioo_subset_Ioo le_rfl hT.2.le))
    (Real.sqrt (A * E1 ^ 2) * (E1 + 1)) (by positivity)
    (fun s hs' => by
      have hadv := (advect_L2_sq_le_H1_H2 hL (hw_sm_t s hs') (hw_per_t s hs') (hw_wall_t s hs') (hw_sm_t s hs') (hw_per_t s hs')).2
      have hsc : normL2Pipe Lz (Real.exp (-(μ * s)) • advect3R (w s) (w s)) ≤ normL2Pipe Lz (advect3R (w s) (w s)) := by
        change normL2Pipe Lz (fun x => Real.exp (-(μ * s)) • advect3R (w s) (w s) x) ≤ _
        rw [normL2Pipe_smul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left ENNReal.toReal_nonneg (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ hs'.1.le)))
      exact hsc.trans (hadv_le s hs' (hE1_H1 s (Ioo_subset_Icc_self hs')) hadv))
  obtain ⟨q, hq_in, hq_out, _⟩ := hmk_timeL2 (fun s => normL2Pipe Lz (advect3R (m s) (w s)))
    (fun _ => ENNReal.toReal_nonneg) (hc_q.mono (Ioo_subset_Ioo le_rfl hT.2.le))
    (Real.sqrt (A * (Real.sqrt Lz * (R + Z)) ^ 2) * (E1 + 1)) (by positivity)
    (fun s hs' => hadv_le s hs' (hm_H1_le s (Ioo_subset_Icc_self hs'))
      (advect_L2_sq_le_H1_H2 hL (hm_sm_t s hs') (hm_per_t s) (hm_wall_t s hs')
        (hw_sm_t s hs') (hw_per_t s hs')).2)
  obtain ⟨r, hr_in, hr_out, _⟩ := hmk_timeL2 (fun s => normL2Pipe Lz (advect3R (w s) (m s)))
    (fun _ => ENNReal.toReal_nonneg) (hc_r.mono (Ioo_subset_Ioo le_rfl hT.2.le))
    (Real.sqrt (agmonConst Lz) * (E1 + 1) * (Real.sqrt Lz * (R + Z))) (by positivity)
    (fun s hs' => by
      have hw_inf := (pipe_Linf_sq_le_grad_H2 hL (hw_sm_t s hs') (hw_per_all s hs') (hw_wall_t s hs') (hw_zm_t s hs'))
      obtain ⟨hDm_m2, hDm_eq, _⟩ := derivativeField_norms hL (hm_sm_t s hs') (hm_per_t s)
      have hadv_m2 := (advect_L2_sq_le_H1_H2 hL (hw_sm_t s hs') (hw_per_t s hs') (hw_wall_t s hs') (hm_sm_t s hs') (hm_per_t s)).1
      have hprod := product_bound (p := ∞) (q := 2) (F := hadv_m2.toLp (advect3R (w s) (m s))) hw_inf.1 hDm_m2
        (by filter_upwards [hadv_m2.coeFn_toLp] with x hx; rw [hx])
      rw [Lp.norm_toLp _ hadv_m2] at hprod
      change normL2Pipe Lz (advect3R (w s) (m s)) ≤ normLinfPipe Lz (w s) * normL2Pipe Lz (derivativeField (m s)) at hprod
      rw [hDm_eq] at hprod
      have hm1 := (normGradL2Pipe_le_normH1Pipe (m s)).trans (hm_H1_le s (Ioo_subset_Icc_self hs'))
      rw [mul_right_comm (Real.sqrt (agmonConst Lz) * (E1 + 1))]
      exact hprod.trans (mul_le_mul (hv_le s hs') hm1 (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity) (add_nonneg zero_le_one (hb_nn s)))))
  obtain ⟨H, hH_norm, hH_ae⟩ := low_forcing_timeL2 hL hμ hs hT
  refine ⟨H, p, q, r, hH_norm, ?_, ?_, ?_⟩
  · -- `ProductSlices Lz μ T u p q r H`
    filter_upwards [hH_ae, hp_in, hq_in, hr_in] with s hHs hps hqs hrs
    split_ifs at hHs ⊢ with hs'
    · have hP_m := (advect_L2_sq_le_H1_H2 hL (hw_sm_t s hs') (hw_per_t s hs') (hw_wall_t s hs') (hw_sm_t s hs') (hw_per_t s hs')).1.const_smul (Real.exp (-(μ * s)))
      have hQ_m := (advect_L2_sq_le_H1_H2 hL (hm_sm_t s hs') (hm_per_t s) (hm_wall_t s hs') (hw_sm_t s hs') (hw_per_t s hs')).1
      have hR_m := (advect_L2_sq_le_H1_H2 hL (hw_sm_t s hs') (hw_per_t s hs') (hw_wall_t s hs') (hm_sm_t s hs') (hm_per_t s)).1
      refine ⟨hP_m.toLp _, hQ_m.toLp _, hR_m.toLp _, ?_, ?_, ?_, ?_⟩
      · rw [Lp.norm_toLp _ hP_m, hps hs']; rfl
      · rw [Lp.norm_toLp _ hQ_m, hqs hs']; rfl
      · rw [Lp.norm_toLp _ hR_m, hrs hs']; rfl
      · filter_upwards [hHs, hP_m.coeFn_toLp, hQ_m.coeFn_toLp, hR_m.coeFn_toLp] with x h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
    · exact hHs
  · -- `LowSpatial Lz μ T u K ν E0 E1 R Z ‖p‖ p q r`
    refine ⟨g, b, v, d, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · rw [hg_norm]; exact hE0_grad
    · rw [hb_norm]; exact hE1_H2
    · -- `PhysicalLow Lz μ T u K R Z g b v d`
      filter_upwards [hg_in, hb_in, hv_in, hd_in] with s hgs hbs hvs hds hs'
      have hD_n := derivativeField_norms hL (hw_sm_t s hs') (hw_per_t s hs')
      have hB_n := derivativeField_norms hL (hm_sm_t s hs') (hm_per_t s)
      have hD_3 := derivativeField_L3_sq_le hL (hw_sm_t s hs') (hw_per_t s hs')
      have hM_6 := pipe_L6_of_H1_zero hL (hm_sm_t s hs') (hm_per_t s) (hm_wall_t s hs')
      have hw_inf := pipe_Linf_sq_le_grad_H2 hL (hw_sm_t s hs') (hw_per_all s hs') (hw_wall_t s hs') (hw_zm_t s hs')
      have hw_H2 : InH2Pipe Lz (w s) := by
        have hwk1 (i : Fin 3) := (pipe_classical_partial_le_grad hL (hw_sm_t s hs') (hw_per_t s hs') i).1
        have hH1 : InH1Pipe Lz (w s) := ⟨(hwk1 0).1, fun i => ⟨_, hwk1 i⟩⟩
        refine ⟨hH1, fun j => ?_⟩
        let dj : Space3 → Space3 := fun x => fderivWithin ℝ (w s) closedPipe x (basis3 j)
        have hdj_sm : ContDiffOn ℝ ∞ dj closedPipe :=
          ((hw_sm_t s hs').fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
        have hdj_per : ∀ x ∈ PipeOpen, dj (shiftZ Lz x) = dj x := fun x hx =>
          congrArg (fun z : PiLp 2 (fun _ : Fin 3 => Space3) => z j) (derivativeFieldClosed_periodic (hw_per_t s hs') x hx)
        have hwd_j : weakDerivPipe Lz j (w s) =ᵐ[pipeMeasure Lz] dj := by
          filter_upwards [weak_unique hL (real_weak hH1 j) (hwk1 j), ae_restrict_mem (fund_measurable Lz)]
            with x h1 hx
          rw [h1]; exact congrArg (fun z : PiLp 2 (fun _ : Fin 3 => Space3) => z j) (derivativeFieldClosed_eq hx.1).symm
        refine ⟨(real_weak hH1 j).2.1, fun i => ?_⟩
        exact ⟨_, weak_congr (pipe_classical_partial_le_grad hL hdj_sm hdj_per i).1 hwd_j.symm EventuallyEq.rfl⟩
      have hm1 := hm_H1_le s (Ioo_subset_Icc_self hs')
      have hK_m6 : (4 + Lz⁻¹) * Real.sqrt Lz ≤ K :=
        (le_add_of_nonneg_right (Real.sqrt_nonneg Lz)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hK)))
      have hK_mB : Real.sqrt Lz ≤ K :=
        (le_add_of_nonneg_left (by positivity)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hK)))
      refine ⟨hw_H2, hw_inf.1, hD_n.1, hD_3.1, hM_6.1, hB_n.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hgs hs').trans hD_n.2.1.symm
      · exact hbs hs'
      · exact hvs hs'
      · exact hds hs'
      · exact hM_6.2.trans ((mul_le_mul_of_nonneg_left hm1 (by positivity)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK_m6 (add_nonneg hR_nn hZ_nn)))
      · rw [hB_n.2.1]
        exact ((normGradL2Pipe_le_normH1Pipe (m s)).trans hm1).trans
          (mul_le_mul_of_nonneg_right hK_mB (add_nonneg hR_nn hZ_nn))
    · -- `t ∉ Ioo 0 T → p t = 0 ∧ q t = 0 ∧ r t = 0`
      filter_upwards [hp_out, hq_out, hr_out] with s h1 h2 h3 hs'
      exact ⟨h1 hs', h2 hs', h3 hs'⟩
    · -- `‖g t‖ ≤ E1 ∧ ‖v t‖^2 ≤ K^2 (‖g t‖ ‖b t‖) ∧ ‖d t‖^2 ≤ K^2 (‖g t‖ ‖b t‖)`
      have hK_ag : agmonConst Lz ≤ K ^ 2 := by
        have h1 : Real.sqrt (agmonConst Lz) ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt hag_nn] at h2
      have hK_l3 : pipeL3Const Lz ≤ K ^ 2 := by
        have h1 : Real.sqrt (pipeL3Const Lz) ≤ K :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hK))
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt hpl3_nn] at h2
      filter_upwards [hg_in, hg_out, hb_in, hb_out, hv_in, hv_out, hd_in, hd_out] with s hg1 hg2 hb1 hb2 hv1 hv2 hd1 hd2
      by_cases hs' : s ∈ Ioo (0 : ℝ) T
      · rw [hg1 hs', hb1 hs', hv1 hs', hd1 hs']
        refine ⟨hg_le s hs', ?_, ?_⟩
        · exact (hv_bd s hs').trans (mul_le_mul_of_nonneg_right hK_ag (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        · exact (hd_bd s hs').trans (mul_le_mul_of_nonneg_right hK_l3 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      · rw [hg2 hs', hb2 hs', hv2 hs', hd2 hs', norm_zero]
        exact ⟨hE1_nn, by simp, by simp⟩
  · -- Pointwise `H¹` bound `normH1Pipe Lz (u t) ≤ (1 + √Lz) * (E1 + R + Z)`
    intro t ht
    have hu1 : InH1Pipe Lz (u t) := (hs.2.1 t ht.1 (ht.2.trans_lt hT.2)).1.1
    have hnz1 : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
      ⟨(nonZeroAxialR_memLp_and_norm_le hL hu1.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hu1 i⟩⟩
    have hm1 : InH1Pipe Lz (m t) :=
      ⟨(axialMeanR_memLp_and_norm_le hL hu1.1).1, fun i => ⟨_, axialMeanR_hasWeakDerivPipe hL hu1 i⟩⟩
    have hsplit : (u t) = fun x => nonZeroAxialR Lz (u t) x + m t x := funext fun x => by
      unfold nonZeroAxialR m; abel
    have htri : normH1Pipe Lz (u t) ≤ normH1Pipe Lz (nonZeroAxialR Lz (u t)) + normH1Pipe Lz (m t) := by
      have h1 := normH1Pipe_add_le hL hnz1 hm1
      rwa [← hsplit] at h1
    have hnz_E1 : normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ E1 := by
      have hexp : 1 ≤ Real.exp (μ * t) := Real.one_le_exp (mul_nonneg hμ ht.1)
      have hsm : Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) = normH1Pipe Lz (w t) := by
        dsimp only [w]; unfold fluctuation; rw [normH1Pipe_smul hL _ hnz1, abs_of_pos (Real.exp_pos _)]
      calc normH1Pipe Lz (nonZeroAxialR Lz (u t))
          ≤ Real.exp (μ * t) * normH1Pipe Lz (nonZeroAxialR Lz (u t)) := le_mul_of_one_le_left (normH1Pipe_nonneg _ _) hexp
        _ = normH1Pipe Lz (w t) := hsm
        _ ≤ E1 := hE1_H1 t ht
    have hm_RZ := hm_H1_le t ht
    linarith only [htri, hnz_E1, hm_RZ, hR_nn, hZ_nn, mul_nonneg (Real.sqrt_nonneg Lz) hE1_nn]

end PipePoiseuille
