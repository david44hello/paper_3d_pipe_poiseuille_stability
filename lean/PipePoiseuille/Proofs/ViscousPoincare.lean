-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PipeGreenFormula
public import PipePoiseuille.Proofs.LowSobolev
public import PipePoiseuille.Proofs.DrivenStokes
public import PipePoiseuille.Proofs.BilinearTest

/-!
# Appendix E.1. Transverse Poincaré inequality on the unit pipe

Integrate the divergence of the horizontal position times the squared field norm.
Completing the square in each horizontal direction gives constant one, independent
of the axial period.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ContDiff

section Smooth
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {w : Space3 → F}

private def transverseFlux (w : Space3 → F) (i : Fin 3) : Space3 → ℝ :=
  if i = 2 then 0 else fun x => x i * inner ℝ (w x) (w x)

private lemma transverseFlux_partial {x : Space3} (hd : DifferentiableAt ℝ w x)
    {i : Fin 3} (hi : i ≠ 2) :
    partial3 i (transverseFlux w i) x =
      ‖w x‖ ^ 2 + 2 * x i * inner ℝ (partial3 i w x) (w x) := by
  let e := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ)
  have he : e (basis3 i) = 1 := by simp [e, basis3]
  rw [transverseFlux, ite_eq_right hi]
  change fderiv ℝ (fun y => e y * inner ℝ (w y) (w y)) x (basis3 i) = _
  rw [fderiv_fun_mul e.differentiableAt (hd.inner ℝ hd)]
  simp only [add_apply, smul_apply, smul_eq_mul, e.hasFDerivAt.fderiv, he]
  erw [fderiv_inner_apply ℝ hd hd, real_inner_self_eq_norm_sq, real_inner_comm (w x)]
  change x i * _ + _ = _
  ring

private lemma transverseFlux_bound (hw : ContDiffOn ℝ ∞ w closedPipe)
    {x : Space3} (hx : x ∈ PipeOpen) :
    ‖w x‖ ^ 2 - (∑ i, ‖partial3 i w x‖ ^ 2) ≤ ∑ i, partial3 i (transverseFlux w i) x := by
  have hd := ((hw.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt
    (by simp)
  have hsq (i : Fin 3) := sq_nonneg ‖partial3 i w x + x i • w x‖
  simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at hsq
  have hr : (x 0 ^ 2 + x 1 ^ 2) * ‖w x‖ ^ 2 ≤ ‖w x‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hx.le
  have hz : partial3 2 (transverseFlux w 2) x = 0 := by
    simp [transverseFlux, partial3]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hz, transverseFlux_partial hd (by decide : (0 : Fin 3) ≠ 2),
    transverseFlux_partial hd (by decide : (1 : Fin 3) ≠ 2)]
  linarith only [hsq 0, hsq 1, hr, sq_nonneg ‖partial3 2 w x‖]

/-- Poincaré with constant one for a smooth periodic field with zero wall trace. -/
theorem pipe_transverse_poincare [CompleteSpace F] [FiniteDimensional ℝ F] {Lz : ℝ}
    (hL : 0 < Lz) (hw : ContDiffOn ℝ ∞ w closedPipe) (hp : IsAxialPeriodic Lz w)
    (hz : ∀ x, radSq3 x = 1 → w x = 0) :
    normL2Pipe Lz w ≤ normGradL2Pipe Lz w := by
  have hc (i : Fin 3) : ContDiffOn ℝ ∞ (transverseFlux w i) closedPipe := by
    unfold transverseFlux
    split
    · exact contDiffOn_const
    · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.contDiffOn.mul
        (hw.inner ℝ hw)
  have hwall (i : Fin 3) (x : Space3) (hx : radSq3 x = 1) : transverseFlux w i x = 0 := by
    unfold transverseFlux
    split <;> simp [hz x hx]
  have hper (i : Fin 3) (x : Space3) (_ : x ∈ PipeOpen) :
      transverseFlux w i (shiftZ Lz x) = transverseFlux w i x := by
    fin_cases i <;> simp [transverseFlux, hp x] <;> exact Or.inl rfl
  obtain ⟨hi, hzero⟩ := integrate_divergence (g := fun x => ∑ i, partial3 i (transverseFlux w i) x)
    hL hwall hper hc (fun _ _ => rfl)
  have hd (i : Fin 3) := (pipe_classical_partial_le_grad hL hw (fun x _ => hp x) i).1
  have he (i : Fin 3) : weakDerivPipe Lz i w =ᵐ[pipeMeasure Lz] partial3 i w := by
    refine weak_unique hL ?_ (hd i)
    rw [weakDerivPipe, dite_eq_left ⟨_, hd i⟩]
    exact (⟨_, hd i⟩ : ∃ g, HasWeakDerivPipe Lz i w g).choose_spec
  have hwi := (memLp_two_iff_integrable_sq_norm (hd 0).1.aestronglyMeasurable).mp (hd 0).1
  have hdi (i : Fin 3) := (memLp_two_iff_integrable_sq_norm
    (hd i).2.1.aestronglyMeasurable).mp (hd i).2.1
  have hle := integral_mono_ae (hwi.sub (integrable_finsetSum Finset.univ fun i _ => hdi i)) hi
    (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using transverseFlux_bound hw hx.1)
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hwi (integrable_finsetSum Finset.univ fun i _ => hdi i),
    integral_finsetSum _ (fun i _ => hdi i), hzero, sub_nonpos] at hle
  apply Real.le_sqrt_of_sq_le
  rw [normL2Pipe_sq_eq_integral (hd 0).1]
  refine hle.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [normL2Pipe_congr_ae (he i), normL2Pipe_sq_eq_integral (hd i).2.1]

end Smooth

/-- The zero-trace complex Sobolev estimate follows by simultaneous L² approximation
of the field and its three weak partial derivatives. -/
theorem viscous_poincare_complex {Lz : ℝ} {u : Space3 → Space3C}
    (hL : 0 < Lz) (hu : InH10Pipe Lz u) :
    normL2Pipe Lz u ≤ normGradL2Pipe Lz u := by
  let S : Set (Fin 3 → PipeVelocity Lz × PipeVelocity Lz) :=
    {p | ‖(p 0).1‖ ≤ Real.sqrt (∑ i, ‖(p i).2‖ ^ 2)}
  have hclosed : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  let p := fun i => (hu.1.1.toLp u, (hu.1.weak i).2.1.toLp (weakDerivPipe Lz i u))
  have hp : p ∈ S := by
    rw [← hclosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨w, hw, he⟩ := hu.2 ε hε
    have hd (i : Fin 3) := smooth_weak hL hw.1 i
    let q := fun i => ((hd i).1.toLp w, (hd i).2.1.toLp (partial3 i w))
    refine ⟨q, ?_, ?_⟩
    · have hz (x : Space3) (hx : radSq3 x = 1) : w x = 0 := by
        obtain ⟨r, hr, hzero⟩ := hw.2
        exact hzero x (by simpa [rad3, hx] using hr.le)
      have hbound : normL2Pipe Lz w ≤ normGradL2Pipe Lz w := by
        let := InnerProductSpace.rclikeToReal ℂ Space3C
        exact pipe_transverse_poincare hL hw.1.1.contDiffOn hw.1.2 hz
      have hn (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i w) =
          normL2Pipe Lz (partial3 i w) :=
        normL2Pipe_congr_ae (weak_unique hL ((hw.1.h1 hL).weak i) (hd i))
      unfold normGradL2Pipe at hbound
      simp_rw [hn] at hbound
      simpa only [S, mem_ofPred_eq, q, Lp.norm_toLp, normL2Pipe, normLpPipe] using hbound
    · rw [dist_comm]
      refine lt_of_le_of_lt ?_ he
      exact (dist_pi_le_iff (show 0 ≤ normH1Pipe Lz (u - w) from Real.sqrt_nonneg _)).mpr
        (fun i => test_distance hL hu.1 hw i)
  simpa only [S, mem_ofPred_eq, p, Lp.norm_toLp, normGradL2Pipe, normL2Pipe, normLpPipe] using hp

/-- The exponentially weighted fluctuation of a driven solution obeys the same
estimate in spacetime for every weight. -/
theorem viscous_poincare {Lz ν σ Tmax T : ℝ} {u₀ : Space3 → Space3} {u carrier : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (ht : T ∈ Ioo (0 : ℝ) Tmax) :
    timeL2 T (fun s => normL2Pipe Lz (fluctuation Lz σ s (u s))) ≤
      timeL2 T (fun s => normGradL2Pipe Lz (fluctuation Lz σ s (u s))) := by
  have hg := Driven.fluctuation_normGrad_continuousOn (μ := σ) hL hs ht.2
  have hm : MemLp (fun s => normGradL2Pipe Lz (fluctuation Lz σ s (u s))) 2
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (memLp_two_iff_integrable_sq_norm
      ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
      (((hg.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have hl := Driven.fluctuation_normL2_continuousOn (μ := σ) hL hs ht.2
  refine ENNReal.toReal_mono hm.eLpNorm_lt_top.ne (eLpNorm_mono_ae
    ((hl.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hsT
  have hst : s ∈ Ioo (0 : ℝ) Tmax := ⟨hsT.1, hsT.2.trans ht.2⟩
  obtain ⟨_, hper, _, _, hwall⟩ := hs.2.2.2.2.2.1 s hst.1 hst.2
  let w := fluctuation Lz σ s (u s)
  have hw : ContDiffOn ℝ ∞ w closedPipe :=
    (fluctuation_closed_smooth hL.le σ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hst, hx⟩
  rw [Real.norm_of_nonneg (show 0 ≤ normL2Pipe Lz w from ENNReal.toReal_nonneg),
    Real.norm_of_nonneg (show 0 ≤ normGradL2Pipe Lz w from Real.sqrt_nonneg _)]
  refine pipe_transverse_poincare hL hw ?_ ?_
  · intro x
    unfold w fluctuation nonZeroAxialR
    rw [hper x]
    rfl
  · intro x hx
    have he (z : ℝ) : u s (mkSpace3 (x 0) (x 1) z) = 0 := hwall _ hx
    simp [w, fluctuation, nonZeroAxialR, axialMeanR, hwall x hx, he]

end PipePoiseuille
