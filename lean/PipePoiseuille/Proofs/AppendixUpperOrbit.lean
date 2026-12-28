-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixUpperPowers
public import PipePoiseuille.Proofs.HeatFlow
public import PipePoiseuille.Proofs.HeatSlices
public import PipePoiseuille.Proofs.LiftPairing

/-!
# Restriction of the complex orbit norms to a physical solution

Agreement is needed only almost everywhere on the open observation
interval. Equality of the norms at time zero follows by continuity.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace AppendixUpper
open MeasureTheory Set AppendixTest

variable {Lz ν σ T Tmax : ℝ} {F u : RealFlow} {u₀ : Space3 → Space3}
  {P : ℝ → Space3 → ℝ} {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)}

/-- Equality of the complex and physical representatives on the time interval. -/
def RepresentsOn (Lz T : ℝ) (X : TimeL2 (PipeVelocity Lz)) (v : RealFlow) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ᵐ x ∂pipeMeasure Lz, X t x = realToComplex (v t x)

private lemma slice_norm {X : PipeVelocity Lz} {v : Space3 → Space3}
    (he : ∀ᵐ x ∂pipeMeasure Lz, X x = realToComplex (v x)) :
    ‖X‖ = normL2Pipe Lz v := by
  let p : Space3C →L[ℝ] Space3 :=
    ({ toFun := fun z => mkSpace3 (z 0).re (z 1).re (z 2).re
       map_add' := fun a b => by ext i; fin_cases i <;> simp [mkSpace3]
       map_smul' := fun r a => by ext i; fin_cases i <;> simp [mkSpace3] } :
      Space3C →ₗ[ℝ] Space3).toContinuousLinearMap
  have hv : MemLp v 2 (pipeMeasure Lz) := by
    refine (p.comp_memLp' (Lp.memLp X)).ae_eq ?_
    filter_upwards [he] with x hx
    change p (X x) = v x
    rw [hx]
    change mkSpace3 _ _ _ = v x
    ext i
    fin_cases i <;> simp [mkSpace3, realToComplex, mkSpace3C]
  exact (pipe_norm_ae he).trans (real_to_complex_normL2 hv)

theorem force_of_slices (hh : RepresentsOn Lz T H (weightedForce Lz σ F)) :
    MemLp (fun t => normL2Pipe Lz (weightedForce Lz σ F t)) 2
        (volume.restrict (Ioo (0 : ℝ) T)) ∧ HtimeL2 Lz σ F T ≤ ‖H‖ := by
  have he : (fun t => ‖H t‖) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t => normL2Pipe Lz (weightedForce Lz σ F t) := by
    filter_upwards [hh] with t ht using slice_norm ht
  refine ⟨((Lp.memLp H).norm.restrict _).ae_eq he, ?_⟩
  have hloc : HtimeL2 Lz σ F T = localNorm T H :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae he.symm)
  exact hloc.le.trans (localNorm_le T H)

theorem initial_of_slices (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (ht : T ∈ Ioo (0 : ℝ) Tmax) (ho : ForcedOrbit Lz ν σ T V U H)
    (hu : RepresentsOn Lz T U (fun t => fluctuation Lz σ t (u t))) :
    ‖V 0‖ ≤ normH1Pipe Lz u₀ := by
  have he : (fun t => ‖V t‖) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun t => normL2Pipe Lz (fluctuation Lz σ t (u t)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hu,ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ho.2.2.2]
      with t hx htm hrep
    rw [(hrep.2 htm.1).1]
    exact slice_norm hx
  have heq := Measure.eqOn_Icc_of_ae_eq volume ht.1.ne he
    (ho.1.norm.mono Icc_subset_Ici_self) (fluctuation_normL2_continuousOn hL hs ht.2)
  exact (heq (left_mem_Icc.mpr ht.1.le)).le.trans
    ((normL2Pipe_le_normH1Pipe _).trans (h1_initial hL hs))

private lemma slice_grad {X : PipeVelocity Lz} {v : Space3 → Space3}
    (hv : InH1Pipe Lz v) (hL : 0 < Lz)
    (he : ∀ᵐ x ∂pipeMeasure Lz, X x = realToComplex (v x)) :
    normGradL2Pipe Lz X = normGradL2Pipe Lz v := by
  unfold normGradL2Pipe
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weak_derivative_ae i he, norm_congr ((real_to_complex_H1 hL hv).2 i),
    real_to_complex_normL2 (real_weak hv i).2.1]

private lemma interval_le_halfLine {f g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))))
    (he : f =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] g) :
    timeL2 T f ≤ (eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ)))).toReal := by
  unfold timeL2 timeLp
  rw [eLpNorm_congr_ae he]
  exact ENNReal.toReal_mono hg.ne
    (eLpNorm_mono_measure g (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))

theorem gradient_of_slices (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hu : RepresentsOn Lz T U (fun t => fluctuation Lz σ t (u t)))
    (hg : MemLp (fun t => normGradL2Pipe Lz (U t)) 2 (volume.restrict (Ioi (0 : ℝ)))) :
    gradTimeL2 Lz σ u T ≤ (eLpNorm (fun t => normGradL2Pipe Lz (U t)) 2
      (volume.restrict (Ioi (0 : ℝ)))).toReal := by
  apply interval_le_halfLine hg
  filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with t hx htm
  have hv := (hs.2.1 t htm.1.le (htm.2.trans ht.2)).1.1
  have hp : InH1Pipe Lz (nonZeroAxialR Lz (u t)) :=
    ⟨(nonZeroAxialR_memLp_and_norm_le hL hv.1).1,
      fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hv i⟩⟩
  have hw : InH1Pipe Lz (fluctuation Lz σ t (u t)) :=
    ⟨hp.1.const_smul (Real.exp (σ * t)), fun i =>
      ⟨_,hasWeakDerivPipe_smul (Real.exp (σ * t)) (real_weak hp i)⟩⟩
  exact (slice_grad hw hL hx).symm

private lemma slice_moment {X : PipeVelocity Lz} {v : Space3 → Space3}
    (he : ∀ᵐ x ∂pipeMeasure Lz, X x = realToComplex (v x)) :
    normL2Pipe Lz (WfieldR v) = normL2Pipe Lz (WfieldC X) := by
  obtain ⟨A,hA⟩ := lift_map Lz
  have ha := hA X _ he
  rw [← pipe_norm_ae (hA X X (ae_of_all _ fun _ => rfl))]
  rw [Lp.norm_def]
  unfold normL2Pipe normLpPipe
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_ (Lp.aestronglyMeasurable _) ?_)
  · have hc : AEStronglyMeasurable (fun x => (A X x).re) (pipeMeasure Lz) :=
      Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    apply hc.congr
    filter_upwards [ha] with x hx
    rw [hx]
    simp [WfieldC, WfieldR, realToComplex, mkSpace3C]
  · filter_upwards [ha] with x hx
    rw [hx]
    simp only [WfieldR,WfieldC,realToComplex,mkSpace3C,WithLp.equiv_symm_apply,
      PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.norm_real]

theorem moment_of_slices
    (hu : RepresentsOn Lz T U (fun t => fluctuation Lz σ t (u t)))
    (hw : MemLp (fun t => normL2Pipe Lz (WfieldC (U t))) 2
      (volume.restrict (Ioi (0 : ℝ)))) :
    WtimeL2 Lz σ u T ≤ (eLpNorm (fun t => normL2Pipe Lz (WfieldC (U t))) 2
      (volume.restrict (Ioi (0 : ℝ)))).toReal := by
  apply interval_le_halfLine hw
  filter_upwards [hu] with t hx using slice_moment hx

theorem moment_of_radial (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hu : RepresentsOn Lz T U (fun t => fluctuation Lz σ t (u t)))
    {R : TimeL2 (PipeScalar Lz)}
    (hr : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, R t x = compR_C (U t) x) :
    WtimeL2 Lz σ u T ≤ ‖R‖ := by
  obtain ⟨A,hA⟩ := lift_map Lz
  obtain ⟨B,hB⟩ := radial_map Lz
  refine le_trans ?_ (localNorm_le T R)
  unfold WtimeL2 localNorm timeL2 timeLp
  refine ENNReal.toReal_mono ((Lp.memLp R).norm.restrict _).ne
    (eLpNorm_mono_ae (fluctuation_W_memLp (μ := σ) hL hs ht.2).aestronglyMeasurable ?_)
  filter_upwards [hu,ae_restrict_of_ae hr] with t hx hrx
  rw [norm_norm, slice_moment hx,
    ← pipe_norm_ae (hA (U t) (U t) (ae_of_all _ fun _ => rfl)), norm_norm, pipe_norm_ae hrx,
    ← pipe_norm_ae (hB (U t) (U t) (ae_of_all _ fun _ => rfl))]
  exact lift_le hA hB _

end AppendixUpper
end PipePoiseuille
