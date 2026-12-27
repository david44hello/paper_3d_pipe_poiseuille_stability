-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.PeriodicTests

/-!
# Linearity of the weak derivatives on the periodic pipe
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {F : Type} [NormedAddCommGroup F]

lemma pipe_continuous_l2 {f : Space3 → F} (hf : Continuous f) (Lz : ℝ) :
    MemLp f 2 (pipeMeasure Lz) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  let K := Metric.closedBall (0 : Space3) (Real.sqrt (1 + Lz ^ 2))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space3) (Real.sqrt (1 + Lz ^ 2))).bddAbove_image
    hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
  have hsub : x ∈ K := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    exact add_le_add hx.1.le (pow_le_pow_left₀ hx.2.1.le hx.2.2.le _)
  exact hC (mem_image_of_mem _ hsub)

variable [NormedSpace ℂ F] [CompleteSpace F] {u v g h : Space3 → F} {i : Fin 3}

omit [CompleteSpace F] in
lemma test_integrable (hu : MemLp u 2 (pipeMeasure Lz)) {φ : Space3 → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => φ x • u x) (pipeMeasure Lz) := by
  exact memLp_one_iff_integrable.mp ((pipe_continuous_l2 hφ Lz).smul hu)

lemma test_partial_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Continuous (partial3 i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

lemma HasWeakDerivPipe.add (hu : HasWeakDerivPipe Lz i u g)
    (hv : HasWeakDerivPipe Lz i v h) : HasWeakDerivPipe Lz i (u + v) (g + h) := by
  refine ⟨hu.1.add hv.1,hu.2.1.add hv.2.1,?_⟩
  intro φ hφ
  have hc := hφ.1.1.continuous
  have hd := test_partial_continuous hφ.1.1 i
  simp only [Pi.add_apply,smul_add]
  erw [integral_add (test_integrable hu.1 hd) (test_integrable hv.1 hd),
    integral_add (test_integrable hu.2.1 hc) (test_integrable hv.2.1 hc),
    hu.2.2 φ hφ,hv.2.2 φ hφ,neg_add]
  rfl

lemma HasWeakDerivPipe.smul (hu : HasWeakDerivPipe Lz i u g) (c : ℂ) :
    HasWeakDerivPipe Lz i (c • u) (c • g) := by
  refine ⟨hu.1.const_smul c,hu.2.1.const_smul c,?_⟩
  intro φ hφ
  simp only [Pi.smul_apply,smul_comm (_ : ℝ) c, integral_smul,hu.2.2 φ hφ,smul_neg]

lemma InH1Pipe.weak (hu : InH1Pipe Lz u) (i : Fin 3) :
    HasWeakDerivPipe Lz i u (weakDerivPipe Lz i u) := by
  rw [weakDerivPipe,dite_eq_left (hu.2 i)]
  exact (hu.2 i).choose_spec

lemma InH1Pipe.mix (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) (a b : ℂ) :
    InH1Pipe Lz (a • u + b • v) := by
  refine ⟨(hu.1.const_smul a).add (hv.1.const_smul b),fun j =>
    ⟨_,((hu.weak j).smul a).add ((hv.weak j).smul b)⟩⟩

lemma weak_mix (hL : 0 < Lz) (hu : InH1Pipe Lz u) (hv : InH1Pipe Lz v) (a b : ℂ) (j : Fin 3) :
    ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz j (a • u + b • v) x =
      a • weakDerivPipe Lz j u x + b • weakDerivPipe Lz j v x :=
  weak_unique hL ((hu.mix hv a b).weak j) (((hu.weak j).smul a).add ((hv.weak j).smul b))

lemma InH1Pipe.congr (hu : InH1Pipe Lz u) (he : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) :
    InH1Pipe Lz v := by
  have hv := hu.1.ae_eq he
  refine ⟨hv,fun j => ⟨_,hv,(hu.weak j).2.1,?_⟩⟩
  intro φ hφ
  rw [← (hu.weak j).2.2 φ hφ]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

lemma InH2Pipe.mix (hL : 0 < Lz) (hu : InH2Pipe Lz u) (hv : InH2Pipe Lz v) (a b : ℂ) :
    InH2Pipe Lz (a • u + b • v) := by
  refine ⟨hu.1.mix hv.1 a b,fun j => ((hu.2 j).mix (hv.2 j) a b).congr ?_⟩
  exact (weak_mix hL hu.1 hv.1 a b j).mono fun _ hx => hx.symm

end PipePoiseuille
