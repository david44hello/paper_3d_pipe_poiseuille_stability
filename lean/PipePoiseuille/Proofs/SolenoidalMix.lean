-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.WeakLinearity

/-!
# The solenoidal zero-mean space is complex linear
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {u v : Space3 → Space3C}

lemma pipe_inner_integrable (hu : MemLp u 2 (pipeMeasure Lz)) (hv : MemLp v 2 (pipeMeasure Lz)) :
    Integrable (fun x => inner ℂ (u x) (v x)) (pipeMeasure Lz) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hu.toLp _) (hv.toLp _)).congr
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  rw [hx,hy]

lemma gradient_continuous {φ : Space3 → ℂ} (hc : ContDiff ℝ ∞ φ) :
    Continuous (grad3C φ) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi (fun i => test_partial_continuous hc i))

lemma IsSolenoidalPipeC.mix (hu : IsSolenoidalPipeC Lz u) (hv : IsSolenoidalPipeC Lz v)
    (a b : ℂ) : IsSolenoidalPipeC Lz (a • u + b • v) := by
  refine ⟨(hu.1.const_smul a).add (hv.1.const_smul b),fun φ hφ => ?_⟩
  have hm := pipe_continuous_l2 (gradient_continuous hφ.1) Lz
  have hi := (pipe_inner_integrable hu.1 hm).const_mul (star a)
  have hj := (pipe_inner_integrable hv.1 hm).const_mul (star b)
  simp only [Pi.add_apply,Pi.smul_apply,inner_add_left,inner_smul_left]
  erw [integral_add hi hj,integral_const_mul,integral_const_mul]
  simp only [pipeMeasure,hu.2 φ hφ,hv.2 φ hφ,mul_zero,add_zero]

lemma pipe_slice_ae (hu : MemLp u 2 (pipeMeasure Lz)) :
    ∀ᵐ x ∂pipeMeasure Lz,
      IntegrableOn (fun z => u (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hi := hu.integrable (by norm_num)
  have hp := pipe_preserving Lz
  have hh := ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi).prod_right_ae
  have hx : ∀ᵐ p ∂(volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)),
      IntegrableOn (fun z => u (mkSpace3 (assemble p 0) (assemble p 1) z)) (Ioo 0 Lz) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with p h
    rcases p with ⟨x,z⟩
    rw [assemble_point]
    change IntegrableOn (fun y => u (mkSpace3 (x 0) (x 1) y)) (Ioo 0 Lz)
    simpa only [IntegrableOn,Function.comp_apply,assemble_point] using h
  simpa only [MeasurableEquiv.apply_symm_apply] using (hp.symm assemble).quasiMeasurePreserving.ae hx

lemma axial_mix (hu : MemLp u 2 (pipeMeasure Lz)) (hv : MemLp v 2 (pipeMeasure Lz))
    (a b : ℂ) : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (a • u + b • v) x =
      a • axialMeanC Lz u x + b • axialMeanC Lz v x := by
  filter_upwards [pipe_slice_ae hu,pipe_slice_ae hv] with x hx hy
  simp only [axialMeanC,Pi.add_apply,Pi.smul_apply]
  erw [integral_add (hx.smul a) (hy.smul b)]
  simp only [Pi.smul_apply,integral_smul,smul_add,
    smul_comm (Lz⁻¹) a, smul_comm (Lz⁻¹) b]

lemma InHPipeC.mix (hu : InHPipeC Lz u) (hv : InHPipeC Lz v) (a b : ℂ) :
    InHPipeC Lz (a • u + b • v) := by
  refine ⟨hu.1.mix hv.1 a b,?_⟩
  filter_upwards [hu.2,hv.2,axial_mix hu.1.1 hv.1.1 a b] with x hx hy hz
  rw [hz,hx,hy,smul_zero,smul_zero,add_zero]

end PipePoiseuille
