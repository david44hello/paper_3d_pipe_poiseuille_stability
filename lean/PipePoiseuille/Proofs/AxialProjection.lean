-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Axial orthogonality on the physical pipe

Separate Lebesgue volume into horizontal coordinates and the axial
coordinate. Fubini reduces orthogonality to the vanishing integral
of a fluctuation over one period.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology

abbrev Horizontal := Fin 2 → ℝ
def splitDisk : Set Horizontal := {x | x 0 ^ 2 + x 1 ^ 2 < 1}

def assemble : Horizontal × ℝ ≃ᵐ Space3 :=
  (MeasurableEquiv.prodComm : Horizontal × ℝ ≃ᵐ ℝ × Horizontal).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

lemma assemble_point (x : Horizontal) (z : ℝ) :
    assemble (x,z) = mkSpace3 (x 0) (x 1) z := by
  ext i
  fin_cases i <;> rfl

lemma assemble_preserving : MeasurePreserving assemble := by
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : Horizontal × ℝ ≃ᵐ ℝ × Horizontal) :=
    Measure.measurePreserving_swap
  have hi := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm _
  have hl := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm _
  exact hs.trans (hi.trans hl)

lemma pipe_preserving (Lz : ℝ) :
    MeasurePreserving assemble ((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)))
      (pipeMeasure Lz) := by
  have he : assemble ⁻¹' (PipeFund Lz) = splitDisk ×ˢ Ioo 0 Lz := by
    ext ⟨x,z⟩
    change assemble (x,z) ∈ PipeFund Lz ↔ _
    rw [assemble_point]
    rfl
  rw [Measure.prod_restrict, ← he]
  exact assemble_preserving.restrict_preimage_emb assemble.measurableEmbedding _

lemma pipe_finite (Lz : ℝ) : IsFiniteMeasure (pipeMeasure Lz) := by
  let R := Real.sqrt (1 + Lz ^ 2)
  have hsub : PipeFund Lz ⊆ Metric.closedBall (0 : Space3) R := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    exact add_le_add hx.1.le (pow_le_pow_left₀ hx.2.1.le hx.2.2.le _)
  exact ⟨by
    rw [pipeMeasure, Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top⟩

/-- Orthogonality of the constant and oscillating axial projections
in spatial L². -/
def MeanOrthogonal (Lz : ℝ) : Prop :=
  ∀ (v : Space3 → Space3) (p q : Lp Space3 2 (pipeMeasure Lz)),
    (∀ᵐ x ∂pipeMeasure Lz, p x = v x ∧ q x = nonZeroAxialR Lz v x) →
    inner ℝ (p - q) q = 0

theorem mean_orthogonal {Lz : ℝ} (hL : 0 < Lz) : MeanOrthogonal Lz := by
  intro v p q he
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hi : Integrable v (pipeMeasure Lz) :=
    ((Lp.memLp p).integrable (by norm_num)).congr (he.mono fun x hx => hx.1)
  have hp := pipe_preserving Lz
  have hv := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  let f := fun x => inner ℝ ((p - q) x) (q x)
  have hf : Integrable f (pipeMeasure Lz) := L2.integrable_inner (p - q) q
  have hfi := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hwork : ∀ᵐ x ∂pipeMeasure Lz,
      f x = inner ℝ (axialMeanR Lz v x) (v x - axialMeanR Lz v x) := by
    filter_upwards [he,Lp.coeFn_sub p q] with x hx hd
    simp only [f,hd, Pi.sub_apply, hx.1, hx.2, nonZeroAxialR, sub_sub_cancel]
  have hw := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hwork)
  rw [L2.inner_def, ← hp.integral_comp assemble.measurableEmbedding f]
  change (∫ x, (f ∘ assemble) x ∂_) = 0
  rw [integral_prod _ hfi]
  apply integral_eq_zero_of_ae
  filter_upwards [hv.prod_right_ae, hw] with x hx hy
  let g := fun z : ℝ => v (mkSpace3 (x 0) (x 1) z)
  let b : Space3 := Lz⁻¹ • ∫ z in Ioo 0 Lz, g z
  have hg : IntegrableOn g (Ioo 0 Lz) := by
    simpa only [IntegrableOn,g,Function.comp_apply,assemble_point] using hx
  have hb : IntegrableOn (fun _ : ℝ => b) (Ioo 0 Lz) := integrableOn_const (by simp)
  have hzero : (∫ z in Ioo 0 Lz, g z - b) = 0 := by
    rw [integral_sub hg hb, setIntegral_const]
    simp only [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
    unfold b
    rw [smul_inv_smul₀ hL.ne',sub_self]
  calc
    _ = ∫ z in Ioo 0 Lz, inner ℝ b (g z - b) := by
      apply integral_congr_ae
      filter_upwards [hy] with z hz
      simp only [Function.comp_apply]
      rw [hz,assemble_point]
      rfl
    _ = 0 := by
      erw [integral_inner (hg.sub hb) b]
      change inner ℝ b (∫ z in Ioo 0 Lz, g z - b) = 0
      rw [hzero,inner_zero_right]

end PipePoiseuille
