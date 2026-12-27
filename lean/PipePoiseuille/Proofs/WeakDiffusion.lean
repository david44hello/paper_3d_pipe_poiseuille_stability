-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.BilinearTest
public import PipePoiseuille.Proofs.ShearFlux
public import PipePoiseuille.Proofs.ModeTypes

/-!
# Weak diffusion and axial drift on the periodic pipe
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {u : Space3 → Space3C}

lemma l2_real_dot {v : Space3 → Space3C} (hu : MemLp u 2 (pipeMeasure Lz))
    (hv : MemLp v 2 (pipeMeasure Lz)) :
    Integrable (fun x => inner ℝ (u x) (v x)) (pipeMeasure Lz) :=
  bilin_integrable (innerSL ℝ) hu hv

lemma pipe_square {v : Space3 → Space3C} (hv : MemLp v 2 (pipeMeasure Lz)) :
    (∫ x, inner ℝ (v x) (v x) ∂pipeMeasure Lz) = normL2Pipe Lz v ^ 2 := by
  rw [← pipe_norm_ae hv.coeFn_toLp,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

theorem weak_diffusion (hL : 0 < Lz) (hu : InDomainLnu Lz u) :
    PipePairing Lz u (weakLapPipe Lz u) (-(normGradL2Pipe Lz u ^ 2)) := by
  have hi (i) := l2_real_dot hu.1.1.1 ((hu.1.2 i).weak i).2.1
  have he (i) : (∫ x, inner ℝ (u x) (weakDerivPipe Lz i (weakDerivPipe Lz i u) x) ∂pipeMeasure Lz)
      = -(normL2Pipe Lz (weakDerivPipe Lz i u) ^ 2) := by
    rw [← pipe_square (hu.1.2 i).1]
    exact eq_neg_of_add_eq_zero_left (weak_pair hL (innerSL ℝ) hu.2.1 ((hu.1.2 i).weak i))
  simp only [PipePairing,weakLapPipe,inner_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),normGradL2Pipe,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => he i

lemma base_product_l2 (hu : MemLp u 2 (pipeMeasure Lz)) :
    MemLp (poiseuilleV • u) 2 (pipeMeasure Lz) := by
  apply hu.of_le (base_smooth.continuous.aestronglyMeasurable.smul hu.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
  have h₀ : 0 ≤ poiseuilleV x := sub_nonneg.mpr hx.1.le
  have h₁ : poiseuilleV x ≤ 1 := sub_le_self _ (by unfold radSq3; positivity)
  change ‖poiseuilleV x • u x‖ ≤ ‖u x‖
  rw [norm_smul,Real.norm_of_nonneg h₀]
  exact mul_le_of_le_one_left (norm_nonneg _) h₁

lemma weak_base_product (hu : InH1Pipe Lz u) :
    HasWeakDerivPipe Lz 2 (poiseuilleV • u) (poiseuilleV • weakDerivPipe Lz 2 u) := by
  refine ⟨base_product_l2 hu.1,base_product_l2 (hu.weak 2).2.1,?_⟩
  intro φ hφ
  obtain ⟨⟨hc,hp⟩,r,hr,hw⟩ := hφ
  have ht : IsSmoothPeriodicPipeTest Lz (poiseuilleV * φ) := by
    refine ⟨⟨base_smooth.mul hc,fun x => ?_⟩,r,hr,fun x hx => ?_⟩
    · simp only [Pi.mul_apply,hp x]
      rfl
    simp [hw x hx]
  have hd (x : Space3) : partial3 2 (poiseuilleV * φ) x = partial3 2 φ x * poiseuilleV x := by
    have h := ((base_smooth.differentiable (by simp) x).hasFDerivAt.mul
      (hc.differentiable (by simp) x).hasFDerivAt).fderiv
    have hz : fderiv ℝ poiseuilleV x (basis3 2) = 0 := by
      simpa [coordH,partial3] using base_partial 2 x
    unfold partial3
    erw [h]
    simp [smul_apply,hz,mul_comm]
  have he := (hu.weak 2).2.2 _ ht
  simp only [hd,Pi.mul_apply,mul_smul,smul_comm (poiseuilleV _) (φ _)] at he
  exact he

theorem weak_axial (hL : 0 < Lz) (hu : InDomainLnu Lz u) :
    PipePairing Lz u (fun x => (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x) 0 := by
  let v := weakDerivPipe Lz 2 u
  have h : (∫ x, inner ℝ (u x) (poiseuilleV x • v x) ∂pipeMeasure Lz) +
      (∫ x, inner ℝ (v x) (poiseuilleV x • u x) ∂pipeMeasure Lz) = 0 :=
    weak_pair hL (innerSL ℝ) hu.2.1 (weak_base_product hu.1.1)
  have he (x : Space3) : inner ℝ (v x) (poiseuilleV x • u x) = inner ℝ (u x) (poiseuilleV x • v x) := by
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm]
  simp_rw [he] at h
  simp only [PipePairing,Complex.coe_smul]
  exact ⟨l2_real_dot hu.1.1.1 (base_product_l2 (hu.1.2 2).1),show
    (∫ x, inner ℝ (u x) (poiseuilleV x • v x) ∂pipeMeasure Lz) = 0 by linarith only [h]⟩

end PipePoiseuille
