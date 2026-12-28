-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenDefs
public import PipePoiseuille.Proofs.HeatFlow

/-! Zero data and the zero carrier, including their weak and classical derivatives. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


namespace Driven
lemma zero_h1 {Lz : ℝ} (hL : 0 < Lz) : normH1Pipe Lz (0 : Space3 → Space3) = 0 := by
  have hz (i : Fin 3) : HasWeakDerivPipe Lz i (0 : Space3 → Space3) 0 := by
    exact ⟨MemLp.zero, MemLp.zero, fun _ _ => by simp⟩
  have hd (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i (0 : Space3 → Space3)) = 0 := by
    rw [normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL (hz i))]
    simp [normL2Pipe, normLpPipe]
  simp [normH1Pipe, normGradL2Pipe, hd]
  simp [normL2Pipe, normLpPipe]

lemma zero_force (Lz μ : ℝ) : forcingField Lz μ 0 = 0 := by
  funext t x
  simp [forcingField, nonZeroAxialR, axialMeanR, weightedConvection, advect3R]

lemma zero_jets (Lz μ T : ℝ) :
    jetSlices Lz T (forcingField Lz μ 0) 0 0 := by
  rw [zero_force]
  filter_upwards [Lp.coeFn_zero (PipeJet Lz) 2 (volume : Measure ℝ),
    Lp.coeFn_zero (PipeSlice Lz) 2 (volume : Measure ℝ)] with t ht hd
  rw [ht, hd]
  split
  · constructor
    · intro i
      filter_upwards [Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x hx
      change (0 : PipeSlice Lz) x = _
      rw [hx]
      have hz (j : Fin 3) : partial3 j (0 : Space3 → Space3) = 0 := by
        funext y; simp [partial3]
      rcases i with _ | ⟨i, _ | j⟩ <;> simp [jetField, hz]
    · filter_upwards [Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x hx
      change (0 : PipeSlice Lz) x = _
      rw [hx]
      simp
  · exact ⟨rfl,rfl⟩

lemma zero_repr (Lz : ℝ) :
    ∀ᵐ t : ℝ, ∀ h : H2Data Lz, (∀ i, ∀ᵐ x ∂pipeMeasure Lz,
      h i x = -realToComplex ((0 : TimeL2 (PipeJet Lz)) t i x)) → JetData Lz h := by
  filter_upwards [Lp.coeFn_zero (PipeJet Lz) 2 (volume : Measure ℝ)] with t ht h hh
  have hz : h = 0 := by
    ext i : 1
    apply Lp.ext
    filter_upwards [hh i,Lp.coeFn_zero Space3C 2 (pipeMeasure Lz),Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x h₁ h₂ h₃
    rw [h₁,ht]
    change -realToComplex ((0 : PipeSlice Lz) x) = (0 : PipeVelocity Lz) x
    rw [h₂,h₃]
    ext c
    fin_cases c <;> simp [realToComplex,mkSpace3C]
  rw [hz]
  exact (jetSpace Lz).zero_mem

lemma zero_smooth (Tmax : ℝ) : CarrierSmooth Tmax 0 := contDiffOn_const

lemma joint_sqrt_bound {ν x y : ℝ} (hn : 0 < ν) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x^2 + ν*y^2) ≤ x + ν ^ (1/2:ℝ) * y ∧
    Real.sqrt (2*(x^2 + ν*y^2)) ≤ 2 * (x + ν ^ (1/2:ℝ) * y) := by
  have hs : (ν ^ (1/2:ℝ))^2 = ν := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hn.le]
  have hm : x^2 + ν*y^2 ≤ (x + ν ^ (1/2:ℝ) * y)^2 := by
    rw [add_sq, mul_pow, hs]
    linarith only [show 0 ≤ 2*x*(ν ^ (1/2:ℝ)*y) by positivity]
  exact ⟨Real.sqrt_le_iff.mpr ⟨by positivity,hm⟩, Real.sqrt_le_iff.mpr ⟨by positivity,
    by rw [mul_pow]; linarith only [hm, sq_nonneg (x+ν^(1/2:ℝ)*y)]⟩⟩

end Driven
end PipePoiseuille
