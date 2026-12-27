-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.MeanEquation
public import PipePoiseuille.Defs.Disk
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Disk dissipation for the zero modes in Section 5

One argument includes both orders of the streak, the roll and its time
derivative. The nonlinear terms enter before absorption. The endpoint
passage imposes no extra compatibility on the initial trace.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology

private lemma disk_quadratic {x D ν : ℝ} (hn : 0 < ν) :
    x * D ≤ ν / 4 * D ^ 2 + (ν ^ (-(1 / 2 : ℝ)) * x) ^ 2 := by
  have hs : (ν ^ (-(1 / 2 : ℝ))) ^ 2 = ν⁻¹ := by
    rw [← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn.le]
    norm_num [Real.rpow_neg_one]
  rw [mul_pow, hs]
  field_simp
  nlinarith only [sq_nonneg (ν * D - 2 * x)]

private lemma disk_loss {ν c K R F E : ℝ} (w : DiskSample ν c)
    (hn : 0 < ν) (hc : 0 ≤ c) (hLam : 4 * c ≤ lambda1Disk) (hk : 1 ≤ K)
    (hr : 0 ≤ R) (hf : 0 ≤ F) (he : 0 ≤ E) (hsmall : 8 * K ^ 3 * R ≤ ν)
    (hi : w.inputs K F R E)
    (heq : w.dt + ν • w.diffusion - (c * ν) • w.base = w.source + (w.nonlinear + w.skew + w.feedback)) :
    w.final ^ 2 + ν * w.D ^ 2 ≤ 2 * w.initial ^ 2 + 4 * K ^ 4 *
      (ν ^ (-(1 / 2 : ℝ)) * F + ν⁻¹ * R * E) ^ 2 := by
  obtain ⟨hT,hF,hN,hB,h4⟩ := hi
  obtain ⟨hd,hT4⟩ := w.nonneg
  have hk0 := zero_le_one.trans hk
  have h₀ := congrArg (fun x => inner ℝ x w.test) heq
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, w.time_parts, w.space_parts,
    w.cancellation] at h₀
  have hshift : c * ν * inner ℝ w.base w.test ≤ ν / 4 * w.D ^ 2 := by
    have h : 4 * c * inner ℝ w.base w.test ≤ w.D ^ 2 := by
      rcases le_total 0 (inner ℝ w.base w.test) with h|h
      · exact (mul_le_mul_of_nonneg_right hLam h).trans w.poincare
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left h hn.le]
  have hfeed : inner ℝ w.feedback w.test ≤ ν / 4 * w.D ^ 2 := by
    have h1 := hB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT4 h4 2) (by positivity))
    linarith only [h1, mul_le_mul_of_nonneg_right hsmall (sq_nonneg w.D), mul_nonneg hn.le (sq_nonneg w.D)]
  have h2 := (real_inner_le_norm _ _).trans (mul_le_mul hF hT (norm_nonneg _) (by positivity))
  have h3 := (real_inner_le_norm _ _).trans (mul_le_mul hN hT (norm_nonneg _) (by positivity))
  have hy := disk_quadratic (D := w.D) (x := K ^ 2 * (F + ν ^ (-(1 / 2 : ℝ)) * R * E)) hn
  have hhalf : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) = ν⁻¹ := by
    rw [← Real.rpow_add hn]; norm_num [Real.rpow_neg_one]
  have hid : ν ^ (-(1 / 2 : ℝ)) * (K ^ 2 * (F + ν ^ (-(1 / 2 : ℝ)) * R * E)) =
      K ^ 2 * (ν ^ (-(1 / 2 : ℝ)) * F + ν⁻¹ * R * E) := by rw [← hhalf]; ring
  rw [hid] at hy
  linarith only [h₀, hshift, hfeed, h2, h3, hy, sq_nonneg w.final]

private lemma disk_absorption {K ν a F R E : ℝ}
    (hn : 0 < ν) (hk : 1 ≤ K) (ha : 0 ≤ a) (hr : 0 ≤ R) (hf : 0 ≤ F) (he : 0 ≤ E)
    (hs : 8 * K ^ 3 * R ≤ ν)
    (h : E ^ 2 ≤ 2 * K ^ 2 * (4 * (K * a) ^ 2 +
      8 * K ^ 4 * (ν ^ (-(1 / 2 : ℝ)) * F + ν⁻¹ * R * E) ^ 2)) :
    E ≤ 8 * K ^ 3 * (a + ν ^ (-(1 / 2 : ℝ)) * F) := by
  have hk0 := zero_le_one.trans hk
  let P := ν ^ (-(1 / 2 : ℝ)) * F + ν⁻¹ * R * E
  have hp : 0 ≤ P := by unfold P; positivity
  have h₁ : E ≤ 4 * K ^ 3 * (a + P) := by
    have h₂ : K ^ 4 * a ^ 2 ≤ K ^ 6 * a ^ 2 := by gcongr; norm_num
    apply (sq_le_sq₀ he (by positivity)).mp
    change E ^ 2 ≤ 2 * K ^ 2 * (4 * (K * a) ^ 2 + 8 * K ^ 4 * P ^ 2) at h
    linarith only [h, h₂, show 0 ≤ K ^ 6 * a ^ 2 by positivity, show 0 ≤ K ^ 6 * a * P by positivity]
  have h₃ : 8 * K ^ 3 * (ν⁻¹ * R * E) ≤ E := by
    have h₄ : 8 * K ^ 3 * R / ν ≤ 1 := (div_le_one hn).mpr hs
    exact ((by ring : 8 * K ^ 3 * (ν⁻¹ * R * E) = 8 * K ^ 3 * R / ν * E).le).trans
      (mul_le_of_le_one_left he h₄)
  unfold P at h₁
  linarith only [h₁,h₃]

theorem disk_dissipation {law : DiskLaw} {K ν c a F R E : ℝ}
    (hn : 0 < ν) (hc : 0 ≤ c) (hLam : 4 * c ≤ lambda1Disk) (hk : 1 ≤ K)
    (ha : 0 ≤ a) (hr : 0 ≤ R) (hf : 0 ≤ F) (he : 0 ≤ E) (hs : 8 * K ^ 3 * R ≤ ν)
    (data : DiskTests law K ν c a F R E) (heq : DiskEquation law ν c) : E ≤ 8 * K ^ 3 * (a + ν ^ (-(1 / 2 : ℝ)) * F) := by
  obtain ⟨s,t,A,Z,hsA,htZ,hy,h⟩ := data
  obtain ⟨i,hi,hi',hsi⟩ := h s (by simp)
  obtain ⟨k,hk',hk'',htk⟩ := h t (by simp)
  let P := 4 * K ^ 4 * (ν ^ (-(1 / 2 : ℝ)) * F + ν⁻¹ * R * E) ^ 2
  have hA : A ≤ 2 * i + P := by
    apply le_of_tendsto_of_tendsto' hsA ((hi'.const_mul 2).add_const P)
    intro j
    exact (le_add_of_nonneg_right (mul_nonneg hn.le (sq_nonneg _))).trans
      (disk_loss (s j) hn hc hLam hk hr hf he hs (hsi j).2 (heq (hsi j).1))
  have hZ : ν * Z ≤ 2 * k + P := by
    apply le_of_tendsto_of_tendsto' (htZ.const_mul ν) ((hk''.const_mul 2).add_const P)
    intro j
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      (disk_loss (t j) hn hc hLam hk hr hf he hs (htk j).2 (heq (htk j).1))
  apply disk_absorption hn hk ha hr hf he hs
  refine hy.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold P at hA hZ
  linarith only [hA,hZ,hi,hk']

end PipePoiseuille
