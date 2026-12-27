-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.KineticEquation
public import PipePoiseuille.Defs.Energy

/-!
# Integrated kinetic energy on the pipe

Testing on intervals starting after zero also covers the time derivative
when it has no boundary compatibility at time zero. Passing to the limit
uses only the initial L² trace and the integrated dissipation.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology

theorem kinetic_identity {ν μ : ℝ} (w : KineticSlab ν μ)
    (he : w.dt - ν • w.lap + w.adv + w.gradP = μ • w.v + (2 : ℝ) • w.lift + w.h)
    (htime : inner ℝ w.dt w.v = (w.final ^ 2 - w.initial ^ 2) / 2)
    (hskew : inner ℝ w.adv w.v = 0)
    (hlap : inner ℝ w.lap w.v = -‖w.G‖ ^ 2) (hgrad : inner ℝ w.gradP w.v = 0) :
    (w.final ^ 2 - w.initial ^ 2) / 2 + ν * ‖w.G‖ ^ 2 =
      μ * ‖w.v‖ ^ 2 + 2 * inner ℝ w.lift w.v + inner ℝ w.h w.v := by
  have ht := congrArg (fun x => inner ℝ x w.v) he
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, htime, hlap,
    hskew, hgrad, real_inner_self_eq_norm_sq] at ht
  linarith only [ht]

theorem kinetic_energy {law : ℝ → ℝ → SlabLaw} {factor : Option ℝ} {C ν μ a V B H Y : ℝ} (hn : 0 < ν) (hm : 0 ≤ μ)
    (hb : 0 ≤ B) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (data : KineticData law factor C ν μ a V B H Y) (he : KineticEquation law ν μ)
    (hw : ∀ D ∈ factor, ∀ i f v d l a r q h G, law i f v d l a r q h G → inner ℝ r v ≤ D * B)
    (hw₀ : factor = none → ∀ i f v d l a r q h G, law i f v d l a r q h G →
      inner ℝ r v ≤ (1 / 2 : ℝ) * slabRZNorm v ^ 2) :
    Y ≤ C * (a ^ 2 + μ * V ^ 2 + B + H * V) := by
  obtain ⟨K,s,t,A,Z,hK,hc,hL,hs,ht,hy,h⟩ := data
  have hk := zero_le_one.trans hK
  have hbound (w : ℕ → KineticSlab ν μ) (hm' : w ∈ ({s,t} : Set _)) :
      ∃ i : ℝ, i ≤ K ^ 2 * a ^ 2 ∧ Tendsto (fun j => (w j).initial ^ 2) atTop (𝓝 i) ∧
        ∀ j, (w j).final ^ 2 + ν * ‖(w j).G‖ ^ 2 ≤
          (w j).initial ^ 2 + 2 * μ * V ^ 2 + 4 * K * B + 2 * H * V := by
    obtain ⟨i,hi,hlim,hfields⟩ := h w hm'
    refine ⟨i,hi,hlim,fun j => ?_⟩
    obtain ⟨hrep,hv,hh,hforce⟩ := hfields j
    have hl : inner ℝ (w j).lift (w j).v ≤ K * B := by
      cases hp : factor with
      | some L => exact (hw L hp _ _ _ _ _ _ _ _ _ _ hrep).trans (mul_le_mul_of_nonneg_right (hL L hp) hb)
      | none =>
      have h1 := hw₀ hp _ _ _ _ _ _ _ _ _ _ hrep
      have h2 := hforce hp
      nlinarith only [h1, h2, le_mul_of_one_le_left hb hK]
    have hh' := (real_inner_le_norm (w j).h (w j).v).trans (mul_le_mul hh hv (norm_nonneg _) hH)
    have hm' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hm
    obtain ⟨heq,htime,hskew,hlap,hgrad⟩ := he hrep
    linarith only [kinetic_identity (w j) heq htime hskew hlap hgrad, hl, hh', hm', mul_nonneg hn.le (sq_nonneg ‖(w j).G‖)]
  obtain ⟨i,hi,hsi,hsb⟩ := hbound s (by simp)
  obtain ⟨k,hk',htk,htb⟩ := hbound t (by simp)
  let F := 2 * μ * V ^ 2 + 4 * K * B + 2 * H * V
  have hA : A ≤ i + F := by
    apply le_of_tendsto_of_tendsto' hs (hsi.add_const F)
    intro j
    exact ((le_add_of_nonneg_right (mul_nonneg hn.le (sq_nonneg _))).trans
      (hsb j)).trans_eq (by unfold F; ring)
  have hZ : ν * Z ≤ k + F := by
    apply le_of_tendsto_of_tendsto' (ht.const_mul ν) (htk.add_const F)
    intro j
    exact ((le_add_of_nonneg_left (sq_nonneg _)).trans (htb j)).trans_eq (by unfold F; ring)
  have h₀ : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h₁ : 0 ≤ 28 * K ^ 2 * a ^ 2 + 24 * K ^ 2 * (μ * V ^ 2 + H * V) + 16 * K ^ 2 * B :=
    by positivity
  have h₂ := mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ μ * V ^ 2 + H * V)
  have h₃ := mul_le_mul_of_nonneg_right (show K ≤ K ^ 2 from le_self_pow₀ hK (by decide)) hb
  have h₄ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ a ^ 2 + μ * V ^ 2 + B + H * V)
  unfold F at hA hZ
  linarith only [hy, hA, hZ, hi, hk', h₁, h₂, h₃, h₄]

end PipePoiseuille
