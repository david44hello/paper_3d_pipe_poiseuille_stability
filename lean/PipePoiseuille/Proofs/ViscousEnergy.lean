-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenLift

/-! Sharp viscous absorption in the two positive-time tests. In this argument the large universal prefactor for the fast weight would lose the absorption. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set


open Filter Topology

theorem viscous_work {law : ℝ → ℝ → SlabLaw} {ν μ a V B H Y : ℝ}
    (hn : 0 < ν) (hm : 0 ≤ μ) (hm' : μ ≤ ν/4) (hb : 0 ≤ B) (hH : 0 ≤ H)
    (data : KineticData law (some 1) 32 ν μ a V B H Y) (he : KineticEquation law ν μ)
    (hw : ∀ i f v d l a r q h G, law i f v d l a r q h G → inner ℝ r v ≤ 1 * B)
    (hp : 2 * ν * V^2 ≤ Y) :
    Y ≤ 64 * a^2 + 256 * B + 512 * ν⁻¹ * H^2 := by
  obtain ⟨K,s,t,A,Z,hK,hc,_,hs,ht,hy,h⟩ := data
  have hkle : K ^ 2 ≤ 1 := by linarith only [hc]
  let F := 2 * μ * V ^ 2 + 4 * B + 2 * H * V
  have hbound (w : ℕ → KineticSlab ν μ) (hmw : w ∈ ({s,t} : Set _)) :
      ∃ i : ℝ, i ≤ a ^ 2 ∧ Tendsto (fun j => (w j).initial ^ 2) atTop (𝓝 i) ∧
        ∀ j, (w j).final ^ 2 + 2 * ν * ‖(w j).G‖ ^ 2 ≤ (w j).initial ^ 2 + F := by
    obtain ⟨i,hi,hlim,hfields⟩ := h w hmw
    refine ⟨i,hi.trans (mul_le_of_le_one_left (sq_nonneg _) hkle),hlim,fun j => ?_⟩
    obtain ⟨hrep,hv,hh,_⟩ := hfields j
    have hl := hw _ _ _ _ _ _ _ _ _ _ hrep
    have hh' := (real_inner_le_norm (w j).h (w j).v).trans (mul_le_mul hh hv (norm_nonneg _) hH)
    have hmV := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hm
    obtain ⟨heq,htime,hskew,hlap,hgrad⟩ := he hrep
    unfold F
    linarith only [kinetic_identity (w j) heq htime hskew hlap hgrad, hl, hh', hmV]
  obtain ⟨i,hi,hsi,hsb⟩ := hbound s (by simp)
  obtain ⟨k,hk,htk,htb⟩ := hbound t (by simp)
  have hA : A ≤ i + F := by
    apply le_of_tendsto_of_tendsto' hs (hsi.add_const F)
    intro j
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * ν * ‖(s j).G‖ ^ 2)).trans (hsb j)
  have hZ : 2 * ν * Z ≤ k + F := by
    apply le_of_tendsto_of_tendsto' (ht.const_mul (2 * ν)) (htk.add_const F)
    intro j
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (htb j)
  have hY : 2*H*V ≤ ν*V^2/8 + 8*ν⁻¹*H^2 := by
    field_simp
    nlinarith only [sq_nonneg (ν*V - 8*H)]
  have hh := mul_le_mul_of_nonneg_right hm' (sq_nonneg V)
  unfold F at hA hZ
  linarith only [hA,hZ,hY,hp,hh,hy,hi,hk,hb,sq_nonneg a,
    mul_nonneg (inv_nonneg.mpr hn.le) (sq_nonneg H)]

namespace Driven
variable {Lz ν μ T : ℝ}

theorem viscous_lift {u carrier : RealFlow} {P : ℝ → Space3 → ℝ}
    {X : TimeL2 (PipeVelocity Lz)} {L₀ Z₀ : PipeVelocity Lz →L[ℂ] PipeScalar Lz}
    (hW : RepresentsComponent Lz WfieldC L₀) (hZ : RepresentsComponent Lz compZ_C Z₀)
    (hX : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → ∀ᵐ x ∂pipeMeasure Lz,
      X t x = realToComplex (fluctuation Lz μ t (u t) x))
    (i f : ℝ) (v d l a r q h : SlabVector) (G : SlabTensor)
    (hs : kineticSlabLaw carrier Lz μ T u P none i f v d l a r q h G) :
    inner ℝ r v ≤ 1 * (‖L₀.compLp X‖ * ‖Z₀.compLp X‖) := by
  obtain ⟨S,hS,he⟩ := slab_work hW hZ hX hs
  have h₁ := (cut_norm hS (A := L₀) (B := L₀) (fun _ => le_rfl)).trans (localNorm_le _ _)
  have h₂ := (cut_norm hS (A := Z₀) (B := Z₀) (fun _ => le_rfl)).trans (localNorm_le _ _)
  rw [he,one_mul]
  exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _))

end Driven
end PipePoiseuille
