-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Dynamics
public import PipePoiseuille.Proofs.ForcedPairing
public import PipePoiseuille.Proofs.ForcedFourier
public import PipePoiseuille.Proofs.ForcedEnergy
public import PipePoiseuille.Proofs.ForcedCutoff
public import PipePoiseuille.Proofs.HeatSlices
public import PipePoiseuille.Proofs.OrbitTransfer

/-!
# Resolvent transfer for the forced H¹ route of Proposition D.1
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

theorem transfer_H1 {u : RealFlow} {T : ℝ} {Lz ν μ M N a h Vrz V C : ℝ} {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hμ : μ ≤ 1 / 2) (ha : 0 ≤ a) (hh : 0 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N) (hc : 28 ≤ C)
    {F : TimeL2 (Lp Space3 2 (pipeMeasure Lz))} (hν : 0 < ν)
    (hk : ∀ v, IsResolventSol Lz ν ((-μ : ℝ) : ℂ) 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0) (hF : h = ‖F‖)
    (hf : ForcedResponse u Lz ν μ T a Vrz V F)
    (hres : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re →
      InHPipeC Lz g → IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g) :
    Vrz ≤ C * N * (a + h) ∧ V ≤ C * M * (a + h) := by
  obtain ⟨V₀,U,H,h₀,hfields,horb,hvz,hv⟩ := hf
  obtain ⟨R₀,hR₀⟩ := radial_map Lz
  obtain ⟨Z₀,hZ₀⟩ := axial_map Lz
  let R := R₀.compLp U
  let Z := Z₀.compLp U
  have hr : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, R t x = compR_C (U t) x ∧ Z t x = compZ_C (U t) x := by
    filter_upwards [R₀.coeFn_compLp U,Z₀.coeFn_compLp U] with t h₁ h₂
    rw [h₁,h₂]
    exact (hR₀ (U t) (U t) (ae_of_all _ fun _ => rfl)).and (hZ₀ (U t) (U t) (ae_of_all _ fun _ => rfl))
  have hRZ : Vrz ≤ ‖R‖ + ‖Z‖ := by
    rw [hvz,component_local hR₀,component_local hZ₀]
    exact add_le_add (localNorm_le T R) (localNorm_le T Z)
  have hU := hv.le.trans (localNorm_le T U)
  have hH := (force_bound hfields).trans_eq hF.symm
  have hcomp := hr.mono fun _ hx => physical_components hx
  have hen := forced_energy_from_orbit hν (weak_green hL) hr h₀ horb
  obtain ⟨G,W,hg,hw,hfreq⟩ := forced_transform HL hν hk horb
  have hout : ∀ᵐ t : ℝ, t ∉ Ioc (0 : ℝ) 1 → W t = U t ∧ (R₀.compLp W) t = R t ∧ (Z₀.compLp W) t = Z t := by
    filter_upwards [hw,R₀.coeFn_compLp W,Z₀.coeFn_compLp W,R₀.coeFn_compLp U,Z₀.coeFn_compLp U] with t h₀ h₁ h₂ h₃ h₄ hi
    exact ⟨h₀.2 hi,by rw [h₁,h₀.2 hi]; exact h₃.symm,by rw [h₂,h₀.2 hi]; exact h₄.symm⟩
  have hm : ∀ᵐ ξ : ℝ, ‖(𝓕 W) ξ‖ ≤ M * ‖(𝓕 G) ξ‖ ∧
      ‖(𝓕 (R₀.compLp W)) ξ‖ + ‖(𝓕 (Z₀.compLp W)) ξ‖ ≤ N * ‖(𝓕 G) ξ‖ := by
    filter_upwards [hfreq,fourier_map_signal R₀ W,fourier_map_signal Z₀ W] with ξ hξ h₁ h₂
    obtain ⟨v,hgH,hsol,he⟩ := hξ
    have hb := hres _ _ v (by simp [verticalLine]) hgH hsol
    have hG : ‖(𝓕 G) ξ‖ = normL2Pipe Lz ((𝓕 G) ξ) := pipe_norm_ae (ae_of_all _ fun _ => rfl)
    rw [h₁,h₂,hG,pipe_norm_ae he,pipe_norm_ae (hR₀ _ _ he),pipe_norm_ae (hZ₀ _ _ he)]
    exact ⟨hb.2,hb.1⟩
  have hout' := forced_time_estimates U H G W R Z _ _ ha hh hμ hM hN hH hcomp hen hg hout hm
  exact ⟨(hRZ.trans hout'.1).trans (by gcongr),(hU.trans hout'.2).trans (by gcongr; linarith only [hc])⟩

end PipePoiseuille
