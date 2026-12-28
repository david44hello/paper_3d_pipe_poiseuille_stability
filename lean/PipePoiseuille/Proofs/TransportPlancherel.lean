-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.TransportJet
public import PipePoiseuille.Proofs.ViscousAxialLift
public import PipePoiseuille.Proofs.HeatRemainder
public import PipePoiseuille.Proofs.LiftPairing
public import PipePoiseuille.Proofs.FourierEnergy

/-!
# Time Plancherel after subtracting the transported Stokes flow

The H¹ jet controls the purely axial forcing of the remainder. Plancherel
gives a bound for each component separately, after which we restore the
transported velocity by contraction.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory FourierTransform

private lemma transport_component_plancherel {Lz B : ℝ} (hB : 1 ≤ B)
    {Y : TimeL2 (H2Data Lz)} {U : TimeL2 (PipeVelocity Lz)}
    (P : PipeVelocity Lz →L[ℂ] PipeScalar Lz) (hp : ∀ X, ‖P X‖ ≤ ‖X‖)
    (hf : ∀ᵐ ξ : ℝ, ‖(𝓕 (P.compLp (U - (firstEntry Lz).compLp Y))) ξ‖ ≤
      B * 16 * ‖(𝓕 Y) ξ‖) :
    ‖P.compLp U‖ ≤ B * 16 * ‖Y‖ + B * ‖Y‖ := by
  let η := (firstEntry Lz).compLp Y
  have hη : ‖P.compLp η‖ ≤ ‖Y‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [P.coeFn_compLp η, (firstEntry Lz).coeFn_compLp Y] with t ht he
    rw [ht]
    apply (hp _).trans
    exact (congrArg norm he).le.trans (PiLp.norm_apply_le (Y t) none)
  have hsub : P.compLp (U - η) = P.compLp U - P.compLp η :=
    map_sub (P.compLpL 2 volume) U η
  refine (norm_le_norm_sub_add (P.compLp U) (P.compLp η)).trans
    (add_le_add ?_ (hη.trans (le_mul_of_one_le_left (norm_nonneg _) hB)))
  rw [← hsub]
  exact time_plancherel_bound Y _ hf

/-- On the nonzero axial modes, the resolvent estimate for purely axial
forcing controls the two components of the full velocity in time L². -/
theorem transport_plancherel {Lz ν σ K : ℝ} (hL : 0 < Lz) (hn : 0 < ν)
    (hn1 : ν ≤ 1) (hK : 1 ≤ K)
    (hres : ∀ (s : ℂ), s.re = -σ → ∀ (f u : Space3 → Space3C), InH1Pipe Lz f →
      (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      (∀ᵐ x ∂pipeMeasure Lz, f x 0 = 0 ∧ f x 1 = 0) →
      IsResolventSol Lz ν s f u →
      normL2Pipe Lz (WfieldC u) + normL2Pipe Lz (compZ_C u) ≤
        K * ν ^ (-(1/2:ℝ)) * normH1Pipe Lz f)
    {Y : TimeL2 (H2Data Lz)} {U : TimeL2 (PipeVelocity Lz)}
    {A : PipeVelocity Lz →L[ℂ] PipeVelocity Lz}
    (hY : ∀ᵐ t : ℝ, TransportJet Lz (Y t))
    (hA : ∀ (X : PipeVelocity Lz) (f : Space3 → Space3C),
      (∀ᵐ x ∂pipeMeasure Lz, X x = f x) → ∀ᵐ x ∂pipeMeasure Lz, A X x = viscousLift f x)
    (hζ : let η := (firstEntry Lz).compLp Y
          let G := A.compLp η
          ∀ᵐ ξ : ℝ, ∃ v : Space3 → Space3C,
            (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz ((𝓕 G) ξ) x = 0) ∧
            IsResolventSol Lz ν (verticalLine σ ξ) ((𝓕 G) ξ) v ∧
            ∀ᵐ x ∂pipeMeasure Lz, (𝓕 (U - η)) ξ x = v x)
    (W Z : PipeVelocity Lz →L[ℂ] PipeScalar Lz)
    (hW : RepresentsComponent Lz WfieldC W) (hZ : RepresentsComponent Lz compZ_C Z) :
    ‖W.compLp U‖ + ‖Z.compLp U‖ ≤ 34 * K * ν ^ (-(1/2:ℝ)) * ‖Y‖ := by
  let η := (firstEntry Lz).compLp Y
  let G := A.compLp η
  let B := K * ν ^ (-(1/2:ℝ))
  have hB : 1 ≤ B := by
    apply one_le_mul_of_one_le_of_one_le hK
    exact (Real.rpow_zero ν).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hn hn1 (by norm_num))
  have hfreq : ∀ᵐ ξ : ℝ, ‖(𝓕 (W.compLp (U - η))) ξ‖ + ‖(𝓕 (Z.compLp (U - η))) ξ‖ ≤
      B * 16 * ‖(𝓕 Y) ξ‖ := by
    filter_upwards [hζ, transportJet_fourier hY, fourier_map_signal (firstEntry Lz) Y,
      fourier_map_signal A η, fourier_map_signal W (U - η), fourier_map_signal Z (U - η)]
      with ξ hξ hj hη hG hw hz
    obtain ⟨v, hm, hs, hv⟩ := hξ
    have he : ∀ᵐ x ∂pipeMeasure Lz, (𝓕 G) ξ x = viscousLift ((𝓕 Y) ξ none) x := by
      unfold G
      change (𝓕 η) ξ = (𝓕 Y) ξ none at hη
      rw [hG, hη]
      exact hA _ _ (ae_of_all _ fun _ => rfl)
    obtain ⟨hl, hb⟩ := viscous_lift_H1 hL (hj.regular hL)
    have hf : InH1Pipe Lz ((𝓕 G) ξ) := hl.congr (he.mono fun _ hx => hx.symm)
    have ha : ∀ᵐ x ∂pipeMeasure Lz, (𝓕 G) ξ x 0 = 0 ∧ (𝓕 G) ξ x 1 = 0 := by
      filter_upwards [he] with x hx
      rw [hx]
      exact ⟨rfl, rfl⟩
    have hr := hres (verticalLine σ ξ) (by simp [verticalLine]) _ v hf hm ha hs
    rw [normH1_congr he] at hr
    rw [hw, hz, pipe_norm_ae (hW _ _ hv), pipe_norm_ae (hZ _ _ hv), hj.norm hL, mul_assoc]
    exact hr.trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hB))
  obtain ⟨R, hR⟩ := radial_map Lz
  have hw := transport_component_plancherel hB (Y := Y) (U := U) W
    (fun X => (lift_le hW hR X).trans ((component_signal hR radial_le).1 X))
    (hfreq.mono fun _ h => (le_add_of_nonneg_right (norm_nonneg _)).trans h)
  have hz := transport_component_plancherel hB (Y := Y) (U := U) Z
    (component_signal hZ axial_le).1
    (hfreq.mono fun _ h => (le_add_of_nonneg_left (norm_nonneg _)).trans h)
  refine (add_le_add hw hz).trans_eq ?_
  unfold B
  ring

end PipePoiseuille
