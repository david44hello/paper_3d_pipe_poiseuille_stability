-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.RegistryDefs

/-! # The linear and local hypotheses used in the main statements -/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace
open MeasureTheory Set Filter Topology

structure LinearBackground (Lz : ℝ) where
  C_pde : ℝ
  constant_large : 6400 ≤ C_pde
  stokes_at_two : ∀ (ν : ℝ), 0 < ν → ∀ f, MemLp f 2 (pipeMeasure Lz) →
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) → ∃ u, ShiftedStokes Lz ν 2 f u
  orbit_exists : ∀ (ν : ℝ), 0 < ν → ∀ u_in, InHPipeC Lz u_in →
    ∃ u, IsSemigroupSol Lz ν u_in u
  stokes_spectrum : ∃ K : ℝ, 0 ≤ K ∧ 4 * K ^ 2 ≤ C_pde ∧ ∀ (ν : ℝ) (s : ℂ) (g : Space3 → Space3C),
    0 < ν → 1 ≤ s.re → InHPipeC Lz g → ∃ w, ShiftedStokes Lz ν s g w ∧
      StokesExpansion s ν K (normL2Pipe Lz g) (normL2Pipe Lz w) (normH1Pipe Lz w) (normH2Pipe Lz w)
  smooth_extension : ∀ (ν : ℝ) (s : ℂ) (f u : Space3 → Space3C),
    0 < ν → IsResolventSol Lz ν s f u → IsSmoothPeriodicPipe Lz f →
    ∃ (U : Space3 → Space3C) (P : Space3 → ℂ), IsSmoothPeriodicPipe Lz U ∧ IsSmoothPeriodicPipe Lz P ∧
      (∀ x, radSq3 x ≤ 1 → U x = u x) ∧ ∀ᵐ x ∂pipeMeasure Lz,
        s • u x - (ν : ℂ) • weakLapPipe Lz u x + (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 u x +
          mkSpace3C 0 0 (-2 * WfieldC u x) + weakGradPipeC Lz P x = f x
  smooth_dense : ∀ f : Space3 → Space3C, MemLp f 2 (pipeMeasure Lz) →
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) → ∃ F : ℕ → Space3 → Space3C,
    (∀ j, IsSmoothPeriodicPipe Lz (F j) ∧ ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (F j) x = 0) ∧
    Tendsto (fun j => normL2Pipe Lz (F j - f)) atTop (𝓝 0) ∧
    (InH1Pipe Lz f → Tendsto (fun j => normH1Pipe Lz (F j - f)) atTop (𝓝 0)) ∧
    (InH2Pipe Lz f → Tendsto (fun j => normH2Pipe Lz (F j - f)) atTop (𝓝 0))

section
/-- The finite-dimensional velocity space is complete. -/
local instance (priority := 2000) velocityComplete : CompleteSpace Space3 :=
  PiLp.completeSpace 2 (fun _ : Fin 3 => ℝ)

/-- Local existence with the blow-up alternative and propagation of regularity for H³ data.
No uniqueness assumption is needed. -/
def LocalExistence (Lz : ℝ) : Prop :=
  ∀ (ν : ℝ), 0 < ν →
      (∀ (u_in : Space3 → Space3), InH10SigmaPipeR Lz u_in → ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ), (IsGlobalStrongPertNSSol Lz ν u_in u P ∨
            ∃ Tmax : ℝ, 0 < Tmax ∧ IsStrongPertNSSolOn Lz ν u_in Tmax u P ∧ ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ t < Tmax ∧ M < normH1Pipe Lz (u t))) ∧
      (∀ (u_in : Space3 → Space3) (T : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ), InH3Pipe Lz u_in → IsStrongPertNSSolOn Lz ν u_in T u P →
        (∀ t : ℝ, 0 ≤ t → t < T → InH2Pipe Lz (u t)) ∧ (∀ t0 : ℝ, 0 ≤ t0 → t0 < T → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < T → |t - t0| < δ →
            normH2Pipe Lz (fun x => u t x - u t0 x) < ε) ∧ (∀ T1 : ℝ, 0 < T1 → T1 < T →
          IntegrableOn (fun t : ℝ => normH3Pipe Lz (u t) ^ 2) (Set.Ioo (0 : ℝ) T1) volume))
end

end PipePoiseuille
