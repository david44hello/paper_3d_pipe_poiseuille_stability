-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.FourierEnergy

/-!
# The integral and Plancherel Fourier transforms agree on common inputs
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

open scoped SchwartzMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Test the two transforms against compactly supported smooth functions.
The L² pairing is distributional. The L¹ pairing follows by Fubini. -/
theorem time_fourier_ae {f : ℝ → E} (hi : Integrable f) (hm : MemLp f 2) :
    ∀ᵐ ξ : ℝ, (𝓕 (hm.toLp f) : TimeSignal E) ξ = 𝓕 f ξ := by
  let u : TimeSignal E := hm.toLp f
  have hu : ∀ᵐ t : ℝ, u t = f t := hm.coeFn_toLp
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hs'.toSchwartzMap hg'
  calc
    _ = Lp.toTemperedDistribution (𝓕 u) φ := by simp [φ,u]
    _ = Lp.toTemperedDistribution u (𝓕 φ) := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
    _ = ∫ t, (𝓕 φ) t • f t := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hu] with t ht using congrArg ((𝓕 φ) t • ·) ht
    _ = ∫ ξ, φ ξ • 𝓕 f ξ := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner φ.integrable hi
    _ = _ := by simp [φ]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

lemma fourier_map_time (A : E →L[ℂ] F) {f : ℝ → E} (hi : Integrable f) (ξ : ℝ) :
    𝓕 (fun t => A (f t)) ξ = A (𝓕 f ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq,
    ← A.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).mpr hi)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Circle.smul_def, map_smul]


end PipePoiseuille
