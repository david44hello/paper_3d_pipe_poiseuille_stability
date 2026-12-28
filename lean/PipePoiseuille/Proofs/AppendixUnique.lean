-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixUniqueness
public import PipePoiseuille.Proofs.AppendixUniqueTime
public import PipePoiseuille.Proofs.AppendixGronwall

/-!
# The uniqueness argument in Appendix E for two smooth strong solutions

Only the strong-solution hypotheses are needed. Smoothness is used at positive
times. The initial trace and the integrability of the coefficient up to that
endpoint allow Gronwall's inequality to start at zero.
-/

@[expose] public section
namespace PipePoiseuille
open MeasureTheory Set

/-- The two velocities agree at every time as elements of L². -/
theorem appendix_unique {Lz ν T : ℝ} {u₀ : Space3 → Space3} {u v : RealFlow}
    {P Q : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hn : 0 < ν)
    (hu : IsStrongPertNSSolOn Lz ν u₀ T u P)
    (hv : IsStrongPertNSSolOn Lz ν u₀ T v Q) :
    ∀ t ∈ Ico (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, u t x = v t x := by
  obtain ⟨he, hzero, hf, hi, hvel⟩ := appendix_unique_time hL hu hv (sobolevLinfConst Lz)
  have htest := fun t (ht : t ∈ Ioo 0 T) => appendix_uniqueness_energy hL hn hu hv ht
  have heq := appendix_gronwall (G := fun t => normGradL2Pipe Lz (u t - v t))
    hn hu.1 he hzero (fun t _ => sq_nonneg _) (fun t ht => (htest t ht).1) hf hi
    (fun t ht => (htest t ht).2)
  exact fun t ht => hvel t ht (heq t ht)

end PipePoiseuille
