-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.BilinearTest
public import PipePoiseuille.Proofs.ModeTypes

/-!
# Pressure orthogonality for Sobolev fields
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz : ℝ} {u : Space3 → Space3C} {p : Space3 → ℂ}

def weakDivC (Lz : ℝ) (u : Space3 → Space3C) (x : Space3) : ℂ :=
  ∑ i : Fin 3, weakDerivPipe Lz i u x i

lemma div_l2 (hu : InH1Pipe Lz u) : MemLp (weakDivC Lz u) 2 (pipeMeasure Lz) := by
  apply memLp_finsetSum (f := fun i x => weakDerivPipe Lz i u x i)
  intro i _
  exact (PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : Space3C →L[ℝ] ℂ).comp_memLp' (hu.weak i).2.1

private def coordinateDot (i : Fin 3) : Space3C →L[ℝ] ℂ →L[ℝ] ℝ :=
  (innerSL ℝ).comp (PiLp.proj 2 (fun _ : Fin 3 => ℂ) i)

theorem div_pair (hL : 0 < Lz) (hu : InH10Pipe Lz u) (hp : InH1Pipe Lz p) :
    PipePairing Lz u (weakGradPipeC Lz p)
      (-(∫ x, inner ℝ (weakDivC Lz u x) (p x) ∂pipeMeasure Lz)) := by
  have hi (i) : Integrable (fun x => inner ℝ (u x i) (weakDerivPipe Lz i p x)) (pipeMeasure Lz) :=
    bilin_integrable (coordinateDot i) hu.1.1 (hp.weak i).2.1
  have hj (i) : Integrable (fun x => inner ℝ (weakDerivPipe Lz i u x i) (p x)) (pipeMeasure Lz) :=
    bilin_integrable (coordinateDot i) (hu.1.weak i).2.1 hp.1
  have h (x) : inner ℝ (u x) (weakGradPipeC Lz p x) =
      ∑ i, inner ℝ (u x i) (weakDerivPipe Lz i p x) := PiLp.inner_apply _ _
  simp only [PipePairing,h,weakDivC,sum_inner]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),eq_neg_of_add_eq_zero_left ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => hj i),
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => weak_pair hL (coordinateDot i) hu (hp.weak i)

lemma smooth_div_pair (hL : 0 < Lz) (hu : InH10SigmaPipeC Lz u)
    (hp : IsSmoothPeriodicPipe Lz p) :
    (∫ x, inner ℝ (weakDivC Lz u x) (p x) ∂pipeMeasure Lz) = 0 := by
  have hd := (div_pair hL hu.1 (hp.h1 hL)).2
  have hgrad : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz p x = grad3C p x := by
    filter_upwards [ae_all_iff.mpr (fun i =>
      weak_unique hL ((hp.h1 hL).weak i) (smooth_weak hL hp i))] with x hx
    exact PiLp.ext fun i => hx i
  have hzero : (∫ x, inner ℝ (u x) (weakGradPipeC Lz p x) ∂pipeMeasure Lz) = 0 := by
    calc
      _ = ∫ x, (inner ℂ (u x) (grad3C p x)).re ∂pipeMeasure Lz := by
        apply integral_congr_ae
        filter_upwards [hgrad] with x hx
        rw [hx,PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => rfl
      _ = (∫ x, inner ℂ (u x) (grad3C p x) ∂pipeMeasure Lz).re :=
        integral_re (pipe_inner_integrable hu.2.1 (pipe_continuous_l2 (gradient_continuous hp.1) Lz))
      _ = 0 := by rw [pipeMeasure,hu.2.2 p hp,Complex.zero_re]
  linarith only [hd,hzero]

/-- Apply the solenoidal constraint to a periodic extension of each
compactly supported test, multiplied by an arbitrary complex constant. -/
theorem weak_div_zero (hL : 0 < Lz) (hu : InH10SigmaPipeC Lz u) :
    ∀ᵐ x ∂pipeMeasure Lz, weakDivC Lz u x = 0 := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hi := (div_l2 hu.1.1).locallyIntegrable (by norm_num)
  have ho := pipeFund_open Lz
  have hz : ∀ᵐ x ∂pipeMeasure Lz, x ∈ PipeFund Lz → weakDivC Lz u x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrableOn _)
    intro φ hc hk hs
    have ht := (periodicTest_admissible hL hs hc hk).1
    apply ext_inner_left ℝ
    intro a
    let q := fun x => periodicTest Lz φ x • a
    have hq : IsSmoothPeriodicPipe Lz q := by
      refine ⟨ht.1.smul contDiff_const,fun x => ?_⟩
      rw [show q (shiftZ Lz x) = periodicTest Lz φ (shiftZ Lz x) • a from rfl,ht.2 x]
    rw [inner_zero_right,← integral_inner (hi.integrable_smul_left_of_hasCompactSupport hc.continuous hk) a,
      ← smooth_div_pair hL hu hq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [show q x = φ x • a by unfold q; rw [periodicTest_eq hL hs x hx],
      real_inner_smul_right,real_inner_smul_right,real_inner_comm]
  filter_upwards [hz,ae_restrict_mem ho.measurableSet] with x hx h using hx h

theorem weak_pressure (hL : 0 < Lz) (hu : InH10SigmaPipeC Lz u) (hp : InH1Pipe Lz p) :
    PipePairing Lz u (weakGradPipeC Lz p) 0 := by
  have he : (∫ x, inner ℝ (weakDivC Lz u x) (p x) ∂pipeMeasure Lz) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [weak_div_zero hL hu] with x hx
    rw [hx,inner_zero_left,Pi.zero_apply]
  simpa only [he,neg_zero] using div_pair hL hu.1 hp

end PipePoiseuille
