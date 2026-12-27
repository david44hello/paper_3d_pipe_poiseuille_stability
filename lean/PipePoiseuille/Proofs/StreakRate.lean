-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskMeanSlices
public import PipePoiseuille.Proofs.DiskSource

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace


/-! All five entries contain the value and both horizontal partials.
Thus their space-time norms measure the spatial H¹ norms. -/

private lemma streakJet_eq {a d l w f : Space2 → ℝ} {x : Space2} {ν : ℝ}
    (hd : DifferentiableAt ℝ d x) (hl : DifferentiableAt ℝ l x)
    (hw : DifferentiableAt ℝ w x) (hf : DifferentiableAt ℝ f x)
    (he : a =ᶠ[𝓝 x] fun y => ν * d y + l y - w y - f y) :
    streakJet a x = ν • streakJet d x + streakJet l x - streakJet w x - streakJet f x := by
  have hder := (((hd.hasFDerivAt.const_mul ν).add hl.hasFDerivAt).sub hw.hasFDerivAt).sub hf.hasFDerivAt
  have hi (i : Fin 2) : partial2 i a x = ν * partial2 i d x + partial2 i l x - partial2 i w x - partial2 i f x := by
    unfold partial2
    rw [he.fderiv_eq]
    exact congrArg (fun D : Space2 →L[ℝ] ℝ => D (basis2 i)) hder.fderiv
  ext i
  fin_cases i <;> simp [streakJet, mkSpace3, hi, he.eq_of_nhds]

theorem physical_streak_rate {Lz ν T Tmax : ℝ} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    {u₀ : Space3 → Space3} {a d l w f : StreakVector} (hL : 0 < Lz)
    (hsol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T < Tmax)
    (hs : StreakSlices Lz T u a d l w f) : a = ν • d + l - w - f := by
  obtain ⟨hm, hz, _⟩ := disk_mean_smooth hL hsol
  apply Lp.ext
  filter_upwards [hs,Lp.coeFn_sub (ν • d + l - w) f,Lp.coeFn_sub (ν • d + l) w,
    Lp.coeFn_add (ν • d) l,Lp.coeFn_smul ν d] with y hy h₁ h₂ h₃ h₄
  simp only [h₁,h₂,h₃,h₄,Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
  split at hy
  · rename_i ht
    have ht' : y.1 ∈ Ioo (0 : ℝ) Tmax := ⟨ht.1.1,ht.1.2.trans hT⟩
    let m := zeroModeHoriz Lz (u y.1)
    let z := zeroModeAxial Lz (u y.1)
    let n := nonZeroAxialR Lz (u y.1)
    have hmc : ContDiffOn ℝ ∞ m Disk :=
      hm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht', disk_sub_closed hx⟩
    have hzc : ContDiffOn ℝ ∞ z Disk :=
      hz.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht', disk_sub_closed hx⟩
    have hmi (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => m x i) Disk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hmc
    have hp {g : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g Disk) (i : Fin 2) :
        ContDiffOn ℝ ∞ (partial2 i g) Disk :=
      (hg.fderiv_of_isOpen disk_isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hd : ContDiffOn ℝ ∞ (lap2R z) Disk :=
      ContDiffOn.sum (fun i _ => hp (hp hzc i) i)
    have hl : ContDiffOn ℝ ∞ (fun x => 2 * (x 0 * m x 0 + x 1 * m x 1)) Disk := by
      have hcoord (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => x i) Disk :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
      exact contDiffOn_const.mul (((hcoord 0).mul (hmi 0)).add ((hcoord 1).mul (hmi 1)))
    have hw' : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 2, m x i • partial2 i z x) Disk :=
      ContDiffOn.sum fun i _ => (hmi i).smul (hp hzc i)
    have hu : JointSmooth Tmax u :=
      hsol.2.2.2.2.2.2.1.1.mono (Set.prod_mono Subset.rfl open_sub_closed)
    have hn := hu.sub (hu.mean Lz)
    have hf' : ContDiffOn ℝ ∞ (zeroModeAxial Lz (advect3R n n)) Disk :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        ((((hn.transport hn).mean Lz).spatial ht').comp embedDisk.contDiff.contDiffOn (fun _ hx => hx))
    have diff {g : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g Disk) : DifferentiableAt ℝ g y.2 :=
      (hg.contDiffAt (disk_isOpen.mem_nhds ht.2)).differentiableAt (by simp)
    obtain ⟨ha,hD,hL',hw,hf⟩ := hy
    rw [ha,hD,hL',hw,hf]
    refine streakJet_eq (diff hd) (diff hl) (diff hw') (diff hf') ?_
    obtain ⟨_, _, heq⟩ := (mean_disk_slices (α := 0) hL hsol ht').2
    filter_upwards [disk_isOpen.mem_nhds ht.2] with x hx
    have h := (heq x hx).2
    simp only [zero_mul, Real.exp_zero, one_mul, one_smul, sub_zero, mul_neg] at h
    linarith only [h]
  · obtain ⟨ha,hD,hL',hw,hf⟩ := hy
    simp [ha,hD,hL',hw,hf]

end PipePoiseuille
