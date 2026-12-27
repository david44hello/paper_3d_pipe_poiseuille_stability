-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.MeanConvection
public import PipePoiseuille.Proofs.SlabEquation

/-!
# The two weighted zero-mode equations before testing
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff Classical

lemma mean_rate_formula {Lz α T t : ℝ} {u : ℝ → Space3 → Space3}
    (hu : JointSmooth T u) (ht : t ∈ Ioo (0 : ℝ) T) {x : Space3} (hx : x ∈ PipeOpen) :
    meanRate Lz α u (t,x) = α • meanWeighted Lz α u (t,x) +
      Real.exp (α * t) • axialMeanR Lz (fun y => deriv (fun s => u s y) t) x := by
  have hm : HasDerivAt (fun s => axialMeanR Lz (u s) x)
      (axialMeanR Lz (fun y => deriv (fun s => u s y) t) x) t :=
    (mean_time_vector (Lz := Lz) hu ht (x := mkSpace2 (x 0) (x 1)) hx).2
  have he := ((hasDerivAt_id' t).const_mul α).exp
  dsimp only [meanRate,meanWeighted]
  erw [(he.smul hm).deriv]
  simp only [mul_one,smul_smul]
  rw [add_comm,mul_comm (Real.exp (α * t)) α]

theorem mean_equation {Lz ν α T t : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ T u P)
    (ht : t ∈ Ioo (0 : ℝ) T) {x : Space3} (hx : x ∈ PipeOpen) :
    meanRate Lz α u (t,x) + ν • meanDiffusion Lz α u (t,x) - α • meanWeighted Lz α u (t,x) =
      meanSource Lz α u (t,x) + (-meanAdvection Lz α u (t,x) -
        meanWeighted Lz α (fun s => grad3R (P s)) (t,x)) := by
  obtain ⟨_,_,_,_,_,hreg,hjoint,he⟩ := hs
  obtain ⟨hu,hup,hp,_,_⟩ := hreg t ht.1 ht.2
  have hc : JointSmooth T u := hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) open_sub_closed)
  let d := fun y => deriv (fun s => u s y) t
  have hd : IntegrableOn (fun z => d (setAxial (x,z))) (Ioo 0 Lz) :=
    (mean_time_vector (Lz := Lz) hc ht (x := mkSpace2 (x 0) (x 1)) hx).1.continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have heq (y) (hy : y ∈ PipeOpen) := (he t ht.1 ht.2 y hy).1
  simp_rw [pipeLift_neg] at heq
  have h := average_momentum (ν := ν) (f := advect3R (u t) (u t)) hx hu.continuousOn hd
    (lap_continuous hu) (partial3_smooth hu 2).continuousOn (grad_continuous hp) heq
  have hz : axialMeanR Lz (partial3 2 (u t)) x = 0 := by
    obtain ⟨_,he⟩ := axial_periodic_derivative (x := mkSpace2 (x 0) (x 1)) hx hu hup
    rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at he
    exact (congrArg (fun y : Space3 => Lz⁻¹ • y) he).trans (smul_zero _)
  rw [hz,smul_zero,add_zero,mean_convection hL hu ((hc.mean Lz).spatial ht) hup hx] at h
  have hrate := sub_eq_iff_eq_add.mp (eq_sub_of_add_eq (eq_sub_of_add_eq h))
  have hlift : mkSpace3 0 0 (2 * WfieldR (fun y => meanWeighted Lz α u (t,y)) x) =
      (2 : ℝ) • pipeLift x (meanWeighted Lz α u (t,x)) := by
    ext i
    fin_cases i <;> simp [WfieldR,pipeLift,mkSpace3]
  rw [mean_rate_formula hc ht hx]
  dsimp only [meanSource,meanAdvection,meanDiffusion]
  rw [hlift]
  dsimp only [meanWeighted]
  erw [hrate]
  dsimp only [axialMeanR]
  simp only [map_smul]
  module

def DiskEquation (law : DiskLaw) (ν c : ℝ) : Prop :=
  ∀ ⦃d l v h g⦄, law d l v h g → d + ν • l - (c * ν) • v = h + g

theorem disk_equation {Lz ν c T Tmax : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T < Tmax) (k : DiskLevel) :
    DiskEquation (diskLaw k Lz (c * ν) T u P) ν c := by
  intro d l v h g hlaw
  obtain ⟨b,z,hb,_,hz,hobs⟩ := hlaw
  apply Lp.ext
  filter_upwards [hobs,Lp.coeFn_sub (d + ν • l) ((c * ν) • v),Lp.coeFn_add d (ν • l),
    Lp.coeFn_smul ν l,Lp.coeFn_smul (c * ν) v,Lp.coeFn_add h g] with p hp h₁ h₂ h₃ h₄ h₅
  simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  split at hp
  · rename_i hpt
    let x := mkSpace3 (p.2 0) (p.2 1) 0
    let q := (p.1,x)
    have hq : q ∈ Ioo 0 Tmax ×ˢ PipeOpen :=
      ⟨⟨hb.trans_lt hpt.1.1,hpt.1.2.trans (hz.trans_lt hT)⟩,hpt.2⟩
    obtain ⟨hd,hl,hv,hh,hg⟩ := hp
    ext i
    obtain ⟨D,hD,heD⟩ := hd i
    obtain ⟨L,hL',heL⟩ := hl i
    obtain ⟨V,hV,heV⟩ := hv i
    obtain ⟨H,hH,heH⟩ := hh i
    obtain ⟨G,hG,heG⟩ := hg i
    have he : D + ν • L - (c * ν) • V = H + G := by
      refine ((hD.add (hL'.scale ν)).sub (hV.scale (c * ν))).eq (hH.add hG) ?_
      filter_upwards [(isOpen_Ioo.prod pipeOpen_isOpen).mem_nhds hq] with y hy
      exact mean_equation hL hs hy.1 hy.2
    have ht := congrArg (diskAxis k i) he
    simp only [map_add,map_sub,map_smul,heD,heL,heV,heH,heG,PiLp.sub_apply,PiLp.add_apply,
      PiLp.smul_apply,smul_eq_mul] at ht ⊢
    linarith only [ht]
  · obtain ⟨hd,hl,hv,hh,hg⟩ := hp
    simp [hd,hl,hv,hh,hg]

end PipePoiseuille
