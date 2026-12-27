-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DriftBound
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuation of the Stokes solution by a contraction on the forcing
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν r d : ℝ}

def ScaledOnto (Lz ν r : ℝ) : Prop :=
  ∀ f, MemLp f 2 (pipeMeasure Lz) → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
    ∃ u, ScaledSol Lz ν r f u

private lemma scaled_start
    (hs : ∀ f, MemLp f 2 (pipeMeasure Lz) → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      ∃ u, ShiftedStokes Lz ν 2 f u) : ScaledOnto Lz ν 0 := by
  intro f hm hf
  obtain ⟨u,hd,hh,hc,hp,hw,p,h₁,h₂,he⟩ := hs _ hm hf
  refine ⟨u,hd,hh,hc,hp,hw,p,h₁,h₂,?_⟩
  filter_upwards [he] with x hx
  simp only [sub_zero,Complex.ofReal_one,one_smul,Pi.add_apply,← hx,driftField,liftField]
  abel

private lemma drift_lipschitz (hL : 0 < Lz) (hν : 0 < ν) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {X Y A B : MeanField Lz} {u v : Space3 → Space3C}
    (hu : ScaledSol Lz ν r X.val u) (hv : ScaledSol Lz ν r Y.val v)
    (ha : ∀ᵐ x ∂pipeMeasure Lz, A.val x = driftField Lz u x)
    (hb : ∀ᵐ x ∂pipeMeasure Lz, B.val x = driftField Lz v x) :
    ‖A-B‖ ≤ driftCost ν * ‖X-Y‖ := by
  have he : ∀ᵐ x ∂pipeMeasure Lz, (A.val-B.val) x = driftField Lz (u-v) x := by
    filter_upwards [ha,hb,Lp.coeFn_sub A.val B.val,drift_diff hL hu.1.1.1 hv.1.1.1]
      with x h₁ h₂ h₃ h₄
    rw [h₃,Pi.sub_apply,h₁,h₂,h₄]
  change ‖A.val - B.val‖ ≤ driftCost ν * ‖X.val - Y.val‖
  rw [pipe_norm_ae he,pipe_norm_ae (Lp.coeFn_sub X.val Y.val)]
  exact (hu.sub hL hv).bound hL hν hr hr' ((Lp.memLp _).sub (Lp.memLp _))

private lemma scale_distance {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X Y : E) (hd : 0 < d) :
    ‖(d : ℂ) • X - (d : ℂ) • Y‖ = d * ‖X - Y‖ := by
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hd.le]

theorem continuation_step (hL : 0 < Lz) (hν : 0 < ν) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : 0 < d) (hsmall : d * driftCost ν < 1)
    (hs : ScaledOnto Lz ν r) : ScaledOnto Lz ν (r + d) := by
  intro f hm hf
  choose u hu using fun X : MeanField Lz => hs X.val (Lp.memLp _) (meanField_ae hL X)
  let Z := asField hL hm hf
  let D (X : MeanField Lz) :=
    asField hL (drift_mem (hu X).1) (drift_mean hL (hu X).1 (hu X).2.1)
  have hD (X) : ∀ᵐ x ∂pipeMeasure Lz, (D X).val x = driftField Lz (u X) x :=
    asField_ae hL _ _
  let Φ := fun X : MeanField Lz => Z - (d : ℂ) • D X
  have hp : 0 ≤ d * driftCost ν := by unfold driftCost; positivity
  have hc : ContractingWith (⟨_,hp⟩ : NNReal) Φ := by
    refine ⟨hsmall,LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
    change dist (Z - (d : ℂ) • D X) (Z - (d : ℂ) • D Y) ≤ d * driftCost ν * dist X Y
    erw [dist_sub_left,dist_eq_norm,dist_eq_norm,scale_distance (D X) (D Y) hd,mul_assoc]
    exact mul_le_mul_of_nonneg_left (drift_lipschitz hL hν hr hr' (hu X) (hu Y) (hD X) (hD Y)) hd.le
  obtain ⟨X,hX,_,_⟩ := hc.exists_fixedPoint 0 (by simp)
  have hfix : Z.val - (d : ℂ) • (D X).val = X.val :=
    congrArg Subtype.val (show Z - (d : ℂ) • D X = X from hX)
  refine ⟨u X, IsResolventSol.forcing_ae (hu X) ?_⟩
  have he := Lp.coeFn_sub Z.val ((d : ℂ) • (D X).val)
  rw [hfix] at he
  filter_upwards [he,Lp.coeFn_smul (d : ℂ) (D X).val,hD X,asField_ae hL hm hf] with x hx hy hz hw
  change Z.val x = f x at hw
  simp only [Pi.add_apply,Pi.smul_apply,hx,Pi.sub_apply,hy,hz,hw]
  push_cast
  module

theorem stokes_to_positive (hL : 0 < Lz) (hν : 0 < ν)
    (hs : ∀ f, MemLp f 2 (pipeMeasure Lz) → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      ∃ u, ShiftedStokes Lz ν 2 f u) :
    ∀ f, MemLp f 2 (pipeMeasure Lz) → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      ∃ u, IsResolventSol Lz ν 2 f u := by
  obtain ⟨n,hn⟩ := exists_nat_gt (driftCost ν)
  have hn0 : 0 < (n : ℝ) := lt_trans (by unfold driftCost; positivity) hn
  let d := (n : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hn0
  have he : (n : ℝ) * d = 1 := mul_inv_cancel₀ hn0.ne'
  have hb : d * driftCost ν < 1 := (inv_mul_lt_iff₀ hn0).mpr (by rw [mul_one]; exact hn)
  have hit (j : ℕ) (hj : j ≤ n) : ScaledOnto Lz ν (j*d) := by
    induction j with
    | zero => simpa using scaled_start hs
    | succ j ih =>
      have hle : j ≤ n := by omega
      have hle' : (j : ℝ)*d ≤ 1 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hd.le).trans_eq he
      rw [Nat.cast_succ,add_mul,one_mul]
      exact continuation_step hL hν (by positivity) hle' hd hb (ih hle)
  have h := hit n le_rfl
  rw [he] at h
  simpa only [ScaledOnto,ScaledSol,sub_self,Complex.ofReal_zero,zero_smul,add_zero] using h

end PipePoiseuille
