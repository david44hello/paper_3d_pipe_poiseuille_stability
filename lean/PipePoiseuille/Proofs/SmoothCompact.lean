-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.CellSamples

/-!
# Total boundedness of the smooth H¹ ball
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

namespace CompactPipe

variable {Lz C : ℝ}

def smoothBall (Lz C : ℝ) : Set (PipeVelocity Lz) :=
  {X | ∃ u, IsSmoothPeriodicPipe Lz u ∧ normH1Pipe Lz u ≤ C ∧ ∀ᵐ x ∂pipeMeasure Lz, X x = u x}

private lemma grid_error {ε d : ℝ} (hC : 0 < C) (hε : 0 < ε) (hd : d = ε/(60*C))
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x^2 ≤ y^2 + 48*d^2*z^2) (hy' : y < ε/2) (hz' : z ≤ 4*C) : x < ε := by
  have he : 48*d^2*(4*C)^2 = 48*(ε/60)^2*4^2 := by rw [hd]; field_simp
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' 2) (show 0 ≤ 48*d^2 by positivity)
  have h₂ := pow_le_pow_left₀ hy hy'.le 2
  apply (sq_lt_sq₀ hx hε.le).mp
  linarith only [h,h₁,h₂,he,sq_pos_of_pos hε]

private lemma finite_codes {E : Type} [NormedAddCommGroup E] [ProperSpace E] (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) {α : Type} (U : α → E) (hU : ∀ x, ‖U x‖ ≤ C) :
    ∃ (β : Type) (_ : Fintype β) (code : α → β),
      ∀ x y, code x = code y → ‖U x - U y‖ < ε/2 := by
  obtain ⟨s,hf,hs⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E) C).totallyBounded (ε/4) (by positivity)
  have ht (x) : ∃ z : s, dist (U x) z < ε/4 := by
    have h := hs (show U x ∈ Metric.closedBall (0 : E) C by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hU x)
    simp only [mem_iUnion,Metric.mem_ball] at h
    obtain ⟨z,hz,hd⟩ := h
    exact ⟨⟨z,hz⟩,hd⟩
  choose c hc using ht
  refine ⟨s,hf.fintype,c,fun x y he => ?_⟩
  have hh := hc x
  rw [he] at hh
  rw [← dist_eq_norm]
  linarith only [dist_triangle_right (U x) (U y) (c y : E),hh,hc y]

lemma smooth_total (hL : 0 < Lz) (hC : 0 < C) : TotallyBounded (smoothBall Lz C) := by
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  let d := ε/(60*C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨ι,inst,S,hcov,hdis,hm,hc,hK,hdiam⟩ := pipe_partition Lz hd
  choose u hu hnorm he using fun p : smoothBall Lz C => p.property
  have hb (p) : ‖sample S (u p)‖ ≤ C :=
    (sample_bound hcov hdis hm hK (hu p).1.continuous).trans (hnorm p)
  obtain ⟨β,ib,code,hcode⟩ := finite_codes C hε (fun p => sample S (u p)) hb
  refine ⟨β,ib,code,fun p q hpq => ?_⟩
  have hv : IsSmoothPeriodicPipe Lz (u p - u q) :=
    ⟨(hu p).1.sub (hu q).1,fun x => by rw [Pi.sub_apply,Pi.sub_apply,(hu p).2 x,(hu q).2 x]⟩
  have ha : normH1Pipe Lz (u p - u q) ≤ 4*C := by
    have h := H1_mix_bound hL ((hu p).h1 hL) ((hu q).h1 hL) 1 (-1)
    simp only [one_smul,neg_smul,← sub_eq_add_neg,norm_neg,norm_one,one_mul] at h
    linarith only [h,hnorm p,hnorm q]
  have heq : ∀ᵐ x ∂pipeMeasure Lz, (p.val-q.val) x = (u p - u q) x := by
    filter_upwards [he p,he q,Lp.coeFn_sub p.val q.val] with x h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₁,h₂]
    rfl
  rw [dist_eq_norm,pipe_norm_ae heq]
  apply grid_error hC hε (d := d) rfl ENNReal.toReal_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    (sample_error hL hcov hdis hm hc hK hdiam hv) _ ha
  rw [sample_sub hK (hu p).1.continuous (hu q).1.continuous]
  exact hcode p q hpq

end CompactPipe

end PipePoiseuille
