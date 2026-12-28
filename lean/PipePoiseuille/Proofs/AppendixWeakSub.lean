-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixWeakDefs
public import PipePoiseuille.Proofs.StokesDataBuild

/-! # Appendix E. Subtraction of two Sobolev momentum equations at a fixed time -/

@[expose] public section
noncomputable section
namespace PipePoiseuille.WeakNS

open MeasureTheory

variable {L : ℝ}

/-! The same weak derivative calculation applies to velocities and pressures. -/
section Derivatives

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f g : Space3 → F}

private lemma chosen_deriv (hf : InH1Pipe L f) (i : Fin 3) :
    HasWeakDerivPipe L i f (weakDerivPipe L i f) := by
  rw [weakDerivPipe, dite_eq_left (hf.2 i)]
  exact (hf.2 i).choose_spec

private lemma weak_sub (hf : InH1Pipe L f) (hg : InH1Pipe L g) (i : Fin 3) :
    HasWeakDerivPipe L i (f - g) (weakDerivPipe L i f - weakDerivPipe L i g) := by
  have df := chosen_deriv hf i
  have dg := chosen_deriv hg i
  refine ⟨hf.1.sub hg.1, df.2.1.sub dg.2.1, fun φ hφ => ?_⟩
  have hc := pipe_continuous_l2 hφ.1.1.continuous L
  have hd := pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) L
  simp only [Pi.sub_apply, smul_sub]
  erw [integral_sub (memLp_one_iff_integrable.mp (hd.smul hf.1))
      (memLp_one_iff_integrable.mp (hd.smul hg.1)),
    integral_sub (memLp_one_iff_integrable.mp (hc.smul df.2.1))
      (memLp_one_iff_integrable.mp (hc.smul dg.2.1)),
    df.2.2 φ hφ, dg.2.2 φ hφ]
  abel

private lemma h1_sub (hf : InH1Pipe L f) (hg : InH1Pipe L g) :
    InH1Pipe L (f - g) :=
  ⟨hf.1.sub hg.1, fun i => ⟨_, weak_sub hf hg i⟩⟩

private lemma deriv_sub (hL : 0 < L) (hf : InH1Pipe L f) (hg : InH1Pipe L g) (i : Fin 3) :
    ∀ᵐ x ∂pipeMeasure L, weakDerivPipe L i (f - g) x =
      weakDerivPipe L i f x - weakDerivPipe L i g x :=
  weak_unique hL (chosen_deriv (h1_sub hf hg) i) (weak_sub hf hg i)

end Derivatives

variable {u v : V}

-- Transfer the second derivatives to the chosen first derivative representative.
private lemma h2_lap_sub (hL : 0 < L) (hu : InH2Pipe L u) (hv : InH2Pipe L v) :
    InH2Pipe L (u - v) ∧
      ∀ᵐ x ∂pipeMeasure L, weakLapPipe L (u - v) x = weakLapPipe L u x - weakLapPipe L v x := by
  have hess (i j : Fin 3) : HasWeakDerivPipe L j (weakDerivPipe L i (u - v))
      (weakDerivPipe L j (weakDerivPipe L i u) - weakDerivPipe L j (weakDerivPipe L i v)) :=
    weak_congr (weak_sub (hu.2 i) (hv.2 i) j)
      ((deriv_sub hL hu.1 hv.1 i).mono fun _ hx => hx.symm) (ae_of_all _ fun _ => rfl)
  have h1 (i : Fin 3) : InH1Pipe L (weakDerivPipe L i (u - v)) :=
    ⟨(hess i i).1, fun j => ⟨_, hess i j⟩⟩
  refine ⟨⟨h1_sub hu.1 hv.1, h1⟩, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i => weak_unique hL (chosen_deriv (h1 i) i) (hess i i)]
    with x hx
  unfold weakLapPipe
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => hx i

/-! ## No-slip and divergence conditions -/

private lemma h1_triangle (hL : 0 < L) (hu : InH1Pipe L u) (hv : InH1Pipe L v) :
    normH1Pipe L (u - v) ≤ normH1Pipe L u + normH1Pipe L v := by
  let pair (f : V) := mkSpace2 (normL2Pipe L f) (normGradL2Pipe L f)
  have hp (f : V) : ‖pair f‖ = normH1Pipe L f := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hw := h1_sub hu hv
  have hb : ‖pair u - pair (u - v)‖ ≤ normH1Pipe L (fun x => u x - (u - v) x) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sqrt_le_sqrt (add_le_add
      (pow_le_pow_left₀ (abs_nonneg _) (normL2Pipe_sub_le hu.1 hw.1) 2)
      (pow_le_pow_left₀ (abs_nonneg _) (normGradL2Pipe_sub_le hL hu hw) 2))
  have h := norm_sub_norm_le (pair (u - v)) (pair u)
  rw [norm_sub_rev, hp, hp] at h
  rw [show (fun x => u x - (u - v) x) = v from funext fun x => sub_sub_cancel _ _] at hb
  exact sub_le_iff_le_add'.mp (h.trans hb)

private lemma test_h1 (hL : 0 < L) (hu : IsSmoothPeriodicPipeTest L u) :
    InH1Pipe L u :=
  ⟨pipe_continuous_l2 hu.1.1.continuous L, fun i => ⟨partial3 i u,
    real_vector_classical hL hu.1.1.continuous.continuousOn
      (hu.1.1.differentiable (by simp)).differentiableOn
      (test_partial_continuous hu.1.1 i).continuousOn (fun _ _ => rfl) (fun x _ => hu.1.2 x)⟩⟩

private lemma test_sub (hu : IsSmoothPeriodicPipeTest L u) (hv : IsSmoothPeriodicPipeTest L v) :
    IsSmoothPeriodicPipeTest L (u - v) := by
  obtain ⟨⟨hu, hp⟩, a, ha, hua⟩ := hu
  obtain ⟨⟨hv, hq⟩, b, hb, hvb⟩ := hv
  refine ⟨⟨hu.sub hv, fun x => ?_⟩, max a b, max_lt ha hb, fun x hx => ?_⟩
  · rw [Pi.sub_apply, Pi.sub_apply, hp, hq]
  · rw [Pi.sub_apply, hua x (le_of_max_le_left hx), hvb x (le_of_max_le_right hx), sub_zero]

private lemma sigma_sub (hL : 0 < L) (hu : InH10SigmaPipeR L u) (hv : InH10SigmaPipeR L v) :
    InH10SigmaPipeR L (u - v) := by
  refine ⟨⟨h1_sub hu.1.1 hv.1.1, ?_⟩, hu.2.1.sub hv.2.1, ?_⟩
  · intro ε hε
    obtain ⟨a, ha, hua⟩ := hu.1.2 _ (half_pos hε)
    obtain ⟨b, hb, hvb⟩ := hv.1.2 _ (half_pos hε)
    refine ⟨a - b, test_sub ha hb, ?_⟩
    have he : (fun x => (u - v) x - (a - b) x) = (u - a) - (v - b) := by
      funext x
      simp only [Pi.sub_apply]
      abel
    rw [he]
    exact (h1_triangle hL (h1_sub hu.1.1 (test_h1 hL ha)) (h1_sub hv.1.1 (test_h1 hL hb))).trans_lt
      ((add_lt_add hua hvb).trans_eq (add_halves ε))
  · intro φ hφ
    have hc : Continuous (grad3R φ) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun i => test_partial_continuous hφ.1 i)
    have hm := pipe_continuous_l2 hc L
    simp only [Pi.sub_apply, inner_sub_left]
    erw [integral_sub (real_inner_integrable hu.2.1 hm) (real_inner_integrable hv.2.1 hm),
      hu.2.2 φ hφ, hv.2.2 φ hφ, sub_zero]

/-! ## Momentum balance -/

private lemma adv_difference {x : Space3} (hd : ∀ i, weakDerivPipe L i (u - v) x =
    weakDerivPipe L i u x - weakDerivPipe L i v x) :
    adv L (u - v) u x + adv L v (u - v) x = adv L u u x - adv L v v x := by
  unfold adv
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd i, Pi.sub_apply, PiLp.sub_apply, sub_smul, smul_sub]
  abel

/-- The velocity difference obeys the linear balance with the two convection terms
obtained by subtracting in each argument in turn. -/
theorem difference {L ν : ℝ} {u v d e : V} {p q : Space3 → ℝ}
    (hL : 0 < L) (hu : At L ν u d p (-adv L u u)) (hv : At L ν v e q (-adv L v v)) :
    At L ν (u - v) (d - e) (p - q) (-(adv L (u - v) u + adv L v (u - v))) := by
  obtain ⟨hu₀, hu₂, hp, hd, heu⟩ := hu
  obtain ⟨hv₀, hv₂, hq, he, hev⟩ := hv
  obtain ⟨hw₂, hlap⟩ := h2_lap_sub hL hu₂ hv₂
  refine ⟨sigma_sub hL hu₀ hv₀, hw₂, h1_sub hp hq, hd.sub he, ?_⟩
  filter_upwards [heu, hev, hlap, ae_all_iff.mpr (deriv_sub hL hu₂.1 hv₂.1),
    ae_all_iff.mpr (deriv_sub hL hp hq)] with x hux hvx hl hdu hdp
  have hg : grad L (p - q) x = grad L p x - grad L q x := by
    ext i
    exact hdp i
  rw [Pi.neg_apply, Pi.add_apply, adv_difference hdu, hl, hdu 2, hg]
  simp only [Pi.sub_apply, Pi.neg_apply, pipeLift_neg, map_sub, smul_sub] at hux hvx ⊢
  refine Eq.trans ?_ ((congrArg₂ (· - ·) hux hvx).trans ?_) <;> abel

end PipePoiseuille.WeakNS
