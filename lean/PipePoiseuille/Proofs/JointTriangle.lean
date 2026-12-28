-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointTotal
public import PipePoiseuille.Proofs.DrivenKinetic
public import PipePoiseuille.Proofs.DrivenStokes

/-!
# Appendix E. Combining the data response and the forced response

The projected difference is an almost-everywhere identity on each spatial
slice. Use H¹ regularity up to the initial time and H² only at positive times.
-/

@[expose] public section

namespace PipePoiseuille

open MeasureTheory Set

private lemma triangle_H1_sub {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
    |normH1Pipe Lz f - normH1Pipe Lz g| ≤ normH1Pipe Lz (fun x => f x - g x) := by
  let v (u : Space3 → Space3) := mkSpace2 (normL2Pipe Lz u) (normGradL2Pipe Lz u)
  have hv (u : Space3 → Space3) : ‖v u‖ = normH1Pipe Lz u := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  rw [← hv f, ← hv g]
  refine (abs_norm_sub_norm_le (v f) (v g)).trans ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  exact Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (abs_nonneg _) (normL2Pipe_sub_le hf.1 hg.1) 2)
    (pow_le_pow_left₀ (abs_nonneg _) (normGradL2Pipe_sub_le hL hf hg) 2))

/-- Both energies of the linear data response decrease when its weight is lowered. -/
theorem joint_driven_weight {Lz ν σ ρ Tmax : ℝ} {u₀ : Space3 → Space3} {v : RealFlow}
    {Q : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hn : 0 < ν) (hρ : 0 ≤ ρ) (hs : ρ ≤ σ)
    (hv : DrivenOn 0 Lz ν u₀ Tmax v Q) {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) Tmax) :
    jointE0 Lz ν ρ v T ≤ jointE0 Lz ν σ v T ∧ jointE1 Lz ν ρ v T ≤ jointE1 Lz ν σ v T := by
  have h1 (s : ℝ) (h : s ∈ Icc (0 : ℝ) T) : InH1Pipe Lz (v s) :=
    (hv.2.1 s h.1 (h.2.trans_lt ht.2)).1.1
  have hc : ContinuousOn (fun s => normH1Pipe Lz (v s)) (Icc (0 : ℝ) T) := by
    rw [Metric.continuousOn_iff]
    intro t h ε hε
    obtain ⟨δ, hδ, hcont⟩ := hv.2.2.2.1 t h.1 (h.2.trans_lt ht.2) ε hε
    refine ⟨δ, hδ, fun s hs' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    exact (triangle_H1_sub hL (h1 s hs') (h1 t h)).trans_lt
      (hcont s hs'.1 (hs'.2.trans_lt ht.2) hd)
  exact joint_weight_of_regular hL hn hρ hs ht.1.le h1
    (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (hv.2.2.2.2.1 T ht.1 ht.2)
    (hv.2.2.2.2.2.2.1.1.mono (Set.prod_mono (Ioo_subset_Ioo le_rfl ht.2.le) Subset.rfl))
    (fun s h => (hv.2.2.2.2.2.1 s h.1 (h.2.trans ht.2)).2.1)

/-! ## Spatial slices -/

private lemma triangle_fluctuation_sub {Lz σ s : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
    fluctuation Lz σ s (f - g) =ᵐ[pipeMeasure Lz]
      fun x => fluctuation Lz σ s f x - fluctuation Lz σ s g x := by
  filter_upwards [nonZeroAxialR_sub hL hf.1 hg.1] with x hx
  unfold fluctuation
  exact (congrArg (Real.exp (σ * s) • ·) hx).trans (smul_sub _ _ _)

private lemma triangle_fluctuation_H1 {Lz σ s : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH1Pipe Lz f) : InH1Pipe Lz (fluctuation Lz σ s f) := by
  have hd (i : Fin 3) := hasWeakDerivPipe_smul (Real.exp (σ * s))
    (nonZeroAxialR_hasWeakDerivPipe hL hf i)
  exact ⟨(hd 0).1, fun i => ⟨_, hd i⟩⟩

private lemma triangle_fluctuation_H2 {Lz σ s : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH2Pipe Lz f) : InH2Pipe Lz (fluctuation Lz σ s f) := by
  refine ⟨triangle_fluctuation_H1 hL hf.1, fun i => ?_⟩
  have he := (real_weakDerivPipe_eq_ae hL (hasWeakDerivPipe_smul (Real.exp (σ * s))
    (nonZeroAxialR_hasWeakDerivPipe hL hf.1 i))).symm
  have h := triangle_fluctuation_H1 (σ := σ) (s := s) hL (hf.2 i)
  exact ⟨h.1.ae_eq he, fun j => ⟨_, weak_congr (real_weak h j) he (ae_of_all _ fun _ => rfl)⟩⟩

private lemma triangle_H2_congr {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : InH2Pipe Lz f) (he : f =ᵐ[pipeMeasure Lz] g) :
    normH2Pipe Lz f = normH2Pipe Lz g := by
  unfold normH2Pipe normHessL2Pipe
  rw [normH1Pipe_congr_ae hL hf.1 he]
  have hess (i j : Fin 3) :
      normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j g)) =
      normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j f)) := by
    have hd := real_weakDerivPipe_eq_ae hL
      (weak_congr (real_weak hf.1 j) he (ae_of_all _ fun _ => rfl))
    exact normL2Pipe_congr_ae (real_weakDerivPipe_eq_ae hL
      (weak_congr (real_weak (hf.2 j) i) hd.symm (ae_of_all _ fun _ => rfl)))
  simp_rw [hess]

private lemma triangle_slices {Lz σ s : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
    let w := fluctuation Lz σ s
    normL2Pipe Lz (w f) ≤ normL2Pipe Lz (w g) + normL2Pipe Lz (w (f - g)) ∧
    normGradL2Pipe Lz (w f) ≤ normGradL2Pipe Lz (w g) + normGradL2Pipe Lz (w (f - g)) ∧
    normH1Pipe Lz (w f) ≤ normH1Pipe Lz (w g) + normH1Pipe Lz (w (f - g)) := by
  intro w
  have hu : InH1Pipe Lz (w f) := triangle_fluctuation_H1 hL hf
  have hv : InH1Pipe Lz (w g) := triangle_fluctuation_H1 hL hg
  have hd : InH1Pipe Lz (w (f - g)) := triangle_fluctuation_H1 hL
    ⟨hf.1.sub hg.1, fun i => ⟨_, real_weak_sub (real_weak hf i) (real_weak hg i)⟩⟩
  have he : w (f - g) =ᵐ[pipeMeasure Lz] fun x => w f x - w g x :=
    triangle_fluctuation_sub hL hf hg
  rw [normL2Pipe_congr_ae he, normGradL2Pipe_congr_ae hL hd he, normH1Pipe_congr_ae hL hd he]
  exact ⟨sub_le_iff_le_add'.mp ((le_abs_self _).trans (normL2Pipe_sub_le hu.1 hv.1)),
    sub_le_iff_le_add'.mp ((le_abs_self _).trans (normGradL2Pipe_sub_le hL hu hv)),
    sub_le_iff_le_add'.mp ((le_abs_self _).trans (triangle_H1_sub hL hu hv))⟩

private lemma triangle_slice_H2 {Lz σ s : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : InH2Pipe Lz f) (hg : InH2Pipe Lz g) (hd : InH2Pipe Lz (f - g)) :
    let w := fluctuation Lz σ s
    normH2Pipe Lz (w f) ≤ normH2Pipe Lz (w g) + normH2Pipe Lz (w (f - g)) := by
  have he := triangle_fluctuation_sub (σ := σ) (s := s) hL hf.1 hg.1
  dsimp only
  rw [triangle_H2_congr hL (triangle_fluctuation_H2 hL hd) he]
  exact normH2Pipe_le_add_sub hL (triangle_fluctuation_H2 hL hf) (triangle_fluctuation_H2 hL hg)

/-! ## Time suprema, dissipation and square sums -/

private lemma triangle_sup {T : ℝ} (ht : 0 ≤ T) {f g d : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) (hd : ContinuousOn d (Icc (0 : ℝ) T))
    (hf : 0 ≤ f 0) (hle : ∀ s ∈ Icc (0 : ℝ) T, f s ≤ g s + d s) :
    0 ≤ sSup (f '' Icc 0 T) ∧
      sSup (f '' Icc 0 T) ≤ sSup (g '' Icc 0 T) + sSup (d '' Icc 0 T) := by
  have hb : ∀ y ∈ f '' Icc 0 T, y ≤ sSup (g '' Icc 0 T) + sSup (d '' Icc 0 T) := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hle s hs).trans (add_le_add
      (le_csSup (isCompact_Icc.image_of_continuousOn hg).bddAbove ⟨s, hs, rfl⟩)
      (le_csSup (isCompact_Icc.image_of_continuousOn hd).bddAbove ⟨s, hs, rfl⟩))
  have h0 : f 0 ∈ f '' Icc 0 T := ⟨0, ⟨le_rfl, ht⟩, rfl⟩
  exact ⟨hf.trans (le_csSup ⟨_, hb⟩ h0), csSup_le ⟨_, h0⟩ hb⟩

private lemma triangle_cont_memLp {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) T)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  rw [memLp_two_iff_integrable_sq_norm
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hf.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma triangle_time {T : ℝ} {f g d : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hd : MemLp d 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hle : ∀ s ∈ Ioo (0 : ℝ) T, 0 ≤ f s ∧ f s ≤ g s + d s) :
    0 ≤ timeL2 T f ∧ timeL2 T f ≤ timeL2 T g + timeL2 T d := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold timeL2 timeLp
  rw [← ENNReal.toReal_add hg.ne hd.ne]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg.ne, hd.ne⟩)
    (le_trans (eLpNorm_mono_ae hf.aestronglyMeasurable ?_)
      (eLpNorm_add_le (f := g) (g := d) (by norm_num)))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  obtain ⟨h0, h⟩ := hle s hs
  rw [Pi.add_apply, Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans h)]
  exact h

-- Put the supremum and the viscosity-scaled time norm in the Euclidean plane.
private lemma triangle_energy {ν x y a b c d : ℝ} (hn : 0 < ν)
    (hx : 0 ≤ x ∧ x ≤ a + c) (hy : 0 ≤ y ∧ y ≤ b + d) :
    Real.sqrt (x ^ 2 + ν * y ^ 2) ≤
      Real.sqrt (a ^ 2 + ν * b ^ 2) + Real.sqrt (c ^ 2 + ν * d ^ 2) := by
  let p (r s : ℝ) := mkSpace2 r (Real.sqrt ν * s)
  have hp (r s : ℝ) : ‖p r s‖ = Real.sqrt (r ^ 2 + ν * s ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change Real.sqrt (r ^ 2 + (Real.sqrt ν * s) ^ 2) = _
    rw [mul_pow, Real.sq_sqrt hn.le]
  have he : p (a + c) (b + d) = p a b + p c d := by
    ext i
    fin_cases i <;> simp [p, mkSpace2, mul_add]
  calc
    _ ≤ Real.sqrt ((a + c) ^ 2 + ν * (b + d) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hx.1 hx.2 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 2) hn.le))
    _ ≤ _ := by
      rw [← hp, he, ← hp, ← hp]
      exact norm_add_le _ _

private lemma triangle_twice {x a b : ℝ} (hx : 0 ≤ x) (h : x ≤ a + b) :
    x ≤ 2 * (a + b) :=
  h.trans (le_mul_of_one_le_left (hx.trans h) one_le_two)

/-- Combine the weighted nonzero modes of the data and forced responses. -/
theorem joint_triangle {Lz ν σ Tmax : ℝ} {u₀ : Space3 → Space3} {u v : RealFlow}
    {P Q : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hn : 0 < ν) (hs : 0 ≤ σ)
    (sol : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hv : DrivenOn 0 Lz ν u₀ Tmax v Q)
    (hd : DrivenOn u Lz ν 0 Tmax (u - v) (P - Q)) {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) Tmax) :
    jointE0 Lz ν σ u T ≤ 2 * (jointE0 Lz ν σ v T + jointE0 Lz ν σ (u - v) T) ∧
    jointE1 Lz ν σ u T ≤ 2 * (jointE1 Lz ν σ v T + jointE1 Lz ν σ (u - v) T) := by
  have hu := driven_self sol
  have low (s : ℝ) (h : s ∈ Icc (0 : ℝ) T) :=
    triangle_slices (σ := σ) (s := s) hL
      (hu.2.1 s h.1 (h.2.trans_lt ht.2)).1.1 (hv.2.1 s h.1 (h.2.trans_lt ht.2)).1.1
  have hL2 := triangle_sup (f := fun s => normL2Pipe Lz (fluctuation Lz σ s (u s))) ht.1.le
    (Driven.fluctuation_normL2_continuousOn (μ := σ) hL hv ht.2)
    (Driven.fluctuation_normL2_continuousOn (μ := σ) hL hd ht.2)
    ENNReal.toReal_nonneg (fun s h => (low s h).1)
  have hH1 := triangle_sup (f := fun s => normH1Pipe Lz (fluctuation Lz σ s (u s))) ht.1.le
    (Driven.fluctuation_normH1_continuousOn (μ := σ) hL hv ht.2)
    (Driven.fluctuation_normH1_continuousOn (μ := σ) hL hd ht.2)
    (Real.sqrt_nonneg _) (fun s h => (low s h).2.2)
  have hGrad := triangle_time
    (triangle_cont_memLp (Driven.fluctuation_normGrad_continuousOn (μ := σ) hL hu ht.2))
    (triangle_cont_memLp (Driven.fluctuation_normGrad_continuousOn (μ := σ) hL hv ht.2))
    (triangle_cont_memLp (Driven.fluctuation_normGrad_continuousOn (μ := σ) hL hd ht.2))
    (fun s h => ⟨Real.sqrt_nonneg _, (low s (Ioo_subset_Icc_self h)).2.1⟩)
  have hH2 := triangle_time
    (Driven.fluctuation_normH2_memLp hL hs hu ht).2
    (Driven.fluctuation_normH2_memLp hL hs hv ht).2
    (Driven.fluctuation_normH2_memLp hL hs hd ht).2 (by
      intro s h
      have hs' : s ∈ Ioo (0 : ℝ) Tmax := ⟨h.1, h.2.trans ht.2⟩
      exact ⟨Real.sqrt_nonneg _, triangle_slice_H2 (σ := σ) (s := s) hL
        (hu.2.2.2.2.2.2.1.2 s hs').1 (hv.2.2.2.2.2.2.1.2 s hs').1
        (hd.2.2.2.2.2.2.1.2 s hs').1⟩)
  refine ⟨triangle_twice (Real.sqrt_nonneg _) ?_,
    triangle_twice (Real.sqrt_nonneg _) (triangle_energy hn hH1 hH2)⟩
  unfold jointE0
  simp only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_add]
  exact mul_le_mul_of_nonneg_left (triangle_energy hn hL2 hGrad) (Real.sqrt_nonneg _)

end PipePoiseuille
