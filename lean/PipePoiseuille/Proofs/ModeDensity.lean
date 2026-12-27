-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModePhysical

/-!
# Convergence of the modal norms along a Sobolev approximation

The projection onto one frequency is a contraction in L², H¹ and H².
Convergence of a sequence of fields therefore passes to each frequency.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz : ℝ} {f g : Space3 → Space3C} {G : ℕ → Space3 → Space3C}

lemma l2_tendsto (hG : ∀ j, MemLp (G j) 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz))
    (h : Tendsto (fun j => normL2Pipe Lz (G j - g)) atTop (𝓝 0)) :
    Tendsto (fun j => normL2Pipe Lz (G j)) atTop (𝓝 (normL2Pipe Lz g)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) h
  have h₁ := abs_norm_sub_norm_le ((hG j).toLp (G j)) (hg.toLp g)
  rw [← MemLp.toLp_sub,Lp.norm_toLp,Lp.norm_toLp,Lp.norm_toLp] at h₁
  exact h₁

lemma part_tendsto {a : ℕ → ℝ} {b : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ^ 2 ≤ b j ^ 2) (hb₀ : ∀ j, 0 ≤ b j)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) :=
  squeeze_zero ha (fun j => (sq_le_sq₀ (ha j) (hb₀ j)).mp (hab j)) hb

lemma h1_parts (f : Space3 → Space3C) : normL2Pipe Lz f ^ 2 ≤ normH1Pipe Lz f ^ 2 ∧
    ∀ i, normL2Pipe Lz (weakDerivPipe Lz i f) ^ 2 ≤ normH1Pipe Lz f ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i f) ^ 2 by positivity)
  rw [normH1Pipe,Real.sq_sqrt (by positivity),normGradL2Pipe,hs]
  refine ⟨le_add_of_nonneg_right (by positivity),fun i => ?_⟩
  exact (Finset.single_le_sum (f := fun i => normL2Pipe Lz (weakDerivPipe Lz i f) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

lemma h2_parts (f : Space3 → Space3C) : normH1Pipe Lz f ^ 2 ≤ normH2Pipe Lz f ^ 2 ∧
    ∀ i j, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j f)) ^ 2 ≤ normH2Pipe Lz f ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j f)) ^ 2 by positivity)
  rw [normH2Pipe,Real.sq_sqrt (by positivity),normHessL2Pipe,hs]
  refine ⟨le_add_of_nonneg_right (by positivity),fun i j => ?_⟩
  exact ((Finset.single_le_sum (f := fun j => normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j f)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j f)) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))).trans
    (le_add_of_nonneg_left (sq_nonneg _))

lemma sub_form (u v : Space3 → Space3C) : u - v = (1 : ℂ) • u + (-1 : ℂ) • v := by
  rw [one_smul,neg_one_smul,sub_eq_add_neg]

lemma deriv_sub (hL : 0 < Lz) (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) (i : Fin 3) :
    ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (f - g) x = (weakDerivPipe Lz i f - weakDerivPipe Lz i g) x := by
  rw [sub_form]
  filter_upwards [weak_mix hL hf hg 1 (-1) i] with x hx
  rw [hx,Pi.sub_apply,one_smul,neg_one_smul,sub_eq_add_neg]

lemma deriv_tendsto (hL : 0 < Lz) (hG : ∀ j, InH1Pipe Lz (G j)) (hg : InH1Pipe Lz g)
    (h : Tendsto (fun j => normH1Pipe Lz (G j - g)) atTop (𝓝 0)) (i : Fin 3) :
    Tendsto (fun j => normL2Pipe Lz (weakDerivPipe Lz i (G j) - weakDerivPipe Lz i g)) atTop (𝓝 0) := by
  refine part_tendsto (fun _ => ENNReal.toReal_nonneg) (fun j => ?_) (fun _ => Real.sqrt_nonneg _) h
  rw [← norm_congr (deriv_sub hL (hG j) hg i)]
  exact (h1_parts _).2 i

theorem h1_tendsto (hL : 0 < Lz) (hG : ∀ j, InH1Pipe Lz (G j)) (hg : InH1Pipe Lz g)
    (h : Tendsto (fun j => normH1Pipe Lz (G j - g)) atTop (𝓝 0)) :
    Tendsto (fun j => normH1Pipe Lz (G j)) atTop (𝓝 (normH1Pipe Lz g)) := by
  have h₀ := l2_tendsto (fun j => (hG j).1) hg.1
    (part_tendsto (fun _ => ENNReal.toReal_nonneg) (fun j => (h1_parts _).1) (fun _ => Real.sqrt_nonneg _) h)
  have h₁ (i : Fin 3) := l2_tendsto (fun j => ((hG j).weak i).2.1) (hg.weak i).2.1 (deriv_tendsto hL hG hg h i)
  unfold normH1Pipe normGradL2Pipe
  exact ((h₀.pow 2).add ((tendsto_finsetSum _ fun i _ => (h₁ i).pow 2).sqrt.pow 2)).sqrt

theorem h2_tendsto (hL : 0 < Lz) (hG : ∀ j, InH2Pipe Lz (G j)) (hg : InH2Pipe Lz g)
    (h : Tendsto (fun j => normH2Pipe Lz (G j - g)) atTop (𝓝 0)) :
    Tendsto (fun j => normH2Pipe Lz (G j)) atTop (𝓝 (normH2Pipe Lz g)) := by
  have h₀ := h1_tendsto hL (fun j => (hG j).1) hg.1
    (part_tendsto (fun _ => Real.sqrt_nonneg _) (fun j => (h2_parts _).1) (fun _ => Real.sqrt_nonneg _) h)
  have h₁ (i l : Fin 3) := l2_tendsto (fun j => (((hG j).2 l).weak i).2.1) ((hg.2 l).weak i).2.1 (by
    refine part_tendsto (fun _ => ENNReal.toReal_nonneg) (fun j => ?_) (fun _ => Real.sqrt_nonneg _) h
    have hd : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (weakDerivPipe Lz l (G j - g)) x =
        (weakDerivPipe Lz i (weakDerivPipe Lz l (G j)) - weakDerivPipe Lz i (weakDerivPipe Lz l g)) x := by
      rw [weak_derivative_ae i (deriv_sub hL (hG j).1 hg.1 l)]
      exact deriv_sub hL ((hG j).2 l) (hg.2 l) i
    rw [← norm_congr hd]
    exact (h2_parts _).2 i l)
  unfold normH2Pipe normHessL2Pipe
  exact ((h₀.pow 2).add ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => (h₁ i l).pow 2).sqrt.pow 2)).sqrt

lemma vecAvg_l2_le (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) : normL2Pipe Lz (vecAvg Lz n k f) ≤ normL2Pipe Lz f := by
  have hs := le_hasSum (mode_l2_sum hL hf) (n,k) fun p _ => by positivity
  rw [modeNormL2_avg hL hf] at hs
  exact le_of_sq_le_sq hs ENNReal.toReal_nonneg

lemma vecAvg_h2_le (hL : 0 < Lz) (hf : InH2Pipe Lz f) (n k : ℤ) : normH2Pipe Lz (vecAvg Lz n k f) ≤ normH2Pipe Lz f := by
  have hs := le_hasSum (mode_h2_sum hL hf) (n,k) fun p _ => by positivity
  rw [modeNormH2_avg hL hf.1.1] at hs
  exact le_of_sq_le_sq hs (Real.sqrt_nonneg _)

lemma vecAvg_sub (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, (vecAvg Lz n k f - vecAvg Lz n k g) x = vecAvg Lz n k (f - g) x := by
  rw [sub_form f g]
  filter_upwards [vecAvg_linear hf hg 1 (-1) n k] with x hx
  rw [hx,Pi.sub_apply,one_smul,neg_one_smul,sub_eq_add_neg]

/-- Sobolev convergence gives convergence of each modal norm of the same order. -/
theorem modal_tendsto (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (hG : ∀ j, InH2Pipe Lz (G j)) (n k : ℤ) :
    (Tendsto (fun j => normL2Pipe Lz (G j - f)) atTop (𝓝 0) →
      Tendsto (fun j => modeNormL2 Lz (G j) n k) atTop (𝓝 (modeNormL2 Lz f n k))) ∧
    (InH1Pipe Lz f → Tendsto (fun j => normH1Pipe Lz (G j - f)) atTop (𝓝 0) →
      Tendsto (fun j => modeNormH1 Lz (G j) n k) atTop (𝓝 (modeNormH1 Lz f n k))) ∧
    (InH2Pipe Lz f → Tendsto (fun j => normH2Pipe Lz (G j - f)) atTop (𝓝 0) →
      Tendsto (fun j => modeNormH2 Lz (G j) n k) atTop (𝓝 (modeNormH2 Lz f n k))) := by
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  have hm (j) := (hG j).1.1
  have e₀ {g : Space3 → Space3C} (hg : MemLp g 2 (pipeMeasure Lz)) : modeNormL2 Lz g n k = modeScale Lz * normL2Pipe Lz (vecAvg Lz n k g) :=
    norm_scale hA (Real.sqrt_nonneg _) ENNReal.toReal_nonneg (modeNormL2_avg hL hg n k)
  have e₁ {g : Space3 → Space3C} (hg : MemLp g 2 (pipeMeasure Lz)) : modeNormH1 Lz g n k = modeScale Lz * normH1Pipe Lz (vecAvg Lz n k g) :=
    norm_scale hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (modeNormH1_avg hL hg n k)
  have e₂ {g : Space3 → Space3C} (hg : MemLp g 2 (pipeMeasure Lz)) : modeNormH2 Lz g n k = modeScale Lz * normH2Pipe Lz (vecAvg Lz n k g) :=
    norm_scale hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (modeNormH2_avg hL hg n k)
  refine ⟨fun h => ?_,fun hh h => ?_,fun hh h => ?_⟩
  · simp only [e₀ hf,e₀ (hm _)]
    refine (l2_tendsto (fun j => vecAvg_mem hL (hm j) n k) (vecAvg_mem hL hf n k) ?_).const_mul _
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun j => ?_) h
    rw [norm_congr (vecAvg_sub (hm j) hf n k)]
    exact vecAvg_l2_le hL ((hm j).sub hf) n k
  · simp only [e₁ hf,e₁ (hm _)]
    refine (h1_tendsto hL (fun j => vecAvg_h1 hL (hG j).1 n k) (vecAvg_h1 hL hh n k) ?_).const_mul _
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun j => ?_) h
    rw [normH1_congr (vecAvg_sub (hm j) hf n k)]
    exact vecAvg_h1_le hL ((hG j).1.sub hh) n k
  · simp only [e₂ hf,e₂ (hm _)]
    refine (h2_tendsto hL (fun j => vecAvg_h2 hL (hG j) n k) (vecAvg_h2 hL hh n k) ?_).const_mul _
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun j => ?_) h
    rw [normH2_congr (vecAvg_sub (hm j) hf n k)]
    refine vecAvg_h2_le hL ?_ n k
    rw [sub_form]
    exact (hG j).mix hL hh 1 (-1)

lemma IsSmoothPeriodicPipe.partial (hu : IsSmoothPeriodicPipe Lz f) (i : Fin 3) : IsSmoothPeriodicPipe Lz (partial3 i f) := by
  refine ⟨(hu.1.fderiv_right (by simp)).clm_apply contDiff_const,fun x => ?_⟩
  have he (y : Space3) : shiftZ Lz y = y + Lz • basis3 2 := by
    ext j
    fin_cases j <;> simp [shiftZ,mkSpace3,basis3]
  have hs : (fun y => f (y + Lz • basis3 2)) = f := funext fun y => by rw [← he,hu.2]
  unfold partial3
  rw [he,← fderiv_comp_add_right,hs]

lemma IsSmoothPeriodicPipe.h2 (hL : 0 < Lz) (hu : IsSmoothPeriodicPipe Lz f) : InH2Pipe Lz f := by
  refine ⟨hu.h1 hL,fun i => ((hu.partial i).h1 hL).congr ?_⟩
  exact weak_unique hL (smooth_weak hL hu i) ((hu.h1 hL).weak i)

end PipePoiseuille
