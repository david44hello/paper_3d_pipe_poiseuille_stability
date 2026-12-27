-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeVector

/-!
# Sobolev regularity and energies of a reconstructed mode
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ENNReal ContDiff

variable {Lz : ℝ} {f g : Space3 → Space3C}

abbrev gradFrame : Frame (Fin 3 × Fin 3) := Frame.vector.next
abbrev hessFrame : Frame (Fin 3 × (Fin 3 × Fin 3)) := gradFrame.next

def gradComp (Lz : ℝ) (f : Space3 → Space3C) (p : Fin 3 × Fin 3) : Space3 → ℂ := vecComp (weakDerivPipe Lz p.1 f) p.2
def hessComp (Lz : ℝ) (f : Space3 → Space3C) (p : Fin 3 × (Fin 3 × Fin 3)) : Space3 → ℂ :=
  vecComp (weakDerivPipe Lz p.1 (weakDerivPipe Lz p.2.1 f)) p.2.2

/-- The i-th derivative of the projected field. -/
def gradAvg (Lz : ℝ) (n k : ℤ) (f : Space3 → Space3C) (i : Fin 3) : Space3 → Space3C :=
  joinComp fun c => gradFrame.avg Lz n k (gradComp Lz f) (i,c)
def hessAvg (Lz : ℝ) (n k : ℤ) (f : Space3 → Space3C) (i j : Fin 3) : Space3 → Space3C :=
  joinComp fun c => hessFrame.avg Lz n k (hessComp Lz f) (i,(j,c))

lemma gradComp_mem (hf : InH1Pipe Lz f) (p) : MemLp (gradComp Lz f p) 2 (pipeMeasure Lz) :=
  vecComp_mem (hf.weak p.1).2.1 p.2

lemma hessComp_mem (hf : InH2Pipe Lz f) (p) : MemLp (hessComp Lz f p) 2 (pipeMeasure Lz) :=
  vecComp_mem ((hf.2 p.2.1).weak p.1).2.1 p.2.2

theorem vecAvg_weak (hL : 0 < Lz) (hf : InH1Pipe Lz f) (n k : ℤ) (i : Fin 3) :
    HasWeakDerivPipe Lz i (vecAvg Lz n k f) (gradAvg Lz n k f i) :=
  join_weak fun c => Frame.avg_weak hL (D := gradComp Lz f) (fun j γ => vecComp_weak (hf.weak j) γ) n k i c

theorem gradAvg_weak (hL : 0 < Lz) (hf : InH2Pipe Lz f) (n k : ℤ) (i j : Fin 3) :
    HasWeakDerivPipe Lz i (gradAvg Lz n k f j) (hessAvg Lz n k f i j) :=
  join_weak fun c => Frame.avg_weak hL (D := hessComp Lz f)
    (fun l γ => vecComp_weak ((hf.2 γ.1).weak l) γ.2) n k i (j,c)

theorem vecAvg_h1 (hL : 0 < Lz) (hf : InH1Pipe Lz f) (n k : ℤ) : InH1Pipe Lz (vecAvg Lz n k f) :=
  ⟨vecAvg_mem hL hf.1 n k,fun i => ⟨_,vecAvg_weak hL hf n k i⟩⟩

lemma vecAvg_deriv (hL : 0 < Lz) (hf : InH1Pipe Lz f) (n k : ℤ) (i : Fin 3) :
    ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (vecAvg Lz n k f) x = gradAvg Lz n k f i x :=
  weak_unique hL ((vecAvg_h1 hL hf n k).weak i) (vecAvg_weak hL hf n k i)

lemma gradAvg_h1 (hL : 0 < Lz) (hf : InH2Pipe Lz f) (n k : ℤ) (j : Fin 3) : InH1Pipe Lz (gradAvg Lz n k f j) :=
  ⟨(vecAvg_weak hL hf.1 n k j).2.1,fun i => ⟨_,gradAvg_weak hL hf n k i j⟩⟩

theorem vecAvg_h2 (hL : 0 < Lz) (hf : InH2Pipe Lz f) (n k : ℤ) : InH2Pipe Lz (vecAvg Lz n k f) :=
  ⟨vecAvg_h1 hL hf.1 n k,fun j => (gradAvg_h1 hL hf n k j).congr
    ((vecAvg_deriv hL hf.1 n k j).mono fun _ h => h.symm)⟩

lemma vecAvg_deriv₂ (hL : 0 < Lz) (hf : InH2Pipe Lz f) (n k : ℤ) (i j : Fin 3) :
    ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (weakDerivPipe Lz j (vecAvg Lz n k f)) x = hessAvg Lz n k f i j x := by
  rw [weak_derivative_ae i (vecAvg_deriv hL hf.1 n k j)]
  exact weak_unique hL ((gradAvg_h1 hL hf n k j).weak i) (gradAvg_weak hL hf n k i j)

lemma norm_congr {E : Type} [NormedAddCommGroup E] {u v : Space3 → E} (h : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) :
    normL2Pipe Lz u = normL2Pipe Lz v := by
  unfold normL2Pipe normLpPipe
  rw [eLpNorm_congr_ae h]

lemma grad_total (hf : InH1Pipe Lz f) : normGradL2Pipe Lz f ^ 2 = ∑ p, normL2Pipe Lz (gradComp Lz f p) ^ 2 := by
  rw [normGradL2Pipe,Real.sq_sqrt (by positivity),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => vector_norm (hf.weak i).2.1

lemma hess_total (hf : InH2Pipe Lz f) : normHessL2Pipe Lz f ^ 2 = ∑ p, normL2Pipe Lz (hessComp Lz f p) ^ 2 := by
  rw [normHessL2Pipe,Real.sq_sqrt (by positivity),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => vector_norm ((hf.2 j).weak i).2.1

lemma grad_mode (hL : 0 < Lz) (hf : InH1Pipe Lz f) (n k : ℤ) :
    normGradL2Pipe Lz (vecAvg Lz n k f) ^ 2 = ∑ p, normL2Pipe Lz (gradFrame.avg Lz n k (gradComp Lz f) p) ^ 2 := by
  rw [normGradL2Pipe,Real.sq_sqrt (by positivity),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_congr (vecAvg_deriv hL hf n k i)]
  exact vector_norm (vecAvg_weak hL hf n k i).2.1

lemma hess_mode (hL : 0 < Lz) (hf : InH2Pipe Lz f) (n k : ℤ) :
    normHessL2Pipe Lz (vecAvg Lz n k f) ^ 2 = ∑ p, normL2Pipe Lz (hessFrame.avg Lz n k (hessComp Lz f) p) ^ 2 := by
  rw [normHessL2Pipe,Real.sq_sqrt (by positivity),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_congr (vecAvg_deriv₂ hL hf n k i j)]
  exact vector_norm (gradAvg_weak hL hf n k i j).2.1

lemma lift_grad (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    normGradL2Pipe Lz (modeLift Lz f n k) = normGradL2Pipe Lz (vecAvg Lz n k f) := by
  unfold normGradL2Pipe
  simp_rw [weak_derivative_ae _ (modeLift_avg hf n k)]

lemma lift_hess (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    normHessL2Pipe Lz (modeLift Lz f n k) = normHessL2Pipe Lz (vecAvg Lz n k f) := by
  unfold normHessL2Pipe
  simp_rw [weak_derivative_ae _ (modeLift_avg hf n k)]

/-- The normalized modal H¹ norm in physical space. -/
theorem modeNormH1_avg (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    2 * Real.pi * Lz * modeNormH1 Lz f n k ^ 2 = normH1Pipe Lz (vecAvg Lz n k f) ^ 2 := by
  have hA : 2 * Real.pi * Lz ≠ 0 := by positivity
  rw [modeNormH1,Real.sq_sqrt (by positivity),normH1Pipe,Real.sq_sqrt (by positivity),mul_add,
    modeNormL2_avg hL hf,lift_grad hf,mul_div_cancel₀ _ hA]

theorem modeNormH2_avg (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    2 * Real.pi * Lz * modeNormH2 Lz f n k ^ 2 = normH2Pipe Lz (vecAvg Lz n k f) ^ 2 := by
  have hA : 2 * Real.pi * Lz ≠ 0 := by positivity
  rw [modeNormH2,Real.sq_sqrt (by positivity),normH2Pipe,Real.sq_sqrt (by positivity),mul_add,
    modeNormH1_avg hL hf,lift_hess hf,mul_div_cancel₀ _ hA]

theorem mode_l2_sum (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) :
    HasSum (fun p : ℤ × ℤ => 2 * Real.pi * Lz * modeNormL2 Lz f p.1 p.2 ^ 2) (normL2Pipe Lz f ^ 2) := by
  simp_rw [modeNormL2_avg hL hf,vecAvg_norm hL hf]
  rw [vector_norm hf]
  exact Frame.avg_hasSum hL (vecComp_mem hf)

theorem mode_h1_sum (hL : 0 < Lz) (hf : InH1Pipe Lz f) :
    HasSum (fun p : ℤ × ℤ => 2 * Real.pi * Lz * modeNormH1 Lz f p.1 p.2 ^ 2) (normH1Pipe Lz f ^ 2) := by
  have h₀ := mode_l2_sum hL hf.1
  have h₁ := Frame.avg_hasSum (F := gradFrame) hL (gradComp_mem hf)
  have h := h₀.add h₁
  rw [← grad_total hf] at h
  simp_rw [modeNormH1_avg hL hf.1,normH1Pipe]
  simp_rw [modeNormL2_avg hL hf.1,← grad_mode hL hf] at h
  convert h using 1
  · funext p
    rw [Real.sq_sqrt (by positivity)]
  · rw [Real.sq_sqrt (by positivity)]

theorem mode_h2_sum (hL : 0 < Lz) (hf : InH2Pipe Lz f) :
    HasSum (fun p : ℤ × ℤ => 2 * Real.pi * Lz * modeNormH2 Lz f p.1 p.2 ^ 2) (normH2Pipe Lz f ^ 2) := by
  have h₀ := mode_h1_sum hL hf.1
  have h₁ := Frame.avg_hasSum (F := hessFrame) hL (hessComp_mem hf)
  have h := h₀.add h₁
  rw [← hess_total hf] at h
  simp_rw [modeNormH2_avg hL hf.1.1,normH2Pipe]
  simp_rw [modeNormH1_avg hL hf.1.1,← hess_mode hL hf] at h
  convert h using 1
  · funext p
    rw [Real.sq_sqrt (by positivity)]
  · rw [Real.sq_sqrt (by positivity)]

lemma mode_norm_order (hL : 0 < Lz) (f : Space3 → Space3C) (n k : ℤ) :
    0 ≤ modeNormL2 Lz f n k ∧ modeNormL2 Lz f n k ≤ modeNormH1 Lz f n k ∧ modeNormH1 Lz f n k ≤ modeNormH2 Lz f n k := by
  refine ⟨Real.sqrt_nonneg _,?_,?_⟩ <;> apply Real.le_sqrt_of_sq_le <;> apply le_add_of_nonneg_right <;> positivity

/-- A projected field which vanishes almost everywhere has zero modal norms. -/
lemma mode_norm_zero (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) {n k : ℤ}
    (h : ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k f x = 0) : modeNormH2 Lz f n k = 0 := by
  have hz (i : Fin 3) {u : Space3 → Space3C} (hu : ∀ᵐ x ∂pipeMeasure Lz, u x = 0) :
      ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i u x = 0 := by
    have hw : HasWeakDerivPipe Lz i (fun _ : Space3 => (0 : Space3C)) (fun _ => 0) :=
      ⟨MemLp.zero,MemLp.zero,fun φ _ => by simp⟩
    have hh : InH1Pipe Lz (fun _ : Space3 => (0 : Space3C)) :=
      ⟨MemLp.zero,fun j => ⟨fun _ => 0,MemLp.zero,MemLp.zero,fun φ _ => by simp⟩⟩
    rw [weak_derivative_ae (v := fun _ => (0 : Space3C)) i hu]
    exact weak_unique hL (hh.weak i) hw
  have hn {u : Space3 → Space3C} (hu : ∀ᵐ x ∂pipeMeasure Lz, u x = 0) : normL2Pipe Lz u = 0 := by
    rw [norm_congr (v := fun _ => (0 : Space3C)) hu]
    simp [normL2Pipe,normLpPipe]
  have hs := modeNormH2_avg hL hf n k
  have hr : normH2Pipe Lz (vecAvg Lz n k f) = 0 := by
    simp [normH2Pipe,normH1Pipe,normGradL2Pipe,normHessL2Pipe,hn h,fun i => hn (hz i h),fun i j => hn (hz i (hz j h))]
  rw [hr] at hs
  have hA : 2 * Real.pi * Lz ≠ 0 := by positivity
  simpa [hA] using hs

end PipePoiseuille
