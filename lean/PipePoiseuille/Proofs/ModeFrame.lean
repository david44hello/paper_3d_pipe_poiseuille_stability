-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeWeak

/-!
# Frequency projection of vectors and higher tensors

In a circular basis each tensor component has its own angular shift.
Differentiation adds one tensor index and the same construction applies.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ENNReal ContDiff

variable {Lz : ℝ}

/-- A unitary change of tensor components with the angular shifts of the new basis. -/
structure Frame (ι : Type) [Fintype ι] where
  C : ι → ι → ℂ
  w : ι → ℤ
  inverse : ∀ (v : ι → ℂ) β, ∑ α, star (C α β) * ∑ γ, C α γ * v γ = v β
  coinverse : ∀ (v : ι → ℂ) α, ∑ β, C α β * ∑ γ, star (C γ β) * v γ = v α
  square : ∀ v : ι → ℂ, ∑ α, ‖∑ γ, C α γ * v γ‖ ^ 2 = ∑ γ, ‖v γ‖ ^ 2

namespace Frame

/-- Components of a vector in the circular and axial directions. -/
def vector : Frame (Fin 3) where
  C := circ
  w := spin
  inverse := circ_inverse
  coinverse := by
    intro v a
    have hh : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt (by norm_num)]
      norm_num
    fin_cases a <;> simp [Fin.sum_univ_three,circ,-Complex.ofReal_inv]
    · linear_combination (2 * v 0) * hh - ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (v 0 - v 1)) * Complex.I_sq
    · linear_combination (2 * v 1) * hh - ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (v 1 - v 0)) * Complex.I_sq
  square := circ_square

variable {ι : Type} [Fintype ι] (F : Frame ι)

/-- Add one index for a derivative. -/
def next : Frame (Fin 3 × ι) where
  C := fun p q => circ p.1 q.1 * F.C p.2 q.2
  w := fun p => spin p.1 + F.w p.2
  inverse := by
    rintro v ⟨i,β⟩
    simp only [Fintype.sum_prod_type]
    have h (a : Fin 3) (α : ι) : ∑ j : Fin 3, ∑ γ : ι, circ a j * F.C α γ * v (j,γ) =
        ∑ γ : ι, F.C α γ * ∑ j : Fin 3, circ a j * v (j,γ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro γ _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h]
    have h₂ (a : Fin 3) : ∑ α : ι, star (circ a i * F.C α β) * ∑ γ : ι, F.C α γ * ∑ j : Fin 3, circ a j * v (j,γ) =
        star (circ a i) * ∑ j : Fin 3, circ a j * v (j,β) := by
      rw [← F.inverse (fun γ => ∑ j : Fin 3, circ a j * v (j,γ)) β,Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [star_mul]; ring
    simp_rw [h₂]
    exact circ_inverse (fun j => v (j,β)) i
  coinverse := by
    rintro v ⟨a,α⟩
    simp only [Fintype.sum_prod_type]
    have h (i : Fin 3) (β : ι) : ∑ b : Fin 3, ∑ γ : ι, star (circ b i * F.C γ β) * v (b,γ) =
        ∑ γ : ι, star (F.C γ β) * ∑ b : Fin 3, star (circ b i) * v (b,γ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro γ _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [star_mul]; ring
    simp_rw [h]
    have h₂ (i : Fin 3) : ∑ β : ι, circ a i * F.C α β * ∑ γ : ι, star (F.C γ β) * ∑ b : Fin 3, star (circ b i) * v (b,γ) =
        circ a i * ∑ b : Fin 3, star (circ b i) * v (b,α) := by
      rw [← F.coinverse (fun γ => ∑ b : Fin 3, star (circ b i) * v (b,γ)) α,Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    simp_rw [h₂]
    exact vector.coinverse (fun b => v (b,α)) a
  square := by
    intro v
    simp only [Fintype.sum_prod_type]
    have h (a : Fin 3) (α : ι) : ∑ j : Fin 3, ∑ γ : ι, circ a j * F.C α γ * v (j,γ) =
        ∑ γ : ι, F.C α γ * ∑ j : Fin 3, circ a j * v (j,γ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro γ _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h,F.square]
    rw [Finset.sum_comm]
    simp_rw [circ_square]
    rw [Finset.sum_comm]

/-- Component of a tensor field in the new basis. -/
def comp (T : ι → Space3 → ℂ) (α : ι) (x : Space3) : ℂ := ∑ γ, F.C α γ * T γ x

/-- Projection onto one angular and axial frequency. -/
def avg (Lz : ℝ) (n k : ℤ) (T : ι → Space3 → ℂ) (β : ι) (x : Space3) : ℂ :=
  ∑ α, star (F.C α β) * modeAvg Lz (F.comp T α) (n + F.w α) k x

variable {F} {T D : ι → Space3 → ℂ}

lemma comp_mem (hT : ∀ γ, MemLp (T γ) 2 (pipeMeasure Lz)) (α : ι) : MemLp (F.comp T α) 2 (pipeMeasure Lz) :=
  memLp_finsetSum _ fun γ _ => (hT γ).const_mul (F.C α γ)

lemma avg_mem (hL : 0 < Lz) (hT : ∀ γ, MemLp (T γ) 2 (pipeMeasure Lz)) (n k : ℤ) (β : ι) :
    MemLp (F.avg Lz n k T β) 2 (pipeMeasure Lz) :=
  memLp_finsetSum _ fun α _ => (modeAvg_mem hL (comp_mem hT α) _ k).const_mul _

lemma avg_square (n k : ℤ) (x : Space3) :
    ∑ β, ‖F.avg Lz n k T β x‖ ^ 2 = ∑ α, ‖modeAvg Lz (F.comp T α) (n + F.w α) k x‖ ^ 2 := by
  rw [← F.square (fun β => F.avg Lz n k T β x)]
  exact Finset.sum_congr rfl fun α _ => by
    rw [show ∑ γ, F.C α γ * F.avg Lz n k T γ x = _ from
      F.coinverse (fun γ => modeAvg Lz (F.comp T γ) (n + F.w γ) k x) α]

/-- Sum the squared L² norms of finitely many components pointwise. -/
lemma sum_norm_sq {κ : Type} [Fintype κ] {f : κ → Space3 → ℂ} (hf : ∀ j, MemLp (f j) 2 (pipeMeasure Lz)) :
    ∑ j, normL2Pipe Lz (f j) ^ 2 = ∫ x, ∑ j, ‖f j x‖ ^ 2 ∂pipeMeasure Lz := by
  rw [integral_finsetSum _ (fun j _ => (hf j).integrable_norm_pow (by norm_num))]
  apply Finset.sum_congr rfl
  intro j _
  rw [pipe_norm_sq (hf j).aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((hf j).aestronglyMeasurable.norm.pow 2)]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]

lemma avg_norm (hL : 0 < Lz) (hT : ∀ γ, MemLp (T γ) 2 (pipeMeasure Lz)) (n k : ℤ) :
    ∑ β, normL2Pipe Lz (F.avg Lz n k T β) ^ 2 =
      ∑ α, normL2Pipe Lz (modeAvg Lz (F.comp T α) (n + F.w α) k) ^ 2 := by
  rw [sum_norm_sq (avg_mem hL hT n k),sum_norm_sq (fun α => modeAvg_mem hL (comp_mem hT α) (n + F.w α) k)]
  simp_rw [avg_square]

lemma comp_norm (hT : ∀ γ, MemLp (T γ) 2 (pipeMeasure Lz)) :
    ∑ α, normL2Pipe Lz (F.comp T α) ^ 2 = ∑ γ, normL2Pipe Lz (T γ) ^ 2 := by
  rw [sum_norm_sq (comp_mem hT),sum_norm_sq hT]
  congr 1
  funext x
  exact F.square fun γ => T γ x

/-- The projected energies sum to the total energy. -/
theorem avg_hasSum (hL : 0 < Lz) (hT : ∀ γ, MemLp (T γ) 2 (pipeMeasure Lz)) :
    HasSum (fun p : ℤ × ℤ => ∑ β, normL2Pipe Lz (F.avg Lz p.1 p.2 T β) ^ 2) (∑ γ, normL2Pipe Lz (T γ) ^ 2) := by
  simp_rw [avg_norm hL hT,← comp_norm (F := F) hT]
  apply hasSum_sum
  intro α _
  have h := modeAvg_hasSum hL (comp_mem (F := F) hT α)
  exact ((Equiv.addRight (F.w α)).prodCongr (Equiv.refl ℤ)).hasSum_iff.mpr h

lemma avg_congr {S : ι → Space3 → ℂ} (h : ∀ γ, ∀ᵐ x ∂pipeMeasure Lz, T γ x = S γ x) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, ∀ β, F.avg Lz n k T β x = F.avg Lz n k S β x := by
  have hc (α : ι) : ∀ᵐ x ∂pipeMeasure Lz, F.comp T α x = F.comp S α x := by
    filter_upwards [ae_all_iff.mpr h] with x hx
    exact Finset.sum_congr rfl fun γ _ => by rw [hx γ]
  filter_upwards [ae_all_iff.mpr fun α => modeAvg_congr (hc α) (n + F.w α) k] with x hx β
  exact Finset.sum_congr rfl fun α _ => by rw [hx α]

lemma avg_linear {S : ι → Space3 → ℂ} (hT : ∀ γ, MemLp (T γ) 2 (pipeMeasure Lz))
    (hS : ∀ γ, MemLp (S γ) 2 (pipeMeasure Lz)) (a b : ℂ) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, ∀ β, F.avg Lz n k (fun γ y => a * T γ y + b * S γ y) β x =
      a * F.avg Lz n k T β x + b * F.avg Lz n k S β x := by
  have hc (α : ι) : F.comp (fun γ y => a * T γ y + b * S γ y) α = fun y => a * F.comp T α y + b * F.comp S α y := by
    funext y
    simp only [comp,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by ring
  filter_upwards [ae_all_iff.mpr fun α => modeAvg_linear (comp_mem (F := F) hT α) (comp_mem (F := F) hS α) a b (n + F.w α) k]
    with x hx β
  simp only [avg,hc,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by rw [hx α]; ring

lemma weak_sum {κ : Type} [Fintype κ] {i : Fin 3} {f g : κ → Space3 → ℂ}
    (h : ∀ j, HasWeakDerivPipe Lz i (f j) (g j)) (c : κ → ℂ) :
    HasWeakDerivPipe Lz i (fun x => ∑ j, c j * f j x) (fun x => ∑ j, c j * g j x) := by
  refine ⟨memLp_finsetSum _ fun j _ => (h j).1.const_mul _,memLp_finsetSum _ fun j _ => (h j).2.1.const_mul _,?_⟩
  intro χ hχ
  have hi (j : κ) := ((h j).smul (c j))
  have h₁ (j : κ) : Integrable (fun x => partial3 i χ x • (c j * f j x)) (pipeMeasure Lz) :=
    test_integrable (hi j).1 (test_partial_continuous hχ.1.1 i)
  have h₂ (j : κ) : Integrable (fun x => χ x • (c j * g j x)) (pipeMeasure Lz) :=
    test_integrable (hi j).2.1 hχ.1.1.continuous
  simp only [Finset.smul_sum]
  change (∫ x, _ ∂pipeMeasure Lz) = -∫ x, _ ∂pipeMeasure Lz
  rw [integral_finsetSum _ (fun j _ => h₁ j),integral_finsetSum _ (fun j _ => h₂ j),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (hi j).2.2 χ hχ

/-- Projection commutes with differentiation after adding the derivative index. -/
theorem avg_weak (hL : 0 < Lz) {D : Fin 3 × ι → Space3 → ℂ}
    (h : ∀ i γ, HasWeakDerivPipe Lz i (T γ) (D (i,γ))) (n k : ℤ) (i : Fin 3) (β : ι) :
    HasWeakDerivPipe Lz i (F.avg Lz n k T β) (F.next.avg Lz n k D (i,β)) := by
  have hs (α : ι) (j : Fin 3) : HasWeakDerivPipe Lz j (F.comp T α) (fun x => ∑ γ, F.C α γ * D (j,γ) x) :=
    weak_sum (h j) (F.C α)
  have hm := weak_sum (fun α => mode_weak hL (hs α) (n + F.w α) k i) (fun α => star (F.C α β))
  have he : F.next.avg Lz n k D (i,β) = fun x => ∑ α, star (F.C α β) *
      modeGrad Lz (fun j x => ∑ γ, F.C α γ * D (j,γ) x) (n + F.w α) k i x := by
    funext x
    simp only [avg,modeGrad,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hc : F.next.comp D (a,α) = circSum (fun j x => ∑ γ, F.C α γ * D (j,γ) x) a := by
      funext y
      simp only [comp,circSum,Fintype.sum_prod_type,next,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => by ring
    rw [hc,show n + F.next.w (a,α) = n + F.w α + spin a by simp only [next]; ring]
    simp only [next,star_mul]
    ring
  rw [he]
  exact hm

end Frame
end PipePoiseuille
