-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeOperator
public import PipePoiseuille.Proofs.WeakRepresentatives

/-!
# Weak derivatives of one angular and axial frequency

The transpose of the average maps test functions to test functions. Its
commutation with circular derivatives transfers to every Sobolev field.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ENNReal ContDiff

variable {Lz : ℝ} {φ ψ g : Space3 → ℂ}

lemma circ_inverse (v : Fin 3 → ℂ) (i : Fin 3) :
    ∑ a : Fin 3, star (circ a i) * ∑ j : Fin 3, circ a j * v j = v i := by
  have h : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases i <;> simp [Fin.sum_univ_three,circ,-Complex.ofReal_inv]
  · linear_combination (2 * v 0) * h
  · linear_combination (2 * v 1) * h - (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v 1) * Complex.I_sq

lemma circ_square (v : Fin 3 → ℂ) :
    ∑ a : Fin 3, ‖∑ j : Fin 3, circ a j * v j‖ ^ 2 = ∑ i : Fin 3, ‖v i‖ ^ 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_three,circ,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,zero_mul,add_zero,zero_add,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp
  linear_combination ((1 / 2 : ℝ) * ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2)) * h

/-- Integrate a complex test against a scalar weak derivative. -/
lemma weak_test {i : Fin 3} (h : HasWeakDerivPipe Lz i φ g) (hψ : IsSmoothPeriodicPipeTest Lz ψ) :
    ∫ x, partial3 i ψ x * φ x ∂pipeMeasure Lz = -∫ x, ψ x * g x ∂pipeMeasure Lz := by
  obtain ⟨⟨hc,hp⟩,r,hr,hw⟩ := hψ
  have hpart (A : ℂ →L[ℝ] ℝ) : IsSmoothPeriodicPipeTest Lz (A ∘ ψ) ∧ partial3 i (A ∘ ψ) = A ∘ partial3 i ψ := by
    refine ⟨⟨⟨A.contDiff.comp hc,fun x => congrArg A (hp x)⟩,r,hr,fun x hx => ?_⟩,?_⟩
    · rw [Function.comp_apply,hw x hx,map_zero]
    · funext x
      unfold partial3
      rw [(A.hasFDerivAt.comp x ((hc.differentiable (by simp)) x).hasFDerivAt).fderiv]
      rfl
  have hR := hpart Complex.reCLM
  have hI := hpart Complex.imCLM
  have h₁ := h.2.2 _ hR.1
  have h₂ := h.2.2 _ hI.1
  rw [hR.2] at h₁
  rw [hI.2] at h₂
  have hdc := test_partial_continuous hc i
  have hint (A : ℂ →L[ℝ] ℝ) {f u : Space3 → ℂ} (hf : Continuous f) (hu : MemLp u 2 (pipeMeasure Lz)) :
      Integrable (fun x => (A ∘ f) x • u x) (pipeMeasure Lz) := test_integrable hu (A.continuous.comp hf)
  have hsplit {f u : Space3 → ℂ} (hf : Continuous f) (hu : MemLp u 2 (pipeMeasure Lz)) :
      ∫ x, f x * u x ∂pipeMeasure Lz = (∫ x, (Complex.reCLM ∘ f) x • u x ∂pipeMeasure Lz) +
        Complex.I * ∫ x, (Complex.imCLM ∘ f) x • u x ∂pipeMeasure Lz := by
    rw [← integral_const_mul,← integral_add (hint Complex.reCLM hf hu) ((hint Complex.imCLM hf hu).const_mul _)]
    congr 1
    funext x
    change f x * u x = ((f x).re : ℝ) • u x + Complex.I * (((f x).im : ℝ) • u x)
    rw [Complex.real_smul,Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (f x)]
    ring
  rw [hsplit hdc h.1,hsplit hc.continuous h.2.1]
  change (∫ x, _ ∂pipeMeasure Lz) = -∫ x, _ ∂pipeMeasure Lz at h₁
  change (∫ x, _ ∂pipeMeasure Lz) = -∫ x, _ ∂pipeMeasure Lz at h₂
  rw [h₁,h₂]
  ring

lemma circD_test (hψ : IsSmoothPeriodicPipeTest Lz ψ) (a : Fin 3) : IsSmoothPeriodicPipeTest Lz (circD a ψ) := by
  obtain ⟨⟨hc,hp⟩,r,hr,hw⟩ := hψ
  have hperiod : IsAxialPeriodic Lz (circD a ψ) := by
    intro x
    unfold circD
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have hs : (fun y => ψ (y + Lz • basis3 2)) = ψ := by
      funext y
      have he : y + Lz • basis3 2 = shiftZ Lz y := by
        ext j
        fin_cases j <;> simp [shiftZ,mkSpace3,basis3]
      rw [he,hp]
    unfold partial3
    have he : shiftZ Lz x = x + Lz • basis3 2 := by
      ext j
      fin_cases j <;> simp [shiftZ,mkSpace3,basis3]
    rw [he,← fderiv_comp_add_right,hs]
  refine ⟨⟨circD_smooth hc a,hperiod⟩,(r+1)/2,by linarith,fun x hx => ?_⟩
  have hopen : ∀ᶠ y in nhds x, ψ y = 0 := by
    filter_upwards [rad_continuous.continuousAt.eventually (lt_mem_nhds (by linarith : r < rad3 x))] with y hy
    exact hw y hy.le
  unfold circD
  apply Finset.sum_eq_zero
  intro i _
  have hz : partial3 i ψ x = 0 := by
    unfold partial3
    rw [Filter.EventuallyEq.fderiv_eq (show ψ =ᶠ[nhds x] fun _ => 0 from hopen)]
    simp
  rw [hz,mul_zero]

/-- The circular combination of a family of weak derivatives. -/
def circSum (g : Fin 3 → Space3 → ℂ) (a : Fin 3) (x : Space3) : ℂ := ∑ j : Fin 3, circ a j * g j x

lemma circSum_mem {G : Fin 3 → Space3 → ℂ} (hG : ∀ i, MemLp (G i) 2 (pipeMeasure Lz)) (a : Fin 3) :
    MemLp (circSum G a) 2 (pipeMeasure Lz) :=
  memLp_finsetSum _ fun i _ => (hG i).const_mul (circ a i)

/-- Weak derivatives of one frequency, expressed through shifted averages. -/
def modeGrad (Lz : ℝ) (G : Fin 3 → Space3 → ℂ) (m k : ℤ) (i : Fin 3) (x : Space3) : ℂ :=
  ∑ a : Fin 3, star (circ a i) * modeAvg Lz (circSum G a) (m + spin a) k x

theorem mode_weak (hL : 0 < Lz) {G : Fin 3 → Space3 → ℂ} (hG : ∀ i, HasWeakDerivPipe Lz i φ (G i)) (m k : ℤ)
    (i : Fin 3) : HasWeakDerivPipe Lz i (modeAvg Lz φ m k) (modeGrad Lz G m k i) := by
  have hφ := (hG 0).1
  have hGm (j) := (hG j).2.1
  have hs (a : Fin 3) := circSum_mem hGm a
  have hS (a : Fin 3) := modeAvg_mem hL (hs a) (m + spin a) k
  refine ⟨modeAvg_mem hL hφ m k,memLp_finsetSum _ fun a _ => (hS a).const_mul _,?_⟩
  intro χ hχ
  let X : Space3 → ℂ := fun x => (χ x : ℂ)
  have hX : IsSmoothPeriodicPipeTest Lz X := by
    obtain ⟨⟨hc,hp⟩,r,hr,hw⟩ := hχ
    refine ⟨⟨real_cast_smooth hc,fun x => congrArg Complex.ofReal (hp x)⟩,r,hr,fun x hx => ?_⟩
    simp only [X,hw x hx,Complex.ofReal_zero]
  have hXp (x : Space3) : partial3 i X x = ((partial3 i χ x : ℝ) : ℂ) := by
    unfold partial3 X
    have h := Complex.ofRealCLM.hasFDerivAt.comp x ((hχ.1.1.differentiable (by simp)) x).hasFDerivAt
    rw [show fderiv ℝ (fun y => (χ y : ℂ)) x = _ from h.fderiv]
    rfl
  have hXm := pipe_continuous_l2 hX.1.1.continuous Lz
  have hdm (a : Fin 3) := pipe_continuous_l2 (circD_smooth hX.1.1 a).continuous Lz
  have key (a : Fin 3) : ∫ x, circD a X x * modeAvg Lz φ m k x ∂pipeMeasure Lz =
      -∫ x, X x * modeAvg Lz (circSum G a) (m + spin a) k x ∂pipeMeasure Lz := by
    let Y := modeAvg Lz X (-(m + spin a)) (-k)
    have hY : IsSmoothPeriodicPipeTest Lz Y := modeAvg_test hL hX _ _
    have hYm := pipe_continuous_l2 hY.1.1.continuous Lz
    have h₁ : ∫ x, circD a X x * modeAvg Lz φ m k x ∂pipeMeasure Lz =
        ∫ x, circD a Y x * φ x ∂pipeMeasure Lz := by
      have hd := modeAvg_dual hL (hdm a) hφ (-m) (-k)
      rw [neg_neg,neg_neg] at hd
      rw [← hd]
      congr 1
      funext x
      rw [show circD a Y x = modeAvg Lz (circD a X) (-(m + spin a) + spin a) (-k) x from
        modeAvg_circ hX.1.1 hL hX.1.2 _ _ a x,show -(m + spin a) + spin a = -m by ring]
    have h₂ : ∫ x, circD a Y x * φ x ∂pipeMeasure Lz = -∫ x, Y x * circSum G a x ∂pipeMeasure Lz := by
      have hi (j : Fin 3) : Integrable (fun x => circ a j * (partial3 j Y x * φ x)) (pipeMeasure Lz) :=
        (pipe_product_integrable (pipe_continuous_l2 (test_partial_continuous hY.1.1 j) Lz) hφ).const_mul _
      have hj (j : Fin 3) : Integrable (fun x => circ a j * (Y x * G j x)) (pipeMeasure Lz) :=
        (pipe_product_integrable hYm (hGm j)).const_mul _
      have e₁ : (fun x => circD a Y x * φ x) = fun x => ∑ j : Fin 3, circ a j * (partial3 j Y x * φ x) := by
        funext x
        simp only [circD,Finset.sum_mul,mul_assoc]
      have e₂ : (fun x => Y x * circSum G a x) = fun x => ∑ j : Fin 3, circ a j * (Y x * G j x) := by
        funext x
        simp only [circSum,Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e₁,e₂,integral_finsetSum _ (fun j _ => hi j),integral_finsetSum _ (fun j _ => hj j),← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul,integral_const_mul,weak_test (hG j) hY,mul_neg]
    rw [h₁,h₂,modeAvg_dual hL hXm (hs a),neg_neg,neg_neg]
  have hi (a : Fin 3) : Integrable (fun x => star (circ a i) * (circD a X x * modeAvg Lz φ m k x)) (pipeMeasure Lz) :=
    (pipe_product_integrable (hdm a) (modeAvg_mem hL hφ m k)).const_mul _
  have hj (a : Fin 3) : Integrable (fun x => star (circ a i) * (X x * modeAvg Lz (circSum G a) (m + spin a) k x)) (pipeMeasure Lz) :=
    (pipe_product_integrable hXm (hS a)).const_mul _
  have e₁ : (fun x => partial3 i χ x • modeAvg Lz φ m k x) =
      fun x => ∑ a : Fin 3, star (circ a i) * (circD a X x * modeAvg Lz φ m k x) := by
    funext x
    rw [Complex.real_smul,← hXp]
    have h := circ_inverse (fun j => partial3 j X x) i
    rw [← h,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [circD]; ring
  have e₂ : (fun x => χ x • modeGrad Lz G m k i x) =
      fun x => ∑ a : Fin 3, star (circ a i) * (X x * modeAvg Lz (circSum G a) (m + spin a) k x) := by
    funext x
    rw [Complex.real_smul,modeGrad,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  change ∫ x, partial3 i χ x • modeAvg Lz φ m k x ∂pipeMeasure Lz = -∫ x, χ x • modeGrad Lz G m k i x ∂pipeMeasure Lz
  rw [e₁,e₂,integral_finsetSum _ (fun a _ => hi a),integral_finsetSum _ (fun a _ => hj a),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul,integral_const_mul,key a,mul_neg]

/-- Pointwise energy of the weak gradient in the circular basis. -/
lemma modeGrad_square (Lz : ℝ) (G : Fin 3 → Space3 → ℂ) (m k : ℤ) (x : Space3) :
    ∑ i : Fin 3, ‖modeGrad Lz G m k i x‖ ^ 2 =
      ∑ a : Fin 3, ‖modeAvg Lz (circSum G a) (m + spin a) k x‖ ^ 2 := by
  let v : Fin 3 → ℂ := fun a => modeAvg Lz (circSum G a) (m + spin a) k x
  have h : ∀ a, ∑ i : Fin 3, circ a i * modeGrad Lz G m k i x = v a := by
    intro a
    have hh : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt (by norm_num)]
      norm_num
    simp only [modeGrad]
    change ∑ i : Fin 3, circ a i * ∑ b : Fin 3, star (circ b i) * v b = v a
    fin_cases a <;> simp [Fin.sum_univ_three,circ,-Complex.ofReal_inv]
    · linear_combination (2 * v 0) * hh - ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (v 0 - v 1)) * Complex.I_sq
    · linear_combination (2 * v 1) * hh - ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (v 1 - v 0)) * Complex.I_sq
  rw [← circ_square (fun i => modeGrad Lz G m k i x)]
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

end PipePoiseuille
