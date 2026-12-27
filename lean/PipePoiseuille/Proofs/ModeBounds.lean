-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeMultiply

/-!
# H¹ and H² bounds for the polynomial multiplier on one frequency
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz : ℝ} {w : Space3 → Space3C} {a b c : ℂ}

lemma sum_product_bound {c z : Fin 3 → ℂ} {B : ℝ} (hc : ∀ j, ‖c j‖ ≤ B) :
    ‖∑ j, c j * z j‖ ^ 2 ≤ 3 * B ^ 2 * ∑ j, ‖z j‖ ^ 2 := by
  have h₁ : ‖∑ j, c j * z j‖ ≤ ∑ j, B * ‖z j‖ := (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _))
  have h₂ : (∑ j, ‖z j‖) ^ 2 ≤ 3 * ∑ j, ‖z j‖ ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖),sq_nonneg (‖z 0‖ - ‖z 2‖),sq_nonneg (‖z 1‖ - ‖z 2‖)]
  calc
    _ ≤ (∑ j, B * ‖z j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    _ = B ^ 2 * (∑ j, ‖z j‖) ^ 2 := by rw [← Finset.mul_sum,mul_pow]
    _ ≤ B ^ 2 * (3 * ∑ j, ‖z j‖ ^ 2) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg B)
    _ = _ := by ring

lemma two_square (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  nlinarith [norm_add_le x y,norm_nonneg (x + y),sq_nonneg (‖x‖ - ‖y‖),norm_nonneg x,norm_nonneg y]

def multD (w : Space3 → Space3C) (Lz : ℝ) (a b c : ℂ) (p : Fin 3 × Fin 3) (x : Space3) : ℂ :=
  (∑ j, entryD b c p.1 p.2 j x * vecComp w j x) + ∑ j, pipeEntry a b c p.2 j x * gradComp Lz w (p.1,j) x
def multDD (w : Space3 → Space3C) (Lz : ℝ) (a b c : ℂ) (p : Fin 3 × (Fin 3 × Fin 3)) (x : Space3) : ℂ :=
  ((∑ j, entryDD b p.1 p.2.1 p.2.2 j * vecComp w j x) + ∑ j, entryD b c p.2.1 p.2.2 j x * gradComp Lz w (p.1,j) x) +
  ((∑ j, entryD b c p.1 p.2.2 j x * gradComp Lz w (p.2.1,j) x) + ∑ j, pipeEntry a b c p.2.2 j x * hessComp Lz w (p.1,(p.2.1,j)) x)

lemma entry_weak {φ g : Space3 → ℂ} (l j i : Fin 3) (h : HasWeakDerivPipe Lz i φ g) :
    HasWeakDerivPipe Lz i (fun x => pipeEntry a b c l j x * φ x) (fun x => entryD b c i l j x * φ x + pipeEntry a b c l j x * g x) := by
  have hp := weak_product (pipeEntry_smooth a b c l j) h ⟨_,fun x hx => (entry_bounds hx a b c).1 l j⟩
    ⟨_,fun x hx => by rw [pipeEntry_partial]; exact (entry_bounds hx a b c).2.1 i l j⟩
  simpa only [pipeEntry_partial] using hp

lemma entryD_weak {φ g : Space3 → ℂ} (l j i k : Fin 3) (h : HasWeakDerivPipe Lz k φ g) :
    HasWeakDerivPipe Lz k (fun x => entryD b c i l j x * φ x) (fun x => entryDD b k i l j * φ x + entryD b c i l j x * g x) := by
  have hp := weak_product (entryD_smooth b c i l j) h ⟨_,fun x hx => (entry_bounds hx 0 b c).2.1 i l j⟩
    ⟨2 * (‖(0 : ℂ)‖ + ‖b‖ + 2 * ‖c‖),fun x hx => by rw [entryD_partial]; exact (entry_bounds hx 0 b c).2.2 k i l j⟩
  simpa only [entryD_partial] using hp

lemma plain_sum {i : Fin 3} {f g : Fin 3 → Space3 → ℂ} (h : ∀ j, HasWeakDerivPipe Lz i (f j) (g j)) :
    HasWeakDerivPipe Lz i (fun x => ∑ j, f j x) (fun x => ∑ j, g j x) := by
  simpa only [one_mul] using Frame.weak_sum h fun _ => 1

theorem mult_weak (hw : InH1Pipe Lz w) (i : Fin 3) :
    HasWeakDerivPipe Lz i (pipeMultiplier a b c w) (joinComp fun l => multD w Lz a b c (i,l)) := by
  have h (l : Fin 3) := plain_sum fun j => entry_weak (a := a) (b := b) (c := c) l j i (vecComp_weak (hw.weak i) j)
  have hj := join_weak h
  have e₁ : (joinComp fun l x => ∑ j, pipeEntry a b c l j x * vecComp w j x) = pipeMultiplier a b c w := by
    funext x
    ext l
    exact (pipeEntry_sum a b c w l x).symm
  rw [e₁] at hj
  convert hj using 2
  funext l x
  exact Finset.sum_add_distrib.symm

theorem multD_weak (hw : InH2Pipe Lz w) (k i : Fin 3) :
    HasWeakDerivPipe Lz k (joinComp fun l => multD w Lz a b c (i,l)) (joinComp fun l => multDD w Lz a b c (k,(i,l))) := by
  apply join_weak
  intro l
  have h₁ := plain_sum fun j => entryD_weak (b := b) (c := c) l j i k (vecComp_weak (hw.1.weak k) j)
  have h₂ := plain_sum fun j => entry_weak (a := a) (b := b) (c := c) l j k (vecComp_weak ((hw.2 i).weak k) j)
  have h := h₁.add h₂
  have e : multDD w Lz a b c (k,(i,l)) = (fun x => ∑ j, (entryDD b k i l j * vecComp w j x +
      entryD b c i l j x * vecComp (weakDerivPipe Lz k w) j x)) + fun x => ∑ j, (entryD b c k l j x * vecComp (weakDerivPipe Lz i w) j x +
      pipeEntry a b c l j x * vecComp (weakDerivPipe Lz k (weakDerivPipe Lz i w)) j x) := by
    funext x
    simp only [multDD,Pi.add_apply,Finset.sum_add_distrib]
    rfl
  change HasWeakDerivPipe Lz k (multD w Lz a b c (i,l)) (multDD w Lz a b c (k,(i,l)))
  rw [e]
  exact h

theorem mult_h1 (hw : InH1Pipe Lz w) : InH1Pipe Lz (pipeMultiplier a b c w) :=
  ⟨(mult_weak (a := a) (b := b) (c := c) hw 0).1,fun i => ⟨_,mult_weak hw i⟩⟩

theorem mult_h2 (hL : 0 < Lz) (hw : InH2Pipe Lz w) : InH2Pipe Lz (pipeMultiplier a b c w) := by
  refine ⟨mult_h1 hw.1,fun i => ?_⟩
  have h : InH1Pipe Lz (joinComp fun l => multD w Lz a b c (i,l)) := ⟨(multD_weak hw 0 i).1,fun k => ⟨_,multD_weak hw k i⟩⟩
  exact h.congr (weak_unique hL (mult_weak hw.1 i) ((mult_h1 hw.1).weak i))

/-- Integrate a pointwise comparison with the value, gradient and Hessian. -/
lemma energy_compare {κ : Type} [Fintype κ] {A : κ → Space3 → ℂ} (hA : ∀ p, MemLp (A p) 2 (pipeMeasure Lz)) (hw : InH2Pipe Lz w)
    {α β γ : ℝ} (h : ∀ᵐ x ∂pipeMeasure Lz, ∑ p, ‖A p x‖ ^ 2 ≤ α * (∑ j, ‖vecComp w j x‖ ^ 2) +
      β * (∑ p, ‖gradComp Lz w p x‖ ^ 2) + γ * ∑ p, ‖hessComp Lz w p x‖ ^ 2) :
    ∑ p, normL2Pipe Lz (A p) ^ 2 ≤ α * normL2Pipe Lz w ^ 2 + β * normGradL2Pipe Lz w ^ 2 + γ * normHessL2Pipe Lz w ^ 2 := by
  have hs {κ : Type} [Fintype κ] {B : κ → Space3 → ℂ} (hB : ∀ p, MemLp (B p) 2 (pipeMeasure Lz)) :
      Integrable (fun x => ∑ p, ‖B p x‖ ^ 2) (pipeMeasure Lz) :=
    integrable_finsetSum _ fun p _ => (hB p).integrable_norm_pow (by norm_num)
  have i₀ := (hs (vecComp_mem hw.1.1)).const_mul α
  have i₁ := (hs (gradComp_mem hw.1)).const_mul β
  have i₂ := (hs (hessComp_mem hw)).const_mul γ
  rw [vector_norm hw.1.1,grad_total hw.1,hess_total hw,Frame.sum_norm_sq hA,Frame.sum_norm_sq (vecComp_mem hw.1.1),
    Frame.sum_norm_sq (gradComp_mem hw.1),Frame.sum_norm_sq (hessComp_mem hw)]
  refine (integral_mono_ae (hs hA) ((i₀.add i₁).add i₂) h).trans_eq ?_
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add i₀ i₁]
  exact integral_add (i₀.add i₁) i₂

theorem mult_bounds (hL : 0 < Lz) (hw : InH2Pipe Lz w) :
    normH1Pipe Lz (pipeMultiplier a b c w) ≤ 40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * normH1Pipe Lz w ∧
    normH2Pipe Lz (pipeMultiplier a b c w) ≤ 40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * normH2Pipe Lz w := by
  let Q := ‖a‖ + ‖b‖ + 2 * ‖c‖
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let f := pipeMultiplier a b c w
  have hf : InH2Pipe Lz f := mult_h2 hL hw
  have hD (i : Fin 3) := weak_unique hL (hf.1.weak i) (mult_weak hw.1 i)
  have hDD (k i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz k (weakDerivPipe Lz i f) x =
      joinComp (fun l => multDD w Lz a b c (k,(i,l))) x := by
    have h : InH1Pipe Lz (joinComp fun l => multD w Lz a b c (i,l)) := ⟨(multD_weak hw 0 i).1,fun k => ⟨_,multD_weak hw k i⟩⟩
    rw [weak_derivative_ae k (hD i)]
    exact weak_unique hL (h.weak k) (multD_weak hw k i)
  have hball := ae_restrict_mem (μ := (volume : Measure Space3)) (pipeFund_open Lz).measurableSet
  have b₀ : ∑ l, normL2Pipe Lz (vecComp f l) ^ 2 ≤ (9 * Q ^ 2) * normL2Pipe Lz w ^ 2 + 0 * normGradL2Pipe Lz w ^ 2 + 0 * normHessL2Pipe Lz w ^ 2 := by
    apply energy_compare (vecComp_mem hf.1.1) hw
    filter_upwards [hball] with x hx
    have h (l : Fin 3) : ‖vecComp f l x‖ ^ 2 ≤ 3 * Q ^ 2 * ∑ j, ‖vecComp w j x‖ ^ 2 := by
      rw [show vecComp f l x = _ from pipeEntry_sum a b c w l x]
      exact sum_product_bound fun j => (entry_bounds hx a b c).1 l j
    refine (Finset.sum_le_sum fun l _ => h l).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have b₁ : ∑ p, normL2Pipe Lz (gradComp Lz f p) ^ 2 ≤ (216 * Q ^ 2) * normL2Pipe Lz w ^ 2 + (18 * Q ^ 2) * normGradL2Pipe Lz w ^ 2 + 0 * normHessL2Pipe Lz w ^ 2 := by
    apply energy_compare (gradComp_mem hf.1) hw
    filter_upwards [hball,ae_all_iff.mpr hD] with x hx hd
    have h (i l : Fin 3) : ‖gradComp Lz f (i,l) x‖ ^ 2 ≤ 24 * Q ^ 2 * (∑ j, ‖vecComp w j x‖ ^ 2) + 6 * Q ^ 2 * ∑ j, ‖gradComp Lz w (i,j) x‖ ^ 2 := by
      rw [show gradComp Lz f (i,l) x = multD w Lz a b c (i,l) x from congrArg (fun v : Space3C => v l) (hd i)]
      refine (two_square _ _).trans ?_
      have h₁ := sum_product_bound (z := fun j => vecComp w j x) fun j => (entry_bounds hx a b c).2.1 i l j
      have h₂ := sum_product_bound (z := fun j => gradComp Lz w (i,j) x) fun j => (entry_bounds hx a b c).1 l j
      change _ ≤ 3 * (2 * Q) ^ 2 * _ at h₁
      change _ ≤ 3 * Q ^ 2 * _ at h₂
      linarith
    simp only [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => h i l).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    push_cast
    ring
  have b₂ : ∑ p, normL2Pipe Lz (hessComp Lz f p) ^ 2 ≤ (1296 * Q ^ 2) * normL2Pipe Lz w ^ 2 + (864 * Q ^ 2) * normGradL2Pipe Lz w ^ 2 + (36 * Q ^ 2) * normHessL2Pipe Lz w ^ 2 := by
    apply energy_compare (hessComp_mem hf) hw
    filter_upwards [hball,ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => hDD k i] with x hx hd
    have h (k i l : Fin 3) : ‖hessComp Lz f (k,(i,l)) x‖ ^ 2 ≤ 48 * Q ^ 2 * (∑ j, ‖vecComp w j x‖ ^ 2) +
        48 * Q ^ 2 * (∑ j, ‖gradComp Lz w (k,j) x‖ ^ 2) + 48 * Q ^ 2 * (∑ j, ‖gradComp Lz w (i,j) x‖ ^ 2) +
        12 * Q ^ 2 * ∑ j, ‖hessComp Lz w (k,(i,j)) x‖ ^ 2 := by
      rw [show hessComp Lz f (k,(i,l)) x = multDD w Lz a b c (k,(i,l)) x from congrArg (fun v : Space3C => v l) (hd k i)]
      refine (two_square _ _).trans ?_
      have h₁ := sum_product_bound (z := fun j => vecComp w j x) fun j => (entry_bounds hx a b c).2.2 k i l j
      have h₂ := sum_product_bound (z := fun j => gradComp Lz w (k,j) x) fun j => (entry_bounds hx a b c).2.1 i l j
      have h₃ := sum_product_bound (z := fun j => gradComp Lz w (i,j) x) fun j => (entry_bounds hx a b c).2.1 k l j
      have h₄ := sum_product_bound (z := fun j => hessComp Lz w (k,(i,j)) x) fun j => (entry_bounds hx a b c).1 l j
      have s₁ := two_square (∑ j, entryDD b k i l j * vecComp w j x) (∑ j, entryD b c i l j x * gradComp Lz w (k,j) x)
      have s₂ := two_square (∑ j, entryD b c k l j x * gradComp Lz w (i,j) x) (∑ j, pipeEntry a b c l j x * hessComp Lz w (k,(i,j)) x)
      change _ ≤ 3 * (2 * Q) ^ 2 * _ at h₁ h₂ h₃
      change _ ≤ 3 * Q ^ 2 * _ at h₄
      linarith
    simp only [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => h k i l).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    push_cast
    ring
  rw [← vector_norm hf.1.1] at b₀
  rw [← grad_total hf.1] at b₁
  rw [← hess_total hf] at b₂
  have s₁ (u : Space3 → Space3C) : normH1Pipe Lz u ^ 2 = normL2Pipe Lz u ^ 2 + normGradL2Pipe Lz u ^ 2 := by
    rw [normH1Pipe,Real.sq_sqrt (by positivity)]
  have s₂ (u : Space3 → Space3C) : normH2Pipe Lz u ^ 2 = normL2Pipe Lz u ^ 2 + normGradL2Pipe Lz u ^ 2 + normHessL2Pipe Lz u ^ 2 := by
    rw [normH2Pipe,Real.sq_sqrt (by positivity),s₁]
  have n₀ := mul_nonneg (sq_nonneg Q) (sq_nonneg (normL2Pipe Lz w))
  have n₁ := mul_nonneg (sq_nonneg Q) (sq_nonneg (normGradL2Pipe Lz w))
  have n₂ := mul_nonneg (sq_nonneg Q) (sq_nonneg (normHessL2Pipe Lz w))
  constructor
  · refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by norm_num) hQ) (Real.sqrt_nonneg _))
    rw [mul_pow,mul_pow,s₁,s₁]
    change _ ≤ 40 ^ 2 * Q ^ 2 * _
    linarith
  · refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by norm_num) hQ) (Real.sqrt_nonneg _))
    rw [mul_pow,mul_pow,s₂,s₂]
    change _ ≤ 40 ^ 2 * Q ^ 2 * _
    linarith

/-- The multiplier preserves one frequency. -/
lemma mult_single (hw : InH2Pipe Lz w) {n k : ℤ} (hs : SingleMode Lz n k w) :
    ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k (pipeMultiplier a b c w) x = pipeMultiplier a b c w x := by
  have hV : MemLp (fun y => (poiseuilleV y : ℂ) • w y) 2 (pipeMeasure Lz) := by
    rw [show (fun y => (poiseuilleV y : ℂ) • w y) = poiseuilleV • w from funext fun y => Complex.coe_smul _ _]
    exact base_product_l2 hw.1.1
  have h₁ := vecAvg_linear hw.1.1 hV a b n k
  have h₂ := vecAvg_linear ((hw.1.1.const_smul a).add (hV.const_smul b)) (lift_l2 hw.1.1) 1 c n k
  filter_upwards [h₁,h₂,vecAvg_lift hw.1.1 n k,(single_iff hw.1.1 n k).mp hs] with x e₁ e₂ e₃ e₄
  have hd : pipeMultiplier a b c w = (1 : ℂ) • (a • w + b • fun y => (poiseuilleV y : ℂ) • w y) + c • liftField w := by
    funext y
    simp [pipeMultiplier,liftField]
  rw [hd,e₂,e₁,vecAvg_base,e₃,e₄]
  have hl : liftField (vecAvg Lz n k w) x = liftField w x := by simp only [liftField,WfieldC,e₄]
  rw [hl]
  rfl

theorem mode_multiply (hL : 0 < Lz) (hw : InH2Pipe Lz w) {n k : ℤ} (hk : k ≠ 0) (hs : SingleMode Lz n k w) (a b c : ℂ) :
    let f := pipeMultiplier a b c w
    (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) ∧ InH2Pipe Lz f ∧
    modeNormH1 Lz f n k ≤ 40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * modeNormH1 Lz w n k ∧
    modeNormH2 Lz f n k ≤ 40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * modeNormH2 Lz w n k := by
  intro f
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  have hf : InH2Pipe Lz f := mult_h2 hL hw
  have he := mult_single (a := a) (b := b) (c := c) hw hs
  have hwe := (single_iff hw.1.1 n k).mp hs
  obtain ⟨b₁,b₂⟩ := mult_bounds (a := a) (b := b) (c := c) hL hw
  have hm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0 := by
    have hmem := hf.1.1
    apply (meanFree_iff hL (X := hmem.toLp f) hmem.coeFn_toLp).mp
    apply (meanFree_iff hL (f := vecAvg Lz n k f) ?_).mpr (ae_of_all _ (vecAvg_mean hL f n hk))
    filter_upwards [hmem.coeFn_toLp,he] with x h₁ h₂
    rw [h₁,h₂]
  have e₁ (u : Space3 → Space3C) (hu : MemLp u 2 (pipeMeasure Lz)) (h : ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k u x = u x) :
      modeNormH1 Lz u n k = (Real.sqrt (2 * Real.pi * Lz))⁻¹ * normH1Pipe Lz u :=
    norm_scale hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by rw [modeNormH1_avg hL hu,normH1_congr h])
  have e₂ (u : Space3 → Space3C) (hu : MemLp u 2 (pipeMeasure Lz)) (h : ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k u x = u x) :
      modeNormH2 Lz u n k = (Real.sqrt (2 * Real.pi * Lz))⁻¹ * normH2Pipe Lz u :=
    norm_scale hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by rw [modeNormH2_avg hL hu,normH2_congr h])
  refine ⟨hm,hf,?_,?_⟩
  · rw [e₁ f hf.1.1 he,e₁ w hw.1.1 hwe,mul_left_comm]
    exact mul_le_mul_of_nonneg_left b₁ (by positivity)
  · rw [e₂ f hf.1.1 he,e₂ w hw.1.1 hwe,mul_left_comm]
    exact mul_le_mul_of_nonneg_left b₂ (by positivity)

end PipePoiseuille
