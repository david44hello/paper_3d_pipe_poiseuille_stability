-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeMultiply

/-!
# The energy vectors of one frequency of a resolvent solution

The angular derivative of one frequency is multiplication by its angular
index. Together with the projected equation this gives every field of the
normalized modal test.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz ν : ℝ} {s : ℂ} {φ g g₀ g₁ : Space3 → ℂ} {f u v w : Space3 → Space3C}

/-- A square-integrable field with zero integral against each test vanishes. -/
lemma tested_zero (hL : 0 < Lz) (hg : MemLp g 2 (pipeMeasure Lz))
    (h : ∀ χ : Space3 → ℝ, IsSmoothPeriodicPipeTest Lz χ → ∫ x, χ x • g x ∂pipeMeasure Lz = 0) :
    ∀ᵐ x ∂pipeMeasure Lz, g x = 0 := by
  have hz : MemLp (fun _ : Space3 => (0 : ℂ)) 2 (pipeMeasure Lz) := MemLp.zero
  apply weak_unique hL (u := fun _ => (0 : ℂ)) (i := 2) ⟨hz,hg,fun χ hχ => ?_⟩ ⟨hz,hz,fun χ hχ => ?_⟩
  · rw [show ∫ x in PipeFund Lz, χ x • g x = 0 from h χ hχ]
    simp
  · simp

lemma coordinate_mem (hg : MemLp g 2 (pipeMeasure Lz)) (i : Fin 3) (hi : i ≠ 2) :
    MemLp (fun x => (x i : ℂ) * g x) 2 (pipeMeasure Lz) := by
  have hc : Continuous (fun x : Space3 => (x i : ℂ)) := by fun_prop
  refine hg.mono (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (coordinate_bound hx i hi)

lemma axis_test {X : Space3 → ℂ} (hX : IsSmoothPeriodicPipeTest Lz X) (i j : Fin 3) (hi : i ≠ 2) (hij : j ≠ i) :
    IsSmoothPeriodicPipeTest Lz (fun x => (x i : ℂ) * X x) ∧
      ∀ x, partial3 j (fun y => (y i : ℂ) * X y) x = (x i : ℂ) * partial3 j X x := by
  obtain ⟨⟨hc,hp⟩,r,hr,hw⟩ := hX
  have hi' : ContDiff ℝ ∞ (fun x : Space3 => (x i : ℂ)) := real_cast_smooth (coord_smooth i)
  refine ⟨⟨⟨hi'.mul hc,fun x => ?_⟩,r,hr,fun x hx => ?_⟩,fun x => ?_⟩
  · have hs : shiftZ Lz x i = x i := by fin_cases i <;> simp_all [shiftZ,mkSpace3]
    simp only [hp x,hs]
  · simp only [hw x hx,mul_zero]
  · rw [product_partial (hi'.differentiable (by simp) x) (hc.differentiable (by simp) x),coordinate_derivative,
      ite_eq_right hij,mul_zero,add_zero]

/-- The angular derivative of one frequency. -/
theorem angular_mode (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) {m k : ℤ}
    (h₀ : HasWeakDerivPipe Lz 0 (modeAvg Lz φ m k) g₀) (h₁ : HasWeakDerivPipe Lz 1 (modeAvg Lz φ m k) g₁) :
    ∀ᵐ x ∂pipeMeasure Lz, (x 0 : ℂ) * g₁ x - (x 1 : ℂ) * g₀ x = Complex.I * (m : ℂ) * modeAvg Lz φ m k x := by
  have hG := modeAvg_mem hL hφ m k
  have hA := coordinate_mem h₁.2.1 0 (by decide)
  have hB := coordinate_mem h₀.2.1 1 (by decide)
  have hC := hG.const_mul (Complex.I * (m : ℂ))
  have key := tested_zero hL ((hA.sub hB).sub hC) (fun χ hχ => ?_)
  · filter_upwards [key] with x hx
    exact sub_eq_zero.mp hx
  obtain ⟨hX,_⟩ := cast_test hχ
  let X : Space3 → ℂ := fun x => (χ x : ℂ)
  obtain ⟨t₀,p₀⟩ := axis_test hX 0 1 (by decide) (by decide)
  obtain ⟨t₁,p₁⟩ := axis_test hX 1 0 (by decide) (by decide)
  have w₁ : ∫ x, ((x 0 : ℂ) * partial3 1 X x) * modeAvg Lz φ m k x ∂pipeMeasure Lz = -∫ x, ((x 0 : ℂ) * X x) * g₁ x ∂pipeMeasure Lz := by
    rw [← weak_test h₁ t₀]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * modeAvg Lz φ m k x) (p₀ x).symm)
  have w₀ : ∫ x, ((x 1 : ℂ) * partial3 0 X x) * modeAvg Lz φ m k x ∂pipeMeasure Lz = -∫ x, ((x 1 : ℂ) * X x) * g₀ x ∂pipeMeasure Lz := by
    rw [← weak_test h₀ t₁]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * modeAvg Lz φ m k x) (p₁ x).symm)
  have hang : ContDiff ℝ ∞ (angularD X) :=
    ((real_cast_smooth (coord_smooth 0)).mul (partial_smooth hX.1.1 1)).sub
      ((real_cast_smooth (coord_smooth 1)).mul (partial_smooth hX.1.1 0))
  have hXm := pipe_continuous_l2 hX.1.1.continuous Lz
  have d₁ := modeAvg_dual hL (pipe_continuous_l2 hang.continuous Lz) hφ (-m) (-k)
  have d₂ := modeAvg_dual hL hXm hφ (-m) (-k)
  rw [neg_neg,neg_neg] at d₁ d₂
  have hm : modeAvg Lz (angularD X) (-m) (-k) = fun x => Complex.I * ((-m : ℤ) : ℂ) * modeAvg Lz X (-m) (-k) x :=
    funext (modeAvg_angular hX.1.1 Lz (-m) (-k))
  rw [hm] at d₁
  simp_rw [mul_assoc] at d₁
  rw [integral_const_mul,integral_const_mul,d₂] at d₁
  have c₀ := pipe_continuous_l2 (hX.1.1.continuous.mul (by fun_prop : Continuous fun x : Space3 => (x 0 : ℂ))) Lz
  have c₁ := pipe_continuous_l2 (hX.1.1.continuous.mul (by fun_prop : Continuous fun x : Space3 => (x 1 : ℂ))) Lz
  have q₁ := pipe_continuous_l2 ((by fun_prop : Continuous fun x : Space3 => (x 0 : ℂ)).mul (partial_smooth hX.1.1 1).continuous) Lz
  have q₀ := pipe_continuous_l2 ((by fun_prop : Continuous fun x : Space3 => (x 1 : ℂ)).mul (partial_smooth hX.1.1 0).continuous) Lz
  have e₁ : ∫ x, angularD X x * modeAvg Lz φ m k x ∂pipeMeasure Lz =
      -(∫ x, X x * ((x 0 : ℂ) * g₁ x) ∂pipeMeasure Lz) + ∫ x, X x * ((x 1 : ℂ) * g₀ x) ∂pipeMeasure Lz := by
    have hs : (fun x => angularD X x * modeAvg Lz φ m k x) = fun x =>
        ((x 0 : ℂ) * partial3 1 X x) * modeAvg Lz φ m k x - ((x 1 : ℂ) * partial3 0 X x) * modeAvg Lz φ m k x := by
      funext x
      rw [angularD,sub_mul]
    have s₁ : Integrable (fun x => ((x 0 : ℂ) * partial3 1 X x) * modeAvg Lz φ m k x) (pipeMeasure Lz) := pipe_product_integrable q₁ hG
    have s₀ : Integrable (fun x => ((x 1 : ℂ) * partial3 0 X x) * modeAvg Lz φ m k x) (pipeMeasure Lz) := pipe_product_integrable q₀ hG
    rw [hs,integral_sub s₁ s₀,w₁,w₀,sub_neg_eq_add]
    congr 2
    · congr 1
      funext x
      ring
    · funext x
      ring
  have e₂ : (fun x => χ x • (((fun x => (x 0 : ℂ) * g₁ x) - (fun x => (x 1 : ℂ) * g₀ x)) -
      fun x => Complex.I * (m : ℂ) * modeAvg Lz φ m k x) x) = fun x =>
      (X x * ((x 0 : ℂ) * g₁ x) - X x * ((x 1 : ℂ) * g₀ x)) - Complex.I * (m : ℂ) * (X x * modeAvg Lz φ m k x) := by
    funext x
    simp only [Pi.sub_apply,Complex.real_smul,X]
    ring
  have r₁ : Integrable (fun x => X x * ((x 0 : ℂ) * g₁ x)) (pipeMeasure Lz) := pipe_product_integrable hXm hA
  have r₀ : Integrable (fun x => X x * ((x 1 : ℂ) * g₀ x)) (pipeMeasure Lz) := pipe_product_integrable hXm hB
  have r : Integrable (fun x => X x * modeAvg Lz φ m k x) (pipeMeasure Lz) := pipe_product_integrable hXm hG
  have r₂ : Integrable (fun x => X x * ((x 0 : ℂ) * g₁ x) - X x * ((x 1 : ℂ) * g₀ x)) (pipeMeasure Lz) := r₁.sub r₀
  rw [e₂,integral_sub r₂ (r.const_mul _),integral_sub r₁ r₀,integral_const_mul]
  rw [e₁] at d₁
  push_cast at d₁
  linear_combination d₁

/-- The derivatives of one frequency are bounded by its full gradient. -/
theorem rotation_bound (hL : 0 < Lz) (hu : InH1Pipe Lz u) (n k : ℤ) : ∀ᵐ x ∂pipeMeasure Lz,
    (‖Complex.I * ((n : ℂ) + 1) * (vecAvg Lz n k u x 0 + Complex.I * vecAvg Lz n k u x 1)‖ ^ 2 +
      ‖Complex.I * ((n : ℂ) - 1) * (vecAvg Lz n k u x 0 - Complex.I * vecAvg Lz n k u x 1)‖ ^ 2) / 2 +
      ‖Complex.I * (n : ℂ) * vecAvg Lz n k u x 2‖ ^ 2 + ‖(Complex.I * (axialWave Lz k : ℂ)) • vecAvg Lz n k u x‖ ^ 2 ≤
      ∑ i, ‖weakDerivPipe Lz i (vecAvg Lz n k u) x‖ ^ 2 := by
  have hW := vecAvg_h1 hL hu n k
  let g : Fin 3 → Space3 → ℂ := fun α => Frame.vector.comp (vecComp (vecAvg Lz n k u)) α
  let D : Fin 3 → Fin 3 → Space3 → ℂ := fun i α => Frame.vector.comp (vecComp (weakDerivPipe Lz i (vecAvg Lz n k u))) α
  have hg (α : Fin 3) : g α = modeAvg Lz (Frame.vector.comp (vecComp u) α) (n + spin α) k := by
    funext y
    exact Frame.vector.coinverse (fun β => modeAvg Lz (Frame.vector.comp (vecComp u) β) (n + spin β) k y) α
  have hD (i α : Fin 3) : HasWeakDerivPipe Lz i (modeAvg Lz (Frame.vector.comp (vecComp u) α) (n + spin α) k) (D i α) := by
    rw [← hg]
    exact Frame.weak_sum (fun γ => vecComp_weak (hW.weak i) γ) (Frame.vector.C α)
  filter_upwards [ae_all_iff.mpr fun α => angular_mode hL (Frame.comp_mem (F := Frame.vector) (vecComp_mem hu.1) α) (hD 0 α) (hD 1 α),
    weak_unique hL (hW.weak 2) (vecAvg_dz hL (hu.weak 2) n k).1,ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hz hr
  have hrad : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hr.1.le
  have hrot (α : Fin 3) : ‖Complex.I * ((n + spin α : ℤ) : ℂ) * g α x‖ ^ 2 ≤ ‖D 0 α x‖ ^ 2 + ‖D 1 α x‖ ^ 2 := by
    rw [hg,← hx α]
    have h₁ : ‖(x 0 : ℂ) * D 1 α x - (x 1 : ℂ) * D 0 α x‖ ≤ |x 0| * ‖D 1 α x‖ + |x 1| * ‖D 0 α x‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h₂ : (|x 0| * ‖D 1 α x‖ + |x 1| * ‖D 0 α x‖) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) * (‖D 0 α x‖ ^ 2 + ‖D 1 α x‖ ^ 2) := by
      rw [← sq_abs (x 0),← sq_abs (x 1)]
      linarith only [sq_nonneg (|x 0| * ‖D 0 α x‖ - |x 1| * ‖D 1 α x‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans (h₂.trans (mul_le_of_le_one_left (by positivity) hrad))
  have hsum (i : Fin 3) : ∑ α, ‖D i α x‖ ^ 2 = ‖weakDerivPipe Lz i (vecAvg Lz n k u) x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Frame.vector.square fun γ => weakDerivPipe Lz i (vecAvg Lz n k u) x γ
  have hh : ‖halfRoot‖ ^ 2 = 1 / 2 := by
    rw [← norm_pow,sq,halfRoot_square]
    norm_num
  have e₀ : ‖Complex.I * ((n + spin 0 : ℤ) : ℂ) * g 0 x‖ ^ 2 =
      ‖Complex.I * ((n : ℂ) + 1) * (vecAvg Lz n k u x 0 + Complex.I * vecAvg Lz n k u x 1)‖ ^ 2 / 2 := by
    rw [show g 0 x = halfRoot * (vecAvg Lz n k u x 0 + Complex.I * vecAvg Lz n k u x 1) from (frame_zero _ x).trans (by ring),
      show ((n + spin 0 : ℤ) : ℂ) = (n : ℂ) + 1 by simp [spin],mul_left_comm,norm_mul halfRoot,mul_pow,hh]
    ring
  have e₁ : ‖Complex.I * ((n + spin 1 : ℤ) : ℂ) * g 1 x‖ ^ 2 =
      ‖Complex.I * ((n : ℂ) - 1) * (vecAvg Lz n k u x 0 - Complex.I * vecAvg Lz n k u x 1)‖ ^ 2 / 2 := by
    rw [show g 1 x = halfRoot * (vecAvg Lz n k u x 0 - Complex.I * vecAvg Lz n k u x 1) from (frame_one _ x).trans (by ring),
      show ((n + spin 1 : ℤ) : ℂ) = (n : ℂ) - 1 by simp [spin,sub_eq_add_neg],mul_left_comm,norm_mul halfRoot,mul_pow,hh]
    ring
  have e₂ : ‖Complex.I * ((n + spin 2 : ℤ) : ℂ) * g 2 x‖ ^ 2 = ‖Complex.I * (n : ℂ) * vecAvg Lz n k u x 2‖ ^ 2 := by
    rw [show g 2 x = vecAvg Lz n k u x 2 from frame_two _ x,show ((n + spin 2 : ℤ) : ℂ) = (n : ℂ) by simp [spin]]
  have h := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hrot α
  rw [Finset.sum_add_distrib,hsum,hsum,Fin.sum_univ_three,e₀,e₁,e₂] at h
  rw [Fin.sum_univ_three,← hz]
  linarith only [h]

section Lebesgue
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Space3 → E}

abbrev modeScale (Lz : ℝ) : ℝ := (Real.sqrt (2 * Real.pi * Lz))⁻¹

/-- The normalized square-integrable class of a field. -/
def unitVec (h : MemLp F 2 (pipeMeasure Lz)) : Lp E 2 (pipeMeasure Lz) := (modeScale Lz : ℂ) • h.toLp F

lemma unit_ae (h : MemLp F 2 (pipeMeasure Lz)) : ∀ᵐ x ∂pipeMeasure Lz, unitVec h x = (modeScale Lz : ℂ) • F x := by
  filter_upwards [Lp.coeFn_smul (modeScale Lz : ℂ) (h.toLp F),h.coeFn_toLp] with x h₁ h₂
  rw [unitVec,h₁,Pi.smul_apply,h₂]

lemma unit_norm (h : MemLp F 2 (pipeMeasure Lz)) : ‖unitVec h‖ = modeScale Lz * normL2Pipe Lz F := by
  rw [unitVec,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Lp.norm_toLp]
  rfl

omit [NormedSpace ℂ E] in
lemma lp_square (v : Lp E 2 (pipeMeasure Lz)) : Integrable (fun x => ‖v x‖ ^ 2) (pipeMeasure Lz) ∧
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂pipeMeasure Lz := by
  have hm := Lp.memLp v
  refine ⟨hm.integrable_norm_pow (by norm_num),?_⟩
  have h := pipe_norm_sq (f := v) hm.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hm.aestronglyMeasurable.norm.pow 2)]
  refine h.trans (congrArg ENNReal.toReal (lintegral_congr fun x => ?_))
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

end Lebesgue

lemma unit_inner (hf : MemLp f 2 (pipeMeasure Lz)) (hu : MemLp u 2 (pipeMeasure Lz)) :
    inner ℂ (unitVec hf) (unitVec hu) = ((modeScale Lz ^ 2 : ℝ) : ℂ) * ∫ x, inner ℂ (f x) (u x) ∂pipeMeasure Lz := by
  rw [L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [unit_ae hf,unit_ae hu] with x h₁ h₂
  rw [h₁,h₂,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  push_cast
  ring

lemma pair_re (hf : MemLp f 2 (pipeMeasure Lz)) (hu : MemLp u 2 (pipeMeasure Lz)) :
    (∫ x, inner ℂ (f x) (u x) ∂pipeMeasure Lz).re = ∫ x, inner ℝ (f x) (u x) ∂pipeMeasure Lz :=
  (integral_re (pipe_inner_integrable hf hu)).symm

/-- The normalized frequency of a resolvent solution satisfies every identity
used in the modal energy estimate. -/
theorem physical_mode (hL : 0 < Lz) (h : IsResolventSol Lz ν s f u) (n : ℤ) {k : ℤ} (hk : k ≠ 0) :
    PhysicalTest Lz ν s f u n k := by
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  have hV : 0 < Real.sqrt (2 * Real.pi * Lz) := Real.sqrt_pos.mpr hA
  have hf := h.force_mem hL
  have hu := h.1.1.1
  obtain ⟨hd,_,_,_,_,P,hP,_,he⟩ := h.project hL n hk
  have hW := hd.1.1.1
  have hF := vecAvg_mem hL hf n k
  have hΔ := lap_mem hd.1
  have hB : MemLp (fun x => (poiseuilleV x : ℂ) • vecAvg Lz n k u x) 2 (pipeMeasure Lz) := by
    rw [show (fun x => (poiseuilleV x : ℂ) • vecAvg Lz n k u x) = poiseuilleV • vecAvg Lz n k u from
      funext fun y => Complex.coe_smul _ _]
    exact base_product_l2 hW
  have hG := gradient_mem hP
  have hR := (cylindrical_mem hW).2.2
  have hJ : MemLp (fun x => mkSpace3C 0 0 (WfieldC (vecAvg Lz n k u) x)) 2 (pipeMeasure Lz) := by
    have hj := join_mem (T := ![fun _ => 0,fun _ => 0,WfieldC (vecAvg Lz n k u)]) (Lz := Lz) (fun c => by
      fin_cases c
      · exact MemLp.zero
      · exact MemLp.zero
      · exact hR)
    refine hj.ae_eq (ae_of_all _ fun x => ?_)
    ext c
    fin_cases c <;> rfl
  have hdz := weak_unique hL (hd.1.1.weak 2) (vecAvg_dz hL (hu.weak 2) n k).1
  have hgrad : (normGradL2Pipe Lz (vecAvg Lz n k u) / Real.sqrt (2 * Real.pi * Lz)) ^ 2 =
      modeScale Lz ^ 2 * normGradL2Pipe Lz (vecAvg Lz n k u) ^ 2 := by
    rw [div_eq_inv_mul,mul_pow]
  obtain ⟨⟨_,hg₁⟩,_,hpress⟩ := weak_green hL _ hd
  refine ⟨{ w := unitVec hW, f := unitVec hF, lap := unitVec hΔ, Vw := unitVec hB, lift := unitVec hJ, gradP := unitVec hG
            x := unitVec (vecComp_mem hW 0), y := unitVec (vecComp_mem hW 1), z := unitVec (vecComp_mem hW 2)
            rwᵣ := unitVec hR, G := normGradL2Pipe Lz (vecAvg Lz n k u) / Real.sqrt (2 * Real.pi * Lz)
            components := ?_, derivatives := ?_, momentum := ?_, green := ?_, skew := ?_, pressure := ?_, axial := ?_ },?_⟩
  · simp only [unit_norm,mul_pow]
    rw [vector_norm hW,Fin.sum_univ_three]
    ring
  · set v₁ := (Complex.I * ((n : ℂ) + 1)) • (unitVec (vecComp_mem hW 0) + Complex.I • unitVec (vecComp_mem hW 1)) with hv₁
    set v₂ := (Complex.I * ((n : ℂ) - 1)) • (unitVec (vecComp_mem hW 0) - Complex.I • unitVec (vecComp_mem hW 1)) with hv₂
    set v₃ := (Complex.I * (n : ℂ)) • unitVec (vecComp_mem hW 2) with hv₃
    set v₄ := (Complex.I * (axialWave Lz k : ℂ)) • unitVec hW with hv₄
    have hgsq : normGradL2Pipe Lz (vecAvg Lz n k u) ^ 2 =
        ∫ x, ∑ i, ‖weakDerivPipe Lz i (vecAvg Lz n k u) x‖ ^ 2 ∂pipeMeasure Lz := by
      rw [normGradL2Pipe,Real.sq_sqrt (by positivity),integral_finsetSum _ fun i _ => (hd.1.1.weak i).2.1.integrable_norm_pow (by norm_num)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pipe_square (hd.1.1.weak i).2.1]
      simp_rw [real_inner_self_eq_norm_sq]
    have hi : Integrable (fun x => ∑ i, ‖weakDerivPipe Lz i (vecAvg Lz n k u) x‖ ^ 2) (pipeMeasure Lz) :=
      integrable_finsetSum _ fun i _ => (hd.1.1.weak i).2.1.integrable_norm_pow (by norm_num)
    have j₁₂ : Integrable (fun x => ‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) (pipeMeasure Lz) := (lp_square v₁).1.add (lp_square v₂).1
    have j₃ : Integrable (fun x => (‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) / 2) (pipeMeasure Lz) := j₁₂.div_const 2
    have j₄ : Integrable (fun x => (‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) / 2 + ‖v₃ x‖ ^ 2) (pipeMeasure Lz) := j₃.add (lp_square v₃).1
    rw [hgrad,hgsq,(lp_square v₁).2,(lp_square v₂).2,(lp_square v₃).2,(lp_square v₄).2,
      ← integral_add (lp_square v₁).1 (lp_square v₂).1,← integral_div,← integral_add j₃ (lp_square v₃).1,← integral_add j₄ (lp_square v₄).1,← integral_const_mul]
    refine integral_mono_ae (j₄.add (lp_square v₄).1) (hi.const_mul _) ?_
    filter_upwards [rotation_bound hL hu n k,unit_ae (vecComp_mem hW 0),unit_ae (vecComp_mem hW 1),unit_ae (vecComp_mem hW 2),unit_ae hW,
      Lp.coeFn_smul (Complex.I * ((n : ℂ) + 1)) (unitVec (vecComp_mem hW 0) + Complex.I • unitVec (vecComp_mem hW 1)),
      Lp.coeFn_smul (Complex.I * ((n : ℂ) - 1)) (unitVec (vecComp_mem hW 0) - Complex.I • unitVec (vecComp_mem hW 1)),
      Lp.coeFn_smul (Complex.I * (n : ℂ)) (unitVec (vecComp_mem hW 2)),Lp.coeFn_smul (Complex.I * (axialWave Lz k : ℂ)) (unitVec hW),
      Lp.coeFn_add (unitVec (vecComp_mem hW 0)) (Complex.I • unitVec (vecComp_mem hW 1)),
      Lp.coeFn_sub (unitVec (vecComp_mem hW 0)) (Complex.I • unitVec (vecComp_mem hW 1)),
      Lp.coeFn_smul Complex.I (unitVec (vecComp_mem hW 1))] with x hx x₀ x₁ x₂ xw a₁ a₂ a₃ a₄ b₁ b₂ b₃
    rw [hv₁,hv₂,hv₃,hv₄,a₁,a₂,a₃,a₄]
    simp only [Pi.smul_apply,b₁,b₂,Pi.add_apply,Pi.sub_apply,b₃,x₀,x₁,x₂,xw,smul_eq_mul]
    have hs (z : ℂ) : ‖(modeScale Lz : ℂ) * z‖ ^ 2 = modeScale Lz ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hsv (z : Space3C) : ‖(modeScale Lz : ℂ) • z‖ ^ 2 = modeScale Lz ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [show Complex.I * ((n : ℂ) + 1) * ((modeScale Lz : ℂ) * vecComp (vecAvg Lz n k u) 0 x + Complex.I * ((modeScale Lz : ℂ) * vecComp (vecAvg Lz n k u) 1 x)) =
        (modeScale Lz : ℂ) * (Complex.I * ((n : ℂ) + 1) * (vecAvg Lz n k u x 0 + Complex.I * vecAvg Lz n k u x 1)) by simp only [vecComp]; ring,
      show Complex.I * ((n : ℂ) - 1) * ((modeScale Lz : ℂ) * vecComp (vecAvg Lz n k u) 0 x - Complex.I * ((modeScale Lz : ℂ) * vecComp (vecAvg Lz n k u) 1 x)) =
        (modeScale Lz : ℂ) * (Complex.I * ((n : ℂ) - 1) * (vecAvg Lz n k u x 0 - Complex.I * vecAvg Lz n k u x 1)) by simp only [vecComp]; ring,
      show Complex.I * (n : ℂ) * ((modeScale Lz : ℂ) * vecComp (vecAvg Lz n k u) 2 x) = (modeScale Lz : ℂ) * (Complex.I * (n : ℂ) * vecAvg Lz n k u x 2) by
        simp only [vecComp]; ring,smul_comm _ (modeScale Lz : ℂ),hs,hs,hs,hsv]
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (modeScale Lz))]
  · have key : s • hW.toLp _ - (ν : ℂ) • hΔ.toLp _ + (Complex.I * (axialWave Lz k : ℂ)) • hB.toLp _ - (2 : ℂ) • hJ.toLp _ + hG.toLp _ = hF.toLp _ := by
      simp only [← MemLp.toLp_const_smul,← MemLp.toLp_sub,← MemLp.toLp_add]
      apply MemLp.toLp_congr
      filter_upwards [he,hdz] with x h₁ h₂
      rw [← h₁,h₂]
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
      have h₃ : mkSpace3C 0 0 (-2 * WfieldC (vecAvg Lz n k u) x) = -((2 : ℂ) • mkSpace3C 0 0 (WfieldC (vecAvg Lz n k u) x)) := by
        ext c
        fin_cases c <;> simp [mkSpace3C]
      rw [h₃]
      module
    unfold unitVec
    rw [← key]
    module
  · rw [unit_inner,Complex.re_ofReal_mul,pair_re hW hΔ,hg₁,hgrad]
    ring
  · have hr : ∫ x, inner ℂ (vecAvg Lz n k u x) ((poiseuilleV x : ℂ) • vecAvg Lz n k u x) ∂pipeMeasure Lz =
        ((∫ x, poiseuilleV x * ‖vecAvg Lz n k u x‖ ^ 2 ∂pipeMeasure Lz : ℝ) : ℂ) := by
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) integral_complex_ofReal
      dsimp only
      rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [unit_inner,hr,← Complex.ofReal_mul,Complex.ofReal_im]
  · have h₁ := (pair_re hW hG).trans (hpress P hP).2
    have hQ : InH1Pipe Lz (Complex.I • P + (0 : ℂ) • P) := hP.mix hP _ _
    have h₂ := (hpress _ hQ).2
    have h₃ : ∫ x, inner ℝ (vecAvg Lz n k u x) (weakGradPipeC Lz (Complex.I • P + (0 : ℂ) • P) x) ∂pipeMeasure Lz =
        (Complex.I * ∫ x, inner ℂ (vecAvg Lz n k u x) (weakGradPipeC Lz P x) ∂pipeMeasure Lz).re := by
      rw [← pair_re hW (gradient_mem hQ),← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards [grad_mix hL hP hP Complex.I 0] with x hx
      rw [hx,zero_smul,add_zero,inner_smul_right]
    rw [h₂,Complex.I_mul_re] at h₃
    rw [unit_inner,show ∫ x, inner ℂ (vecAvg Lz n k u x) (weakGradPipeC Lz P x) ∂pipeMeasure Lz = 0 from
      Complex.ext h₁ (by simpa using h₃.symm),mul_zero]
  · rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [unit_ae hW,unit_ae hJ,unit_ae (vecComp_mem hW 2),unit_ae hR] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,PiLp.inner_apply,Fin.sum_univ_three]
    simp [mkSpace3C,vecComp]
  · have hpol := vecAvg_polar hu.1 n k
    have hRm := (cylindrical_mem hu.1).1
    have hZm := (cylindrical_mem hu.1).2.1
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [lift_grad hu.1]
    · rw [unit_norm]
      exact (norm_scale hA (Real.sqrt_nonneg _) ENNReal.toReal_nonneg (modeNormL2_avg hL hu.1 n k)).symm
    · rw [unit_norm]
      exact (norm_scale hA (Real.sqrt_nonneg _) ENNReal.toReal_nonneg (modeNormL2_avg hL hf n k)).symm
    · rw [unit_norm]
      have h₁ : radL2Norm (modeHatR Lz u n k) = modeScale Lz * normL2Pipe Lz (modeAvg Lz (compR_C u) n k) := by
        unfold modeHatR
        rw [hat_norm]
        exact norm_scale hA (Real.sqrt_nonneg _) ENNReal.toReal_nonneg (modeAvg_norm_sq hL hRm n k).symm
      rw [h₁]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply ENNReal.toReal_mono (modeAvg_mem hL hRm n k).ne
      apply eLpNorm_mono_ae hR.aestronglyMeasurable
      filter_upwards [hpol,rad_unit] with x hx hr
      rw [hx.1,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le
    · rw [unit_norm]
      have h₁ : vecComp (vecAvg Lz n k u) 2 = modeAvg Lz (compZ_C u) n k := funext (vecAvg_axial n k u)
      rw [h₁]
      exact (norm_scale hA (Real.sqrt_nonneg _) ENNReal.toReal_nonneg (modeAvg_norm_sq hL hZm n k).symm).symm
    · filter_upwards [unit_ae hW,unit_ae hF,unit_ae (vecComp_mem hW 0),unit_ae (vecComp_mem hW 1),unit_ae (vecComp_mem hW 2),
        unit_ae hR,unit_ae hB,unit_ae hJ,modeLift_avg hu.1 n k,modeLift_avg hf n k] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
      have hs (y : Space3C) : Real.sqrt (2 * Real.pi * Lz) • ((modeScale Lz : ℂ) • y) = y := by
        rw [Complex.coe_smul,smul_smul,mul_inv_cancel₀ hV.ne',one_smul]
      refine ⟨by rw [h₁,hs,h₉],by rw [h₂,hs,h₁₀],by rw [h₃,h₁]; rfl,by rw [h₄,h₁]; rfl,by rw [h₅,h₁]; rfl,?_,?_,?_⟩
      · rw [h₆]
        unfold WfieldC
        rw [h₁]
        simp only [PiLp.smul_apply,smul_eq_mul]
        ring
      · rw [h₇,h₁,smul_comm]
      · rw [h₈,h₆]
        ext c
        fin_cases c <;> simp [mkSpace3C]

end PipePoiseuille
