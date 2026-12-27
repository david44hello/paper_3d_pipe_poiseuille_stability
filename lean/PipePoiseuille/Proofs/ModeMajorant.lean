-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeLine
public import PipePoiseuille.Proofs.ModeDensity
public import PipePoiseuille.Proofs.ProfileBounds

/-!
# Radial energies of the derivatives of one smooth mode

All first or second Cartesian derivatives of one frequency form a tensor
in a circular frame. The sum of their squares depends only on the radius,
so its weighted integral is the modal Sobolev norm.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz : ℝ} {f : Space3 → Space3C}

lemma partial_combination {κ : Type} [Fintype κ] {g : κ → Space3 → ℂ} (hg : ∀ j, ContDiff ℝ ∞ (g j)) (c : κ → ℂ) (i : Fin 3) (x : Space3) :
    partial3 i (fun y => ∑ j, c j * g j y) x = ∑ j, c j * partial3 i (g j) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (((hg j).differentiable (by simp) x).hasFDerivAt.const_mul (c j))
  unfold partial3
  rw [h.fderiv,sum_apply]
  rfl

lemma combine_smooth {κ : Type} [Fintype κ] {g : κ → Space3 → ℂ} (hg : ∀ j, IsSmoothPeriodicPipe Lz (g j)) (c : κ → ℂ) :
    IsSmoothPeriodicPipe Lz (fun y => ∑ j, c j * g j y) :=
  ⟨ContDiff.sum fun j _ => contDiff_const.mul (hg j).1,fun x => Finset.sum_congr rfl fun j _ => by rw [(hg j).2 x]⟩

lemma scalar_partial_periodic {φ : Space3 → ℂ} (hφ : IsSmoothPeriodicPipe Lz φ) (i : Fin 3) : IsSmoothPeriodicPipe Lz (partial3 i φ) := by
  refine ⟨partial_smooth hφ.1 i,fun x => ?_⟩
  have he (y : Space3) : shiftZ Lz y = y + Lz • basis3 2 := by
    ext j
    fin_cases j <;> simp [shiftZ,mkSpace3,basis3]
  have hs : (fun y => φ (y + Lz • basis3 2)) = φ := funext fun y => by rw [← he,hφ.2]
  unfold partial3
  rw [he,← fderiv_comp_add_right,hs]

namespace Frame
variable {ι : Type} [Fintype ι] (F : Frame ι) {T : ι → Space3 → ℂ}

/-- The classical derivative of a projected smooth tensor. -/
theorem avg_partial (hL : 0 < Lz) (hT : ∀ γ, IsSmoothPeriodicPipe Lz (T γ)) (n k : ℤ) (i : Fin 3) (β : ι) (x : Space3) :
    partial3 i (F.avg Lz n k T β) x = F.next.avg Lz n k (fun p => partial3 p.1 (T p.2)) (i,β) x := by
  have hc (α : ι) : IsSmoothPeriodicPipe Lz (F.comp T α) := combine_smooth hT (F.C α)
  have h₁ : partial3 i (F.avg Lz n k T β) x =
      ∑ α, star (F.C α β) * partial3 i (modeAvg Lz (F.comp T α) (n + F.w α) k) x :=
    partial_combination (fun α => modeAvg_smooth (hc α).1 Lz _ k) (fun α => star (F.C α β)) i x
  have h₂ (α : ι) : partial3 i (modeAvg Lz (F.comp T α) (n + F.w α) k) x =
      ∑ a : Fin 3, star (circ a i) * modeAvg Lz (F.next.comp (fun p => partial3 p.1 (T p.2)) (a,α)) (n + F.next.w (a,α)) k x := by
    rw [← circ_inverse (fun j => partial3 j (modeAvg Lz (F.comp T α) (n + F.w α) k) x) i]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hd : circD a (F.comp T α) = F.next.comp (fun p => partial3 p.1 (T p.2)) (a,α) := by
      funext y
      simp only [circD,comp,Fintype.sum_prod_type,next]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show partial3 j (F.comp T α) y = ∑ γ, F.C α γ * partial3 j (T γ) y from partial_combination (fun γ => (hT γ).1) (F.C α) j y,Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring
    have hh := modeAvg_circ (hc α).1 hL (hc α).2 (n + F.w α) k a x
    rw [hd,show n + F.w α + spin a = n + F.next.w (a,α) by simp only [next]; ring] at hh
    exact congrArg (star (circ a i) * ·) hh
  rw [h₁]
  simp only [h₂,Finset.mul_sum]
  rw [avg,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
  simp only [next,star_mul]
  ring

/-- Sum of the squared coefficients of a tensor in the circular frame. -/
def energy (Lz : ℝ) (n k : ℤ) (T : ι → Space3 → ℂ) (r : ℝ) : ℝ :=
  ∑ α, ‖fourierCoeffCyl Lz (F.comp T α) (n + F.w α) k r‖ ^ 2

variable {F}

lemma line_energy (n k : ℤ) {r : ℝ} (hr : 0 ≤ r) : ∑ β, ‖F.avg Lz n k T β (linePt r)‖ ^ 2 = F.energy Lz n k T r := by
  rw [avg_square]
  unfold energy
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [modeAvg_norm,show rad3 (linePt r) = r from rad_cyl hr 0 0]

lemma coeff_line (φ : Space3 → ℂ) (m k : ℤ) (r : ℝ) : fourierCoeffCyl Lz φ m k r = modeAvg Lz φ m k (linePt r) := by
  rw [linePt,modeAvg_cyl]
  simp

lemma coeff_continuous {φ : Space3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (m k : ℤ) : Continuous (fourierCoeffCyl Lz φ m k) := by
  rw [show fourierCoeffCyl Lz φ m k = fun r => modeAvg Lz φ m k (linePt r) from funext (coeff_line φ m k)]
  exact (line_smooth (modeAvg_smooth hφ Lz m k)).continuous

lemma energy_continuous (hT : ∀ γ, IsSmoothPeriodicPipe Lz (T γ)) (n k : ℤ) : Continuous (F.energy Lz n k T) :=
  continuous_finsetSum _ fun α _ => (coeff_continuous (combine_smooth hT (F.C α)).1 _ k).norm.pow 2

lemma energy_nonneg (n k : ℤ) (r : ℝ) : 0 ≤ F.energy Lz n k T r := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_integral (hL : 0 < Lz) (hT : ∀ γ, IsSmoothPeriodicPipe Lz (T γ)) (n k : ℤ) :
    2 * Real.pi * Lz * ∫ r in Ioo (0 : ℝ) 1, F.energy Lz n k T r * r = ∑ β, normL2Pipe Lz (F.avg Lz n k T β) ^ 2 := by
  have hs (α : ι) := (combine_smooth hT (F.C α)).1
  rw [avg_norm hL (fun γ => pipe_continuous_l2 (hT γ).1.continuous Lz)]
  have he (α : ι) : normL2Pipe Lz (modeAvg Lz (F.comp T α) (n + F.w α) k) ^ 2 =
      2 * Real.pi * Lz * radL2Norm (fourierCoeffCyl Lz (F.comp T α) (n + F.w α) k) ^ 2 :=
    modeAvg_norm_sq hL (pipe_continuous_l2 (hs α).continuous Lz) (n + F.w α) k
  simp only [he]
  rw [← Finset.mul_sum]
  congr 1
  unfold energy
  simp_rw [Finset.sum_mul]
  have hi (α : ι) : Integrable (fun r => ‖fourierCoeffCyl Lz (F.comp T α) (n + F.w α) k r‖ ^ 2 * r) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    integrableOn_norm_sq_mul_r (coeff_continuous (hs α) (n + F.w α) k).continuousOn
  rw [integral_finsetSum _ fun α _ => hi α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [radL2Norm,Real.sq_sqrt]
  exact setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg (sq_nonneg _) hr.1.le

end Frame

lemma component_smooth (hf : ContDiff ℝ ∞ f) (i c : Fin 3) (x : Space3) : partial3 i f x c = partial3 i (vecComp f c) x := by
  have h := ((projC c).restrictScalars ℝ).hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt
  unfold partial3
  rw [show fderiv ℝ (vecComp f c) x = _ from h.fderiv]
  rfl

lemma vecComp_periodic (hf : IsSmoothPeriodicPipe Lz f) (c : Fin 3) : IsSmoothPeriodicPipe Lz (vecComp f c) :=
  ⟨((projC c).restrictScalars ℝ).contDiff.comp hf.1,fun x => congrArg (fun y : Space3C => y c) (hf.2 x)⟩

/-- First and second derivatives of all three components. -/
def gradT (f : Space3 → Space3C) (p : Fin 3 × Fin 3) : Space3 → ℂ := partial3 p.1 (vecComp f p.2)
def hessT (f : Space3 → Space3C) (p : Fin 3 × (Fin 3 × Fin 3)) : Space3 → ℂ := partial3 p.1 (gradT f p.2)

lemma gradT_periodic (hf : IsSmoothPeriodicPipe Lz f) (p) : IsSmoothPeriodicPipe Lz (gradT f p) :=
  scalar_partial_periodic (vecComp_periodic hf p.2) p.1
lemma hessT_periodic (hf : IsSmoothPeriodicPipe Lz f) (p) : IsSmoothPeriodicPipe Lz (hessT f p) :=
  scalar_partial_periodic (gradT_periodic hf p.2) p.1

lemma vecAvg_grad (hL : 0 < Lz) (hf : IsSmoothPeriodicPipe Lz f) (n k : ℤ) (p : Fin 3 × Fin 3) :
    gradT (vecAvg Lz n k f) p = gradFrame.avg Lz n k (gradT f) p :=
  funext fun x => Frame.avg_partial Frame.vector hL (vecComp_periodic hf) n k p.1 p.2 x

lemma vecAvg_hess (hL : 0 < Lz) (hf : IsSmoothPeriodicPipe Lz f) (n k : ℤ) (p : Fin 3 × (Fin 3 × Fin 3)) :
    hessT (vecAvg Lz n k f) p = hessFrame.avg Lz n k (hessT f) p := by
  funext x
  unfold hessT
  rw [vecAvg_grad hL hf]
  exact Frame.avg_partial gradFrame hL (gradT_periodic hf) n k p.1 p.2 x

lemma grad_classical (hL : 0 < Lz) (hf : IsSmoothPeriodicPipe Lz f) (p : Fin 3 × Fin 3) :
    ∀ᵐ x ∂pipeMeasure Lz, gradComp Lz f p x = gradT f p x := by
  filter_upwards [weak_unique hL ((hf.h1 hL).weak p.1) (smooth_weak hL hf p.1)] with x hx
  change weakDerivPipe Lz p.1 f x p.2 = _
  rw [hx]
  exact component_smooth hf.1 p.1 p.2 x

lemma hess_classical (hL : 0 < Lz) (hf : IsSmoothPeriodicPipe Lz f) (p : Fin 3 × (Fin 3 × Fin 3)) :
    ∀ᵐ x ∂pipeMeasure Lz, hessComp Lz f p x = hessT f p x := by
  have h₁ := weak_unique hL ((hf.h1 hL).weak p.2.1) (smooth_weak hL hf p.2.1)
  have h₂ := hf.partial p.2.1
  filter_upwards [weak_unique hL ((h₂.h1 hL).weak p.1) (smooth_weak hL h₂ p.1)] with x hx
  change weakDerivPipe Lz p.1 (weakDerivPipe Lz p.2.1 f) x p.2.2 = _
  rw [weak_derivative_ae p.1 h₁,hx,component_smooth h₂.1]
  unfold hessT
  rw [show vecComp (partial3 p.2.1 f) p.2.2 = gradT f p.2 from funext fun y => component_smooth hf.1 _ _ y]

/-- Radial energies of the first and second derivatives, bounded by the modal norms. -/
theorem mode_energies (hL : 0 < Lz) (hf : IsSmoothPeriodicPipe Lz f) (n k : ℤ) : ∃ E₁ E₂ : ℝ → ℝ,
    Continuous E₁ ∧ Continuous E₂ ∧ (∀ r, 0 ≤ E₁ r) ∧ (∀ r, 0 ≤ E₂ r) ∧
    (∫ r in Ioo (0 : ℝ) 1, E₁ r * r) ≤ modeNormH1 Lz f n k ^ 2 ∧
    (∫ r in Ioo (0 : ℝ) 1, E₁ r * r) + (∫ r in Ioo (0 : ℝ) 1, E₂ r * r) ≤ modeNormH2 Lz f n k ^ 2 ∧
    ∀ r, 0 ≤ r → (∑ p, ‖gradT (vecAvg Lz n k f) p (linePt r)‖ ^ 2 = E₁ r) ∧ (∑ p, ‖hessT (vecAvg Lz n k f) p (linePt r)‖ ^ 2 = E₂ r) := by
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  have hF := hf.h2 hL
  have hm := hF.1.1
  have hg := gradT_periodic hf
  have hh := hessT_periodic hf
  have e₁ : 2 * Real.pi * Lz * ∫ r in Ioo (0 : ℝ) 1, gradFrame.energy Lz n k (gradT f) r * r = normGradL2Pipe Lz (modeLift Lz f n k) ^ 2 := by
    rw [Frame.energy_integral hL hg,lift_grad hm,grad_mode hL hF.1]
    have hc := Frame.avg_congr (F := gradFrame) (grad_classical hL hf) n k
    exact Finset.sum_congr rfl fun p _ => by rw [norm_congr (hc.mono fun x hx => hx p)]
  have e₂ : 2 * Real.pi * Lz * ∫ r in Ioo (0 : ℝ) 1, hessFrame.energy Lz n k (hessT f) r * r = normHessL2Pipe Lz (modeLift Lz f n k) ^ 2 := by
    rw [Frame.energy_integral hL hh,lift_hess hm,hess_mode hL hF]
    have hc := Frame.avg_congr (F := hessFrame) (hess_classical hL hf) n k
    exact Finset.sum_congr rfl fun p _ => by rw [norm_congr (hc.mono fun x hx => hx p)]
  have i₁ : ∫ r in Ioo (0 : ℝ) 1, gradFrame.energy Lz n k (gradT f) r * r = normGradL2Pipe Lz (modeLift Lz f n k) ^ 2 / (2 * Real.pi * Lz) := by
    rw [eq_div_iff hA.ne',mul_comm]
    exact e₁
  have i₂ : ∫ r in Ioo (0 : ℝ) 1, hessFrame.energy Lz n k (hessT f) r * r = normHessL2Pipe Lz (modeLift Lz f n k) ^ 2 / (2 * Real.pi * Lz) := by
    rw [eq_div_iff hA.ne',mul_comm]
    exact e₂
  have s₁ : modeNormH1 Lz f n k ^ 2 = modeNormL2 Lz f n k ^ 2 + normGradL2Pipe Lz (modeLift Lz f n k) ^ 2 / (2 * Real.pi * Lz) :=
    Real.sq_sqrt (by positivity)
  have s₂ : modeNormH2 Lz f n k ^ 2 = modeNormH1 Lz f n k ^ 2 + normHessL2Pipe Lz (modeLift Lz f n k) ^ 2 / (2 * Real.pi * Lz) :=
    Real.sq_sqrt (by positivity)
  refine ⟨gradFrame.energy Lz n k (gradT f),hessFrame.energy Lz n k (hessT f),Frame.energy_continuous hg n k,Frame.energy_continuous hh n k,
    Frame.energy_nonneg n k,Frame.energy_nonneg n k,?_,?_,fun r hr => ⟨?_,?_⟩⟩
  · rw [i₁,s₁]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [i₁,i₂,s₂,s₁]
    linarith only [sq_nonneg (modeNormL2 Lz f n k)]
  · simp only [vecAvg_grad hL hf]
    exact Frame.line_energy n k hr
  · simp only [vecAvg_hess hL hf]
    exact Frame.line_energy n k hr

end PipePoiseuille
