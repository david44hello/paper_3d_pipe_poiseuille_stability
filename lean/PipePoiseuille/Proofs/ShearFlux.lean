-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.TestedSpatial

/-!
# The product rule for the base flow and the Stokes energy test

All derivatives here are classical in the open pipe. The radial tensor
uses the horizontal position and the axial derivative of velocity.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

def coordH (i : Fin 3) (x : Space3) : ℝ := if i = 2 then 0 else x i
def shearTensor (x v : Space3) : PiLp 2 (fun _ : Fin 3 => Space3) :=
  WithLp.toLp 2 (fun i => coordH i x • v)
def shear (u : Space3 → Space3) (x : Space3) := poiseuilleV x • partial3 2 u x

lemma shearTensor_bound {x : Space3} (hx : x ∈ PipeOpen)
    (G : PiLp 2 (fun _ : Fin 3 => Space3)) : ‖shearTensor x (G 2)‖ ≤ ‖G‖ := by
  apply le_trans _ (PiLp.norm_apply_le G 2)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  change ‖coordH 0 x • G 2‖ ^ 2 + ‖coordH 1 x • G 2‖ ^ 2 + ‖coordH 2 x • G 2‖ ^ 2 ≤ _
  simp [coordH,norm_smul,mul_pow]
  rw [← add_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) hx.le

lemma base_smooth : ContDiff ℝ ∞ poiseuilleV := by
  have he (i) : ContDiff ℝ ∞ (fun x : Space3 => x i) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff
  exact contDiff_const.sub (((he 0).pow 2).add ((he 1).pow 2))

lemma base_partial (i : Fin 3) (x : Space3) : partial3 i poiseuilleV x = -2 * coordH i x := by
  let e := fun j => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space3 →L[ℝ] ℝ)
  have hd (j) := (e j).hasFDerivAt (x := x)
  have h₁ := (hd 0).mul (hd 0)
  have h₂ := (hd 1).mul (hd 1)
  have h := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub (h₁.add h₂)
  have he : poiseuilleV = fun y => 1 - (e 0 y * e 0 y + e 1 y * e 1 y) := by
    funext y
    simp [poiseuilleV,radSq3,e,sq]
  unfold partial3
  rw [he]
  erw [h.fderiv]
  fin_cases i <;> simp [coordH,e,basis3,smul_apply] <;> ring

variable {u : Space3 → Space3} {p : Space3 → ℝ} {x : Space3}

lemma commute_partial (hu : ContDiffOn ℝ ∞ u PipeOpen) (hx : x ∈ PipeOpen) (i j : Fin 3) :
    partial3 i (partial3 j u) x = partial3 j (partial3 i u) x := by
  have hw := hu.contDiffAt (pipeOpen_isOpen.mem_nhds hx)
  have hd := (hw.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs := hw.isSymmSndFDerivAt (by simp)
  unfold partial3
  rw [fderiv_clm_apply hd (differentiableAt_const (basis3 j)),
    fderiv_clm_apply hd (differentiableAt_const (basis3 i))]
  simpa using hs (basis3 i) (basis3 j)

lemma shear_smooth (hu : ContDiffOn ℝ ∞ u PipeOpen) :
    ContDiffOn ℝ ∞ (shear u) PipeOpen :=
  base_smooth.contDiffOn.smul (partial3_smooth hu 2)

lemma shear_partial (hu : ContDiffOn ℝ ∞ u PipeOpen) (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i (shear u) x = poiseuilleV x • partial3 2 (partial3 i u) x -
      (2 : ℝ) • (coordH i x • partial3 2 u x) := by
  have hd := ((partial3_smooth hu 2).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [← commute_partial hu hx i 2]
  have he := base_partial i x
  unfold partial3 at he
  unfold partial3 shear
  erw [fderiv_fun_smul (base_smooth.differentiable (by simp) x) hd,
    add_apply, smul_apply,ContinuousLinearMap.smulRight_apply,he]
  simp only [smul_smul,neg_mul,neg_smul,sub_eq_add_neg]
  rfl

lemma div_shear (hu : ContDiffOn ℝ ∞ u PipeOpen) (hx : x ∈ PipeOpen)
    (hdiv : div3R (partial3 2 u) x = 0) :
    div3R (shear u) x = -2 * WfieldR (partial3 2 u) x := by
  rw [div_as_sum (((shear_smooth hu).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp))]
  rw [div_as_sum (((partial3_smooth hu 2).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt
    (by simp))] at hdiv
  have he (i) : partial3 i (shear u) x i = poiseuilleV x * partial3 i (partial3 2 u) x i -
      2 * (coordH i x * partial3 2 u x i) := by
    rw [shear_partial hu hx,commute_partial hu hx 2 i]
    rfl
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdiv, ← Finset.mul_sum,Fin.sum_univ_three]
  simp [coordH,WfieldR]

def fluxA (u : Space3 → Space3) (p : Space3 → ℝ) (i : Fin 3) (x : Space3) :=
  shear u x i * p x - inner ℝ (shear u x) (partial3 i u x)

def fluxB (u : Space3 → Space3) (i : Fin 3) (x : Space3) :=
  poiseuilleV x * inner ℝ (partial3 i u x) (partial3 i u x) * (1/2 : ℝ)

lemma fluxA_partial (hu : ContDiffOn ℝ ∞ u PipeOpen) (hp : ContDiffOn ℝ ∞ p PipeOpen)
    (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i (fluxA u p i) x =
      (shear u x i * partial3 i p x + partial3 i (fun y => shear u y i) x * p x) -
      (inner ℝ (shear u x) (partial3 i (partial3 i u) x) +
        inner ℝ (partial3 i (shear u) x) (partial3 i u x)) := by
  have hh := pipeOpen_isOpen.mem_nhds hx
  have ha := ((shear_smooth hu).contDiffAt hh).differentiableAt (by simp)
  have hai : DifferentiableAt ℝ (fun y => shear u y i) x :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).differentiableAt.comp x ha
  have hp' := (hp.contDiffAt hh).differentiableAt (by simp)
  have hi := ((partial3_smooth hu i).contDiffAt hh).differentiableAt (by simp)
  unfold partial3 fluxA
  erw [fderiv_sub (hai.mul hp') (ha.inner ℝ hi), sub_apply, fderiv_fun_mul hai hp',
    fderiv_inner_apply ℝ ha hi]
  simp [smul_apply,mul_comm (p x),partial3]
  rfl

lemma fluxB_partial (hu : ContDiffOn ℝ ∞ u PipeOpen) (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 2 (fluxB u i) x =
      poiseuilleV x * inner ℝ (partial3 2 (partial3 i u) x) (partial3 i u x) := by
  have hd := ((partial3_smooth hu i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he := base_partial 2 x
  simp only [partial3,coordH, ↓reduceIte,mul_zero] at he
  have hv := base_smooth.differentiable (by simp) x
  have hi := hd.inner ℝ hd
  unfold partial3 fluxB
  erw [fderiv_mul_const (hv.mul hi) (1 / 2 : ℝ), fderiv_fun_mul hv hi]
  simp only [add_apply,smul_apply,smul_eq_mul,he]
  erw [fderiv_inner_apply ℝ hd hd,real_inner_comm (partial3 i u x)]
  ring

lemma combined_derivatives (hu : ContDiffOn ℝ ∞ u PipeOpen) (hp : ContDiffOn ℝ ∞ p PipeOpen)
    (hx : x ∈ PipeOpen) (hd : div3R (partial3 2 u) x = 0) :
    inner ℝ (shear u x) (-lap3R u x + grad3R p x) +
        2 * inner ℝ (shearTensor x (partial3 2 u x)) (gradArray u x) -
        2 * (WfieldR (partial3 2 u) x * p x) =
      ∑ i, (partial3 i (fluxA u p i) x + partial3 2 (fluxB u i) x) := by
  have he (i) : partial3 i (fluxA u p i) x + partial3 2 (fluxB u i) x =
      -inner ℝ (shear u x) (partial3 i (partial3 i u) x) + inner ℝ (shear u x i) (grad3R p x i) +
        2 * inner ℝ (shearTensor x (partial3 2 u x) i) (gradArray u x i) +
        partial3 i (fun y => shear u y i) x * p x := by
    rw [fluxA_partial hu hp hx,fluxB_partial hu hx,shear_partial hu hx,
      inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    change _ = -inner ℝ (shear u x) (partial3 i (partial3 i u) x) +
      inner ℝ (shear u x i) (partial3 i p x) +
      2 * inner ℝ (coordH i x • partial3 2 u x) (partial3 i u x) +
      partial3 i (fun y => shear u y i) x * p x
    rw [Real.inner_apply]
    ring
  have hs := div_shear hu hx hd
  unfold div3R at hs
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hs,
    ← Finset.mul_sum, Finset.sum_neg_distrib,← inner_sum,
    ← lap_vector (hu.differentiableOn (by simp)) (fun i => (partial3_smooth hu i).differentiableOn (by simp)) hx,
    inner_add_right,inner_neg_right,PiLp.inner_apply (shear u x) (grad3R p x),
    PiLp.inner_apply (shearTensor x (partial3 2 u x)) (gradArray u x)]
  ring

/-- The two fluxes vanish on the wall because the profile V vanishes
there. This proof avoids assigning an exterior value to a derivative. -/
theorem shear_work_zero {Lz : ℝ} (hL : 0 < Lz)
    (hu : ContDiffOn ℝ ∞ u closedPipe) (hp : ContDiffOn ℝ ∞ p closedPipe)
    (hper : IsAxialPeriodic Lz u) (hper' : ∀ y ∈ PipeOpen, p (shiftZ Lz y) = p y)
    (hd : ∀ x ∈ PipeOpen, div3R (partial3 2 u) x = 0) :
    (∫ x, inner ℝ (shear u x) (-lap3R u x + grad3R p x) +
        2 * inner ℝ (shearTensor x (partial3 2 u x)) (gradArray u x) -
        2 * (WfieldR (partial3 2 u) x * p x) ∂pipeMeasure Lz) = 0 := by
  let b := fun i x => fderivWithin ℝ u closedPipe x (basis3 i)
  let a := fun x => poiseuilleV x • b 2 x
  let A := fun (i : Fin 3) x => a x i * p x - inner ℝ (a x) (b i x)
  let B := fun (i : Fin 3) x => poiseuilleV x * inner ℝ (b i x) (b i x) * (1/2 : ℝ)
  have hb (i) : ContDiffOn ℝ ∞ (b i) closedPipe :=
    (hu.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have ha : ContDiffOn ℝ ∞ a closedPipe := base_smooth.contDiffOn.smul (hb 2)
  have hA (i) : ContDiffOn ℝ ∞ (A i) closedPipe := by
    have he := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn ha
    exact (he.mul hp).sub (ha.inner ℝ (hb i))
  have hB (i) : ContDiffOn ℝ ∞ (B i) closedPipe :=
    (base_smooth.contDiffOn.mul ((hb i).inner ℝ (hb i))).mul contDiffOn_const
  have he (i x) (hx : x ∈ PipeOpen) : b i x = partial3 i u x := by
    unfold b
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
    rfl
  have hpe (i x) (hx : x ∈ PipeOpen) : b i (shiftZ Lz x) = b i x := by
    rw [he _ _ (show shiftZ Lz x ∈ PipeOpen from hx),he _ x hx,partial3_periodic hper i]
  have h₁ (i) := smooth_partial_integrable (Lz := Lz) (hA i) i
  have h₂ (i) := smooth_partial_integrable (Lz := Lz) (hB i) 2
  have hz₁ (i) : (∫ x, partial3 i (A i) x ∂pipeMeasure Lz) = 0 := by
    refine pipe_derivative_zero hL ?_ ?_ (hA i).continuousOn
      (((hA i).mono open_sub_closed).differentiableOn (by simp)) _ (h₁ i)
    · intro x hx
      simp [A,a,poiseuilleV,hx]
    · intro x hx
      simp only [A,a,hpe _ _ hx,hper' x hx]
      rfl
  have hz₂ (i) : (∫ x, partial3 2 (B i) x ∂pipeMeasure Lz) = 0 := by
    refine pipe_derivative_zero hL ?_ ?_ (hB i).continuousOn
      (((hB i).mono open_sub_closed).differentiableOn (by simp)) _ (h₂ i)
    · intro x hx
      simp [B,poiseuilleV,hx]
    · intro x hx
      simp only [B,hpe _ _ hx]
      rfl
  have hEq : ∀ᵐ x ∂pipeMeasure Lz, inner ℝ (shear u x) (-lap3R u x + grad3R p x) +
        2 * inner ℝ (shearTensor x (partial3 2 u x)) (gradArray u x) -
        2 * (WfieldR (partial3 2 u) x * p x) = ∑ i, (partial3 i (A i) x + partial3 2 (B i) x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x h
    have hx : x ∈ PipeOpen := h.1
    rw [combined_derivatives (hu.mono open_sub_closed) (hp.mono open_sub_closed) hx (hd x hx)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heA : A i =ᶠ[𝓝 x] fluxA u p i := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      simp only [A,a,he _ _ hy,fluxA,shear]
    have heB : B i =ᶠ[𝓝 x] fluxB u i := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      simp only [B,he _ _ hy,fluxB]
    unfold partial3
    rw [heA.fderiv_eq,heB.fderiv_eq]
  rw [integral_congr_ae hEq]
  erw [integral_finsetSum _ fun i _ => (h₁ i).add (h₂ i)]
  exact Finset.sum_eq_zero fun i _ => by erw [integral_add (h₁ i) (h₂ i),hz₁,hz₂,add_zero]

end PipePoiseuille
