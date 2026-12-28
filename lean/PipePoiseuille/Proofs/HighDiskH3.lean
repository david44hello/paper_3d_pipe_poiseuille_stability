-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskStokesLift
public import PipePoiseuille.Proofs.DiskDivCommute
public import PipePoiseuille.Proofs.DiskScaling
public import PipePoiseuille.Proofs.WallContinuity
public import PipePoiseuille.Proofs.AxialProjection

/-!
# Higher-order `H³(D)` elliptic and Stokes estimates on the unit disk

1. Closed-disk classical derivatives `diskD`, angular derivative `angDeriv2`,
   infinitesimal rotation `rotVec2`, and classical `H³(D)` norm identities.
2. Zero-BC weighted Hessian bound `disk_hess_le_lap_and_ang` on `D`,
   and its Fubini-integrated horizontal version `pipe_horiz_hess_le_lap_and_ang` on the pipe.
3. 2D scalar streak `H³(D)` bound `disk_scalar_H3_le_grad_lap`.
4. 2D stationary disk Stokes `H³(D)` bound `disk_stokes_H3_le`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Closed-Disk Derivatives, Angular Derivative, Rotation, and `H³(D)` Identities -/

/-- Classical directional derivative on `ClosedDisk`. -/
def diskD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 2) (f : Space2 → F) (x : Space2) : F :=
  fderivWithin ℝ f ClosedDisk x (basis2 i)

/-- Angular derivative `L = x₀ ∂₁ - x₁ ∂₀` on `ClosedDisk`. -/
def angDeriv2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Space2 → F) (x : Space2) : F :=
  x 0 • diskD 1 g x - x 1 • diskD 0 g x

/-- Infinitesimal rotation of a 2D vector field on `ClosedDisk`. -/
def rotVec2 (W : Space2 → Space2) (x : Space2) : Space2 :=
  angDeriv2 W x - mkSpace2 (-W x 1) (W x 0)

/-- Closed-disk extension of `lap2R g`. -/
def lap2RClosed (g : Space2 → ℝ) (x : Space2) : ℝ :=
  diskD 0 (diskD 0 g) x + diskD 1 (diskD 1 g) x

/-- Closed-disk extension of `grad2R p`. -/
def grad2RClosed (p : Space2 → ℝ) (x : Space2) : Space2 :=
  mkSpace2 (diskD 0 p x) (diskD 1 p x)

lemma normH2Disk_le_normH3Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space2 → F) : normH2Disk f ≤ normH3Disk f := by
  unfold normH3Disk
  exact (Real.sqrt_sq (show 0 ≤ normH2Disk f from Real.sqrt_nonneg _)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

lemma normL2Disk_le_normH1Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space2 → F) : normL2Disk f ≤ normH1Disk f := by
  unfold normH1Disk
  exact (Real.sqrt_sq ENNReal.toReal_nonneg).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

lemma normGradL2Disk_le_normH1Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space2 → F) : normGradL2Disk f ≤ normH1Disk f := by
  unfold normH1Disk
  exact (Real.sqrt_sq (show 0 ≤ normGradL2Disk f from Real.sqrt_nonneg _)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

lemma normHessL2Disk_le_normH2Disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space2 → F) : normHessL2Disk f ≤ normH2Disk f := by
  unfold normH2Disk
  exact (Real.sqrt_sq (show 0 ≤ normHessL2Disk f from Real.sqrt_nonneg _)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

private lemma disk_int_sq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space2 → F} (hf : ContinuousOn f ClosedDisk) :
    Integrable (fun x => ‖f x‖ ^ 2) diskMeasure :=
  continuous_disk_integrable (hf.norm.pow 2)

private lemma disk_int_sq_real {f : Space2 → ℝ} (hf : ContinuousOn f ClosedDisk) :
    Integrable (fun x => f x ^ 2) diskMeasure :=
  continuous_disk_integrable (hf.pow 2)

private lemma normL2Disk_sq_real {f : Space2 → ℝ} (hf : ContinuousOn f ClosedDisk) :
    normL2Disk f ^ 2 = ∫ x in Disk, f x ^ 2 := by
  rw [normL2Disk_sq_eq_integral (disk_memLp_two hf)]
  refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by simp [Real.norm_eq_abs]

private lemma normL2Disk_add_sq_le {u v : Space2 → ℝ}
    (hu : ContinuousOn u ClosedDisk) (hv : ContinuousOn v ClosedDisk) :
    normL2Disk (fun x => u x + v x) ^ 2 ≤ 2 * normL2Disk u ^ 2 + 2 * normL2Disk v ^ 2 := by
  have huv : ContinuousOn (fun x => u x + v x) ClosedDisk := hu.add hv
  rw [normL2Disk_sq_real huv, normL2Disk_sq_real hu, normL2Disk_sq_real hv]
  have i1 : Integrable (fun x => u x ^ 2) diskMeasure := disk_int_sq_real hu
  have i2 : Integrable (fun x => v x ^ 2) diskMeasure := disk_int_sq_real hv
  have hrhs : (∫ x, (2 * u x ^ 2 + 2 * v x ^ 2) ∂diskMeasure) =
      2 * (∫ x in Disk, u x ^ 2) + 2 * (∫ x in Disk, v x ^ 2) := by
    rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]; rfl
  rw [← hrhs]
  refine setIntegral_mono_on (disk_int_sq_real huv) ((i1.const_mul 2).add (i2.const_mul 2))
    disk_isOpen.measurableSet fun x _ => ?_
  nlinarith [sq_nonneg (u x - v x)]

private lemma normL2Disk_sub_sq_le {u v : Space2 → ℝ}
    (hu : ContinuousOn u ClosedDisk) (hv : ContinuousOn v ClosedDisk) :
    normL2Disk (fun x => u x - v x) ^ 2 ≤ 2 * normL2Disk u ^ 2 + 2 * normL2Disk v ^ 2 := by
  have he : (fun x => u x - v x) = fun x => u x + (-v x) := funext fun x => sub_eq_add_neg _ _
  have hneg_c : ContinuousOn (fun x => -v x) ClosedDisk := hv.neg
  have hneg : normL2Disk (fun x => -v x) = normL2Disk v := by
    unfold normL2Disk normLpDisk; change (eLpNorm (-v) 2 diskMeasure).toReal = _; rw [eLpNorm_neg]
  rw [he, ← hneg]
  exact normL2Disk_add_sq_le hu hneg_c

lemma diskD_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (i : Fin 2) :
    ContDiffOn ℝ ∞ (diskD i f) ClosedDisk :=
  (hf.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma diskD_eq_partial2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space2 → F} {x : Space2} (hx : x ∈ Disk) (i : Fin 2) :
    diskD i f x = partial2 i f x := by
  unfold diskD partial2
  exact congrArg (fun L : Space2 →L[ℝ] F => L (basis2 i))
    (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))

lemma diskD_congr_disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space2 → F} (h : ∀ y ∈ Disk, f y = g y) {x : Space2} (hx : x ∈ Disk) (i : Fin 2) :
    diskD i f x = diskD i g x := by
  rw [diskD_eq_partial2 hx, diskD_eq_partial2 hx]
  have hev : f =ᶠ[𝓝 x] g := by filter_upwards [disk_isOpen.mem_nhds hx] with y hy using h y hy
  unfold partial2
  rw [hev.fderiv_eq]

lemma diskD_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) {x : Space2} (hx : x ∈ Disk) (i j : Fin 2) :
    diskD i (diskD j f) x = diskD j (diskD i f) x := by
  have hopen := disk_isOpen.mem_nhds hx
  have hcd : ContDiffAt ℝ (∞ : WithTop ℕ∞) f x := (hf.mono disk_sub_closed).contDiffAt hopen
  have hcd2 : ContDiffAt ℝ (2 : ℕ) f x := hcd.of_le (by simp)
  have hsym := (hcd2.isSymmSndFDerivAt (by simp)).eq (basis2 i) (basis2 j)
  have h1 (a b : Fin 2) : diskD a (diskD b f) x = fderiv ℝ (fderiv ℝ f) x (basis2 a) (basis2 b) := by
    have hev : diskD b f =ᶠ[𝓝 x] partial2 b f := by
      filter_upwards [hopen] with y hy using diskD_eq_partial2 hy b
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hcd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).differentiableAt (by simp)
    have hclm := (ContinuousLinearMap.apply ℝ F (basis2 b)).hasFDerivAt.comp x hd.hasFDerivAt
    rw [diskD_eq_partial2 hx a]
    unfold partial2
    rw [hev.fderiv_eq]
    exact congrArg (fun L : Space2 →L[ℝ] F => L (basis2 a)) hclm.fderiv
  rw [h1 i j, h1 j i]
  exact hsym

lemma diskD_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (hg : ContDiffOn ℝ ∞ g ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) (i : Fin 2) :
    diskD i (fun y => f y + g y) x = diskD i f x + diskD i g x := by
  have hopen := disk_isOpen.mem_nhds hx
  have hdf := ((hf.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
  have hdg := ((hg.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
  rw [diskD_eq_partial2 hx, diskD_eq_partial2 hx, diskD_eq_partial2 hx]
  unfold partial2
  rw [fderiv_fun_add hdf hdg]
  rfl

lemma diskD_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (hg : ContDiffOn ℝ ∞ g ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) (i : Fin 2) :
    diskD i (fun y => f y - g y) x = diskD i f x - diskD i g x := by
  have hopen := disk_isOpen.mem_nhds hx
  have hdf := ((hf.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
  have hdg := ((hg.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
  rw [diskD_eq_partial2 hx, diskD_eq_partial2 hx, diskD_eq_partial2 hx]
  unfold partial2
  rw [fderiv_fun_sub hdf hdg]
  rfl

lemma diskD_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space2 → F} {x : Space2} (hx : x ∈ Disk) (i : Fin 2) :
    diskD i (fun y => -f y) x = -diskD i f x := by
  rw [diskD_eq_partial2 hx, diskD_eq_partial2 hx]
  unfold partial2
  rw [fderiv_fun_neg]
  rfl

lemma diskD_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space2 → F} (c : ℝ) {x : Space2} (hx : x ∈ Disk) (i : Fin 2) :
    diskD i (fun y => c • f y) x = c • diskD i f x := by
  rw [diskD_eq_partial2 hx, diskD_eq_partial2 hx]
  unfold partial2
  change fderiv ℝ (c • f) x (basis2 i) = _
  rw [fderiv_const_smul_field]
  rfl

lemma diskD_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : Space2 → ℝ} {f : Space2 → F}
    (hc : ContDiffOn ℝ ∞ c ClosedDisk) (hf : ContDiffOn ℝ ∞ f ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) (i : Fin 2) :
    diskD i (fun y => c y • f y) x = diskD i c x • f x + c x • diskD i f x := by
  have hopen := disk_isOpen.mem_nhds hx
  have hdc := ((hc.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
  have hdf := ((hf.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
  rw [diskD_eq_partial2 hx, diskD_eq_partial2 hx, diskD_eq_partial2 hx]
  unfold partial2
  have hfd := hdc.hasFDerivAt.smul hdf.hasFDerivAt
  change fderiv ℝ (c • f) x (basis2 i) = _
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  abel

lemma diskD_mul {f g : Space2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f ClosedDisk) (hg : ContDiffOn ℝ ∞ g ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) (i : Fin 2) :
    diskD i (fun y => f y * g y) x = diskD i f x * g x + f x * diskD i g x := by
  simpa [smul_eq_mul] using diskD_smul hf hg hx i

lemma diskD_coord {x : Space2} (hx : x ∈ Disk) (i j : Fin 2) :
    diskD i (fun y : Space2 => y j) x = if i = j then 1 else 0 := by
  rw [diskD_eq_partial2 hx]
  unfold partial2
  change fderiv ℝ (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ) x (basis2 i) = _
  rw [ContinuousLinearMap.fderiv]
  fin_cases i <;> fin_cases j <;> simp [basis2]

lemma diskD_comp_vec {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) (i c : Fin 2) :
    diskD i W x c = diskD i (fun y => W y c) x := by
  have hopen := disk_isOpen.mem_nhds hx
  have hd := ((hW.mono disk_sub_closed).contDiffAt hopen).differentiableAt (by simp)
  rw [diskD_eq_partial2 hx, diskD_eq_partial2 hx]
  unfold partial2
  have hfd := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) c : Space2 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hfd.symm

lemma lap2RClosed_contDiffOn {g : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    ContDiffOn ℝ ∞ (lap2RClosed g) ClosedDisk :=
  (diskD_contDiffOn (diskD_contDiffOn hg 0) 0).add (diskD_contDiffOn (diskD_contDiffOn hg 1) 1)

lemma lap2RClosed_eq {g : Space2 → ℝ} {x : Space2} (hx : x ∈ Disk) :
    lap2RClosed g x = lap2R g x := by
  have hopen := disk_isOpen.mem_nhds hx
  have h1 (i : Fin 2) : diskD i (diskD i g) x = partial2 i (partial2 i g) x := by
    have hev : diskD i g =ᶠ[𝓝 x] partial2 i g := by
      filter_upwards [hopen] with y hy using diskD_eq_partial2 hy i
    rw [diskD_eq_partial2 hx i]
    exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i)) hev.fderiv_eq
  unfold lap2RClosed lap2R
  rw [Fin.sum_univ_two, h1 0, h1 1]

lemma grad2RClosed_contDiffOn {p : Space2 → ℝ} (hp : ContDiffOn ℝ ∞ p ClosedDisk) :
    ContDiffOn ℝ ∞ (grad2RClosed p) ClosedDisk :=
  grad2R_contDiff hp

lemma grad2RClosed_eq {p : Space2 → ℝ} {x : Space2} (hx : x ∈ Disk) :
    grad2RClosed p x = grad2R p x := by
  ext c; fin_cases c <;>
    simp [grad2RClosed, grad2R, mkSpace2, diskD_eq_partial2 hx]

lemma angDeriv2_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Space2 → F} (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    ContDiffOn ℝ ∞ (angDeriv2 g) ClosedDisk := by
  unfold angDeriv2
  exact (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn).smul
    (diskD_contDiffOn hg 1)).sub
    (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn).smul
      (diskD_contDiffOn hg 0))

lemma angDeriv2_wall_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Space2 → F} (hg : ContDiffOn ℝ ∞ g ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → g x = 0) :
    ∀ x : Space2, radSq2 x = 1 → angDeriv2 g x = 0 := by
  intro x hx
  let c : ℝ → Space2 := fun t =>
    mkSpace2 (x 0 * Real.cos t - x 1 * Real.sin t) (x 1 * Real.cos t + x 0 * Real.sin t)
  have hc_rad (t : ℝ) : radSq2 (c t) = 1 := by
    change (x 0 * Real.cos t - x 1 * Real.sin t) ^ 2 + (x 1 * Real.cos t + x 0 * Real.sin t) ^ 2 = 1
    have hsc := Real.sin_sq_add_cos_sq t
    change x 0 ^ 2 + x 1 ^ 2 = 1 at hx
    linear_combination (Real.cos t ^ 2 + Real.sin t ^ 2) * hx + hsc
  have hc_maps : MapsTo c univ ClosedDisk := fun t _ => (hc_rad t).le
  have hc0 : c 0 = x := by
    ext i; fin_cases i <;> simp [c, mkSpace2]
  have hc_der : HasDerivAt c ((-x 1) • basis2 0 + x 0 • basis2 1) 0 := by
    have he : c = fun t =>
        (x 0 * Real.cos t - x 1 * Real.sin t) • basis2 0 +
        (x 1 * Real.cos t + x 0 * Real.sin t) • basis2 1 := by
      funext t; ext i; fin_cases i <;> simp [c, mkSpace2, basis2]
    rw [he]
    have h0 : HasDerivAt (fun t => x 0 * Real.cos t - x 1 * Real.sin t) (-x 1) 0 := by
      have := ((Real.hasDerivAt_cos 0).const_mul (x 0)).sub ((Real.hasDerivAt_sin 0).const_mul (x 1))
      refine this.congr_deriv ?_; simp
    have h1 : HasDerivAt (fun t => x 1 * Real.cos t + x 0 * Real.sin t) (x 0) 0 := by
      have := ((Real.hasDerivAt_cos 0).const_mul (x 1)).add ((Real.hasDerivAt_sin 0).const_mul (x 0))
      refine this.congr_deriv ?_; simp
    exact (h0.smul_const (basis2 0)).add (h1.smul_const (basis2 1))
  have hfd : HasFDerivWithinAt g (fderivWithin ℝ g ClosedDisk (c 0)) ClosedDisk (c 0) :=
    (hg.differentiableOn (by simp) (c 0) (hc_rad 0).le).hasFDerivWithinAt
  have hcomp := hfd.comp_hasDerivWithinAt 0
    (hc_der.hasDerivWithinAt (s := univ)) (fun t _ => hc_maps (mem_univ t))
  rw [hasDerivWithinAt_univ, hc0] at hcomp
  have hzero : HasDerivAt (fun t => g (c t)) 0 0 := by
    have he : (fun t => g (c t)) = fun _ => (0 : F) := funext fun t => hw (c t) (hc_rad t)
    rw [he]; exact hasDerivAt_const 0 (0 : F)
  have heq := hcomp.unique hzero
  simp only [map_add, map_smul] at heq
  unfold angDeriv2 diskD
  rw [sub_eq_add_neg, ← neg_smul, add_comm]
  exact heq

lemma diskD_angDeriv2_0 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Space2 → F} (hg : ContDiffOn ℝ ∞ g ClosedDisk) {x : Space2} (hx : x ∈ Disk) :
    diskD 0 (angDeriv2 g) x = diskD 1 g x + angDeriv2 (diskD 0 g) x := by
  have hx0 : ContDiffOn ℝ ∞ (fun y : Space2 => y 0) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hx1 : ContDiffOn ℝ ∞ (fun y : Space2 => y 1) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hs0 : ContDiffOn ℝ ∞ (fun y => y 0 • diskD 1 g y) ClosedDisk := hx0.smul (diskD_contDiffOn hg 1)
  have hs1 : ContDiffOn ℝ ∞ (fun y => y 1 • diskD 0 g y) ClosedDisk := hx1.smul (diskD_contDiffOn hg 0)
  unfold angDeriv2
  rw [diskD_sub hs0 hs1 hx 0,
    diskD_smul hx0 (diskD_contDiffOn hg 1) hx 0,
    diskD_smul hx1 (diskD_contDiffOn hg 0) hx 0,
    diskD_coord hx 0 0, diskD_coord hx 0 1,
    diskD_comm hg hx 0 1]
  simp only [↓reduceIte, zero_ne_one, one_smul, zero_smul, zero_add]
  abel

lemma diskD_angDeriv2_1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Space2 → F} (hg : ContDiffOn ℝ ∞ g ClosedDisk) {x : Space2} (hx : x ∈ Disk) :
    diskD 1 (angDeriv2 g) x = -diskD 0 g x + angDeriv2 (diskD 1 g) x := by
  have hx0 : ContDiffOn ℝ ∞ (fun y : Space2 => y 0) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hx1 : ContDiffOn ℝ ∞ (fun y : Space2 => y 1) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hs0 : ContDiffOn ℝ ∞ (fun y => y 0 • diskD 1 g y) ClosedDisk := hx0.smul (diskD_contDiffOn hg 1)
  have hs1 : ContDiffOn ℝ ∞ (fun y => y 1 • diskD 0 g y) ClosedDisk := hx1.smul (diskD_contDiffOn hg 0)
  unfold angDeriv2
  rw [diskD_sub hs0 hs1 hx 1,
    diskD_smul hx0 (diskD_contDiffOn hg 1) hx 1,
    diskD_smul hx1 (diskD_contDiffOn hg 0) hx 1,
    diskD_coord hx 1 0, diskD_coord hx 1 1,
    diskD_comm hg hx 1 0]
  simp only [↓reduceIte, one_ne_zero, one_smul, zero_smul, zero_add]
  abel

lemma angDeriv2_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (hg : ContDiffOn ℝ ∞ g ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) :
    angDeriv2 (fun y => f y + g y) x = angDeriv2 f x + angDeriv2 g x := by
  unfold angDeriv2
  rw [diskD_add hf hg hx 1, diskD_add hf hg hx 0, smul_add, smul_add]
  abel

lemma angDeriv2_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (hg : ContDiffOn ℝ ∞ g ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) :
    angDeriv2 (fun y => f y - g y) x = angDeriv2 f x - angDeriv2 g x := by
  unfold angDeriv2
  rw [diskD_sub hf hg hx 1, diskD_sub hf hg hx 0, smul_sub, smul_sub]
  abel

lemma angDeriv2_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space2 → F} (c : ℝ) {x : Space2} (hx : x ∈ Disk) :
    angDeriv2 (fun y => c • f y) x = c • angDeriv2 f x := by
  unfold angDeriv2
  rw [diskD_const_smul c hx 1, diskD_const_smul c hx 0, smul_sub, smul_comm c (x 0), smul_comm c (x 1)]

lemma angDeriv2_congr_disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space2 → F} (h : ∀ y ∈ Disk, f y = g y) {x : Space2} (hx : x ∈ Disk) :
    angDeriv2 f x = angDeriv2 g x := by
  unfold angDeriv2
  rw [diskD_congr_disk h hx 1, diskD_congr_disk h hx 0]

lemma lap2R_angDeriv2 {g : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) :
    lap2R (angDeriv2 g) x = angDeriv2 (lap2RClosed g) x := by
  have hd0 := diskD_contDiffOn hg 0
  have hd1 := diskD_contDiffOn hg 1
  have h00 : diskD 0 (diskD 0 (angDeriv2 g)) x =
      diskD 0 (diskD 1 g) x + diskD 1 (diskD 0 g) x + angDeriv2 (diskD 0 (diskD 0 g)) x := by
    rw [diskD_congr_disk (fun y hy => diskD_angDeriv2_0 hg hy) hx 0,
      diskD_add hd1 (angDeriv2_contDiffOn hd0) hx 0,
      diskD_angDeriv2_0 hd0 hx]
    ring
  have h11 : diskD 1 (diskD 1 (angDeriv2 g)) x =
      -diskD 1 (diskD 0 g) x - diskD 0 (diskD 1 g) x + angDeriv2 (diskD 1 (diskD 1 g)) x := by
    rw [diskD_congr_disk (fun y hy => diskD_angDeriv2_1 hg hy) hx 1,
      diskD_add hd0.neg (angDeriv2_contDiffOn hd1) hx 1,
      diskD_neg hx 1,
      diskD_angDeriv2_1 hd1 hx]
    ring
  rw [← lap2RClosed_eq hx]
  change diskD 0 (diskD 0 (angDeriv2 g)) x + diskD 1 (diskD 1 (angDeriv2 g)) x =
    angDeriv2 (fun y => diskD 0 (diskD 0 g) y + diskD 1 (diskD 1 g) y) x
  rw [h00, h11, angDeriv2_add (diskD_contDiffOn hd0 0) (diskD_contDiffOn hd1 1) hx]
  ring

lemma angDeriv2_comp_vec {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) (c : Fin 2) :
    angDeriv2 W x c = angDeriv2 (fun y => W y c) x := by
  unfold angDeriv2
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diskD_comp_vec hW hx]

lemma rotVec2_contDiffOn {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk) :
    ContDiffOn ℝ ∞ (rotVec2 W) ClosedDisk := by
  have hJ : ContDiffOn ℝ ∞ (fun x => mkSpace2 (-W x 1) (W x 0)) ClosedDisk := by
    have he : (fun x => mkSpace2 (-W x 1) (W x 0)) =
        fun x => (-W x 1) • basis2 0 + (W x 0) • basis2 1 := by
      funext x; ext c; fin_cases c <;> simp [mkSpace2, basis2]
    rw [he]
    exact ((((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW).neg).smul
      contDiffOn_const).add
      (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW).smul
        contDiffOn_const)
  exact (angDeriv2_contDiffOn hW).sub hJ

lemma rotVec2_wall_zero {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → W x = 0) :
    ∀ x : Space2, radSq2 x = 1 → rotVec2 W x = 0 := by
  intro x hx
  unfold rotVec2
  rw [angDeriv2_wall_zero hW hw x hx, hw x hx]
  ext c; fin_cases c <;> simp [mkSpace2]

lemma rotVec2_comp0 {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) :
    rotVec2 W x 0 = angDeriv2 (fun y => W y 0) x + W x 1 := by
  unfold rotVec2
  simp [mkSpace2, angDeriv2_comp_vec hW hx 0]

lemma rotVec2_comp1 {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) :
    rotVec2 W x 1 = angDeriv2 (fun y => W y 1) x - W x 0 := by
  unfold rotVec2
  simp [mkSpace2, angDeriv2_comp_vec hW hx 1]

lemma rotVec2_div_zero {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk)
    (hdiv : ∀ x ∈ Disk, div2R W x = 0) :
    ∀ x ∈ Disk, div2R (rotVec2 W) x = 0 := by
  intro x hx
  have hW0 : ContDiffOn ℝ ∞ (fun y => W y 0) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  have hW1 : ContDiffOn ℝ ∞ (fun y => W y 1) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  have h0 : diskD 0 (fun y => rotVec2 W y 0) x =
      diskD 1 (fun y => W y 0) x + angDeriv2 (diskD 0 (fun y => W y 0)) x + diskD 0 (fun y => W y 1) x := by
    rw [diskD_congr_disk (fun y hy => rotVec2_comp0 hW hy) hx 0,
      diskD_add (angDeriv2_contDiffOn hW0) hW1 hx 0,
      diskD_angDeriv2_0 hW0 hx]
  have h1 : diskD 1 (fun y => rotVec2 W y 1) x =
      -diskD 0 (fun y => W y 1) x + angDeriv2 (diskD 1 (fun y => W y 1)) x - diskD 1 (fun y => W y 0) x := by
    rw [diskD_congr_disk (fun y hy => rotVec2_comp1 hW hy) hx 1,
      diskD_sub (angDeriv2_contDiffOn hW1) hW0 hx 1,
      diskD_angDeriv2_1 hW1 hx]
  have hdiv0 : ∀ y ∈ Disk, diskD 0 (fun z => W z 0) y + diskD 1 (fun z => W z 1) y = 0 := by
    intro y hy
    have := hdiv y hy
    unfold div2R at this
    rw [Fin.sum_univ_two] at this
    rw [diskD_eq_partial2 hy 0, diskD_eq_partial2 hy 1]
    exact this
  have hang0 : angDeriv2 (fun y => diskD 0 (fun z => W z 0) y + diskD 1 (fun z => W z 1) y) x = 0 := by
    rw [angDeriv2_congr_disk hdiv0 hx]
    unfold angDeriv2 diskD
    simp
  rw [angDeriv2_add (diskD_contDiffOn hW0 0) (diskD_contDiffOn hW1 1) hx] at hang0
  unfold div2R
  rw [Fin.sum_univ_two, ← diskD_eq_partial2 hx 0, ← diskD_eq_partial2 hx 1, h0, h1]
  linarith

lemma rotVec2_grad2RClosed {p : Space2 → ℝ} (hp : ContDiffOn ℝ ∞ p ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) :
    grad2RClosed (angDeriv2 p) x = rotVec2 (grad2RClosed p) x := by
  have hg : ContDiffOn ℝ ∞ (grad2RClosed p) ClosedDisk := grad2RClosed_contDiffOn hp
  ext c; fin_cases c
  · change grad2RClosed (angDeriv2 p) x 0 = rotVec2 (grad2RClosed p) x 0
    rw [rotVec2_comp0 hg hx]
    change diskD 0 (angDeriv2 p) x = angDeriv2 (diskD 0 p) x + diskD 1 p x
    rw [diskD_angDeriv2_0 hp hx]; ring
  · change grad2RClosed (angDeriv2 p) x 1 = rotVec2 (grad2RClosed p) x 1
    rw [rotVec2_comp1 hg hx]
    change diskD 1 (angDeriv2 p) x = angDeriv2 (diskD 1 p) x - diskD 0 p x
    rw [diskD_angDeriv2_1 hp hx]; ring

lemma rotVec2_negLap2RVecClosed {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) :
    negLap2RVecClosed (rotVec2 W) x = rotVec2 (negLap2RVecClosed W) x := by
  have hW0 : ContDiffOn ℝ ∞ (fun y => W y 0) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  have hW1 : ContDiffOn ℝ ∞ (fun y => W y 1) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  have hNL := negLap2RVecClosed_smooth hW
  have hNL0 : ∀ y ∈ Disk, negLap2RVecClosed W y 0 = -lap2RClosed (fun z => W z 0) y := fun y hy => by
    rw [negLap2RVecClosed_eq hW hy, lap2RClosed_eq hy]; rfl
  have hNL1 : ∀ y ∈ Disk, negLap2RVecClosed W y 1 = -lap2RClosed (fun z => W z 1) y := fun y hy => by
    rw [negLap2RVecClosed_eq hW hy, lap2RClosed_eq hy]; rfl
  ext c; fin_cases c
  · change negLap2RVecClosed (rotVec2 W) x 0 = rotVec2 (negLap2RVecClosed W) x 0
    rw [negLap2RVecClosed_eq (rotVec2_contDiffOn hW) hx, rotVec2_comp0 hNL hx]
    change -(lap2R (fun y => rotVec2 W y 0) x) =
      angDeriv2 (fun y => negLap2RVecClosed W y 0) x + negLap2RVecClosed W x 1
    rw [← lap2RClosed_eq hx,
      show lap2RClosed (fun y => rotVec2 W y 0) x =
        lap2RClosed (fun y => angDeriv2 (fun z => W z 0) y + W y 1) x by
          unfold lap2RClosed
          have h0 : ∀ y ∈ Disk, diskD 0 (fun z => rotVec2 W z 0) y =
              diskD 0 (fun z => angDeriv2 (fun w => W w 0) z + W z 1) y :=
            fun y hy => diskD_congr_disk (fun z hz => rotVec2_comp0 hW hz) hy 0
          have h1 : ∀ y ∈ Disk, diskD 1 (fun z => rotVec2 W z 0) y =
              diskD 1 (fun z => angDeriv2 (fun w => W w 0) z + W z 1) y :=
            fun y hy => diskD_congr_disk (fun z hz => rotVec2_comp0 hW hz) hy 1
          rw [diskD_congr_disk h0 hx 0, diskD_congr_disk h1 hx 1],
      show lap2RClosed (fun y => angDeriv2 (fun z => W z 0) y + W y 1) x =
        lap2R (angDeriv2 (fun z => W z 0)) x + lap2RClosed (fun z => W z 1) x by
          unfold lap2RClosed
          rw [diskD_congr_disk (fun y hy => diskD_add (angDeriv2_contDiffOn hW0) hW1 hy 0) hx 0,
            diskD_congr_disk (fun y hy => diskD_add (angDeriv2_contDiffOn hW0) hW1 hy 1) hx 1,
            diskD_add (diskD_contDiffOn (angDeriv2_contDiffOn hW0) 0) (diskD_contDiffOn hW1 0) hx 0,
            diskD_add (diskD_contDiffOn (angDeriv2_contDiffOn hW0) 1) (diskD_contDiffOn hW1 1) hx 1,
            ← lap2RClosed_eq hx, lap2RClosed]; ring,
      lap2R_angDeriv2 hW0 hx,
      angDeriv2_congr_disk hNL0 hx,
      show angDeriv2 (fun y => -lap2RClosed (fun z => W z 0) y) x =
        -angDeriv2 (lap2RClosed (fun z => W z 0)) x by
          have := angDeriv2_const_smul (f := lap2RClosed (fun z => W z 0)) (-1 : ℝ) hx
          simpa using this,
      hNL1 x hx]
    ring
  · change negLap2RVecClosed (rotVec2 W) x 1 = rotVec2 (negLap2RVecClosed W) x 1
    rw [negLap2RVecClosed_eq (rotVec2_contDiffOn hW) hx, rotVec2_comp1 hNL hx]
    change -(lap2R (fun y => rotVec2 W y 1) x) =
      angDeriv2 (fun y => negLap2RVecClosed W y 1) x - negLap2RVecClosed W x 0
    rw [← lap2RClosed_eq hx,
      show lap2RClosed (fun y => rotVec2 W y 1) x =
        lap2RClosed (fun y => angDeriv2 (fun z => W z 1) y - W y 0) x by
          unfold lap2RClosed
          have h0 : ∀ y ∈ Disk, diskD 0 (fun z => rotVec2 W z 1) y =
              diskD 0 (fun z => angDeriv2 (fun w => W w 1) z - W z 0) y :=
            fun y hy => diskD_congr_disk (fun z hz => rotVec2_comp1 hW hz) hy 0
          have h1 : ∀ y ∈ Disk, diskD 1 (fun z => rotVec2 W z 1) y =
              diskD 1 (fun z => angDeriv2 (fun w => W w 1) z - W z 0) y :=
            fun y hy => diskD_congr_disk (fun z hz => rotVec2_comp1 hW hz) hy 1
          rw [diskD_congr_disk h0 hx 0, diskD_congr_disk h1 hx 1],
      show lap2RClosed (fun y => angDeriv2 (fun z => W z 1) y - W y 0) x =
        lap2R (angDeriv2 (fun z => W z 1)) x - lap2RClosed (fun z => W z 0) x by
          unfold lap2RClosed
          rw [diskD_congr_disk (fun y hy => diskD_sub (angDeriv2_contDiffOn hW1) hW0 hy 0) hx 0,
            diskD_congr_disk (fun y hy => diskD_sub (angDeriv2_contDiffOn hW1) hW0 hy 1) hx 1,
            diskD_sub (diskD_contDiffOn (angDeriv2_contDiffOn hW1) 0) (diskD_contDiffOn hW0 0) hx 0,
            diskD_sub (diskD_contDiffOn (angDeriv2_contDiffOn hW1) 1) (diskD_contDiffOn hW0 1) hx 1,
            ← lap2RClosed_eq hx, lap2RClosed]; ring,
      lap2R_angDeriv2 hW1 hx,
      angDeriv2_congr_disk hNL1 hx,
      show angDeriv2 (fun y => -lap2RClosed (fun z => W z 1) y) x =
        -angDeriv2 (lap2RClosed (fun z => W z 1)) x by
          have := angDeriv2_const_smul (f := lap2RClosed (fun z => W z 1)) (-1 : ℝ) hx
          simpa using this,
      hNL0 x hx]
    ring

/-! ### Weak derivative congruence and classical `H¹ / H² / H³` norm formulas -/

section WeakNorms
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]

lemma weakDerivDisk_congr_ae {f g : Space2 → F} (h : f =ᵐ[diskMeasure] g) (i : Fin 2) :
    weakDerivDisk i f =ᵐ[diskMeasure] weakDerivDisk i g := by
  have hiff (u : Space2 → F) : HasWeakDerivDisk i f u ↔ HasWeakDerivDisk i g u := by
    constructor
    · rintro ⟨hf, hu, hint⟩
      refine ⟨hf.ae_eq h, hu, fun φ hφ => ?_⟩
      have heq : (∫ x in Disk, partial2 i φ x • g x) = ∫ x in Disk, partial2 i φ x • f x :=
        integral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])
      rw [heq]; exact hint φ hφ
    · rintro ⟨hg, hu, hint⟩
      refine ⟨hg.ae_eq h.symm, hu, fun φ hφ => ?_⟩
      have heq : (∫ x in Disk, partial2 i φ x • f x) = ∫ x in Disk, partial2 i φ x • g x :=
        integral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])
      rw [heq]; exact hint φ hφ
  by_cases hex : ∃ u, HasWeakDerivDisk i f u
  · have hex' : ∃ u, HasWeakDerivDisk i g u := hex.imp fun u hu => (hiff u).mp hu
    have hf_spec : HasWeakDerivDisk i f (weakDerivDisk i f) := by
      rw [weakDerivDisk, dite_eq_left hex]; exact hex.choose_spec
    have hg_spec : HasWeakDerivDisk i g (weakDerivDisk i g) := by
      rw [weakDerivDisk, dite_eq_left hex']; exact hex'.choose_spec
    exact disk_weak_unique hf_spec ((hiff _).mpr hg_spec)
  · have hex' : ¬ ∃ u, HasWeakDerivDisk i g u := fun ⟨u, hu⟩ => hex ⟨u, (hiff u).mpr hu⟩
    rw [weakDerivDisk, dite_eq_right hex, weakDerivDisk, dite_eq_right hex']

lemma normGradL2Disk_congr_ae {f g : Space2 → F} (h : f =ᵐ[diskMeasure] g) :
    normGradL2Disk f = normGradL2Disk g := by
  unfold normGradL2Disk
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normL2Disk_congr_ae (weakDerivDisk_congr_ae h i)]

lemma normHessL2Disk_congr_ae {f g : Space2 → F} (h : f =ᵐ[diskMeasure] g) :
    normHessL2Disk f = normHessL2Disk g := by
  unfold normHessL2Disk
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [normL2Disk_congr_ae (weakDerivDisk_congr_ae (weakDerivDisk_congr_ae h j) i)]

lemma weakDerivDisk_eq_diskD_ae {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (i : Fin 2) :
    weakDerivDisk i f =ᵐ[diskMeasure] diskD i f := by
  filter_upwards [disk_weakDeriv_eq_ae hf i, ae_restrict_mem disk_isOpen.measurableSet] with x h1 hx
  rw [h1, diskD_eq_partial2 hx i]

lemma weakDerivDisk2_eq_diskD_ae {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (i j : Fin 2) :
    weakDerivDisk i (weakDerivDisk j f) =ᵐ[diskMeasure] diskD i (diskD j f) :=
  (weakDerivDisk_congr_ae (weakDerivDisk_eq_diskD_ae hf j) i).trans
    (weakDerivDisk_eq_diskD_ae (diskD_contDiffOn hf j) i)

lemma weakDerivDisk3_eq_diskD_ae {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (i j k : Fin 2) :
    weakDerivDisk i (weakDerivDisk j (weakDerivDisk k f)) =ᵐ[diskMeasure] diskD i (diskD j (diskD k f)) :=
  (weakDerivDisk_congr_ae (weakDerivDisk2_eq_diskD_ae hf j k) i).trans
    (weakDerivDisk_eq_diskD_ae (diskD_contDiffOn (diskD_contDiffOn hf k) j) i)

lemma normGradL2Disk_sq_eq_diskD {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normGradL2Disk f ^ 2 = ∑ i : Fin 2, normL2Disk (diskD i f) ^ 2 := by
  unfold normGradL2Disk
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normL2Disk_congr_ae (weakDerivDisk_eq_diskD_ae hf i)]

lemma normHessL2Disk_sq_eq_diskD {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normHessL2Disk f ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, normL2Disk (diskD i (diskD j f)) ^ 2 := by
  unfold normHessL2Disk
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [normL2Disk_congr_ae (weakDerivDisk2_eq_diskD_ae hf i j)]

lemma normHessL2Disk_sq_eq_grad_diskD {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normHessL2Disk f ^ 2 = ∑ j : Fin 2, normGradL2Disk (diskD j f) ^ 2 := by
  rw [normHessL2Disk_sq_eq_diskD hf, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => (normGradL2Disk_sq_eq_diskD (diskD_contDiffOn hf j)).symm

lemma normD3L2Disk_sq_eq_diskD {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normD3L2Disk f ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, normL2Disk (diskD i (diskD j (diskD k f))) ^ 2 := by
  unfold normD3L2Disk
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [normL2Disk_congr_ae (weakDerivDisk3_eq_diskD_ae hf i j k)]

lemma normD3L2Disk_sq_eq_hess {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normD3L2Disk f ^ 2 = ∑ k : Fin 2, normHessL2Disk (diskD k f) ^ 2 := by
  rw [normD3L2Disk_sq_eq_diskD hf]
  have hswap : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, normL2Disk (diskD i (diskD j (diskD k f))) ^ 2) =
      ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, normL2Disk (diskD i (diskD j (diskD k f))) ^ 2 := by
    simp only [Fin.sum_univ_two]; ring
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => (normHessL2Disk_sq_eq_diskD (diskD_contDiffOn hf k)).symm

theorem normD3L2Disk_sq_eq_classical {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    normD3L2Disk f ^ 2 =
      ∫ x in Disk, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖diskD i (diskD j (diskD k f)) x‖ ^ 2 := by
  rw [normD3L2Disk_sq_eq_diskD hf]
  have hi (i j k : Fin 2) : Integrable (fun x => ‖diskD i (diskD j (diskD k f)) x‖ ^ 2) diskMeasure :=
    disk_int_sq (diskD_contDiffOn (diskD_contDiffOn (diskD_contDiffOn hf k) j) i).continuousOn
  have hterm (i j k : Fin 2) : normL2Disk (diskD i (diskD j (diskD k f))) ^ 2 =
      ∫ x in Disk, ‖diskD i (diskD j (diskD k f)) x‖ ^ 2 :=
    normL2Disk_sq_eq_integral (disk_memLp_two
      (diskD_contDiffOn (diskD_contDiffOn (diskD_contDiffOn hf k) j) i).continuousOn)
  simp_rw [hterm]
  change (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∫ x, ‖diskD i (diskD j (diskD k f)) x‖ ^ 2 ∂diskMeasure) =
    ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖diskD i (diskD j (diskD k f)) x‖ ^ 2 ∂diskMeasure
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi i j k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi i j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hi i j k]

end WeakNorms

lemma normL2Disk_vec_split {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk) :
    normL2Disk W ^ 2 = normL2Disk (fun x => W x 0) ^ 2 + normL2Disk (fun x => W x 1) ^ 2 := by
  have h0 : ContinuousOn (fun x => W x 0) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hW.continuousOn
  have h1 : ContinuousOn (fun x => W x 1) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hW.continuousOn
  rw [normL2Disk_sq_eq_integral (disk_memLp_two hW.continuousOn),
    normL2Disk_sq_eq_integral (disk_memLp_two h0),
    normL2Disk_sq_eq_integral (disk_memLp_two h1)]
  have hrhs : (∫ x, (‖W x 0‖ ^ 2 + ‖W x 1‖ ^ 2) ∂diskMeasure) =
      (∫ x in Disk, ‖W x 0‖ ^ 2) + (∫ x in Disk, ‖W x 1‖ ^ 2) :=
    integral_add (disk_int_sq h0) (disk_int_sq h1)
  rw [← hrhs]
  refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma normHessL2Disk_vec_split {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk) :
    normHessL2Disk W ^ 2 =
      normHessL2Disk (fun x => W x 0) ^ 2 + normHessL2Disk (fun x => W x 1) ^ 2 := by
  have hWc (c : Fin 2) : ContDiffOn ℝ ∞ (fun x => W x c) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  rw [normHessL2Disk_sq_eq_grad_diskD hW, normHessL2Disk_sq_eq_grad_diskD (hWc 0),
    normHessL2Disk_sq_eq_grad_diskD (hWc 1)]
  have hstep (j : Fin 2) : normGradL2Disk (diskD j W) ^ 2 =
      normGradL2Disk (diskD j (fun x => W x 0)) ^ 2 + normGradL2Disk (diskD j (fun x => W x 1)) ^ 2 := by
    rw [disk_grad_split (diskD_contDiffOn hW j)]
    have hc (c : Fin 2) : (fun x => diskD j W x c) =ᵐ[diskMeasure] diskD j (fun x => W x c) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using diskD_comp_vec hW hx j c
    rw [normGradL2Disk_congr_ae (hc 0), normGradL2Disk_congr_ae (hc 1)]
  simp only [Fin.sum_univ_two, hstep]; ring

lemma normD3L2Disk_vec_split {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk) :
    normD3L2Disk W ^ 2 =
      normD3L2Disk (fun x => W x 0) ^ 2 + normD3L2Disk (fun x => W x 1) ^ 2 := by
  have hWc (c : Fin 2) : ContDiffOn ℝ ∞ (fun x => W x c) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  rw [normD3L2Disk_sq_eq_hess hW, normD3L2Disk_sq_eq_hess (hWc 0), normD3L2Disk_sq_eq_hess (hWc 1)]
  have hstep (k : Fin 2) : normHessL2Disk (diskD k W) ^ 2 =
      normHessL2Disk (diskD k (fun x => W x 0)) ^ 2 + normHessL2Disk (diskD k (fun x => W x 1)) ^ 2 := by
    rw [normHessL2Disk_vec_split (diskD_contDiffOn hW k)]
    have hcongr (c : Fin 2) : normHessL2Disk (fun x => diskD k W x c) =
        normHessL2Disk (diskD k (fun x => W x c)) :=
      normHessL2Disk_congr_ae (by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using diskD_comp_vec hW hx k c)
    rw [hcongr 0, hcongr 1]
  simp only [Fin.sum_univ_two, hstep]; ring

lemma normL2Disk_angDeriv2_le {g : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    normL2Disk (angDeriv2 g) ≤ normGradL2Disk g := by
  have hang_c := (angDeriv2_contDiffOn hg).continuousOn
  have hd0_c := (diskD_contDiffOn hg 0).continuousOn
  have hd1_c := (diskD_contDiffOn hg 1).continuousOn
  apply le_of_sq_le_sq _ (show 0 ≤ normGradL2Disk g from Real.sqrt_nonneg _)
  rw [normL2Disk_sq_real hang_c, normGradL2Disk_sq_eq_diskD hg, Fin.sum_univ_two,
    normL2Disk_sq_real hd0_c, normL2Disk_sq_real hd1_c]
  have hrhs : (∫ x, (diskD 0 g x ^ 2 + diskD 1 g x ^ 2) ∂diskMeasure) =
      (∫ x in Disk, diskD 0 g x ^ 2) + (∫ x in Disk, diskD 1 g x ^ 2) :=
    integral_add (disk_int_sq_real hd0_c) (disk_int_sq_real hd1_c)
  rw [← hrhs]
  refine setIntegral_mono_on (disk_int_sq_real hang_c)
    ((disk_int_sq_real hd0_c).add (disk_int_sq_real hd1_c))
    disk_isOpen.measurableSet fun x hx => ?_
  have hr : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := le_of_lt hx
  simp only [angDeriv2, smul_eq_mul]
  nlinarith [sq_nonneg (x 0 * diskD 0 g x + x 1 * diskD 1 g x),
    sq_nonneg (diskD 0 g x), sq_nonneg (diskD 1 g x)]

/-! ## 2. Master Zero-BC Weighted Hessian Lemma on `Disk` -/

/-- Sharp squared zero-BC Hessian estimate on the unit disk `D`:
`‖∇² g‖₂² ≤ 3 ‖Δ g‖₂² + 8 ‖∇(L g)‖₂² + 9 ‖∇ g‖₂²`. -/
theorem disk_hess_sq_le_lap_and_ang {g : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    normHessL2Disk g ^ 2 ≤
      3 * normL2Disk (lap2R g) ^ 2 + 8 * normGradL2Disk (angDeriv2 g) ^ 2 + 9 * normGradL2Disk g ^ 2 := by
  let g0 : Space2 → ℝ := diskD 0 g
  let g1 : Space2 → ℝ := diskD 1 g
  let a : Space2 → ℝ := diskD 0 g0
  let b : Space2 → ℝ := diskD 0 g1
  let b' : Space2 → ℝ := diskD 1 g0
  let c : Space2 → ℝ := diskD 1 g1
  let Δ : Space2 → ℝ := fun x => a x + c x
  let L0 : Space2 → ℝ := diskD 0 (angDeriv2 g)
  let L1 : Space2 → ℝ := diskD 1 (angDeriv2 g)
  have hg0 : ContDiffOn ℝ ∞ g0 ClosedDisk := diskD_contDiffOn hg 0
  have hg1 : ContDiffOn ℝ ∞ g1 ClosedDisk := diskD_contDiffOn hg 1
  have ha : ContDiffOn ℝ ∞ a ClosedDisk := diskD_contDiffOn hg0 0
  have hb : ContDiffOn ℝ ∞ b ClosedDisk := diskD_contDiffOn hg1 0
  have hb' : ContDiffOn ℝ ∞ b' ClosedDisk := diskD_contDiffOn hg0 1
  have hc : ContDiffOn ℝ ∞ c ClosedDisk := diskD_contDiffOn hg1 1
  have hΔ : ContDiffOn ℝ ∞ Δ ClosedDisk := ha.add hc
  have hL0 : ContDiffOn ℝ ∞ L0 ClosedDisk := diskD_contDiffOn (angDeriv2_contDiffOn hg) 0
  have hL1 : ContDiffOn ℝ ∞ L1 ClosedDisk := diskD_contDiffOn (angDeriv2_contDiffOn hg) 1
  -- Vector field `W(x) = (1 - r²) (g0 c - g1 b, g1 a - g0 b)` vanishes on `∂D`!
  let V0 : Space2 → ℝ := fun x => g0 x * c x - g1 x * b x
  let V1 : Space2 → ℝ := fun x => g1 x * a x - g0 x * b x
  let w : Space2 → ℝ := fun x => 1 - radSq2 x
  let W : Space2 → Space2 := fun x => mkSpace2 (w x * V0 x) (w x * V1 x)
  have hw_sm : ContDiffOn ℝ ∞ w ClosedDisk := contDiffOn_const.sub radSq2_contDiff.contDiffOn
  have hV0_sm : ContDiffOn ℝ ∞ V0 ClosedDisk := (hg0.mul hc).sub (hg1.mul hb)
  have hV1_sm : ContDiffOn ℝ ∞ V1 ClosedDisk := (hg1.mul ha).sub (hg0.mul hb)
  have hW_sm : ContDiffOn ℝ ∞ W ClosedDisk := by
    have he : W = fun x => (w x * V0 x) • basis2 0 + (w x * V1 x) • basis2 1 := by
      funext x; ext i; fin_cases i <;> simp [W, mkSpace2, basis2]
    rw [he]
    exact ((hw_sm.mul hV0_sm).smul contDiffOn_const).add ((hw_sm.mul hV1_sm).smul contDiffOn_const)
  have hdivW_zero : ∫ x in Disk, div2R W x = 0 := by
    rw [disk_div_theorem hW_sm]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro θ _
    have hr1 : radSq2 (diskPt 1 θ) = 1 := by
      change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = 1
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hw0 : w (diskPt 1 θ) = 0 := by dsimp only [w]; rw [hr1, sub_self]
    simp [W, mkSpace2, hw0]
  -- Pointwise divergence formula for `W` on `Disk`
  have hdivW_eq : ∀ x ∈ Disk, div2R W x =
      w x * (Δ x ^ 2 - (a x ^ 2 + 2 * b x ^ 2 + c x ^ 2)) - 2 * (x 0 * V0 x + x 1 * V1 x) := by
    intro x hx
    have hsym01 : b x = b' x := diskD_comm hg hx 0 1
    have hsym3a : diskD 0 c x = diskD 1 b x := diskD_comm hg1 hx 0 1
    have hsym3b : diskD 1 a x = diskD 0 b x := by
      rw [diskD_comm hg0 hx 1 0]
      exact diskD_congr_disk (fun y hy => (diskD_comm hg hy 0 1).symm) hx 0
    have hx0 : ContDiffOn ℝ ∞ (fun y : Space2 => y 0) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
    have hx1 : ContDiffOn ℝ ∞ (fun y : Space2 => y 1) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.contDiffOn
    have hdw0 : diskD 0 w x = -2 * x 0 := by
      have he : w = fun y => (1 : ℝ) - (y 0 * y 0 + y 1 * y 1) := by
        funext y; simp only [w, radSq2, sq]
      rw [he, diskD_sub contDiffOn_const ((hx0.mul hx0).add (hx1.mul hx1)) hx 0,
        diskD_add (hx0.mul hx0) (hx1.mul hx1) hx 0,
        diskD_mul hx0 hx0 hx 0, diskD_mul hx1 hx1 hx 0,
        diskD_coord hx 0 0, diskD_coord hx 0 1]
      have hconst : diskD 0 (fun _ : Space2 => (1 : ℝ)) x = 0 := by
        rw [diskD_eq_partial2 hx]; unfold partial2; simp
      rw [hconst]; simp only [↓reduceIte, zero_ne_one]; ring
    have hdw1 : diskD 1 w x = -2 * x 1 := by
      have he : w = fun y => (1 : ℝ) - (y 0 * y 0 + y 1 * y 1) := by
        funext y; simp only [w, radSq2, sq]
      rw [he, diskD_sub contDiffOn_const ((hx0.mul hx0).add (hx1.mul hx1)) hx 1,
        diskD_add (hx0.mul hx0) (hx1.mul hx1) hx 1,
        diskD_mul hx0 hx0 hx 1, diskD_mul hx1 hx1 hx 1,
        diskD_coord hx 1 0, diskD_coord hx 1 1]
      have hconst : diskD 1 (fun _ : Space2 => (1 : ℝ)) x = 0 := by
        rw [diskD_eq_partial2 hx]; unfold partial2; simp
      rw [hconst]; simp only [↓reduceIte, one_ne_zero]; ring
    have hdV0 : diskD 0 V0 x = a x * c x + g0 x * diskD 0 c x - (b x * b x + g1 x * diskD 0 b x) := by
      unfold V0
      rw [diskD_sub (hg0.mul hc) (hg1.mul hb) hx 0, diskD_mul hg0 hc hx 0, diskD_mul hg1 hb hx 0]
    have hdV1 : diskD 1 V1 x = c x * a x + g1 x * diskD 1 a x - (b' x * b x + g0 x * diskD 1 b x) := by
      unfold V1
      rw [diskD_sub (hg1.mul ha) (hg0.mul hb) hx 1, diskD_mul hg1 ha hx 1, diskD_mul hg0 hb hx 1]
    have hW0 : partial2 0 (fun y => W y 0) x = diskD 0 w x * V0 x + w x * diskD 0 V0 x := by
      rw [← diskD_eq_partial2 hx 0]
      have he : (fun y => W y 0) = fun y => w y * V0 y := funext fun y => by simp [W, mkSpace2]
      rw [he, diskD_mul hw_sm hV0_sm hx 0]
    have hW1 : partial2 1 (fun y => W y 1) x = diskD 1 w x * V1 x + w x * diskD 1 V1 x := by
      rw [← diskD_eq_partial2 hx 1]
      have he : (fun y => W y 1) = fun y => w y * V1 y := funext fun y => by simp [W, mkSpace2]
      rw [he, diskD_mul hw_sm hV1_sm hx 1]
    unfold div2R
    rw [Fin.sum_univ_two, hW0, hW1, hdw0, hdw1, hdV0, hdV1, hsym3a, hsym3b, ← hsym01]
    dsimp only [Δ]; ring
  -- Pointwise algebraic inequality combining Part 1 (weight `r²`) and Part 2 (weight `1 - r²`)!
  let rhs : Space2 → ℝ := fun x =>
    3 * Δ x ^ 2 + 8 * (L0 x ^ 2 + L1 x ^ 2) + 9 * (g0 x ^ 2 + g1 x ^ 2)
  have hpt : ∀ x ∈ Disk,
      (a x ^ 2 + b x ^ 2 + b' x ^ 2 + c x ^ 2) + div2R W x ≤ rhs x := by
    intro x hx
    have hsym01 : b x = b' x := diskD_comm hg hx 0 1
    have hL0_eq : L0 x = g1 x + x 0 * b x - x 1 * a x := by
      dsimp only [L0]; rw [diskD_angDeriv2_0 hg hx]
      unfold angDeriv2; simp only [smul_eq_mul]
      change g1 x + (x 0 * b' x - x 1 * a x) = _; rw [← hsym01]; ring
    have hL1_eq : L1 x = -g0 x + x 0 * c x - x 1 * b x := by
      dsimp only [L1]; rw [diskD_angDeriv2_1 hg hx]
      unfold angDeriv2; simp only [smul_eq_mul]
      change -g0 x + (x 0 * c x - x 1 * b x) = _; ring
    rw [hdivW_eq x hx, ← hsym01]
    set p0 := -x 1 * a x + x 0 * b x
    set p1 := -x 1 * b x + x 0 * c x
    set q0 := x 0 * a x + x 1 * b x
    set q1 := x 0 * b x + x 1 * c x
    have hr_nn : 0 ≤ radSq2 x := by unfold radSq2; positivity
    have hr_le : radSq2 x ≤ 1 := le_of_lt hx
    have hident_r : radSq2 x * (a x ^ 2 + 2 * b x ^ 2 + c x ^ 2) = q0 ^ 2 + q1 ^ 2 + p0 ^ 2 + p1 ^ 2 := by
      dsimp only [radSq2, p0, p1, q0, q1]; ring
    have hq0 : q0 = x 0 * Δ x - p1 := by dsimp only [q0, Δ, p1]; ring
    have hq1 : q1 = x 1 * Δ x + p0 := by dsimp only [q1, Δ, p0]; ring
    have hp0 : p0 = L0 x - g1 x := by rw [hL0_eq]; dsimp only [p0]; ring
    have hp1 : p1 = L1 x + g0 x := by rw [hL1_eq]; dsimp only [p1]; ring
    have hcross : x 0 * V0 x + x 1 * V1 x = g0 x * p1 - g1 x * p0 := by
      dsimp only [V0, V1, p0, p1]; ring
    have hpart1 : radSq2 x * (a x ^ 2 + 2 * b x ^ 2 + c x ^ 2) ≤
        2 * radSq2 x * Δ x ^ 2 + 3 * (p0 ^ 2 + p1 ^ 2) := by
      have hq0_le : q0 ^ 2 ≤ 2 * (x 0 * Δ x) ^ 2 + 2 * p1 ^ 2 := by
        rw [hq0]; nlinarith [sq_nonneg (x 0 * Δ x + p1)]
      have hq1_le : q1 ^ 2 ≤ 2 * (x 1 * Δ x) ^ 2 + 2 * p0 ^ 2 := by
        rw [hq1]; nlinarith [sq_nonneg (x 1 * Δ x - p0)]
      have hsum : 2 * (x 0 * Δ x) ^ 2 + 2 * (x 1 * Δ x) ^ 2 = 2 * radSq2 x * Δ x ^ 2 := by
        dsimp only [radSq2]; ring
      linarith [hident_r, hq0_le, hq1_le, hsum]
    have hcross_le : -(2 * (x 0 * V0 x + x 1 * V1 x)) ≤ g0 x ^ 2 + g1 x ^ 2 + p0 ^ 2 + p1 ^ 2 := by
      rw [hcross]; nlinarith [sq_nonneg (g0 x + p1), sq_nonneg (g1 x - p0)]
    have hp_le : p0 ^ 2 + p1 ^ 2 ≤ 2 * (L0 x ^ 2 + L1 x ^ 2) + 2 * (g0 x ^ 2 + g1 x ^ 2) := by
      rw [hp0, hp1]; nlinarith [sq_nonneg (L0 x + g1 x), sq_nonneg (L1 x - g0 x)]
    have hΔ_bound : 2 * radSq2 x * Δ x ^ 2 + (1 - radSq2 x) * Δ x ^ 2 ≤ 3 * Δ x ^ 2 := by
      have h1 : radSq2 x * Δ x ^ 2 ≤ Δ x ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hr_le
      have h2 : 0 ≤ radSq2 x * Δ x ^ 2 := mul_nonneg hr_nn (sq_nonneg _)
      linarith
    have hlhs : (a x ^ 2 + b x ^ 2 + b x ^ 2 + c x ^ 2) +
        (w x * (Δ x ^ 2 - (a x ^ 2 + 2 * b x ^ 2 + c x ^ 2)) - 2 * (x 0 * V0 x + x 1 * V1 x)) =
        radSq2 x * (a x ^ 2 + 2 * b x ^ 2 + c x ^ 2) + (1 - radSq2 x) * Δ x ^ 2 -
        2 * (x 0 * V0 x + x 1 * V1 x) := by dsimp only [w]; ring
    rw [hlhs]
    dsimp only [rhs]
    linarith [hpart1, hcross_le, hp_le, hΔ_bound]
  -- Integrate the pointwise inequality over `Disk`!
  have hi_a : Integrable (fun x => a x ^ 2) diskMeasure := disk_int_sq_real ha.continuousOn
  have hi_b : Integrable (fun x => b x ^ 2) diskMeasure := disk_int_sq_real hb.continuousOn
  have hi_b' : Integrable (fun x => b' x ^ 2) diskMeasure := disk_int_sq_real hb'.continuousOn
  have hi_c : Integrable (fun x => c x ^ 2) diskMeasure := disk_int_sq_real hc.continuousOn
  have hi_hess : Integrable (fun x => a x ^ 2 + b x ^ 2 + b' x ^ 2 + c x ^ 2) diskMeasure :=
    ((hi_a.add hi_b).add hi_b').add hi_c
  have hi_divW : Integrable (div2R W) diskMeasure := by
    let dW : Space2 → ℝ := fun y => diskD 0 (fun z => W z 0) y + diskD 1 (fun z => W z 1) y
    have hdW_c : ContinuousOn dW ClosedDisk :=
      (diskD_contDiffOn ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW_sm) 0).continuousOn.add
      (diskD_contDiffOn ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW_sm) 1).continuousOn
    refine (continuous_disk_integrable hdW_c).congr ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    unfold dW div2R; rw [Fin.sum_univ_two, diskD_eq_partial2 hx 0, diskD_eq_partial2 hx 1]
  have hi_Δ : Integrable (fun x => Δ x ^ 2) diskMeasure := disk_int_sq_real hΔ.continuousOn
  have hi_L0 : Integrable (fun x => L0 x ^ 2) diskMeasure := disk_int_sq_real hL0.continuousOn
  have hi_L1 : Integrable (fun x => L1 x ^ 2) diskMeasure := disk_int_sq_real hL1.continuousOn
  have hi_g0 : Integrable (fun x => g0 x ^ 2) diskMeasure := disk_int_sq_real hg0.continuousOn
  have hi_g1 : Integrable (fun x => g1 x ^ 2) diskMeasure := disk_int_sq_real hg1.continuousOn
  have hi_L : Integrable (fun x => L0 x ^ 2 + L1 x ^ 2) diskMeasure := hi_L0.add hi_L1
  have hi_g : Integrable (fun x => g0 x ^ 2 + g1 x ^ 2) diskMeasure := hi_g0.add hi_g1
  have hi_rhs : Integrable rhs diskMeasure :=
    ((hi_Δ.const_mul 3).add (hi_L.const_mul 8)).add (hi_g.const_mul 9)
  have hint := setIntegral_mono_on (hi_hess.add hi_divW) hi_rhs disk_isOpen.measurableSet hpt
  change (∫ x, ((a x ^ 2 + b x ^ 2 + b' x ^ 2 + c x ^ 2) + div2R W x) ∂diskMeasure) ≤
    ∫ x, rhs x ∂diskMeasure at hint
  rw [integral_add hi_hess hi_divW] at hint
  change (∫ x in Disk, (a x ^ 2 + b x ^ 2 + b' x ^ 2 + c x ^ 2)) + (∫ x in Disk, div2R W x) ≤
    ∫ x, rhs x ∂diskMeasure at hint
  rw [hdivW_zero, add_zero] at hint
  -- Rewrite LHS as `normHessL2Disk g ^ 2` and RHS in terms of the three norms!
  have hlhs_eq : (∫ x in Disk, (a x ^ 2 + b x ^ 2 + b' x ^ 2 + c x ^ 2)) = normHessL2Disk g ^ 2 := by
    rw [normHessL2Disk_sq_eq_diskD hg]
    simp only [Fin.sum_univ_two]
    have hi_ab : Integrable (fun x => a x ^ 2 + b x ^ 2) diskMeasure := hi_a.add hi_b
    have hi_abb' : Integrable (fun x => a x ^ 2 + b x ^ 2 + b' x ^ 2) diskMeasure := hi_ab.add hi_b'
    change (∫ x, (a x ^ 2 + b x ^ 2 + b' x ^ 2 + c x ^ 2) ∂diskMeasure) =
      (normL2Disk a ^ 2 + normL2Disk b ^ 2) + (normL2Disk b' ^ 2 + normL2Disk c ^ 2)
    rw [normL2Disk_sq_real ha.continuousOn, normL2Disk_sq_real hb.continuousOn,
      normL2Disk_sq_real hb'.continuousOn, normL2Disk_sq_real hc.continuousOn,
      integral_add hi_abb' hi_c, integral_add hi_ab hi_b', integral_add hi_a hi_b]
    change (((∫ x in Disk, a x ^ 2) + (∫ x in Disk, b x ^ 2)) + (∫ x in Disk, b' x ^ 2)) +
      (∫ x in Disk, c x ^ 2) = _
    ring
  have hrhs_eq : (∫ x, rhs x ∂diskMeasure) =
      3 * normL2Disk (lap2R g) ^ 2 + 8 * normGradL2Disk (angDeriv2 g) ^ 2 + 9 * normGradL2Disk g ^ 2 := by
    have hΔ_eq : (∫ x, Δ x ^ 2 ∂diskMeasure) = normL2Disk (lap2R g) ^ 2 := by
      have hae : Δ =ᵐ[diskMeasure] lap2R g := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using lap2RClosed_eq hx
      rw [← normL2Disk_congr_ae hae, normL2Disk_sq_real hΔ.continuousOn]; rfl
    have hL_eq : (∫ x, (L0 x ^ 2 + L1 x ^ 2) ∂diskMeasure) = normGradL2Disk (angDeriv2 g) ^ 2 := by
      rw [normGradL2Disk_sq_eq_diskD (angDeriv2_contDiffOn hg), Fin.sum_univ_two,
        integral_add hi_L0 hi_L1]
      change (∫ x in Disk, L0 x ^ 2) + (∫ x in Disk, L1 x ^ 2) = normL2Disk L0 ^ 2 + normL2Disk L1 ^ 2
      rw [normL2Disk_sq_real hL0.continuousOn, normL2Disk_sq_real hL1.continuousOn]
    have hg_eq : (∫ x, (g0 x ^ 2 + g1 x ^ 2) ∂diskMeasure) = normGradL2Disk g ^ 2 := by
      rw [normGradL2Disk_sq_eq_diskD hg, Fin.sum_univ_two,
        integral_add hi_g0 hi_g1]
      change (∫ x in Disk, g0 x ^ 2) + (∫ x in Disk, g1 x ^ 2) = normL2Disk g0 ^ 2 + normL2Disk g1 ^ 2
      rw [normL2Disk_sq_real hg0.continuousOn, normL2Disk_sq_real hg1.continuousOn]
    have hi_3Δ : Integrable (fun x => 3 * Δ x ^ 2) diskMeasure := hi_Δ.const_mul 3
    have hi_8L : Integrable (fun x => 8 * (L0 x ^ 2 + L1 x ^ 2)) diskMeasure := hi_L.const_mul 8
    have hi_9g : Integrable (fun x => 9 * (g0 x ^ 2 + g1 x ^ 2)) diskMeasure := hi_g.const_mul 9
    have hi_38 : Integrable (fun x => 3 * Δ x ^ 2 + 8 * (L0 x ^ 2 + L1 x ^ 2)) diskMeasure := hi_3Δ.add hi_8L
    dsimp only [rhs]
    rw [integral_add hi_38 hi_9g, integral_add hi_3Δ hi_8L,
      integral_const_mul, integral_const_mul, integral_const_mul, hΔ_eq, hL_eq, hg_eq]
  rw [hlhs_eq, hrhs_eq] at hint
  exact hint

/-- Master zero-BC Hessian estimate on the unit disk `D`:
`‖∇² g‖₂ ≤ 10 (‖Δ g‖₂ + ‖∇(L g)‖₂ + ‖∇ g‖₂)`. -/
theorem disk_hess_le_lap_and_ang {g : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    normHessL2Disk g ≤
      10 * (normL2Disk (lap2R g) + normGradL2Disk (angDeriv2 g) + normGradL2Disk g) := by
  have hsq := disk_hess_sq_le_lap_and_ang hg
  have h0 : 0 ≤ normL2Disk (lap2R g) := ENNReal.toReal_nonneg
  have h1 : 0 ≤ normGradL2Disk (angDeriv2 g) := Real.sqrt_nonneg _
  have h2 : 0 ≤ normGradL2Disk g := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith

/-! ## 3. Pipe-Integrated Horizontal Hessian Lemma -/

private lemma pipe_slice_fubini {Lz : ℝ} (hL : 0 < Lz) (f fc : Space3 → ℝ)
    (hfc : ContinuousOn fc closedPipe) (hae : ∀ x ∈ PipeOpen, f x = fc x) :
    Integrable (fun z : ℝ => ∫ y in Disk, f (mkSpace3 (y 0) (y 1) z) ^ 2) (volume.restrict (Ioo 0 Lz)) ∧
    normL2Pipe Lz f ^ 2 = ∫ z in Ioo 0 Lz, ∫ y in Disk, f (mkSpace3 (y 0) (y 1) z) ^ 2 := by
  have hcompact : IsCompact (closedPipe ∩ {x : Space3 | x 2 ∈ Icc 0 Lz}) := by
    have hclosed : IsClosed (closedPipe ∩ {x : Space3 | x 2 ∈ Icc 0 Lz}) := by
      have h1 : IsClosed closedPipe := isClosed_le (by unfold radSq3; fun_prop) continuous_const
      have h2 : IsClosed {x : Space3 | x 2 ∈ Icc 0 Lz} :=
        isClosed_Icc.preimage (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).continuous
      exact h1.inter h2
    refine (isCompact_closedBall (0 : Space3) (Real.sqrt (1 + Lz ^ 2))).of_isClosed_subset hclosed ?_
    intro x ⟨hx1, hx2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h2 : x 2 ^ 2 ≤ Lz ^ 2 := by nlinarith [hx2.1, hx2.2]
    change x 0 ^ 2 + x 1 ^ 2 ≤ 1 at hx1
    linarith
  have hsub : PipeFund Lz ⊆ closedPipe ∩ {x : Space3 | x 2 ∈ Icc 0 Lz} := fun x hx =>
    ⟨le_of_lt hx.1, Ioo_subset_Icc_self hx.2⟩
  have hsub_open : PipeFund Lz ⊆ PipeOpen := fun _ hx => hx.1
  have hpipe_open : IsOpen (PipeFund Lz) :=
    pipeOpen_isOpen.inter (isOpen_Ioo.preimage (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).continuous)
  have hfc_int_sq : Integrable (fun x => ‖fc x‖ ^ 2) (pipeMeasure Lz) :=
    ((hfc.norm.pow 2).mono inter_subset_left).integrableOn_compact hcompact |>.mono_set hsub
  have hfc_m : MemLp fc 2 (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm
      ((hfc.mono (hsub.trans inter_subset_left)).aestronglyMeasurable hpipe_open.measurableSet)).mpr hfc_int_sq
  have hf_ae : f =ᵐ[pipeMeasure Lz] fc := by
    filter_upwards [ae_restrict_mem hpipe_open.measurableSet] with x hx using hae x (hsub_open hx)
  have hf_m : MemLp f 2 (pipeMeasure Lz) := hfc_m.ae_eq hf_ae.symm
  have hnorm_sq : normL2Pipe Lz f ^ 2 = ∫ x, f x ^ 2 ∂pipeMeasure Lz := by
    let g := hf_m.toLp f
    have hgn : ‖g‖ = normL2Pipe Lz f := Lp.norm_toLp f hf_m
    rw [← hgn, ← real_inner_self_eq_norm_sq (x := g), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_m.coeFn_toLp] with x hx
    rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]
  have hf_sq_int : Integrable (fun x => f x ^ 2) (pipeMeasure Lz) :=
    hfc_int_sq.congr (hf_ae.symm.mono fun x hx => by simp [Real.norm_eq_abs, hx])
  have hmp := pipe_preserving Lz
  have hprod_int := (hmp.integrable_comp hf_sq_int.aestronglyMeasurable).mpr hf_sq_int
  let eD : Horizontal ≃ᵐ Space2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hmpD : MeasurePreserving eD (volume.restrict splitDisk) diskMeasure := by
    have h1 : MeasurePreserving eD volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _
    have hpre : eD ⁻¹' Disk = splitDisk := by ext xh; rfl
    rw [← hpre]; exact h1.restrict_preimage_emb eD.measurableEmbedding Disk
  have hslice_eq (z : ℝ) :
      (∫ xh in splitDisk, f (assemble (xh, z)) ^ 2) = ∫ y in Disk, f (mkSpace3 (y 0) (y 1) z) ^ 2 := by
    change (∫ xh, f (assemble (xh, z)) ^ 2 ∂volume.restrict splitDisk) =
      ∫ y, f (mkSpace3 (y 0) (y 1) z) ^ 2 ∂diskMeasure
    rw [← hmpD.integral_comp eD.measurableEmbedding (fun y : Space2 => f (mkSpace3 (y 0) (y 1) z) ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun xh => ?_)
    simp only [assemble_point, eD]; rfl
  refine ⟨?_, ?_⟩
  · have hint_z := hprod_int.integral_prod_right
    exact hint_z.congr (ae_of_all _ fun z => hslice_eq z)
  · rw [hnorm_sq, ← hmp.integral_comp assemble.measurableEmbedding (fun x => f x ^ 2)]
    change (∫ p, ((fun x => f x ^ 2) ∘ assemble) p ∂((volume.restrict splitDisk).prod (volume.restrict (Ioo 0 Lz)))) = _
    rw [integral_prod_symm _ hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ => hslice_eq z

/-- Horizontal Hessian bound integrated along the pipe via Fubini (`pipe_preserving Lz`). -/
theorem pipe_horiz_hess_le_lap_and_ang {Lz : ℝ} (hL : 0 < Lz) {g : Space3 → ℝ}
    (hg : ContDiffOn ℝ ∞ g closedPipe) (_hp : ∀ x ∈ PipeOpen, g (shiftZ Lz x) = g x) :
    Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc g)) ^ 2) ≤
      10 * (normL2Pipe Lz (fun x => partial3 0 (partial3 0 g) x + partial3 1 (partial3 1 g) x) +
            Real.sqrt (∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) ^ 2) +
            Real.sqrt (∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc g) ^ 2)) := by
  -- Define closed-pipe classical horizontal derivatives for Fubini integrability
  let pD (i : Fin 2) (f : Space3 → ℝ) (x : Space3) : ℝ :=
    fderivWithin ℝ f closedPipe x (basis3 i.castSucc)
  have hpD_sm {f : Space3 → ℝ} (hf : ContDiffOn ℝ ∞ f closedPipe) (i : Fin 2) :
      ContDiffOn ℝ ∞ (pD i f) closedPipe :=
    (hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hpD_eq {f : Space3 → ℝ} {x : Space3} (hx : x ∈ PipeOpen) (i : Fin 2) :
      pD i f x = partial3 i.castSucc f x := by
    unfold pD partial3
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i.castSucc))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed))
  have hpD2_eq {f : Space3 → ℝ} {x : Space3} (hx : x ∈ PipeOpen) (i j : Fin 2) :
      pD i (pD j f) x = partial3 i.castSucc (partial3 j.castSucc f) x := by
    have hev : pD j f =ᶠ[𝓝 x] partial3 j.castSucc f := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hpD_eq hy j
    rw [hpD_eq hx i]
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i.castSucc)) hev.fderiv_eq
  let angPipeCl : Space3 → ℝ := fun x => x 0 * pD 1 g x - x 1 * pD 0 g x
  have hangPipeCl_sm : ContDiffOn ℝ ∞ angPipeCl closedPipe :=
    (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.contDiffOn).mul (hpD_sm hg 1)).sub
      (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.contDiffOn).mul (hpD_sm hg 0))
  have hangPipe_eq (i : Fin 2) {x : Space3} (hx : x ∈ PipeOpen) :
      partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y) x = pD i angPipeCl x := by
    have hev : (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y) =ᶠ[𝓝 x] angPipeCl := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      dsimp only [angPipeCl]
      rw [hpD_eq hy 0, hpD_eq hy 1]
      rfl
    rw [hpD_eq hx i]
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i.castSucc)) hev.fderiv_eq
  -- Slice embedding `embed z y = mkSpace3 (y 0) (y 1) z`
  let embed (z : ℝ) (y : Space2) : Space3 := mkSpace3 (y 0) (y 1) z
  have hembed_sm (z : ℝ) : ContDiff ℝ ∞ (embed z) := by
    have he : embed z = fun y => y 0 • basis3 0 + y 1 • basis3 1 + z • basis3 2 := by
      funext y; ext c; fin_cases c <;> simp [embed, mkSpace3, basis3]
    rw [he]
    exact (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add contDiff_const
  have hembed_maps (z : ℝ) : MapsTo (embed z) ClosedDisk closedPipe := fun y hy => hy
  have hembed_open (z : ℝ) {y : Space2} (hy : y ∈ Disk) : embed z y ∈ PipeOpen := hy
  have hembed_deriv (z : ℝ) (y : Space2) (i : Fin 2) :
      fderiv ℝ (embed z) y (basis2 i) = basis3 i.castSucc := by
    have hL0 : HasFDerivAt (fun w : Space2 => w 0 • basis3 0)
        ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).smulRight (basis3 0)) y :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).hasFDerivAt.smul_const (basis3 0)
    have hL1 : HasFDerivAt (fun w : Space2 => w 1 • basis3 1)
        ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).smulRight (basis3 1)) y :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).hasFDerivAt.smul_const (basis3 1)
    have hfd : HasFDerivAt (embed z)
        ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).smulRight (basis3 0) +
         (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).smulRight (basis3 1) + 0) y := by
      have he : embed z =
          ((fun w : Space2 => w 0 • basis3 0) + (fun w : Space2 => w 1 • basis3 1)) +
            fun _ : Space2 => z • basis3 2 := by
        funext w; ext c; fin_cases c <;> simp [embed, mkSpace3, basis3]
      rw [he]
      exact (hL0.add hL1).add (hasFDerivAt_const (z • basis3 2) y)
    rw [hfd.fderiv]
    fin_cases i <;> simp [basis2, basis3]
  have hslice_D (z : ℝ) {f : Space3 → ℝ} (hf : ContDiffOn ℝ ∞ f closedPipe)
      {y : Space2} (hy : y ∈ Disk) (i : Fin 2) :
      diskD i (fun w => f (embed z w)) y = partial3 i.castSucc f (embed z y) := by
    rw [diskD_eq_partial2 hy i]
    have hdf := ((hf.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds (hembed_open z hy))).differentiableAt (by simp)
    have hde := (hembed_sm z).differentiable (by simp) y
    have hcomp := (hdf.hasFDerivAt.comp y hde.hasFDerivAt).fderiv
    unfold partial2 partial3
    change fderiv ℝ (f ∘ embed z) y (basis2 i) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hembed_deriv z y i]
  -- Fubini on each term
  have hfub_d2 (i j : Fin 2) := pipe_slice_fubini hL
    (partial3 i.castSucc (partial3 j.castSucc g)) (pD i (pD j g))
    (hpD_sm (hpD_sm hg j) i).continuousOn (fun x hx => (hpD2_eq hx i j).symm)
  have hfub_lap := pipe_slice_fubini hL
    (fun x => partial3 0 (partial3 0 g) x + partial3 1 (partial3 1 g) x)
    (fun x => pD 0 (pD 0 g) x + pD 1 (pD 1 g) x)
    ((hpD_sm (hpD_sm hg 0) 0).continuousOn.add (hpD_sm (hpD_sm hg 1) 1).continuousOn)
    (fun x hx => by rw [hpD2_eq hx 0 0, hpD2_eq hx 1 1]; rfl)
  have hfub_ang (i : Fin 2) := pipe_slice_fubini hL
    (partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) (pD i angPipeCl)
    (hpD_sm hangPipeCl_sm i).continuousOn (fun x hx => hangPipe_eq i hx)
  have hfub_d1 (i : Fin 2) := pipe_slice_fubini hL
    (partial3 i.castSucc g) (pD i g)
    (hpD_sm hg i).continuousOn (fun x hx => (hpD_eq hx i).symm)
  -- Apply `disk_hess_sq_le_lap_and_ang` to every `z`-slice!
  have hslice_bound (z : ℝ) :
      (∑ i : Fin 2, ∑ j : Fin 2, ∫ y in Disk, partial3 i.castSucc (partial3 j.castSucc g) (embed z y) ^ 2) ≤
      3 * (∫ y in Disk, (partial3 0 (partial3 0 g) (embed z y) + partial3 1 (partial3 1 g) (embed z y)) ^ 2) +
      8 * (∑ i : Fin 2, ∫ y in Disk, partial3 i.castSucc (fun x => x 0 * partial3 1 g x - x 1 * partial3 0 g x) (embed z y) ^ 2) +
      9 * (∑ i : Fin 2, ∫ y in Disk, partial3 i.castSucc g (embed z y) ^ 2) := by
    let gz : Space2 → ℝ := fun y => g (embed z y)
    have hgz : ContDiffOn ℝ ∞ gz ClosedDisk := hg.comp (hembed_sm z).contDiffOn (hembed_maps z)
    have hsq := disk_hess_sq_le_lap_and_ang hgz
    have hd1_eq (i : Fin 2) {y : Space2} (hy : y ∈ Disk) :
        diskD i gz y = partial3 i.castSucc g (embed z y) := hslice_D z hg hy i
    have hd2_eq (i j : Fin 2) {y : Space2} (hy : y ∈ Disk) :
        diskD i (diskD j gz) y = partial3 i.castSucc (partial3 j.castSucc g) (embed z y) := by
      rw [diskD_congr_disk (fun w hw => (hd1_eq j hw).trans (hpD_eq (hembed_open z hw) j).symm) hy i,
        hslice_D z (hpD_sm hg j) hy i, ← hpD_eq (hembed_open z hy) i, hpD2_eq (hembed_open z hy) i j]
    have hlap_eq {y : Space2} (hy : y ∈ Disk) :
        lap2R gz y = partial3 0 (partial3 0 g) (embed z y) + partial3 1 (partial3 1 g) (embed z y) := by
      rw [← lap2RClosed_eq hy, lap2RClosed, hd2_eq 0 0 hy, hd2_eq 1 1 hy]
      rfl
    have hang_eq (i : Fin 2) {y : Space2} (hy : y ∈ Disk) :
        diskD i (angDeriv2 gz) y =
          partial3 i.castSucc (fun x => x 0 * partial3 1 g x - x 1 * partial3 0 g x) (embed z y) := by
      have h0 : ∀ w ∈ Disk, angDeriv2 gz w = angPipeCl (embed z w) := fun w hw => by
        have h1 := hpD_eq (f := g) (hembed_open z hw) 1
        have h0' := hpD_eq (f := g) (hembed_open z hw) 0
        change w 0 * diskD 1 gz w - w 1 * diskD 0 gz w =
          (embed z w) 0 * pD 1 g (embed z w) - (embed z w) 1 * pD 0 g (embed z w)
        rw [hd1_eq 1 hw, hd1_eq 0 hw, h1, h0']
        simp [embed, mkSpace3]
      rw [diskD_congr_disk h0 hy i, hslice_D z hangPipeCl_sm hy i, ← hpD_eq (hembed_open z hy) i,
        ← hangPipe_eq i (hembed_open z hy)]
    have hL2_eq {u v : Space2 → ℝ} (hu : ContDiffOn ℝ ∞ u ClosedDisk) (heq : ∀ y ∈ Disk, u y = v y) :
        normL2Disk u ^ 2 = ∫ y in Disk, v y ^ 2 := by
      rw [normL2Disk_sq_real hu.continuousOn]
      exact setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => by rw [heq y hy]
    have hlhs : normHessL2Disk gz ^ 2 =
        ∑ i : Fin 2, ∑ j : Fin 2, ∫ y in Disk, partial3 i.castSucc (partial3 j.castSucc g) (embed z y) ^ 2 := by
      rw [normHessL2Disk_sq_eq_diskD hgz]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        hL2_eq (diskD_contDiffOn (diskD_contDiffOn hgz j) i) (fun y hy => hd2_eq i j hy)
    have hlap : normL2Disk (lap2R gz) ^ 2 =
        ∫ y in Disk, (partial3 0 (partial3 0 g) (embed z y) + partial3 1 (partial3 1 g) (embed z y)) ^ 2 := by
      have hae : lap2R gz =ᵐ[diskMeasure] lap2RClosed gz := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using (lap2RClosed_eq hy).symm
      rw [normL2Disk_congr_ae hae]
      exact hL2_eq (lap2RClosed_contDiffOn hgz) (fun y hy => (lap2RClosed_eq hy).trans (hlap_eq hy))
    have hang : normGradL2Disk (angDeriv2 gz) ^ 2 =
        ∑ i : Fin 2, ∫ y in Disk, partial3 i.castSucc (fun x => x 0 * partial3 1 g x - x 1 * partial3 0 g x) (embed z y) ^ 2 := by
      rw [normGradL2Disk_sq_eq_diskD (angDeriv2_contDiffOn hgz)]
      refine Finset.sum_congr rfl fun i _ =>
        hL2_eq (diskD_contDiffOn (angDeriv2_contDiffOn hgz) i) (fun y hy => hang_eq i hy)
    have hgrad : normGradL2Disk gz ^ 2 =
        ∑ i : Fin 2, ∫ y in Disk, partial3 i.castSucc g (embed z y) ^ 2 := by
      rw [normGradL2Disk_sq_eq_diskD hgz]
      refine Finset.sum_congr rfl fun i _ =>
        hL2_eq (diskD_contDiffOn hgz i) (fun y hy => hd1_eq i hy)
    rw [hlhs, hlap, hang, hgrad] at hsq
    exact hsq
  -- Integrate `hslice_bound` over `z ∈ Ioo 0 Lz`!
  let FL : ℝ → ℝ := fun z => ∑ i : Fin 2, ∑ j : Fin 2,
    ∫ y in Disk, partial3 i.castSucc (partial3 j.castSucc g) (embed z y) ^ 2
  let FR1 : ℝ → ℝ := fun z =>
    ∫ y in Disk, (partial3 0 (partial3 0 g) (embed z y) + partial3 1 (partial3 1 g) (embed z y)) ^ 2
  let FR2 : ℝ → ℝ := fun z => ∑ i : Fin 2,
    ∫ y in Disk, partial3 i.castSucc (fun x => x 0 * partial3 1 g x - x 1 * partial3 0 g x) (embed z y) ^ 2
  let FR3 : ℝ → ℝ := fun z => ∑ i : Fin 2,
    ∫ y in Disk, partial3 i.castSucc g (embed z y) ^ 2
  have hi_L : Integrable FL (volume.restrict (Ioo 0 Lz)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hfub_d2 i j).1
  have hi_R1 : Integrable FR1 (volume.restrict (Ioo 0 Lz)) := hfub_lap.1
  have hi_R2 : Integrable FR2 (volume.restrict (Ioo 0 Lz)) :=
    integrable_finsetSum _ fun i _ => (hfub_ang i).1
  have hi_R3 : Integrable FR3 (volume.restrict (Ioo 0 Lz)) :=
    integrable_finsetSum _ fun i _ => (hfub_d1 i).1
  have hi_R : Integrable (fun z => 3 * FR1 z + 8 * FR2 z + 9 * FR3 z) (volume.restrict (Ioo 0 Lz)) :=
    ((hi_R1.const_mul 3).add (hi_R2.const_mul 8)).add (hi_R3.const_mul 9)
  have hint : (∫ z in Ioo 0 Lz, FL z) ≤ ∫ z in Ioo 0 Lz, (3 * FR1 z + 8 * FR2 z + 9 * FR3 z) :=
    setIntegral_mono_on hi_L hi_R measurableSet_Ioo (fun z _ => hslice_bound z)
  have hLHS : (∫ z in Ioo 0 Lz, FL z) =
      ∑ i : Fin 2, ∑ j : Fin 2, normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc g)) ^ 2 := by
    change (∫ z, (∑ i : Fin 2, ∑ j : Fin 2,
      ∫ y in Disk, partial3 i.castSucc (partial3 j.castSucc g) (embed z y) ^ 2) ∂volume.restrict (Ioo 0 Lz)) = _
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hfub_d2 i j).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hfub_d2 i j).1]
    refine Finset.sum_congr rfl fun j _ => (hfub_d2 i j).2.symm
  have hRHS : (∫ z in Ioo 0 Lz, (3 * FR1 z + 8 * FR2 z + 9 * FR3 z)) =
      3 * normL2Pipe Lz (fun x => partial3 0 (partial3 0 g) x + partial3 1 (partial3 1 g) x) ^ 2 +
      8 * (∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) ^ 2) +
      9 * (∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc g) ^ 2) := by
    have hi_3 : Integrable (fun z => 3 * FR1 z) (volume.restrict (Ioo 0 Lz)) := hi_R1.const_mul 3
    have hi_8 : Integrable (fun z => 8 * FR2 z) (volume.restrict (Ioo 0 Lz)) := hi_R2.const_mul 8
    have hi_9 : Integrable (fun z => 9 * FR3 z) (volume.restrict (Ioo 0 Lz)) := hi_R3.const_mul 9
    have hi_38 : Integrable (fun z => 3 * FR1 z + 8 * FR2 z) (volume.restrict (Ioo 0 Lz)) := hi_3.add hi_8
    change (∫ z, (3 * FR1 z + 8 * FR2 z + 9 * FR3 z) ∂volume.restrict (Ioo 0 Lz)) = _
    rw [integral_add hi_38 hi_9, integral_add hi_3 hi_8,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have h1 : (∫ z, FR1 z ∂volume.restrict (Ioo 0 Lz)) =
        normL2Pipe Lz (fun x => partial3 0 (partial3 0 g) x + partial3 1 (partial3 1 g) x) ^ 2 :=
      hfub_lap.2.symm
    have h2 : (∫ z, FR2 z ∂volume.restrict (Ioo 0 Lz)) =
        ∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) ^ 2 := by
      dsimp only [FR2]
      rw [integral_finsetSum _ fun i _ => (hfub_ang i).1]
      refine Finset.sum_congr rfl fun i _ => (hfub_ang i).2.symm
    have h3 : (∫ z, FR3 z ∂volume.restrict (Ioo 0 Lz)) =
        ∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc g) ^ 2 := by
      dsimp only [FR3]
      rw [integral_finsetSum _ fun i _ => (hfub_d1 i).1]
      refine Finset.sum_congr rfl fun i _ => (hfub_d1 i).2.symm
    rw [h1, h2, h3]
  rw [hLHS, hRHS] at hint
  set A := Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc g)) ^ 2)
  set B := normL2Pipe Lz (fun x => partial3 0 (partial3 0 g) x + partial3 1 (partial3 1 g) x)
  set C := Real.sqrt (∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) ^ 2)
  set D := Real.sqrt (∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc g) ^ 2)
  have hA2 : A ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc g)) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hC2 : C ^ 2 = ∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD2 : D ^ 2 = ∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc g) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [hA2]; rw [← hC2, ← hD2] at hint
  nlinarith

/-! ## 4. 2D Scalar Streak `H³(D)` Bound -/

/-- Helper: bound `∑ k, ‖∇(L (∂_k f))‖₂² ≤ 2 ‖∇²(L f)‖₂² + 2 ‖∇² f‖₂²` for smooth scalar `f`. -/
private lemma disk_sum_grad_angDeriv2_diskD_sq_le {f : Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    ∑ k : Fin 2, normGradL2Disk (angDeriv2 (diskD k f)) ^ 2 ≤
      2 * normHessL2Disk (angDeriv2 f) ^ 2 + 2 * normHessL2Disk f ^ 2 := by
  have hk0 : normGradL2Disk (angDeriv2 (diskD 0 f)) ^ 2 ≤
      2 * normGradL2Disk (diskD 0 (angDeriv2 f)) ^ 2 + 2 * normGradL2Disk (diskD 1 f) ^ 2 := by
    have hae : angDeriv2 (diskD 0 f) =ᵐ[diskMeasure] fun x => diskD 0 (angDeriv2 f) x - diskD 1 f x := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have := diskD_angDeriv2_0 hf hx; linarith
    have hu := diskD_contDiffOn (angDeriv2_contDiffOn hf) 0
    have hv := diskD_contDiffOn hf 1
    rw [normGradL2Disk_congr_ae hae, normGradL2Disk_sq_eq_diskD (hu.sub hv),
      normGradL2Disk_sq_eq_diskD hu, normGradL2Disk_sq_eq_diskD hv,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi_ae : diskD i (fun x => diskD 0 (angDeriv2 f) x - diskD 1 f x) =ᵐ[diskMeasure]
        fun x => diskD i (diskD 0 (angDeriv2 f)) x - diskD i (diskD 1 f) x := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using diskD_sub hu hv hx i
    rw [normL2Disk_congr_ae hi_ae]
    exact normL2Disk_sub_sq_le (diskD_contDiffOn hu i).continuousOn (diskD_contDiffOn hv i).continuousOn
  have hk1 : normGradL2Disk (angDeriv2 (diskD 1 f)) ^ 2 ≤
      2 * normGradL2Disk (diskD 1 (angDeriv2 f)) ^ 2 + 2 * normGradL2Disk (diskD 0 f) ^ 2 := by
    have hae : angDeriv2 (diskD 1 f) =ᵐ[diskMeasure] fun x => diskD 1 (angDeriv2 f) x + diskD 0 f x := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have := diskD_angDeriv2_1 hf hx; linarith
    have hu := diskD_contDiffOn (angDeriv2_contDiffOn hf) 1
    have hv := diskD_contDiffOn hf 0
    rw [normGradL2Disk_congr_ae hae, normGradL2Disk_sq_eq_diskD (hu.add hv),
      normGradL2Disk_sq_eq_diskD hu, normGradL2Disk_sq_eq_diskD hv,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi_ae : diskD i (fun x => diskD 1 (angDeriv2 f) x + diskD 0 f x) =ᵐ[diskMeasure]
        fun x => diskD i (diskD 1 (angDeriv2 f)) x + diskD i (diskD 0 f) x := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using diskD_add hu hv hx i
    rw [normL2Disk_congr_ae hi_ae]
    exact normL2Disk_add_sq_le (diskD_contDiffOn hu i).continuousOn (diskD_contDiffOn hv i).continuousOn
  rw [Fin.sum_univ_two, normHessL2Disk_sq_eq_grad_diskD (angDeriv2_contDiffOn hf),
    normHessL2Disk_sq_eq_grad_diskD hf, Fin.sum_univ_two, Fin.sum_univ_two]
  linarith

/-- Helper: `lap2R (diskD k f) = diskD k (lap2RClosed f)` on `Disk`. -/
private lemma lap2R_diskD_eq {f : Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f ClosedDisk)
    {x : Space2} (hx : x ∈ Disk) (k : Fin 2) :
    lap2R (diskD k f) x = diskD k (lap2RClosed f) x := by
  have hd (i : Fin 2) := diskD_contDiffOn hf i
  have h0 : diskD 0 (diskD 0 (diskD k f)) x = diskD k (diskD 0 (diskD 0 f)) x := by
    rw [diskD_congr_disk (fun y hy => diskD_comm hf hy 0 k) hx 0, diskD_comm (hd 0) hx 0 k]
  have h1 : diskD 1 (diskD 1 (diskD k f)) x = diskD k (diskD 1 (diskD 1 f)) x := by
    rw [diskD_congr_disk (fun y hy => diskD_comm hf hy 1 k) hx 1, diskD_comm (hd 1) hx 1 k]
  rw [← lap2RClosed_eq hx]
  change diskD 0 (diskD 0 (diskD k f)) x + diskD 1 (diskD 1 (diskD k f)) x =
    diskD k (fun y => diskD 0 (diskD 0 f) y + diskD 1 (diskD 1 f) y) x
  rw [h0, h1, diskD_add (diskD_contDiffOn (hd 0) 0) (diskD_contDiffOn (hd 1) 1) hx k]

/-- 2D scalar streak `H³(D)` regularity:
if `Z` and `Δ Z` vanish on `∂D`, then `normH3Disk Z ≤ 60 * normGradL2Disk (lap2R Z)`. -/
theorem disk_scalar_H3_le_grad_lap {Z : Space2 → ℝ} (hZ : ContDiffOn ℝ ∞ Z ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → Z x = 0)
    (hlapw : ∀ x : Space2, radSq2 x = 1 → diskD 0 (diskD 0 Z) x + diskD 1 (diskD 1 Z) x = 0)
    (hlam : 1 ≤ lambda1Disk) :
    normH3Disk Z ≤ 60 * normGradL2Disk (lap2R Z) := by
  have hlap_sm := lap2RClosed_contDiffOn hZ
  have hlap_ae : lap2R Z =ᵐ[diskMeasure] lap2RClosed Z := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using (lap2RClosed_eq hx).symm
  set G := normGradL2Disk (lap2RClosed Z)
  have hG_eq : normGradL2Disk (lap2R Z) = G := normGradL2Disk_congr_ae hlap_ae
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  -- Step 1: `‖Δ Z‖₂ ≤ G` by Poincaré on `lap2RClosed Z`
  have hpoin := disk_poincare_scalar hlap_sm hlapw
  have hlap_L2 : normL2Disk (lap2R Z) ^ 2 ≤ G ^ 2 := by
    rw [normL2Disk_congr_ae hlap_ae]
    nlinarith [sq_nonneg (normL2Disk (lap2RClosed Z))]
  -- Step 2: `‖Z‖_{H²}² ≤ 3 G²`
  have hZ_H2_sq : normH2Disk Z ^ 2 ≤ 3 * G ^ 2 := by
    have h1 := disk_H2_le_sqrt3_lap hZ hw hlam
    have hsq := pow_le_pow_left₀ (show 0 ≤ normH2Disk Z from Real.sqrt_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith [hsq, hlap_L2]
  have hZ_hess_sq : normHessL2Disk Z ^ 2 ≤ 3 * G ^ 2 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (normHessL2Disk_le_normH2Disk Z) 2).trans hZ_H2_sq
  -- Step 3: `‖angDeriv2 Z‖_{H²}² ≤ 3 G²`
  have hang_sm := angDeriv2_contDiffOn hZ
  have hang_lap_ae : lap2R (angDeriv2 Z) =ᵐ[diskMeasure] angDeriv2 (lap2RClosed Z) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using lap2R_angDeriv2 hZ hx
  have hang_H2_sq : normH2Disk (angDeriv2 Z) ^ 2 ≤ 3 * G ^ 2 := by
    have h1 := disk_H2_le_sqrt3_lap hang_sm (angDeriv2_wall_zero hZ hw) hlam
    have h2 : normL2Disk (lap2R (angDeriv2 Z)) ≤ G := by
      rw [normL2Disk_congr_ae hang_lap_ae]
      exact normL2Disk_angDeriv2_le hlap_sm
    have hsq := pow_le_pow_left₀ (show 0 ≤ normH2Disk (angDeriv2 Z) from Real.sqrt_nonneg _)
      (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hang_hess_sq : normHessL2Disk (angDeriv2 Z) ^ 2 ≤ 3 * G ^ 2 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (normHessL2Disk_le_normH2Disk _) 2).trans hang_H2_sq
  -- Step 4: Sum `disk_hess_sq_le_lap_and_ang` over `diskD k Z` (`k = 0, 1`)!
  have hsum_lap : ∑ k : Fin 2, normL2Disk (lap2R (diskD k Z)) ^ 2 = G ^ 2 := by
    dsimp only [G]
    rw [normGradL2Disk_sq_eq_diskD hlap_sm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hae : lap2R (diskD k Z) =ᵐ[diskMeasure] diskD k (lap2RClosed Z) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx using lap2R_diskD_eq hZ hx k
    rw [normL2Disk_congr_ae hae]
  have hsum_ang : ∑ k : Fin 2, normGradL2Disk (angDeriv2 (diskD k Z)) ^ 2 ≤ 12 * G ^ 2 := by
    linarith [disk_sum_grad_angDeriv2_diskD_sq_le hZ, hang_hess_sq, hZ_hess_sq]
  have hsum_grad : ∑ k : Fin 2, normGradL2Disk (diskD k Z) ^ 2 ≤ 3 * G ^ 2 := by
    rw [← normHessL2Disk_sq_eq_grad_diskD hZ]; exact hZ_hess_sq
  have hD3_sq : normD3L2Disk Z ^ 2 ≤ 126 * G ^ 2 := by
    rw [normD3L2Disk_sq_eq_hess hZ]
    have hle : ∑ k : Fin 2, normHessL2Disk (diskD k Z) ^ 2 ≤
        ∑ k : Fin 2, (3 * normL2Disk (lap2R (diskD k Z)) ^ 2 +
          8 * normGradL2Disk (angDeriv2 (diskD k Z)) ^ 2 +
          9 * normGradL2Disk (diskD k Z) ^ 2) :=
      Finset.sum_le_sum fun k _ => disk_hess_sq_le_lap_and_ang (diskD_contDiffOn hZ k)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    linarith
  -- Combine `H²` and `D³` into `H³`!
  rw [hG_eq]
  apply le_of_sq_le_sq _ (by positivity)
  unfold normH3Disk
  rw [Real.sq_sqrt (by positivity)]
  nlinarith

/-! ## 5. 2D Stationary Disk Stokes `H³(D)` Bound -/

/-- Explicit 2D disk Stokes `H³(D)` regularity constant. -/
def diskStokesH3Const (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  50 * diskStokesConst Lz hL HL

lemma diskStokesH3Const_pos (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    0 < diskStokesH3Const Lz hL HL := by
  unfold diskStokesH3Const
  linarith [diskStokesConst_ge_one Lz hL HL]

private lemma disk_negLap_div_zero {W : Space2 → Space2} (hW : ContDiffOn ℝ ∞ W ClosedDisk)
    (hdiv : ∀ x ∈ Disk, div2R W x = 0) :
    ∀ x ∈ Disk, div2R (negLap2RVecClosed W) x = 0 := by
  intro x hx
  have hi (i : Fin 2) : partial2 i (fun z => negLap2RVecClosed W z i) x =
      -partial2 i (fun z => lap2RVec W z i) x := by
    have he : (fun z => negLap2RVecClosed W z i) =ᶠ[𝓝 x] fun z => -(lap2RVec W z i) := by
      filter_upwards [disk_isOpen.mem_nhds hx] with z hz
      rw [negLap2RVecClosed_eq hW hz]; rfl
    unfold partial2
    rw [he.fderiv_eq, fderiv_fun_neg]; rfl
  unfold div2R
  simp_rw [hi, Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr (disk_div_neg_lap hW hdiv hx)

/-- Reusable `H²(D)` + `‖∇p‖₂` bound for a 2D stationary Stokes equation `-ν ΔW + ∇p = S`. -/
private lemma disk_stokes_H2_and_gradP {Lz ν : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν)
    {W S : Space2 → Space2} {p : Space2 → ℝ}
    (hW : ContDiffOn ℝ ∞ W ClosedDisk) (hp : ContDiffOn ℝ ∞ p ClosedDisk) (hS : ContDiffOn ℝ ∞ S ClosedDisk)
    (hdiv : ∀ x ∈ Disk, div2R W x = 0) (hw : ∀ x : Space2, radSq2 x = 1 → W x = 0)
    (heq : ∀ x ∈ Disk, ν • negLap2RVecClosed W x + grad2RClosed p x = S x) :
    ν * normH2Disk W ≤ diskStokesConst Lz hL HL * normL2Disk S ∧
    normGradL2Disk p ≤ 3 * diskStokesConst Lz hL HL * normL2Disk S := by
  let uL2 := (disk_memLp_two (negLap2RVecClosed_smooth hW).continuousOn).toLp (negLap2RVecClosed W)
  let gpL2 := (disk_memLp_two (grad2RClosed_contDiffOn hp).continuousOn).toLp (grad2RClosed p)
  let sL2 := (disk_memLp_two hS.continuousOn).toLp S
  have hK1 := diskStokesConst_ge_one Lz hL HL
  have hsum : ν • uL2 + gpL2 = sL2 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (ν • uL2) gpL2, Lp.coeFn_smul ν uL2,
      (disk_memLp_two (negLap2RVecClosed_smooth hW).continuousOn).coeFn_toLp,
      (disk_memLp_two (grad2RClosed_contDiffOn hp).continuousOn).coeFn_toLp,
      (disk_memLp_two hS.continuousOn).coeFn_toLp,
      ae_restrict_mem disk_isOpen.measurableSet] with x h1 h2 hu hgp hs hx
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, hu, hgp, hs, heq x hx]
  have horth : inner ℝ (diskLeray uL2) gpL2 = 0 :=
    diskLeray_orth_grad (negLap2RVecClosed_smooth hW) (disk_negLap_div_zero hW hdiv) hp
  have hleray : ν * ‖diskLeray uL2‖ ≤ normL2Disk S := by
    have hin : inner ℝ (diskLeray uL2) sL2 = ν * ‖diskLeray uL2‖ ^ 2 := by
      rw [← hsum, inner_add_right, inner_smul_right, real_inner_comm uL2 (diskLeray uL2),
        diskLeray_inner_self uL2, horth, add_zero]
    have hcs : inner ℝ (diskLeray uL2) sL2 ≤ ‖diskLeray uL2‖ * ‖sL2‖ := real_inner_le_norm _ _
    have hs_norm : ‖sL2‖ = normL2Disk S := Lp.norm_toLp _ (disk_memLp_two hS.continuousOn)
    rw [hin, hs_norm] at hcs
    rcases (norm_nonneg (diskLeray uL2)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact ENNReal.toReal_nonneg
    · exact le_of_mul_le_mul_right (by nlinarith [hcs]) hpos
  have hH2 : ν * normH2Disk W ≤ diskStokesConst Lz hL HL * normL2Disk S := by
    have hst := disk_stokes_H2_le hL HL hW hdiv hw
    have hmul := mul_le_mul_of_nonneg_left hst hν.le
    calc ν * normH2Disk W ≤ ν * (diskStokesConst Lz hL HL * ‖diskLeray uL2‖) := hmul
      _ = diskStokesConst Lz hL HL * (ν * ‖diskLeray uL2‖) := by ring
      _ ≤ diskStokesConst Lz hL HL * normL2Disk S :=
        mul_le_mul_of_nonneg_left hleray (by linarith)
  -- Bound `‖uL2‖ ≤ 2 * normH2Disk W`
  have huL2_le : ‖uL2‖ ≤ 2 * normH2Disk W := by
    have hu_norm : ‖uL2‖ = normL2Disk (negLap2RVecClosed W) :=
      Lp.norm_toLp _ (disk_memLp_two (negLap2RVecClosed_smooth hW).continuousOn)
    rw [hu_norm]
    have hH2_nn : 0 ≤ normH2Disk W := Real.sqrt_nonneg _
    apply le_of_sq_le_sq _ (by linarith)
    rw [normL2Disk_sq_eq_integral (disk_memLp_two (negLap2RVecClosed_smooth hW).continuousOn)]
    have hWc (c : Fin 2) : ContDiffOn ℝ ∞ (fun y => W y c) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
    have hhess_int : (∫ x in Disk, ‖negLap2RVecClosed W x‖ ^ 2) ≤ 2 * normHessL2Disk W ^ 2 := by
      rw [normHessL2Disk_vec_split hW, normHessL2Disk_sq_eq_diskD (hWc 0), normHessL2Disk_sq_eq_diskD (hWc 1)]
      have hcomp_int (c : Fin 2) : (∫ x in Disk, lap2RClosed (fun y => W y c) x ^ 2) ≤
          2 * ∑ i : Fin 2, ∑ j : Fin 2, normL2Disk (diskD i (diskD j (fun y => W y c))) ^ 2 := by
        have h00 := diskD_contDiffOn (diskD_contDiffOn (hWc c) 0) 0
        have h11 := diskD_contDiffOn (diskD_contDiffOn (hWc c) 1) 1
        have hle_two : (∫ x in Disk, lap2RClosed (fun y => W y c) x ^ 2) ≤
            2 * normL2Disk (diskD 0 (diskD 0 (fun y => W y c))) ^ 2 +
            2 * normL2Disk (diskD 1 (diskD 1 (fun y => W y c))) ^ 2 := by
          rw [← normL2Disk_sq_real (lap2RClosed_contDiffOn (hWc c)).continuousOn]
          exact normL2Disk_add_sq_le h00.continuousOn h11.continuousOn
        simp only [Fin.sum_univ_two]
        nlinarith [hle_two, sq_nonneg (normL2Disk (diskD 0 (diskD 1 (fun y => W y c)))),
          sq_nonneg (normL2Disk (diskD 1 (diskD 0 (fun y => W y c))))]
      have hsplit : (∫ x in Disk, ‖negLap2RVecClosed W x‖ ^ 2) =
          (∫ x in Disk, lap2RClosed (fun y => W y 0) x ^ 2) +
          (∫ x in Disk, lap2RClosed (fun y => W y 1) x ^ 2) := by
        have hrhs : (∫ x, (lap2RClosed (fun y => W y 0) x ^ 2 + lap2RClosed (fun y => W y 1) x ^ 2) ∂diskMeasure) =
            (∫ x in Disk, lap2RClosed (fun y => W y 0) x ^ 2) +
            (∫ x in Disk, lap2RClosed (fun y => W y 1) x ^ 2) :=
          integral_add (disk_int_sq_real (lap2RClosed_contDiffOn (hWc 0)).continuousOn)
            (disk_int_sq_real (lap2RClosed_contDiffOn (hWc 1)).continuousOn)
        rw [← hrhs]
        refine setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, negLap2RVecClosed_eq hW hx]
        simp only [PiLp.neg_apply, lap2RVec, mkSpace2, WithLp.equiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, neg_sq, lap2RClosed_eq hx]
      linarith [hsplit, hcomp_int 0, hcomp_int 1]
    have hle : normHessL2Disk W ^ 2 ≤ normH2Disk W ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (normHessL2Disk_le_normH2Disk W) 2
    nlinarith [hhess_int, hle]
  have hgp_eq : normGradL2Disk p = ‖gpL2‖ := by
    have hgp_norm : ‖gpL2‖ = normL2Disk (grad2RClosed p) :=
      Lp.norm_toLp _ (disk_memLp_two (grad2RClosed_contDiffOn hp).continuousOn)
    rw [hgp_norm]
    have hsq_eq : normGradL2Disk p ^ 2 = normL2Disk (grad2RClosed p) ^ 2 := by
      rw [normGradL2Disk_sq_eq_diskD hp, normL2Disk_sq_eq_integral (disk_memLp_two (grad2RClosed_contDiffOn hp).continuousOn),
        Fin.sum_univ_two,
        normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn hp 0).continuousOn),
        normL2Disk_sq_eq_integral (disk_memLp_two (diskD_contDiffOn hp 1).continuousOn)]
      have hlhs : (∫ x, (‖diskD 0 p x‖ ^ 2 + ‖diskD 1 p x‖ ^ 2) ∂diskMeasure) =
          (∫ x in Disk, ‖diskD 0 p x‖ ^ 2) + (∫ x in Disk, ‖diskD 1 p x‖ ^ 2) :=
        integral_add (disk_int_sq (diskD_contDiffOn hp 0).continuousOn)
          (disk_int_sq (diskD_contDiffOn hp 1).continuousOn)
      rw [← hlhs]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    apply le_antisymm
    · exact le_of_sq_le_sq hsq_eq.le ENNReal.toReal_nonneg
    · exact le_of_sq_le_sq hsq_eq.symm.le (Real.sqrt_nonneg _)
  have hgp_le : normGradL2Disk p ≤ 3 * diskStokesConst Lz hL HL * normL2Disk S := by
    have hsub : gpL2 = sL2 - ν • uL2 := eq_sub_of_add_eq' hsum
    rw [hgp_eq, hsub]
    have htri : ‖sL2 - ν • uL2‖ ≤ ‖sL2‖ + ν * ‖uL2‖ := by
      calc ‖sL2 - ν • uL2‖ ≤ ‖sL2‖ + ‖ν • uL2‖ := norm_sub_le _ _
        _ = ‖sL2‖ + ν * ‖uL2‖ := by rw [norm_smul, Real.norm_of_nonneg hν.le]
    have hs_norm : ‖sL2‖ = normL2Disk S := Lp.norm_toLp _ (disk_memLp_two hS.continuousOn)
    rw [hs_norm] at htri
    nlinarith [htri, huL2_le, hH2, hK1, show (0 : ℝ) ≤ normL2Disk S from ENNReal.toReal_nonneg]
  exact ⟨hH2, hgp_le⟩

/-- Step 2 helper: rotated Stokes bounds `ν ‖rotVec2 W‖_{H²}`, `‖∇(L p)‖₂`, and `ν² ‖∇²(L W)‖₂²`. -/
private lemma disk_stokes_rot_bounds {Lz ν : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν)
    {W S : Space2 → Space2} {p : Space2 → ℝ}
    (hW : ContDiffOn ℝ ∞ W ClosedDisk) (hp : ContDiffOn ℝ ∞ p ClosedDisk) (hS : ContDiffOn ℝ ∞ S ClosedDisk)
    (hdiv : ∀ x ∈ Disk, div2R W x = 0) (hw : ∀ x : Space2, radSq2 x = 1 → W x = 0)
    (heq_cl : ∀ x ∈ Disk, ν • negLap2RVecClosed W x + grad2RClosed p x = S x)
    (hW_H2 : ν * normH2Disk W ≤ diskStokesConst Lz hL HL * normH1Disk S) :
    normGradL2Disk (angDeriv2 p) ≤ 6 * diskStokesConst Lz hL HL * normH1Disk S ∧
    ν ^ 2 * (normHessL2Disk (angDeriv2 (fun y => W y 0)) ^ 2 +
      normHessL2Disk (angDeriv2 (fun y => W y 1)) ^ 2) ≤
      10 * diskStokesConst Lz hL HL ^ 2 * normH1Disk S ^ 2 := by
  set K := diskStokesConst Lz hL HL
  have hK1 : 1 ≤ K := diskStokesConst_ge_one Lz hL HL
  have hS1 : 0 ≤ normH1Disk S := Real.sqrt_nonneg _
  have heq_rot : ∀ x ∈ Disk,
      ν • negLap2RVecClosed (rotVec2 W) x + grad2RClosed (angDeriv2 p) x = rotVec2 S x := by
    intro x hx
    rw [rotVec2_negLap2RVecClosed hW hx, rotVec2_grad2RClosed hp hx]
    have hNL := negLap2RVecClosed_smooth hW
    have hGP := grad2RClosed_contDiffOn hp
    have hrot_eq : rotVec2 (fun y => ν • negLap2RVecClosed W y + grad2RClosed p y) x = rotVec2 S x := by
      unfold rotVec2
      rw [angDeriv2_congr_disk heq_cl hx]
      dsimp only
      rw [heq_cl x hx]
    rw [← hrot_eq]
    unfold rotVec2
    have hνNL : ContDiffOn ℝ ∞ (fun y => ν • negLap2RVecClosed W y) ClosedDisk := hNL.const_smul ν
    rw [angDeriv2_add hνNL hGP hx, angDeriv2_const_smul ν hx]
    ext c; fin_cases c <;> simp [mkSpace2] <;> ring
  have hrotS_L2 : normL2Disk (rotVec2 S) ≤ 2 * normH1Disk S := by
    have hSc (c : Fin 2) : ContDiffOn ℝ ∞ (fun y => S y c) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hS
    apply le_of_sq_le_sq _ (by linarith)
    rw [normL2Disk_sq_eq_integral (disk_memLp_two (rotVec2_contDiffOn hS).continuousOn)]
    have hH1_sq : normH1Disk S ^ 2 = normL2Disk S ^ 2 + normGradL2Disk S ^ 2 := by
      unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
    have ha0 := angDeriv2_contDiffOn (hSc 0)
    have ha1 := angDeriv2_contDiffOn (hSc 1)
    have hbound : (∫ x in Disk, ‖rotVec2 S x‖ ^ 2) ≤
        2 * (normL2Disk (angDeriv2 (fun y => S y 0)) ^ 2 + normL2Disk (angDeriv2 (fun y => S y 1)) ^ 2) +
        2 * (normL2Disk (fun y => S y 0) ^ 2 + normL2Disk (fun y => S y 1) ^ 2) := by
      rw [normL2Disk_sq_real ha0.continuousOn, normL2Disk_sq_real ha1.continuousOn,
        normL2Disk_sq_real (hSc 0).continuousOn, normL2Disk_sq_real (hSc 1).continuousOn]
      have i0 := disk_int_sq_real ha0.continuousOn
      have i1 := disk_int_sq_real ha1.continuousOn
      have j0 := disk_int_sq_real (hSc 0).continuousOn
      have j1 := disk_int_sq_real (hSc 1).continuousOn
      have i01 : Integrable (fun x => angDeriv2 (fun y => S y 0) x ^ 2 + angDeriv2 (fun y => S y 1) x ^ 2) diskMeasure :=
        i0.add i1
      have j01 : Integrable (fun x => S x 0 ^ 2 + S x 1 ^ 2) diskMeasure := j0.add j1
      have i01_2 : Integrable (fun x => 2 * (angDeriv2 (fun y => S y 0) x ^ 2 + angDeriv2 (fun y => S y 1) x ^ 2)) diskMeasure :=
        i01.const_mul 2
      have j01_2 : Integrable (fun x => 2 * (S x 0 ^ 2 + S x 1 ^ 2)) diskMeasure := j01.const_mul 2
      have hrhs : (∫ x, (2 * (angDeriv2 (fun y => S y 0) x ^ 2 + angDeriv2 (fun y => S y 1) x ^ 2) +
          2 * (S x 0 ^ 2 + S x 1 ^ 2)) ∂diskMeasure) =
          2 * ((∫ x in Disk, angDeriv2 (fun y => S y 0) x ^ 2) +
            (∫ x in Disk, angDeriv2 (fun y => S y 1) x ^ 2)) +
          2 * ((∫ x in Disk, S x 0 ^ 2) + (∫ x in Disk, S x 1 ^ 2)) := by
        rw [integral_add i01_2 j01_2, integral_const_mul, integral_const_mul,
          integral_add i0 i1, integral_add j0 j1]; rfl
      rw [← hrhs]
      refine setIntegral_mono_on (disk_int_sq (rotVec2_contDiffOn hS).continuousOn)
        (i01_2.add j01_2) disk_isOpen.measurableSet fun x hx => ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rotVec2_comp0 hS hx, rotVec2_comp1 hS hx]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (angDeriv2 (fun y => S y 0) x - S x 1),
        sq_nonneg (angDeriv2 (fun y => S y 1) x + S x 0)]
    have ha0_le : normL2Disk (angDeriv2 (fun y => S y 0)) ^ 2 ≤ normGradL2Disk (fun y => S y 0) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (normL2Disk_angDeriv2_le (hSc 0)) 2
    have ha1_le : normL2Disk (angDeriv2 (fun y => S y 1)) ^ 2 ≤ normGradL2Disk (fun y => S y 1) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (normL2Disk_angDeriv2_le (hSc 1)) 2
    have hsplit_S : normH1Disk S ^ 2 = (normL2Disk (fun y => S y 0) ^ 2 + normL2Disk (fun y => S y 1) ^ 2) +
        (normGradL2Disk (fun y => S y 0) ^ 2 + normGradL2Disk (fun y => S y 1) ^ 2) := by
      rw [hH1_sq, normL2Disk_vec_split hS, disk_grad_split hS]
    nlinarith [hbound, ha0_le, ha1_le, hsplit_S, sq_nonneg (normH1Disk S)]
  obtain ⟨hrotW_H2_L2, hgp_ang_L2⟩ := disk_stokes_H2_and_gradP hL HL hν
    (rotVec2_contDiffOn hW) (angDeriv2_contDiffOn hp) (rotVec2_contDiffOn hS)
    (rotVec2_div_zero hW hdiv) (rotVec2_wall_zero hW hw) heq_rot
  have hrotW_H2 : ν * normH2Disk (rotVec2 W) ≤ 2 * K * normH1Disk S :=
    hrotW_H2_L2.trans (by linarith [mul_le_mul_of_nonneg_left hrotS_L2 (show 0 ≤ K by linarith)])
  have hgp_ang : normGradL2Disk (angDeriv2 p) ≤ 6 * K * normH1Disk S :=
    hgp_ang_L2.trans (by linarith [mul_le_mul_of_nonneg_left hrotS_L2 (show 0 ≤ 3 * K by linarith)])
  have hWc (c : Fin 2) : ContDiffOn ℝ ∞ (fun y => W y c) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  have hangW_hess_sq : ν ^ 2 * (normHessL2Disk (angDeriv2 (fun y => W y 0)) ^ 2 +
      normHessL2Disk (angDeriv2 (fun y => W y 1)) ^ 2) ≤ 10 * K ^ 2 * normH1Disk S ^ 2 := by
    have hadd_hess {u v : Space2 → ℝ} (hu : ContDiffOn ℝ ∞ u ClosedDisk) (hv : ContDiffOn ℝ ∞ v ClosedDisk) :
        normHessL2Disk (fun x => u x + v x) ^ 2 ≤ 2 * normHessL2Disk u ^ 2 + 2 * normHessL2Disk v ^ 2 := by
      rw [normHessL2Disk_sq_eq_diskD (hu.add hv), normHessL2Disk_sq_eq_diskD hu, normHessL2Disk_sq_eq_diskD hv,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hij : diskD i (diskD j (fun x => u x + v x)) =ᵐ[diskMeasure]
          fun x => diskD i (diskD j u) x + diskD i (diskD j v) x := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
        rw [diskD_congr_disk (fun y hy => diskD_add hu hv hy j) hx i,
          diskD_add (diskD_contDiffOn hu j) (diskD_contDiffOn hv j) hx i]
      rw [normL2Disk_congr_ae hij]
      exact normL2Disk_add_sq_le (diskD_contDiffOn (diskD_contDiffOn hu j) i).continuousOn
        (diskD_contDiffOn (diskD_contDiffOn hv j) i).continuousOn
    have hR0 : ContDiffOn ℝ ∞ (fun y => rotVec2 W y 0) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (rotVec2_contDiffOn hW)
    have hR1 : ContDiffOn ℝ ∞ (fun y => rotVec2 W y 1) ClosedDisk :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (rotVec2_contDiffOn hW)
    have ha0 : angDeriv2 (fun y => W y 0) =ᵐ[diskMeasure] fun y => rotVec2 W y 0 + (-W y 1) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      rw [rotVec2_comp0 hW hy]; ring
    have ha1 : angDeriv2 (fun y => W y 1) =ᵐ[diskMeasure] fun y => rotVec2 W y 1 + W y 0 := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
      rw [rotVec2_comp1 hW hy]; ring
    have hneg_hess_sq : normHessL2Disk (fun y => -W y 1) ^ 2 = normHessL2Disk (fun y => W y 1) ^ 2 := by
      rw [normHessL2Disk_sq_eq_diskD (hWc 1).neg, normHessL2Disk_sq_eq_diskD (hWc 1)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : diskD i (diskD j (fun y => -W y 1)) =ᵐ[diskMeasure]
          fun y => -(diskD i (diskD j (fun y => W y 1)) y) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
        rw [diskD_congr_disk (fun z hz => diskD_neg hz j) hy i, diskD_neg hy i]
      rw [normL2Disk_congr_ae hij]
      have hneg : normL2Disk (fun y => -(diskD i (diskD j (fun y => W y 1)) y)) =
          normL2Disk (diskD i (diskD j (fun y => W y 1))) := by
        unfold normL2Disk normLpDisk; change (eLpNorm (-_) 2 diskMeasure).toReal = _; rw [eLpNorm_neg]
      rw [hneg]
    have h0_le : normHessL2Disk (angDeriv2 (fun y => W y 0)) ^ 2 ≤
        2 * normHessL2Disk (fun y => rotVec2 W y 0) ^ 2 + 2 * normHessL2Disk (fun y => W y 1) ^ 2 := by
      rw [normHessL2Disk_congr_ae ha0, ← hneg_hess_sq]; exact hadd_hess hR0 (hWc 1).neg
    have h1_le : normHessL2Disk (angDeriv2 (fun y => W y 1)) ^ 2 ≤
        2 * normHessL2Disk (fun y => rotVec2 W y 1) ^ 2 + 2 * normHessL2Disk (fun y => W y 0) ^ 2 := by
      rw [normHessL2Disk_congr_ae ha1]; exact hadd_hess hR1 (hWc 0)
    have hsum_le : normHessL2Disk (angDeriv2 (fun y => W y 0)) ^ 2 +
        normHessL2Disk (angDeriv2 (fun y => W y 1)) ^ 2 ≤
        2 * normHessL2Disk (rotVec2 W) ^ 2 + 2 * normHessL2Disk W ^ 2 := by
      rw [normHessL2Disk_vec_split (rotVec2_contDiffOn hW), normHessL2Disk_vec_split hW]; linarith
    have hR_sq : ν ^ 2 * normHessL2Disk (rotVec2 W) ^ 2 ≤ 4 * K ^ 2 * normH1Disk S ^ 2 := by
      have h1 : ν * normHessL2Disk (rotVec2 W) ≤ 2 * K * normH1Disk S :=
        (mul_le_mul_of_nonneg_left (normHessL2Disk_le_normH2Disk _) hν.le).trans hrotW_H2
      have hsq : (ν * normHessL2Disk (rotVec2 W)) ^ 2 ≤ (2 * K * normH1Disk S) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hν.le (Real.sqrt_nonneg _)) h1 2
      nlinarith
    have hW_sq : ν ^ 2 * normHessL2Disk W ^ 2 ≤ K ^ 2 * normH1Disk S ^ 2 := by
      have h1 : ν * normHessL2Disk W ≤ K * normH1Disk S :=
        (mul_le_mul_of_nonneg_left (normHessL2Disk_le_normH2Disk _) hν.le).trans hW_H2
      have hsq : (ν * normHessL2Disk W) ^ 2 ≤ (K * normH1Disk S) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hν.le (Real.sqrt_nonneg _)) h1 2
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg ν)
    nlinarith
  exact ⟨hgp_ang, hangW_hess_sq⟩

/-- Step 3 helper: pressure Hessian bound `‖∇² p‖₂² ≤ 375 K² ‖S‖_{H¹}²`. -/
private lemma disk_stokes_pressure_hess {ν K : ℝ} (hK1 : 1 ≤ K)
    {W S : Space2 → Space2} {p : Space2 → ℝ}
    (hW : ContDiffOn ℝ ∞ W ClosedDisk) (hp : ContDiffOn ℝ ∞ p ClosedDisk) (hS : ContDiffOn ℝ ∞ S ClosedDisk)
    (hdiv : ∀ x ∈ Disk, div2R W x = 0)
    (heq_cl : ∀ x ∈ Disk, ν • negLap2RVecClosed W x + grad2RClosed p x = S x)
    (hgp : normGradL2Disk p ≤ 3 * K * normH1Disk S)
    (hgp_ang : normGradL2Disk (angDeriv2 p) ≤ 6 * K * normH1Disk S) :
    normHessL2Disk p ^ 2 ≤ 375 * K ^ 2 * normH1Disk S ^ 2 := by
  have hlapP_eq : ∀ x ∈ Disk, lap2R p x = div2R S x := by
    intro x hx
    have hdiv_lhs : div2R (fun y => ν • negLap2RVecClosed W y + grad2RClosed p y) x = lap2R p x := by
      have hNL := negLap2RVecClosed_smooth hW
      have hGP := grad2RClosed_contDiffOn hp
      have hcomp (i : Fin 2) : partial2 i (fun y => (ν • negLap2RVecClosed W y + grad2RClosed p y) i) x =
          ν * partial2 i (fun y => negLap2RVecClosed W y i) x + partial2 i (fun y => grad2RClosed p y i) x := by
        have hNL_i : ContDiffOn ℝ ∞ (fun y => negLap2RVecClosed W y i) ClosedDisk :=
          (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hNL
        have hGP_i : ContDiffOn ℝ ∞ (fun y => grad2RClosed p y i) ClosedDisk :=
          (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hGP
        rw [← diskD_eq_partial2 hx i, ← diskD_eq_partial2 hx i, ← diskD_eq_partial2 hx i]
        change diskD i (fun y => ν • negLap2RVecClosed W y i + grad2RClosed p y i) x = _
        rw [diskD_add (hNL_i.const_smul ν) hGP_i hx i, diskD_const_smul ν hx i]
        rfl
      have hdiv_nl := disk_negLap_div_zero hW hdiv x hx
      have hg0 : (fun y => grad2RClosed p y 0) = diskD 0 p := funext fun y => by simp [grad2RClosed, mkSpace2]
      have hg1 : (fun y => grad2RClosed p y 1) = diskD 1 p := funext fun y => by simp [grad2RClosed, mkSpace2]
      unfold div2R at hdiv_nl ⊢
      rw [Fin.sum_univ_two, hcomp 0, hcomp 1, hg0, hg1, ← lap2RClosed_eq hx, lap2RClosed,
        diskD_eq_partial2 hx 0, diskD_eq_partial2 hx 1]
      rw [Fin.sum_univ_two] at hdiv_nl
      linear_combination ν * hdiv_nl
    have hdiv_eq : div2R (fun y => ν • negLap2RVecClosed W y + grad2RClosed p y) x = div2R S x := by
      unfold div2R; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← diskD_eq_partial2 hx i, ← diskD_eq_partial2 hx i]
      exact diskD_congr_disk (fun y hy => congrArg (fun v : Space2 => v i) (heq_cl y hy)) hx i
    rw [← hdiv_lhs, hdiv_eq]
  have hSc (c : Fin 2) : ContDiffOn ℝ ∞ (fun y => S y c) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hS
  have hlapP_L2_sq : normL2Disk (lap2R p) ^ 2 ≤ 2 * normH1Disk S ^ 2 := by
    have hae : lap2R p =ᵐ[diskMeasure] fun y => diskD 0 (fun z => S z 0) y + diskD 1 (fun z => S z 1) y := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      rw [hlapP_eq x hx]; unfold div2R; rw [Fin.sum_univ_two, diskD_eq_partial2 hx 0, diskD_eq_partial2 hx 1]
    rw [normL2Disk_congr_ae hae]
    have hle2 := normL2Disk_add_sq_le (diskD_contDiffOn (hSc 0) 0).continuousOn
      (diskD_contDiffOn (hSc 1) 1).continuousOn
    have hle_grad : normL2Disk (fun y => diskD 0 (fun z => S z 0) y + diskD 1 (fun z => S z 1) y) ^ 2 ≤
        2 * normGradL2Disk S ^ 2 := by
      rw [disk_grad_split hS, normGradL2Disk_sq_eq_diskD (hSc 0), normGradL2Disk_sq_eq_diskD (hSc 1),
        Fin.sum_univ_two, Fin.sum_univ_two]
      nlinarith [hle2, sq_nonneg (normL2Disk (diskD 1 (fun z => S z 0))),
        sq_nonneg (normL2Disk (diskD 0 (fun z => S z 1)))]
    have hgrad_sq : normGradL2Disk S ^ 2 ≤ normH1Disk S ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (normGradL2Disk_le_normH1Disk S) 2
    linarith
  have hp_hess := disk_hess_sq_le_lap_and_ang hp
  have h1 : normGradL2Disk (angDeriv2 p) ^ 2 ≤ (6 * K * normH1Disk S) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hgp_ang 2
  have h2 : normGradL2Disk p ^ 2 ≤ (3 * K * normH1Disk S) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hgp 2
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have h3 : normL2Disk (lap2R p) ^ 2 ≤ 2 * K ^ 2 * normH1Disk S ^ 2 := by nlinarith [sq_nonneg (normH1Disk S)]
  nlinarith [hp_hess, h1, h2, h3]

/-- Step 4 helper: third-order velocity bound `ν² ‖D³ W‖₂² ≤ 2441 K² ‖S‖_{H¹}²`. -/
private lemma disk_stokes_D3_bound {ν K : ℝ} (hν : 0 < ν) (hK1 : 1 ≤ K)
    {W S : Space2 → Space2} {p : Space2 → ℝ}
    (hW : ContDiffOn ℝ ∞ W ClosedDisk) (hp : ContDiffOn ℝ ∞ p ClosedDisk) (hS : ContDiffOn ℝ ∞ S ClosedDisk)
    (heq_cl : ∀ x ∈ Disk, ν • negLap2RVecClosed W x + grad2RClosed p x = S x)
    (hW_H2_sq : ν ^ 2 * normH2Disk W ^ 2 ≤ K ^ 2 * normH1Disk S ^ 2)
    (hangW_hess_sq : ν ^ 2 * (normHessL2Disk (angDeriv2 (fun y => W y 0)) ^ 2 +
      normHessL2Disk (angDeriv2 (fun y => W y 1)) ^ 2) ≤ 10 * K ^ 2 * normH1Disk S ^ 2)
    (hhessP_sq : normHessL2Disk p ^ 2 ≤ 375 * K ^ 2 * normH1Disk S ^ 2) :
    ν ^ 2 * normD3L2Disk W ^ 2 ≤ 2441 * K ^ 2 * normH1Disk S ^ 2 := by
  have hWc (c : Fin 2) : ContDiffOn ℝ ∞ (fun y => W y c) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  have hSc (c : Fin 2) : ContDiffOn ℝ ∞ (fun y => S y c) ClosedDisk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hS
  have hsum_lapW : ν ^ 2 * (∑ c : Fin 2, ∑ k : Fin 2, normL2Disk (lap2R (diskD k (fun y => W y c))) ^ 2) ≤
      752 * K ^ 2 * normH1Disk S ^ 2 := by
    have hterm (c k : Fin 2) :
        ν ^ 2 * normL2Disk (lap2R (diskD k (fun y => W y c))) ^ 2 ≤
          2 * normL2Disk (diskD k (diskD c p)) ^ 2 + 2 * normL2Disk (diskD k (fun y => S y c)) ^ 2 := by
      have hae : (fun x => ν * lap2R (diskD k (fun y => W y c)) x) =ᵐ[diskMeasure]
          fun x => diskD k (diskD c p) x - diskD k (fun y => S y c) x := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
        rw [lap2R_diskD_eq (hWc c) hx k]
        have heq_c : ∀ y ∈ Disk, ν * lap2RClosed (fun z => W z c) y = diskD c p y - S y c := by
          intro y hy
          have h1 := congrArg (fun v : Space2 => v c) (heq_cl y hy)
          rw [negLap2RVecClosed_eq hW hy] at h1
          fin_cases c
          · change ν * lap2RClosed (fun z => W z 0) y = diskD 0 p y - S y 0
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
              lap2RVec, grad2RClosed, mkSpace2, WithLp.equiv_symm_apply] at h1
            have h0 : -(lap2R (fun z => W z 0) y) = -lap2RClosed (fun z => W z 0) y := by
              rw [lap2RClosed_eq hy]
            change ν * -(lap2R (fun z => W z 0) y) + diskD 0 p y = S y 0 at h1
            rw [h0] at h1; linarith
          · change ν * lap2RClosed (fun z => W z 1) y = diskD 1 p y - S y 1
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
              lap2RVec, grad2RClosed, mkSpace2, WithLp.equiv_symm_apply] at h1
            have h1' : -(lap2R (fun z => W z 1) y) = -lap2RClosed (fun z => W z 1) y := by
              rw [lap2RClosed_eq hy]
            change ν * -(lap2R (fun z => W z 1) y) + diskD 1 p y = S y 1 at h1
            rw [h1'] at h1; linarith
        have hdk := diskD_congr_disk heq_c hx k
        change diskD k (fun y => ν • lap2RClosed (fun z => W z c) y) x = _ at hdk
        rw [diskD_const_smul (f := lap2RClosed (fun z => W z c)) ν hx k, smul_eq_mul,
          diskD_sub (diskD_contDiffOn hp c) (hSc c) hx k] at hdk
        exact hdk
      have hsm : normL2Disk (fun x => ν * lap2R (diskD k (fun y => W y c)) x) =
          ν * normL2Disk (lap2R (diskD k (fun y => W y c))) :=
        disk_norm_smul hν.le _
      rw [← mul_pow, ← hsm, normL2Disk_congr_ae hae]
      exact normL2Disk_sub_sq_le (diskD_contDiffOn (diskD_contDiffOn hp c) k).continuousOn
        (diskD_contDiffOn (hSc c) k).continuousOn
    have hsum_le : ν ^ 2 * (∑ c : Fin 2, ∑ k : Fin 2, normL2Disk (lap2R (diskD k (fun y => W y c))) ^ 2) ≤
        2 * normHessL2Disk p ^ 2 + 2 * normGradL2Disk S ^ 2 := by
      rw [Finset.mul_sum]
      have hstep : (∑ c : Fin 2, ν ^ 2 * ∑ k : Fin 2, normL2Disk (lap2R (diskD k (fun y => W y c))) ^ 2) ≤
          ∑ c : Fin 2, ∑ k : Fin 2, (2 * normL2Disk (diskD k (diskD c p)) ^ 2 +
            2 * normL2Disk (diskD k (fun y => S y c)) ^ 2) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => hterm c k
      refine hstep.trans_eq ?_
      rw [normHessL2Disk_sq_eq_diskD hp, disk_grad_split hS,
        normGradL2Disk_sq_eq_diskD (hSc 0), normGradL2Disk_sq_eq_diskD (hSc 1)]
      simp only [Fin.sum_univ_two]; ring
    have hgrad_sq : normGradL2Disk S ^ 2 ≤ normH1Disk S ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (normGradL2Disk_le_normH1Disk S) 2
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    have hgrad_K : normGradL2Disk S ^ 2 ≤ K ^ 2 * normH1Disk S ^ 2 := by nlinarith [sq_nonneg (normH1Disk S)]
    linarith [hsum_le, hhessP_sq, hgrad_K]
  have hW_hess_sq : ν ^ 2 * normHessL2Disk W ^ 2 ≤ K ^ 2 * normH1Disk S ^ 2 := by
    have h1 : normHessL2Disk W ^ 2 ≤ normH2Disk W ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (normHessL2Disk_le_normH2Disk W) 2
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ν), hW_H2_sq]
  have hsum_angW : ν ^ 2 * (∑ c : Fin 2, ∑ k : Fin 2,
      normGradL2Disk (angDeriv2 (diskD k (fun y => W y c))) ^ 2) ≤ 22 * K ^ 2 * normH1Disk S ^ 2 := by
    have h0 := disk_sum_grad_angDeriv2_diskD_sq_le (hWc 0)
    have h1 := disk_sum_grad_angDeriv2_diskD_sq_le (hWc 1)
    have hsum : (∑ c : Fin 2, ∑ k : Fin 2, normGradL2Disk (angDeriv2 (diskD k (fun y => W y c))) ^ 2) ≤
        2 * (normHessL2Disk (angDeriv2 (fun y => W y 0)) ^ 2 + normHessL2Disk (angDeriv2 (fun y => W y 1)) ^ 2) +
        2 * normHessL2Disk W ^ 2 := by
      rw [Fin.sum_univ_two, normHessL2Disk_vec_split hW]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg ν)
    linarith [hmul, hangW_hess_sq, hW_hess_sq]
  have hsum_gradW : ν ^ 2 * (∑ c : Fin 2, ∑ k : Fin 2, normGradL2Disk (diskD k (fun y => W y c)) ^ 2) ≤
      K ^ 2 * normH1Disk S ^ 2 := by
    have heq_g : (∑ c : Fin 2, ∑ k : Fin 2, normGradL2Disk (diskD k (fun y => W y c)) ^ 2) =
        normHessL2Disk W ^ 2 := by
      rw [normHessL2Disk_vec_split hW, Fin.sum_univ_two,
        normHessL2Disk_sq_eq_grad_diskD (hWc 0), normHessL2Disk_sq_eq_grad_diskD (hWc 1)]
    rw [heq_g]; exact hW_hess_sq
  have heq_d3 : normD3L2Disk W ^ 2 = ∑ c : Fin 2, ∑ k : Fin 2, normHessL2Disk (diskD k (fun y => W y c)) ^ 2 := by
    rw [normD3L2Disk_vec_split hW, Fin.sum_univ_two,
      normD3L2Disk_sq_eq_hess (hWc 0), normD3L2Disk_sq_eq_hess (hWc 1)]
  rw [heq_d3]
  have hle : (∑ c : Fin 2, ∑ k : Fin 2, normHessL2Disk (diskD k (fun y => W y c)) ^ 2) ≤
      ∑ c : Fin 2, ∑ k : Fin 2, (3 * normL2Disk (lap2R (diskD k (fun y => W y c))) ^ 2 +
        8 * normGradL2Disk (angDeriv2 (diskD k (fun y => W y c))) ^ 2 +
        9 * normGradL2Disk (diskD k (fun y => W y c)) ^ 2) :=
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun k _ =>
      disk_hess_sq_le_lap_and_ang (diskD_contDiffOn (hWc c) k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ν)
  linarith [hmul, hsum_lapW, hsum_angW, hsum_gradW]

/-- 2D stationary disk Stokes `H³(D)` regularity:
for smooth `(W, p, S)` on `ClosedDisk` with `div2R W = 0`, `W|_{∂D} = 0`, and `-ν ΔW + ∇p = S`,
`ν * normH3Disk W ≤ diskStokesH3Const Lz hL HL * normH1Disk S`. -/
theorem disk_stokes_H3_le {Lz ν : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν)
    {W S : Space2 → Space2} {p : Space2 → ℝ}
    (hW : ContDiffOn ℝ ∞ W ClosedDisk) (hp : ContDiffOn ℝ ∞ p ClosedDisk) (hS : ContDiffOn ℝ ∞ S ClosedDisk)
    (hdiv : ∀ x ∈ Disk, div2R W x = 0) (hw : ∀ x : Space2, radSq2 x = 1 → W x = 0)
    (heq : ∀ x ∈ Disk, -(ν • mkSpace2 (lap2R (fun y => W y 0) x) (lap2R (fun y => W y 1) x)) + grad2R p x = S x) :
    ν * normH3Disk W ≤ diskStokesH3Const Lz hL HL * normH1Disk S := by
  set K := diskStokesConst Lz hL HL
  have hK1 : 1 ≤ K := diskStokesConst_ge_one Lz hL HL
  have hS1 : 0 ≤ normH1Disk S := Real.sqrt_nonneg _
  have hSL2_le : normL2Disk S ≤ normH1Disk S := normL2Disk_le_normH1Disk S
  have heq_cl : ∀ x ∈ Disk, ν • negLap2RVecClosed W x + grad2RClosed p x = S x := fun x hx => by
    rw [negLap2RVecClosed_eq hW hx, smul_neg, grad2RClosed_eq hx]
    exact heq x hx
  obtain ⟨hW_H2_L2, hgp_L2⟩ := disk_stokes_H2_and_gradP hL HL hν hW hp hS hdiv hw heq_cl
  have hW_H2 : ν * normH2Disk W ≤ K * normH1Disk S :=
    hW_H2_L2.trans (mul_le_mul_of_nonneg_left hSL2_le (by linarith))
  have hgp : normGradL2Disk p ≤ 3 * K * normH1Disk S :=
    hgp_L2.trans (mul_le_mul_of_nonneg_left hSL2_le (by linarith))
  have hW_H2_sq : ν ^ 2 * normH2Disk W ^ 2 ≤ K ^ 2 * normH1Disk S ^ 2 := by
    have hsq : (ν * normH2Disk W) ^ 2 ≤ (K * normH1Disk S) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hν.le (Real.sqrt_nonneg _)) hW_H2 2
    nlinarith
  obtain ⟨hgp_ang, hangW_hess_sq⟩ := disk_stokes_rot_bounds hL HL hν hW hp hS hdiv hw heq_cl hW_H2
  have hhessP_sq := disk_stokes_pressure_hess hK1 hW hp hS hdiv heq_cl hgp hgp_ang
  have hD3_sq := disk_stokes_D3_bound hν hK1 hW hp hS heq_cl hW_H2_sq hangW_hess_sq hhessP_sq
  apply le_of_sq_le_sq _ (mul_nonneg (diskStokesH3Const_pos Lz hL HL).le hS1)
  rw [mul_pow, mul_pow]
  unfold normH3Disk diskStokesH3Const
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [hW_H2_sq, hD3_sq, sq_nonneg (K * normH1Disk S)]

end PipePoiseuille
