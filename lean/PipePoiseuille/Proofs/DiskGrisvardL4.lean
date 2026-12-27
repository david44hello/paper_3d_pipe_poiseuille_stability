-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskAnalysis

/-!
# Elliptic and transport estimates on the disk

The Dirichlet Hessian estimate and the lower bound on the first eigenvalue
give the scalar H² estimate. The L⁴ bounds with and without zero trace yield
the L² advection estimate when the advecting velocity vanishes at the wall.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. 2D Grisvard `H²(D)` Identity for Scalar Dirichlet Functions (`.streak`) -/

private lemma partial2_comm {f : Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f Disk) {x : Space2} (hx : x ∈ Disk)
    (i j : Fin 2) : partial2 i (partial2 j f) x = partial2 j (partial2 i f) x := by
  have hcd : ContDiffAt ℝ (∞ : WithTop ℕ∞) f x := hf.contDiffAt (disk_isOpen.mem_nhds hx)
  have hcd2 : ContDiffAt ℝ (2 : ℕ) f x := hcd.of_le (by simp)
  have hsym := (hcd2.isSymmSndFDerivAt (by simp)).eq (basis2 i) (basis2 j)
  have h1 (a b : Fin 2) : partial2 a (partial2 b f) x = fderiv ℝ (fderiv ℝ f) x (basis2 a) (basis2 b) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hcd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).differentiableAt (by simp)
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (basis2 b)).hasFDerivAt.comp x hd.hasFDerivAt
    unfold partial2
    exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 a)) hclm.fderiv
  rw [h1 i j, h1 j i]
  exact hsym

/-- 2D Grisvard identity on the unit disk `D`: for smooth `φ : Space2 → ℝ` on `ClosedDisk` with
`φ|_{∂D} = 0`, `normHessL2Disk φ ≤ normL2Disk (lap2R φ)`. -/
theorem disk_hess_le_lap {φ : Space2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → φ x = 0) :
    normHessL2Disk φ ≤ normL2Disk (lap2R φ) := by
  -- Define classical 1st and 2nd derivatives continuous up to `ClosedDisk`
  let d1 (i : Fin 2) : Space2 → ℝ := fun x => fderivWithin ℝ φ ClosedDisk x (basis2 i)
  have hd1_sm (i : Fin 2) : ContDiffOn ℝ ∞ (d1 i) ClosedDisk :=
    (hφ.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd1_eq (i : Fin 2) (x : Space2) (hx : x ∈ Disk) : d1 i x = partial2 i φ x := by
    unfold d1 partial2
    exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))
  let d2 (i j : Fin 2) : Space2 → ℝ := fun x => fderivWithin ℝ (d1 j) ClosedDisk x (basis2 i)
  have hd2_sm (i j : Fin 2) : ContDiffOn ℝ ∞ (d2 i j) ClosedDisk :=
    ((hd1_sm j).fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd2_eq (i j : Fin 2) (x : Space2) (hx : x ∈ Disk) : d2 i j x = partial2 i (partial2 j φ) x := by
    have hev : d1 j =ᶠ[𝓝 x] partial2 j φ := by
      filter_upwards [disk_isOpen.mem_nhds hx] with y hy using hd1_eq j y hy
    change fderivWithin ℝ (d1 j) ClosedDisk x (basis2 i) = fderiv ℝ (partial2 j φ) x (basis2 i)
    rw [fderivWithin_of_mem_nhds (s := ClosedDisk) (f := d1 j)
      (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed), hev.fderiv_eq]
  -- Vector field `V = (d1 0 * d2 1 1 - d1 1 * d2 0 1, d1 1 * d2 0 0 - d1 0 * d2 0 1)`!
  let V : Space2 → Space2 := fun x =>
    mkSpace2 (d1 0 x * d2 1 1 x - d1 1 x * d2 0 1 x) (d1 1 x * d2 0 0 x - d1 0 x * d2 0 1 x)
  have hV_sm : ContDiffOn ℝ ∞ V ClosedDisk := by
    have he : V = fun x => (d1 0 x * d2 1 1 x - d1 1 x * d2 0 1 x) • basis2 0 +
        (d1 1 x * d2 0 0 x - d1 0 x * d2 0 1 x) • basis2 1 := by
      funext x; ext i; fin_cases i <;> simp [V, mkSpace2, basis2]
    rw [he]
    exact (((hd1_sm 0).mul (hd2_sm 1 1) |>.sub ((hd1_sm 1).mul (hd2_sm 0 1))).smul contDiffOn_const).add
      ((((hd1_sm 1).mul (hd2_sm 0 0)).sub ((hd1_sm 0).mul (hd2_sm 0 1))).smul contDiffOn_const)
  -- Show `div2R V x = (lap2R φ x)^2 - ∑_{i,j} (d2 i j x)^2` on `Disk`!
  have hdiv_eq : ∀ x ∈ Disk, div2R V x =
      lap2R φ x ^ 2 - (d2 0 0 x ^ 2 + d2 0 1 x ^ 2 + d2 1 0 x ^ 2 + d2 1 1 x ^ 2) := by
    intro x hx
    have hopen := disk_isOpen.mem_nhds hx
    have hφ_o := hφ.mono disk_sub_closed
    have hsym01 : d2 0 1 x = d2 1 0 x := by rw [hd2_eq 0 1 x hx, hd2_eq 1 0 x hx]; exact partial2_comm hφ_o hx 0 1
    -- Third-order Clairaut symmetry `∂_0 (d2 1 1) = ∂_1 (d2 0 1)` and `∂_1 (d2 0 0) = ∂_0 (d2 0 1)`!
    have hd1_o (i : Fin 2) : ContDiffOn ℝ ∞ (d1 i) Disk := (hd1_sm i).mono disk_sub_closed
    have hd2_o (i j : Fin 2) : ContDiffOn ℝ ∞ (d2 i j) Disk := (hd2_sm i j).mono disk_sub_closed
    have hsym3a : partial2 0 (d2 1 1) x = partial2 1 (d2 0 1) x := by
      have he1 : d2 1 1 =ᶠ[𝓝 x] partial2 1 (d1 1) := by
        filter_upwards [hopen] with y hy
        unfold d2 partial2
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 1))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
      have he2 : d2 0 1 =ᶠ[𝓝 x] partial2 0 (d1 1) := by
        filter_upwards [hopen] with y hy
        unfold d2 partial2
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 0))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
      unfold partial2; rw [he1.fderiv_eq, he2.fderiv_eq]
      exact partial2_comm (hd1_o 1) hx 0 1
    have hsym3b : partial2 1 (d2 0 0) x = partial2 0 (d2 0 1) x := by
      have he1 : d2 0 0 =ᶠ[𝓝 x] partial2 0 (d1 0) := by
        filter_upwards [hopen] with y hy
        unfold d2 partial2
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 0))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
      have he2 : d2 0 1 =ᶠ[𝓝 x] partial2 1 (d1 0) := by
        filter_upwards [hopen] with y hy
        rw [hd2_eq 0 1 y hy, partial2_comm hφ_o hy 0 1, ← hd2_eq 1 0 y hy]
        unfold d2 partial2
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 1))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
      unfold partial2; rw [he1.fderiv_eq, he2.fderiv_eq]
      exact partial2_comm (hd1_o 0) hx 1 0
    have hd_d1 (i j : Fin 2) : partial2 i (d1 j) x = d2 i j x := by
      unfold d2 partial2
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset hopen disk_sub_closed)).symm
    have ha (i : Fin 2) : DifferentiableAt ℝ (d1 i) x := ((hd1_o i).contDiffAt hopen).differentiableAt (by simp)
    have hb (i j : Fin 2) : DifferentiableAt ℝ (d2 i j) x := ((hd2_o i j).contDiffAt hopen).differentiableAt (by simp)
    have hV0 : partial2 0 (fun y => V y 0) x =
        d2 0 0 x * d2 1 1 x + d1 0 x * partial2 0 (d2 1 1) x -
        (d2 0 1 x * d2 0 1 x + d1 1 x * partial2 0 (d2 0 1) x) := by
      have he : (fun y => V y 0) = fun y => d1 0 y * d2 1 1 y - d1 1 y * d2 0 1 y := by funext y; simp [V, mkSpace2]
      rw [he]
      change fderiv ℝ (fun y => d1 0 y * d2 1 1 y - d1 1 y * d2 0 1 y) x (basis2 0) = _
      have hf1 := ((ha 0).hasFDerivAt.fun_mul (hb 1 1).hasFDerivAt).fun_sub ((ha 1).hasFDerivAt.fun_mul (hb 0 1).hasFDerivAt)
      rw [hf1.fderiv]
      simp only [ContinuousLinearMap.sub_apply, add_apply, smul_apply, smul_eq_mul]
      change d1 0 x * partial2 0 (d2 1 1) x + d2 1 1 x * partial2 0 (d1 0) x -
        (d1 1 x * partial2 0 (d2 0 1) x + d2 0 1 x * partial2 0 (d1 1) x) = _
      rw [hd_d1 0 0, hd_d1 0 1]; ring
    have hV1 : partial2 1 (fun y => V y 1) x =
        d2 1 1 x * d2 0 0 x + d1 1 x * partial2 1 (d2 0 0) x -
        (d2 1 0 x * d2 0 1 x + d1 0 x * partial2 1 (d2 0 1) x) := by
      have he : (fun y => V y 1) = fun y => d1 1 y * d2 0 0 y - d1 0 y * d2 0 1 y := by funext y; simp [V, mkSpace2]
      rw [he]
      change fderiv ℝ (fun y => d1 1 y * d2 0 0 y - d1 0 y * d2 0 1 y) x (basis2 1) = _
      have hf1 := ((ha 1).hasFDerivAt.fun_mul (hb 0 0).hasFDerivAt).fun_sub ((ha 0).hasFDerivAt.fun_mul (hb 0 1).hasFDerivAt)
      rw [hf1.fderiv]
      simp only [ContinuousLinearMap.sub_apply, add_apply, smul_apply, smul_eq_mul]
      change d1 1 x * partial2 1 (d2 0 0) x + d2 0 0 x * partial2 1 (d1 1) x -
        (d1 0 x * partial2 1 (d2 0 1) x + d2 0 1 x * partial2 1 (d1 0) x) = _
      rw [hd_d1 1 1, hd_d1 1 0]; ring
    unfold div2R lap2R
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hV0, hV1, ← hd2_eq 0 0 x hx, ← hd2_eq 1 1 x hx, hsym3a, hsym3b, hsym01]
    ring
  -- Show the boundary flux `cos θ * V(1, θ)_0 + sin θ * V(1, θ)_1 = (∂_r φ(1, θ))² ≥ 0`!
  have hflux_nn : ∀ θ : ℝ, 0 ≤ Real.cos θ * V (diskPt 1 θ) 0 + Real.sin θ * V (diskPt 1 θ) 1 := by
    intro θ
    -- Differentiate `g(s) = φ(cos s, sin s) = 0` twice along the unit circle!
    let c : ℝ → Space2 := fun s => diskPt 1 s
    have hc_maps : MapsTo c univ ClosedDisk := fun s _ => by
      change (1 * Real.cos s) ^ 2 + (1 * Real.sin s) ^ 2 ≤ 1; nlinarith [Real.sin_sq_add_cos_sq s]
    have hc_der (s : ℝ) : HasDerivAt c ((-Real.sin s) • basis2 0 + Real.cos s • basis2 1) s := by
      have he : c = fun s : ℝ => Real.cos s • basis2 0 + Real.sin s • basis2 1 := by
        funext s; ext i; fin_cases i <;> simp [c, diskPt, mkSpace2, basis2]
      rw [he]
      exact ((Real.hasDerivAt_cos s).smul_const (basis2 0)).add ((Real.hasDerivAt_sin s).smul_const (basis2 1))
    have hc_der2 (s : ℝ) : HasDerivAt (fun t => (-Real.sin t) • basis2 0 + Real.cos t • basis2 1)
        ((-Real.cos s) • basis2 0 + (-Real.sin s) • basis2 1) s :=
      ((Real.hasDerivAt_sin s).neg.smul_const (basis2 0)).add ((Real.hasDerivAt_cos s).smul_const (basis2 1))
    have hcomp_der {f : Space2 → ℝ} (hf : ContDiffOn ℝ ∞ f ClosedDisk) (s : ℝ) :
        HasDerivAt (fun t => f (c t))
          ((-Real.sin s) * fderivWithin ℝ f ClosedDisk (c s) (basis2 0) +
           Real.cos s * fderivWithin ℝ f ClosedDisk (c s) (basis2 1)) s := by
      have hfd : HasFDerivWithinAt f (fderivWithin ℝ f ClosedDisk (c s)) ClosedDisk (c s) :=
        (hf.differentiableOn (by simp) (c s) (hc_maps (mem_univ s))).hasFDerivWithinAt
      have h1 := hfd.comp_hasDerivWithinAt s ((hc_der s).hasDerivWithinAt (s := univ)) (fun t _ => hc_maps (mem_univ t))
      rw [hasDerivWithinAt_univ] at h1
      refine h1.congr_deriv ?_
      simp only [map_add, map_smul, smul_eq_mul]
    have hg0 : (fun s => φ (c s)) = fun _ => (0 : ℝ) := funext fun s =>
      hw (c s) (by change (1 * Real.cos s) ^ 2 + (1 * Real.sin s) ^ 2 = 1; nlinarith [Real.sin_sq_add_cos_sq s])
    have hg1_zero : ∀ s : ℝ, (-Real.sin s) * d1 0 (c s) + Real.cos s * d1 1 (c s) = 0 := fun s => by
      have h1 := hcomp_der hφ s
      have h2 : HasDerivAt (fun t => φ (c t)) 0 s := by rw [hg0]; exact hasDerivAt_const s (0 : ℝ)
      exact h1.unique h2
    -- Differentiate `hg1_zero` once more at `s = θ`!
    have hder_g1 : HasDerivAt (fun s => (-Real.sin s) * d1 0 (c s) + Real.cos s * d1 1 (c s))
        ((-Real.cos θ) * d1 0 (c θ) + (-Real.sin θ) * ((-Real.sin θ) * d2 0 0 (c θ) + Real.cos θ * d2 1 0 (c θ)) +
         ((-Real.sin θ) * d1 1 (c θ) + Real.cos θ * ((-Real.sin θ) * d2 0 1 (c θ) + Real.cos θ * d2 1 1 (c θ)))) θ := by
      have h0 := ((Real.hasDerivAt_sin θ).neg).fun_mul (hcomp_der (hd1_sm 0) θ)
      have h1 := (Real.hasDerivAt_cos θ).fun_mul (hcomp_der (hd1_sm 1) θ)
      refine (h0.fun_add h1).congr_deriv ?_; simp only [Pi.neg_apply]; ring
    have hder_g1_zero : HasDerivAt (fun s => (-Real.sin s) * d1 0 (c s) + Real.cos s * d1 1 (c s)) 0 θ := by
      have he : (fun s => (-Real.sin s) * d1 0 (c s) + Real.cos s * d1 1 (c s)) = fun _ => (0 : ℝ) :=
        funext hg1_zero
      rw [he]; exact hasDerivAt_const θ (0 : ℝ)
    have hg2 := hder_g1.unique hder_g1_zero
    -- Also `d2 0 1 (c θ) = d2 1 0 (c θ)` by continuity from `Disk`!
    have hsym_bdry : d2 0 1 (c θ) = d2 1 0 (c θ) := by
      have hlim (i j : Fin 2) : Tendsto (fun n : ℕ => d2 i j (diskPt (1 - ((n : ℝ) + 2)⁻¹) θ)) atTop (𝓝 (d2 i j (c θ))) := by
        have hseq : Tendsto (fun n : ℕ => diskPt (1 - ((n : ℝ) + 2)⁻¹) θ) atTop (𝓝[ClosedDisk] (c θ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun n => ?_)
          · have hc_r : Continuous (fun r : ℝ => diskPt r θ) := by
              have he : (fun r : ℝ => diskPt r θ) = fun r => r • (Real.cos θ • basis2 0 + Real.sin θ • basis2 1) := by
                funext r; ext k; fin_cases k <;> simp [diskPt, mkSpace2, basis2]
              rw [he]; fun_prop
            have ht : Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            rw [sub_zero] at ht
            exact hc_r.continuousAt.tendsto.comp ht
          · change ((1 - ((n : ℝ) + 2)⁻¹) * Real.cos θ) ^ 2 + ((1 - ((n : ℝ) + 2)⁻¹) * Real.sin θ) ^ 2 ≤ 1
            have h1 : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹ := by
              have : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              linarith
            have h2 : 1 - ((n : ℝ) + 2)⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)]
            have hsq : ((1 - ((n : ℝ) + 2)⁻¹) * Real.cos θ) ^ 2 + ((1 - ((n : ℝ) + 2)⁻¹) * Real.sin θ) ^ 2 =
                (1 - ((n : ℝ) + 2)⁻¹) ^ 2 := by linear_combination (1 - ((n : ℝ) + 2)⁻¹) ^ 2 * Real.sin_sq_add_cos_sq θ
            rw [hsq]; nlinarith
        exact ((hd2_sm i j).continuousOn (c θ) (hc_maps (mem_univ θ))).tendsto.comp hseq
      have heq_n : ∀ n : ℕ, d2 0 1 (diskPt (1 - ((n : ℝ) + 2)⁻¹) θ) = d2 1 0 (diskPt (1 - ((n : ℝ) + 2)⁻¹) θ) := by
        intro n
        have hmem : diskPt (1 - ((n : ℝ) + 2)⁻¹) θ ∈ Disk := by
          change ((1 - ((n : ℝ) + 2)⁻¹) * Real.cos θ) ^ 2 + ((1 - ((n : ℝ) + 2)⁻¹) * Real.sin θ) ^ 2 < 1
          have h0 : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
          have h1 : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hsq : ((1 - ((n : ℝ) + 2)⁻¹) * Real.cos θ) ^ 2 + ((1 - ((n : ℝ) + 2)⁻¹) * Real.sin θ) ^ 2 =
              (1 - ((n : ℝ) + 2)⁻¹) ^ 2 := by linear_combination (1 - ((n : ℝ) + 2)⁻¹) ^ 2 * Real.sin_sq_add_cos_sq θ
          rw [hsq]; nlinarith
        rw [hd2_eq 0 1 _ hmem, hd2_eq 1 0 _ hmem]
        exact partial2_comm (hφ.mono disk_sub_closed) hmem 0 1
      exact tendsto_nhds_unique (hlim 0 1) ((hlim 1 0).congr fun n => (heq_n n).symm)
    let pr := Real.cos θ * d1 0 (c θ) + Real.sin θ * d1 1 (c θ)
    have hsc := Real.sin_sq_add_cos_sq θ
    have hd10 : d1 0 (c θ) = Real.cos θ * pr := by
      dsimp only [pr]; linear_combination -Real.sin θ * hg1_zero θ + d1 0 (c θ) * (-hsc)
    have hd11 : d1 1 (c θ) = Real.sin θ * pr := by
      dsimp only [pr]; linear_combination Real.cos θ * hg1_zero θ + d1 1 (c θ) * (-hsc)
    have hflux_eq' : Real.cos θ * V (c θ) 0 + Real.sin θ * V (c θ) 1 = pr ^ 2 := by
      simp only [V, mkSpace2, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hd10, hd11]
      dsimp only [pr] at hg2 ⊢
      linear_combination pr * hg2 - pr * Real.cos θ * Real.sin θ * hsym_bdry
    change 0 ≤ Real.cos θ * V (c θ) 0 + Real.sin θ * V (c θ) 1
    rw [hflux_eq']; exact sq_nonneg pr
  -- Conclude `0 ≤ ∫_D ((lap2R φ)^2 - |∇² φ|^2)`!
  have hdiv_nn : 0 ≤ ∫ x in Disk, div2R V x := by
    rw [disk_div_theorem hV_sm]
    exact setIntegral_nonneg measurableSet_Ioo fun θ _ => hflux_nn θ
  have hlap_m : MemLp (lap2R φ) 2 diskMeasure := by
    let lap_cl : Space2 → ℝ := fun x => d2 0 0 x + d2 1 1 x
    have hlc : ContinuousOn lap_cl ClosedDisk := (hd2_sm 0 0).continuousOn.add (hd2_sm 1 1).continuousOn
    refine (disk_memLp_two hlc).ae_eq ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    unfold lap_cl lap2R; rw [Fin.sum_univ_two, hd2_eq 0 0 x hx, hd2_eq 1 1 x hx]
  have hhess_eq : normHessL2Disk φ ^ 2 = ∫ x in Disk, (d2 0 0 x ^ 2 + d2 0 1 x ^ 2 + d2 1 0 x ^ 2 + d2 1 1 x ^ 2) := by
    unfold normHessL2Disk
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hwd2 (i j : Fin 2) : weakDerivDisk i (weakDerivDisk j φ) =ᵐ[diskMeasure] d2 i j := by
      have hwk1 := disk_classical_weakDeriv hφ j
      have hwk2 := disk_classical_weakDeriv (hd1_sm j) i
      have hae1 : d1 j =ᵐ[diskMeasure] weakDerivDisk j φ := by
        filter_upwards [disk_weakDeriv_eq_ae hφ j, ae_restrict_mem disk_isOpen.measurableSet] with x h1 hx
        rw [h1, hd1_eq j x hx]
      have hae2 : partial2 i (d1 j) =ᵐ[diskMeasure] d2 i j := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
        unfold d2 partial2
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed)).symm
      have hwk2' : HasWeakDerivDisk i (weakDerivDisk j φ) (d2 i j) := by
        refine ⟨hwk2.1.ae_eq hae1, hwk2.2.1.ae_eq hae2, fun ψ hψ => ?_⟩
        have h1 := hwk2.2.2 ψ hψ
        have hL : ∫ x in Disk, partial2 i ψ x • weakDerivDisk j φ x = ∫ x in Disk, partial2 i ψ x • d1 j x :=
          integral_congr_ae (hae1.mono fun x hx => by dsimp only; rw [hx])
        have hR : ∫ x in Disk, ψ x • d2 i j x = ∫ x in Disk, ψ x • partial2 i (d1 j) x :=
          integral_congr_ae (hae2.mono fun x hx => by dsimp only; rw [hx])
        rw [hL, hR]; exact h1
      have hex : ∃ g, HasWeakDerivDisk i (weakDerivDisk j φ) g := ⟨_, hwk2'⟩
      have hspec : HasWeakDerivDisk i (weakDerivDisk j φ) (weakDerivDisk i (weakDerivDisk j φ)) := by
        change HasWeakDerivDisk i (weakDerivDisk j φ)
          (if h : ∃ g, HasWeakDerivDisk i (weakDerivDisk j φ) g then Classical.choose h else 0)
        rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact disk_weak_unique hspec hwk2'
    have hterm (i j : Fin 2) : normL2Disk (weakDerivDisk i (weakDerivDisk j φ)) ^ 2 = ∫ x in Disk, d2 i j x ^ 2 := by
      rw [normL2Disk_congr_ae (hwd2 i j), normL2Disk_sq_eq_integral (disk_memLp_two (hd2_sm i j).continuousOn)]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by simp [Real.norm_eq_abs]
    simp only [Fin.sum_univ_two, hterm]
    have hi (i j : Fin 2) : Integrable (fun x => d2 i j x ^ 2) diskMeasure :=
      continuous_disk_integrable ((hd2_sm i j).continuousOn.pow 2)
    have hadd1 := integral_add (((hi 0 0).add (hi 0 1)).add (hi 1 0)) (hi 1 1)
    have hadd2 := integral_add ((hi 0 0).add (hi 0 1)) (hi 1 0)
    have hadd3 := integral_add (hi 0 0) (hi 0 1)
    dsimp only [Pi.add_apply] at hadd1 hadd2 hadd3
    have hrhs : (∫ x, (d2 0 0 x ^ 2 + d2 0 1 x ^ 2 + d2 1 0 x ^ 2 + d2 1 1 x ^ 2) ∂diskMeasure) =
        ((∫ x in Disk, d2 0 0 x ^ 2) + ∫ x in Disk, d2 0 1 x ^ 2) +
        (∫ x in Disk, d2 1 0 x ^ 2) + ∫ x in Disk, d2 1 1 x ^ 2 :=
      hadd1.trans (by rw [hadd2, hadd3]; rfl)
    change _ = ∫ x, (d2 0 0 x ^ 2 + d2 0 1 x ^ 2 + d2 1 0 x ^ 2 + d2 1 1 x ^ 2) ∂diskMeasure
    rw [hrhs]; ring
  have hlap_eq : normL2Disk (lap2R φ) ^ 2 = ∫ x in Disk, lap2R φ x ^ 2 := by
    rw [normL2Disk_sq_eq_integral hlap_m]
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun x _ => by simp [Real.norm_eq_abs]
  have hi_lap : Integrable (fun x => lap2R φ x ^ 2) diskMeasure :=
    (memLp_two_iff_integrable_sq_norm hlap_m.aestronglyMeasurable).mp hlap_m |>.congr
      (ae_of_all _ fun x => by simp [Real.norm_eq_abs])
  have hi_hess : Integrable (fun x => d2 0 0 x ^ 2 + d2 0 1 x ^ 2 + d2 1 0 x ^ 2 + d2 1 1 x ^ 2) diskMeasure :=
    (((continuous_disk_integrable ((hd2_sm 0 0).continuousOn.pow 2)).add
      (continuous_disk_integrable ((hd2_sm 0 1).continuousOn.pow 2))).add
      (continuous_disk_integrable ((hd2_sm 1 0).continuousOn.pow 2))).add
      (continuous_disk_integrable ((hd2_sm 1 1).continuousOn.pow 2))
  have hdiff_nn : 0 ≤ normL2Disk (lap2R φ) ^ 2 - normHessL2Disk φ ^ 2 := by
    rw [hlap_eq, hhess_eq]
    change 0 ≤ (∫ x, lap2R φ x ^ 2 ∂diskMeasure) - ∫ x, (d2 0 0 x ^ 2 + d2 0 1 x ^ 2 + d2 1 0 x ^ 2 + d2 1 1 x ^ 2) ∂diskMeasure
    rw [← integral_sub hi_lap hi_hess]
    exact hdiv_nn.trans_eq (setIntegral_congr_fun disk_isOpen.measurableSet hdiv_eq)
  apply le_of_sq_le_sq _ (show 0 ≤ normL2Disk (lap2R φ) from ENNReal.toReal_nonneg)
  linarith only [hdiff_nn]

/-- Full `H²(D)` elliptic regularity for scalar Dirichlet functions on `D`:
`normH2Disk φ ≤ √3 * normL2Disk (lap2R φ)`. -/
theorem disk_H2_le_sqrt3_lap {φ : Space2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → φ x = 0) (hlam : 1 ≤ lambda1Disk) :
    normH2Disk φ ≤ Real.sqrt 3 * normL2Disk (lap2R φ) := by
  have hpoin := disk_poincare_scalar hφ hw
  have hL2_le_G : normL2Disk φ ≤ normGradL2Disk φ := by
    apply le_of_sq_le_sq _ (show 0 ≤ normGradL2Disk φ from Real.sqrt_nonneg _)
    nlinarith [hpoin, sq_nonneg (normL2Disk φ)]
  have hG_le_lap : normGradL2Disk φ ≤ normL2Disk (lap2R φ) := by
    have hwork := disk_lap_work_zero_scalar hφ hw
    have hlap_m : MemLp (lap2R φ) 2 diskMeasure := by
      let d1 (i : Fin 2) : Space2 → ℝ := fun x => fderivWithin ℝ φ ClosedDisk x (basis2 i)
      let d2 (i : Fin 2) : Space2 → ℝ := fun x => fderivWithin ℝ (d1 i) ClosedDisk x (basis2 i)
      have hc : ContinuousOn (fun x => d2 0 x + d2 1 x) ClosedDisk :=
        ((((hφ.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).fderivWithin
          closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn.add
        ((((hφ.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).fderivWithin
          closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
      refine (disk_memLp_two hc).ae_eq ?_
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      unfold lap2R; rw [Fin.sum_univ_two]
      have h1 (i : Fin 2) : d2 i x = partial2 i (partial2 i φ) x := by
        have hev : d1 i =ᶠ[𝓝 x] partial2 i φ := by
          filter_upwards [disk_isOpen.mem_nhds hx] with y hy
          exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
            (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
        change fderivWithin ℝ (d1 i) ClosedDisk x (basis2 i) = fderiv ℝ (partial2 i φ) x (basis2 i)
        rw [fderivWithin_of_mem_nhds (s := ClosedDisk) (f := d1 i)
          (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed), hev.fderiv_eq]
      rw [h1 0, h1 1]
    have hφ_m := disk_memLp_two hφ.continuousOn
    have hcs := abs_real_inner_le_norm (hlap_m.toLp _) (hφ_m.toLp _)
    have hin : inner ℝ (hlap_m.toLp (lap2R φ)) (hφ_m.toLp φ) = ∫ x in Disk, lap2R φ x * φ x := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hlap_m.coeFn_toLp, hφ_m.coeFn_toLp] with x h1 h2
      rw [h1, h2, Real.inner_apply, mul_comm]
    rw [hin, hwork, abs_neg, abs_of_nonneg (sq_nonneg _), Lp.norm_toLp _ hlap_m, Lp.norm_toLp _ hφ_m] at hcs
    have hsq : normGradL2Disk φ ^ 2 ≤ normL2Disk (lap2R φ) * normGradL2Disk φ :=
      hcs.trans (mul_le_mul_of_nonneg_left hL2_le_G ENNReal.toReal_nonneg)
    rcases (show 0 ≤ normGradL2Disk φ from Real.sqrt_nonneg _).eq_or_lt with h0 | hpos
    · rw [← h0]; exact ENNReal.toReal_nonneg
    · exact le_of_mul_le_mul_right (by nlinarith [hsq]) hpos
  have hhess := disk_hess_le_lap hφ hw
  apply le_of_sq_le_sq _ (show 0 ≤ Real.sqrt 3 * normL2Disk (lap2R φ) from mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  have hH2 : normH2Disk φ ^ 2 = normL2Disk φ ^ 2 + normGradL2Disk φ ^ 2 + normHessL2Disk φ ^ 2 := by
    unfold normH2Disk normH1Disk; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [hH2, mul_pow, Real.sq_sqrt (by norm_num)]
  have h1 : normL2Disk φ ^ 2 ≤ normL2Disk (lap2R φ) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg (hL2_le_G.trans hG_le_lap) 2
  have h2 : normGradL2Disk φ ^ 2 ≤ normL2Disk (lap2R φ) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hG_le_lap 2
  have h3 : normHessL2Disk φ ^ 2 ≤ normL2Disk (lap2R φ) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hhess 2
  linarith

/-! ## 2. 2D Disk Ladyzhenskaya `L⁴(D)` Inequalities (with and without zero BC) -/

private def plane2Equiv : ℝ × ℝ ≃ᵐ Space2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma plane2_preserving : MeasurePreserving plane2Equiv volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _).comp
    (volume_preserving_finTwoArrow ℝ).symm

/-- Zero-BC 2D Ladyzhenskaya on `Disk`: `∫_D ‖f‖⁴ ≤ 4 * ‖f‖_{L²(D)}² * ‖∇ f‖_{L²(D)}²`. -/
theorem disk_L4_zero {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk)
    (hw : ∀ x : Space2, radSq2 x = 1 → f x = 0) :
    ∫ x in Disk, ‖f x‖ ^ 4 ≤ 4 * normL2Disk f ^ 2 * normGradL2Disk f ^ 2 := by
  let I := Ioo (-1 : ℝ) 1
  let μ0 : Measure ℝ := volume.restrict I
  haveI : IsFiniteMeasure μ0 := ⟨by simp [μ0, I]⟩
  let g : Space2 → ℝ := fun x => ‖f x‖ ^ 2
  have hg_sm : ContDiffOn ℝ ∞ g ClosedDisk := by
    have he : g = fun x => inner ℝ (f x) (f x) := funext fun x => (real_inner_self_eq_norm_sq _).symm
    rw [he]; exact hf.inner ℝ hf
  have hdg_le (i : Fin 2) : ∀ x ∈ Disk, |partial2 i g x| ≤ 2 * ‖f x‖ * ‖partial2 i f x‖ := by
    intro x hx
    have hfd := ((hf.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have he : g = fun y => inner ℝ (f y) (f y) := funext fun y => (real_inner_self_eq_norm_sq _).symm
    have hder : partial2 i g x = 2 * inner ℝ (f x) (partial2 i f x) := by
      unfold partial2; rw [he]
      have h1 : HasFDerivAt (fun y => inner ℝ (f y) (f y))
          (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x)) x := by
        have hi := hfd.hasFDerivAt.inner ℝ hfd.hasFDerivAt
        refine hi.congr_fderiv ?_; ext v; simp [real_inner_comm]; ring
      rw [h1.fderiv]; simp [innerSL_apply_apply]
    rw [hder, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |inner ℝ (f x) (partial2 i f x)|
        ≤ 2 * (‖f x‖ * ‖partial2 i f x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ = 2 * ‖f x‖ * ‖partial2 i f x‖ := by ring
  let dE (i : Fin 2) : Space2 → ℝ := fun x => if x ∈ Disk then |partial2 i g x| else 0
  have hpre_sub : plane2Equiv ⁻¹' Disk ⊆ I ×ˢ I := by
    intro p hp
    have h01 : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
      ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
  have hbox_int (φ : Space2 → ℝ) (hφ : Integrable φ diskMeasure) :
      Integrable (fun p : ℝ × ℝ => if plane2Equiv p ∈ Disk then φ (plane2Equiv p) else 0) (μ0.prod μ0) ∧
      (∫ p, (if plane2Equiv p ∈ Disk then φ (plane2Equiv p) else 0) ∂(μ0.prod μ0)) = ∫ x in Disk, φ x := by
    have hprod : μ0.prod μ0 = volume.restrict (I ×ˢ I) := by simp only [μ0, Measure.prod_restrict]; rfl
    have hind : Integrable (Disk.indicator φ) volume := (integrable_indicator_iff disk_isOpen.measurableSet).mpr hφ
    have hcomp := (plane2_preserving.integrable_comp hind.aestronglyMeasurable).mpr hind
    have hmatch : ∀ᵐ p ∂(μ0.prod μ0),
        (Disk.indicator φ ∘ plane2Equiv) p = if plane2Equiv p ∈ Disk then φ (plane2Equiv p) else 0 := by
      refine ae_of_all _ fun p => ?_
      dsimp only [Function.comp_apply]
      by_cases hd : plane2Equiv p ∈ Disk
      · rw [indicator_of_mem hd, ite_eq_left hd]
      · rw [indicator_of_notMem hd, ite_eq_right hd]
    refine ⟨(hcomp.mono_measure (by rw [hprod]; exact Measure.restrict_le_self)).congr hmatch, ?_⟩
    rw [← integral_congr_ae hmatch, hprod]
    have hsub_ind : (I ×ˢ I).indicator (Disk.indicator φ ∘ plane2Equiv) = (Disk.indicator φ ∘ plane2Equiv) := by
      funext p; by_cases hp : p ∈ I ×ˢ I
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp]; dsimp only [Function.comp_apply]
        rw [indicator_of_notMem (show plane2Equiv p ∉ Disk from fun h => hp (hpre_sub h))]
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), hsub_ind]
    exact (plane2_preserving.integral_comp plane2Equiv.measurableEmbedding (Disk.indicator φ)).trans
      (integral_indicator disk_isOpen.measurableSet)
  have hd_int (i : Fin 2) : Integrable (fun x => |partial2 i g x|) diskMeasure := by
    let di : Space2 → ℝ := fun x => |fderivWithin ℝ g ClosedDisk x (basis2 i)|
    have hc : ContinuousOn di ClosedDisk :=
      (((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).abs
    refine (continuous_disk_integrable hc).congr ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    dsimp only [di]; congr 1
    exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))
  obtain ⟨hI4, hE4⟩ := hbox_int (fun x => ‖f x‖ ^ 4) (continuous_disk_integrable (hf.continuousOn.norm.pow 4))
  obtain ⟨hId0, hEd0⟩ := hbox_int (fun x => |partial2 0 g x|) (hd_int 0)
  obtain ⟨hId1, hEd1⟩ := hbox_int (fun x => |partial2 1 g x|) (hd_int 1)
  let F0 : ℝ → ℝ := fun x1 => ∫ x0 in I, dE 0 (mkSpace2 x0 x1)
  let F1 : ℝ → ℝ := fun x0 => ∫ x1 in I, dE 1 (mkSpace2 x0 x1)
  have hF0_int : Integrable F0 μ0 := hId0.integral_prod_right
  have hF1_int : Integrable F1 μ0 := hId1.integral_prod_left
  have hprod_int : Integrable (fun p : ℝ × ℝ => F1 p.1 * F0 p.2) (μ0.prod μ0) := hF1_int.mul_prod hF0_int
  -- Pointwise 2D bound: `‖f(x0, x1)‖⁴ ≤ F1(x0) * F0(x1)`!
  have hpt : ∀ᵐ p ∂(μ0.prod μ0),
      (if plane2Equiv p ∈ Disk then ‖f (plane2Equiv p)‖ ^ 4 else 0) ≤ F1 p.1 * F0 p.2 := by
    refine ae_of_all _ fun ⟨x0, x1⟩ => ?_
    by_cases hd : mkSpace2 x0 x1 ∈ Disk
    · have hd' : x0 ^ 2 + x1 ^ 2 < 1 := by simpa [Disk, mkSpace2] using hd
      have h0 : g (mkSpace2 x0 x1) ≤ F0 x1 := by
        let a := Real.sqrt (1 - x1 ^ 2)
        have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
        have ha_sq : a ^ 2 = 1 - x1 ^ 2 := Real.sq_sqrt (by nlinarith [hd', sq_nonneg x0])
        have hpc : Continuous (fun s : ℝ => mkSpace2 s x1) := by
          have he : (fun s : ℝ => mkSpace2 s x1) = fun s => s • basis2 0 + x1 • basis2 1 := by
            funext s; ext c; fin_cases c <;> simp [mkSpace2, basis2]
          rw [he]; fun_prop
        have hftc : |g (mkSpace2 x0 x1)| ≤ ∫ s in Ioo (-a) a, |partial2 0 g (mkSpace2 s x1)| :=
          abs_le_integral_deriv_of_zero_left (by nlinarith [Real.sqrt_nonneg (1 - x1 ^ 2)] : -a ≤ a)
          (hg_sm.continuousOn.comp hpc.continuousOn fun s hs => by change s ^ 2 + x1 ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq])
          (by dsimp only [Function.comp_apply, g]; rw [hw _ (by change (-a) ^ 2 + x1 ^ 2 = 1; nlinarith [ha_sq])]; simp)
          (fun s hs => by
            have hm : mkSpace2 s x1 ∈ Disk := by change s ^ 2 + x1 ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
            have hfd := ((hg_sm.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hm)).differentiableAt (by simp)
            have hp : HasDerivAt (fun t => mkSpace2 t x1) (basis2 0) s := by
              have he : (fun t => mkSpace2 t x1) = fun t => mkSpace2 0 x1 + t • basis2 0 := by
                funext t; ext c; fin_cases c <;> simp [mkSpace2, basis2]
              rw [he]; simpa [one_smul] using ((hasDerivAt_id' s).smul_const (basis2 0)).const_add (mkSpace2 0 x1)
            exact hfd.hasFDerivAt.comp_hasDerivAt s hp)
          (by
            let d0c : Space2 → ℝ := fun y => fderivWithin ℝ g ClosedDisk y (basis2 0)
            have hc : ContinuousOn d0c ClosedDisk :=
              ((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
            refine ((hc.comp hpc.continuousOn fun s hs => by
              change s ^ 2 + x1 ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq]).integrableOn_compact isCompact_Icc).mono_set
              Ioo_subset_Icc_self |>.congr_fun (fun s hs => ?_) measurableSet_Ioo
            have hm : mkSpace2 s x1 ∈ Disk := by change s ^ 2 + x1 ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
            exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 0))
              (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hm) disk_sub_closed)))
          ⟨by nlinarith [ha_nn, ha_sq, hd'], by nlinarith [ha_nn, ha_sq, hd']⟩
        rw [abs_of_nonneg (sq_nonneg _)] at hftc
        refine hftc.trans ?_
        have hsub : Ioo (-a) a ⊆ I := by
          have ha1 : a ≤ 1 := by rw [Real.sqrt_le_one]; linarith [sq_nonneg x1]
          exact Ioo_subset_Ioo (neg_le_neg ha1) ha1
        have hI_int : IntegrableOn (fun s => dE 0 (mkSpace2 s x1)) I := by
          let d0c : Space2 → ℝ := fun y => |fderivWithin ℝ g ClosedDisk y (basis2 0)|
          have hc : ContinuousOn d0c ClosedDisk :=
            (((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).abs
          have hi_a : IntegrableOn (fun s => dE 0 (mkSpace2 s x1)) (Ioo (-a) a) :=
            ((hc.comp hpc.continuousOn fun s hs => by
              change s ^ 2 + x1 ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq]).integrableOn_compact isCompact_Icc).mono_set
              Ioo_subset_Icc_self |>.congr_fun (fun s hs => by
                have hm : mkSpace2 s x1 ∈ Disk := by change s ^ 2 + x1 ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
                dsimp only [Function.comp_apply, d0c, dE]; rw [ite_eq_left hm, partial2,
                  fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hm) disk_sub_closed)])
              measurableSet_Ioo
          exact ((integrable_indicator_iff measurableSet_Ioo).mpr hi_a).integrableOn.congr_fun (fun s _ => by
            by_cases hm : s ∈ Ioo (-a) a
            · rw [indicator_of_mem hm]
            · rw [indicator_of_notMem hm]; dsimp only [dE]
              rw [ite_eq_right (show mkSpace2 s x1 ∉ Disk from fun hlt => by
                have hlt' : s ^ 2 + x1 ^ 2 < 1 := by simpa [Disk, mkSpace2] using hlt
                exact hm ⟨by nlinarith [ha_nn, ha_sq, hlt'], by nlinarith [ha_nn, ha_sq, hlt']⟩)])
            measurableSet_Ioo
        have hcongr : (∫ s in Ioo (-a) a, |partial2 0 g (mkSpace2 s x1)|) = ∫ s in Ioo (-a) a, dE 0 (mkSpace2 s x1) :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs => by
            have hm : mkSpace2 s x1 ∈ Disk := by change s ^ 2 + x1 ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
            dsimp only [dE]; rw [ite_eq_left hm]
        rw [hcongr]
        exact setIntegral_mono_set hI_int (ae_of_all _ fun s => by dsimp only [dE]; split_ifs <;> positivity)
          (Eventually.of_forall hsub)
      have h1 : g (mkSpace2 x0 x1) ≤ F1 x0 := by
        let a := Real.sqrt (1 - x0 ^ 2)
        have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
        have ha_sq : a ^ 2 = 1 - x0 ^ 2 := Real.sq_sqrt (by nlinarith [hd', sq_nonneg x1])
        have hpc : Continuous (fun s : ℝ => mkSpace2 x0 s) := by
          have he : (fun s : ℝ => mkSpace2 x0 s) = fun s => x0 • basis2 0 + s • basis2 1 := by
            funext s; ext c; fin_cases c <;> simp [mkSpace2, basis2]
          rw [he]; fun_prop
        have hftc : |g (mkSpace2 x0 x1)| ≤ ∫ s in Ioo (-a) a, |partial2 1 g (mkSpace2 x0 s)| :=
          abs_le_integral_deriv_of_zero_left (by nlinarith [Real.sqrt_nonneg (1 - x0 ^ 2)] : -a ≤ a)
          (hg_sm.continuousOn.comp hpc.continuousOn fun s hs => by change x0 ^ 2 + s ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq])
          (by dsimp only [Function.comp_apply, g]; rw [hw _ (by change x0 ^ 2 + (-a) ^ 2 = 1; nlinarith [ha_sq])]; simp)
          (fun s hs => by
            have hm : mkSpace2 x0 s ∈ Disk := by change x0 ^ 2 + s ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
            have hfd := ((hg_sm.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hm)).differentiableAt (by simp)
            have hp : HasDerivAt (fun t => mkSpace2 x0 t) (basis2 1) s := by
              have he : (fun t => mkSpace2 x0 t) = fun t => mkSpace2 x0 0 + t • basis2 1 := by
                funext t; ext c; fin_cases c <;> simp [mkSpace2, basis2]
              rw [he]; simpa [one_smul] using ((hasDerivAt_id' s).smul_const (basis2 1)).const_add (mkSpace2 x0 0)
            exact hfd.hasFDerivAt.comp_hasDerivAt s hp)
          (by
            let d1c : Space2 → ℝ := fun y => fderivWithin ℝ g ClosedDisk y (basis2 1)
            have hc : ContinuousOn d1c ClosedDisk :=
              ((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
            refine ((hc.comp hpc.continuousOn fun s hs => by
              change x0 ^ 2 + s ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq]).integrableOn_compact isCompact_Icc).mono_set
              Ioo_subset_Icc_self |>.congr_fun (fun s hs => ?_) measurableSet_Ioo
            have hm : mkSpace2 x0 s ∈ Disk := by change x0 ^ 2 + s ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
            exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 1))
              (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hm) disk_sub_closed)))
          ⟨by nlinarith [ha_nn, ha_sq, hd'], by nlinarith [ha_nn, ha_sq, hd']⟩
        rw [abs_of_nonneg (sq_nonneg _)] at hftc
        refine hftc.trans ?_
        have hsub : Ioo (-a) a ⊆ I := by
          have ha1 : a ≤ 1 := by rw [Real.sqrt_le_one]; linarith [sq_nonneg x0]
          exact Ioo_subset_Ioo (neg_le_neg ha1) ha1
        have hI_int : IntegrableOn (fun s => dE 1 (mkSpace2 x0 s)) I := by
          let d1c : Space2 → ℝ := fun y => |fderivWithin ℝ g ClosedDisk y (basis2 1)|
          have hc : ContinuousOn d1c ClosedDisk :=
            (((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).abs
          have hi_a : IntegrableOn (fun s => dE 1 (mkSpace2 x0 s)) (Ioo (-a) a) :=
            ((hc.comp hpc.continuousOn fun s hs => by
              change x0 ^ 2 + s ^ 2 ≤ 1; nlinarith [hs.1, hs.2, ha_sq]).integrableOn_compact isCompact_Icc).mono_set
              Ioo_subset_Icc_self |>.congr_fun (fun s hs => by
                have hm : mkSpace2 x0 s ∈ Disk := by change x0 ^ 2 + s ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
                dsimp only [Function.comp_apply, d1c, dE]; rw [ite_eq_left hm, partial2,
                  fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hm) disk_sub_closed)])
              measurableSet_Ioo
          exact ((integrable_indicator_iff measurableSet_Ioo).mpr hi_a).integrableOn.congr_fun (fun s _ => by
            by_cases hm : s ∈ Ioo (-a) a
            · rw [indicator_of_mem hm]
            · rw [indicator_of_notMem hm]; dsimp only [dE]
              rw [ite_eq_right (show mkSpace2 x0 s ∉ Disk from fun hlt => by
                have hlt' : x0 ^ 2 + s ^ 2 < 1 := by simpa [Disk, mkSpace2] using hlt
                exact hm ⟨by nlinarith [ha_nn, ha_sq, hlt'], by nlinarith [ha_nn, ha_sq, hlt']⟩)])
            measurableSet_Ioo
        have hcongr : (∫ s in Ioo (-a) a, |partial2 1 g (mkSpace2 x0 s)|) = ∫ s in Ioo (-a) a, dE 1 (mkSpace2 x0 s) :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs => by
            have hm : mkSpace2 x0 s ∈ Disk := by change x0 ^ 2 + s ^ 2 < 1; nlinarith [hs.1, hs.2, ha_sq]
            dsimp only [dE]; rw [ite_eq_left hm]
        rw [hcongr]
        exact setIntegral_mono_set hI_int (ae_of_all _ fun s => by dsimp only [dE]; split_ifs <;> positivity)
          (Eventually.of_forall hsub)
      have hpe : plane2Equiv (x0, x1) = mkSpace2 x0 x1 := by ext c; fin_cases c <;> rfl
      rw [hpe, ite_eq_left hd]
      have h4 : ‖f (mkSpace2 x0 x1)‖ ^ 4 = g (mkSpace2 x0 x1) * g (mkSpace2 x0 x1) := by dsimp only [g]; ring
      rw [h4]
      exact mul_le_mul h1 h0 (sq_nonneg _) ((sq_nonneg _).trans h1)
    · have hpe : plane2Equiv (x0, x1) = mkSpace2 x0 x1 := by ext c; fin_cases c <;> rfl
      rw [hpe, ite_eq_right hd]
      exact mul_nonneg (integral_nonneg fun s => by dsimp only [dE]; split_ifs <;> positivity)
        (integral_nonneg fun s => by dsimp only [dE]; split_ifs <;> positivity)
  have hint_le := integral_mono_ae hI4 hprod_int hpt
  rw [hE4, integral_prod _ hprod_int] at hint_le
  simp_rw [integral_const_mul] at hint_le
  rw [integral_mul_const] at hint_le
  have hF1_eq : (∫ x0, F1 x0 ∂μ0) = ∫ x in Disk, |partial2 1 g x| := by
    rw [← hEd1, integral_prod _ hId1]
    refine integral_congr_ae (ae_of_all _ fun x0 => integral_congr_ae (ae_of_all _ fun x1 => ?_))
    have hpe : plane2Equiv (x0, x1) = mkSpace2 x0 x1 := by ext c; fin_cases c <;> rfl
    dsimp only [dE]; rw [hpe]
  have hF0_eq : (∫ x1, F0 x1 ∂μ0) = ∫ x in Disk, |partial2 0 g x| := by
    rw [← hEd0, integral_prod_symm _ hId0]
    refine integral_congr_ae (ae_of_all _ fun x1 => integral_congr_ae (ae_of_all _ fun x0 => ?_))
    have hpe : plane2Equiv (x0, x1) = mkSpace2 x0 x1 := by ext c; fin_cases c <;> rfl
    dsimp only [dE]; rw [hpe]
  rw [hF1_eq, hF0_eq] at hint_le
  have hdi_bd (i : Fin 2) : (∫ x in Disk, |partial2 i g x|) ≤ 2 * normL2Disk f * normGradL2Disk f := by
    have hf_m2 := disk_memLp_two hf.continuousOn
    have hi_f2 : Integrable (fun x => ‖f x‖ ^ 2) diskMeasure := continuous_disk_integrable (hf.continuousOn.norm.pow 2)
    have hwk := disk_classical_weakDeriv hf i
    have hi_d2 : Integrable (fun x => ‖partial2 i f x‖ ^ 2) diskMeasure :=
      (memLp_two_iff_integrable_sq_norm hwk.2.1.aestronglyMeasurable).mp hwk.2.1
    have hcs := integral_sqrt_mul_le hi_f2 hi_d2 (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => sq_nonneg _)
    have hpt2 : ∀ᵐ x ∂diskMeasure, |partial2 i g x| ≤ 2 * (Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖partial2 i f x‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      exact (hdg_le i x hx).trans_eq (by ring)
    have hrhs_int : Integrable (fun x => 2 * (Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖partial2 i f x‖ ^ 2))) diskMeasure := by
      have hm1 : MemLp (fun x => Real.sqrt (‖f x‖ ^ 2)) 2 diskMeasure := by
        rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hi_f2.aestronglyMeasurable)]
        exact hi_f2.congr (ae_of_all _ fun x => by
          change ‖f x‖ ^ 2 = ‖Real.sqrt (‖f x‖ ^ 2)‖ ^ 2
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sq_nonneg _)])
      have hm2 : MemLp (fun x => Real.sqrt (‖partial2 i f x‖ ^ 2)) 2 diskMeasure := by
        rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hi_d2.aestronglyMeasurable)]
        exact hi_d2.congr (ae_of_all _ fun x => by
          change ‖partial2 i f x‖ ^ 2 = ‖Real.sqrt (‖partial2 i f x‖ ^ 2)‖ ^ 2
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sq_nonneg _)])
      exact (hm1.integrable_mul hm2).const_mul 2
    have hmono := (integral_mono_ae (hd_int i) hrhs_int hpt2).trans_eq (integral_const_mul 2 _)
    refine hmono.trans ((mul_le_mul_of_nonneg_left hcs (by norm_num)).trans ?_)
    have hs1 : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂diskMeasure) = normL2Disk f := by
      change Real.sqrt (∫ x in Disk, ‖f x‖ ^ 2) = normL2Disk f
      rw [← normL2Disk_sq_eq_integral hf_m2, Real.sqrt_sq (show 0 ≤ normL2Disk f from ENNReal.toReal_nonneg)]
    have hs2 : Real.sqrt (∫ x, ‖partial2 i f x‖ ^ 2 ∂diskMeasure) ≤ normGradL2Disk f := by
      change Real.sqrt (∫ x in Disk, ‖partial2 i f x‖ ^ 2) ≤ normGradL2Disk f
      rw [← normL2Disk_sq_eq_integral hwk.2.1, Real.sqrt_sq (show 0 ≤ normL2Disk (partial2 i f) from ENNReal.toReal_nonneg),
        ← normL2Disk_congr_ae (disk_weakDeriv_eq_ae hf i)]
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => normL2Disk (weakDerivDisk k f) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    rw [hs1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 ENNReal.toReal_nonneg) (by norm_num)
  calc ∫ x in Disk, ‖f x‖ ^ 4
      ≤ (∫ x in Disk, |partial2 1 g x|) * (∫ x in Disk, |partial2 0 g x|) := hint_le
    _ ≤ (2 * normL2Disk f * normGradL2Disk f) * (2 * normL2Disk f * normGradL2Disk f) :=
        mul_le_mul (hdi_bd 1) (hdi_bd 0) (setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => abs_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (Real.sqrt_nonneg _))
    _ = 4 * normL2Disk f ^ 2 * normGradL2Disk f ^ 2 := by ring

/-- General 2D Ladyzhenskaya on `Disk` (NO zero-BC required!), combining `(1 - r²) f` on the inner
disk `r² ≤ 1/4` with the polar rectangle `(1/2, 1) × (0, 2π)` on the outer annulus `r² > 1/4`. -/
theorem disk_L4_sq_le_L2_H1 {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space2 → F} (hf : ContDiffOn ℝ ∞ f ClosedDisk) :
    ∫ x in Disk, ‖f x‖ ^ 4 ≤ 1600 * normL2Disk f ^ 2 * normH1Disk f ^ 2 := by
  let f_in : Space2 → F := fun x => (1 - radSq2 x) • f x
  have hcut_sm : ContDiff ℝ ∞ (fun x : Space2 => 1 - radSq2 x) := contDiff_const.sub radSq2_contDiff
  have hfin_sm : ContDiffOn ℝ ∞ f_in ClosedDisk := hcut_sm.contDiffOn.smul hf
  have hfin_wall : ∀ x : Space2, radSq2 x = 1 → f_in x = 0 := fun x hx => by dsimp only [f_in]; rw [hx, sub_self, zero_smul]
  have hfin_L2 : normL2Disk f_in ≤ normL2Disk f := by
    apply le_of_sq_le_sq _ (show 0 ≤ normL2Disk f from ENNReal.toReal_nonneg)
    have h1 := normL2Disk_sq_eq_integral (disk_memLp_two hfin_sm.continuousOn)
    have h2 := normL2Disk_sq_eq_integral (disk_memLp_two hf.continuousOn)
    rw [h1, h2]
    refine integral_mono_ae (continuous_disk_integrable (hfin_sm.continuousOn.norm.pow 2))
      (continuous_disk_integrable (hf.continuousOn.norm.pow 2)) ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
    dsimp only [f_in]; rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ 1 - radSq2 x by unfold radSq2; linarith)]
    have h1' : 1 - radSq2 x ≤ 1 := by unfold radSq2; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact pow_le_pow_left₀ (mul_nonneg (show 0 ≤ 1 - radSq2 x by unfold radSq2; linarith) (norm_nonneg _))
      ((mul_le_mul_of_nonneg_right h1' (norm_nonneg _)).trans_eq (one_mul _)) 2
  have hfin_Grad : normGradL2Disk f_in ≤ 4 * normH1Disk f := by
    have hpt (i : Fin 2) : ∀ᵐ x ∂diskMeasure, ‖partial2 i f_in x‖ ^ 2 ≤ 2 * ‖partial2 i f x‖ ^ 2 + 8 * ‖f x‖ ^ 2 := by
      filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
      have hd1 := hcut_sm.differentiable (by simp) x
      have hd2 := ((hf.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
      have hder : partial2 i f_in x = (1 - radSq2 x) • partial2 i f x + partial2 i (fun y => 1 - radSq2 y) x • f x := by
        unfold partial2 f_in
        rw [fderiv_fun_smul hd1 hd2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      have hcut_d : |partial2 i (fun y => 1 - radSq2 y) x| ≤ 2 := by
        have hfd : fderiv ℝ (fun y : Space2 => 1 - (y 0 ^ 2 + y 1 ^ 2)) x =
            -((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ) +
              (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ)) := by
          have h0 : HasFDerivAt (fun y : Space2 => y 0 ^ 2)
              ((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ)) x := by
            simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space2 →L[ℝ] ℝ).hasFDerivAt.pow 2
          have h1 : HasFDerivAt (fun y : Space2 => y 1 ^ 2)
              ((2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ)) x := by
            simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space2 →L[ℝ] ℝ).hasFDerivAt.pow 2
          exact ((hasFDerivAt_const (1 : ℝ) x).sub (h0.add h1)).fderiv.trans (by simp)
        have hrad_lt : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
        have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [hrad_lt, sq_nonneg (x 1)], by nlinarith [hrad_lt, sq_nonneg (x 1)]⟩
        have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [hrad_lt, sq_nonneg (x 0)], by nlinarith [hrad_lt, sq_nonneg (x 0)]⟩
        unfold partial2 radSq2; rw [hfd]
        fin_cases i
        · simp [basis2, abs_mul]; linarith
        · simp [basis2, abs_mul]; linarith
      have hle : ‖partial2 i f_in x‖ ≤ ‖partial2 i f x‖ + 2 * ‖f x‖ := by
        rw [hder]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
          rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ 1 - radSq2 x by unfold radSq2; linarith)]
          have h1 : 1 - radSq2 x ≤ 1 := by unfold radSq2; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _)
        · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hcut_d (norm_nonneg _)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith [sq_nonneg (‖partial2 i f x‖ - 2 * ‖f x‖)]
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    rw [normGradL2Disk_sq_eq_classical hfin_sm, mul_pow]
    have hi_lhs : Integrable (fun x => ∑ i : Fin 2, ‖partial2 i f_in x‖ ^ 2) diskMeasure :=
      integrable_finsetSum _ fun i _ =>
        (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv hfin_sm i).2.1.aestronglyMeasurable).mp
          (disk_classical_weakDeriv hfin_sm i).2.1
    have hi_g : Integrable (fun x => ∑ i : Fin 2, ‖partial2 i f x‖ ^ 2) diskMeasure :=
      integrable_finsetSum _ fun i _ =>
        (memLp_two_iff_integrable_sq_norm (disk_classical_weakDeriv hf i).2.1.aestronglyMeasurable).mp
          (disk_classical_weakDeriv hf i).2.1
    have hi_f2 : Integrable (fun x => ‖f x‖ ^ 2) diskMeasure := continuous_disk_integrable (hf.continuousOn.norm.pow 2)
    have hmono := integral_mono_ae hi_lhs ((hi_g.const_mul 2).add (hi_f2.const_mul 16)) (by
      filter_upwards [hpt 0, hpt 1] with x h0 h1
      dsimp only [Pi.add_apply]; rw [Fin.sum_univ_two, Fin.sum_univ_two]; linarith)
    have hadd_m := integral_add (hi_g.const_mul 2) (hi_f2.const_mul 16)
    dsimp only [Pi.add_apply] at hmono
    rw [hadd_m, integral_const_mul, integral_const_mul] at hmono
    have hG_eq := (normGradL2Disk_sq_eq_classical hf).symm
    have hL2_eq := (normL2Disk_sq_eq_integral (disk_memLp_two hf.continuousOn)).symm
    have hH1_eq : normH1Disk f ^ 2 = normL2Disk f ^ 2 + normGradL2Disk f ^ 2 := by unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
    change (∫ x in Disk, ∑ i : Fin 2, ‖partial2 i f_in x‖ ^ 2) ≤
        2 * (∫ x in Disk, ∑ i : Fin 2, ‖partial2 i f x‖ ^ 2) + 16 * ∫ x in Disk, ‖f x‖ ^ 2 at hmono
    rw [hG_eq, hL2_eq] at hmono
    change (∫ x in Disk, ∑ i : Fin 2, ‖partial2 i f_in x‖ ^ 2) ≤ (4 : ℝ) ^ 2 * normH1Disk f ^ 2
    rw [hH1_eq]; linarith [hmono, sq_nonneg (normGradL2Disk f)]
  have hinner : ∫ x in {y : Space2 | y ∈ Disk ∧ radSq2 y ≤ 1 / 4}, ‖f x‖ ^ 4 ≤
      1024 * normL2Disk f ^ 2 * normH1Disk f ^ 2 := by
    let Sin := {y : Space2 | y ∈ Disk ∧ radSq2 y ≤ 1 / 4}
    have hSin_m : MeasurableSet Sin :=
      disk_isOpen.measurableSet.inter (measurableSet_le radSq2_contDiff.continuous.measurable measurable_const)
    have h1 : ∫ x in Sin, ‖f x‖ ^ 4 ≤ ∫ x in Disk, 16 * ‖f_in x‖ ^ 4 := by
      have hle : ∫ x in Sin, ‖f x‖ ^ 4 ≤ ∫ x in Sin, 16 * ‖f_in x‖ ^ 4 := by
        refine integral_mono_ae ((continuous_disk_integrable (hf.continuousOn.norm.pow 4)).mono_measure
            (Measure.restrict_mono (fun _ h => h.1) le_rfl))
          (((continuous_disk_integrable (hfin_sm.continuousOn.norm.pow 4)).const_mul 16).mono_measure
            (Measure.restrict_mono (fun _ h => h.1) le_rfl)) ?_
        filter_upwards [ae_restrict_mem hSin_m] with x hx
        have hx1 : x 0 ^ 2 + x 1 ^ 2 < 1 := hx.1
        dsimp only [f_in]; rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ 1 - radSq2 x by unfold radSq2; linarith), mul_pow]
        have hc : (1 / 2 : ℝ) ≤ 1 - radSq2 x := by linarith [hx.2]
        have hc4 : (1 / 16 : ℝ) ≤ (1 - radSq2 x) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hc 4; norm_num at this; exact this
        nlinarith [pow_nonneg (norm_nonneg (f x)) 4]
      exact hle.trans (setIntegral_mono_set ((continuous_disk_integrable (hfin_sm.continuousOn.norm.pow 4)).const_mul 16)
        (ae_of_all _ fun _ => by positivity) (Eventually.of_forall fun _ h => h.1))
    rw [integral_const_mul] at h1
    have h2 := disk_L4_zero hfin_sm hfin_wall
    have h3 : 4 * normL2Disk f_in ^ 2 * normGradL2Disk f_in ^ 2 ≤ 64 * normL2Disk f ^ 2 * normH1Disk f ^ 2 := by
      have ha : normL2Disk f_in ^ 2 ≤ normL2Disk f ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hfin_L2 2
      have hb : normGradL2Disk f_in ^ 2 ≤ 16 * normH1Disk f ^ 2 := by
        have hsq := pow_le_pow_left₀ (show 0 ≤ normGradL2Disk f_in from Real.sqrt_nonneg _) hfin_Grad 2
        rw [mul_pow] at hsq; linarith
      nlinarith [sq_nonneg (normL2Disk f), sq_nonneg (normH1Disk f)]
    have h16 := mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num : (0 : ℝ) ≤ 16)
    linarith only [h1, h16]
  -- Outer annulus `radSq2 > 1/4` via polar rectangle `Ir × Iθ = (1/2, 1) × (0, 2π)`!
  have houter : ∫ x in {y : Space2 | y ∈ Disk ∧ (1 / 4 : ℝ) < radSq2 y}, ‖f x‖ ^ 4 ≤
      576 * normL2Disk f ^ 2 * normH1Disk f ^ 2 := by
    let Ir := Ioo (1 / 2 : ℝ) 1
    let Iθ := Ioo (0 : ℝ) (2 * Real.pi)
    let μr : Measure ℝ := volume.restrict Ir
    let μθ : Measure ℝ := volume.restrict Iθ
    haveI : IsFiniteMeasure μr := ⟨by simp [μr, Ir]⟩
    haveI : IsFiniteMeasure μθ := ⟨by simp [μθ, Iθ, ENNReal.mul_lt_top]⟩
    have hpt_c : Continuous diskPolarMap := by
      have he : diskPolarMap = fun p : ℝ × ℝ => (p.1 * Real.cos p.2) • basis2 0 + (p.1 * Real.sin p.2) • basis2 1 := by
        funext p; ext i; fin_cases i <;> simp [diskPolarMap, diskPt, mkSpace2, basis2]
      rw [he]; fun_prop
    have hrad (p : ℝ × ℝ) : radSq2 (diskPolarMap p) = p.1 ^ 2 := by
      simp only [diskPolarMap, diskPt, radSq2, mkSpace2, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    let g : Space2 → ℝ := fun x => ‖f x‖ ^ 2
    have hg_sm : ContDiffOn ℝ ∞ g ClosedDisk := by
      have he : g = fun x => inner ℝ (f x) (f x) := funext fun x => (real_inner_self_eq_norm_sq _).symm
      rw [he]; exact hf.inner ℝ hf
    let d0 : Space2 → ℝ := fun y => |fderivWithin ℝ g ClosedDisk y (basis2 0)|
    let d1 : Space2 → ℝ := fun y => |fderivWithin ℝ g ClosedDisk y (basis2 1)|
    have hd_c (i : Fin 2) : ContinuousOn (fun y => |fderivWithin ℝ g ClosedDisk y (basis2 i)|) ClosedDisk :=
      (((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).abs
    let Φr : Space2 → ℝ := fun y => 2 * g y + d0 y + d1 y
    let Φθ : Space2 → ℝ := fun y => (2 * Real.pi)⁻¹ * g y + d0 y + d1 y
    have hpol_le (φ : Space2 → ℝ) (hφ_c : ContinuousOn φ ClosedDisk) (hφ_nn : ∀ x ∈ ClosedDisk, 0 ≤ φ x) :
        Integrable (fun p : ℝ × ℝ => φ (diskPolarMap p)) (μr.prod μθ) ∧
        (∫ p, φ (diskPolarMap p) ∂(μr.prod μθ)) ≤ 2 * ∫ x in Disk, φ x := by
      have hmaps : MapsTo diskPolarMap (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ClosedDisk := fun p hp => by
        change radSq2 (diskPolarMap p) ≤ 1; rw [hrad]; nlinarith [hp.1.1, hp.1.2]
      have hint : Integrable (fun p : ℝ × ℝ => φ (diskPolarMap p)) (μr.prod μθ) := by
        have hprod : μr.prod μθ = volume.restrict (Ir ×ˢ Iθ) := by simp only [μr, μθ, Measure.prod_restrict]; rfl
        rw [hprod]
        exact ((hφ_c.comp hpt_c.continuousOn hmaps).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      refine ⟨hint, ?_⟩
      have hphi_d : Integrable φ diskMeasure := continuous_disk_integrable hφ_c
      have hpol := (disk_polar_preserving.integrable_comp hphi_d.aestronglyMeasurable).mpr hphi_d
      have hcov : (∫ p, (φ ∘ diskPolarMap) p ∂(radialMeasure.prod angleMeasure)) = ∫ x in Disk, φ x := by
        change (∫ p, (φ ∘ diskPolarMap) p ∂(radialMeasure.prod angleMeasure)) = ∫ x, φ x ∂diskMeasure
        rw [← disk_polar_preserving.map_eq, integral_map disk_polar_preserving.measurable.aemeasurable
          (disk_polar_preserving.map_eq.symm ▸ hphi_d.aestronglyMeasurable)]
        rfl
      rw [← hcov, integral_prod _ hint, integral_prod _ hpol]
      have hwd : (∫ r, (∫ θ, φ (diskPolarMap (r, θ)) ∂angleMeasure) ∂radialMeasure) =
          ∫ r in Ioo (0 : ℝ) 1, r * ∫ θ in Iθ, φ (diskPolarMap (r, θ)) := by
        unfold radialMeasure
        rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]
      change (∫ r in Ir, ∫ θ in Iθ, φ (diskPolarMap (r, θ))) ≤ 2 * ∫ r, (∫ θ, φ (diskPolarMap (r, θ)) ∂angleMeasure) ∂radialMeasure
      rw [hwd, ← integral_const_mul]
      have hint01 : IntegrableOn (fun r => 2 * (r * ∫ θ in Iθ, φ (diskPolarMap (r, θ)))) (Ioo 0 1) := by
        have hcomp_c : ContinuousOn (fun p : ℝ × ℝ => φ (diskPolarMap p)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
          hφ_c.comp hpt_c.continuousOn fun p hp => by change radSq2 (diskPolarMap p) ≤ 1; rw [hrad]; nlinarith [hp.1.1, hp.1.2]
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcomp_c
        have hmeas : AEStronglyMeasurable (fun r : ℝ => ∫ θ in Iθ, φ (diskPolarMap (r, θ))) (volume.restrict (Ioo 0 1)) := by
          refine hpol.integral_prod_left.aestronglyMeasurable.mono_ac (Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_)
          unfold radialMeasure at h0
          have hnz := (withDensity_apply_eq_zero' (by fun_prop : AEMeasurable (fun r : ℝ => ENNReal.ofReal r) (volume.restrict (Ioo 0 1)))).mp h0
          have hsub : s ∩ Ioo (0 : ℝ) 1 ⊆ ({x : ℝ | ENNReal.ofReal x ≠ 0} ∩ s) ∩ Ioo (0 : ℝ) 1 :=
            fun r hr => ⟨⟨(ENNReal.ofReal_pos.mpr hr.2.1).ne', hr.1⟩, hr.2⟩
          rw [Measure.restrict_apply hs]
          have hm_ne : MeasurableSet {x : ℝ | ENNReal.ofReal x ≠ 0} :=
            (measurableSet_eq_fun (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal r) measurable_const).compl
          rw [Measure.restrict_apply (hm_ne.inter hs)] at hnz
          exact measure_mono_null hsub hnz
        have h1 : IntegrableOn (fun r => r * ∫ θ in Iθ, φ (diskPolarMap (r, θ))) (Ioo 0 1) := by
          refine (integrableOn_const (C := max M 0 * volume.real Iθ) (by simp)).mono'
            ((continuous_id.aestronglyMeasurable).mul hmeas) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          rw [norm_mul, Real.norm_of_nonneg hr.1.le]
          have hbd_in : ‖∫ θ in Iθ, φ (diskPolarMap (r, θ))‖ ≤ max M 0 * volume.real Iθ := by
            have hle := norm_integral_le_of_norm_le_const (C := max M 0) (μ := volume.restrict Iθ)
              (f := fun θ => φ (diskPolarMap (r, θ))) (by
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
                exact (hM (r, θ) ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hθ⟩).trans (le_max_left _ _))
            simpa [Measure.real, mul_comm] using hle
          exact (mul_le_mul hr.2.le hbd_in (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact h1.const_mul 2
      have hsub : Ir ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
      have hnn_in (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ ∫ θ in Iθ, φ (diskPolarMap (r, θ)) :=
        setIntegral_nonneg measurableSet_Ioo fun θ _ =>
          hφ_nn _ (by change radSq2 (diskPolarMap (r, θ)) ≤ 1; rw [hrad]; nlinarith [hr.1, hr.2])
      calc (∫ r in Ir, ∫ θ in Iθ, φ (diskPolarMap (r, θ)))
          ≤ ∫ r in Ir, 2 * (r * ∫ θ in Iθ, φ (diskPolarMap (r, θ))) := by
            refine integral_mono_ae hint.integral_prod_left (hint01.mono_set hsub) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            nlinarith [hr.1, hnn_in r (hsub hr)]
        _ ≤ ∫ r in Ioo (0 : ℝ) 1, 2 * (r * ∫ θ in Iθ, φ (diskPolarMap (r, θ))) :=
            setIntegral_mono_set hint01 (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; exact mul_nonneg (by norm_num) (mul_nonneg hr.1.le (hnn_in r hr)))
              (Eventually.of_forall hsub)
    obtain ⟨hIf4, _⟩ := hpol_le (fun x => ‖f x‖ ^ 4) (hf.continuousOn.norm.pow 4) (fun _ _ => by positivity)
    obtain ⟨hIr_int, hLr⟩ := hpol_le Φr (((hg_sm.continuousOn.const_mul 2).add (hd_c 0)).add (hd_c 1))
      (fun _ _ => by dsimp only [Φr, g, d0, d1]; positivity)
    obtain ⟨hIθ_int, hLθ⟩ := hpol_le Φθ (((hg_sm.continuousOn.const_mul _).add (hd_c 0)).add (hd_c 1))
      (fun _ _ => by dsimp only [Φθ, g, d0, d1]; positivity)
    -- Step 1: `∫_{radSq2 > 1/4} ‖f‖⁴ ≤ ∫_{Ir × Iθ} ‖f(diskPolarMap p)‖⁴`
    have hlhs_le : (∫ x in {y : Space2 | y ∈ Disk ∧ (1 / 4 : ℝ) < radSq2 y}, ‖f x‖ ^ 4) ≤
        ∫ p, ‖f (diskPolarMap p)‖ ^ 4 ∂(μr.prod μθ) := by
      let S := {y : Space2 | y ∈ Disk ∧ (1 / 4 : ℝ) < radSq2 y}
      have hS_m : MeasurableSet S := disk_isOpen.measurableSet.inter (measurableSet_lt measurable_const radSq2_contDiff.continuous.measurable)
      have hS_int : Integrable (S.indicator fun x => ‖f x‖ ^ 4) diskMeasure :=
        (continuous_disk_integrable (hf.continuousOn.norm.pow 4)).indicator hS_m
      have heq : (∫ x in S, ‖f x‖ ^ 4) = ∫ x, S.indicator (fun y => ‖f y‖ ^ 4) x ∂diskMeasure := by
        unfold diskMeasure; rw [integral_indicator hS_m, Measure.restrict_restrict hS_m, inter_eq_left.mpr fun _ h => h.1]
      rw [heq, ← disk_polar_preserving.map_eq, integral_map disk_polar_preserving.measurable.aemeasurable
        (disk_polar_preserving.map_eq.symm ▸ hS_int.aestronglyMeasurable)]
      have hpol_s := (disk_polar_preserving.integrable_comp hS_int.aestronglyMeasurable).mpr hS_int
      change (∫ p, ((S.indicator fun y => ‖f y‖ ^ 4) ∘ diskPolarMap) p ∂(radialMeasure.prod angleMeasure)) ≤ _
      rw [integral_prod _ hpol_s, integral_prod _ hIf4]
      have hwd : (∫ r, (∫ θ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ)) ∂angleMeasure) ∂radialMeasure) =
          ∫ r in Ioo (0 : ℝ) 1, r * ∫ θ in Iθ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ)) := by
        unfold radialMeasure
        rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]
      change (∫ r, (∫ θ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ)) ∂angleMeasure) ∂radialMeasure) ≤ _
      rw [hwd]
      have hcut : (∫ r in Ioo (0 : ℝ) 1, r * ∫ θ in Iθ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ))) =
          ∫ r in Ir, r * ∫ θ in Iθ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ)) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        by_cases h1 : r ∈ Ir
        · rw [indicator_of_mem (Ioo_subset_Ioo (by norm_num) le_rfl h1), indicator_of_mem h1]
        · rw [indicator_of_notMem h1]
          by_cases h2 : r ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem h2]
            have hr_le : r ≤ 1 / 2 := by by_contra hgt; push_neg at hgt; exact h1 ⟨hgt, h2.2⟩
            have hz : ∀ θ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ)) = 0 := fun θ =>
              indicator_of_notMem (fun hm => by have hlt := hm.2; rw [hrad] at hlt; nlinarith [h2.1, hr_le]) _
            simp [hz]
          · rw [indicator_of_notMem h2]
      rw [hcut]
      have hint_l : IntegrableOn (fun r => r * ∫ θ in Iθ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ))) Ir := by
        have hmeas : AEStronglyMeasurable (fun r : ℝ => ∫ θ in Iθ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ))) (volume.restrict Ir) := by
          refine hpol_s.integral_prod_left.aestronglyMeasurable.mono_ac (Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_)
          unfold radialMeasure at h0
          have hnz := (withDensity_apply_eq_zero' (by fun_prop : AEMeasurable (fun r : ℝ => ENNReal.ofReal r) (volume.restrict (Ioo 0 1)))).mp h0
          have hsub : s ∩ Ir ⊆ ({x : ℝ | ENNReal.ofReal x ≠ 0} ∩ s) ∩ Ioo (0 : ℝ) 1 :=
            fun r hr => ⟨⟨(ENNReal.ofReal_pos.mpr (by linarith [hr.2.1])).ne', hr.1⟩, Ioo_subset_Ioo (by norm_num) le_rfl hr.2⟩
          rw [Measure.restrict_apply hs]
          have hm_ne : MeasurableSet {x : ℝ | ENNReal.ofReal x ≠ 0} :=
            (measurableSet_eq_fun (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal r) measurable_const).compl
          rw [Measure.restrict_apply (hm_ne.inter hs)] at hnz
          exact measure_mono_null hsub hnz
        refine hIf4.integral_prod_left.mono' ((continuous_id.aestronglyMeasurable).mul hmeas) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hIf4.prod_right_ae] with r hr hfr
        have hnn : 0 ≤ ∫ θ in Iθ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ)) :=
          setIntegral_nonneg measurableSet_Ioo fun θ _ => by by_cases h : diskPolarMap (r, θ) ∈ S <;> simp [h, pow_nonneg (norm_nonneg _) 4]
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hr.1]) hnn)]
        have hpre_m : MeasurableSet ((fun θ => diskPolarMap (r, θ)) ⁻¹' S) :=
          hS_m.preimage (hpt_c.comp (continuous_const.prodMk continuous_id)).measurable
        have hind_eq : (fun θ => S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ))) =
            ((fun θ => diskPolarMap (r, θ)) ⁻¹' S).indicator (fun θ => ‖f (diskPolarMap (r, θ))‖ ^ 4) := by
          funext θ; by_cases h : diskPolarMap (r, θ) ∈ S <;> simp [h]
        have hq_le : (∫ θ in Iθ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ))) ≤ ∫ θ in Iθ, ‖f (diskPolarMap (r, θ))‖ ^ 4 := by
          rw [hind_eq]; exact integral_mono_ae (hfr.indicator hpre_m) hfr (ae_of_all _ fun θ => by
            by_cases h : θ ∈ (fun θ => diskPolarMap (r, θ)) ⁻¹' S <;> simp [h, pow_nonneg (norm_nonneg _) 4])
        exact (mul_le_mul hr.2.le hq_le hnn zero_le_one).trans_eq (one_mul _)
      refine integral_mono_ae hint_l hIf4.integral_prod_left ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hIf4.prod_right_ae] with r hr hfr
      have hq_le : (∫ θ in Iθ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ))) ≤
          ∫ θ in Iθ, ‖f (diskPolarMap (r, θ))‖ ^ 4 := by
        have hpre_m : MeasurableSet ((fun θ => diskPolarMap (r, θ)) ⁻¹' S) :=
          hS_m.preimage (hpt_c.comp (continuous_const.prodMk continuous_id)).measurable
        have hind_eq : (fun θ => S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ))) =
            ((fun θ => diskPolarMap (r, θ)) ⁻¹' S).indicator (fun θ => ‖f (diskPolarMap (r, θ))‖ ^ 4) := by
          funext θ; by_cases h : diskPolarMap (r, θ) ∈ S <;> simp [h]
        rw [hind_eq]
        exact integral_mono_ae (hfr.indicator hpre_m) hfr (ae_of_all _ fun θ => by
          by_cases h : θ ∈ (fun θ => diskPolarMap (r, θ)) ⁻¹' S <;> simp [h, pow_nonneg (norm_nonneg _) 4])
      calc r * ∫ θ in Iθ, S.indicator (fun y => ‖f y‖ ^ 4) (diskPolarMap (r, θ))
          ≤ 1 * ∫ θ in Iθ, ‖f (diskPolarMap (r, θ))‖ ^ 4 :=
            mul_le_mul hr.2.le hq_le (setIntegral_nonneg measurableSet_Ioo fun θ _ => by
              by_cases h : diskPolarMap (r, θ) ∈ S <;> simp [h, pow_nonneg (norm_nonneg _) 4]) zero_le_one
        _ = ∫ θ in Iθ, ‖f (diskPolarMap (r, θ))‖ ^ 4 := one_mul _
    -- Step 2: 2D Loomis–Whitney on `Ir × Iθ` using `abs_le_avg_add_integral_deriv` in `r` and `θ`!
    let Fr : ℝ → ℝ := fun θ => ∫ r in Ir, Φr (diskPolarMap (r, θ))
    let Fθ : ℝ → ℝ := fun r => ∫ θ in Iθ, Φθ (diskPolarMap (r, θ))
    have hFr_int : Integrable Fr μθ := hIr_int.integral_prod_right
    have hFθ_int : Integrable Fθ μr := hIθ_int.integral_prod_left
    have hprod_int : Integrable (fun p : ℝ × ℝ => Fθ p.1 * Fr p.2) (μr.prod μθ) := hFθ_int.mul_prod hFr_int
    have hpt : ∀ᵐ p ∂(μr.prod μθ), ‖f (diskPolarMap p)‖ ^ 4 ≤ Fθ p.1 * Fr p.2 := by
      have hprod : μr.prod μθ = volume.restrict (Ir ×ˢ Iθ) := by simp only [μr, μθ, Measure.prod_restrict]; rfl
      rw [hprod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨r, θ⟩ ⟨hr, hθ⟩
      have hd_eq (i : Fin 2) (y : Space2) (hy : y ∈ Disk) :
          |fderivWithin ℝ g ClosedDisk y (basis2 i)| = |partial2 i g y| := by
        congr 1; exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
          (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hy) disk_sub_closed))
      -- Radial FTC on `[1/2, 1]`
      have hbr : g (diskPt r θ) ≤ Fr θ := by
        let γ : ℝ → Space2 := fun s => diskPt s θ
        have hγ_c : Continuous γ := hpt_c.comp (continuous_id.prodMk continuous_const)
        have hγ_cl : MapsTo γ (Icc (1 / 2 : ℝ) 1) ClosedDisk := fun s hs => by
          change radSq2 (diskPolarMap (s, θ)) ≤ 1; rw [hrad]; nlinarith [hs.1, hs.2]
        have hγ_der (s : ℝ) : HasDerivAt γ (Real.cos θ • basis2 0 + Real.sin θ • basis2 1) s := by
          have he : γ = fun s => s • (Real.cos θ • basis2 0 + Real.sin θ • basis2 1) := by
            funext s; ext i; fin_cases i <;> simp [γ, diskPt, mkSpace2, basis2]
          rw [he]; simpa [one_smul] using (hasDerivAt_id' s).smul_const (Real.cos θ • basis2 0 + Real.sin θ • basis2 1)
        let gp : ℝ → ℝ := fun s => Real.cos θ * partial2 0 g (γ s) + Real.sin θ * partial2 1 g (γ s)
        have hgd (s : ℝ) (hs : s ∈ Ir) : HasDerivAt (g ∘ γ) (gp s) s := by
          have hm : γ s ∈ Disk := by change radSq2 (diskPolarMap (s, θ)) < 1; rw [hrad]; nlinarith [hs.1, hs.2]
          have hfd := ((hg_sm.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hm)).differentiableAt (by simp)
          refine (hfd.hasFDerivAt.comp_hasDerivAt s (hγ_der s)).congr_deriv ?_
          simp only [map_add, map_smul, smul_eq_mul, partial2, gp]
        have hgp_int : IntegrableOn gp Ir := by
          let gp_cl : ℝ → ℝ := fun s => Real.cos θ * fderivWithin ℝ g ClosedDisk (γ s) (basis2 0) +
              Real.sin θ * fderivWithin ℝ g ClosedDisk (γ s) (basis2 1)
          have hc : ContinuousOn gp_cl (Icc (1 / 2 : ℝ) 1) :=
            (continuousOn_const.mul ((((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply
              contDiffOn_const).continuousOn).comp hγ_c.continuousOn hγ_cl)).add
            (continuousOn_const.mul ((((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply
              contDiffOn_const).continuousOn).comp hγ_c.continuousOn hγ_cl))
          refine ((hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun (fun s hs => ?_) measurableSet_Ioo
          have hm : γ s ∈ Disk := by change radSq2 (diskPolarMap (s, θ)) < 1; rw [hrad]; nlinarith [hs.1, hs.2]
          dsimp only [gp_cl, gp, partial2]
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hm) disk_sub_closed)]
        have hftc := abs_le_avg_add_integral_deriv (by norm_num : (1 / 2 : ℝ) < 1)
          (hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl) hgd hgp_int (Ioo_subset_Icc_self hr)
        rw [show ((1 : ℝ) - 1 / 2)⁻¹ = 2 by norm_num, abs_of_nonneg (sq_nonneg _)] at hftc
        have hi1 : IntegrableOn (fun s => 2 * g (γ s)) Ir :=
          (((hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl).const_mul 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hi2 : IntegrableOn (fun s => d0 (γ s) + d1 (γ s)) Ir :=
          ((((hd_c 0).comp hγ_c.continuousOn hγ_cl).add ((hd_c 1).comp hγ_c.continuousOn hγ_cl)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have h1 : 2 * ∫ s in Ir, |g (γ s)| = ∫ s in Ir, 2 * g (γ s) := by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by rw [abs_of_nonneg (sq_nonneg _)]
        have hgp_abs : IntegrableOn (fun s => |gp s|) Ir := by
          change Integrable (fun s => |gp s|) (volume.restrict Ir); simpa only [Real.norm_eq_abs] using hgp_int.norm
        have h2 : ∫ s in Ir, |gp s| ≤ ∫ s in Ir, (d0 (γ s) + d1 (γ s)) := by
          refine integral_mono_ae hgp_abs hi2 ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hm : γ s ∈ Disk := by change radSq2 (diskPolarMap (s, θ)) < 1; rw [hrad]; nlinarith [hs.1, hs.2]
          dsimp only [d0, d1]; rw [hd_eq 0 _ hm, hd_eq 1 _ hm]
          calc |Real.cos θ * partial2 0 g (γ s) + Real.sin θ * partial2 1 g (γ s)|
              ≤ |Real.cos θ| * |partial2 0 g (γ s)| + |Real.sin θ| * |partial2 1 g (γ s)| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ 1 * |partial2 0 g (γ s)| + 1 * |partial2 1 g (γ s)| :=
                add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
            _ = |partial2 0 g (γ s)| + |partial2 1 g (γ s)| := by ring
        have h3 : (∫ s in Ir, 2 * g (γ s)) + ∫ s in Ir, (d0 (γ s) + d1 (γ s)) = Fr θ := by
          rw [← integral_add hi1 hi2]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by dsimp only [Φr, γ, diskPolarMap]; ring
        change g (γ r) ≤ Fr θ; rw [← h3]
        dsimp only [Function.comp_apply] at hftc
        have hftc' : g (γ r) ≤ (2 * ∫ s in Ir, |g (γ s)|) + ∫ s in Ir, |gp s| := hftc
        linarith only [hftc', h1, h2]
      -- Angular FTC on `[0, 2π]`
      have hbθ : g (diskPt r θ) ≤ Fθ r := by
        let γ : ℝ → Space2 := fun s => diskPt r s
        have hγ_c : Continuous γ := hpt_c.comp (continuous_const.prodMk continuous_id)
        have hγ_o : ∀ s, γ s ∈ Disk := fun s => by change radSq2 (diskPolarMap (r, s)) < 1; rw [hrad]; nlinarith [hr.1, hr.2]
        have hγ_cl : MapsTo γ (Icc (0 : ℝ) (2 * Real.pi)) ClosedDisk := fun s _ => disk_sub_closed (hγ_o s)
        have hγ_der (s : ℝ) : HasDerivAt γ ((-(r * Real.sin s)) • basis2 0 + (r * Real.cos s) • basis2 1) s := by
          have he : γ = fun s => (r * Real.cos s) • basis2 0 + (r * Real.sin s) • basis2 1 := by
            funext s; ext i; fin_cases i <;> simp [γ, diskPt, mkSpace2, basis2]
          rw [he]
          refine (((Real.hasDerivAt_cos s).const_mul r).smul_const (basis2 0) |>.add
            (((Real.hasDerivAt_sin s).const_mul r).smul_const (basis2 1))).congr_deriv ?_; ring_nf
        let gp : ℝ → ℝ := fun s => -(r * Real.sin s) * partial2 0 g (γ s) + (r * Real.cos s) * partial2 1 g (γ s)
        have hgd (s : ℝ) (_ : s ∈ Iθ) : HasDerivAt (g ∘ γ) (gp s) s := by
          have hfd := ((hg_sm.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds (hγ_o s))).differentiableAt (by simp)
          refine (hfd.hasFDerivAt.comp_hasDerivAt s (hγ_der s)).congr_deriv ?_
          simp only [map_add, map_smul, smul_eq_mul, partial2, gp]
        have hgp_int : IntegrableOn gp Iθ := by
          let gp_cl : ℝ → ℝ := fun s => -(r * Real.sin s) * fderivWithin ℝ g ClosedDisk (γ s) (basis2 0) +
              (r * Real.cos s) * fderivWithin ℝ g ClosedDisk (γ s) (basis2 1)
          have hc : ContinuousOn gp_cl (Icc (0 : ℝ) (2 * Real.pi)) :=
            ((by fun_prop : Continuous fun s => -(r * Real.sin s)).continuousOn.mul
              ((((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply
                contDiffOn_const).continuousOn).comp hγ_c.continuousOn hγ_cl)).add
            ((by fun_prop : Continuous fun s => r * Real.cos s).continuousOn.mul
              ((((hg_sm.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply
                contDiffOn_const).continuousOn).comp hγ_c.continuousOn hγ_cl))
          refine ((hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun (fun s _ => ?_) measurableSet_Ioo
          dsimp only [gp_cl, gp, partial2]
          rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds (hγ_o s)) disk_sub_closed)]
        have hftc := abs_le_avg_add_integral_deriv (by positivity : (0 : ℝ) < 2 * Real.pi)
          (hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl) hgd hgp_int (Ioo_subset_Icc_self hθ)
        rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hftc
        have hi1 : IntegrableOn (fun s => (2 * Real.pi)⁻¹ * g (γ s)) Iθ :=
          (((hg_sm.continuousOn.comp hγ_c.continuousOn hγ_cl).const_mul _).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hi2 : IntegrableOn (fun s => d0 (γ s) + d1 (γ s)) Iθ :=
          ((((hd_c 0).comp hγ_c.continuousOn hγ_cl).add ((hd_c 1).comp hγ_c.continuousOn hγ_cl)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have h1 : (2 * Real.pi)⁻¹ * ∫ s in Iθ, |g (γ s)| = ∫ s in Iθ, (2 * Real.pi)⁻¹ * g (γ s) := by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by rw [abs_of_nonneg (sq_nonneg _)]
        have hgp_abs : IntegrableOn (fun s => |gp s|) Iθ := by
          change Integrable (fun s => |gp s|) (volume.restrict Iθ); simpa only [Real.norm_eq_abs] using hgp_int.norm
        have h2 : ∫ s in Iθ, |gp s| ≤ ∫ s in Iθ, (d0 (γ s) + d1 (γ s)) := by
          refine integral_mono_ae hgp_abs hi2 (ae_of_all _ fun s => ?_)
          dsimp only [d0, d1]; rw [hd_eq 0 _ (hγ_o s), hd_eq 1 _ (hγ_o s)]
          have hr0 : 0 ≤ r := by linarith [hr.1]
          have hsin : |-(r * Real.sin s)| ≤ 1 := by
            rw [abs_neg, abs_mul, abs_of_nonneg hr0]
            exact (mul_le_mul hr.2.le (Real.abs_sin_le_one s) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have hcos : |r * Real.cos s| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hr0]
            exact (mul_le_mul hr.2.le (Real.abs_cos_le_one s) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          calc |-(r * Real.sin s) * partial2 0 g (γ s) + (r * Real.cos s) * partial2 1 g (γ s)|
              ≤ |-(r * Real.sin s)| * |partial2 0 g (γ s)| + |r * Real.cos s| * |partial2 1 g (γ s)| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ 1 * |partial2 0 g (γ s)| + 1 * |partial2 1 g (γ s)| :=
                add_le_add (mul_le_mul_of_nonneg_right hsin (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hcos (abs_nonneg _))
            _ = |partial2 0 g (γ s)| + |partial2 1 g (γ s)| := by ring
        have h3 : (∫ s in Iθ, (2 * Real.pi)⁻¹ * g (γ s)) + ∫ s in Iθ, (d0 (γ s) + d1 (γ s)) = Fθ r := by
          rw [← integral_add hi1 hi2]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by dsimp only [Φθ, γ, diskPolarMap]; ring
        change g (γ θ) ≤ Fθ r; rw [← h3]
        dsimp only [Function.comp_apply] at hftc
        have hftc' : g (γ θ) ≤ ((2 * Real.pi)⁻¹ * ∫ s in Iθ, |g (γ s)|) + ∫ s in Iθ, |gp s| := hftc
        linarith only [hftc', h1, h2]
      have h4 : ‖f (diskPolarMap (r, θ))‖ ^ 4 = g (diskPt r θ) * g (diskPt r θ) := by dsimp only [g, diskPolarMap]; ring
      rw [h4]; exact mul_le_mul hbθ hbr (sq_nonneg _) ((sq_nonneg _).trans hbθ)
    have hmul := integral_mono_ae hIf4 hprod_int hpt
    rw [integral_prod _ hprod_int] at hmul
    simp_rw [integral_const_mul] at hmul
    rw [integral_mul_const] at hmul
    have hFθ_le : ∫ r, Fθ r ∂μr ≤ 2 * ∫ x in Disk, Φθ x := by rw [← integral_prod _ hIθ_int]; exact hLθ
    have hFr_le : ∫ θ, Fr θ ∂μθ ≤ 2 * ∫ x in Disk, Φr x := by rw [← integral_prod_symm _ hIr_int]; exact hLr
    -- Bound `∫ Φr` and `∫ Φθ` by `6 * normL2Disk f * normH1Disk f`!
    have hL2_H1 : normL2Disk f ≤ normH1Disk f := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hG_H1 : normGradL2Disk f ≤ normH1Disk f := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have hg_bd : ∫ x in Disk, g x ≤ normL2Disk f * normH1Disk f := by
      dsimp only [g]; rw [← normL2Disk_sq_eq_integral (disk_memLp_two hf.continuousOn), sq]
      exact mul_le_mul_of_nonneg_left hL2_H1 ENNReal.toReal_nonneg
    have hdi_bd (i : Fin 2) : ∫ x in Disk, |fderivWithin ℝ g ClosedDisk x (basis2 i)| ≤ 2 * normL2Disk f * normH1Disk f := by
      have heq : ∫ x in Disk, |fderivWithin ℝ g ClosedDisk x (basis2 i)| = ∫ x in Disk, |partial2 i g x| :=
        setIntegral_congr_fun disk_isOpen.measurableSet fun x hx => by
          congr 1; exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
            (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))
      rw [heq]
      have hf_m2 := disk_memLp_two hf.continuousOn
      have hi_f2 : Integrable (fun x => ‖f x‖ ^ 2) diskMeasure := continuous_disk_integrable (hf.continuousOn.norm.pow 2)
      have hwk := disk_classical_weakDeriv hf i
      have hi_d2 : Integrable (fun x => ‖partial2 i f x‖ ^ 2) diskMeasure :=
        (memLp_two_iff_integrable_sq_norm hwk.2.1.aestronglyMeasurable).mp hwk.2.1
      have hcs := integral_sqrt_mul_le hi_f2 hi_d2 (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => sq_nonneg _)
      have hdg_le : ∀ x ∈ Disk, |partial2 i g x| ≤ 2 * ‖f x‖ * ‖partial2 i f x‖ := fun x hx => by
        have hfd := ((hf.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp)
        have he : g = fun y => inner ℝ (f y) (f y) := funext fun y => (real_inner_self_eq_norm_sq _).symm
        have hder : partial2 i g x = 2 * inner ℝ (f x) (partial2 i f x) := by
          unfold partial2; rw [he]
          have h1 : HasFDerivAt (fun y => inner ℝ (f y) (f y))
              (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x)) x := by
            have hi := hfd.hasFDerivAt.inner ℝ hfd.hasFDerivAt
            refine hi.congr_fderiv ?_; ext v; simp [real_inner_comm]; ring
          rw [h1.fderiv]; simp [innerSL_apply_apply]
        rw [hder, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc 2 * |inner ℝ (f x) (partial2 i f x)|
            ≤ 2 * (‖f x‖ * ‖partial2 i f x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
          _ = 2 * ‖f x‖ * ‖partial2 i f x‖ := by ring
      have hpt2 : ∀ᵐ x ∂diskMeasure, |partial2 i g x| ≤ 2 * (Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖partial2 i f x‖ ^ 2)) := by
        filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        exact (hdg_le x hx).trans_eq (by ring)
      have hrhs_int : Integrable (fun x => 2 * (Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖partial2 i f x‖ ^ 2))) diskMeasure := by
        have hm1 : MemLp (fun x => Real.sqrt (‖f x‖ ^ 2)) 2 diskMeasure := by
          rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hi_f2.aestronglyMeasurable)]
          exact hi_f2.congr (ae_of_all _ fun x => by
            change ‖f x‖ ^ 2 = ‖Real.sqrt (‖f x‖ ^ 2)‖ ^ 2
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sq_nonneg _)])
        have hm2 : MemLp (fun x => Real.sqrt (‖partial2 i f x‖ ^ 2)) 2 diskMeasure := by
          rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hi_d2.aestronglyMeasurable)]
          exact hi_d2.congr (ae_of_all _ fun x => by
            change ‖partial2 i f x‖ ^ 2 = ‖Real.sqrt (‖partial2 i f x‖ ^ 2)‖ ^ 2
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sq_nonneg _)])
        exact (hm1.integrable_mul hm2).const_mul 2
      have hdi_int : Integrable (fun x => |partial2 i g x|) diskMeasure :=
        (continuous_disk_integrable (hd_c i)).congr (by
          filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
          congr 1; exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 i))
            (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed)))
      have hmono := (integral_mono_ae hdi_int hrhs_int hpt2).trans_eq (integral_const_mul 2 _)
      refine hmono.trans ((mul_le_mul_of_nonneg_left hcs (by norm_num)).trans ?_)
      have hs1 : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂diskMeasure) = normL2Disk f := by
        change Real.sqrt (∫ x in Disk, ‖f x‖ ^ 2) = normL2Disk f
        rw [← normL2Disk_sq_eq_integral hf_m2, Real.sqrt_sq (show 0 ≤ normL2Disk f from ENNReal.toReal_nonneg)]
      have hs2 : Real.sqrt (∫ x, ‖partial2 i f x‖ ^ 2 ∂diskMeasure) ≤ normH1Disk f := by
        change Real.sqrt (∫ x in Disk, ‖partial2 i f x‖ ^ 2) ≤ normH1Disk f
        rw [← normL2Disk_sq_eq_integral hwk.2.1, Real.sqrt_sq (show 0 ≤ normL2Disk (partial2 i f) from ENNReal.toReal_nonneg),
          ← normL2Disk_congr_ae (disk_weakDeriv_eq_ae hf i)]
        exact (Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => normL2Disk (weakDerivDisk k f) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans hG_H1
      rw [hs1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 ENNReal.toReal_nonneg) (by norm_num)
    have hi_g := continuous_disk_integrable hg_sm.continuousOn
    have hi_d (i : Fin 2) := continuous_disk_integrable (hd_c i)
    have hΦr_bd : ∫ x in Disk, Φr x ≤ 6 * normL2Disk f * normH1Disk f := by
      have h1 := integral_add ((hi_g.const_mul 2).add (hi_d 0)) (hi_d 1)
      have h2 := integral_add (hi_g.const_mul 2) (hi_d 0)
      have h3 := integral_const_mul (2 : ℝ) g (μ := diskMeasure)
      have heq : ∫ x in Disk, Φr x = 2 * (∫ x in Disk, g x) +
          (∫ x in Disk, |fderivWithin ℝ g ClosedDisk x (basis2 0)|) +
          ∫ x in Disk, |fderivWithin ℝ g ClosedDisk x (basis2 1)| := h1.trans (by dsimp only [Pi.add_apply]; rw [h2, h3]; rfl)
      rw [heq]; have := hdi_bd 0; have := hdi_bd 1; linarith
    have hΦθ_bd : ∫ x in Disk, Φθ x ≤ 6 * normL2Disk f * normH1Disk f := by
      have h1 := integral_add ((hi_g.const_mul (2 * Real.pi)⁻¹).add (hi_d 0)) (hi_d 1)
      have h2 := integral_add (hi_g.const_mul (2 * Real.pi)⁻¹) (hi_d 0)
      have h3 := integral_const_mul (2 * Real.pi)⁻¹ g (μ := diskMeasure)
      have heq : ∫ x in Disk, Φθ x = (2 * Real.pi)⁻¹ * (∫ x in Disk, g x) +
          (∫ x in Disk, |fderivWithin ℝ g ClosedDisk x (basis2 0)|) +
          ∫ x in Disk, |fderivWithin ℝ g ClosedDisk x (basis2 1)| := h1.trans (by dsimp only [Pi.add_apply]; rw [h2, h3]; rfl)
      rw [heq]
      have hpi : (2 * Real.pi)⁻¹ ≤ 2 := (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])).trans (by norm_num)
      have h1' : (2 * Real.pi)⁻¹ * (∫ x in Disk, g x) ≤ 2 * (normL2Disk f * normH1Disk f) :=
        mul_le_mul hpi hg_bd (setIntegral_nonneg disk_isOpen.measurableSet fun _ _ => sq_nonneg _) (by norm_num)
      have := hdi_bd 0; have := hdi_bd 1; linarith
    have hB1 : ∫ r, Fθ r ∂μr ≤ 12 * normL2Disk f * normH1Disk f := hFθ_le.trans (by linarith)
    have hB2 : ∫ θ, Fr θ ∂μθ ≤ 12 * normL2Disk f * normH1Disk f := hFr_le.trans (by linarith)
    calc ∫ x in {y : Space2 | y ∈ Disk ∧ (1 / 4 : ℝ) < radSq2 y}, ‖f x‖ ^ 4
        ≤ (∫ r, Fθ r ∂μr) * (∫ θ, Fr θ ∂μθ) := hlhs_le.trans hmul
      _ ≤ (12 * normL2Disk f * normH1Disk f) * (12 * normL2Disk f * normH1Disk f) :=
          mul_le_mul hB1 hB2 (integral_nonneg fun θ => setIntegral_nonneg measurableSet_Ioo fun r _ => by dsimp only [Φr, g, d0, d1]; positivity)
            (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (Real.sqrt_nonneg _))
      _ ≤ 576 * normL2Disk f ^ 2 * normH1Disk f ^ 2 := by nlinarith [sq_nonneg (normL2Disk f), sq_nonneg (normH1Disk f)]
  -- Sum inner + outer!
  have hsplit : (∫ x in Disk, ‖f x‖ ^ 4) =
      (∫ x in {y : Space2 | y ∈ Disk ∧ radSq2 y ≤ 1 / 4}, ‖f x‖ ^ 4) +
      (∫ x in {y : Space2 | y ∈ Disk ∧ (1 / 4 : ℝ) < radSq2 y}, ‖f x‖ ^ 4) := by
    let S1 := {y : Space2 | y ∈ Disk ∧ radSq2 y ≤ 1 / 4}
    let S2 := {y : Space2 | y ∈ Disk ∧ (1 / 4 : ℝ) < radSq2 y}
    have hu : Disk = S1 ∪ S2 := by
      ext y; simp only [S1, S2, mem_union, mem_ofPred_eq]
      constructor
      · intro h; rcases le_or_gt (radSq2 y) (1 / 4 : ℝ) with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd : Disjoint S1 S2 := Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2 h2.2
    have hm2 : MeasurableSet S2 := disk_isOpen.measurableSet.inter (measurableSet_lt measurable_const radSq2_contDiff.continuous.measurable)
    have hi := continuous_disk_integrable (hf.continuousOn.norm.pow 4)
    conv_lhs => rw [hu]
    exact setIntegral_union hd hm2 (hi.mono_measure (Measure.restrict_mono (fun _ h => h.1) le_rfl))
      (hi.mono_measure (Measure.restrict_mono (fun _ h => h.1) le_rfl))
  rw [hsplit]; linarith

/-- 2D advection `L²(D)` bound for smooth `u : Space2 → Space2` (`u|_{∂D} = 0`) and smooth
`v : Space2 → F` (`F = ℝ` or `Space2`):
`‖∑ i, u x i • partial2 i v x‖_{L²(D)} ≤ 13 * ‖u‖_{H¹(D)} * ‖v‖_{H²(D)}`! -/
theorem disk_advect_L2_le {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {u : Space2 → Space2} {v : Space2 → F}
    (hu : ContDiffOn ℝ ∞ u ClosedDisk) (huw : ∀ x : Space2, radSq2 x = 1 → u x = 0)
    (hv : ContDiffOn ℝ ∞ v ClosedDisk) :
    normL2Disk (fun x => ∑ i : Fin 2, u x i • partial2 i v x) ≤ 13 * normH1Disk u * normH2Disk v := by
  let d1 (i : Fin 2) : Space2 → F := fun x => fderivWithin ℝ v ClosedDisk x (basis2 i)
  have hd1_sm (i : Fin 2) : ContDiffOn ℝ ∞ (d1 i) ClosedDisk :=
    (hv.fderivWithin closedDisk_unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd1_eq (i : Fin 2) (x : Space2) (hx : x ∈ Disk) : d1 i x = partial2 i v x :=
    congrArg (fun L : Space2 →L[ℝ] F => L (basis2 i))
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset (disk_isOpen.mem_nhds hx) disk_sub_closed))
  let adv_cl : Space2 → F := fun x => ∑ i : Fin 2, u x i • d1 i x
  have hadv_c : ContinuousOn adv_cl ClosedDisk :=
    continuousOn_finset_sum _ fun i _ =>
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).continuous.comp_continuousOn hu.continuousOn).smul
        (hd1_sm i).continuousOn
  have hae : (fun x => ∑ i : Fin 2, u x i • partial2 i v x) =ᵐ[diskMeasure] adv_cl := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    exact Finset.sum_congr rfl fun i _ => by rw [hd1_eq i x hx]
  rw [normL2Disk_congr_ae hae]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [normL2Disk_sq_eq_integral (disk_memLp_two hadv_c)]
  -- Pointwise Cauchy–Schwarz: `‖∑ i, u_i d1_i‖² ≤ ‖u‖² * (‖d1 0‖² + ‖d1 1‖²)`!
  have hpt : ∀ x ∈ Disk, ‖adv_cl x‖ ^ 2 ≤ ‖u x‖ ^ 2 * (‖d1 0 x‖ ^ 2 + ‖d1 1 x‖ ^ 2) := fun x _ => by
    have h1 : ‖adv_cl x‖ ≤ |u x 0| * ‖d1 0 x‖ + |u x 1| * ‖d1 1 x‖ := by
      dsimp only [adv_cl]; rw [Fin.sum_univ_two]
      exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
    have h2 : (|u x 0| * ‖d1 0 x‖ + |u x 1| * ‖d1 1 x‖) ^ 2 ≤
        (u x 0 ^ 2 + u x 1 ^ 2) * (‖d1 0 x‖ ^ 2 + ‖d1 1 x‖ ^ 2) := by
      nlinarith [sq_nonneg (|u x 0| * ‖d1 1 x‖ - |u x 1| * ‖d1 0 x‖), sq_abs (u x 0), sq_abs (u x 1)]
    have hu_sq : ‖u x‖ ^ 2 = u x 0 ^ 2 + u x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hu_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  -- Integrate and apply Cauchy–Schwarz `L⁴ × L⁴`!
  have hi_u4 : Integrable (fun x => ‖u x‖ ^ 4) diskMeasure := continuous_disk_integrable (hu.continuousOn.norm.pow 4)
  have hi_d4 (i : Fin 2) : Integrable (fun x => ‖d1 i x‖ ^ 4) diskMeasure :=
    continuous_disk_integrable ((hd1_sm i).continuousOn.norm.pow 4)
  have hcs (i : Fin 2) : ∫ x in Disk, ‖u x‖ ^ 2 * ‖d1 i x‖ ^ 2 ≤
      Real.sqrt (∫ x in Disk, ‖u x‖ ^ 4) * Real.sqrt (∫ x in Disk, ‖d1 i x‖ ^ 4) := by
    have h := integral_sqrt_mul_le hi_u4 (hi_d4 i) (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ => by positivity)
    have heq : (∫ x in Disk, ‖u x‖ ^ 2 * ‖d1 i x‖ ^ 2) = ∫ x, Real.sqrt (‖u x‖ ^ 4) * Real.sqrt (‖d1 i x‖ ^ 4) ∂diskMeasure :=
      integral_congr_ae (ae_of_all _ fun x => by
        dsimp only
        rw [show ‖u x‖ ^ 4 = (‖u x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
          show ‖d1 i x‖ ^ 4 = (‖d1 i x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)])
    exact heq.le.trans h
  have hmono : ∫ x in Disk, ‖adv_cl x‖ ^ 2 ≤
      (∫ x in Disk, ‖u x‖ ^ 2 * ‖d1 0 x‖ ^ 2) + (∫ x in Disk, ‖u x‖ ^ 2 * ‖d1 1 x‖ ^ 2) := by
    have hi0 : Integrable (fun x => ‖u x‖ ^ 2 * ‖d1 0 x‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((hu.continuousOn.norm.pow 2).mul ((hd1_sm 0).continuousOn.norm.pow 2))
    have hi1 : Integrable (fun x => ‖u x‖ ^ 2 * ‖d1 1 x‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((hu.continuousOn.norm.pow 2).mul ((hd1_sm 1).continuousOn.norm.pow 2))
    have hadd := integral_add hi0 hi1
    change (∫ x, ‖adv_cl x‖ ^ 2 ∂diskMeasure) ≤ (∫ x, ‖u x‖ ^ 2 * ‖d1 0 x‖ ^ 2 ∂diskMeasure) + ∫ x, ‖u x‖ ^ 2 * ‖d1 1 x‖ ^ 2 ∂diskMeasure
    rw [← hadd]
    refine integral_mono_ae (continuous_disk_integrable (hadv_c.norm.pow 2)) (hi0.add hi1) ?_
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x hx
    exact (hpt x hx).trans_eq (mul_add _ _ _)
  have hu4 := disk_L4_zero hu huw
  have hu_root : Real.sqrt (∫ x in Disk, ‖u x‖ ^ 4) ≤ 2 * normH1Disk u ^ 2 := by
    have h1 : 4 * normL2Disk u ^ 2 * normGradL2Disk u ^ 2 ≤ (2 * normH1Disk u ^ 2) ^ 2 := by
      have ha : normL2Disk u ≤ normH1Disk u := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      have hb : normGradL2Disk u ≤ normH1Disk u := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      have ha2 : normL2Disk u ^ 2 ≤ normH1Disk u ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg ha 2
      have hb2 : normGradL2Disk u ^ 2 ≤ normH1Disk u ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
      nlinarith [sq_nonneg (normH1Disk u)]
    exact (Real.sqrt_le_sqrt (hu4.trans h1)).trans_eq (Real.sqrt_sq (by positivity))
  have hd_root (i : Fin 2) : Real.sqrt (∫ x in Disk, ‖d1 i x‖ ^ 4) ≤ 40 * normH2Disk v ^ 2 := by
    have h1 := disk_L4_sq_le_L2_H1 (hd1_sm i)
    have hL2_le : normL2Disk (d1 i) ≤ normH2Disk v := by
      have hae_i : d1 i =ᵐ[diskMeasure] weakDerivDisk i v := by
        filter_upwards [disk_weakDeriv_eq_ae hv i, ae_restrict_mem disk_isOpen.measurableSet] with x h1 hx
        rw [h1, hd1_eq i x hx]
      rw [normL2Disk_congr_ae hae_i]
      have hG : normL2Disk (weakDerivDisk i v) ≤ normGradL2Disk v :=
        Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => normL2Disk (weakDerivDisk k v) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      exact (hG.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))).trans
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
    have hH1_le : normH1Disk (d1 i) ≤ normH2Disk v := by
      apply le_of_sq_le_sq _ (show 0 ≤ normH2Disk v from Real.sqrt_nonneg _)
      have h1' : normH1Disk (d1 i) ^ 2 = normL2Disk (d1 i) ^ 2 + normGradL2Disk (d1 i) ^ 2 := by
        unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
      have h2' : normH2Disk v ^ 2 = normH1Disk v ^ 2 + normHessL2Disk v ^ 2 := by
        unfold normH2Disk; rw [Real.sq_sqrt (by positivity)]
      rw [h1', h2']
      have hL2_sq : normL2Disk (d1 i) ^ 2 ≤ normH1Disk v ^ 2 := by
        have hae_i : d1 i =ᵐ[diskMeasure] weakDerivDisk i v := by
          filter_upwards [disk_weakDeriv_eq_ae hv i, ae_restrict_mem disk_isOpen.measurableSet] with x h1 hx
          rw [h1, hd1_eq i x hx]
        rw [normL2Disk_congr_ae hae_i]
        have hG : normL2Disk (weakDerivDisk i v) ^ 2 ≤ normGradL2Disk v ^ 2 := by
          unfold normGradL2Disk; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact Finset.single_le_sum (f := fun k => normL2Disk (weakDerivDisk k v) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (normL2Disk v)]
      have hG_sq : normGradL2Disk (d1 i) ^ 2 ≤ normHessL2Disk v ^ 2 := by
        unfold normGradL2Disk normHessL2Disk
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hterm (j : Fin 2) : normL2Disk (weakDerivDisk j (d1 i)) ^ 2 =
            normL2Disk (weakDerivDisk j (weakDerivDisk i v)) ^ 2 := by
          have hae_i : d1 i =ᵐ[diskMeasure] weakDerivDisk i v := by
            filter_upwards [disk_weakDeriv_eq_ae hv i, ae_restrict_mem disk_isOpen.measurableSet] with x h1 hx
            rw [h1, hd1_eq i x hx]
          have hwk := disk_classical_weakDeriv (hd1_sm i) j
          have hwk' : HasWeakDerivDisk j (weakDerivDisk i v) (partial2 j (d1 i)) := by
            refine ⟨hwk.1.ae_eq hae_i, hwk.2.1, fun ψ hψ => ?_⟩
            have h1 := hwk.2.2 ψ hψ
            have hL : (∫ x in Disk, partial2 j ψ x • weakDerivDisk i v x) = ∫ x in Disk, partial2 j ψ x • d1 i x :=
              integral_congr_ae (hae_i.mono fun x hx => by dsimp only; rw [hx])
            rw [hL]; exact h1
          have hwd1 : weakDerivDisk j (d1 i) =ᵐ[diskMeasure] partial2 j (d1 i) := disk_weakDeriv_eq_ae (hd1_sm i) j
          have hwd2 : weakDerivDisk j (weakDerivDisk i v) =ᵐ[diskMeasure] partial2 j (d1 i) := by
            have hex : ∃ g, HasWeakDerivDisk j (weakDerivDisk i v) g := ⟨_, hwk'⟩
            have hspec : HasWeakDerivDisk j (weakDerivDisk i v) (weakDerivDisk j (weakDerivDisk i v)) := by
              change HasWeakDerivDisk j (weakDerivDisk i v)
                (if h : ∃ g, HasWeakDerivDisk j (weakDerivDisk i v) g then Classical.choose h else 0)
              rw [dite_eq_left hex]; exact Classical.choose_spec hex
            exact disk_weak_unique hspec hwk'
          rw [normL2Disk_congr_ae (hwd1.trans hwd2.symm)]
        simp_rw [hterm]
        exact Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (f := fun k => normL2Disk (weakDerivDisk j (weakDerivDisk k v)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith
    have hbd : 1600 * normL2Disk (d1 i) ^ 2 * normH1Disk (d1 i) ^ 2 ≤ (40 * normH2Disk v ^ 2) ^ 2 := by
      have ha2 : normL2Disk (d1 i) ^ 2 ≤ normH2Disk v ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hL2_le 2
      have hb2 : normH1Disk (d1 i) ^ 2 ≤ normH2Disk v ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hH1_le 2
      nlinarith [sq_nonneg (normH2Disk v)]
    exact (Real.sqrt_le_sqrt (h1.trans hbd)).trans_eq (Real.sqrt_sq (by positivity))
  -- The squared estimate has coefficient 160, bounded by 13².
  have hsum_le : (∫ x in Disk, ‖u x‖ ^ 2 * ‖d1 0 x‖ ^ 2) + (∫ x in Disk, ‖u x‖ ^ 2 * ‖d1 1 x‖ ^ 2) ≤
      160 * normH1Disk u ^ 2 * normH2Disk v ^ 2 := by
    have h0 := (hcs 0).trans (mul_le_mul hu_root (hd_root 0) (Real.sqrt_nonneg _) (by positivity))
    have h1 := (hcs 1).trans (mul_le_mul hu_root (hd_root 1) (Real.sqrt_nonneg _) (by positivity))
    linarith
  have h160 : 160 * normH1Disk u ^ 2 * normH2Disk v ^ 2 ≤ (13 * normH1Disk u * normH2Disk v) ^ 2 := by
    nlinarith [sq_nonneg (normH1Disk u), sq_nonneg (normH2Disk v)]
  exact (hmono.trans hsum_le).trans h160

end PipePoiseuille
