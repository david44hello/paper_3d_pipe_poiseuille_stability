-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighPipeStokesGen
public import PipePoiseuille.Proofs.HighDiskH3
public import PipePoiseuille.Proofs.HighH3Signals

/-!
# Stationary 3D pipe Stokes `H³` regularity and spacetime `EllipticTest PipeFirst` builder

1. Establishes the general stationary 3D pipe Stokes `H³` regularity estimate
   `pipe_stokes_H3_general`:
   `ν * normH3Pipe Lz w ≤ pipeStokesH3Const Lz hL HL * normH1Pipe Lz S`,
   combining `pipe_stokes_H2_general`, `pipe_stokes_dz_and_rot_H2`, and the Fubini-integrated
   horizontal Hessian estimate `pipe_horiz_hess_le_lap_and_ang`.
2. Constructs the spacetime `EllipticTest PipeFirst` witness (`build_pipe_elliptic_H3`)
   for a strong perturbed Navier--Stokes solution using `pipe_stokes_H3_general` slicewise.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace Pointwise

/-! ## 1. `L²` and closed-pipe `pipeD` calculus helpers -/

private lemma memLp_closed {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : ContinuousOn f closedPipe) :
    MemLp f 2 (pipeMeasure Lz) :=
  (memLp_two_iff_integrable_sq_norm
    ((hf.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
    (continuous_pipe_integrable (hf.norm.pow 2))

private lemma normL2Pipe_le_of_ae_norm {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    {f g : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz))
    (hle : ∀ᵐ x ∂pipeMeasure Lz, ‖f x‖ ≤ ‖g x‖) :
    normL2Pipe Lz f ≤ normL2Pipe Lz g := by
  refine le_of_sq_le_sq ?_ ENNReal.toReal_nonneg
  rw [normL2Pipe_sq_eq_integral hf, normL2Pipe_sq_eq_integral hg]
  refine integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg) ?_
  filter_upwards [hle] with x hx
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private lemma normL2Pipe_add_le' {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f g : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (fun x => f x + g x) ≤ normL2Pipe Lz f + normL2Pipe Lz g := by
  have hlp : ‖hf.toLp f + hg.toLp g‖ = normL2Pipe Lz (fun x => f x + g x) := by
    rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_add (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with x a b c
    rw [a, Pi.add_apply, b, c]
  rw [← hlp]
  calc ‖hf.toLp f + hg.toLp g‖ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := norm_add_le _ _
    _ = normL2Pipe Lz f + normL2Pipe Lz g := by rw [Lp.norm_toLp _ hf, Lp.norm_toLp _ hg]; rfl

private lemma normL2Pipe_sub_le' {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f g : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (fun x => f x - g x) ≤ normL2Pipe Lz f + normL2Pipe Lz g := by
  have hlp : ‖hf.toLp f - hg.toLp g‖ = normL2Pipe Lz (fun x => f x - g x) := by
    rw [Lp.norm_def]; unfold normL2Pipe normLpPipe; congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with x a b c
    rw [a, Pi.sub_apply, b, c]
  rw [← hlp]
  calc ‖hf.toLp f - hg.toLp g‖ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := norm_sub_le _ _
    _ = normL2Pipe Lz f + normL2Pipe Lz g := by rw [Lp.norm_toLp _ hf, Lp.norm_toLp _ hg]; rfl

private lemma normL2Pipe_neg' {Lz : ℝ} {F : Type} [NormedAddCommGroup F] (f : Space3 → F) :
    normL2Pipe Lz (fun x => -f x) = normL2Pipe Lz f := by
  unfold normL2Pipe normLpPipe; congr 1
  exact eLpNorm_neg f 2 (pipeMeasure Lz)

private lemma normL2Pipe_comp_le {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) (c : Fin 3) :
    normL2Pipe Lz (fun x => f x c) ≤ normL2Pipe Lz f := by
  have hc : MemLp (fun x => f x c) 2 (pipeMeasure Lz) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).comp_memLp' hf
  refine le_of_sq_le_sq ?_ ENNReal.toReal_nonneg
  rw [normL2Pipe_sq_eq_integral hc, normL2Pipe_sq_eq_integral hf]
  refine integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    (ae_of_all _ fun x => ?_)
  have h1 : ‖f x c‖ ≤ ‖f x‖ := PiLp.norm_apply_le (f x) c
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma normL2Pipe_vec_sq_eq_sum_comp {Lz : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 2 (pipeMeasure Lz)) :
    normL2Pipe Lz f ^ 2 = ∑ c : Fin 3, normL2Pipe Lz (fun x => f x c) ^ 2 := by
  have hc (c : Fin 3) : MemLp (fun x => f x c) 2 (pipeMeasure Lz) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).comp_memLp' hf
  have hi (c : Fin 3) : Integrable (fun x => ‖f x c‖ ^ 2) (pipeMeasure Lz) :=
    (memLp_two_iff_integrable_sq_norm (hc c).aestronglyMeasurable).mp (hc c)
  rw [normL2Pipe_sq_eq_integral hf]
  simp_rw [fun c => normL2Pipe_sq_eq_integral (hc c)]
  rw [← integral_finsetSum _ fun c _ => hi c]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq]

private lemma weakDerivPipe_congr_ae_vec {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (h : f =ᵐ[pipeMeasure Lz] g) (i : Fin 3) :
    weakDerivPipe Lz i f =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i g := by
  have hiff (u : Space3 → Space3) : HasWeakDerivPipe Lz i f u ↔ HasWeakDerivPipe Lz i g u :=
    ⟨fun hf => weak_congr hf h (ae_of_all _ fun _ => rfl),
     fun hg => weak_congr hg h.symm (ae_of_all _ fun _ => rfl)⟩
  by_cases hex : ∃ u, HasWeakDerivPipe Lz i f u
  · have hex' : ∃ u, HasWeakDerivPipe Lz i g u := hex.imp fun u hu => (hiff u).mp hu
    have hf_spec : HasWeakDerivPipe Lz i f (weakDerivPipe Lz i f) := by
      unfold weakDerivPipe; rw [dite_eq_left hex]; exact hex.choose_spec
    have hg_spec : HasWeakDerivPipe Lz i g (weakDerivPipe Lz i g) := by
      unfold weakDerivPipe; rw [dite_eq_left hex']; exact hex'.choose_spec
    exact weak_unique hL hf_spec ((hiff _).mpr hg_spec)
  · have hex' : ¬ ∃ u, HasWeakDerivPipe Lz i g u := fun ⟨u, hu⟩ => hex ⟨u, (hiff u).mpr hu⟩
    unfold weakDerivPipe; rw [dite_eq_right hex, dite_eq_right hex']

private lemma weakDerivPipe_eq_pipeD_ae {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (hper : IsAxialPeriodic Lz f) (i : Fin 3) :
    weakDerivPipe Lz i f =ᵐ[pipeMeasure Lz] pipeD i f :=
  real_weakDerivPipe_eq_ae hL (real_vector_classical hL hf.continuousOn
    ((hf.mono open_sub_closed).differentiableOn (by simp))
    (pipeD_smooth hf i).continuousOn (fun _ hx => (pipeD_eq_partial3 f i hx).symm)
    (fun x _ => hper x))

private lemma weakDerivPipe2_eq_pipeD_ae {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (hper : IsAxialPeriodic Lz f) (i j : Fin 3) :
    weakDerivPipe Lz i (weakDerivPipe Lz j f) =ᵐ[pipeMeasure Lz] pipeD i (pipeD j f) :=
  (weakDerivPipe_congr_ae_vec hL (weakDerivPipe_eq_pipeD_ae hL hf hper j) i).trans
    (weakDerivPipe_eq_pipeD_ae hL (pipeD_smooth hf j) (pipeD_periodic hper j) i)

private lemma weakDerivPipe3_eq_pipeD_ae {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (hper : IsAxialPeriodic Lz f) (i j k : Fin 3) :
    weakDerivPipe Lz i (weakDerivPipe Lz j (weakDerivPipe Lz k f)) =ᵐ[pipeMeasure Lz]
      pipeD i (pipeD j (pipeD k f)) :=
  (weakDerivPipe_congr_ae_vec hL (weakDerivPipe2_eq_pipeD_ae hL hf hper j k) i).trans
    (weakDerivPipe_eq_pipeD_ae hL (pipeD_smooth (pipeD_smooth hf k) j)
      (pipeD_periodic (pipeD_periodic hper k) j) i)

private lemma normL2Pipe_pipeD2_le_normH2Pipe {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (hper : IsAxialPeriodic Lz f) (i j : Fin 3) :
    normL2Pipe Lz (pipeD i (pipeD j f)) ≤ normH2Pipe Lz f := by
  rw [← normL2Pipe_congr_ae (weakDerivPipe2_eq_pipeD_ae hL hf hper i j)]
  have h1 : normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j f)) ≤ normHessL2Pipe Lz f := by
    unfold normHessL2Pipe
    refine Real.le_sqrt_of_sq_le ?_
    calc normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j f)) ^ 2
        ≤ ∑ b : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz b f)) ^ 2 :=
          Finset.single_le_sum (f := fun b : Fin 3 => normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz b f)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b f)) ^ 2 :=
          Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 3, normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b f)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : normHessL2Pipe Lz f ≤ normH2Pipe Lz f := by
    unfold normH2Pipe
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  exact h1.trans h2

private lemma normD3L2Pipe_sq_eq_pipeD {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (hper : IsAxialPeriodic Lz f) :
    normD3L2Pipe Lz f ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, normL2Pipe Lz (pipeD i (pipeD j (pipeD k f))) ^ 2 := by
  unfold normD3L2Pipe
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [normL2Pipe_congr_ae (weakDerivPipe3_eq_pipeD_ae hL hf hper i j k)]

private lemma partial3_congr_nhds' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space3 → F} {x : Space3} (i : Fin 3) (h : f =ᶠ[𝓝 x] g) :
    partial3 i f x = partial3 i g x := by
  unfold partial3; rw [h.fderiv_eq]

private lemma pipeD2_eq_partial3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space3 → F) (i j : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
    pipeD i (pipeD j f) x = partial3 i (partial3 j f) x := by
  rw [pipeD_eq_partial3 _ i hx]
  refine partial3_congr_nhds' i ?_
  filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using pipeD_eq_partial3 f j hy

private lemma pipeD3_eq_partial3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space3 → F) (i j k : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
    pipeD i (pipeD j (pipeD k f)) x = partial3 i (partial3 j (partial3 k f)) x := by
  rw [pipeD_eq_partial3 _ i hx]
  refine partial3_congr_nhds' i ?_
  filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using pipeD2_eq_partial3 f j k hy

private lemma pipeD_comm_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe) {x : Space3} (hx : x ∈ PipeOpen) (i j : Fin 3) :
    pipeD i (pipeD j f) x = pipeD j (pipeD i f) x := by
  rw [pipeD2_eq_partial3 f i j hx, pipeD2_eq_partial3 f j i hx]
  exact commute_partial_gen (hf.mono open_sub_closed) hx i j

private lemma pipeD_comp_eq {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe)
    {x : Space3} (hx : x ∈ PipeOpen) (i c : Fin 3) :
    pipeD i f x c = partial3 i (fun y => f y c) x := by
  rw [pipeD_eq_partial3 f i hx]
  exact (component_partial (((hf.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)) i c).symm

private lemma pipeD2_comp_eq {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe)
    {x : Space3} (hx : x ∈ PipeOpen) (i j c : Fin 3) :
    pipeD i (pipeD j f) x c = partial3 i (partial3 j (fun y => f y c)) x := by
  rw [pipeD_comp_eq (pipeD_smooth hf j) hx i c]
  refine partial3_congr_nhds' i ?_
  filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using pipeD_comp_eq hf hy j c

private lemma pipeD3_comp_eq {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe)
    {x : Space3} (hx : x ∈ PipeOpen) (i j k c : Fin 3) :
    pipeD i (pipeD j (pipeD k f)) x c =
      partial3 i (partial3 j (partial3 k (fun y => f y c))) x := by
  rw [pipeD_comp_eq (pipeD_smooth (pipeD_smooth hf k) j) hx i c]
  refine partial3_congr_nhds' i ?_
  filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using pipeD2_comp_eq hf hy j k c

private lemma partial3_const_mul {f : Space3 → ℝ} (a : ℝ) {x : Space3} (i : Fin 3) :
    partial3 i (fun y => a * f y) x = a * partial3 i f x := by
  unfold partial3
  change fderiv ℝ (a • f) x (basis3 i) = a * fderiv ℝ f x (basis3 i)
  rw [fderiv_const_smul_field]; rfl

private lemma partial3_add' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space3 → F} {x : Space3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => f y + g y) x = partial3 i f x + partial3 i g x := by
  unfold partial3; rw [fderiv_fun_add hf hg]; rfl

private lemma partial3_sub' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space3 → F} {x : Space3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => f y - g y) x = partial3 i f x - partial3 i g x := by
  unfold partial3; rw [fderiv_fun_sub hf hg]; rfl

private lemma partial3_mul' {f g : Space3 → ℝ} {x : Space3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => f y * g y) x = f x * partial3 i g x + g x * partial3 i f x := by
  unfold partial3
  rw [fderiv_fun_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

private lemma partial3_sum' {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → Space3 → F} {x : Space3} (j : Fin 3)
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partial3 j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, partial3 j (f i) x := by
  unfold partial3; rw [fderiv_fun_sum hd, sum_apply]

/-- Divergence of the Laplacian of a smooth divergence-free vector field vanishes on `PipeOpen`. -/
private lemma div3R_lap3R_eq_zero {w : Space3 → Space3} (hw : ContDiffOn ℝ ∞ w closedPipe)
    (hw_div : ∀ x ∈ PipeOpen, div3R w x = 0) {x : Space3} (hx : x ∈ PipeOpen) :
    div3R (lap3R w) x = 0 := by
  have hwo := hw.mono open_sub_closed
  have hwc (c : Fin 3) : ContDiffOn ℝ ∞ (fun y => w y c) PipeOpen :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hwo
  have hstep (c : Fin 3) : partial3 c (fun y => lap3R w y c) x =
      ∑ j : Fin 3, partial3 j (partial3 j (partial3 c (fun y => w y c))) x := by
    have hl : (fun y => lap3R w y c) = fun y => ∑ j : Fin 3, partial3 j (partial3 j (fun z => w z c)) y := rfl
    rw [hl, partial3_sum' Finset.univ c fun j _ =>
      ((partial3_smooth (partial3_smooth (hwc c) j) j).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [commute_partial_gen (partial3_smooth (hwc c) j) hx c j]
    refine partial3_congr_nhds' j ?_
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using commute_partial_gen (hwc c) hy c j
  unfold div3R
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hd1 (c : Fin 3) : DifferentiableAt ℝ (partial3 j (partial3 c (fun y => w y c))) x :=
    ((partial3_smooth (partial3_smooth (hwc c) c) j).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [← partial3_sum' Finset.univ j fun c _ => hd1 c]
  have hev : (fun y => ∑ c : Fin 3, partial3 j (partial3 c (fun z => w z c)) y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
    have hd0 (c : Fin 3) : DifferentiableAt ℝ (partial3 c (fun z => w z c)) y :=
      ((partial3_smooth (hwc c) c).contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp)
    rw [← partial3_sum' Finset.univ j fun c _ => hd0 c]
    have hev0 : (fun z => ∑ c : Fin 3, partial3 c (fun u => w u c) z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz using hw_div z hz
    rw [partial3_congr_nhds' j hev0]; unfold partial3; simp
  rw [partial3_congr_nhds' j hev]; unfold partial3; simp

/-- Commutator `[L, ∂_k]` on `PipeOpen` for any smooth scalar `f`:
`x₀ ∂₁(∂_k f) - x₁ ∂₀(∂_k f) = ∂_k(L f) - δ_{k,0} ∂₁ f + δ_{k,1} ∂₀ f`. -/
private lemma ang_partial3_comm {f : Space3 → ℝ} (hf : ContDiffOn ℝ ∞ f closedPipe)
    {x : Space3} (hx : x ∈ PipeOpen) (k : Fin 2) :
    x 0 * partial3 1 (partial3 k.castSucc f) x - x 1 * partial3 0 (partial3 k.castSucc f) x =
      partial3 k.castSucc (angDeriv3 f) x +
      (if k = 0 then -partial3 1 f x else partial3 0 f x) := by
  have hfo := hf.mono open_sub_closed
  have hev : angDeriv3 f =ᶠ[𝓝 x] fun y => y 0 * partial3 1 f y - y 1 * partial3 0 f y := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
    unfold angDeriv3; rw [pipeD_eq_partial3 f 1 hy, pipeD_eq_partial3 f 0 hy]; rfl
  have hd0 : DifferentiableAt ℝ (partial3 0 f) x :=
    ((partial3_smooth hfo 0).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (partial3 1 f) x :=
    ((partial3_smooth hfo 1).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hx0 : DifferentiableAt ℝ (fun y : Space3 => y 0) x :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).differentiableAt
  have hx1 : DifferentiableAt ℝ (fun y : Space3 => y 1) x :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).differentiableAt
  have hp0 : partial3 k.castSucc (fun y : Space3 => y 0) x = if k = 0 then 1 else 0 := by
    unfold partial3
    change fderiv ℝ (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) x (basis3 k.castSucc) = _
    rw [ContinuousLinearMap.fderiv]; fin_cases k <;> simp [basis3]
  have hp1 : partial3 k.castSucc (fun y : Space3 => y 1) x = if k = 1 then 1 else 0 := by
    unfold partial3
    change fderiv ℝ (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ) x (basis3 k.castSucc) = _
    rw [ContinuousLinearMap.fderiv]; fin_cases k <;> simp [basis3]
  rw [partial3_congr_nhds' k.castSucc hev, partial3_sub' k.castSucc (hx0.fun_mul hd1) (hx1.fun_mul hd0),
    partial3_mul' k.castSucc hx0 hd1, partial3_mul' k.castSucc hx1 hd0, hp0, hp1,
    commute_partial_gen hfo hx k.castSucc 1, commute_partial_gen hfo hx k.castSucc 0]
  fin_cases k <;> simp <;> ring

/-! ## 2. General stationary 3D pipe Stokes `H³` regularity -/

/-- Explicit `H³` stationary Stokes constant depending only on `(Lz, hL, HL)`. -/
def pipeStokesH3Const (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  30000 * stokesKe Lz hL HL

lemma pipeStokesH3Const_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ pipeStokesH3Const Lz hL HL := by
  unfold pipeStokesH3Const
  linarith [stokesKe_ge_one Lz hL HL]

set_option maxHeartbeats 1600000 in
/-- General stationary 3D pipe Stokes `H³` regularity:
for smooth `Lz`-periodic `(w, π, S)` on `closedPipe` with `w = 0` on `∂D`, `div w = 0`,
zero axial mean `∫₀^{Lz} w = 0`, and `-ν Δw + ∇π = S` on `PipeOpen`,
we obtain `ν * normH3Pipe Lz w ≤ pipeStokesH3Const Lz hL HL * normH1Pipe Lz S`. -/
theorem pipe_stokes_H3_general {Lz ν : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν)
    {w S : Space3 → Space3} {π : Space3 → ℝ}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hπ : ContDiffOn ℝ ∞ π closedPipe) (hS : ContDiffOn ℝ ∞ S closedPipe)
    (hw_per : IsAxialPeriodic Lz w) (hπ_per : IsAxialPeriodic Lz π) (hS_per : IsAxialPeriodic Lz S)
    (hw_wall : ∀ x, radSq3 x = 1 → w x = 0)
    (hw_div : ∀ x ∈ PipeOpen, div3R w x = 0)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    (heq : ∀ x ∈ PipeOpen, -(ν • lap3R w x) + grad3R π x = S x) :
    ν * normH3Pipe Lz w ≤ pipeStokesH3Const Lz hL HL * normH1Pipe Lz S := by
  set K := stokesKe Lz hL HL
  set M := normH1Pipe Lz S
  have hK1 : 1 ≤ K := stokesKe_ge_one Lz hL HL
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hKM0 : 0 ≤ K * M := mul_nonneg hK0 hM0
  have hwo := hw.mono open_sub_closed
  have hπo := hπ.mono open_sub_closed
  have hSo := hS.mono open_sub_closed
  -- Step A: `H²` bounds for `w`, `pipeD 2 w`, `rotVec3 w` and `∇π`, `∇(∂₂π)`, `∇(Lπ)`
  obtain ⟨hH2_w, hgrad_π⟩ :=
    pipe_stokes_H2_general hL HL hν hw hπ hS hw_per hπ_per hw_wall hw_div hw_zero heq
  obtain ⟨⟨hH2_dzw, hgrad_dzπ⟩, ⟨hH2_rotw, hgrad_angπ⟩, hdzS_le, hrotS_le⟩ :=
    pipe_stokes_dz_and_rot_H2 hL HL hν hw hπ hS hw_per hπ_per hS_per hw_wall hw_div hw_zero heq
  have hS_L2_le : normL2Pipe Lz S ≤ M := normL2Pipe_le_normH1Pipe S
  have hνH2_w : ν * normH2Pipe Lz w ≤ K * M :=
    hH2_w.trans (mul_le_mul_of_nonneg_left hS_L2_le hK0)
  have hνH2_dzw : ν * normH2Pipe Lz (pipeD 2 w) ≤ K * M :=
    hH2_dzw.trans (mul_le_mul_of_nonneg_left hdzS_le hK0)
  have hνH2_rotw : ν * normH2Pipe Lz (rotVec3 w) ≤ 4 * K * M := by
    calc ν * normH2Pipe Lz (rotVec3 w) ≤ K * normL2Pipe Lz (rotVec3 S) := hH2_rotw
      _ ≤ K * (4 * M) := mul_le_mul_of_nonneg_left hrotS_le hK0
      _ = 4 * K * M := by ring
  have hgrad_π_le : normL2Pipe Lz (grad3R π) ≤ 4 * K * M := by
    calc normL2Pipe Lz (grad3R π) ≤ (1 + 3 * K) * normL2Pipe Lz S := hgrad_π
      _ ≤ (4 * K) * M := mul_le_mul (by linarith) hS_L2_le ENNReal.toReal_nonneg (by positivity)
      _ = 4 * K * M := by ring
  have hgrad_dzπ_le : normL2Pipe Lz (grad3R (pipeD 2 π)) ≤ 4 * K * M := by
    calc normL2Pipe Lz (grad3R (pipeD 2 π)) ≤ (1 + 3 * K) * normL2Pipe Lz (pipeD 2 S) := hgrad_dzπ
      _ ≤ (4 * K) * M := mul_le_mul (by linarith) hdzS_le ENNReal.toReal_nonneg (by positivity)
      _ = 4 * K * M := by ring
  have hgrad_angπ_le : normL2Pipe Lz (grad3R (angDeriv3 π)) ≤ 16 * K * M := by
    calc normL2Pipe Lz (grad3R (angDeriv3 π)) ≤ (1 + 3 * K) * normL2Pipe Lz (rotVec3 S) := hgrad_angπ
      _ ≤ (4 * K) * (4 * M) := mul_le_mul (by linarith) hrotS_le ENNReal.toReal_nonneg (by positivity)
      _ = 16 * K * M := by ring
  -- Step B: Horizontal Hessian of pressure `π` via `pipe_horiz_hess_le_lap_and_ang`
  have hπ_hess := pipe_horiz_hess_le_lap_and_ang hL hπ (fun x _ => hπ_per x)
  have hπ_lap_eq : ∀ x ∈ PipeOpen,
      partial3 0 (partial3 0 π) x + partial3 1 (partial3 1 π) x =
        div3R S x - partial3 2 (partial3 2 π) x := by
    intro x hx
    have hgrad_eq : grad3R π =ᶠ[𝓝 x] fun y => S y + ν • lap3R w y := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      have h1 := heq y hy
      rw [← sub_eq_zero] at h1 ⊢; rw [← h1]; abel
    have hlap_sm : ContDiffOn ℝ ∞ (lap3R w) PipeOpen := by
      have he : lap3R w = fun y => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
          (fun c => ∑ j : Fin 3, partial3 j (partial3 j (fun z => w z c)) y) := rfl
      rw [he]
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun c => ContDiffOn.sum fun j _ =>
          partial3_smooth (partial3_smooth ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hwo) j) j)
    have hdiv_eq : div3R (grad3R π) x = div3R S x + ν * div3R (lap3R w) x := by
      unfold div3R
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev_i : (fun y => grad3R π y i) =ᶠ[𝓝 x] fun y => S y i + ν * lap3R w y i := by
        filter_upwards [hgrad_eq] with y hy
        rw [hy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hdS : DifferentiableAt ℝ (fun y => S y i) x :=
        (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hSo).contDiffAt
          (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
      have hdL : DifferentiableAt ℝ (fun y => lap3R w y i) x :=
        (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hlap_sm).contDiffAt
          (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
      rw [partial3_congr_nhds' i hev_i, partial3_add' i hdS (hdL.const_mul ν), partial3_const_mul ν i]
    rw [div3R_lap3R_eq_zero hw hw_div hx, mul_zero, add_zero] at hdiv_eq
    have hdiv_grad : div3R (grad3R π) x =
        partial3 0 (partial3 0 π) x + partial3 1 (partial3 1 π) x + partial3 2 (partial3 2 π) x := by
      unfold div3R; rw [Fin.sum_univ_three]; rfl
    linarith
  have hB1 : normL2Pipe Lz (fun x => partial3 0 (partial3 0 π) x + partial3 1 (partial3 1 π) x) ≤
      7 * K * M := by
    have hae : (fun x => partial3 0 (partial3 0 π) x + partial3 1 (partial3 1 π) x) =ᵐ[pipeMeasure Lz]
        fun x => (pipeD 0 S x 0 + pipeD 1 S x 1 + pipeD 2 S x 2) - grad3R (pipeD 2 π) x 2 := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [hπ_lap_eq x hx.1]
      have hdivS : div3R S x = pipeD 0 S x 0 + pipeD 1 S x 1 + pipeD 2 S x 2 := by
        unfold div3R; rw [Fin.sum_univ_three]
        simp only [pipeD_comp_eq hS hx.1]
      have hd22 : partial3 2 (partial3 2 π) x = grad3R (pipeD 2 π) x 2 := by
        change partial3 2 (partial3 2 π) x = partial3 2 (pipeD 2 π) x
        refine partial3_congr_nhds' 2 ?_
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using (pipeD_eq_partial3 π 2 hy).symm
      rw [hdivS, hd22]
    have hmS (i : Fin 3) : MemLp (fun x => pipeD i S x i) 2 (pipeMeasure Lz) :=
      memLp_closed ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
        (pipeD_smooth hS i).continuousOn)
    have hm01 : MemLp (fun x => pipeD 0 S x 0 + pipeD 1 S x 1) 2 (pipeMeasure Lz) := (hmS 0).add (hmS 1)
    have hm012 : MemLp (fun x => pipeD 0 S x 0 + pipeD 1 S x 1 + pipeD 2 S x 2) 2 (pipeMeasure Lz) := hm01.add (hmS 2)
    have hmP : MemLp (fun x => grad3R (pipeD 2 π) x 2) 2 (pipeMeasure Lz) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : Space3 →L[ℝ] ℝ).comp_memLp'
        (grad3R_memLp_closed (pipeD_smooth hπ 2))
    rw [normL2Pipe_congr_ae hae]
    have htri := normL2Pipe_sub_le' hm012 hmP
    have htri1 := normL2Pipe_add_le' hm01 (hmS 2)
    have htri0 := normL2Pipe_add_le' (hmS 0) (hmS 1)
    have hSi (i : Fin 3) : normL2Pipe Lz (fun x => pipeD i S x i) ≤ M :=
      (normL2Pipe_comp_le (memLp_closed (pipeD_smooth hS i).continuousOn) i).trans
        (normL2Pipe_pipeD_le_normH1Pipe hL hS hS_per i)
    have hP2 : normL2Pipe Lz (fun x => grad3R (pipeD 2 π) x 2) ≤ 4 * K * M :=
      (normL2Pipe_comp_le (grad3R_memLp_closed (pipeD_smooth hπ 2)) 2).trans hgrad_dzπ_le
    nlinarith [htri, htri1, htri0, hSi 0, hSi 1, hSi 2, hP2, hK1, hM0]
  have hB2 : Real.sqrt (∑ i : Fin 2, normL2Pipe Lz
      (partial3 i.castSucc (fun y => y 0 * partial3 1 π y - y 1 * partial3 0 π y)) ^ 2) ≤ 16 * K * M := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hterm (i : Fin 2) : normL2Pipe Lz
        (partial3 i.castSucc (fun y => y 0 * partial3 1 π y - y 1 * partial3 0 π y)) =
        normL2Pipe Lz (fun x => grad3R (angDeriv3 π) x i.castSucc) := by
      refine normL2Pipe_congr_ae ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      change partial3 i.castSucc (fun y => y 0 * partial3 1 π y - y 1 * partial3 0 π y) x =
        partial3 i.castSucc (angDeriv3 π) x
      refine partial3_congr_nhds' i.castSucc ?_
      filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
      unfold angDeriv3; rw [pipeD_eq_partial3 π 1 hy, pipeD_eq_partial3 π 0 hy]; rfl
    simp_rw [hterm]
    have hsum : ∑ i : Fin 2, normL2Pipe Lz (fun x => grad3R (angDeriv3 π) x i.castSucc) ^ 2 ≤
        normL2Pipe Lz (grad3R (angDeriv3 π)) ^ 2 := by
      rw [normL2Pipe_vec_sq_eq_sum_comp (grad3R_memLp_closed (angDeriv3_smooth hπ)),
        Fin.sum_univ_two, Fin.sum_univ_three]
      simp only [Fin.castSucc_zero, Fin.castSucc_one]
      linarith [sq_nonneg (normL2Pipe Lz (fun x => grad3R (angDeriv3 π) x 2))]
    exact hsum.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hgrad_angπ_le 2)
  have hB3 : Real.sqrt (∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc π) ^ 2) ≤ 4 * K * M := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsum : ∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc π) ^ 2 ≤
        normL2Pipe Lz (grad3R π) ^ 2 := by
      rw [normL2Pipe_vec_sq_eq_sum_comp (grad3R_memLp_closed hπ), Fin.sum_univ_two, Fin.sum_univ_three]
      change normL2Pipe Lz (partial3 0 π) ^ 2 + normL2Pipe Lz (partial3 1 π) ^ 2 ≤
        normL2Pipe Lz (partial3 0 π) ^ 2 + normL2Pipe Lz (partial3 1 π) ^ 2 + normL2Pipe Lz (partial3 2 π) ^ 2
      linarith [sq_nonneg (normL2Pipe Lz (partial3 2 π))]
    exact hsum.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hgrad_π_le 2)
  have hπ_hess_le : Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2,
      normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc π)) ^ 2) ≤ 270 * K * M := by
    linarith [hπ_hess, hB1, hB2, hB3]
  have hπ_d2_le (a : Fin 2) (c : Fin 3) :
      normL2Pipe Lz (partial3 a.castSucc (partial3 c π)) ≤ 270 * K * M := by
    fin_cases c
    · have hsq : normL2Pipe Lz (partial3 a.castSucc (partial3 (0 : Fin 2).castSucc π)) ^ 2 ≤
          ∑ i : Fin 2, ∑ j : Fin 2, normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc π)) ^ 2 :=
        (Finset.single_le_sum (f := fun j : Fin 2 => normL2Pipe Lz (partial3 a.castSucc (partial3 j.castSucc π)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)).trans
          (Finset.single_le_sum (f := fun i : Fin 2 => ∑ j : Fin 2, normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc π)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
      exact (Real.le_sqrt_of_sq_le hsq).trans hπ_hess_le
    · have hsq : normL2Pipe Lz (partial3 a.castSucc (partial3 (1 : Fin 2).castSucc π)) ^ 2 ≤
          ∑ i : Fin 2, ∑ j : Fin 2, normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc π)) ^ 2 :=
        (Finset.single_le_sum (f := fun j : Fin 2 => normL2Pipe Lz (partial3 a.castSucc (partial3 j.castSucc π)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 1)).trans
          (Finset.single_le_sum (f := fun i : Fin 2 => ∑ j : Fin 2, normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc π)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
      exact (Real.le_sqrt_of_sq_le hsq).trans hπ_hess_le
    · change normL2Pipe Lz (partial3 a.castSucc (partial3 2 π)) ≤ 270 * K * M
      have hae : partial3 a.castSucc (partial3 2 π) =ᵐ[pipeMeasure Lz]
          fun x => grad3R (pipeD 2 π) x a.castSucc := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        change partial3 a.castSucc (partial3 2 π) x = partial3 a.castSucc (pipeD 2 π) x
        refine partial3_congr_nhds' a.castSucc ?_
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using (pipeD_eq_partial3 π 2 hy).symm
      rw [normL2Pipe_congr_ae hae]
      exact ((normL2Pipe_comp_le (grad3R_memLp_closed (pipeD_smooth hπ 2)) a.castSucc).trans hgrad_dzπ_le).trans
        (by nlinarith)
  -- Step C: Horizontal 3rd derivatives of `w` via `pipe_horiz_hess_le_lap_and_ang`
  have hhoriz_3 (i j k : Fin 2) (c : Fin 3) :
      ν * normL2Pipe Lz (fun x => pipeD i.castSucc (pipeD j.castSucc (pipeD k.castSucc w)) x c) ≤
        2860 * K * M := by
    let g : Space3 → ℝ := fun x => ν * pipeD k.castSucc w x c
    have hg_sm : ContDiffOn ℝ ∞ g closedPipe :=
      contDiffOn_const.mul ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (pipeD_smooth hw k.castSucc))
    have hg_per : IsAxialPeriodic Lz g := fun x => by
      dsimp only [g]; rw [pipeD_periodic hw_per k.castSucc x]
    have hg_hess := pipe_horiz_hess_le_lap_and_ang hL hg_sm (fun x _ => hg_per x)
    have hwc_cl (d : Fin 3) : ContDiffOn ℝ ∞ (fun y => w y d) closedPipe :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) d : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw
    have hwc_o (d : Fin 3) : ContDiffOn ℝ ∞ (fun y => w y d) PipeOpen := (hwc_cl d).mono open_sub_closed
    have hg_eq_open : ∀ x ∈ PipeOpen, g x = ν * partial3 k.castSucc (fun y => w y c) x := fun x hx => by
      dsimp only [g]; rw [pipeD_comp_eq hw hx k.castSucc c]
    have hg_d1_open (a : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
        partial3 a g x = ν * pipeD a (pipeD k.castSucc w) x c := by
      have hev : g =ᶠ[𝓝 x] fun y => ν * pipeD k.castSucc w y c := Eventually.of_forall fun _ => rfl
      rw [partial3_congr_nhds' a hev, partial3_const_mul ν a, pipeD_comp_eq (pipeD_smooth hw k.castSucc) hx a c]
    have hg_d2_open (a b : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
        partial3 a (partial3 b g) x = ν * pipeD a (pipeD b (pipeD k.castSucc w)) x c := by
      have hev : partial3 b g =ᶠ[𝓝 x] fun y => ν * pipeD b (pipeD k.castSucc w) y c := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hg_d1_open b hy
      rw [partial3_congr_nhds' a hev, partial3_const_mul ν a,
        pipeD_comp_eq (pipeD_smooth (pipeD_smooth hw k.castSucc) b) hx a c]
    -- Term C1: horizontal Laplacian of `g`
    have hC1 : normL2Pipe Lz (fun x => partial3 0 (partial3 0 g) x + partial3 1 (partial3 1 g) x) ≤
        272 * K * M := by
      have hae : (fun x => partial3 0 (partial3 0 g) x + partial3 1 (partial3 1 g) x) =ᵐ[pipeMeasure Lz]
          fun x => (partial3 k.castSucc (partial3 c π) x - pipeD k.castSucc S x c) -
            ν * pipeD k.castSucc (pipeD 2 (pipeD 2 w)) x c := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
        have hlap_eq : partial3 0 (partial3 0 g) x + partial3 1 (partial3 1 g) x +
            partial3 2 (partial3 2 g) x = partial3 k.castSucc (partial3 c π) x - pipeD k.castSucc S x c := by
          have hsum3 : partial3 0 (partial3 0 g) x + partial3 1 (partial3 1 g) x +
              partial3 2 (partial3 2 g) x =
              ∑ j : Fin 3, partial3 k.castSucc (fun y => ν * partial3 j (partial3 j (fun z => w z c)) y) x := by
            rw [Fin.sum_univ_three]
            have hterm (j : Fin 3) : partial3 j (partial3 j g) x =
                partial3 k.castSucc (fun y => ν * partial3 j (partial3 j (fun z => w z c)) y) x := by
              rw [hg_d2_open j j hx.1, pipeD3_comp_eq hw hx.1 j j k.castSucc c, partial3_const_mul ν k.castSucc]
              congr 1
              have hev1 : partial3 j (partial3 k.castSucc (fun z => w z c)) =ᶠ[𝓝 x]
                  partial3 k.castSucc (partial3 j (fun z => w z c)) := by
                filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
                exact commute_partial_gen (hwc_o c) hy j k.castSucc
              rw [partial3_congr_nhds' j hev1,
                commute_partial_gen (partial3_smooth (hwc_o c) j) hx.1 j k.castSucc]
            rw [hterm 0, hterm 1, hterm 2]
          rw [hsum3]
          have hd_j (j : Fin 3) : DifferentiableAt ℝ (fun y => ν * partial3 j (partial3 j (fun z => w z c)) y) x :=
            (((partial3_smooth (partial3_smooth (hwc_o c) j) j).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)).const_mul ν
          rw [← partial3_sum' Finset.univ k.castSucc fun j _ => hd_j j]
          have hev_eq : (fun y => ∑ j : Fin 3, ν * partial3 j (partial3 j (fun z => w z c)) y) =ᶠ[𝓝 x]
              fun y => partial3 c π y - S y c := by
            filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
            have h1 := congrArg (fun v : Space3 => v c) (heq y hy)
            simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h1
            have h2 : ∑ j : Fin 3, ν * partial3 j (partial3 j (fun z => w z c)) y = ν * lap3R w y c := by
              rw [← Finset.mul_sum]; rfl
            rw [h2]; change ν * lap3R w y c = grad3R π y c - S y c; linarith
          have hdπ : DifferentiableAt ℝ (partial3 c π) x :=
            ((partial3_smooth hπo c).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
          have hdS : DifferentiableAt ℝ (fun y => S y c) x :=
            (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hSo).contDiffAt
              (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
          rw [partial3_congr_nhds' k.castSucc hev_eq, partial3_sub' k.castSucc hdπ hdS,
            pipeD_comp_eq hS hx.1 k.castSucc c]
        have hd22_comm : partial3 2 (partial3 2 g) x = ν * pipeD k.castSucc (pipeD 2 (pipeD 2 w)) x c := by
          rw [hg_d2_open 2 2 hx.1, pipeD3_comp_eq hw hx.1 2 2 k.castSucc c,
            pipeD3_comp_eq hw hx.1 k.castSucc 2 2 c]
          congr 1
          have hev1 : partial3 2 (partial3 k.castSucc (fun z => w z c)) =ᶠ[𝓝 x]
              partial3 k.castSucc (partial3 2 (fun z => w z c)) := by
            filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
            exact commute_partial_gen (hwc_o c) hy 2 k.castSucc
          rw [partial3_congr_nhds' 2 hev1,
            commute_partial_gen (partial3_smooth (hwc_o c) 2) hx.1 2 k.castSucc]
        linarith
      have hm1 : MemLp (partial3 k.castSucc (partial3 c π)) 2 (pipeMeasure Lz) :=
        (memLp_closed (pipeD_smooth (pipeD_smooth hπ c) k.castSucc).continuousOn).ae_eq
          (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using pipeD2_eq_partial3 π k.castSucc c hx.1)
      have hm2 : MemLp (fun x => pipeD k.castSucc S x c) 2 (pipeMeasure Lz) :=
        memLp_closed ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
          (pipeD_smooth hS k.castSucc).continuousOn)
      have hm3 : MemLp (fun x => ν * pipeD k.castSucc (pipeD 2 (pipeD 2 w)) x c) 2 (pipeMeasure Lz) :=
        (memLp_closed ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
          (pipeD_smooth (pipeD_smooth (pipeD_smooth hw 2) 2) k.castSucc).continuousOn)).const_mul ν
      have hm12 : MemLp (fun x => partial3 k.castSucc (partial3 c π) x - pipeD k.castSucc S x c) 2 (pipeMeasure Lz) :=
        hm1.sub hm2
      rw [normL2Pipe_congr_ae hae]
      have htri := normL2Pipe_sub_le' hm12 hm3
      have htri1 := normL2Pipe_sub_le' hm1 hm2
      have h1 := hπ_d2_le k c
      have h2 : normL2Pipe Lz (fun x => pipeD k.castSucc S x c) ≤ M :=
        (normL2Pipe_comp_le (memLp_closed (pipeD_smooth hS k.castSucc).continuousOn) c).trans
          (normL2Pipe_pipeD_le_normH1Pipe hL hS hS_per k.castSucc)
      have h3 : normL2Pipe Lz (fun x => ν * pipeD k.castSucc (pipeD 2 (pipeD 2 w)) x c) ≤ K * M := by
        have hsm : normL2Pipe Lz (fun x => ν * pipeD k.castSucc (pipeD 2 (pipeD 2 w)) x c) =
            ν * normL2Pipe Lz (fun x => pipeD k.castSucc (pipeD 2 (pipeD 2 w)) x c) := by
          simpa [smul_eq_mul, abs_of_pos hν] using
            normL2Pipe_smul (Lz := Lz) ν (fun x => pipeD k.castSucc (pipeD 2 (pipeD 2 w)) x c)
        rw [hsm]
        have hle := (normL2Pipe_comp_le
          (memLp_closed (pipeD_smooth (pipeD_smooth (pipeD_smooth hw 2) 2) k.castSucc).continuousOn) c).trans
          (normL2Pipe_pipeD2_le_normH2Pipe hL (pipeD_smooth hw 2) (pipeD_periodic hw_per 2) k.castSucc 2)
        exact (mul_le_mul_of_nonneg_left hle hν.le).trans hνH2_dzw
      nlinarith [htri, htri1, h1, h2, h3, hK1, hM0]
    -- Term C2: horizontal gradient of `L g`
    have hC2 : Real.sqrt (∑ i : Fin 2, normL2Pipe Lz
        (partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) ^ 2) ≤ 12 * K * M := by
      have hterm_le (i : Fin 2) :
          normL2Pipe Lz (partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) ≤
            6 * K * M := by
        let sgn_k : ℝ := if k = 0 then -1 else 1
        let k' : Fin 3 := if k = 0 then 1 else 0
        let corr_c : Space3 → ℝ := fun y =>
          if c = 0 then -pipeD i.castSucc (pipeD k.castSucc w) y 1
          else if c = 1 then pipeD i.castSucc (pipeD k.castSucc w) y 0
          else 0
        have hae : partial3 i.castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y) =ᵐ[pipeMeasure Lz]
            fun x => ν * pipeD i.castSucc (pipeD k.castSucc (rotVec3 w)) x c +
              (ν * corr_c x + ν * (sgn_k * pipeD i.castSucc (pipeD k' w) x c)) := by
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          have hL_eq : (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y) =ᶠ[𝓝 x]
              fun y => ν * (partial3 k.castSucc (fun z => rotVec3 w z c) y +
                (if c = 0 then -partial3 k.castSucc (fun z => w z 1) y
                 else if c = 1 then partial3 k.castSucc (fun z => w z 0) y
                 else 0) +
                sgn_k * partial3 k' (fun z => w z c) y) := by
            filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
            have hg1 : partial3 1 g y = ν * partial3 1 (partial3 k.castSucc (fun z => w z c)) y := by
              rw [hg_d1_open 1 hy, pipeD2_comp_eq hw hy 1 k.castSucc c]
            have hg0 : partial3 0 g y = ν * partial3 0 (partial3 k.castSucc (fun z => w z c)) y := by
              rw [hg_d1_open 0 hy, pipeD2_comp_eq hw hy 0 k.castSucc c]
            rw [hg1, hg0, show y 0 * (ν * partial3 1 (partial3 k.castSucc (fun z => w z c)) y) -
                y 1 * (ν * partial3 0 (partial3 k.castSucc (fun z => w z c)) y) =
                ν * (y 0 * partial3 1 (partial3 k.castSucc (fun z => w z c)) y -
                  y 1 * partial3 0 (partial3 k.castSucc (fun z => w z c)) y) by ring,
              ang_partial3_comm (hwc_cl c) hy k]
            congr 1
            have hang_rot : angDeriv3 (fun z => w z c) =ᶠ[𝓝 y] fun z =>
                rotVec3 w z c + (if c = 0 then -w z 1 else if c = 1 then w z 0 else 0) := by
              filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz
              have hc1 : angDeriv3 (fun u => w u c) z = angDeriv3 w z c := by
                unfold angDeriv3
                simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
                  pipeD_eq_partial3 (fun u => w u c) _ hz, pipeD_comp_eq hw hz]
              rw [hc1]
              unfold rotVec3
              fin_cases c <;> simp [mkSpace3]
            have hd_rot : DifferentiableAt ℝ (fun z => rotVec3 w z c) y :=
              (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
                ((rotVec3_smooth hw).mono open_sub_closed)).contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp)
            have hrem_d : DifferentiableAt ℝ (fun z => if c = 0 then -w z 1 else if c = 1 then w z 0 else 0) y := by
              fin_cases c
              · exact (((hwc_o 1).contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp)).neg
              · exact ((hwc_o 0).contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp)
              · exact differentiableAt_const 0
            have hrem_p : partial3 k.castSucc (fun z => if c = 0 then -w z 1 else if c = 1 then w z 0 else 0) y =
                if c = 0 then -partial3 k.castSucc (fun z => w z 1) y
                else if c = 1 then partial3 k.castSucc (fun z => w z 0) y
                else 0 := by
              fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
              · unfold partial3; rw [fderiv_fun_neg]; rfl
              · unfold partial3; simp
            rw [partial3_congr_nhds' k.castSucc hang_rot, partial3_add' k.castSucc hd_rot hrem_d, hrem_p]
            fin_cases k <;> simp [sgn_k, k']
          rw [partial3_congr_nhds' i.castSucc hL_eq, partial3_const_mul ν i.castSucc]
          have hd_t1 : DifferentiableAt ℝ (partial3 k.castSucc (fun z => rotVec3 w z c)) x :=
            ((partial3_smooth ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
              ((rotVec3_smooth hw).mono open_sub_closed)) k.castSucc).contDiffAt
              (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
          have hd_t2 : DifferentiableAt ℝ (fun y =>
              if c = 0 then -partial3 k.castSucc (fun z => w z 1) y
              else if c = 1 then partial3 k.castSucc (fun z => w z 0) y else 0) x := by
            fin_cases c
            · exact (((partial3_smooth (hwc_o 1) k.castSucc).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)).neg
            · exact ((partial3_smooth (hwc_o 0) k.castSucc).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
            · exact differentiableAt_const 0
          have hd_t3 : DifferentiableAt ℝ (fun y => sgn_k * partial3 k' (fun z => w z c) y) x :=
            (((partial3_smooth (hwc_o c) k').contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)).const_mul sgn_k
          rw [partial3_add' i.castSucc (hd_t1.fun_add hd_t2) hd_t3, partial3_add' i.castSucc hd_t1 hd_t2,
            partial3_const_mul sgn_k i.castSucc,
            ← pipeD2_comp_eq (rotVec3_smooth hw) hx.1 i.castSucc k.castSucc c,
            ← pipeD2_comp_eq hw hx.1 i.castSucc k' c]
          have hcorr_eq : partial3 i.castSucc (fun y =>
              if c = 0 then -partial3 k.castSucc (fun z => w z 1) y
              else if c = 1 then partial3 k.castSucc (fun z => w z 0) y else 0) x = corr_c x := by
            fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, corr_c]
            · rw [show partial3 i.castSucc (fun y => -partial3 k.castSucc (fun z => w z 1) y) x =
                  -partial3 i.castSucc (partial3 k.castSucc (fun z => w z 1)) x by
                    unfold partial3; rw [fderiv_fun_neg]; rfl,
                ← pipeD2_comp_eq hw hx.1 i.castSucc k.castSucc 1]
            · rw [← pipeD2_comp_eq hw hx.1 i.castSucc k.castSucc 0]
            · unfold partial3; simp
          rw [hcorr_eq]; ring
        have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
        have hm1 : MemLp (fun x => ν * pipeD i.castSucc (pipeD k.castSucc (rotVec3 w)) x c) 2 (pipeMeasure Lz) :=
          (memLp_closed ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
            (pipeD_smooth (pipeD_smooth (rotVec3_smooth hw) k.castSucc) i.castSucc).continuousOn)).const_mul ν
        have hm2 : MemLp (fun x => ν * corr_c x) 2 (pipeMeasure Lz) := by
          fin_cases c <;> simp only [corr_c, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
          · exact ((memLp_closed ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
              (pipeD_smooth (pipeD_smooth hw k.castSucc) i.castSucc).continuousOn)).neg).const_mul ν
          · exact (memLp_closed ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
              (pipeD_smooth (pipeD_smooth hw k.castSucc) i.castSucc).continuousOn)).const_mul ν
          · simpa only [mul_zero] using memLp_const (0 : ℝ) (p := 2) (μ := pipeMeasure Lz)
        have hm3 : MemLp (fun x => ν * (sgn_k * pipeD i.castSucc (pipeD k' w) x c)) 2 (pipeMeasure Lz) :=
          ((memLp_closed ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) c : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn
            (pipeD_smooth (pipeD_smooth hw k') i.castSucc).continuousOn)).const_mul sgn_k).const_mul ν
        have hm23 : MemLp (fun x => ν * corr_c x + ν * (sgn_k * pipeD i.castSucc (pipeD k' w) x c)) 2 (pipeMeasure Lz) :=
          hm2.add hm3
        rw [normL2Pipe_congr_ae hae]
        have htri := normL2Pipe_add_le' hm1 hm23
        have htri2 := normL2Pipe_add_le' hm2 hm3
        have hb1 : normL2Pipe Lz (fun x => ν * pipeD i.castSucc (pipeD k.castSucc (rotVec3 w)) x c) ≤ 4 * K * M := by
          have hsm : normL2Pipe Lz (fun x => ν * pipeD i.castSucc (pipeD k.castSucc (rotVec3 w)) x c) =
              ν * normL2Pipe Lz (fun x => pipeD i.castSucc (pipeD k.castSucc (rotVec3 w)) x c) := by
            simpa [smul_eq_mul, abs_of_pos hν] using
              normL2Pipe_smul (Lz := Lz) ν (fun x => pipeD i.castSucc (pipeD k.castSucc (rotVec3 w)) x c)
          rw [hsm]
          exact (mul_le_mul_of_nonneg_left
            ((normL2Pipe_comp_le (memLp_closed (pipeD_smooth (pipeD_smooth (rotVec3_smooth hw) k.castSucc) i.castSucc).continuousOn) c).trans
              (normL2Pipe_pipeD2_le_normH2Pipe hL (rotVec3_smooth hw) (rotVec3_periodic hw_per) i.castSucc k.castSucc))
            hν.le).trans hνH2_rotw
        have hb2 : normL2Pipe Lz (fun x => ν * corr_c x) ≤ K * M := by
          have hsm : normL2Pipe Lz (fun x => ν * corr_c x) = ν * normL2Pipe Lz corr_c := by
            simpa [smul_eq_mul, abs_of_pos hν] using normL2Pipe_smul (Lz := Lz) ν corr_c
          rw [hsm]
          have hc_le : normL2Pipe Lz corr_c ≤ normH2Pipe Lz w := by
            fin_cases c <;> simp only [corr_c, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
            · rw [normL2Pipe_neg']
              exact (normL2Pipe_comp_le (memLp_closed (pipeD_smooth (pipeD_smooth hw k.castSucc) i.castSucc).continuousOn) 1).trans
                (normL2Pipe_pipeD2_le_normH2Pipe hL hw hw_per i.castSucc k.castSucc)
            · exact (normL2Pipe_comp_le (memLp_closed (pipeD_smooth (pipeD_smooth hw k.castSucc) i.castSucc).continuousOn) 0).trans
                (normL2Pipe_pipeD2_le_normH2Pipe hL hw hw_per i.castSucc k.castSucc)
            · have hz : normL2Pipe Lz (fun _ : Space3 => (0 : ℝ)) = 0 := by
                unfold normL2Pipe normLpPipe; simp
              rw [hz]; exact Real.sqrt_nonneg _
          exact (mul_le_mul_of_nonneg_left hc_le hν.le).trans hνH2_w
        have hb3 : normL2Pipe Lz (fun x => ν * (sgn_k * pipeD i.castSucc (pipeD k' w) x c)) ≤ K * M := by
          have hsm : normL2Pipe Lz (fun x => ν * (sgn_k * pipeD i.castSucc (pipeD k' w) x c)) =
              ν * normL2Pipe Lz (fun x => pipeD i.castSucc (pipeD k' w) x c) := by
            have h1 := normL2Pipe_smul (Lz := Lz) (ν * sgn_k) (fun x => pipeD i.castSucc (pipeD k' w) x c)
            have habs : |ν * sgn_k| = ν := by
              rw [abs_mul, abs_of_pos hν]
              have hs : |sgn_k| = 1 := by fin_cases k <;> simp [sgn_k]
              rw [hs, mul_one]
            simpa [smul_eq_mul, mul_assoc, habs] using h1
          rw [hsm]
          exact (mul_le_mul_of_nonneg_left
            ((normL2Pipe_comp_le (memLp_closed (pipeD_smooth (pipeD_smooth hw k') i.castSucc).continuousOn) c).trans
              (normL2Pipe_pipeD2_le_normH2Pipe hL hw hw_per i.castSucc k')) hν.le).trans hνH2_w
        linarith
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [Fin.sum_univ_two]
      have h0 : normL2Pipe Lz (partial3 (0 : Fin 2).castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) ^ 2 ≤
          (6 * K * M) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm_le 0) 2
      have h1 : normL2Pipe Lz (partial3 (1 : Fin 2).castSucc (fun y => y 0 * partial3 1 g y - y 1 * partial3 0 g y)) ^ 2 ≤
          (6 * K * M) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm_le 1) 2
      nlinarith
    -- Term C3: horizontal gradient of `g`
    have hC3 : Real.sqrt (∑ i : Fin 2, normL2Pipe Lz (partial3 i.castSucc g) ^ 2) ≤ 2 * K * M := by
      have hterm_le (i : Fin 2) : normL2Pipe Lz (partial3 i.castSucc g) ≤ K * M := by
        have hae : partial3 i.castSucc g =ᵐ[pipeMeasure Lz]
            fun x => ν * pipeD i.castSucc (pipeD k.castSucc w) x c := by
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hg_d1_open i.castSucc hx.1
        rw [normL2Pipe_congr_ae hae]
        have hsm : normL2Pipe Lz (fun x => ν * pipeD i.castSucc (pipeD k.castSucc w) x c) =
            ν * normL2Pipe Lz (fun x => pipeD i.castSucc (pipeD k.castSucc w) x c) := by
          simpa [smul_eq_mul, abs_of_pos hν] using
            normL2Pipe_smul (Lz := Lz) ν (fun x => pipeD i.castSucc (pipeD k.castSucc w) x c)
        rw [hsm]
        exact (mul_le_mul_of_nonneg_left
          ((normL2Pipe_comp_le (memLp_closed (pipeD_smooth (pipeD_smooth hw k.castSucc) i.castSucc).continuousOn) c).trans
            (normL2Pipe_pipeD2_le_normH2Pipe hL hw hw_per i.castSucc k.castSucc)) hν.le).trans hνH2_w
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [Fin.sum_univ_two]
      have h0 : normL2Pipe Lz (partial3 (0 : Fin 2).castSucc g) ^ 2 ≤ (K * M) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm_le 0) 2
      have h1 : normL2Pipe Lz (partial3 (1 : Fin 2).castSucc g) ^ 2 ≤ (K * M) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm_le 1) 2
      nlinarith
    have hg_hess_le : Real.sqrt (∑ a : Fin 2, ∑ b : Fin 2,
        normL2Pipe Lz (partial3 a.castSucc (partial3 b.castSucc g)) ^ 2) ≤ 2860 * K * M := by
      linarith [hg_hess, hC1, hC2, hC3]
    have hsingle : normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc g)) ≤ 2860 * K * M := by
      have hsq : normL2Pipe Lz (partial3 i.castSucc (partial3 j.castSucc g)) ^ 2 ≤
          ∑ a : Fin 2, ∑ b : Fin 2, normL2Pipe Lz (partial3 a.castSucc (partial3 b.castSucc g)) ^ 2 :=
        (Finset.single_le_sum (f := fun b : Fin 2 => normL2Pipe Lz (partial3 i.castSucc (partial3 b.castSucc g)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a : Fin 2 => ∑ b : Fin 2, normL2Pipe Lz (partial3 a.castSucc (partial3 b.castSucc g)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      exact (Real.le_sqrt_of_sq_le hsq).trans hg_hess_le
    have hae_g : partial3 i.castSucc (partial3 j.castSucc g) =ᵐ[pipeMeasure Lz]
        fun x => ν * pipeD i.castSucc (pipeD j.castSucc (pipeD k.castSucc w)) x c := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hg_d2_open i.castSucc j.castSucc hx.1
    rw [normL2Pipe_congr_ae hae_g] at hsingle
    have hsm : normL2Pipe Lz (fun x => ν * pipeD i.castSucc (pipeD j.castSucc (pipeD k.castSucc w)) x c) =
        ν * normL2Pipe Lz (fun x => pipeD i.castSucc (pipeD j.castSucc (pipeD k.castSucc w)) x c) := by
      simpa [smul_eq_mul, abs_of_pos hν] using
        normL2Pipe_smul (Lz := Lz) ν (fun x => pipeD i.castSucc (pipeD j.castSucc (pipeD k.castSucc w)) x c)
    rwa [hsm] at hsingle
  -- Step D: Combine all 27 third derivatives + `H²` norm
  have hd3_each (i j k : Fin 3) :
      ν * normL2Pipe Lz (pipeD i (pipeD j (pipeD k w))) ≤ 5720 * K * M := by
    by_cases hk2 : k = 2
    · subst hk2
      exact (mul_le_mul_of_nonneg_left
        (normL2Pipe_pipeD2_le_normH2Pipe hL (pipeD_smooth hw 2) (pipeD_periodic hw_per 2) i j) hν.le).trans
        (hνH2_dzw.trans (by nlinarith))
    · by_cases hj2 : j = 2
      · subst hj2
        have hae : pipeD i (pipeD 2 (pipeD k w)) =ᵐ[pipeMeasure Lz] pipeD i (pipeD k (pipeD 2 w)) := by
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
          rw [pipeD3_eq_partial3 w i 2 k hx.1, pipeD3_eq_partial3 w i k 2 hx.1]
          refine partial3_congr_nhds' i ?_
          filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using commute_partial_gen hwo hy 2 k
        rw [normL2Pipe_congr_ae hae]
        exact (mul_le_mul_of_nonneg_left
          (normL2Pipe_pipeD2_le_normH2Pipe hL (pipeD_smooth hw 2) (pipeD_periodic hw_per 2) i k) hν.le).trans
          (hνH2_dzw.trans (by nlinarith))
      · by_cases hi2 : i = 2
        · subst hi2
          have hae : pipeD 2 (pipeD j (pipeD k w)) =ᵐ[pipeMeasure Lz] pipeD j (pipeD k (pipeD 2 w)) := by
            filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
            rw [pipeD3_eq_partial3 w 2 j k hx.1, pipeD3_eq_partial3 w j k 2 hx.1,
              commute_partial_gen (partial3_smooth hwo k) hx.1 2 j]
            refine partial3_congr_nhds' j ?_
            filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using commute_partial_gen hwo hy 2 k
          rw [normL2Pipe_congr_ae hae]
          exact (mul_le_mul_of_nonneg_left
            (normL2Pipe_pipeD2_le_normH2Pipe hL (pipeD_smooth hw 2) (pipeD_periodic hw_per 2) j k) hν.le).trans
            (hνH2_dzw.trans (by nlinarith))
        · have hi' : ∃ i' : Fin 2, i = i'.castSucc := by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact absurd rfl hi2]
          have hj' : ∃ j' : Fin 2, j = j'.castSucc := by fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact absurd rfl hj2]
          have hk' : ∃ k' : Fin 2, k = k'.castSucc := by fin_cases k <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact absurd rfl hk2]
          rcases hi' with ⟨i', rfl⟩; rcases hj' with ⟨j', rfl⟩; rcases hk' with ⟨k', rfl⟩
          apply le_of_sq_le_sq _ (by positivity)
          rw [mul_pow, normL2Pipe_vec_sq_eq_sum_comp
            (memLp_closed (pipeD_smooth (pipeD_smooth (pipeD_smooth hw k'.castSucc) j'.castSucc) i'.castSucc).continuousOn),
            Finset.mul_sum, Fin.sum_univ_three]
          have hc (c : Fin 3) :
              ν ^ 2 * normL2Pipe Lz (fun x => pipeD i'.castSucc (pipeD j'.castSucc (pipeD k'.castSucc w)) x c) ^ 2 ≤
                (2860 * K * M) ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (mul_nonneg hν.le ENNReal.toReal_nonneg) (hhoriz_3 i' j' k' c) 2
          nlinarith [hc 0, hc 1, hc 2]
  -- Sum `H²` and `D³` into `H³`
  apply le_of_sq_le_sq _ (by unfold pipeStokesH3Const; positivity)
  unfold normH3Pipe
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, ← mul_pow,
    normD3L2Pipe_sq_eq_pipeD hL hw hw_per, Finset.mul_sum]
  have hd3_sum : ∑ i : Fin 3, ν ^ 2 * ∑ j : Fin 3, ∑ k : Fin 3,
      normL2Pipe Lz (pipeD i (pipeD j (pipeD k w))) ^ 2 ≤ 27 * (5720 * K * M) ^ 2 := by
    have hinner (i : Fin 3) : ν ^ 2 * ∑ j : Fin 3, ∑ k : Fin 3,
        normL2Pipe Lz (pipeD i (pipeD j (pipeD k w))) ^ 2 ≤ 9 * (5720 * K * M) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin 3, ν ^ 2 * ∑ k : Fin 3, normL2Pipe Lz (pipeD i (pipeD j (pipeD k w))) ^ 2
          ≤ ∑ _j : Fin 3, (3 * (5720 * K * M) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Finset.mul_sum]
            calc ∑ k : Fin 3, ν ^ 2 * normL2Pipe Lz (pipeD i (pipeD j (pipeD k w))) ^ 2
                ≤ ∑ _k : Fin 3, (5720 * K * M) ^ 2 := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [← mul_pow]
                  exact pow_le_pow_left₀ (mul_nonneg hν.le ENNReal.toReal_nonneg) (hd3_each i j k) 2
              _ = 3 * (5720 * K * M) ^ 2 := by simp
        _ = 9 * (5720 * K * M) ^ 2 := by simp; ring
    calc ∑ i : Fin 3, ν ^ 2 * ∑ j : Fin 3, ∑ k : Fin 3,
          normL2Pipe Lz (pipeD i (pipeD j (pipeD k w))) ^ 2
        ≤ ∑ _i : Fin 3, (9 * (5720 * K * M) ^ 2) := Finset.sum_le_sum fun i _ => hinner i
      _ = 27 * (5720 * K * M) ^ 2 := by simp; ring
  have hH2_sq : (ν * normH2Pipe Lz w) ^ 2 ≤ (K * M) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hν.le (Real.sqrt_nonneg _)) hνH2_w 2
  unfold pipeStokesH3Const
  nlinarith [hd3_sum, hH2_sq]

/-! ## 3. Spacetime `SlabVector` / `PipeFirst` builders and slicewise `H¹` bounds -/

/-- Build a `SlabVector` supported on `Ioo 0 T ×ˢ PipeFund Lz` from a spacetime field `f`
continuous on `Ioo 0 T ×ˢ closedPipe` whose slice `L²` norm is dominated by a `MemLp` function `B`. -/
private lemma slabOf_exists {Lz T : ℝ} (f : Field) (B : ℝ → ℝ)
    (hf : ContinuousOn f (Ioo 0 T ×ˢ closedPipe))
    (hB : MemLp B 2 (volume.restrict (Ioo 0 T)))
    (hdom : ∀ᵐ t ∂volume.restrict (Ioo 0 T), normL2Pipe Lz (fun x => f (t, x)) ≤ B t) :
    ∃ g : SlabVector,
      (∀ᵐ p : ℝ × Space3, g p = (Ioo 0 T ×ˢ PipeFund Lz).indicator f p) ∧
      Integrable (fun t => normL2Pipe Lz (fun x => f (t, x)) ^ 2) (volume.restrict (Ioo 0 T)) ∧
      ‖g‖ ^ 2 = ∫ t in Ioo 0 T, normL2Pipe Lz (fun x => f (t, x)) ^ 2 ∧
      ‖g‖ ≤ timeL2 T B := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  let Q : Set (ℝ × Space3) := Ioo 0 T ×ˢ PipeFund Lz
  have hQ_meas : MeasurableSet Q := measurableSet_Ioo.prod (fund_measurable Lz)
  have hQ_sub : Q ⊆ Ioo 0 T ×ˢ closedPipe := Set.prod_mono Subset.rfl fun _ hx => open_sub_closed hx.1
  have hmeas_q : AEStronglyMeasurable f (volume.restrict Q) :=
    (hf.mono hQ_sub).aestronglyMeasurable (μ := volume) hQ_meas
  have hmeas_prod : AEStronglyMeasurable f ((volume.restrict (Ioo 0 T)).prod (pipeMeasure Lz)) := by
    have h1 := hmeas_q
    dsimp only [Q] at h1
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  have hmeas_sq : AEStronglyMeasurable (fun p => ‖f p‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (pipeMeasure Lz)) := hmeas_prod.norm.pow 2
  have hmeas_ind : AEStronglyMeasurable (Q.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hQ_meas).mpr hmeas_q
  have hslice_mem (t : ℝ) (ht : t ∈ Ioo 0 T) : MemLp (fun x => f (t, x)) 2 (pipeMeasure Lz) :=
    memLp_closed (hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
  have hslice_int : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x => ‖f (t, x)‖ ^ 2) (pipeMeasure Lz) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (memLp_two_iff_integrable_sq_norm (hslice_mem t ht).aestronglyMeasurable).mp (hslice_mem t ht)
  have hB2_int : Integrable (fun t => ‖B t‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
    (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hint_t_raw : Integrable (fun t => ∫ x, ‖f (t, x)‖ ^ 2 ∂pipeMeasure Lz) (volume.restrict (Ioo 0 T)) := by
    refine hB2_int.mono' hmeas_sq.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hdom] with t ht hd
    rw [← normL2Pipe_sq_eq_integral (hslice_mem t ht), Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hd.trans (le_abs_self (B t))) 2
  have hint_prod : Integrable (fun p => ‖f p‖ ^ 2) ((volume.restrict (Ioo 0 T)).prod (pipeMeasure Lz)) := by
    rw [integrable_prod_iff hmeas_sq]
    refine ⟨hslice_int, ?_⟩
    refine hint_t_raw.congr (ae_of_all _ fun t => ?_)
    exact integral_congr_ae (ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).symm)
  have hint_ind : Integrable (fun p => ‖Q.indicator f p‖ ^ 2) volume := by
    have heq : (fun p => ‖Q.indicator f p‖ ^ 2) = Q.indicator (fun p => ‖f p‖ ^ 2) := by
      funext p; by_cases hp : p ∈ Q <;> simp [hp]
    rw [heq, integrable_indicator_iff hQ_meas]
    change Integrable (fun p => ‖f p‖ ^ 2) (volume.restrict (Ioo 0 T ×ˢ PipeFund Lz))
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmem : MemLp (Q.indicator f) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hmeas_ind).mpr hint_ind
  let g : SlabVector := hmem.toLp (Q.indicator f)
  have hint_t : Integrable (fun t => normL2Pipe Lz (fun x => f (t, x)) ^ 2) (volume.restrict (Ioo 0 T)) := by
    refine hint_t_raw.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (normL2Pipe_sq_eq_integral (hslice_mem t ht)).symm
  have hsq : ‖g‖ ^ 2 = ∫ t in Ioo 0 T, normL2Pipe Lz (fun x => f (t, x)) ^ 2 := by
    have h1 : ‖g‖ ^ 2 = ∫ p, ‖Q.indicator f p‖ ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq (x := g), L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with p hp
      rw [real_inner_self_eq_norm_sq, hp]
    have heq : (fun p => ‖Q.indicator f p‖ ^ 2) = Q.indicator (fun p => ‖f p‖ ^ 2) := by
      funext p; by_cases hp : p ∈ Q <;> simp [hp]
    rw [h1, heq, integral_indicator hQ_meas]
    change (∫ p, ‖f p‖ ^ 2 ∂volume.restrict (Ioo 0 T ×ˢ PipeFund Lz)) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    change (∫ p, ‖f p‖ ^ 2 ∂(volume.restrict (Ioo 0 T)).prod (pipeMeasure Lz)) = _
    rw [integral_prod _ hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    exact (normL2Pipe_sq_eq_integral (hslice_mem t ht)).symm
  have hgn_le : ‖g‖ ≤ timeL2 T B := by
    refine le_of_sq_le_sq ?_ ENNReal.toReal_nonneg
    rw [hsq, timeL2_sq_eq_integral hB]
    have hB2_int' : Integrable (fun t => B t ^ 2) (volume.restrict (Ioo 0 T)) :=
      hB2_int.congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
    refine integral_mono_ae hint_t hB2_int' ?_
    filter_upwards [hdom] with t ht
    have h1 : normL2Pipe Lz (fun x => f (t, x)) ^ 2 ≤ |B t| ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (ht.trans (le_abs_self (B t))) 2
    simpa [sq_abs] using h1
  exact ⟨g, hmem.coeFn_toLp, hint_t, hsq, hgn_le⟩

/-- Build a `PipeFirst` element `(f, ∂₀ f, ∂₁ f, ∂₂ f)` from a field `f` smooth on `closedTube Tmax`
whose slice `H¹`-like norm is dominated by a `MemLp` majorant `B` on `Ioo 0 T`. -/
private lemma pipeFirstOf_exists {Lz Tmax T : ℝ} (hT : T < Tmax) (f : Field) (B : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (closedTube Tmax))
    (hB : MemLp B 2 (volume.restrict (Ioo 0 T)))
    (hdom : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      normL2Pipe Lz (fun x => f (t, x)) ^ 2 +
        ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) f (t, x)) ^ 2 ≤ B t ^ 2) :
    ∃ X : PipeFirst,
      (∀ᵐ p : ℝ × Space3, X 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator f p) ∧
      (∀ j : Fin 3, ∀ᵐ p : ℝ × Space3,
        X j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) f) p) ∧
      ‖X‖ ^ 2 = ∫ t in Ioo 0 T, (normL2Pipe Lz (fun x => f (t, x)) ^ 2 +
        ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) f (t, x)) ^ 2) ∧
      ‖X‖ ≤ timeL2 T B := by
  have hsub : Ioo 0 T ×ˢ closedPipe ⊆ closedTube Tmax :=
    Set.prod_mono (Ioo_subset_Ioo le_rfl hT.le) Subset.rfl
  have hBabs : MemLp (fun t => |B t|) 2 (volume.restrict (Ioo 0 T)) := hB.abs
  have hdom0 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), normL2Pipe Lz (fun x => f (t, x)) ≤ |B t| := by
    filter_upwards [hdom] with t ht
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [sq_abs]
    have hnn : 0 ≤ ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) f (t, x)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hdomj (j : Fin 3) : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) f (t, x)) ≤ |B t| := by
    filter_upwards [hdom] with t ht
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [sq_abs]
    have h1 := Finset.single_le_sum
      (f := fun k : Fin 3 => normL2Pipe Lz (fun x => alongWithin Tmax (axisDir k) f (t, x)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    linarith [sq_nonneg (normL2Pipe Lz (fun x => f (t, x)))]
  obtain ⟨g0, hg0_ae, hg0_int, hg0_sq, _⟩ :=
    slabOf_exists (Lz := Lz) (T := T) f (fun t => |B t|) (hf.continuousOn.mono hsub) hBabs hdom0
  have hgj (j : Fin 3) :=
    slabOf_exists (Lz := Lz) (T := T) (alongWithin Tmax (axisDir j) f) (fun t => |B t|)
      ((alongWithin_smooth hf (axisDir j)).continuousOn.mono hsub) hBabs (hdomj j)
  choose gj hgj_ae hgj_int hgj_sq _ using hgj
  let X : PipeFirst := (WithLp.equiv 2 (Fin 4 → SlabVector)).symm fun idx : Fin 4 =>
    Fin.cases g0 gj idx
  have hX0 : X 0 = g0 := rfl
  have hXj (j : Fin 3) : X j.succ = gj j := rfl
  have hX_sq : ‖X‖ ^ 2 = ∫ t in Ioo 0 T, (normL2Pipe Lz (fun x => f (t, x)) ^ 2 +
      ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) f (t, x)) ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, hX0]
    simp_rw [hXj, hg0_sq, hgj_sq]
    rw [← integral_finsetSum _ fun j _ => hgj_int j,
      ← integral_add hg0_int (integrable_finsetSum _ fun j _ => hgj_int j)]
  have hX_le : ‖X‖ ≤ timeL2 T B := by
    refine le_of_sq_le_sq ?_ ENNReal.toReal_nonneg
    rw [hX_sq, timeL2_sq_eq_integral hB]
    have hB2_int : Integrable (fun t => B t ^ 2) (volume.restrict (Ioo 0 T)) :=
      ((memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB).congr
        (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
    refine integral_mono_ae
      (hg0_int.add (integrable_finsetSum _ fun j _ => hgj_int j))
      (hB2_int.congr (ae_of_all _ fun t => by simp)) ?_
    filter_upwards [hdom] with t ht
    simpa [Real.norm_eq_abs] using ht
  exact ⟨X, hg0_ae, hgj_ae, hX_sq, hX_le⟩

/-- Shift invariance of `alongWithin Tmax e f` for an axially periodic field `f` on `closedTube Tmax`. -/
private lemma alongWithin_periodic {Lz Tmax : ℝ} {f : Field}
    (hper : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => f (t, x)))
    (e : ℝ × Space3) {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    IsAxialPeriodic Lz (fun x => alongWithin Tmax e f (t, x)) := by
  intro x
  let v : ℝ × Space3 := (0, mkSpace3 0 0 Lz)
  have hv_set : v +ᵥ closedTube Tmax = closedTube Tmax := by
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨by simpa [v] using hq.1, ?_⟩
      change radSq3 (mkSpace3 0 0 Lz + q.2) ≤ 1
      have h1 : radSq3 (mkSpace3 0 0 Lz + q.2) = radSq3 q.2 := by simp [radSq3, mkSpace3]
      rw [h1]; exact hq.2
    · intro hp
      refine ⟨p - v, ⟨by simpa [v] using hp.1, ?_⟩, add_sub_cancel v p⟩
      change radSq3 (p.2 - mkSpace3 0 0 Lz) ≤ 1
      have h1 : radSq3 (p.2 - mkSpace3 0 0 Lz) = radSq3 p.2 := by simp [radSq3, mkSpace3]
      rw [h1]; exact hp.2
  have hp_eq : (t, x) + v = (t, shiftZ Lz x) := by
    ext i
    · simp [v]
    · fin_cases i <;> simp [v, shiftZ, mkSpace3]
  have h1 := fderivWithin_comp_add_right (𝕜 := ℝ) (f := f) (s := closedTube Tmax) (x := (t, x)) v
  rw [hv_set, hp_eq] at h1
  have hcongr : EqOn (fun q => f (q + v)) f (closedTube Tmax) := fun q hq => by
    have hqv : q + v = (q.1, shiftZ Lz q.2) := by
      ext i
      · simp [v]
      · fin_cases i <;> simp [v, shiftZ, mkSpace3]
    dsimp only; rw [hqv]; exact hper q.1 hq.1 q.2
  unfold alongWithin
  have hf_eq : fderivWithin ℝ (fun q => f (q + v)) (closedTube Tmax) (t, x) =
      fderivWithin ℝ f (closedTube Tmax) (t, x) := by
    by_cases hm : (t, x) ∈ closedTube Tmax
    · exact fderivWithin_congr hcongr (hcongr hm)
    · rw [fderivWithin_zero_of_notMem_closure, fderivWithin_zero_of_notMem_closure]
      · intro hcl
        have hrad : radSq3 x ≤ 1 := by
          have hc : IsClosed {q : ℝ × Space3 | radSq3 q.2 ≤ 1} :=
            isClosed_le (by unfold radSq3; fun_prop) continuous_const
          exact hc.closure_subset_iff.mpr (fun q hq => hq.2) hcl
        exact hm ⟨ht, hrad⟩
      · intro hcl
        have hrad : radSq3 x ≤ 1 := by
          have hc : IsClosed {q : ℝ × Space3 | radSq3 q.2 ≤ 1} :=
            isClosed_le (by unfold radSq3; fun_prop) continuous_const
          exact hc.closure_subset_iff.mpr (fun q hq => hq.2) hcl
        exact hm ⟨ht, hrad⟩
  dsimp only
  rw [← h1, hf_eq]

/-- On `PipeOpen`, `alongWithin Tmax (axisDir j) f (t, x) = pipeD j (fun y => f (t, y)) x`. -/
private lemma alongWithin_axis_eq_pipeD {Tmax : ℝ} {f : Field}
    (hf : ContDiffOn ℝ ∞ f (closedTube Tmax)) {t : ℝ} (ht : t ∈ Ioo 0 Tmax)
    {x : Space3} (hx : x ∈ PipeOpen) (j : Fin 3) :
    alongWithin Tmax (axisDir j) f (t, x) = pipeD j (fun y => f (t, y)) x := by
  rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩,
    ← axis_slice (hf.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨ht, hx⟩ j,
    pipeD_eq_partial3 _ j hx]
  rfl

/-- Slicewise `H¹` norm identity for a smooth axially periodic field `f` on `closedTube Tmax`. -/
private lemma slice_H1_sq_eq {Lz Tmax : ℝ} (hL : 0 < Lz) {f : Field}
    (hf : ContDiffOn ℝ ∞ f (closedTube Tmax))
    (hper : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => f (t, x)))
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    normH1Pipe Lz (fun x => f (t, x)) ^ 2 =
      normL2Pipe Lz (fun x => f (t, x)) ^ 2 +
        ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) f (t, x)) ^ 2 := by
  have hft : ContDiffOn ℝ ∞ (fun x => f (t, x)) closedPipe :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  unfold normH1Pipe normGradL2Pipe
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hae : weakDerivPipe Lz j (fun x => f (t, x)) =ᵐ[pipeMeasure Lz]
      fun x => alongWithin Tmax (axisDir j) f (t, x) := by
    refine (weakDerivPipe_eq_pipeD_ae hL hft (hper t ht) j).trans ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact (alongWithin_axis_eq_pipeD hf ht hx.1 j).symm
  rw [normL2Pipe_congr_ae hae]

/-- Slicewise `H¹` bound for `adv(x) = poiseuilleV x • v(x)` on `closedPipe`. -/
private lemma slice_adv_H1_sq_le {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hv_per : IsAxialPeriodic Lz v)
    (hv_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, v (mkSpace3 (x 0) (x 1) z) = 0) :
    normH1Pipe Lz (fun x => poiseuilleV x • v x) ^ 2 ≤
      (5 * Lz + 2) ^ 2 * normGradL2Pipe Lz v ^ 2 := by
  have hV_sm : ContDiff ℝ ∞ poiseuilleV := by
    unfold poiseuilleV radSq3
    exact contDiff_const.sub
      (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.pow 2).add
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.pow 2))
  have hav_sm : ContDiffOn ℝ ∞ (fun x => poiseuilleV x • v x) closedPipe :=
    hV_sm.contDiffOn.smul hv
  have hav_per : IsAxialPeriodic Lz (fun x => poiseuilleV x • v x) := fun x => by
    have hV : poiseuilleV (shiftZ Lz x) = poiseuilleV x := by simp [poiseuilleV, radSq3, shiftZ, mkSpace3]
    dsimp only; rw [hV, hv_per x]
  have hV_bd : ∀ x ∈ PipeOpen, |poiseuilleV x| ≤ 1 := fun x hx => by
    change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
    unfold poiseuilleV radSq3
    rw [abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hdV_bd (j : Fin 3) : ∀ x ∈ PipeOpen, |partial3 j poiseuilleV x| ≤ 2 := fun x hx => by
    have hd : HasFDerivAt poiseuilleV
        (-((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) +
           (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ))) x := by
      have h0 : HasFDerivAt (fun y : Space3 => y 0 ^ 2)
          ((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ)) x := by
        simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).hasFDerivAt.pow 2
      have h1 : HasFDerivAt (fun y : Space3 => y 1 ^ 2)
          ((2 * x 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ)) x := by
        simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).hasFDerivAt.pow 2
      exact ((hasFDerivAt_const (1 : ℝ) x).sub (h0.add h1)).congr_fderiv (by ext u; simp [smul_eq_mul])
    unfold partial3
    rw [hd.fderiv]
    change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
    have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 1)]⟩
    have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 0)]⟩
    fin_cases j
    · simp [basis3, smul_eq_mul, abs_mul]; linarith
    · simp [basis3, smul_eq_mul, abs_mul]; linarith
    · simp [basis3]
  have hL2_le : normL2Pipe Lz (fun x => poiseuilleV x • v x) ^ 2 ≤ normL2Pipe Lz v ^ 2 := by
    have h1 := normL2Pipe_le_of_ae_norm (memLp_closed hav_sm.continuousOn) (memLp_closed hv.continuousOn) (by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hV_bd x hx.1) (norm_nonneg _)).trans_eq (one_mul _))
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  have hdj_le (j : Fin 3) :
      normL2Pipe Lz (weakDerivPipe Lz j (fun x => poiseuilleV x • v x)) ^ 2 ≤
        8 * normL2Pipe Lz v ^ 2 + 2 * normL2Pipe Lz (weakDerivPipe Lz j v) ^ 2 := by
    rw [normL2Pipe_congr_ae (weakDerivPipe_eq_pipeD_ae hL hav_sm hav_per j),
      normL2Pipe_congr_ae (weakDerivPipe_eq_pipeD_ae hL hv hv_per j),
      normL2Pipe_sq_eq_integral (memLp_closed (pipeD_smooth hav_sm j).continuousOn),
      normL2Pipe_sq_eq_integral (memLp_closed hv.continuousOn),
      normL2Pipe_sq_eq_integral (memLp_closed (pipeD_smooth hv j).continuousOn)]
    have hi1 : Integrable (fun x => ‖v x‖ ^ 2) (pipeMeasure Lz) :=
      continuous_pipe_integrable (hv.continuousOn.norm.pow 2)
    have hi2 : Integrable (fun x => ‖pipeD j v x‖ ^ 2) (pipeMeasure Lz) :=
      continuous_pipe_integrable ((pipeD_smooth hv j).continuousOn.norm.pow 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul 8) (hi2.const_mul 2)]
    refine integral_mono_ae (continuous_pipe_integrable ((pipeD_smooth hav_sm j).continuousOn.norm.pow 2))
      ((hi1.const_mul 8).add (hi2.const_mul 2)) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hprod : pipeD j (fun y => poiseuilleV y • v y) x =
        partial3 j poiseuilleV x • v x + poiseuilleV x • pipeD j v x := by
      rw [pipeD_eq_partial3 _ j hx.1, pipeD_eq_partial3 v j hx.1]
      unfold partial3
      have hdV := (hV_sm.differentiable (by simp) x).hasFDerivAt
      have hdv := (((hv.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
      rw [(hdV.fun_smul hdv).fderiv, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, add_comm]
    rw [hprod]
    have hn : ‖partial3 j poiseuilleV x • v x + poiseuilleV x • pipeD j v x‖ ≤
        2 * ‖v x‖ + ‖pipeD j v x‖ := by
      calc ‖partial3 j poiseuilleV x • v x + poiseuilleV x • pipeD j v x‖
          ≤ ‖partial3 j poiseuilleV x • v x‖ + ‖poiseuilleV x • pipeD j v x‖ := norm_add_le _ _
        _ = |partial3 j poiseuilleV x| * ‖v x‖ + |poiseuilleV x| * ‖pipeD j v x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * ‖v x‖ + 1 * ‖pipeD j v x‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hdV_bd j x hx.1) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hV_bd x hx.1) (norm_nonneg _))
        _ = 2 * ‖v x‖ + ‖pipeD j v x‖ := by ring
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (2 * ‖v x‖ - ‖pipeD j v x‖)]
  have hpoin := pipe_axial_poincare_vec hL hv hv_per hv_zero
  have hpoin2 : normL2Pipe Lz v ^ 2 ≤ Lz ^ 2 * normGradL2Pipe Lz v ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg hpoin 2
  unfold normH1Pipe
  rw [Real.sq_sqrt (by positivity)]
  have hgrad_sq : normGradL2Pipe Lz (fun x => poiseuilleV x • v x) ^ 2 ≤
      24 * normL2Pipe Lz v ^ 2 + 2 * normGradL2Pipe Lz v ^ 2 := by
    unfold normGradL2Pipe
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three, Fin.sum_univ_three]
    linarith [hdj_le 0, hdj_le 1, hdj_le 2]
  nlinarith [hL2_le, hgrad_sq, hpoin2, hL, sq_nonneg (normGradL2Pipe Lz v)]

/-- Slicewise `H¹` bound for `lift(x) = mkSpace3 0 0 (WfieldR v x)` on `closedPipe`. -/
private lemma slice_lift_H1_sq_le {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hv_per : IsAxialPeriodic Lz v)
    (hv_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, v (mkSpace3 (x 0) (x 1) z) = 0) :
    normH1Pipe Lz (fun x => mkSpace3 0 0 (WfieldR v x)) ^ 2 ≤
      (3 * Lz + 2) ^ 2 * normGradL2Pipe Lz v ^ 2 := by
  let Lf : Space3 → Space3 := fun x => mkSpace3 0 0 (WfieldR v x)
  have hLf_eq : Lf = fun x => (x 0 * v x 0 + x 1 * v x 1) • basis3 2 := by
    funext x; ext c; fin_cases c <;> simp [Lf, WfieldR, mkSpace3, basis3]
  have hLf_sm : ContDiffOn ℝ ∞ Lf closedPipe := by
    rw [hLf_eq]
    have h0 : ContDiffOn ℝ ∞ (fun x : Space3 => x 0) closedPipe :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun x : Space3 => x 1) closedPipe :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.contDiffOn
    have hv0 : ContDiffOn ℝ ∞ (fun x : Space3 => v x 0) closedPipe :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
    have hv1 : ContDiffOn ℝ ∞ (fun x : Space3 => v x 1) closedPipe :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
    exact ((h0.mul hv0).add (h1.mul hv1)).smul contDiffOn_const
  have hLf_per : IsAxialPeriodic Lz Lf := fun x => by
    dsimp only [Lf, WfieldR]
    have h0 : shiftZ Lz x 0 = x 0 := rfl
    have h1 : shiftZ Lz x 1 = x 1 := rfl
    rw [h0, h1, hv_per x]
  have hcs (x : Space3) (hx : x ∈ PipeOpen) (u : Space3) : |x 0 * u 0 + x 1 * u 1| ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
    nlinarith [sq_nonneg (x 0 * u 1 - x 1 * u 0), sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hL2_le : normL2Pipe Lz Lf ^ 2 ≤ normL2Pipe Lz v ^ 2 := by
    have h1 := normL2Pipe_le_of_ae_norm (memLp_closed hLf_sm.continuousOn) (memLp_closed hv.continuousOn) (by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [hLf_eq, norm_smul, Real.norm_eq_abs, show ‖basis3 2‖ = 1 by simp [basis3], mul_one]
      exact hcs x hx.1 (v x))
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  have hdj_le (j : Fin 3) :
      normL2Pipe Lz (weakDerivPipe Lz j Lf) ^ 2 ≤
        2 * normL2Pipe Lz v ^ 2 + 2 * normL2Pipe Lz (weakDerivPipe Lz j v) ^ 2 := by
    rw [normL2Pipe_congr_ae (weakDerivPipe_eq_pipeD_ae hL hLf_sm hLf_per j),
      normL2Pipe_congr_ae (weakDerivPipe_eq_pipeD_ae hL hv hv_per j),
      normL2Pipe_sq_eq_integral (memLp_closed (pipeD_smooth hLf_sm j).continuousOn),
      normL2Pipe_sq_eq_integral (memLp_closed hv.continuousOn),
      normL2Pipe_sq_eq_integral (memLp_closed (pipeD_smooth hv j).continuousOn)]
    have hi1 : Integrable (fun x => ‖v x‖ ^ 2) (pipeMeasure Lz) :=
      continuous_pipe_integrable (hv.continuousOn.norm.pow 2)
    have hi2 : Integrable (fun x => ‖pipeD j v x‖ ^ 2) (pipeMeasure Lz) :=
      continuous_pipe_integrable ((pipeD_smooth hv j).continuousOn.norm.pow 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
    refine integral_mono_ae (continuous_pipe_integrable ((pipeD_smooth hLf_sm j).continuousOn.norm.pow 2))
      ((hi1.const_mul 2).add (hi2.const_mul 2)) ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hvo := hv.mono open_sub_closed
    have hdv0 : DifferentiableAt ℝ (fun y => v y 0) x :=
      (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hvo).contDiffAt
        (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    have hdv1 : DifferentiableAt ℝ (fun y => v y 1) x :=
      (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hvo).contDiffAt
        (pipeOpen_isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    have hx0 : DifferentiableAt ℝ (fun y : Space3 => y 0) x :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).differentiableAt
    have hx1 : DifferentiableAt ℝ (fun y : Space3 => y 1) x :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).differentiableAt
    have hd_val : pipeD j Lf x =
        partial3 j (fun y => y 0 * v y 0 + y 1 * v y 1) x • basis3 2 := by
      rw [pipeD_eq_partial3 Lf j hx.1, hLf_eq]
      unfold partial3
      have hfd := ((hx0.fun_mul hdv0).fun_add (hx1.fun_mul hdv1)).hasFDerivAt.smul_const (basis3 2)
      rw [hfd.fderiv]; rfl
    have hp0 : partial3 j (fun y : Space3 => y 0) x = if j = 0 then 1 else 0 := by
      unfold partial3
      change fderiv ℝ (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ) x (basis3 j) = _
      rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [basis3]
    have hp1 : partial3 j (fun y : Space3 => y 1) x = if j = 1 then 1 else 0 := by
      unfold partial3
      change fderiv ℝ (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ) x (basis3 j) = _
      rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [basis3]
    have hscalar : partial3 j (fun y => y 0 * v y 0 + y 1 * v y 1) x =
        (x 0 * pipeD j v x 0 + x 1 * pipeD j v x 1) +
        (if j = 0 then v x 0 else if j = 1 then v x 1 else 0) := by
      rw [partial3_add' j (hx0.fun_mul hdv0) (hx1.fun_mul hdv1),
        partial3_mul' j hx0 hdv0, partial3_mul' j hx1 hdv1, hp0, hp1,
        ← pipeD_comp_eq hv hx.1 j 0, ← pipeD_comp_eq hv hx.1 j 1]
      fin_cases j <;> simp <;> ring
    rw [hd_val, hscalar, norm_smul, Real.norm_eq_abs, show ‖basis3 2‖ = 1 by simp [basis3], mul_one]
    have hrem_le : |if j = 0 then v x 0 else if j = 1 then v x 1 else 0| ≤ ‖v x‖ := by
      fin_cases j
      · simpa using PiLp.norm_apply_le (v x) 0
      · simpa using PiLp.norm_apply_le (v x) 1
      · simp
    have hsum_le : |(x 0 * pipeD j v x 0 + x 1 * pipeD j v x 1) +
        (if j = 0 then v x 0 else if j = 1 then v x 1 else 0)| ≤ ‖pipeD j v x‖ + ‖v x‖ :=
      (abs_add_le _ _).trans (add_le_add (hcs x hx.1 (pipeD j v x)) hrem_le)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
    nlinarith [sq_nonneg (‖pipeD j v x‖ - ‖v x‖)]
  have hpoin := pipe_axial_poincare_vec hL hv hv_per hv_zero
  have hpoin2 : normL2Pipe Lz v ^ 2 ≤ Lz ^ 2 * normGradL2Pipe Lz v ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg hpoin 2
  unfold normH1Pipe
  rw [Real.sq_sqrt (by positivity)]
  have hgrad_sq : normGradL2Pipe Lz Lf ^ 2 ≤ 6 * normL2Pipe Lz v ^ 2 + 2 * normGradL2Pipe Lz v ^ 2 := by
    unfold normGradL2Pipe
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three, Fin.sum_univ_three]
    linarith [hdj_le 0, hdj_le 1, hdj_le 2]
  nlinarith [hL2_le, hgrad_sq, hpoin2, hL, sq_nonneg (normGradL2Pipe Lz v)]

/-! ## 4. Spacetime `EllipticTest PipeFirst` builder (`build_pipe_elliptic_H3`) -/

/-- Explicit elliptic constant for `EllipticTest PipeFirst` in the `H³` bootstrap. -/
def pipeEllipticK (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  pipeStokesH3Const Lz hL HL

lemma pipeEllipticK_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ pipeEllipticK Lz hL HL :=
  pipeStokesH3Const_ge_one Lz hL HL

/-- Norm-squared formula for a `SlabVector` represented a.e. by an indicator on `Ioo 0 T ×ˢ PipeFund Lz`. -/
private lemma slab_norm_sq_of_ae {Lz T : ℝ} (g : Field) (X : SlabVector)
    (hg : ContinuousOn g (Ioo 0 T ×ˢ closedPipe))
    (hX : ∀ᵐ p : ℝ × Space3, X p = (Ioo 0 T ×ˢ PipeFund Lz).indicator g p) :
    Integrable (fun t => normL2Pipe Lz (fun x => g (t, x)) ^ 2) (volume.restrict (Ioo 0 T)) ∧
    ‖X‖ ^ 2 = ∫ t in Ioo 0 T, normL2Pipe Lz (fun x => g (t, x)) ^ 2 := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  let Q : Set (ℝ × Space3) := Ioo 0 T ×ˢ PipeFund Lz
  have hQ_meas : MeasurableSet Q := measurableSet_Ioo.prod (fund_measurable Lz)
  have hint_X : Integrable (fun p => ‖X p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable X)).mp (Lp.memLp X)
  have hX_sq_ae : (fun p => ‖X p‖ ^ 2) =ᵐ[volume] Q.indicator (fun p => ‖g p‖ ^ 2) := by
    filter_upwards [hX] with p hp
    rw [hp]; by_cases hpm : p ∈ Q
    · rw [indicator_of_mem hpm, indicator_of_mem hpm]
    · rw [indicator_of_notMem hpm, indicator_of_notMem hpm, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hint_ind : Integrable (Q.indicator (fun p => ‖g p‖ ^ 2)) volume :=
    hint_X.congr hX_sq_ae
  have hint_prod : Integrable (fun p => ‖g p‖ ^ 2) ((volume.restrict (Ioo 0 T)).prod (pipeMeasure Lz)) := by
    rw [integrable_indicator_iff hQ_meas] at hint_ind
    change Integrable (fun p => ‖g p‖ ^ 2) (volume.restrict (Ioo 0 T ×ˢ PipeFund Lz)) at hint_ind
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_ind
  have hslice_mem (t : ℝ) (ht : t ∈ Ioo 0 T) : MemLp (fun x => g (t, x)) 2 (pipeMeasure Lz) :=
    memLp_closed (hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
  refine ⟨hint_prod.integral_prod_left.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (normL2Pipe_sq_eq_integral (hslice_mem t ht)).symm), ?_⟩
  have h1 : ‖X‖ ^ 2 = ∫ p, ‖X p‖ ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq (x := X), L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact real_inner_self_eq_norm_sq (x := X p)
  rw [h1, integral_congr_ae hX_sq_ae, integral_indicator hQ_meas]
  change (∫ p, ‖g p‖ ^ 2 ∂volume.restrict (Ioo 0 T ×ˢ PipeFund Lz)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (∫ p, ‖g p‖ ^ 2 ∂(volume.restrict (Ioo 0 T)).prod (pipeMeasure Lz)) = _
  rw [integral_prod _ hint_prod]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
    (normL2Pipe_sq_eq_integral (hslice_mem t ht)).symm

/-- Linear combination of five `SlabVector`s represented a.e. by indicators on `Ioo 0 T ×ˢ PipeFund Lz`. -/
private lemma slab_combo5_ae {Lz T μ : ℝ} {f1 f2 f3 f4 f5 : Field}
    {X1 X2 X3 X4 X5 : SlabVector}
    (h1 : ∀ᵐ p : ℝ × Space3, X1 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator f1 p)
    (h2 : ∀ᵐ p : ℝ × Space3, X2 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator f2 p)
    (h3 : ∀ᵐ p : ℝ × Space3, X3 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator f3 p)
    (h4 : ∀ᵐ p : ℝ × Space3, X4 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator f4 p)
    (h5 : ∀ᵐ p : ℝ × Space3, X5 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator f5 p) :
    ∀ᵐ p : ℝ × Space3, (-X1 + μ • X2 - X3 + (2 : ℝ) • X4 + X5) p =
      (Ioo 0 T ×ˢ PipeFund Lz).indicator
        (fun q => -f1 q + μ • f2 q - f3 q + (2 : ℝ) • f4 q + f5 q) p := by
  filter_upwards [
    Lp.coeFn_add (-X1 + μ • X2 - X3 + (2 : ℝ) • X4) X5,
    Lp.coeFn_add (-X1 + μ • X2 - X3) ((2 : ℝ) • X4),
    Lp.coeFn_sub (-X1 + μ • X2) X3,
    Lp.coeFn_add (-X1) (μ • X2),
    Lp.coeFn_neg X1, Lp.coeFn_smul μ X2, Lp.coeFn_smul (2 : ℝ) X4,
    h1, h2, h3, h4, h5] with p e1 e2 e3 e4 e5 e6 e7 a1 a2 a3 a4 a5
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.sub_apply, e4, Pi.add_apply,
    e5, Pi.neg_apply, e6, Pi.smul_apply, e7, Pi.smul_apply, a1, a2, a3, a4, a5]
  by_cases hp : p ∈ Ioo 0 T ×ˢ PipeFund Lz
  · simp only [indicator_of_mem hp]
  · simp only [indicator_of_notMem hp, neg_zero, smul_zero, add_zero, sub_zero]

/-- Linear combination of five smooth `PipeFirst` witnesses and its `H¹` spacetime norm-squared formula. -/
private lemma pipeFirst_combo_norm_sq {Lz μ Tmax T : ℝ} (hL : 0 < Lz) (hT : T < Tmax)
    {dt_f W_f adv_f lift_f h_f : Field}
    (hdt_sm : ContDiffOn ℝ ∞ dt_f (closedTube Tmax))
    (hW_sm : ContDiffOn ℝ ∞ W_f (closedTube Tmax))
    (hadv_sm : ContDiffOn ℝ ∞ adv_f (closedTube Tmax))
    (hlift_sm : ContDiffOn ℝ ∞ lift_f (closedTube Tmax))
    (hh_sm : ContDiffOn ℝ ∞ h_f (closedTube Tmax))
    (hS_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz
      (fun x => -dt_f (t, x) + μ • W_f (t, x) - adv_f (t, x) + (2 : ℝ) • lift_f (t, x) + h_f (t, x)))
    {dt_E v_E adv_E lift_E h_E : PipeFirst}
    (hdt_ae0 : ∀ᵐ p : ℝ × Space3, dt_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator dt_f p)
    (hdt_aej : ∀ j : Fin 3, ∀ᵐ p : ℝ × Space3, dt_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) dt_f) p)
    (hv_ae0 : ∀ᵐ p : ℝ × Space3, v_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator W_f p)
    (hv_aej : ∀ j : Fin 3, ∀ᵐ p : ℝ × Space3, v_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) W_f) p)
    (hadv_ae0 : ∀ᵐ p : ℝ × Space3, adv_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator adv_f p)
    (hadv_aej : ∀ j : Fin 3, ∀ᵐ p : ℝ × Space3, adv_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) adv_f) p)
    (hlift_ae0 : ∀ᵐ p : ℝ × Space3, lift_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator lift_f p)
    (hlift_aej : ∀ j : Fin 3, ∀ᵐ p : ℝ × Space3, lift_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) lift_f) p)
    (hh_ae0 : ∀ᵐ p : ℝ × Space3, h_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator h_f p)
    (hh_aej : ∀ j : Fin 3, ∀ᵐ p : ℝ × Space3, h_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) h_f) p) :
    let S_f : Field := fun p => -dt_f p + μ • W_f p - adv_f p + (2 : ℝ) • lift_f p + h_f p
    let S_E : PipeFirst := -dt_E + μ • v_E - adv_E + (2 : ℝ) • lift_E + h_E
    Integrable (fun t => normH1Pipe Lz (fun x => S_f (t, x)) ^ 2) (volume.restrict (Ioo 0 T)) ∧
    ‖S_E‖ ^ 2 = ∫ t in Ioo 0 T, normH1Pipe Lz (fun x => S_f (t, x)) ^ 2 := by
  intro S_f S_E
  have hS_sm : ContDiffOn ℝ ∞ S_f (closedTube Tmax) :=
    (((hdt_sm.neg.add ((contDiffOn_const (c := μ)).smul hW_sm)).sub hadv_sm).add
      ((contDiffOn_const (c := (2 : ℝ))).smul hlift_sm)).add hh_sm
  have hcoord (idx : Fin 4) :
      S_E idx = -dt_E idx + μ • v_E idx - adv_E idx + (2 : ℝ) • lift_E idx + h_E idx := by
    simp only [S_E, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply]
  have hS_ae0 : ∀ᵐ p : ℝ × Space3, S_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator S_f p := by
    rw [hcoord 0]
    exact slab_combo5_ae hdt_ae0 hv_ae0 hadv_ae0 hlift_ae0 hh_ae0
  have hS_aej (j : Fin 3) : ∀ᵐ p : ℝ × Space3,
      S_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) S_f) p := by
    rw [hcoord j.succ]
    filter_upwards [slab_combo5_ae (hdt_aej j) (hv_aej j) (hadv_aej j) (hlift_aej j) (hh_aej j)] with p hp_eq
    rw [hp_eq]
    by_cases hp : p ∈ Ioo 0 T ×ˢ PipeFund Lz
    · simp only [indicator_of_mem hp]
      have hpT : p ∈ Tube Tmax := ⟨⟨hp.1.1, hp.1.2.trans hT⟩, hp.2.1⟩
      have hd_of {g : Field} (hg : ContDiffOn ℝ ∞ g (closedTube Tmax)) : DifferentiableAt ℝ g p :=
        ((hg.mono (tube_sub_closedTube Tmax)).contDiffAt (tube_open.mem_nhds hpT)).differentiableAt (by simp)
      have h1 := hd_of hdt_sm
      have h2 := hd_of hW_sm
      have h3 := hd_of hadv_sm
      have h4 := hd_of hlift_sm
      have h5 := hd_of hh_sm
      rw [alongWithin_eq_along hpT, alongWithin_eq_along hpT, alongWithin_eq_along hpT,
        alongWithin_eq_along hpT, alongWithin_eq_along hpT, alongWithin_eq_along hpT]
      unfold along S_f
      have hfd : HasFDerivAt (fun q => -dt_f q + μ • W_f q - adv_f q + (2 : ℝ) • lift_f q + h_f q)
          (-fderiv ℝ dt_f p + μ • fderiv ℝ W_f p - fderiv ℝ adv_f p +
            (2 : ℝ) • fderiv ℝ lift_f p + fderiv ℝ h_f p) p :=
        ((((h1.hasFDerivAt.neg).add (h2.hasFDerivAt.const_smul μ)).sub h3.hasFDerivAt).add
          (h4.hasFDerivAt.const_smul (2 : ℝ))).add h5.hasFDerivAt
      rw [hfd.fderiv]
      rfl
    · simp only [indicator_of_notMem hp]
  have hsub : Ioo 0 T ×ˢ closedPipe ⊆ closedTube Tmax :=
    Set.prod_mono (Ioo_subset_Ioo le_rfl hT.le) Subset.rfl
  obtain ⟨hi0, hsq0⟩ := slab_norm_sq_of_ae S_f (S_E 0) (hS_sm.continuousOn.mono hsub) hS_ae0
  have hcj (j : Fin 3) := slab_norm_sq_of_ae (alongWithin Tmax (axisDir j) S_f) (S_E j.succ)
    ((alongWithin_smooth hS_sm (axisDir j)).continuousOn.mono hsub) (hS_aej j)
  have hi_sum : Integrable (fun t => normL2Pipe Lz (fun x => S_f (t, x)) ^ 2 +
      ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) S_f (t, x)) ^ 2)
      (volume.restrict (Ioo 0 T)) :=
    hi0.add (integrable_finsetSum _ fun j _ => (hcj j).1)
  have hi_H1 : Integrable (fun t => normH1Pipe Lz (fun x => S_f (t, x)) ^ 2) (volume.restrict (Ioo 0 T)) := by
    refine hi_sum.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (slice_H1_sq_eq hL hS_sm hS_per ⟨ht.1, ht.2.trans hT⟩).symm
  refine ⟨hi_H1, ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, hsq0]
  simp_rw [fun j => (hcj j).2]
  rw [← integral_finsetSum _ fun j _ => (hcj j).1,
    ← integral_add hi0 (integrable_finsetSum _ fun j _ => (hcj j).1)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
    (slice_H1_sq_eq hL hS_sm hS_per ⟨ht.1, ht.2.trans hT⟩).symm

/-- Slicewise Stokes hypotheses (smoothness, periodicity, wall, divergence-free, zero axial mean)
for the weighted fluctuation `w t = fluctuation Lz μ t (u t)`. -/
private lemma fluctuation_slice_stokes_props {Lz ν μ Tmax : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    let w := fluctuation Lz μ t (u t)
    ContDiffOn ℝ ∞ w closedPipe ∧
    IsAxialPeriodic Lz w ∧
    (∀ x, radSq3 x = 1 → w x = 0) ∧
    (∀ x ∈ PipeOpen, div3R w x = 0) ∧
    (∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, w (mkSpace3 (x 0) (x 1) z) = 0) := by
  intro w
  have hu_sm := hs.2.2.2.2.2.2.1.1
  have hW_sm := fluctuation_closed_smooth hL.le μ hu_sm
  have hw_sm : ContDiffOn ℝ ∞ w closedPipe :=
    hW_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hu_o := (hs.2.2.2.2.2.1 t ht.1 ht.2).1
  have hu_p := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have hw_per : IsAxialPeriodic Lz w := fun x => by
    dsimp only [w, fluctuation, nonZeroAxialR]; rw [hu_p x]; rfl
  have hw_wall : ∀ x, radSq3 x = 1 → w x = 0 := fun x hx => by
    have hu_wall := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.2.2
    dsimp only [w, fluctuation, nonZeroAxialR, axialMeanR]
    rw [hu_wall x hx]
    have h0 : ∀ z : ℝ, u t (mkSpace3 (x 0) (x 1) z) = 0 := fun z => hu_wall _ hx
    simp [h0]
  have hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, w (mkSpace3 (x 0) (x 1) z) = 0 := fun x hx => by
    have hi : IntegrableOn (fun z => u t (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) :=
      axial_integrable Lz hx hu_o.continuousOn
    have hmc (z : ℝ) : axialMeanR Lz (u t) (mkSpace3 (x 0) (x 1) z) = axialMeanR Lz (u t) x := by
      unfold axialMeanR; rfl
    dsimp only [w, fluctuation, nonZeroAxialR]
    simp_rw [hmc]
    rw [integral_smul, integral_sub hi (integrableOn_const (by simp)), setIntegral_const,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
    unfold axialMeanR
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_self, smul_zero]
  have hw_div : ∀ x ∈ PipeOpen, div3R w x = 0 := fun x hx => by
    have hu_div : ∀ y ∈ PipeOpen, div3R (u t) y = 0 := fun y hy => (hs.2.2.2.2.2.2.2 t ht.1 ht.2 y hy).2
    have hcomp_i (i : Fin 3) : partial3 i (fun y => w y i) x =
        fluctuation Lz μ t (partial3 i (u t)) x i := by
      rw [component_partial (((hw_sm.mono open_sub_closed).contDiffAt
          (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)) i i,
        fluctuation_partial hL hu_o hu_p hx i]
    unfold div3R
    simp_rw [hcomp_i]
    have hcomp_u (i : Fin 3) (y : Space3) (hy : y ∈ PipeOpen) :
        partial3 i (u t) y i = partial3 i (fun z => u t z i) y :=
      (component_partial ((hu_o.contDiffAt (pipeOpen_isOpen.mem_nhds hy)).differentiableAt (by simp)) i i).symm
    have hi_u (i : Fin 3) : IntegrableOn (fun z => partial3 i (u t) (mkSpace3 (x 0) (x 1) z)) (Ioo 0 Lz) :=
      axial_integrable Lz hx (partial3_smooth hu_o i).continuousOn
    have hterm (i : Fin 3) : fluctuation Lz μ t (partial3 i (u t)) x i =
        Real.exp (μ * t) * (partial3 i (fun z => u t z i) x -
          Lz⁻¹ * ∫ z in Ioo 0 Lz, partial3 i (fun z' => u t z' i) (mkSpace3 (x 0) (x 1) z)) := by
      unfold fluctuation nonZeroAxialR axialMeanR
      let pi : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
      change Real.exp (μ * t) * (partial3 i (u t) x i -
        Lz⁻¹ * pi (∫ z in Ioo 0 Lz, partial3 i (u t) (mkSpace3 (x 0) (x 1) z))) = _
      rw [← pi.integral_comp_comm (hi_u i), hcomp_u i x hx]
      congr 2; congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun z _ => hcomp_u i _ hx
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← integral_finsetSum _ fun i _ =>
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).integrable_comp (hi_u i)).congr
          (ae_of_all _ fun z => hcomp_u i _ hx)]
    have h0 : ∑ i : Fin 3, partial3 i (fun z => u t z i) x = 0 := hu_div x hx
    have h1 : ∫ z in Ioo 0 Lz, ∑ i : Fin 3, partial3 i (fun z' => u t z' i) (mkSpace3 (x 0) (x 1) z) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z _ => hu_div _ hx
    rw [h0, h1, mul_zero, sub_zero, mul_zero]
  exact ⟨hw_sm, hw_per, hw_wall, hw_div, hw_zero⟩

/-- `MemLp` of `t ↦ normGradL2Pipe Lz (weakDerivPipe Lz 2 (fluctuation Lz μ t (u t)))` on `(0, T)`. -/
private lemma fluctuation_grad_dz_memLp {Lz ν μ Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH3_mem : MemLp (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (fluctuation Lz μ t (u t)))) 2
      (volume.restrict (Ioo 0 T)) := by
  let w := fun t => fluctuation Lz μ t (u t)
  let W_f : Field := fun p => w p.1 p.2
  have hW_sm : ContDiffOn ℝ ∞ W_f (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  let dzW_f : Field := alongWithin Tmax (axisDir 2) W_f
  have hdzW_sm : ContDiffOn ℝ ∞ dzW_f (closedTube Tmax) := alongWithin_smooth hW_sm (axisDir 2)
  have hcont_dz : ContinuousOn (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t))) (Ioo 0 T) := by
    have hsq_cont : ContinuousOn (fun t => ∑ j : Fin 3,
        normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) dzW_f (t, x)) ^ 2) (Ioo 0 T) := by
      refine continuousOn_finsetSum Finset.univ fun j _ => ?_
      let g := alongWithin Tmax (axisDir j) dzW_f
      have hg_sm := alongWithin_smooth hdzW_sm (axisDir j)
      refine ContinuousOn.congr (f := fun t => ∫ x in PipeFund Lz, ‖g (t, x)‖ ^ 2) ?_ ?_
      · have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
        intro t0 ht0
        obtain ⟨δ, hδ, hsub0⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
        set ε := δ / 2
        have hε : 0 < ε := half_pos hδ
        have hcb : Metric.closedBall t0 ε ⊆ Ioo 0 Tmax := fun s hsm => by
          rw [Metric.mem_closedBall] at hsm
          have hε_eq : ε = δ / 2 := rfl
          have hsT := hsub0 (show dist s t0 < δ by linarith)
          exact ⟨hsT.1, hsT.2.trans hT.2⟩
        have hK_c : IsCompact (Metric.closedBall t0 ε ×ˢ compactPipe Lz) :=
          (isCompact_closedBall t0 ε).prod (compactPipe_isCompact Lz)
        obtain ⟨M0, hM0⟩ := hK_c.exists_bound_of_continuousOn
          ((hg_sm.continuousOn.norm.pow 2).mono (Set.prod_mono hcb fun _ hx => hx.1))
        have hca : ContinuousAt (fun t => ∫ x, ‖g (t, x)‖ ^ 2 ∂pipeMeasure Lz) t0 := by
          refine continuousAt_of_dominated (bound := fun _ => max M0 0) ?_ ?_ (integrable_const _) ?_
          · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hsb
            exact ((hg_sm.continuousOn.norm.pow 2).comp (continuousOn_const.prodMk continuousOn_id)
              fun _ hx => ⟨hcb (Metric.ball_subset_closedBall hsb), hx⟩).mono
              (fun _ hx => open_sub_closed hx.1) |>.aestronglyMeasurable (μ := volume) (fund_measurable Lz)
          · filter_upwards [Metric.ball_mem_nhds t0 hε] with s hsb
            filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
            exact (hM0 (s, x) ⟨Metric.ball_subset_closedBall hsb, pipeFund_subset_compactPipe Lz hx⟩).trans
              (le_max_left M0 0)
          · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
            exact ((hg_sm.continuousOn.norm.pow 2).comp (continuousOn_id.prodMk continuousOn_const)
              fun s hsm => ⟨hsm, open_sub_closed hx.1⟩).continuousAt
              (isOpen_Ioo.mem_nhds ⟨ht0.1, ht0.2.trans hT.2⟩)
        exact hca.continuousWithinAt
      · intro t ht
        have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
        have hgc : ContinuousOn (fun x => g (t, x)) closedPipe :=
          hg_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨htm, hx⟩
        exact normL2Pipe_sq_eq_integral (memLp_closed hgc)
    refine hsq_cont.sqrt.congr fun t ht => ?_
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    obtain ⟨hw_sm, hw_per, _, _, _⟩ := fluctuation_slice_stokes_props (μ := μ) hL hs htm
    unfold normGradL2Pipe; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hae : weakDerivPipe Lz j (weakDerivPipe Lz 2 (w t)) =ᵐ[pipeMeasure Lz]
        fun x => alongWithin Tmax (axisDir j) dzW_f (t, x) := by
      refine (weakDerivPipe2_eq_pipeD_ae hL hw_sm hw_per j 2).trans ?_
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [alongWithin_axis_eq_pipeD hdzW_sm htm hx.1 j, pipeD_eq_partial3 _ j hx.1,
        pipeD_eq_partial3 _ j hx.1]
      refine partial3_congr_nhds' j ?_
      filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
      exact (alongWithin_axis_eq_pipeD hW_sm htm hy 2).symm
    rw [normL2Pipe_congr_ae hae]
  refine hH3_mem.mono' (hcont_dz.aestronglyMeasurable (μ := volume) measurableSet_Ioo) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)) from Real.sqrt_nonneg _)]
  have hle1 : normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)) ≤ normHessL2Pipe Lz (w t) := by
    unfold normGradL2Pipe normHessL2Pipe
    refine Real.sqrt_le_sqrt ?_
    refine Finset.sum_le_sum fun j _ => ?_
    exact Finset.single_le_sum (f := fun k : Fin 3 => normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz k (w t))) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)
  have hle2 : normHessL2Pipe Lz (w t) ≤ normH2Pipe Lz (w t) := by
    unfold normH2Pipe; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  exact (hle1.trans hle2).trans (normH2Pipe_le_normH3Pipe _)

/-- Slicewise `H³` Stokes bound for `fluctuation Lz μ t (u t)` on `t ∈ Ioo 0 Tmax`. -/
private lemma fluctuation_slice_H3_bound {Lz ν μ Tmax : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) {t : ℝ} (ht : t ∈ Ioo 0 Tmax)
    (hS_sm : ContDiffOn ℝ ∞ (fun x =>
      -(alongWithin Tmax Tdirection (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (t, x)) +
      μ • fluctuation Lz μ t (u t) x -
      poiseuilleV x • alongWithin Tmax (axisDir 2) (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (t, x) +
      (2 : ℝ) • mkSpace3 0 0 (WfieldR (fluctuation Lz μ t (u t)) x) +
      forcingWithin Lz μ Tmax u (t, x)) closedPipe)
    (hS_per : IsAxialPeriodic Lz (fun x =>
      -(alongWithin Tmax Tdirection (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (t, x)) +
      μ • fluctuation Lz μ t (u t) x -
      poiseuilleV x • alongWithin Tmax (axisDir 2) (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (t, x) +
      (2 : ℝ) • mkSpace3 0 0 (WfieldR (fluctuation Lz μ t (u t)) x) +
      forcingWithin Lz μ Tmax u (t, x))) :
    ν * normH3Pipe Lz (fluctuation Lz μ t (u t)) ≤
      pipeStokesH3Const Lz hL HL * normH1Pipe Lz (fun x =>
        -(alongWithin Tmax Tdirection (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (t, x)) +
        μ • fluctuation Lz μ t (u t) x -
        poiseuilleV x • alongWithin Tmax (axisDir 2) (fun p => fluctuation Lz μ p.1 (u p.1) p.2) (t, x) +
        (2 : ℝ) • mkSpace3 0 0 (WfieldR (fluctuation Lz μ t (u t)) x) +
        forcingWithin Lz μ Tmax u (t, x)) := by
  let w := fun s => fluctuation Lz μ s (u s)
  let W_f : Field := fun p => w p.1 p.2
  have hu_sm := hs.2.2.2.2.2.2.1.1
  have hW_sm : ContDiffOn ℝ ∞ W_f (closedTube Tmax) := fluctuation_closed_smooth hL.le μ hu_sm
  obtain ⟨hw_sm, hw_per, hw_wall, hw_div, hw_zero⟩ := fluctuation_slice_stokes_props (μ := μ) hL hs ht
  let π_t : Space3 → ℝ := fun x => Real.exp (μ * t) * nonZeroAxialScalar Lz (P t) x
  have hP_cl : ContDiffOn ℝ ∞ (P t) closedPipe := (hs.2.2.2.2.2.2.1.2 t ht).2.2
  have hP_o : ContDiffOn ℝ ∞ (P t) PipeOpen := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.1
  have hP_per : IsAxialPeriodic Lz (P t) := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.2.1
  have hπ_sm : ContDiffOn ℝ ∞ π_t closedPipe :=
    contDiffOn_const.mul (hP_cl.sub (scalar_mean_closed_smooth hL.le hP_cl))
  have hπ_per : IsAxialPeriodic Lz π_t := fun x => by
    dsimp only [π_t, nonZeroAxialScalar, axialMeanScalar]; rw [hP_per x]; rfl
  have heq_t : ∀ x ∈ PipeOpen, -(ν • lap3R (w t) x) + grad3R π_t x =
      -(alongWithin Tmax Tdirection W_f (t, x)) + μ • w t x -
      poiseuilleV x • alongWithin Tmax (axisDir 2) W_f (t, x) +
      (2 : ℝ) • mkSpace3 0 0 (WfieldR (w t) x) + forcingWithin Lz μ Tmax u (t, x) := by
    intro x hx
    have hgrad_π : grad3R π_t x = fluctuation Lz μ t (grad3R (P t)) x := by
      ext i
      change partial3 i (fun y => Real.exp (μ * t) * nonZeroAxialScalar Lz (P t) y) x =
        (Real.exp (μ * t) • nonZeroAxialR Lz (grad3R (P t)) x) i
      rw [partial3_const_mul (Real.exp (μ * t)) i,
        nonZeroAxialScalar_partial hL hP_o hP_per hx i]
      rfl
    have hpde := fluctuation_equation (μ := μ) hL hs ht hx
    dsimp only at hpde
    have hdt_eq : alongWithin Tmax Tdirection W_f (t, x) = deriv (fun s => w s x) t := by
      rw [alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩]
      exact (tube_rate (hW_sm.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨ht, hx⟩).deriv.symm
    have hadv_eq : alongWithin Tmax (axisDir 2) W_f (t, x) = partial3 2 (w t) x := by
      rw [alongWithin_axis_eq_pipeD hW_sm ht hx 2, pipeD_eq_partial3 (w t) 2 hx]
    have hlift_eq : mkSpace3 0 0 (WfieldR (w t) x) = pipeLift x (w t x) := rfl
    have hh_eq : forcingWithin Lz μ Tmax u (t, x) = -fluctuation Lz μ t (advect3R (u t) (u t)) x :=
      forcingWithin_eq hu_sm (p := (t, x)) ⟨ht, hx⟩
    rw [hgrad_π, hdt_eq, hadv_eq, hlift_eq, hh_eq]
    change -(ν • lap3R (w t) x) + fluctuation Lz μ t (grad3R (P t)) x =
      -deriv (fun s => w s x) t + μ • w t x - poiseuilleV x • partial3 2 (w t) x +
        (2 : ℝ) • pipeLift x (w t x) + -fluctuation Lz μ t (advect3R (u t) (u t)) x
    rw [← sub_eq_zero] at hpde ⊢
    rw [← hpde]; abel
  exact pipe_stokes_H3_general hL HL hν hw_sm hπ_sm hS_sm hw_per hπ_per hS_per hw_wall hw_div hw_zero heq_t

/-- Helper: builds the `h_E : PipeFirst` witness for `forcingWithin Lz μ Tmax u` from `jetSlices`. -/
private lemma build_forcing_pipeFirst {Lz ν μ Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (PipeSlice Lz)}
    (hF : jetSlices Lz T (forcingField Lz μ u) F dF) :
    let h_f : Field := forcingWithin Lz μ Tmax u
    ∃ h_E : PipeFirst,
      (∀ᵐ p : ℝ × Space3, h_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator h_f p) ∧
      (∀ j : Fin 3, ∀ᵐ p : ℝ × Space3,
        h_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) h_f) p) ∧
      ‖h_E‖ ≤ ‖F‖ := by
  intro h_f
  have hu_sm := hs.2.2.2.2.2.2.1.1
  have hh_sm : ContDiffOn ℝ ∞ h_f (closedTube Tmax) := forcingWithin_smooth hL.le hu_sm
  have hF_norm_mem : MemLp (fun t => ‖F t‖) 2 (volume.restrict (Ioo 0 T)) :=
    (Lp.memLp F).norm.restrict (Ioo 0 T)
  have hforcing_eq (t : ℝ) (ht : t ∈ Ioo 0 Tmax) (x : Space3) (hx : x ∈ PipeOpen) :
      h_f (t, x) = -forcingField Lz μ u t x := by
    dsimp only [h_f]
    rw [forcingWithin_eq hu_sm (p := (t, x)) ⟨ht, hx⟩]
    congr 1
    unfold fluctuation forcingField weightedConvection nonZeroAxialR axialMeanR
    rw [smul_sub, smul_comm (Real.exp (μ * t)) Lz⁻¹, ← integral_smul]
  have hh_dom : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      normL2Pipe Lz (fun x => h_f (t, x)) ^ 2 +
        ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) h_f (t, x)) ^ 2 ≤
        ‖F t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hF] with t ht hjt
    simp only [ht, ↓reduceIte] at hjt
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have h0 : normL2Pipe Lz (fun x => h_f (t, x)) = ‖F t none‖ := by
      have hae : (fun x => h_f (t, x)) =ᵐ[pipeMeasure Lz] fun x => -(F t none x) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz), hjt.1 none] with x hx hf0
        rw [hforcing_eq t htm x hx.1, hf0]; rfl
      rw [normL2Pipe_congr_ae hae, normL2Pipe_neg', Lp.norm_def]; rfl
    have hj (j : Fin 3) : normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) h_f (t, x)) =
        ‖F t (some (j, none))‖ := by
      have hae : (fun x => alongWithin Tmax (axisDir j) h_f (t, x)) =ᵐ[pipeMeasure Lz]
          fun x => -(F t (some (j, none)) x) := by
        filter_upwards [ae_restrict_mem (fund_measurable Lz), hjt.1 (some (j, none))] with x hx hfj
        rw [alongWithin_axis_eq_pipeD hh_sm htm hx.1 j, pipeD_eq_partial3 _ j hx.1, hfj]
        have hev : (fun y => h_f (t, y)) =ᶠ[𝓝 x] fun y => -forcingField Lz μ u t y := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using hforcing_eq t htm y hy
        rw [partial3_congr_nhds' j hev]; unfold partial3 jetField; rw [fderiv_fun_neg]; rfl
      rw [normL2Pipe_congr_ae hae, normL2Pipe_neg', Lp.norm_def]; rfl
    rw [h0]
    simp_rw [hj]
    rw [PiLp.norm_sq_eq_of_L2]
    let sub : Finset JetIndex := {none, some (0, none), some (1, none), some (2, none)}
    have hsub_le : ∑ idx ∈ sub, ‖F t idx‖ ^ 2 ≤ ∑ idx : JetIndex, ‖F t idx‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hsub_eq : ∑ idx ∈ sub, ‖F t idx‖ ^ 2 =
        ‖F t none‖ ^ 2 + ∑ j : Fin 3, ‖F t (some (j, none))‖ ^ 2 := by
      rw [Fin.sum_univ_three]; simp [sub, add_assoc]
    linarith
  obtain ⟨h_E, hh_ae0, hh_aej, _, hh_norm⟩ :=
    pipeFirstOf_exists (Lz := Lz) hT.2 h_f (fun t => ‖F t‖) hh_sm hF_norm_mem hh_dom
  have hF_le : timeL2 T (fun t => ‖F t‖) ≤ ‖F‖ := by
    rw [Lp.norm_def]; unfold timeL2 timeLp
    refine ENNReal.toReal_mono (Lp.memLp F).eLpNorm_lt_top.ne ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    exact le_of_eq (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable F).norm (Lp.aestronglyMeasurable F)
      (ae_of_all _ fun _ => norm_norm _))
  exact ⟨h_E, hh_ae0, hh_aej, hh_norm.trans hF_le⟩

/-- Helper: builds the `dt_E : PipeFirst` witness for the time derivative of `fluctuation`. -/
private lemma build_dt_pipeFirst {Lz ν μ Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hdt_mem : MemLp (fun t => normL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) 2 (volume.restrict (Ioo 0 T)))
    (hgrad_dt_mem : MemLp (fun t => normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) 2 (volume.restrict (Ioo 0 T))) :
    let dt_f : Field := alongWithin Tmax Tdirection (fun p => fluctuation Lz μ p.1 (u p.1) p.2)
    let dtW := fun t x => deriv (fun s => fluctuation Lz μ s (u s) x) t
    ∃ dt_E : PipeFirst,
      (∀ᵐ p : ℝ × Space3, dt_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator dt_f p) ∧
      (∀ j : Fin 3, ∀ᵐ p : ℝ × Space3,
        dt_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) dt_f) p) ∧
      ‖dt_E‖ ≤ timeL2 T (fun t => normL2Pipe Lz (dtW t)) + timeL2 T (fun t => normGradL2Pipe Lz (dtW t)) := by
  intro dt_f dtW
  let W_f : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
  have hW_sm : ContDiffOn ℝ ∞ W_f (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hdt_sm : ContDiffOn ℝ ∞ dt_f (closedTube Tmax) := alongWithin_smooth hW_sm Tdirection
  have hW_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => W_f (t, x)) := fun t ht =>
    (fluctuation_slice_stokes_props (μ := μ) hL hs ht).2.1
  have hdt_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => dt_f (t, x)) := fun t ht =>
    alongWithin_periodic hW_per Tdirection ht
  have hdt_dom : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      normL2Pipe Lz (fun x => dt_f (t, x)) ^ 2 +
        ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) dt_f (t, x)) ^ 2 ≤
        (normL2Pipe Lz (dtW t) + normGradL2Pipe Lz (dtW t)) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hae_dt : (fun x => dt_f (t, x)) =ᵐ[pipeMeasure Lz] dtW t := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      dsimp only [dt_f, dtW]
      rw [alongWithin_eq_along (p := (t, x)) ⟨htm, hx.1⟩]
      exact (tube_rate (hW_sm.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨htm, hx.1⟩).deriv.symm
    rw [← slice_H1_sq_eq hL hdt_sm hdt_per htm]
    unfold normH1Pipe
    rw [Real.sq_sqrt (by positivity), normL2Pipe_congr_ae hae_dt]
    have hgrad_eq : normGradL2Pipe Lz (fun x => dt_f (t, x)) = normGradL2Pipe Lz (dtW t) := by
      unfold normGradL2Pipe; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [normL2Pipe_congr_ae (weakDerivPipe_congr_ae_vec hL hae_dt j)]
    rw [hgrad_eq]
    have ha0 : 0 ≤ normL2Pipe Lz (dtW t) := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ normGradL2Pipe Lz (dtW t) := Real.sqrt_nonneg _
    nlinarith
  obtain ⟨dt_E, hdt_ae0, hdt_aej, _, hdt_norm⟩ :=
    pipeFirstOf_exists (Lz := Lz) hT.2 dt_f
      (fun t => normL2Pipe Lz (dtW t) + normGradL2Pipe Lz (dtW t))
      hdt_sm (hdt_mem.add hgrad_dt_mem) hdt_dom
  have htri : timeL2 T (fun t => normL2Pipe Lz (dtW t) + normGradL2Pipe Lz (dtW t)) ≤
      timeL2 T (fun t => normL2Pipe Lz (dtW t)) + timeL2 T (fun t => normGradL2Pipe Lz (dtW t)) := by
    have h1 : ‖hdt_mem.toLp _ + hgrad_dt_mem.toLp _‖ ≤ ‖hdt_mem.toLp _‖ + ‖hgrad_dt_mem.toLp _‖ :=
      norm_add_le _ _
    rw [Lp.norm_toLp _ hdt_mem, Lp.norm_toLp _ hgrad_dt_mem] at h1
    have h2 : ‖hdt_mem.toLp _ + hgrad_dt_mem.toLp _‖ =
        timeL2 T (fun t => normL2Pipe Lz (dtW t) + normGradL2Pipe Lz (dtW t)) := by
      rw [Lp.norm_def]; unfold timeL2 timeLp; congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_add (hdt_mem.toLp _) (hgrad_dt_mem.toLp _),
        hdt_mem.coeFn_toLp, hgrad_dt_mem.coeFn_toLp] with t a b c
      rw [a, Pi.add_apply, b, c]
    rwa [h2] at h1
  exact ⟨dt_E, hdt_ae0, hdt_aej, hdt_norm.trans htri⟩

/-- Helper: builds the `v_E`, `adv_E`, `lift_E : PipeFirst` witnesses for `fluctuation`. -/
private lemma build_linear_pipeFirsts {Lz ν μ Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH3_mem : MemLp (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T))) :
    let w := fun t => fluctuation Lz μ t (u t)
    let W_f : Field := fun p => w p.1 p.2
    let adv_f : Field := fun p => poiseuilleV p.2 • alongWithin Tmax (axisDir 2) W_f p
    let lift_f : Field := fun p => mkSpace3 0 0 (WfieldR (timeSlice W_f p.1) p.2)
    (∃ v_E : PipeFirst,
      (∀ᵐ p : ℝ × Space3, v_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator W_f p) ∧
      (∀ j : Fin 3, ∀ᵐ p : ℝ × Space3,
        v_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) W_f) p) ∧
      ‖v_E‖ ≤ (1 + Lz) * timeL2 T (fun t => normGradL2Pipe Lz (w t))) ∧
    (∃ adv_E : PipeFirst,
      (∀ᵐ p : ℝ × Space3, adv_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator adv_f p) ∧
      (∀ j : Fin 3, ∀ᵐ p : ℝ × Space3,
        adv_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) adv_f) p) ∧
      ‖adv_E‖ ≤ (5 * Lz + 2) * timeL2 T (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)))) ∧
    (∃ lift_E : PipeFirst,
      (∀ᵐ p : ℝ × Space3, lift_E 0 p = (Ioo 0 T ×ˢ PipeFund Lz).indicator lift_f p) ∧
      (∀ j : Fin 3, ∀ᵐ p : ℝ × Space3,
        lift_E j.succ p = (Ioo 0 T ×ˢ PipeFund Lz).indicator (alongWithin Tmax (axisDir j) lift_f) p) ∧
      ‖lift_E‖ ≤ (3 * Lz + 2) * timeL2 T (fun t => normGradL2Pipe Lz (w t))) := by
  intro w W_f adv_f lift_f
  have hW_sm : ContDiffOn ℝ ∞ W_f (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  let dzW_f : Field := alongWithin Tmax (axisDir 2) W_f
  have hdzW_sm : ContDiffOn ℝ ∞ dzW_f (closedTube Tmax) := alongWithin_smooth hW_sm (axisDir 2)
  have hadv_sm : ContDiffOn ℝ ∞ adv_f (closedTube Tmax) :=
    (poiseuilleV_closed_smooth Tmax).smul hdzW_sm
  have hlift_sm : ContDiffOn ℝ ∞ lift_f (closedTube Tmax) := liftField_closed_smooth hW_sm
  have hW_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => W_f (t, x)) := fun t ht =>
    (fluctuation_slice_stokes_props (μ := μ) hL hs ht).2.1
  have hdzW_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => dzW_f (t, x)) := fun t ht =>
    alongWithin_periodic hW_per (axisDir 2) ht
  have hadv_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => adv_f (t, x)) := fun t ht x => by
    dsimp only [adv_f]
    have hV : poiseuilleV (shiftZ Lz x) = poiseuilleV x := by simp [poiseuilleV, radSq3, shiftZ, mkSpace3]
    have hdz : alongWithin Tmax (axisDir 2) W_f (t, shiftZ Lz x) = alongWithin Tmax (axisDir 2) W_f (t, x) :=
      hdzW_per t ht x
    rw [hV, hdz]
  have hlift_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => lift_f (t, x)) := fun t ht x => by
    dsimp only [lift_f, WfieldR, timeSlice]
    have h0 : shiftZ Lz x 0 = x 0 := rfl
    have h1 : shiftZ Lz x 1 = x 1 := rfl
    have hW : W_f (t, shiftZ Lz x) = W_f (t, x) := hW_per t ht x
    rw [h0, h1, hW]
  have hgradW_mem : MemLp (fun t => normGradL2Pipe Lz (w t)) 2 (volume.restrict (Ioo 0 T)) := by
    have hc := (fluctuation_normGrad_continuousOn (μ := μ) hL hs hT.2).mono Ioo_subset_Icc_self
    refine hH3_mem.mono' (hc.aestronglyMeasurable (μ := volume) measurableSet_Ioo) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ normGradL2Pipe Lz (w t) from Real.sqrt_nonneg _)]
    exact ((normGradL2Pipe_le_normH1Pipe _).trans (normH1Pipe_le_normH2Pipe _)).trans
      (normH2Pipe_le_normH3Pipe _)
  have hgrad_dzW_mem := fluctuation_grad_dz_memLp (μ := μ) hL hs hT hH3_mem
  have hsm_time (c : ℝ) (hc : 0 ≤ c) (φ : ℝ → ℝ) :
      timeL2 T (fun t => c * φ t) = c * timeL2 T φ := by
    unfold timeL2 timeLp
    have h1 : (fun t => c * φ t) = c • φ := rfl
    rw [h1, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hc, ENNReal.toReal_ofReal hc]
  refine ⟨?_, ?_, ?_⟩
  · have hv_dom : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        normL2Pipe Lz (fun x => W_f (t, x)) ^ 2 +
          ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) W_f (t, x)) ^ 2 ≤
          ((1 + Lz) * normGradL2Pipe Lz (w t)) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      obtain ⟨hw_sm, hw_per, _, _, hw_zero⟩ := fluctuation_slice_stokes_props (μ := μ) hL hs htm
      rw [← slice_H1_sq_eq hL hW_sm hW_per htm]
      unfold normH1Pipe; rw [Real.sq_sqrt (by positivity)]
      have hpoin := pipe_axial_poincare_vec hL hw_sm hw_per hw_zero
      have hpoin2 : normL2Pipe Lz (w t) ^ 2 ≤ Lz ^ 2 * normGradL2Pipe Lz (w t) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg hpoin 2
      nlinarith [hpoin2, hL, sq_nonneg (normGradL2Pipe Lz (w t))]
    obtain ⟨v_E, hv_ae0, hv_aej, _, hv_norm⟩ :=
      pipeFirstOf_exists (Lz := Lz) hT.2 W_f (fun t => (1 + Lz) * normGradL2Pipe Lz (w t))
        hW_sm (hgradW_mem.const_mul (1 + Lz)) hv_dom
    rw [hsm_time (1 + Lz) (by positivity)] at hv_norm
    exact ⟨v_E, hv_ae0, hv_aej, hv_norm⟩
  · have hadv_dom : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        normL2Pipe Lz (fun x => adv_f (t, x)) ^ 2 +
          ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) adv_f (t, x)) ^ 2 ≤
          ((5 * Lz + 2) * normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t))) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      obtain ⟨hw_sm, hw_per, _, _, _⟩ := fluctuation_slice_stokes_props (μ := μ) hL hs htm
      rw [← slice_H1_sq_eq hL hadv_sm hadv_per htm]
      have hdz_sm : ContDiffOn ℝ ∞ (fun x => dzW_f (t, x)) closedPipe :=
        hdzW_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
      have hdz_eq_pipeD : ∀ x ∈ PipeOpen, dzW_f (t, x) = pipeD 2 (w t) x := fun x hx =>
        alongWithin_axis_eq_pipeD hW_sm htm hx 2
      have hdz_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, dzW_f (t, mkSpace3 (x 0) (x 1) z) = 0 := fun x hx => by
        have heq : ∫ z in Ioo 0 Lz, dzW_f (t, mkSpace3 (x 0) (x 1) z) =
            ∫ z in Ioo 0 Lz, pipeD 2 (w t) (mkSpace3 (x 0) (x 1) z) :=
          setIntegral_congr_fun measurableSet_Ioo fun z _ => hdz_eq_pipeD _ hx
        rw [heq]; exact pipeD2_zero_axial hL hw_sm hw_per hx
      have hbound := slice_adv_H1_sq_le hL hdz_sm (hdzW_per t htm) hdz_zero
      have hae_dz : (fun x => dzW_f (t, x)) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz 2 (w t) := by
        have h1 : (fun x => dzW_f (t, x)) =ᵐ[pipeMeasure Lz] pipeD 2 (w t) := by
          filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hdz_eq_pipeD x hx.1
        exact h1.trans (weakDerivPipe_eq_pipeD_ae hL hw_sm hw_per 2).symm
      have hgrad_eq : normGradL2Pipe Lz (fun x => dzW_f (t, x)) =
          normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)) := by
        unfold normGradL2Pipe; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [normL2Pipe_congr_ae (weakDerivPipe_congr_ae_vec hL hae_dz j)]
      rw [hgrad_eq] at hbound
      rw [mul_pow]; exact hbound
    obtain ⟨adv_E, hadv_ae0, hadv_aej, _, hadv_norm⟩ :=
      pipeFirstOf_exists (Lz := Lz) hT.2 adv_f
        (fun t => (5 * Lz + 2) * normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t)))
        hadv_sm (hgrad_dzW_mem.const_mul (5 * Lz + 2)) hadv_dom
    rw [hsm_time (5 * Lz + 2) (by positivity)] at hadv_norm
    exact ⟨adv_E, hadv_ae0, hadv_aej, hadv_norm⟩
  · have hlift_dom : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        normL2Pipe Lz (fun x => lift_f (t, x)) ^ 2 +
          ∑ j : Fin 3, normL2Pipe Lz (fun x => alongWithin Tmax (axisDir j) lift_f (t, x)) ^ 2 ≤
          ((3 * Lz + 2) * normGradL2Pipe Lz (w t)) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
      obtain ⟨hw_sm, hw_per, _, _, hw_zero⟩ := fluctuation_slice_stokes_props (μ := μ) hL hs htm
      rw [← slice_H1_sq_eq hL hlift_sm hlift_per htm, mul_pow]
      exact slice_lift_H1_sq_le hL hw_sm hw_per hw_zero
    obtain ⟨lift_E, hlift_ae0, hlift_aej, _, hlift_norm⟩ :=
      pipeFirstOf_exists (Lz := Lz) hT.2 lift_f (fun t => (3 * Lz + 2) * normGradL2Pipe Lz (w t))
        hlift_sm (hgradW_mem.const_mul (3 * Lz + 2)) hlift_dom
    rw [hsm_time (3 * Lz + 2) (by positivity)] at hlift_norm
    exact ⟨lift_E, hlift_ae0, hlift_aej, hlift_norm⟩

/-- Constructs the spacetime `EllipticTest PipeFirst` witness for a strong perturbed
Navier--Stokes solution on `(0, T)` by applying `pipe_stokes_H3_general` slicewise. -/
theorem build_pipe_elliptic_H3 {Lz ν μ Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hν : 0 < ν)
    (_hμ : 0 < μ) (_hμ1 : μ ≤ 1 / 2) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (PipeSlice Lz)}
    (hF : jetSlices Lz T (forcingField Lz μ u) F dF)
    (hdt_mem : MemLp (fun t => normL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) 2 (volume.restrict (Ioo 0 T)))
    (hgrad_dt_mem : MemLp (fun t => normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) 2 (volume.restrict (Ioo 0 T)))
    (hH3_mem : MemLp (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T))) :
    let w := fun t => fluctuation Lz μ t (u t)
    let dtW := fun t x => deriv (fun s => w s x) t
    EllipticTest PipeFirst (pipeEllipticK Lz hL HL) ν μ
      (timeL2 T (fun t => normL2Pipe Lz (dtW t)) + timeL2 T (fun t => normGradL2Pipe Lz (dtW t)))
      (timeL2 T (fun t => normGradL2Pipe Lz (w t)))
      (timeL2 T (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t))))
      (timeL2 T (fun t => normGradL2Pipe Lz (w t)))
      ‖F‖
      (timeL2 T (fun t => normH3Pipe Lz (w t))) := by
  intro w dtW
  set K := pipeEllipticK Lz hL HL
  have hK_ge1 : 1 ≤ K := pipeEllipticK_ge_one Lz hL HL
  have hKe_ge : 1 + Lz ^ 2 ≤ stokesKe Lz hL HL := by
    unfold stokesKe
    have h1 : 1 ≤ stokesKSpec hL HL + 1 := by linarith [stokesKSpec_nonneg hL HL]
    nlinarith [sq_nonneg Lz]
  have h5L_le_K : 5 * Lz + 2 ≤ K := by
    change 5 * Lz + 2 ≤ 30000 * stokesKe Lz hL HL
    nlinarith [sq_nonneg (Lz - 1), hKe_ge]
  have h3L_le_K : 3 * Lz + 2 ≤ K := by linarith
  have h1L_le_K : 1 + Lz ≤ K := by linarith
  -- Smooth closed-tube spacetime fields
  have hu_sm := hs.2.2.2.2.2.2.1.1
  let W_f : Field := fun p => w p.1 p.2
  let dt_f : Field := alongWithin Tmax Tdirection W_f
  let adv_f : Field := fun p => poiseuilleV p.2 • alongWithin Tmax (axisDir 2) W_f p
  let lift_f : Field := fun p => mkSpace3 0 0 (WfieldR (timeSlice W_f p.1) p.2)
  let h_f : Field := forcingWithin Lz μ Tmax u
  let S_f : Field := fun p => -dt_f p + μ • W_f p - adv_f p + (2 : ℝ) • lift_f p + h_f p
  have hW_sm : ContDiffOn ℝ ∞ W_f (closedTube Tmax) := fluctuation_closed_smooth hL.le μ hu_sm
  have hdt_sm : ContDiffOn ℝ ∞ dt_f (closedTube Tmax) := alongWithin_smooth hW_sm Tdirection
  have hadv_sm : ContDiffOn ℝ ∞ adv_f (closedTube Tmax) :=
    (poiseuilleV_closed_smooth Tmax).smul (alongWithin_smooth hW_sm (axisDir 2))
  have hlift_sm : ContDiffOn ℝ ∞ lift_f (closedTube Tmax) := liftField_closed_smooth hW_sm
  have hh_sm : ContDiffOn ℝ ∞ h_f (closedTube Tmax) := forcingWithin_smooth hL.le hu_sm
  have hS_sm : ContDiffOn ℝ ∞ S_f (closedTube Tmax) :=
    (((hdt_sm.neg.add ((contDiffOn_const (c := μ)).smul hW_sm)).sub hadv_sm).add
      ((contDiffOn_const (c := (2 : ℝ))).smul hlift_sm)).add hh_sm
  have hu_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (u t) := fun t ht =>
    (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have hW_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => W_f (t, x)) := fun t ht =>
    (fluctuation_slice_stokes_props (μ := μ) hL hs ht).2.1
  have hS_per : ∀ t ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun x => S_f (t, x)) := fun t ht x => by
    have hV : poiseuilleV (shiftZ Lz x) = poiseuilleV x := by simp [poiseuilleV, radSq3, shiftZ, mkSpace3]
    have h0 : shiftZ Lz x 0 = x 0 := rfl
    have h1 : shiftZ Lz x 1 = x 1 := rfl
    have hadvU : advectWithin Tmax u (t, shiftZ Lz x) = advectWithin Tmax u (t, x) := by
      have hu_per' : ∀ s ∈ Ioo 0 Tmax, IsAxialPeriodic Lz (fun y => (fun q : ℝ × Space3 => u q.1 q.2) (s, y)) :=
        hu_per
      unfold advectWithin
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdi : alongWithin Tmax (axisDir i) (fun q => u q.1 q.2) (t, shiftZ Lz x) =
          alongWithin Tmax (axisDir i) (fun q => u q.1 q.2) (t, x) :=
        alongWithin_periodic hu_per' (axisDir i) ht x
      dsimp only
      rw [hu_per t ht x, hdi]
    have hhm : axialMeanR Lz (fun y => advectWithin Tmax u (t, y)) (shiftZ Lz x) =
        axialMeanR Lz (fun y => advectWithin Tmax u (t, y)) x := rfl
    have hdt_p : alongWithin Tmax Tdirection W_f (t, shiftZ Lz x) = alongWithin Tmax Tdirection W_f (t, x) :=
      alongWithin_periodic hW_per Tdirection ht x
    have hW_p : W_f (t, shiftZ Lz x) = W_f (t, x) := hW_per t ht x
    have hdz_p : alongWithin Tmax (axisDir 2) W_f (t, shiftZ Lz x) = alongWithin Tmax (axisDir 2) W_f (t, x) :=
      alongWithin_periodic hW_per (axisDir 2) ht x
    dsimp only [S_f, dt_f, adv_f, lift_f, h_f, forcingWithin, WfieldR, timeSlice]
    rw [hdt_p, hW_p, hV, hdz_p, h0, h1, hadvU, hhm]
  -- Assemble the 5 `PipeFirst` witnesses
  obtain ⟨dt_E, hdt_ae0, hdt_aej, hdt_norm⟩ := build_dt_pipeFirst (μ := μ) hL hs hT hdt_mem hgrad_dt_mem
  obtain ⟨⟨v_E, hv_ae0, hv_aej, hv_norm⟩,
          ⟨adv_E, hadv_ae0, hadv_aej, hadv_norm⟩,
          ⟨lift_E, hlift_ae0, hlift_aej, hlift_norm⟩⟩ :=
    build_linear_pipeFirsts (μ := μ) hL hs hT hH3_mem
  obtain ⟨h_E, hh_ae0, hh_aej, hh_norm⟩ := build_forcing_pipeFirst (μ := μ) hL hs hT hF
  have hdt_bd : ‖dt_E‖ ≤ K * (timeL2 T (fun t => normL2Pipe Lz (dtW t)) +
      timeL2 T (fun t => normGradL2Pipe Lz (dtW t))) :=
    hdt_norm.trans (le_mul_of_one_le_left (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hK_ge1)
  have hv_bd : ‖v_E‖ ≤ K * timeL2 T (fun t => normGradL2Pipe Lz (w t)) :=
    hv_norm.trans (mul_le_mul_of_nonneg_right h1L_le_K ENNReal.toReal_nonneg)
  have hadv_bd : ‖adv_E‖ ≤ K * timeL2 T (fun t => normGradL2Pipe Lz (weakDerivPipe Lz 2 (w t))) :=
    hadv_norm.trans (mul_le_mul_of_nonneg_right h5L_le_K ENNReal.toReal_nonneg)
  have hlift_bd : ‖lift_E‖ ≤ K * timeL2 T (fun t => normGradL2Pipe Lz (w t)) :=
    hlift_norm.trans (mul_le_mul_of_nonneg_right h3L_le_K ENNReal.toReal_nonneg)
  have hh_bd : ‖h_E‖ ≤ K * ‖F‖ :=
    hh_norm.trans (le_mul_of_one_le_left (norm_nonneg F) hK_ge1)
  let S_E : PipeFirst := -dt_E + μ • v_E - adv_E + (2 : ℝ) • lift_E + h_E
  obtain ⟨hS_int, hS_norm_sq⟩ := pipeFirst_combo_norm_sq hL hT.2
    hdt_sm hW_sm hadv_sm hlift_sm hh_sm hS_per
    hdt_ae0 hdt_aej hv_ae0 hv_aej hadv_ae0 hadv_aej hlift_ae0 hlift_aej hh_ae0 hh_aej
  have hY_bd : ν * timeL2 T (fun t => normH3Pipe Lz (w t)) ≤ K * ‖S_E‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (norm_nonneg _))
    rw [mul_pow, mul_pow, timeL2_sq_eq_integral hH3_mem, hS_norm_sq,
      ← integral_const_mul, ← integral_const_mul]
    have hiL : Integrable (fun t => ν ^ 2 * normH3Pipe Lz (w t) ^ 2) (volume.restrict (Ioo 0 T)) :=
      (((memLp_two_iff_integrable_sq_norm hH3_mem.aestronglyMeasurable).mp hH3_mem).congr
        (ae_of_all _ fun t => by simp only [Real.norm_eq_abs, sq_abs]; rfl)).const_mul (ν ^ 2)
    refine integral_mono_ae hiL (hS_int.const_mul (K ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo 0 Tmax := ⟨ht.1, ht.2.trans hT.2⟩
    have hS_t_sm : ContDiffOn ℝ ∞ (fun x => S_f (t, x)) closedPipe :=
      hS_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨htm, hx⟩
    have hstokes := fluctuation_slice_H3_bound hL HL hν hs htm hS_t_sm (hS_per t htm)
    have hstokes_sq := pow_le_pow_left₀ (mul_nonneg hν.le (Real.sqrt_nonneg _)) hstokes 2
    rw [mul_pow, mul_pow] at hstokes_sq
    exact hstokes_sq
  exact ⟨dt_E, v_E, adv_E, lift_E, h_E, S_E, rfl, hY_bd, hdt_bd, hv_bd, hadv_bd, hlift_bd, hh_bd⟩

end PipePoiseuille
