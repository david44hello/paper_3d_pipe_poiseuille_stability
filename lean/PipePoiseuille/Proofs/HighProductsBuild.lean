-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighPipeInterp
public import PipePoiseuille.Proofs.HighDiskH3
public import PipePoiseuille.Proofs.HighDiskSup
public import PipePoiseuille.Proofs.HighH3Signals
public import PipePoiseuille.Proofs.LowProductsBuild
public import PipePoiseuille.Proofs.HighAgmonSup
public import PipePoiseuille.Proofs.IntegratedProjection
public import PipePoiseuille.Proofs.DiskSource
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Construction of `UpperProducts` for the high-regularity argument

Builds the `TimeL2` jet and time-derivative representatives for the weighted
self-advection, axial-streak cross term, horizontal-roll cross term, and
projected forcing, together with all spatial product and time-derivative
majorants required by `UpperProducts`.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 1. Explicit Constant for `UpperProducts` -/

/-- Explicit constant depending only on `Lz` for `UpperProducts`, satisfying `1 ≤ upperProductsConst Lz`. -/
def upperProductsConst (Lz : ℝ) : ℝ :=
  let c4 := pipeL4Const Lz
  let cA := pipeAgmonNoWallConst Lz
  let l4 := Lz ^ (1 / 4 : ℝ)
  let l2 := Lz ^ (1 / 2 : ℝ)
  max 1 (4 * (300 + 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) + 3 * l2))

lemma upperProductsConst_ge_one (Lz : ℝ) : 1 ≤ upperProductsConst Lz :=
  le_max_left _ _

lemma upperProductsConst_pos (Lz : ℝ) : 0 < upperProductsConst Lz :=
  lt_of_lt_of_le one_pos (upperProductsConst_ge_one Lz)

/-! ## 2. Elementary `PipeMeasure` Product, Norm, Derivative, and Leibniz Helpers -/

private lemma partial3_germ {f g : Space3 → Space3} {x : Space3}
    (h : f =ᶠ[𝓝 x] g) (k : Fin 3) : partial3 k f x = partial3 k g x :=
  jet_germ h (some (k, none))

private lemma pipe_memLp_of_contOn {Lz : ℝ} (p : ℝ≥0∞) {F : Type} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : ContinuousOn f closedPipe) :
    MemLp f p (pipeMeasure Lz) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hmeas : AEStronglyMeasurable f (pipeMeasure Lz) :=
    (hf.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
  obtain ⟨M, hM⟩ := (compactPipe_isCompact Lz).bddAbove_image
    ((hf.mono fun _ h => h.1).norm)
  refine MemLp.of_bound hmeas (max M 0) ?_
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  exact (hM (mem_image_of_mem _ (pipeFund_subset_compactPipe Lz hx))).trans (le_max_left _ _)

private lemma normLpPipe_congr_ae' {Lz : ℝ} {p : ℝ≥0∞} {F : Type*} [NormedAddCommGroup F]
    {f g : Space3 → F} (h : f =ᵐ[pipeMeasure Lz] g) :
    normLpPipe Lz p f = normLpPipe Lz p g := by
  unfold normLpPipe
  rw [eLpNorm_congr_ae h]

private lemma pipe_ae_le_Linf {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : MemLp f ∞ (pipeMeasure Lz)) :
    ∀ᵐ x ∂pipeMeasure Lz, ‖f x‖ ≤ normLinfPipe Lz f := by
  have htop := hf.eLpNorm_lt_top.ne
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at htop
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := pipeMeasure Lz)] with x hx
  unfold normLinfPipe normLpPipe
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable, ← ENNReal.toReal_ofReal (norm_nonneg (f x))]
  exact ENNReal.toReal_mono htop (by simpa [ofReal_norm] using hx)

private lemma pipe_L2_add_le {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f g : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (fun x => f x + g x) ≤ normL2Pipe Lz f + normL2Pipe Lz g := by
  have h1 := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [Lp.norm_toLp _ hf, Lp.norm_toLp _ hg] at h1
  have hsum : ‖hf.toLp f + hg.toLp g‖ = normL2Pipe Lz (fun x => f x + g x) := by
    rw [Lp.norm_def]
    unfold normL2Pipe normLpPipe
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_add (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
      with x h1' h2' h3'
    rw [h1', Pi.add_apply, h2', h3']
  rwa [hsum] at h1

private lemma pipe_L2_add3_le {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {f g h : Space3 → F} (hf : MemLp f 2 (pipeMeasure Lz)) (hg : MemLp g 2 (pipeMeasure Lz))
    (hh : MemLp h 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (fun x => f x + g x + h x) ≤
      normL2Pipe Lz f + normL2Pipe Lz g + normL2Pipe Lz h := by
  have hfg : MemLp (fun x => f x + g x) 2 (pipeMeasure Lz) := hf.add hg
  exact (pipe_L2_add_le hfg hh).trans (add_le_add (pipe_L2_add_le hf hg) le_rfl)

private lemma pipe_L2_sum_le {Lz : ℝ} {ι : Type*} [Fintype ι] {F : Type} [NormedAddCommGroup F]
    {f : ι → Space3 → F} (hf : ∀ k, MemLp (f k) 2 (pipeMeasure Lz)) :
    normL2Pipe Lz (fun x => ∑ k : ι, f k x) ≤ ∑ k : ι, normL2Pipe Lz (f k) := by
  classical
  have haux : ∀ s : Finset ι,
      normL2Pipe Lz (fun x => ∑ k ∈ s, f k x) ≤ ∑ k ∈ s, normL2Pipe Lz (f k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [normL2Pipe, normLpPipe]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hms : MemLp (fun x => ∑ k ∈ s, f k x) 2 (pipeMeasure Lz) :=
        memLp_finsetSum s fun k _ => hf k
      exact (pipe_L2_add_le (hf a) hms).trans (add_le_add le_rfl ih)
  exact haux Finset.univ

private lemma pipe_L2_mono_ae_mul {Lz : ℝ} {E F : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Space3 → E} {g : Space3 → F} {M : ℝ} (hM : 0 ≤ M)
    (hg : MemLp g 2 (pipeMeasure Lz))
    (hmeas : AEStronglyMeasurable f (pipeMeasure Lz))
    (hle : ∀ᵐ x ∂pipeMeasure Lz, ‖f x‖ ≤ M * ‖g x‖) :
    MemLp f 2 (pipeMeasure Lz) ∧ normL2Pipe Lz f ≤ M * normL2Pipe Lz g := by
  have hMg : MemLp (fun x => M * ‖g x‖) 2 (pipeMeasure Lz) := hg.norm.const_mul M
  have hfm : MemLp f 2 (pipeMeasure Lz) := hMg.mono hmeas (hle.mono fun x hx => by
    rwa [Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _))])
  refine ⟨hfm, ?_⟩
  have h1 : ‖hfm.toLp f‖ ≤ ‖hMg.toLp (fun x => M * ‖g x‖)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hfm.coeFn_toLp, hMg.coeFn_toLp, hle] with x h1' h2' hx
    rw [h1', h2', Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _))]
    exact hx
  rw [Lp.norm_toLp _ hfm, Lp.norm_toLp _ hMg] at h1
  refine h1.trans_eq ?_
  change (eLpNorm (M • fun x => ‖g x‖) 2 (pipeMeasure Lz)).toReal =
    M * (eLpNorm g 2 (pipeMeasure Lz)).toReal
  rw [eLpNorm_const_smul, eLpNorm_norm g hg.aestronglyMeasurable, Real.enorm_eq_ofReal hM,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

private lemma advect_L2_le_Linf_L2 {Lz Ma Mb : ℝ} {a b : Space3 → Space3}
    (hMa : 0 ≤ Ma) (_hMb : 0 ≤ Mb)
    (ha_m : AEStronglyMeasurable a (pipeMeasure Lz))
    (ha : ∀ᵐ x ∂pipeMeasure Lz, ‖a x‖ ≤ Ma)
    (hb : ∀ k : Fin 3, MemLp (partial3 k b) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k b) ≤ Mb) :
    MemLp (advect3R a b) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (advect3R a b) ≤ 3 * Ma * Mb := by
  have hterm (k : Fin 3) :
      MemLp (fun x => a x k • partial3 k b x) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (fun x => a x k • partial3 k b x) ≤ Ma * Mb := by
    have hproj : AEStronglyMeasurable (fun x => a x k) (pipeMeasure Lz) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable ha_m
    have hsm_m : AEStronglyMeasurable (fun x => a x k • partial3 k b x) (pipeMeasure Lz) :=
      hproj.smul (hb k).1.aestronglyMeasurable
    have hres := pipe_L2_mono_ae_mul hMa (hb k).1 hsm_m (by
      filter_upwards [ha] with x hx
      rw [norm_smul, Real.norm_eq_abs]
      have hc : |a x k| ≤ ‖a x‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (a x) k
      exact mul_le_mul_of_nonneg_right (hc.trans hx) (norm_nonneg _))
    exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_left (hb k).2 hMa)⟩
  have hmem : MemLp (advect3R a b) 2 (pipeMeasure Lz) :=
    memLp_finsetSum Finset.univ fun k _ => (hterm k).1
  refine ⟨hmem, (pipe_L2_sum_le fun k => (hterm k).1).trans ?_⟩
  calc ∑ k : Fin 3, normL2Pipe Lz (fun x => a x k • partial3 k b x)
      ≤ ∑ _k : Fin 3, Ma * Mb := Finset.sum_le_sum fun k _ => (hterm k).2
    _ = 3 * Ma * Mb := by simp [mul_assoc]

private lemma advect_L2_le_L2_Linf {Lz Ma Mb : ℝ} {a b : Space3 → Space3}
    (_hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (ha : MemLp a 2 (pipeMeasure Lz)) (ha_bd : normL2Pipe Lz a ≤ Ma)
    (hb_m : ∀ k : Fin 3, AEStronglyMeasurable (partial3 k b) (pipeMeasure Lz))
    (hb : ∀ k : Fin 3, ∀ᵐ x ∂pipeMeasure Lz, ‖partial3 k b x‖ ≤ Mb) :
    MemLp (advect3R a b) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (advect3R a b) ≤ 3 * Ma * Mb := by
  have hterm (k : Fin 3) :
      MemLp (fun x => a x k • partial3 k b x) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (fun x => a x k • partial3 k b x) ≤ Ma * Mb := by
    have hproj : AEStronglyMeasurable (fun x => a x k) (pipeMeasure Lz) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        ha.aestronglyMeasurable
    have hsm_m : AEStronglyMeasurable (fun x => a x k • partial3 k b x) (pipeMeasure Lz) :=
      hproj.smul (hb_m k)
    have hres := pipe_L2_mono_ae_mul hMb ha hsm_m (by
      filter_upwards [hb k] with x hx
      rw [norm_smul, Real.norm_eq_abs, mul_comm Mb]
      have hc : |a x k| ≤ ‖a x‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (a x) k
      exact mul_le_mul hc hx (norm_nonneg _) (norm_nonneg _))
    exact ⟨hres.1, hres.2.trans ((mul_le_mul_of_nonneg_left ha_bd hMb).trans_eq (mul_comm _ _))⟩
  have hmem : MemLp (advect3R a b) 2 (pipeMeasure Lz) :=
    memLp_finsetSum Finset.univ fun k _ => (hterm k).1
  refine ⟨hmem, (pipe_L2_sum_le fun k => (hterm k).1).trans ?_⟩
  calc ∑ k : Fin 3, normL2Pipe Lz (fun x => a x k • partial3 k b x)
      ≤ ∑ _k : Fin 3, Ma * Mb := Finset.sum_le_sum fun k _ => (hterm k).2
    _ = 3 * Ma * Mb := by simp [mul_assoc]

private lemma advect_L2_le_L4_L4 {Lz Ma Mb : ℝ} {a b : Space3 → Space3}
    (hMa : 0 ≤ Ma) (_hMb : 0 ≤ Mb)
    (ha : MemLp a 4 (pipeMeasure Lz)) (ha_bd : normLpPipe Lz 4 a ≤ Ma)
    (hb : ∀ k : Fin 3, MemLp (partial3 k b) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (partial3 k b) ≤ Mb) :
    MemLp (advect3R a b) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (advect3R a b) ≤ 3 * Ma * Mb := by
  have hterm (k : Fin 3) :
      MemLp (fun x => a x k • partial3 k b x) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (fun x => a x k • partial3 k b x) ≤ Ma * Mb := by
    have hproj : AEStronglyMeasurable (fun x => a x k) (pipeMeasure Lz) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        ha.aestronglyMeasurable
    have hsm_m : AEStronglyMeasurable (fun x => a x k • partial3 k b x) (pipeMeasure Lz) :=
      hproj.smul (hb k).1.aestronglyMeasurable
    obtain ⟨hnm_m, hnm_bd⟩ := pipe_L4_norm_mul_le ha (hb k).1
    have hres := pipe_L2_mono_ae_mul zero_le_one hnm_m hsm_m (ae_of_all _ fun x => by
      rw [one_mul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hc : |a x k| ≤ ‖a x‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (a x) k
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    rw [one_mul] at hres
    refine ⟨hres.1, hres.2.trans (hnm_bd.trans ?_)⟩
    exact mul_le_mul ha_bd (hb k).2 ENNReal.toReal_nonneg hMa
  have hmem : MemLp (advect3R a b) 2 (pipeMeasure Lz) :=
    memLp_finsetSum Finset.univ fun k _ => (hterm k).1
  refine ⟨hmem, (pipe_L2_sum_le fun k => (hterm k).1).trans ?_⟩
  calc ∑ k : Fin 3, normL2Pipe Lz (fun x => a x k • partial3 k b x)
      ≤ ∑ _k : Fin 3, Ma * Mb := Finset.sum_le_sum fun k _ => (hterm k).2
    _ = 3 * Ma * Mb := by simp [mul_assoc]

/-! ### Classical closed-pipe derivatives and `L² / H¹ / H² / H³` bounds -/

private def D3p (i : Fin 3) (f : Space3 → Space3) (x : Space3) : Space3 :=
  fderivWithin ℝ f closedPipe x (basis3 i)

private lemma D3p_smooth {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe) (i : Fin 3) :
    ContDiffOn ℝ ∞ (D3p i f) closedPipe :=
  (hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

private lemma D3p_eq (i : Fin 3) {f : Space3 → Space3} {x : Space3} (hx : x ∈ PipeOpen) :
    D3p i f x = partial3 i f x := by
  unfold D3p partial3
  rw [fderivWithin_of_mem_nhds (mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]

private lemma D3p_periodic {Lz : ℝ} {f : Space3 → Space3}
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) (i : Fin 3) :
    ∀ x ∈ PipeOpen, D3p i f (shiftZ Lz x) = D3p i f x := by
  intro x hx
  have hx' : shiftZ Lz x ∈ PipeOpen := hx
  rw [D3p_eq i hx', D3p_eq i hx]
  unfold partial3
  have hev : (fun y => f (y + mkSpace3 0 0 Lz)) =ᶠ[𝓝 x] f := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
    have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    rw [hsh]; exact hp y hy
  have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
  have hfd := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right, hsh] at hfd
  exact congrArg (fun L => L (basis3 i)) hfd

private lemma D3p_weak {Lz : ℝ} (hL : 0 < Lz) {f g : Space3 → Space3}
    (hf : ContDiffOn ℝ ∞ f closedPipe) (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x)
    (he : f =ᵐ[pipeMeasure Lz] g) (i : Fin 3) :
    D3p i f =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i g := by
  have hw := (pipe_classical_partial_le_grad hL hf hp i).1
  have hg : HasWeakDerivPipe Lz i g (partial3 i f) := by
    refine ⟨hw.1.ae_eq he, hw.2.1, fun φ hφ => ?_⟩
    have h : (∫ x in PipeFund Lz, partial3 i φ x • g x) =
        ∫ x in PipeFund Lz, partial3 i φ x • f x :=
      integral_congr_ae (he.mono fun x hx => by dsimp only; rw [hx])
    rw [h]
    exact hw.2.2 φ hφ
  have hs : HasWeakDerivPipe Lz i g (weakDerivPipe Lz i g) := by
    rw [weakDerivPipe, dite_eq_left ⟨_, hg⟩]
    exact (⟨_, hg⟩ : ∃ v, HasWeakDerivPipe Lz i g v).choose_spec
  refine EventuallyEq.trans ?_ (weak_unique hL hg hs)
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using D3p_eq i hx.1

private lemma partial3_ae_D3p (Lz : ℝ) {f : Space3 → Space3} (i : Fin 3) :
    partial3 i f =ᵐ[pipeMeasure Lz] D3p i f := by
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (D3p_eq i hx.1).symm

private lemma partial3_2_ae_D3p (Lz : ℝ) {f : Space3 → Space3} (i j : Fin 3) :
    partial3 i (partial3 j f) =ᵐ[pipeMeasure Lz] D3p i (D3p j f) := by
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  have hev : partial3 j f =ᶠ[𝓝 x] D3p j f := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using (D3p_eq j hy).symm
  rw [D3p_eq i hx.1]
  exact partial3_germ hev i

private lemma partial3_3_ae_D3p (Lz : ℝ) {f : Space3 → Space3} (i j k : Fin 3) :
    partial3 i (partial3 j (partial3 k f)) =ᵐ[pipeMeasure Lz] D3p i (D3p j (D3p k f)) := by
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  have hev1 : ∀ y ∈ PipeOpen, partial3 j (partial3 k f) y = D3p j (D3p k f) y := by
    intro y hy
    have hev0 : partial3 k f =ᶠ[𝓝 y] D3p k f := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz using (D3p_eq k hz).symm
    rw [D3p_eq j hy]
    exact partial3_germ hev0 j
  have hev2 : partial3 j (partial3 k f) =ᶠ[𝓝 x] D3p j (D3p k f) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using hev1 y hy
  rw [D3p_eq i hx.1]
  exact partial3_germ hev2 i

private lemma pipe_partial_L2_le_grad {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) (i : Fin 3) :
    MemLp (partial3 i v) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (partial3 i v) ≤ normGradL2Pipe Lz v := by
  have hm := (pipe_memLp_of_contOn 2 (D3p_smooth hv i).continuousOn).ae_eq (partial3_ae_D3p Lz i).symm
  refine ⟨hm, ?_⟩
  rw [normL2Pipe_congr_ae ((partial3_ae_D3p Lz i).trans (D3p_weak hL hv hp EventuallyEq.rfl i))]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun k => normL2Pipe Lz (weakDerivPipe Lz k v) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private lemma pipe_partial2_L2_le_H2 {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) (i j : Fin 3) :
    MemLp (partial3 i (partial3 j v)) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (partial3 i (partial3 j v)) ≤ normH2Pipe Lz v := by
  have hm := (pipe_memLp_of_contOn 2 (D3p_smooth (D3p_smooth hv j) i).continuousOn).ae_eq
    (partial3_2_ae_D3p Lz i j).symm
  refine ⟨hm, ?_⟩
  have hwk := D3p_weak hL (D3p_smooth hv j) (D3p_periodic hp j)
    (D3p_weak hL hv hp EventuallyEq.rfl j) i
  rw [normL2Pipe_congr_ae ((partial3_2_ae_D3p Lz i j).trans hwk)]
  have hhess : normHessL2Pipe Lz v ≤ normH2Pipe Lz v :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  let a (k l : Fin 3) := normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz l v)) ^ 2
  have hrow : a i j ≤ ∑ l : Fin 3, a i l :=
    Finset.single_le_sum (f := a i) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hsum : (∑ l : Fin 3, a i l) ≤ ∑ k : Fin 3, ∑ l : Fin 3, a k l :=
    Finset.single_le_sum (f := fun k => ∑ l : Fin 3, a k l)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Real.le_sqrt_of_sq_le (hrow.trans hsum)).trans hhess

private lemma pipe_partial3_L2_le_H3 {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x)
    (i j k : Fin 3) :
    MemLp (partial3 i (partial3 j (partial3 k v))) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (partial3 i (partial3 j (partial3 k v))) ≤ normH3Pipe Lz v := by
  have hm := (pipe_memLp_of_contOn 2
    (D3p_smooth (D3p_smooth (D3p_smooth hv k) j) i).continuousOn).ae_eq
    (partial3_3_ae_D3p Lz i j k).symm
  refine ⟨hm, ?_⟩
  have hwk1 := D3p_weak hL hv hp EventuallyEq.rfl k
  have hwk2 := D3p_weak hL (D3p_smooth hv k) (D3p_periodic hp k) hwk1 j
  have hwk3 := D3p_weak hL (D3p_smooth (D3p_smooth hv k) j)
    (D3p_periodic (D3p_periodic hp k) j) hwk2 i
  rw [normL2Pipe_congr_ae ((partial3_3_ae_D3p Lz i j k).trans hwk3)]
  have hd3 : normD3L2Pipe Lz v ≤ normH3Pipe Lz v :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  let a (p q r : Fin 3) :=
    normL2Pipe Lz (weakDerivPipe Lz p (weakDerivPipe Lz q (weakDerivPipe Lz r v))) ^ 2
  have h1 : a i j k ≤ ∑ r : Fin 3, a i j r :=
    Finset.single_le_sum (f := a i j) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 : (∑ r : Fin 3, a i j r) ≤ ∑ q : Fin 3, ∑ r : Fin 3, a i q r :=
    Finset.single_le_sum (f := fun q => ∑ r : Fin 3, a i q r)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : (∑ q : Fin 3, ∑ r : Fin 3, a i q r) ≤
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, a p q r :=
    Finset.single_le_sum (f := fun p => ∑ q : Fin 3, ∑ r : Fin 3, a p q r)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact (Real.le_sqrt_of_sq_le ((h1.trans h2).trans h3)).trans hd3

private lemma normH2Pipe_le_normH3Pipe' (Lz : ℝ) (f : Space3 → Space3) :
    normH2Pipe Lz f ≤ normH3Pipe Lz f := by
  unfold normH3Pipe
  exact (Real.sqrt_sq (show 0 ≤ normH2Pipe Lz f from Real.sqrt_nonneg _)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

/-! ### Leibniz Rules for `advect3R` on `PipeOpen` -/

private lemma partial3_advect {a b : Space3 → Space3}
    (ha : ContDiffOn ℝ ∞ a PipeOpen) (hb : ContDiffOn ℝ ∞ b PipeOpen)
    {x : Space3} (hx : x ∈ PipeOpen) (p : Fin 3) :
    partial3 p (advect3R a b) x =
      advect3R (partial3 p a) b x + advect3R a (partial3 p b) x := by
  have hopen := pipeOpen_isOpen.mem_nhds hx
  have hda : DifferentiableAt ℝ a x := (ha.contDiffAt hopen).differentiableAt (by simp)
  have hdb (k : Fin 3) : DifferentiableAt ℝ (partial3 k b) x :=
    ((partial3_smooth hb k).contDiffAt hopen).differentiableAt (by simp)
  have hterm (k : Fin 3) : HasFDerivAt (fun y => a y k • partial3 k b y)
      (a x k • fderiv ℝ (partial3 k b) x +
        (fderiv ℝ (fun y => a y k) x).smulRight (partial3 k b x)) x := by
    have hdk : DifferentiableAt ℝ (fun y => a y k) x :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).differentiableAt.comp x hda)
    exact hdk.hasFDerivAt.smul (hdb k).hasFDerivAt
  have hsum : HasFDerivAt (advect3R a b)
      (∑ k : Fin 3, (a x k • fderiv ℝ (partial3 k b) x +
        (fderiv ℝ (fun y => a y k) x).smulRight (partial3 k b x))) x :=
    HasFDerivAt.fun_sum fun k _ => hterm k
  have hpart_comm (k : Fin 3) : partial3 p (partial3 k b) x = partial3 k (partial3 p b) x := by
    have hcd : ContDiffAt ℝ (∞ : WithTop ℕ∞) b x := hb.contDiffAt hopen
    have hcd2 : ContDiffAt ℝ (2 : ℕ) b x := hcd.of_le (by simp)
    have hsym := (hcd2.isSymmSndFDerivAt (by simp)).eq (basis3 p) (basis3 k)
    have h1 (r s : Fin 3) : partial3 r (partial3 s b) x =
        fderiv ℝ (fderiv ℝ b) x (basis3 r) (basis3 s) := by
      have hd : DifferentiableAt ℝ (fderiv ℝ b) x :=
        (hcd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).differentiableAt
          (by simp)
      have hclm := (ContinuousLinearMap.apply ℝ Space3 (basis3 s)).hasFDerivAt.comp x hd.hasFDerivAt
      unfold partial3
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 r)) hclm.fderiv
    rw [h1 p k, h1 k p]; exact hsym
  unfold partial3
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  unfold advect3R
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomp : fderiv ℝ (fun y => a y k) x (basis3 p) = partial3 p a x k :=
    component_partial hda p k
  rw [hcomp]
  change a x k • partial3 p (partial3 k b) x + partial3 p a x k • partial3 k b x =
    partial3 p a x k • partial3 k b x + a x k • partial3 k (partial3 p b) x
  rw [hpart_comm k, add_comm]

private lemma partial3_2_advect {a b : Space3 → Space3}
    (ha : ContDiffOn ℝ ∞ a PipeOpen) (hb : ContDiffOn ℝ ∞ b PipeOpen)
    {x : Space3} (hx : x ∈ PipeOpen) (p q : Fin 3) :
    partial3 p (partial3 q (advect3R a b)) x =
      advect3R (partial3 p (partial3 q a)) b x +
      advect3R (partial3 p a) (partial3 q b) x +
      advect3R (partial3 q a) (partial3 p b) x +
      advect3R a (partial3 p (partial3 q b)) x := by
  have hev : partial3 q (advect3R a b) =ᶠ[𝓝 x]
      fun y => advect3R (partial3 q a) b y + advect3R a (partial3 q b) y := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using partial3_advect ha hb hy q
  have hadv_sm {f g : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f PipeOpen)
      (hg : ContDiffOn ℝ ∞ g PipeOpen) : ContDiffOn ℝ ∞ (advect3R f g) PipeOpen :=
    ContDiffOn.sum fun k _ =>
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf).smul
        (partial3_smooth hg k)
  have h1 : partial3 p (partial3 q (advect3R a b)) x =
      partial3 p (advect3R (partial3 q a) b + advect3R a (partial3 q b)) x :=
    partial3_germ hev p
  rw [h1, partial_sum (hadv_sm (partial3_smooth ha q) hb) (hadv_sm ha (partial3_smooth hb q)) hx p]
  change partial3 p (advect3R (partial3 q a) b) x + partial3 p (advect3R a (partial3 q b)) x = _
  rw [partial3_advect (partial3_smooth ha q) hb hx p,
    partial3_advect ha (partial3_smooth hb q) hx p]
  abel

/-! ## 3. Lifted Disk Fields and Linear Isometry Norm Preservation -/

private def liftDisk (φ : Space2 → Space3) (x : Space3) : Space3 :=
  φ (mkSpace2 (x 0) (x 1))

private def liftD (k : Fin 3) (φ : Space2 → Space3) : Space2 → Space3 :=
  match k with
  | ⟨0, _⟩ => diskD 0 φ
  | ⟨1, _⟩ => diskD 1 φ
  | ⟨2, _⟩ => fun _ => 0

private lemma liftD_smooth {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk) (k : Fin 3) :
    ContDiffOn ℝ ∞ (liftD k φ) ClosedDisk := by
  fin_cases k
  · exact diskD_contDiffOn hφ 0
  · exact diskD_contDiffOn hφ 1
  · exact contDiffOn_const

private lemma liftDisk_smooth {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk) :
    ContDiffOn ℝ ∞ (liftDisk φ) closedPipe := by
  let π : Space3 →L[ℝ] Space2 :=
    ({ toFun := fun x => mkSpace2 (x 0) (x 1)
       map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace2]
       map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace2] } : Space3 →ₗ[ℝ] Space2).toContinuousLinearMap
  exact hφ.comp π.contDiff.contDiffOn fun x hx => by
    have hx' : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
    simpa [ClosedDisk, π, mkSpace2] using hx'

private lemma liftDisk_partial {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    {x : Space3} (hx : x ∈ PipeOpen) (k : Fin 3) :
    partial3 k (liftDisk φ) x = liftDisk (liftD k φ) x := by
  let π : Space3 →L[ℝ] Space2 :=
    ({ toFun := fun y => mkSpace2 (y 0) (y 1)
       map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace2]
       map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace2] } : Space3 →ₗ[ℝ] Space2).toContinuousLinearMap
  have hπx : π x ∈ Disk := by
    have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
    simpa [Disk, π, mkSpace2] using hx'
  have hd := ((hφ.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hπx)).differentiableAt (by simp)
  have hcomp := hd.hasFDerivAt.comp x π.hasFDerivAt
  change fderiv ℝ (φ ∘ π) x (basis3 k) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  fin_cases k
  · dsimp only
    have hb : π (basis3 0) = basis2 0 := by ext c; fin_cases c <;> simp [π, mkSpace2, basis3, basis2]
    change fderiv ℝ φ (π x) (π (basis3 0)) = _
    rw [hb]; exact (diskD_eq_partial2 hπx 0).symm
  · dsimp only
    have hb : π (basis3 1) = basis2 1 := by ext c; fin_cases c <;> simp [π, mkSpace2, basis3, basis2]
    change fderiv ℝ φ (π x) (π (basis3 1)) = _
    rw [hb]; exact (diskD_eq_partial2 hπx 1).symm
  · dsimp only
    have hb : π (basis3 2) = 0 := by ext c; fin_cases c <;> simp [π, mkSpace2, basis3]
    change fderiv ℝ φ (π x) (π (basis3 2)) = _
    rw [hb, map_zero]; rfl

private lemma liftDisk_partial2 {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    {x : Space3} (hx : x ∈ PipeOpen) (j k : Fin 3) :
    partial3 j (partial3 k (liftDisk φ)) x = liftDisk (liftD j (liftD k φ)) x := by
  have hev : partial3 k (liftDisk φ) =ᶠ[𝓝 x] liftDisk (liftD k φ) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using liftDisk_partial hφ hy k
  exact (partial3_germ hev j).trans (liftDisk_partial (liftD_smooth hφ k) hx j)

private lemma liftDisk_partial3 {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    {x : Space3} (hx : x ∈ PipeOpen) (i j k : Fin 3) :
    partial3 i (partial3 j (partial3 k (liftDisk φ))) x =
      liftDisk (liftD i (liftD j (liftD k φ))) x := by
  have hev : partial3 j (partial3 k (liftDisk φ)) =ᶠ[𝓝 x] liftDisk (liftD j (liftD k φ)) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using liftDisk_partial2 hφ hy j k
  exact (partial3_germ hev i).trans
    (liftDisk_partial (liftD_smooth (liftD_smooth hφ k) j) hx i)

private lemma disk_L4_le_7_H1 {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {g : Space2 → F} (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    normLpDisk 4 g ≤ 7 * normH1Disk g := by
  have h4 := disk_L4_sq_le_L2_H1 hg
  rw [disk_normLp_pow_eq_integral (p := 4) (by norm_num) hg.continuousOn] at h4
  have hL2 : normL2Disk g ≤ normH1Disk g := normL2Disk_le_normH1Disk g
  have hH1_nn : 0 ≤ normH1Disk g := Real.sqrt_nonneg _
  have hpow : normLpDisk 4 g ^ 4 ≤ (7 * normH1Disk g) ^ 4 := by
    have h1 : normL2Disk g ^ 2 * normH1Disk g ^ 2 ≤ normH1Disk g ^ 4 := by
      have := pow_le_pow_left₀ (show 0 ≤ normL2Disk g from ENNReal.toReal_nonneg) hL2 2
      have hsq := mul_le_mul_of_nonneg_right this (sq_nonneg (normH1Disk g))
      linarith [hsq]
    have h1600 : (1600 : ℝ) * normH1Disk g ^ 4 ≤ 2401 * normH1Disk g ^ 4 := by
      nlinarith [pow_nonneg hH1_nn 4]
    calc normLpDisk 4 g ^ 4
        ≤ 1600 * normL2Disk g ^ 2 * normH1Disk g ^ 2 := h4
      _ = 1600 * (normL2Disk g ^ 2 * normH1Disk g ^ 2) := by ring
      _ ≤ 1600 * normH1Disk g ^ 4 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2401 * normH1Disk g ^ 4 := h1600
      _ = (7 * normH1Disk g) ^ 4 := by ring
  have hnn1 : 0 ≤ normLpDisk 4 g := ENNReal.toReal_nonneg
  have hnn2 : 0 ≤ 7 * normH1Disk g := mul_nonneg (by norm_num) hH1_nn
  have hr := Real.rpow_le_rpow (pow_nonneg hnn1 4) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn1, ← Real.rpow_natCast _ 4,
    ← Real.rpow_mul hnn2] at hr
  norm_num at hr
  exact hr

private lemma liftD_normL2_le_grad {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    (k : Fin 3) : normL2Disk (liftD k φ) ≤ normGradL2Disk φ := by
  fin_cases k
  · rw [show normGradL2Disk φ = Real.sqrt (normGradL2Disk φ ^ 2) from
      (Real.sqrt_sq (Real.sqrt_nonneg _)).symm, normGradL2Disk_sq_eq_diskD hφ, Fin.sum_univ_two]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · rw [show normGradL2Disk φ = Real.sqrt (normGradL2Disk φ ^ 2) from
      (Real.sqrt_sq (Real.sqrt_nonneg _)).symm, normGradL2Disk_sq_eq_diskD hφ, Fin.sum_univ_two]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  · simp [liftD, normL2Disk, normLpDisk]; exact Real.sqrt_nonneg _

private lemma liftD_normH1_le_H2 {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    (k : Fin 3) : normH1Disk (liftD k φ) ≤ normH2Disk φ := by
  fin_cases k
  · apply le_of_sq_le_sq _ (show 0 ≤ normH2Disk φ from Real.sqrt_nonneg _)
    have h1 : normH1Disk (diskD 0 φ) ^ 2 = normL2Disk (diskD 0 φ) ^ 2 + normGradL2Disk (diskD 0 φ) ^ 2 := by
      unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
    have h2 : normH2Disk φ ^ 2 = normH1Disk φ ^ 2 + normHessL2Disk φ ^ 2 := by
      unfold normH2Disk; rw [Real.sq_sqrt (by positivity)]
    have hL2 : normL2Disk (diskD 0 φ) ^ 2 ≤ normH1Disk φ ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg
        ((liftD_normL2_le_grad hφ 0).trans (normGradL2Disk_le_normH1Disk φ)) 2
    have hG : normGradL2Disk (diskD 0 φ) ^ 2 ≤ normHessL2Disk φ ^ 2 := by
      rw [normHessL2Disk_sq_eq_grad_diskD hφ, Fin.sum_univ_two]
      exact le_add_of_nonneg_right (sq_nonneg _)
    change normH1Disk (diskD 0 φ) ^ 2 ≤ normH2Disk φ ^ 2
    linarith
  · apply le_of_sq_le_sq _ (show 0 ≤ normH2Disk φ from Real.sqrt_nonneg _)
    have h1 : normH1Disk (diskD 1 φ) ^ 2 = normL2Disk (diskD 1 φ) ^ 2 + normGradL2Disk (diskD 1 φ) ^ 2 := by
      unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
    have h2 : normH2Disk φ ^ 2 = normH1Disk φ ^ 2 + normHessL2Disk φ ^ 2 := by
      unfold normH2Disk; rw [Real.sq_sqrt (by positivity)]
    have hL2 : normL2Disk (diskD 1 φ) ^ 2 ≤ normH1Disk φ ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg
        ((liftD_normL2_le_grad hφ 1).trans (normGradL2Disk_le_normH1Disk φ)) 2
    have hG : normGradL2Disk (diskD 1 φ) ^ 2 ≤ normHessL2Disk φ ^ 2 := by
      rw [normHessL2Disk_sq_eq_grad_diskD hφ, Fin.sum_univ_two]
      exact le_add_of_nonneg_left (sq_nonneg _)
    change normH1Disk (diskD 1 φ) ^ 2 ≤ normH2Disk φ ^ 2
    linarith
  · have h0 : normH1Disk (fun _ : Space2 => (0 : Space3)) = 0 := by
      unfold normH1Disk normGradL2Disk
      have hz0 : normL2Disk (fun _ : Space2 => (0 : Space3)) = 0 := by
        unfold normL2Disk normLpDisk; simp
      have hzg (i : Fin 2) : normL2Disk (weakDerivDisk i (fun _ : Space2 => (0 : Space3))) = 0 := by
        have hwk : HasWeakDerivDisk i (fun _ : Space2 => (0 : Space3)) (fun _ => 0) :=
          ⟨MemLp.zero, MemLp.zero, fun _ _ => by simp⟩
        have hspec : HasWeakDerivDisk i (fun _ : Space2 => (0 : Space3))
            (weakDerivDisk i (fun _ : Space2 => (0 : Space3))) := by
          rw [weakDerivDisk, dite_eq_left ⟨_, hwk⟩]
          exact (⟨_, hwk⟩ : ∃ v, HasWeakDerivDisk i _ v).choose_spec
        rw [normL2Disk_congr_ae (disk_weak_unique hspec hwk)]
        unfold normL2Disk normLpDisk; simp
      simp [hz0, hzg]
    change normH1Disk (fun _ : Space2 => (0 : Space3)) ≤ normH2Disk φ
    rw [h0]; exact Real.sqrt_nonneg _

private lemma liftD2_normL2_le_H2 {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    (j k : Fin 3) : normL2Disk (liftD j (liftD k φ)) ≤ normH2Disk φ := by
  have h1 := (liftD_normL2_le_grad (liftD_smooth hφ k) j).trans
    (normGradL2Disk_le_normH1Disk (liftD k φ))
  exact h1.trans (liftD_normH1_le_H2 hφ k)

private lemma liftD3_normL2_le_H3 {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    (i j k : Fin 3) : normL2Disk (liftD i (liftD j (liftD k φ))) ≤ normH3Disk φ := by
  have hD3_le : normD3L2Disk φ ≤ normH3Disk φ :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hzero : normL2Disk (fun _ : Space2 => (0 : Space3)) ≤ normH3Disk φ := by
    have : normL2Disk (fun _ : Space2 => (0 : Space3)) = 0 := by unfold normL2Disk normLpDisk; simp
    rw [this]; exact Real.sqrt_nonneg _
  have hD_zero (a : Fin 2) : diskD a (fun _ : Space2 => (0 : Space3)) = fun _ => 0 := by
    funext x
    change fderivWithin ℝ (Function.const Space2 (0 : Space3)) ClosedDisk x (basis2 a) = 0
    rw [fderivWithin_const]; rfl
  have hterm (a b c : Fin 2) : normL2Disk (diskD a (diskD b (diskD c φ))) ≤ normD3L2Disk φ := by
    apply le_of_sq_le_sq _ (show 0 ≤ normD3L2Disk φ from Real.sqrt_nonneg _)
    rw [normD3L2Disk_sq_eq_diskD hφ]
    have h1 : normL2Disk (diskD a (diskD b (diskD c φ))) ^ 2 ≤
        ∑ r : Fin 2, normL2Disk (diskD a (diskD b (diskD r φ))) ^ 2 :=
      Finset.single_le_sum (f := fun r => normL2Disk (diskD a (diskD b (diskD r φ))) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    have h2 : (∑ r : Fin 2, normL2Disk (diskD a (diskD b (diskD r φ))) ^ 2) ≤
        ∑ q : Fin 2, ∑ r : Fin 2, normL2Disk (diskD a (diskD q (diskD r φ))) ^ 2 :=
      Finset.single_le_sum
        (f := fun q => ∑ r : Fin 2, normL2Disk (diskD a (diskD q (diskD r φ))) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h3 : (∑ q : Fin 2, ∑ r : Fin 2, normL2Disk (diskD a (diskD q (diskD r φ))) ^ 2) ≤
        ∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2, normL2Disk (diskD p (diskD q (diskD r φ))) ^ 2 :=
      Finset.single_le_sum
        (f := fun p => ∑ q : Fin 2, ∑ r : Fin 2, normL2Disk (diskD p (diskD q (diskD r φ))) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)
    exact (h1.trans h2).trans h3
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [liftD, hD_zero]
  all_goals
    first | exact hzero | exact (hterm _ _ _).trans hD3_le

/-- Pipe `L² / L⁴ / L∞` bounds for `liftDisk φ` and its partial derivatives through order 3. -/
private lemma liftDisk_pipe_bounds {Lz : ℝ} (hL : 0 < Lz) {φ : Space2 → Space3}
    (hφ : ContDiffOn ℝ ∞ φ ClosedDisk) :
    (∀ᵐ x ∂pipeMeasure Lz, ‖liftDisk φ x‖ ≤ 100 * normH2Disk φ) ∧
    (MemLp (liftDisk φ) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (liftDisk φ) ≤ Lz ^ (1 / 2 : ℝ) * normL2Disk φ) ∧
    (MemLp (liftDisk φ) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (liftDisk φ) ≤ 7 * Lz ^ (1 / 4 : ℝ) * normH1Disk φ) ∧
    (∀ k : Fin 3, MemLp (partial3 k (liftDisk φ)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k (liftDisk φ)) ≤ Lz ^ (1 / 2 : ℝ) * normGradL2Disk φ) ∧
    (∀ k : Fin 3, MemLp (partial3 k (liftDisk φ)) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (partial3 k (liftDisk φ)) ≤ 7 * Lz ^ (1 / 4 : ℝ) * normH2Disk φ) ∧
    (∀ j k : Fin 3, MemLp (partial3 j (partial3 k (liftDisk φ))) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 j (partial3 k (liftDisk φ))) ≤ Lz ^ (1 / 2 : ℝ) * normH2Disk φ) ∧
    (∀ i j k : Fin 3, MemLp (partial3 i (partial3 j (partial3 k (liftDisk φ)))) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 i (partial3 j (partial3 k (liftDisk φ)))) ≤
        Lz ^ (1 / 2 : ℝ) * normH3Disk φ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    exact high_disk_sup hφ hx.1
  · obtain ⟨hm, he⟩ := disk_lift_L2_eq hL hφ.continuousOn
    exact ⟨hm, he.le⟩
  · obtain ⟨hm, hle⟩ := disk_lift_L4_le hL hφ.continuousOn
    refine ⟨hm, hle.trans ?_⟩
    calc Lz ^ (1 / 4 : ℝ) * normLpDisk 4 φ
        ≤ Lz ^ (1 / 4 : ℝ) * (7 * normH1Disk φ) :=
          mul_le_mul_of_nonneg_left (disk_L4_le_7_H1 hφ) (Real.rpow_nonneg hL.le _)
      _ = 7 * Lz ^ (1 / 4 : ℝ) * normH1Disk φ := by ring
  · intro k
    have hae : partial3 k (liftDisk φ) =ᵐ[pipeMeasure Lz] liftDisk (liftD k φ) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
        liftDisk_partial hφ hx.1 k
    obtain ⟨hm, he⟩ := disk_lift_L2_eq hL (liftD_smooth hφ k).continuousOn
    refine ⟨hm.ae_eq hae.symm, ?_⟩
    rw [normL2Pipe_congr_ae hae]
    change normL2Pipe Lz (fun x => liftD k φ (mkSpace2 (x 0) (x 1))) ≤ _
    rw [he]
    exact mul_le_mul_of_nonneg_left (liftD_normL2_le_grad hφ k) (Real.rpow_nonneg hL.le _)
  · intro k
    have hae : partial3 k (liftDisk φ) =ᵐ[pipeMeasure Lz] liftDisk (liftD k φ) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
        liftDisk_partial hφ hx.1 k
    obtain ⟨hm, hle⟩ := disk_lift_L4_le hL (liftD_smooth hφ k).continuousOn
    refine ⟨hm.ae_eq hae.symm, ?_⟩
    rw [normLpPipe_congr_ae' hae]
    refine hle.trans ?_
    calc Lz ^ (1 / 4 : ℝ) * normLpDisk 4 (liftD k φ)
        ≤ Lz ^ (1 / 4 : ℝ) * (7 * normH1Disk (liftD k φ)) :=
          mul_le_mul_of_nonneg_left (disk_L4_le_7_H1 (liftD_smooth hφ k)) (Real.rpow_nonneg hL.le _)
      _ ≤ Lz ^ (1 / 4 : ℝ) * (7 * normH2Disk φ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (liftD_normH1_le_H2 hφ k) (by norm_num))
            (Real.rpow_nonneg hL.le _)
      _ = 7 * Lz ^ (1 / 4 : ℝ) * normH2Disk φ := by ring
  · intro j k
    have hae : partial3 j (partial3 k (liftDisk φ)) =ᵐ[pipeMeasure Lz]
        liftDisk (liftD j (liftD k φ)) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
        liftDisk_partial2 hφ hx.1 j k
    obtain ⟨hm, he⟩ := disk_lift_L2_eq hL (liftD_smooth (liftD_smooth hφ k) j).continuousOn
    refine ⟨hm.ae_eq hae.symm, ?_⟩
    rw [normL2Pipe_congr_ae hae]
    change normL2Pipe Lz (fun x => liftD j (liftD k φ) (mkSpace2 (x 0) (x 1))) ≤ _
    rw [he]
    exact mul_le_mul_of_nonneg_left (liftD2_normL2_le_H2 hφ j k) (Real.rpow_nonneg hL.le _)
  · intro i j k
    have hae : partial3 i (partial3 j (partial3 k (liftDisk φ))) =ᵐ[pipeMeasure Lz]
        liftDisk (liftD i (liftD j (liftD k φ))) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
        liftDisk_partial3 hφ hx.1 i j k
    obtain ⟨hm, he⟩ := disk_lift_L2_eq hL
      (liftD_smooth (liftD_smooth (liftD_smooth hφ k) j) i).continuousOn
    refine ⟨hm.ae_eq hae.symm, ?_⟩
    rw [normL2Pipe_congr_ae hae]
    change normL2Pipe Lz (fun x => liftD i (liftD j (liftD k φ)) (mkSpace2 (x 0) (x 1))) ≤ _
    rw [he]
    exact mul_le_mul_of_nonneg_left (liftD3_normL2_le_H3 hφ i j k) (Real.rpow_nonneg hL.le _)

/-! ### Linear Isometries `Space2 →ₗᵢ[ℝ] Space3` and `ℝ →ₗᵢ[ℝ] Space3` -/

private def embedHorizIso : Space2 →ₗᵢ[ℝ] Space3 where
  toLinearMap :=
    { toFun := fun y => mkSpace3 (y 0) (y 1) 0
      map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace3]
      map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace3] }
  norm_map' := fun y => by
    apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
    all_goals
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [mkSpace3]

private def embedAxialIso : ℝ →ₗᵢ[ℝ] Space3 where
  toLinearMap :=
    { toFun := fun r => mkSpace3 0 0 r
      map_add' := fun a b => by ext c; fin_cases c <;> simp [mkSpace3]
      map_smul' := fun r a => by ext c; fin_cases c <;> simp [mkSpace3] }
  norm_map' := fun r => by
    apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
    all_goals
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [mkSpace3]

private lemma isometry_disk_norms {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    (E : F →ₗᵢ[ℝ] Space3) {g : Space2 → F} (hg : ContDiffOn ℝ ∞ g ClosedDisk) :
    let φ : Space2 → Space3 := fun y => E (g y)
    ContDiffOn ℝ ∞ φ ClosedDisk ∧
    normL2Disk φ = normL2Disk g ∧
    normGradL2Disk φ = normGradL2Disk g ∧
    normH1Disk φ = normH1Disk g ∧
    normH2Disk φ = normH2Disk g ∧
    normH3Disk φ = normH3Disk g := by
  intro φ
  have hφ : ContDiffOn ℝ ∞ φ ClosedDisk := E.toContinuousLinearMap.contDiff.comp_contDiffOn hg
  have hL2 {h : Space2 → F} (hh : ContinuousOn h ClosedDisk) :
      normL2Disk (fun y => E (h y)) = normL2Disk h := by
    have hEh : ContinuousOn (fun y => E (h y)) ClosedDisk :=
      E.toContinuousLinearMap.continuous.comp_continuousOn hh
    have hsq : normL2Disk (fun y => E (h y)) ^ 2 = normL2Disk h ^ 2 := by
      rw [normL2Disk_sq_eq_integral (disk_memLp_two hEh),
        normL2Disk_sq_eq_integral (disk_memLp_two hh)]
      refine setIntegral_congr_fun disk_isOpen.measurableSet fun y _ => ?_
      rw [E.norm_map]
    exact (sq_eq_sq₀ (show 0 ≤ normL2Disk (fun y => E (h y)) from ENNReal.toReal_nonneg)
      (show 0 ≤ normL2Disk h from ENNReal.toReal_nonneg)).mp hsq
  have hd1 (i : Fin 2) {h : Space2 → F} (hh : ContDiffOn ℝ ∞ h ClosedDisk) {y : Space2}
      (hy : y ∈ Disk) : diskD i (fun z => E (h z)) y = E (diskD i h y) := by
    have hd := ((hh.mono disk_sub_closed).contDiffAt (disk_isOpen.mem_nhds hy)).differentiableAt (by simp)
    rw [diskD_eq_partial2 hy, diskD_eq_partial2 hy]
    unfold partial2
    have hcomp := E.toContinuousLinearMap.hasFDerivAt.comp y hd.hasFDerivAt
    exact congrArg (fun L : Space2 →L[ℝ] Space3 => L (basis2 i)) hcomp.fderiv
  have hd1_ae (i : Fin 2) {h : Space2 → F} (hh : ContDiffOn ℝ ∞ h ClosedDisk) :
      diskD i (fun z => E (h z)) =ᵐ[diskMeasure] fun y => E (diskD i h y) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy using hd1 i hh hy
  have hd2_ae (i j : Fin 2) {h : Space2 → F} (hh : ContDiffOn ℝ ∞ h ClosedDisk) :
      diskD i (diskD j (fun z => E (h z))) =ᵐ[diskMeasure] fun y => E (diskD i (diskD j h) y) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    rw [diskD_congr_disk (fun z hz => hd1 j hh hz) hy i]
    exact hd1 i (diskD_contDiffOn hh j) hy
  have hd3_ae (i j k : Fin 2) :
      diskD i (diskD j (diskD k φ)) =ᵐ[diskMeasure]
        fun y => E (diskD i (diskD j (diskD k g)) y) := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    have hjk : ∀ z ∈ Disk, diskD j (diskD k φ) z = E (diskD j (diskD k g) z) := fun z hz => by
      rw [diskD_congr_disk (fun w hw => hd1 k hg hw) hz j]
      exact hd1 j (diskD_contDiffOn hg k) hz
    rw [diskD_congr_disk hjk hy i]
    exact hd1 i (diskD_contDiffOn (diskD_contDiffOn hg k) j) hy
  have hGrad : normGradL2Disk φ = normGradL2Disk g := by
    have hsq : normGradL2Disk φ ^ 2 = normGradL2Disk g ^ 2 := by
      rw [normGradL2Disk_sq_eq_diskD hφ, normGradL2Disk_sq_eq_diskD hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [normL2Disk_congr_ae (hd1_ae i hg), hL2 (diskD_contDiffOn hg i).continuousOn]
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hH1 : normH1Disk φ = normH1Disk g := by
    unfold normH1Disk; rw [hL2 hg.continuousOn, hGrad]
  have hHess : normHessL2Disk φ = normHessL2Disk g := by
    have hsq : normHessL2Disk φ ^ 2 = normHessL2Disk g ^ 2 := by
      rw [normHessL2Disk_sq_eq_diskD hφ, normHessL2Disk_sq_eq_diskD hg]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [normL2Disk_congr_ae (hd2_ae i j hg),
        hL2 (diskD_contDiffOn (diskD_contDiffOn hg j) i).continuousOn]
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hH2 : normH2Disk φ = normH2Disk g := by
    unfold normH2Disk; rw [hH1, hHess]
  have hD3 : normD3L2Disk φ = normD3L2Disk g := by
    have hsq : normD3L2Disk φ ^ 2 = normD3L2Disk g ^ 2 := by
      rw [normD3L2Disk_sq_eq_diskD hφ, normD3L2Disk_sq_eq_diskD hg]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [normL2Disk_congr_ae (hd3_ae i j k),
        hL2 (diskD_contDiffOn (diskD_contDiffOn (diskD_contDiffOn hg k) j) i).continuousOn]
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hH3 : normH3Disk φ = normH3Disk g := by
    unfold normH3Disk; rw [hH2, hD3]
  exact ⟨hφ, hL2 hg.continuousOn, hGrad, hH1, hH2, hH3⟩

/-! ## 4. Spatial Jet Bounds for `weightedSelf` and `meanCross` -/

/-- Spatial jet bounds for `e^{-μ t} (v · ∇v)` at a single slice `t > 0`. -/
private lemma weightedSelf_slice_bounds {Lz μ t A B L g_v j_v : ℝ} (hL : 0 < Lz)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hL_nn : 0 ≤ L) (hg_nn : 0 ≤ g_v) (hj_nn : 0 ≤ j_v)
    {v : Space3 → Space3} (hv : ContDiffOn ℝ ∞ v closedPipe)
    (hvp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x)
    (hA : normLinfPipe Lz v ≤ A)
    (hLbd : normGradL2Pipe Lz v ≤ L)
    (hB : normGradL2Pipe Lz v ^ (1 / 4 : ℝ) * normH2Pipe Lz v ^ (3 / 4 : ℝ) ≤ B)
    (hg : normH3Pipe Lz v ≤ g_v)
    (hj : normH2Pipe Lz v ^ (1 / 4 : ℝ) * normH3Pipe Lz v ^ (3 / 4 : ℝ) ≤ j_v) :
    let f := fun x => Real.exp (-(μ * t)) • advect3R v v x
    normL2Pipe Lz (jetField f none) ≤ 3 * A * L ∧
    ∀ k : JetIndex,
      normL2Pipe Lz (jetField f k) ≤ (3 + 9 * pipeL4Const Lz ^ 2) * (A * g_v + B * j_v) := by
  intro f
  set c4 := pipeL4Const Lz
  have hc4_nn : 0 ≤ c4 := (pipeL4Const_pos hL).le
  have hexp_le : Real.exp (-(μ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-(μ * t)) := Real.exp_pos _
  have hjet_smul (k : JetIndex) :
      normL2Pipe Lz (jetField f k) ≤ normL2Pipe Lz (jetField (advect3R v v) k) := by
    have hae : jetField f k =ᵐ[pipeMeasure Lz]
        fun x => Real.exp (-(μ * t)) • jetField (advect3R v v) k x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hsm (h : Space3 → Space3) (i : Fin 3) :
          partial3 i (fun y => Real.exp (-(μ * t)) • h y) x =
            Real.exp (-(μ * t)) • partial3 i h x := by
        unfold partial3
        change fderiv ℝ (Real.exp (-(μ * t)) • h) x (basis3 i) = _
        rw [fderiv_const_smul_field]
        rfl
      rcases k with _ | ⟨p, _ | q⟩
      · rfl
      · exact hsm (advect3R v v) p
      · have hev : partial3 q f =ᶠ[𝓝 x] fun y => Real.exp (-(μ * t)) • partial3 q (advect3R v v) y := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy
          unfold partial3 f
          change fderiv ℝ (Real.exp (-(μ * t)) • advect3R v v) y (basis3 q) = _
          rw [fderiv_const_smul_field]; rfl
        exact (partial3_germ hev p).trans (hsm (partial3 q (advect3R v v)) p)
    rw [normL2Pipe_congr_ae hae, normL2Pipe_smul, abs_of_pos hexp_pos]
    exact (mul_le_mul_of_nonneg_right hexp_le ENNReal.toReal_nonneg).trans_eq (one_mul _)
  have hv_inf_m := (pipe_Linf_le_H1_H2 hL hv hvp).1
  have hv_ae : ∀ᵐ x ∂pipeMeasure Lz, ‖v x‖ ≤ A :=
    (pipe_ae_le_Linf hv_inf_m).mono fun x hx => hx.trans hA
  have hv_m : AEStronglyMeasurable v (pipeMeasure Lz) := hv_inf_m.aestronglyMeasurable
  have hG_le_g : normGradL2Pipe Lz v ≤ g_v :=
    ((normGradL2Pipe_le_normH1Pipe v).trans (normH1Pipe_le_normH2Pipe v)).trans
      ((normH2Pipe_le_normH3Pipe' Lz v).trans hg)
  have hH2_le_g : normH2Pipe Lz v ≤ g_v := (normH2Pipe_le_normH3Pipe' Lz v).trans hg
  have hd1_L2 (k : Fin 3) : MemLp (partial3 k v) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k v) ≤ g_v :=
    let h := pipe_partial_L2_le_grad hL hv hvp k
    ⟨h.1, h.2.trans hG_le_g⟩
  have hd1_L2_L (k : Fin 3) : MemLp (partial3 k v) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k v) ≤ L :=
    let h := pipe_partial_L2_le_grad hL hv hvp k
    ⟨h.1, h.2.trans hLbd⟩
  have hd2_L2 (p k : Fin 3) : MemLp (partial3 k (partial3 p v)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k (partial3 p v)) ≤ g_v :=
    let h := pipe_partial2_L2_le_H2 hL hv hvp k p
    ⟨h.1, h.2.trans hH2_le_g⟩
  have hd3_L2 (p q k : Fin 3) :
      MemLp (partial3 k (partial3 p (partial3 q v))) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k (partial3 p (partial3 q v))) ≤ g_v :=
    let h := pipe_partial3_L2_le_H3 hL hv hvp k p q
    ⟨h.1, h.2.trans hg⟩
  have hd1_L4_B (k : Fin 3) : MemLp (partial3 k v) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (partial3 k v) ≤ c4 * B := by
    obtain ⟨hm, hbd⟩ := pipe_partial_L4_le hL hv hvp k
    refine ⟨hm, hbd.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hB hc4_nn
  have hd1_L4_j (k : Fin 3) : MemLp (partial3 k v) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (partial3 k v) ≤ c4 * j_v := by
    obtain ⟨hm, hbd⟩ := pipe_partial_L4_le hL hv hvp k
    refine ⟨hm, hbd.trans ?_⟩
    rw [mul_assoc]
    have hGJ : normGradL2Pipe Lz v ^ (1 / 4 : ℝ) * normH2Pipe Lz v ^ (3 / 4 : ℝ) ≤
        normH2Pipe Lz v ^ (1 / 4 : ℝ) * normH3Pipe Lz v ^ (3 / 4 : ℝ) :=
      mul_le_mul
        (Real.rpow_le_rpow (Real.sqrt_nonneg _)
          ((normGradL2Pipe_le_normH1Pipe v).trans (normH1Pipe_le_normH2Pipe v)) (by norm_num))
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) (normH2Pipe_le_normH3Pipe' Lz v) (by norm_num))
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    exact mul_le_mul_of_nonneg_left (hGJ.trans hj) hc4_nn
  have hd2_L4_j (p k : Fin 3) : MemLp (partial3 k (partial3 p v)) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (partial3 k (partial3 p v)) ≤ c4 * j_v := by
    obtain ⟨hm, hbd⟩ := pipe_partial2_L4_le hL hv hvp k p
    refine ⟨hm, hbd.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hj hc4_nn
  have hv_open : ContDiffOn ℝ ∞ v PipeOpen := hv.mono open_sub_closed
  have hnone_L : normL2Pipe Lz (jetField f none) ≤ 3 * A * L :=
    (hjet_smul none).trans (advect_L2_le_Linf_L2 hA_nn hL_nn hv_m hv_ae hd1_L2_L).2
  refine ⟨hnone_L, fun k => (hjet_smul k).trans ?_⟩
  rcases k with _ | ⟨p, _ | q⟩
  · -- Order 0 (`g_v`)
    change normL2Pipe Lz (advect3R v v) ≤ (3 + 9 * c4 ^ 2) * (A * g_v + B * j_v)
    have h0 := (advect_L2_le_Linf_L2 hA_nn hg_nn hv_m hv_ae hd1_L2).2
    calc normL2Pipe Lz (advect3R v v)
        ≤ 3 * A * g_v := h0
      _ ≤ (3 + 9 * c4 ^ 2) * (A * g_v + B * j_v) := by
          have h1 : 0 ≤ 9 * c4 ^ 2 * (A * g_v) := by positivity
          have h2 : 0 ≤ (3 + 9 * c4 ^ 2) * (B * j_v) := by positivity
          linarith only [h1, h2]
  · -- Order 1
    have hae : partial3 p (advect3R v v) =ᵐ[pipeMeasure Lz]
        fun x => advect3R (partial3 p v) v x + advect3R v (partial3 p v) x := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
        partial3_advect hv_open hv_open hx.1 p
    have ht1 := advect_L2_le_L4_L4 (mul_nonneg hc4_nn hB_nn) (mul_nonneg hc4_nn hj_nn)
      (hd1_L4_B p).1 (hd1_L4_B p).2 hd1_L4_j
    have ht2 := advect_L2_le_Linf_L2 hA_nn hg_nn hv_m hv_ae (hd2_L2 p)
    change normL2Pipe Lz (partial3 p (advect3R v v)) ≤ (3 + 9 * c4 ^ 2) * (A * g_v + B * j_v)
    rw [normL2Pipe_congr_ae hae]
    calc normL2Pipe Lz (fun x => advect3R (partial3 p v) v x + advect3R v (partial3 p v) x)
        ≤ 3 * (c4 * B) * (c4 * j_v) + 3 * A * g_v :=
          (pipe_L2_add_le ht1.1 ht2.1).trans (add_le_add ht1.2 ht2.2)
      _ = 3 * (A * g_v) + 3 * c4 ^ 2 * (B * j_v) := by ring
      _ ≤ (3 + 9 * c4 ^ 2) * (A * g_v + B * j_v) := by
          have h1 : 0 ≤ 9 * c4 ^ 2 * (A * g_v) := by positivity
          have h2 : 0 ≤ (3 + 6 * c4 ^ 2) * (B * j_v) := by positivity
          linarith only [h1, h2]
  · -- Order 2
    have hae : partial3 p (partial3 q (advect3R v v)) =ᵐ[pipeMeasure Lz]
        fun x => (advect3R (partial3 p (partial3 q v)) v x +
          advect3R (partial3 p v) (partial3 q v) x) +
          (advect3R (partial3 q v) (partial3 p v) x +
          advect3R v (partial3 p (partial3 q v)) x) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      rw [partial3_2_advect hv_open hv_open hx.1 p q]; abel
    have ht1 := advect_L2_le_L4_L4 (mul_nonneg hc4_nn hj_nn) (mul_nonneg hc4_nn hB_nn)
      (hd2_L4_j q p).1 (hd2_L4_j q p).2 hd1_L4_B
    have ht2 := advect_L2_le_L4_L4 (mul_nonneg hc4_nn hB_nn) (mul_nonneg hc4_nn hj_nn)
      (hd1_L4_B p).1 (hd1_L4_B p).2 (hd2_L4_j q)
    have ht3 := advect_L2_le_L4_L4 (mul_nonneg hc4_nn hB_nn) (mul_nonneg hc4_nn hj_nn)
      (hd1_L4_B q).1 (hd1_L4_B q).2 (hd2_L4_j p)
    have ht4 := advect_L2_le_Linf_L2 hA_nn hg_nn hv_m hv_ae (hd3_L2 p q)
    change normL2Pipe Lz (partial3 p (partial3 q (advect3R v v))) ≤
      (3 + 9 * c4 ^ 2) * (A * g_v + B * j_v)
    rw [normL2Pipe_congr_ae hae]
    calc normL2Pipe Lz (fun x =>
            (advect3R (partial3 p (partial3 q v)) v x + advect3R (partial3 p v) (partial3 q v) x) +
            (advect3R (partial3 q v) (partial3 p v) x + advect3R v (partial3 p (partial3 q v)) x))
        ≤ (3 * (c4 * j_v) * (c4 * B) + 3 * (c4 * B) * (c4 * j_v)) +
          (3 * (c4 * B) * (c4 * j_v) + 3 * A * g_v) :=
          (pipe_L2_add_le (ht1.1.add ht2.1) (ht3.1.add ht4.1)).trans
            (add_le_add ((pipe_L2_add_le ht1.1 ht2.1).trans (add_le_add ht1.2 ht2.2))
              ((pipe_L2_add_le ht3.1 ht4.1).trans (add_le_add ht3.2 ht4.2)))
      _ = 3 * (A * g_v) + 9 * c4 ^ 2 * (B * j_v) := by ring
      _ ≤ (3 + 9 * c4 ^ 2) * (A * g_v + B * j_v) := by
          have h1 : 0 ≤ 9 * c4 ^ 2 * (A * g_v) := by positivity
          have h2 : 0 ≤ 3 * (B * j_v) := by positivity
          linarith only [h1, h2]

/-- Unified spatial jet bounds for `meanCross` with any lifted smooth disk field `a = liftDisk φ`. -/
private lemma meanCross_slice_bounds {Lz A L g_v j_v w_v M2 M3 : ℝ} (hL : 0 < Lz)
    (hA_nn : 0 ≤ A) (hL_nn : 0 ≤ L) (hg_nn : 0 ≤ g_v) (hj_nn : 0 ≤ j_v) (hw_nn : 0 ≤ w_v)
    (hM2_nn : 0 ≤ M2) (hM3_nn : 0 ≤ M3)
    {v : Space3 → Space3} (hv : ContDiffOn ℝ ∞ v closedPipe)
    (hvp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x)
    (hA : normLinfPipe Lz v ≤ A)
    (hLbd : normH1Pipe Lz v ≤ L)
    (hg : normH3Pipe Lz v ≤ g_v)
    (hj : normH2Pipe Lz v ^ (1 / 4 : ℝ) * normH3Pipe Lz v ^ (3 / 4 : ℝ) ≤ j_v)
    (hw : normH2Pipe Lz v ^ (1 / 2 : ℝ) * normH3Pipe Lz v ^ (1 / 2 : ℝ) ≤ w_v)
    {φ : Space2 → Space3} (hφ : ContDiffOn ℝ ∞ φ ClosedDisk)
    (hM2 : normH2Disk φ ≤ M2) (hM3 : normH3Disk φ ≤ M3) :
    let a := liftDisk φ
    let f := fun x => advect3R a v x + advect3R v a x
    let c4 := pipeL4Const Lz
    let cA := pipeAgmonNoWallConst Lz
    let l4 := Lz ^ (1 / 4 : ℝ)
    let l2 := Lz ^ (1 / 2 : ℝ)
    normL2Pipe Lz (jetField f none) ≤ (300 + 21 * c4 * l4) * M2 * L ∧
    ∀ k : JetIndex,
      normL2Pipe Lz (jetField f k) ≤
        (300 + 63 * c4 * l4 + 9 * cA * l2 + 3 * l2) * (M2 * (g_v + j_v + w_v) + A * M3) := by
  intro a f c4 cA l4 l2
  have hc4_nn : 0 ≤ c4 := (pipeL4Const_pos hL).le
  have hcA_nn : 0 ≤ cA := (pipeAgmonNoWallConst_pos hL).le
  have hl4_nn : 0 ≤ l4 := Real.rpow_nonneg hL.le _
  have hl2_nn : 0 ≤ l2 := Real.rpow_nonneg hL.le _
  obtain ⟨ha_inf, _, _, _, ha_d1_L4, ha_d2_L2, ha_d3_L2⟩ := liftDisk_pipe_bounds hL hφ
  have ha_m : AEStronglyMeasurable a (pipeMeasure Lz) :=
    (pipe_memLp_of_contOn 2 (liftDisk_smooth hφ).continuousOn).aestronglyMeasurable
  have ha_inf' : ∀ᵐ x ∂pipeMeasure Lz, ‖a x‖ ≤ 100 * M2 :=
    ha_inf.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_left hM2 (by norm_num))
  have ha_d1_L4' (k : Fin 3) : MemLp (partial3 k a) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (partial3 k a) ≤ 7 * l4 * M2 :=
    ⟨(ha_d1_L4 k).1, (ha_d1_L4 k).2.trans (mul_le_mul_of_nonneg_left hM2 (by positivity))⟩
  have ha_d2_L2' (p k : Fin 3) : MemLp (partial3 k (partial3 p a)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k (partial3 p a)) ≤ l2 * M2 :=
    ⟨(ha_d2_L2 k p).1, (ha_d2_L2 k p).2.trans (mul_le_mul_of_nonneg_left hM2 hl2_nn)⟩
  have ha_d3_L2' (p q k : Fin 3) :
      MemLp (partial3 k (partial3 p (partial3 q a))) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k (partial3 p (partial3 q a))) ≤ l2 * M3 :=
    ⟨(ha_d3_L2 k p q).1, (ha_d3_L2 k p q).2.trans (mul_le_mul_of_nonneg_left hM3 hl2_nn)⟩
  have hv_inf_m := (pipe_Linf_le_H1_H2 hL hv hvp).1
  have hv_m : AEStronglyMeasurable v (pipeMeasure Lz) := hv_inf_m.aestronglyMeasurable
  have hv_ae_A : ∀ᵐ x ∂pipeMeasure Lz, ‖v x‖ ≤ A :=
    (pipe_ae_le_Linf hv_inf_m).mono fun x hx => hx.trans hA
  have hv_ae_g : ∀ᵐ x ∂pipeMeasure Lz, ‖v x‖ ≤ cA * g_v := by
    have hinf_g : normLinfPipe Lz v ≤ cA * g_v := by
      refine (pipe_Linf_le_H1_H2 hL hv hvp).2.trans ?_
      rw [mul_assoc]
      have h12 : normH1Pipe Lz v ^ (1 / 2 : ℝ) * normH2Pipe Lz v ^ (1 / 2 : ℝ) ≤ g_v := by
        have h1 : normH1Pipe Lz v ≤ g_v :=
          ((normH1Pipe_le_normH2Pipe v).trans (normH2Pipe_le_normH3Pipe' Lz v)).trans hg
        have h2 : normH2Pipe Lz v ≤ g_v := (normH2Pipe_le_normH3Pipe' Lz v).trans hg
        calc normH1Pipe Lz v ^ (1 / 2 : ℝ) * normH2Pipe Lz v ^ (1 / 2 : ℝ)
            ≤ g_v ^ (1 / 2 : ℝ) * g_v ^ (1 / 2 : ℝ) :=
              mul_le_mul (Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 (by norm_num))
                (Real.rpow_le_rpow (Real.sqrt_nonneg _) h2 (by norm_num))
                (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hg_nn _)
          _ = g_v := by
              rw [← Real.rpow_add_of_nonneg hg_nn (by norm_num) (by norm_num)]
              norm_num
      exact mul_le_mul_of_nonneg_left h12 hcA_nn
    exact (pipe_ae_le_Linf hv_inf_m).mono fun x hx => hx.trans hinf_g
  have hv_L4_L : MemLp v 4 (pipeMeasure Lz) ∧ normLpPipe Lz 4 v ≤ c4 * L := by
    obtain ⟨hm, hbd⟩ := pipe_L4_le_L2_H1 hL hv hvp
    refine ⟨hm, hbd.trans ?_⟩
    rw [mul_assoc]
    have h1 : normL2Pipe Lz v ^ (1 / 4 : ℝ) * normH1Pipe Lz v ^ (3 / 4 : ℝ) ≤ L := by
      have h0 : normL2Pipe Lz v ≤ L := (normL2Pipe_le_normH1Pipe v).trans hLbd
      calc normL2Pipe Lz v ^ (1 / 4 : ℝ) * normH1Pipe Lz v ^ (3 / 4 : ℝ)
          ≤ L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg h0 (by norm_num))
              (Real.rpow_le_rpow (Real.sqrt_nonneg _) hLbd (by norm_num))
              (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hL_nn _)
        _ = L := by
            rw [← Real.rpow_add_of_nonneg hL_nn (by norm_num) (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_left h1 hc4_nn
  have hv_L4_g : MemLp v 4 (pipeMeasure Lz) ∧ normLpPipe Lz 4 v ≤ c4 * g_v := by
    obtain ⟨hm, hbd⟩ := pipe_L4_le_L2_H1 hL hv hvp
    refine ⟨hm, hbd.trans ?_⟩
    rw [mul_assoc]
    have hH1_g : normH1Pipe Lz v ≤ g_v :=
      ((normH1Pipe_le_normH2Pipe v).trans (normH2Pipe_le_normH3Pipe' Lz v)).trans hg
    have h0 : normL2Pipe Lz v ≤ g_v := (normL2Pipe_le_normH1Pipe v).trans hH1_g
    have h1 : normL2Pipe Lz v ^ (1 / 4 : ℝ) * normH1Pipe Lz v ^ (3 / 4 : ℝ) ≤ g_v := by
      calc normL2Pipe Lz v ^ (1 / 4 : ℝ) * normH1Pipe Lz v ^ (3 / 4 : ℝ)
          ≤ g_v ^ (1 / 4 : ℝ) * g_v ^ (3 / 4 : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg h0 (by norm_num))
              (Real.rpow_le_rpow (Real.sqrt_nonneg _) hH1_g (by norm_num))
              (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hg_nn _)
        _ = g_v := by
            rw [← Real.rpow_add_of_nonneg hg_nn (by norm_num) (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_left h1 hc4_nn
  have hG_le_g : normGradL2Pipe Lz v ≤ g_v :=
    ((normGradL2Pipe_le_normH1Pipe v).trans (normH1Pipe_le_normH2Pipe v)).trans
      ((normH2Pipe_le_normH3Pipe' Lz v).trans hg)
  have hH2_le_g : normH2Pipe Lz v ≤ g_v := (normH2Pipe_le_normH3Pipe' Lz v).trans hg
  have hv_d1_L2_L (k : Fin 3) : MemLp (partial3 k v) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k v) ≤ L :=
    let h := pipe_partial_L2_le_grad hL hv hvp k
    ⟨h.1, h.2.trans ((normGradL2Pipe_le_normH1Pipe v).trans hLbd)⟩
  have hv_d1_L2_g (k : Fin 3) : MemLp (partial3 k v) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k v) ≤ g_v :=
    let h := pipe_partial_L2_le_grad hL hv hvp k
    ⟨h.1, h.2.trans hG_le_g⟩
  have hv_d2_L2_g (p k : Fin 3) : MemLp (partial3 k (partial3 p v)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k (partial3 p v)) ≤ g_v :=
    let h := pipe_partial2_L2_le_H2 hL hv hvp k p
    ⟨h.1, h.2.trans hH2_le_g⟩
  have hv_d3_L2_g (p q k : Fin 3) :
      MemLp (partial3 k (partial3 p (partial3 q v))) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k (partial3 p (partial3 q v))) ≤ g_v :=
    let h := pipe_partial3_L2_le_H3 hL hv hvp k p q
    ⟨h.1, h.2.trans hg⟩
  have hv_d1_L4_j (k : Fin 3) : MemLp (partial3 k v) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (partial3 k v) ≤ c4 * j_v := by
    obtain ⟨hm, hbd⟩ := pipe_partial_L4_le hL hv hvp k
    refine ⟨hm, hbd.trans ?_⟩
    rw [mul_assoc]
    have hGJ : normGradL2Pipe Lz v ^ (1 / 4 : ℝ) * normH2Pipe Lz v ^ (3 / 4 : ℝ) ≤
        normH2Pipe Lz v ^ (1 / 4 : ℝ) * normH3Pipe Lz v ^ (3 / 4 : ℝ) :=
      mul_le_mul
        (Real.rpow_le_rpow (Real.sqrt_nonneg _)
          ((normGradL2Pipe_le_normH1Pipe v).trans (normH1Pipe_le_normH2Pipe v)) (by norm_num))
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) (normH2Pipe_le_normH3Pipe' Lz v) (by norm_num))
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    exact mul_le_mul_of_nonneg_left (hGJ.trans hj) hc4_nn
  have hv_d2_L4_j (p k : Fin 3) : MemLp (partial3 k (partial3 p v)) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (partial3 k (partial3 p v)) ≤ c4 * j_v := by
    obtain ⟨hm, hbd⟩ := pipe_partial2_L4_le hL hv hvp k p
    refine ⟨hm, hbd.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hj hc4_nn
  have hv_d1_Linf_m (k : Fin 3) : AEStronglyMeasurable (partial3 k v) (pipeMeasure Lz) :=
    (pipe_partial_Linf_le hL hv hvp k).1.aestronglyMeasurable
  have hv_d1_Linf_w (k : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, ‖partial3 k v x‖ ≤ cA * w_v := by
    obtain ⟨hm, hbd⟩ := pipe_partial_Linf_le hL hv hvp k
    refine (pipe_ae_le_Linf hm).mono fun x hx => hx.trans (hbd.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hcA_nn
  have hnone_L : normL2Pipe Lz (jetField f none) ≤ (300 + 21 * c4 * l4) * M2 * L := by
    have h1 := advect_L2_le_Linf_L2 (by positivity) hL_nn ha_m ha_inf' hv_d1_L2_L
    have h2 := advect_L2_le_L4_L4 (mul_nonneg hc4_nn hL_nn) (by positivity)
      hv_L4_L.1 hv_L4_L.2 ha_d1_L4'
    exact (pipe_L2_add_le h1.1 h2.1).trans ((add_le_add h1.2 h2.2).trans_eq (by ring))
  have hv_open : ContDiffOn ℝ ∞ v PipeOpen := hv.mono open_sub_closed
  have ha_open : ContDiffOn ℝ ∞ a PipeOpen := (liftDisk_smooth hφ).mono open_sub_closed
  have hadv_sm {f1 f2 : Space3 → Space3} (hf1 : ContDiffOn ℝ ∞ f1 PipeOpen)
      (hf2 : ContDiffOn ℝ ∞ f2 PipeOpen) : ContDiffOn ℝ ∞ (advect3R f1 f2) PipeOpen :=
    ContDiffOn.sum fun k _ =>
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf1).smul
        (partial3_smooth hf2 k)
  have hnn_M2g : 0 ≤ M2 * g_v := mul_nonneg hM2_nn hg_nn
  have hnn_M2j : 0 ≤ M2 * j_v := mul_nonneg hM2_nn hj_nn
  have hnn_M2w : 0 ≤ M2 * w_v := mul_nonneg hM2_nn hw_nn
  have hnn_AM3 : 0 ≤ A * M3 := mul_nonneg hA_nn hM3_nn
  have hnn_c4l4 : 0 ≤ c4 * l4 := mul_nonneg hc4_nn hl4_nn
  have hnn_cAl2 : 0 ≤ cA * l2 := mul_nonneg hcA_nn hl2_nn
  refine ⟨hnone_L, fun k => ?_⟩
  rcases k with _ | ⟨p, _ | q⟩
  · -- Order 0 (`g_v`)
    have h1 := advect_L2_le_Linf_L2 (by positivity) hg_nn ha_m ha_inf' hv_d1_L2_g
    have h2 := advect_L2_le_L4_L4 (mul_nonneg hc4_nn hg_nn) (by positivity)
      hv_L4_g.1 hv_L4_g.2 ha_d1_L4'
    change normL2Pipe Lz f ≤ _
    calc normL2Pipe Lz f
        ≤ 3 * (100 * M2) * g_v + 3 * (c4 * g_v) * (7 * l4 * M2) :=
          (pipe_L2_add_le h1.1 h2.1).trans (add_le_add h1.2 h2.2)
      _ = (300 + 21 * (c4 * l4)) * (M2 * g_v) := by ring
      _ ≤ (300 + 63 * c4 * l4 + 9 * cA * l2 + 3 * l2) * (M2 * (g_v + j_v + w_v) + A * M3) := by
          have hp1 : 0 ≤ (42 * (c4 * l4) + 9 * (cA * l2) + 3 * l2) * (M2 * g_v) := by positivity
          have hp2 : 0 ≤ (300 + 63 * (c4 * l4) + 9 * (cA * l2) + 3 * l2) *
              (M2 * j_v + M2 * w_v + A * M3) := by positivity
          linarith only [hp1, hp2]
  · -- Order 1
    have hae : partial3 p f =ᵐ[pipeMeasure Lz]
        fun x => (advect3R (partial3 p a) v x + advect3R a (partial3 p v) x) +
          (advect3R (partial3 p v) a x + advect3R v (partial3 p a) x) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hs := partial_sum (hadv_sm ha_open hv_open) (hadv_sm hv_open ha_open) hx.1 p
      change partial3 p (advect3R a v + advect3R v a) x = _
      rw [hs]
      change partial3 p (advect3R a v) x + partial3 p (advect3R v a) x = _
      rw [partial3_advect ha_open hv_open hx.1 p, partial3_advect hv_open ha_open hx.1 p]
    have ht1 := advect_L2_le_L4_L4 (by positivity) (mul_nonneg hc4_nn hj_nn)
      (ha_d1_L4' p).1 (ha_d1_L4' p).2 hv_d1_L4_j
    have ht2 := advect_L2_le_Linf_L2 (by positivity) hg_nn ha_m ha_inf' (hv_d2_L2_g p)
    have ht3 := advect_L2_le_L4_L4 (mul_nonneg hc4_nn hj_nn) (by positivity)
      (hv_d1_L4_j p).1 (hv_d1_L4_j p).2 ha_d1_L4'
    have ht4 := advect_L2_le_Linf_L2 (mul_nonneg hcA_nn hg_nn) (mul_nonneg hl2_nn hM2_nn)
      hv_m hv_ae_g (ha_d2_L2' p)
    change normL2Pipe Lz (partial3 p f) ≤ _
    rw [normL2Pipe_congr_ae hae]
    calc normL2Pipe Lz (fun x =>
            (advect3R (partial3 p a) v x + advect3R a (partial3 p v) x) +
            (advect3R (partial3 p v) a x + advect3R v (partial3 p a) x))
        ≤ (3 * (7 * l4 * M2) * (c4 * j_v) + 3 * (100 * M2) * g_v) +
          (3 * (c4 * j_v) * (7 * l4 * M2) + 3 * (cA * g_v) * (l2 * M2)) :=
          (pipe_L2_add_le (ht1.1.add ht2.1) (ht3.1.add ht4.1)).trans
            (add_le_add ((pipe_L2_add_le ht1.1 ht2.1).trans (add_le_add ht1.2 ht2.2))
              ((pipe_L2_add_le ht3.1 ht4.1).trans (add_le_add ht3.2 ht4.2)))
      _ = (300 + 3 * (cA * l2)) * (M2 * g_v) + (42 * (c4 * l4)) * (M2 * j_v) := by ring
      _ ≤ (300 + 63 * c4 * l4 + 9 * cA * l2 + 3 * l2) * (M2 * (g_v + j_v + w_v) + A * M3) := by
          have hp1 : 0 ≤ (63 * (c4 * l4) + 6 * (cA * l2) + 3 * l2) * (M2 * g_v) := by positivity
          have hp2 : 0 ≤ (300 + 21 * (c4 * l4) + 9 * (cA * l2) + 3 * l2) * (M2 * j_v) := by positivity
          have hp3 : 0 ≤ (300 + 63 * (c4 * l4) + 9 * (cA * l2) + 3 * l2) *
              (M2 * w_v + A * M3) := by positivity
          linarith only [hp1, hp2, hp3]
  · -- Order 2
    have hae : partial3 p (partial3 q f) =ᵐ[pipeMeasure Lz]
        fun x =>
          ((advect3R (partial3 p (partial3 q a)) v x +
            advect3R (partial3 p a) (partial3 q v) x) +
           (advect3R (partial3 q a) (partial3 p v) x +
            advect3R a (partial3 p (partial3 q v)) x)) +
          ((advect3R (partial3 p (partial3 q v)) a x +
            advect3R (partial3 p v) (partial3 q a) x) +
           (advect3R (partial3 q v) (partial3 p a) x +
            advect3R v (partial3 p (partial3 q a)) x)) := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
      have hs := jet_sum (hadv_sm ha_open hv_open) (hadv_sm hv_open ha_open) hx.1 (some (p, some q))
      change jetField (advect3R a v + advect3R v a) (some (p, some q)) x = _
      rw [hs]
      change partial3 p (partial3 q (advect3R a v)) x +
        partial3 p (partial3 q (advect3R v a)) x = _
      rw [partial3_2_advect ha_open hv_open hx.1 p q,
        partial3_2_advect hv_open ha_open hx.1 p q]
      abel
    have ht1 := advect_L2_le_L2_Linf (mul_nonneg hl2_nn hM2_nn) (mul_nonneg hcA_nn hw_nn)
      (ha_d2_L2' q p).1 (ha_d2_L2' q p).2 hv_d1_Linf_m hv_d1_Linf_w
    have ht2 := advect_L2_le_L4_L4 (by positivity) (mul_nonneg hc4_nn hj_nn)
      (ha_d1_L4' p).1 (ha_d1_L4' p).2 (hv_d2_L4_j q)
    have ht3 := advect_L2_le_L4_L4 (by positivity) (mul_nonneg hc4_nn hj_nn)
      (ha_d1_L4' q).1 (ha_d1_L4' q).2 (hv_d2_L4_j p)
    have ht4 := advect_L2_le_Linf_L2 (by positivity) hg_nn ha_m ha_inf' (hv_d3_L2_g p q)
    have ht5 := advect_L2_le_L4_L4 (mul_nonneg hc4_nn hj_nn) (by positivity)
      (hv_d2_L4_j q p).1 (hv_d2_L4_j q p).2 ha_d1_L4'
    have ht6 := advect_L2_le_Linf_L2 (mul_nonneg hcA_nn hw_nn) (mul_nonneg hl2_nn hM2_nn)
      (hv_d1_Linf_m p) (hv_d1_Linf_w p) (ha_d2_L2' q)
    have ht7 := advect_L2_le_Linf_L2 (mul_nonneg hcA_nn hw_nn) (mul_nonneg hl2_nn hM2_nn)
      (hv_d1_Linf_m q) (hv_d1_Linf_w q) (ha_d2_L2' p)
    have ht8 := advect_L2_le_Linf_L2 hA_nn (mul_nonneg hl2_nn hM3_nn)
      hv_m hv_ae_A (ha_d3_L2' p q)
    change normL2Pipe Lz (partial3 p (partial3 q f)) ≤ _
    rw [normL2Pipe_congr_ae hae]
    have hL1 := (pipe_L2_add_le (ht1.1.add ht2.1) (ht3.1.add ht4.1)).trans
      (add_le_add ((pipe_L2_add_le ht1.1 ht2.1).trans (add_le_add ht1.2 ht2.2))
        ((pipe_L2_add_le ht3.1 ht4.1).trans (add_le_add ht3.2 ht4.2)))
    have hL2 := (pipe_L2_add_le (ht5.1.add ht6.1) (ht7.1.add ht8.1)).trans
      (add_le_add ((pipe_L2_add_le ht5.1 ht6.1).trans (add_le_add ht5.2 ht6.2))
        ((pipe_L2_add_le ht7.1 ht8.1).trans (add_le_add ht7.2 ht8.2)))
    calc normL2Pipe Lz (fun x =>
            ((advect3R (partial3 p (partial3 q a)) v x + advect3R (partial3 p a) (partial3 q v) x) +
             (advect3R (partial3 q a) (partial3 p v) x + advect3R a (partial3 p (partial3 q v)) x)) +
            ((advect3R (partial3 p (partial3 q v)) a x + advect3R (partial3 p v) (partial3 q a) x) +
             (advect3R (partial3 q v) (partial3 p a) x + advect3R v (partial3 p (partial3 q a)) x)))
        ≤ ((3 * (l2 * M2) * (cA * w_v) + 3 * (7 * l4 * M2) * (c4 * j_v)) +
           (3 * (7 * l4 * M2) * (c4 * j_v) + 3 * (100 * M2) * g_v)) +
          ((3 * (c4 * j_v) * (7 * l4 * M2) + 3 * (cA * w_v) * (l2 * M2)) +
           (3 * (cA * w_v) * (l2 * M2) + 3 * A * (l2 * M3))) :=
          (pipe_L2_add_le ((ht1.1.add ht2.1).add (ht3.1.add ht4.1))
            ((ht5.1.add ht6.1).add (ht7.1.add ht8.1))).trans (add_le_add hL1 hL2)
      _ = 300 * (M2 * g_v) + 63 * (c4 * l4) * (M2 * j_v) + 9 * (cA * l2) * (M2 * w_v) +
          3 * l2 * (A * M3) := by ring
      _ ≤ (300 + 63 * c4 * l4 + 9 * cA * l2 + 3 * l2) * (M2 * (g_v + j_v + w_v) + A * M3) := by
          have hp1 : 0 ≤ (63 * (c4 * l4) + 9 * (cA * l2) + 3 * l2) * (M2 * g_v) := by positivity
          have hp2 : 0 ≤ (300 + 9 * (cA * l2) + 3 * l2) * (M2 * j_v) := by positivity
          have hp3 : 0 ≤ (300 + 63 * (c4 * l4) + 3 * l2) * (M2 * w_v) := by positivity
          have hp4 : 0 ≤ (300 + 63 * (c4 * l4) + 9 * (cA * l2)) * (A * M3) := by positivity
          linarith only [hp1, hp2, hp3, hp4]

/-! ## 5. Closed-Tube Extensions, Time Derivatives, and `build_jetSlices_of_closedTube` -/

private lemma closedTube_hasDerivAt_time' {Tmax : ℝ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ × Space3 → E} (hF : ContDiffOn ℝ ∞ F (closedTube Tmax))
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) {x : Space3} (hx : x ∈ closedPipe) :
    HasDerivAt (fun s => F (s, x)) (fderivWithin ℝ F (closedTube Tmax) (t, x) Tdirection) t := by
  have hd := (hF.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hp : HasDerivAt (fun s : ℝ => (s, x)) Tdirection t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hmem : ∀ᶠ s in 𝓝 t, (s, x) ∈ closedTube Tmax := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ⟨hs, hx⟩
  exact hd.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t hp hmem

private def advClosed (Tmax : ℝ) (A B : Field) : Field :=
  fun q => ∑ k : Fin 3, A q k • alongWithin Tmax (axisDir k) B q

private lemma advClosed_smooth {Tmax : ℝ} {A B : Field}
    (hA : ContDiffOn ℝ ∞ A (closedTube Tmax)) (hB : ContDiffOn ℝ ∞ B (closedTube Tmax)) :
    ContDiffOn ℝ ∞ (advClosed Tmax A B) (closedTube Tmax) :=
  ContDiffOn.sum fun k _ =>
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hA).smul
      (alongWithin_smooth hB (axisDir k))

private lemma advClosed_eq {Tmax : ℝ} (A B : Field)
    (hB : ContDiffOn ℝ ∞ B (closedTube Tmax))
    {a b : RealFlow}
    (ha : ∀ t ∈ Ioo 0 Tmax, ∀ x ∈ PipeOpen, a t x = A (t, x))
    (hb : ∀ t ∈ Ioo 0 Tmax, ∀ x ∈ PipeOpen, b t x = B (t, x))
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
    advect3R (a t) (b t) x = advClosed Tmax A B (t, x) := by
  unfold advect3R advClosed
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ha t ht x hx]
  congr 1
  have hev : b t =ᶠ[𝓝 x] timeSlice B t := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hb t ht y hy
  rw [partial3_germ hev k, axis_slice (hB.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨ht, hx⟩ k,
    alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩]

private lemma advect_hasDerivAt {Tmax : ℝ} (A B : Field)
    (hA : ContDiffOn ℝ ∞ A (closedTube Tmax)) (hB : ContDiffOn ℝ ∞ B (closedTube Tmax))
    {a b : RealFlow}
    (ha : ∀ t ∈ Ioo 0 Tmax, ∀ x ∈ PipeOpen, a t x = A (t, x))
    (hb : ∀ t ∈ Ioo 0 Tmax, ∀ x ∈ PipeOpen, b t x = B (t, x))
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
    HasDerivAt (fun s => advect3R (a s) (b s) x)
      (advect3R (fun y => alongWithin Tmax Tdirection A (t, y)) (b t) x +
       advect3R (a t) (fun y => alongWithin Tmax Tdirection B (t, y)) x) t := by
  have hev : (fun s => advect3R (a s) (b s) x) =ᶠ[𝓝 t] fun s => advClosed Tmax A B (s, x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using advClosed_eq A B hB ha hb hs hx
  have hterm (k : Fin 3) :
      HasDerivAt (fun s => A (s, x) k • alongWithin Tmax (axisDir k) B (s, x))
        (alongWithin Tmax Tdirection A (t, x) k • partial3 k (b t) x +
          a t x k • partial3 k (fun y => alongWithin Tmax Tdirection B (t, y)) x) t := by
    have hdA : HasDerivAt (fun s => A (s, x) k) (alongWithin Tmax Tdirection A (t, x) k) t :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (closedTube_hasDerivAt_time' hA ht (open_sub_closed hx))
    have hdB : HasDerivAt (fun s => alongWithin Tmax (axisDir k) B (s, x))
        (partial3 k (fun y => alongWithin Tmax Tdirection B (t, y)) x) t := by
      have h1 := closedTube_hasDerivAt_time' (alongWithin_smooth hB (axisDir k)) ht (open_sub_closed hx)
      refine h1.congr_deriv ?_
      have hBo : ContDiffOn ℝ ∞ B (Tube Tmax) := hB.mono (tube_sub_closedTube Tmax)
      have hev1 : alongWithin Tmax (axisDir k) B =ᶠ[𝓝 (t, x)] along (axisDir k) B := by
        filter_upwards [tube_open.mem_nhds ⟨ht, hx⟩] with q hq using alongWithin_eq_along hq
      have hL1 : fderivWithin ℝ (alongWithin Tmax (axisDir k) B) (closedTube Tmax) (t, x) Tdirection =
          along Tdirection (along (axisDir k) B) (t, x) := by
        rw [show fderivWithin ℝ (alongWithin Tmax (axisDir k) B) (closedTube Tmax) (t, x) Tdirection =
            alongWithin Tmax Tdirection (alongWithin Tmax (axisDir k) B) (t, x) from rfl,
          alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩]
        unfold along
        exact congrArg (fun L : (ℝ × Space3) →L[ℝ] Space3 => L Tdirection) hev1.fderiv_eq
      rw [hL1, along_commute hBo ⟨ht, hx⟩ Tdirection (axisDir k)]
      have hev2 : (fun y => alongWithin Tmax Tdirection B (t, y)) =ᶠ[𝓝 x]
          timeSlice (along Tdirection B) t := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using
          alongWithin_eq_along (p := (t, y)) ⟨ht, hy⟩
      rw [partial3_germ hev2 k,
        axis_slice (along_smooth hBo Tdirection) (p := (t, x)) ⟨ht, hx⟩ k]
    have hsm := hdA.smul hdB
    refine hsm.congr_deriv ?_
    have hb_k : alongWithin Tmax (axisDir k) B (t, x) = partial3 k (b t) x := by
      have hevB : b t =ᶠ[𝓝 x] timeSlice B t := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hb t ht y hy
      rw [partial3_germ hevB k,
        axis_slice (hB.mono (tube_sub_closedTube Tmax)) (p := (t, x)) ⟨ht, hx⟩ k,
        alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩]
    rw [hb_k, ha t ht x hx, add_comm]
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  rfl

/-- Uniform continuity on compact slabs gives `ContinuousOn` into `PipeSlice Lz`. -/
private lemma closedTube_slice_continuousOn {Lz T Tmax : ℝ} (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {G : Field} (hG : ContinuousOn G (closedTube Tmax)) :
    let hmem : ∀ s ∈ Ioo (0 : ℝ) T, MemLp (fun x => G (s, x)) 2 (pipeMeasure Lz) := fun _ hs =>
      pipe_memLp_of_contOn 2
        (hG.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨⟨hs.1, hs.2.trans hT.2⟩, hx⟩)
    let S : ℝ → PipeSlice Lz := fun s =>
      if hs : s ∈ Ioo (0 : ℝ) T then (hmem s hs).toLp (fun x => G (s, x)) else 0
    ContinuousOn S (Ioo (0 : ℝ) T) := by
  intro hmem S
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  intro t0 ht0
  obtain ⟨δ0, hδ0, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t0 ht0
  set r0 := δ0 / 2
  have hr0 : 0 < r0 := half_pos hδ0
  have hcb : Metric.closedBall t0 r0 ⊆ Ioo (0 : ℝ) T := fun s hs_m => by
    rw [Metric.mem_closedBall] at hs_m
    exact hsub (show dist s t0 < δ0 by linarith [hδ0, show r0 = δ0 / 2 from rfl])
  have hK_comp : IsCompact (Metric.closedBall t0 r0 ×ˢ compactPipe Lz) :=
    (isCompact_closedBall t0 r0).prod (compactPipe_isCompact Lz)
  have huc := hK_comp.uniformContinuousOn_of_continuous
    (hG.mono (Set.prod_mono (hcb.trans (Ioo_subset_Ioo le_rfl hT.2.le)) fun _ hx => hx.1))
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hvol_pos : 0 < Real.sqrt (volume.real (PipeFund Lz)) + 1 := by positivity
  obtain ⟨δ1, hδ1, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) (div_pos hε hvol_pos)
  refine ⟨min r0 δ1, lt_min hr0 hδ1, fun s hs_in hdist => ?_⟩
  have hs_cb : s ∈ Metric.closedBall t0 r0 := by
    rw [Metric.mem_closedBall]; exact (lt_of_lt_of_le hdist (min_le_left _ _)).le
  have hraw_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : ∀ᵐ x ∂pipeMeasure Lz, S t x = G (t, x) := by
    dsimp only [S]; rw [dite_eq_left ht]; exact (hmem t ht).coeFn_toLp
  rw [dist_eq_norm]
  have hsq : ‖S s - S t0‖ ^ 2 ≤
      (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) ^ 2 * volume.real (PipeFund Lz) := by
    have hm_diff := Lp.memLp (S s - S t0)
    rw [Lp.norm_def]; change normL2Pipe Lz (S s - S t0) ^ 2 ≤ _
    rw [normL2Pipe_sq_eq_integral hm_diff]
    have hpt : ∀ᵐ x ∂pipeMeasure Lz,
        ‖(S s - S t0) x‖ ^ 2 ≤ (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (S s) (S t0), hraw_eq s hs_in, hraw_eq t0 ht0,
        ae_restrict_mem (fund_measurable Lz)] with x ha hb hc hx
      rw [ha, Pi.sub_apply, hb, hc]
      have hx_k : x ∈ compactPipe Lz := pipeFund_subset_compactPipe Lz hx
      have hd : dist (s, x) (t0, x) < δ1 := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact lt_of_lt_of_le hdist (min_le_right _ _)
      have hcl := hclose (s, x) ⟨hs_cb, hx_k⟩ (t0, x) ⟨Metric.mem_closedBall_self hr0.le, hx_k⟩ hd
      rw [dist_eq_norm] at hcl
      exact pow_le_pow_left₀ (norm_nonneg _) hcl.le 2
    refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm hm_diff.aestronglyMeasurable).mp hm_diff)
      (integrable_const _) hpt).trans_eq ?_
    unfold pipeMeasure; rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hle : ‖S s - S t0‖ ≤
      (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) * Real.sqrt (volume.real (PipeFund Lz)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg]; exact hsq
  calc ‖S s - S t0‖
      ≤ (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) * Real.sqrt (volume.real (PipeFund Lz)) := hle
    _ < (ε / (Real.sqrt (volume.real (PipeFund Lz)) + 1)) * (Real.sqrt (volume.real (PipeFund Lz)) + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hvol_pos)
    _ = ε := div_mul_cancel₀ ε hvol_pos.ne'

private lemma pipeJet_norm_le_four_mul {Lz M : ℝ} (hM : 0 ≤ M) {X : PipeJet Lz}
    (h : ∀ k : JetIndex, ‖X k‖ ≤ M) : ‖X‖ ≤ 4 * M := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have hcard : Fintype.card JetIndex = 13 := by decide
  calc ∑ k : JetIndex, ‖X k‖ ^ 2
      ≤ ∑ _k : JetIndex, M ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h k) 2
    _ = (13 : ℝ) * M ^ 2 := by simp [hcard]
    _ ≤ (4 * M) ^ 2 := by nlinarith [sq_nonneg M]

/-- Generic builder: any `f : RealFlow` extending smoothly to `closedTube Tmax` with `L²_t`
majorants for its spatial jet and time derivative admits `TimeL2` representatives satisfying `jetSlices`. -/
private lemma build_jetSlices_of_closedTube {Lz T Tmax : ℝ} (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {f : RealFlow} {W : Field} (hW : ContDiffOn ℝ ∞ W (closedTube Tmax))
    (heq : ∀ t ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen, f t x = W (t, x))
    {Mj Md : ℝ → ℝ}
    (hMj_mem : MemLp Mj 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hMd_mem : MemLp Md 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hMj_bd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∀ k : JetIndex, normL2Pipe Lz (jetField (f t) k) ≤ Mj t)
    (hMd_bd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (fun x => deriv (fun s => f s x) t) ≤ Md t) :
    ∃ (P : TimeL2 (PipeJet Lz)) (dP : TimeL2 (PipeSlice Lz)),
      jetSlices Lz T f P dP := by
  let Wj : JetIndex → Field
    | none => W
    | some (i, none) => alongWithin Tmax (axisDir i) W
    | some (i, some j) => alongWithin Tmax (axisDir i) (alongWithin Tmax (axisDir j) W)
  let Wt : Field := alongWithin Tmax Tdirection W
  have hWj_sm (k : JetIndex) : ContDiffOn ℝ ∞ (Wj k) (closedTube Tmax) := by
    rcases k with _ | ⟨i, _ | j⟩
    · exact hW
    · exact alongWithin_smooth hW (axisDir i)
    · exact alongWithin_smooth (alongWithin_smooth hW (axisDir j)) (axisDir i)
  have hWt_sm : ContDiffOn ℝ ∞ Wt (closedTube Tmax) := alongWithin_smooth hW Tdirection
  have hWj_eq (k : JetIndex) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
      Wj k (t, x) = jetField (f t) k x := by
    have hWo := hW.mono (tube_sub_closedTube Tmax)
    have hft : f t =ᶠ[𝓝 x] timeSlice W t := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using heq t ht y hy
    rcases k with _ | ⟨i, _ | j⟩
    · exact (heq t ht x hx).symm
    · dsimp only [Wj, jetField]
      rw [partial3_germ hft i, axis_slice hWo (p := (t, x)) ⟨ht, hx⟩ i,
        alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩]
    · dsimp only [Wj, jetField]
      have h1 : ∀ y ∈ PipeOpen, partial3 j (f t) y = alongWithin Tmax (axisDir j) W (t, y) := by
        intro y hy
        have hfy : f t =ᶠ[𝓝 y] timeSlice W t := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz using heq t ht z hz
        rw [partial3_germ hfy j, axis_slice hWo (p := (t, y)) ⟨ht, hy⟩ j,
          alongWithin_eq_along (p := (t, y)) ⟨ht, hy⟩]
      have hev : partial3 j (f t) =ᶠ[𝓝 x] timeSlice (alongWithin Tmax (axisDir j) W) t := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using h1 y hy
      rw [partial3_germ hev i,
        axis_slice ((alongWithin_smooth hW (axisDir j)).mono (tube_sub_closedTube Tmax))
          (p := (t, x)) ⟨ht, hx⟩ i,
        alongWithin_eq_along (p := (t, x)) ⟨ht, hx⟩]
  have hWt_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
      Wt (t, x) = deriv (fun s => f s x) t := by
    have hev : (fun s => f s x) =ᶠ[𝓝 t] fun s => W (s, x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using heq s hs x hx
    rw [hev.deriv_eq, (closedTube_hasDerivAt_time' hW ht (open_sub_closed hx)).deriv]
    rfl
  have hm_j (k : JetIndex) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      MemLp (fun x => Wj k (t, x)) 2 (pipeMeasure Lz) :=
    pipe_memLp_of_contOn 2
      ((hWj_sm k).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx => ⟨⟨ht.1, ht.2.trans hT.2⟩, hx⟩)
  have hm_t (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      MemLp (fun x => Wt (t, x)) 2 (pipeMeasure Lz) :=
    pipe_memLp_of_contOn 2
      (hWt_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx => ⟨⟨ht.1, ht.2.trans hT.2⟩, hx⟩)
  let S_j (k : JetIndex) (t : ℝ) : PipeSlice Lz :=
    if ht : t ∈ Ioo (0 : ℝ) T then (hm_j k t ht).toLp (fun x => Wj k (t, x)) else 0
  let P_raw (t : ℝ) : PipeJet Lz :=
    if _ht : t ∈ Ioo (0 : ℝ) T then WithLp.toLp 2 (fun k : JetIndex => S_j k t) else 0
  let dP_raw (t : ℝ) : PipeSlice Lz :=
    if ht : t ∈ Ioo (0 : ℝ) T then (hm_t t ht).toLp (fun x => Wt (t, x)) else 0
  have hP_cont : ContinuousOn P_raw (Ioo (0 : ℝ) T) := by
    have hcomp : ContinuousOn (fun t => WithLp.toLp 2 (fun k : JetIndex => S_j k t)) (Ioo (0 : ℝ) T) :=
      (PiLp.continuous_toLp 2 (fun _ : JetIndex => PipeSlice Lz)).comp_continuousOn
        (continuousOn_pi.mpr fun k => closedTube_slice_continuousOn hT (hWj_sm k).continuousOn)
    exact hcomp.congr fun t ht => by dsimp only [P_raw]; rw [dite_eq_left ht]
  have hdP_cont : ContinuousOn dP_raw (Ioo (0 : ℝ) T) :=
    closedTube_slice_continuousOn hT hWt_sm.continuousOn
  have hI : NullMeasurableSet (Ioo (0 : ℝ) T) volume := measurableSet_Ioo.nullMeasurableSet
  have hP_ind : P_raw = (Ioo (0 : ℝ) T).indicator P_raw := by
    funext t; by_cases ht : t ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]; dsimp only [P_raw]; rw [dite_eq_right ht]
  have hdP_ind : dP_raw = (Ioo (0 : ℝ) T).indicator dP_raw := by
    funext t; by_cases ht : t ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]; dsimp only [dP_raw]; rw [dite_eq_right ht]
  have hP_mem : MemLp P_raw 2 volume := by
    rw [hP_ind, memLp_indicator_iff_restrict hI]
    refine (hMj_mem.const_mul 4).mono (hP_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hMj_bd] with t ht hbd
    have hMj_nn : 0 ≤ Mj t := ENNReal.toReal_nonneg.trans (hbd none)
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) hMj_nn)]
    refine pipeJet_norm_le_four_mul hMj_nn fun k => ?_
    dsimp only [P_raw]; rw [dite_eq_left ht]
    change ‖S_j k t‖ ≤ Mj t
    dsimp only [S_j]; rw [dite_eq_left ht, Lp.norm_toLp]
    change normL2Pipe Lz (fun x => Wj k (t, x)) ≤ Mj t
    have hae : (fun x => Wj k (t, x)) =ᵐ[pipeMeasure Lz] jetField (f t) k := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
        hWj_eq k ⟨ht.1, ht.2.trans hT.2⟩ hx.1
    rw [normL2Pipe_congr_ae hae]
    exact hbd k
  have hdP_mem : MemLp dP_raw 2 volume := by
    rw [hdP_ind, memLp_indicator_iff_restrict hI]
    refine hMd_mem.mono (hdP_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hMd_bd] with t ht hbd
    have hMd_nn : 0 ≤ Md t := ENNReal.toReal_nonneg.trans hbd
    rw [Real.norm_of_nonneg hMd_nn]
    dsimp only [dP_raw]; rw [dite_eq_left ht, Lp.norm_toLp]
    change normL2Pipe Lz (fun x => Wt (t, x)) ≤ Md t
    have hae : (fun x => Wt (t, x)) =ᵐ[pipeMeasure Lz] fun x => deriv (fun s => f s x) t := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
        hWt_eq ⟨ht.1, ht.2.trans hT.2⟩ hx.1
    rw [normL2Pipe_congr_ae hae]
    exact hbd
  refine ⟨hP_mem.toLp P_raw, hdP_mem.toLp dP_raw, ?_⟩
  filter_upwards [hP_mem.coeFn_toLp, hdP_mem.coeFn_toLp] with t hPt hdPt
  rw [hPt, hdPt]
  by_cases ht : t ∈ Ioo (0 : ℝ) T
  · rw [ite_eq_left ht]
    dsimp only [P_raw, dP_raw]
    rw [dite_eq_left ht, dite_eq_left ht]
    refine ⟨fun k => ?_, ?_⟩
    · dsimp only [S_j]; rw [dite_eq_left ht]
      filter_upwards [(hm_j k t ht).coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x hx1 hx2
      exact hx1.trans (hWj_eq k ⟨ht.1, ht.2.trans hT.2⟩ hx2.1)
    · filter_upwards [(hm_t t ht).coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x hx1 hx2
      exact hx1.trans (hWt_eq ⟨ht.1, ht.2.trans hT.2⟩ hx2.1)
  · rw [ite_eq_right ht]
    dsimp only [P_raw, dP_raw]
    rw [dite_eq_right ht, dite_eq_right ht]
    exact ⟨rfl, rfl⟩

/-! ## 6. Regularity Helpers for `dtW`, `wh_H2`, and Time-Derivative Product Bounds -/

private lemma H2_bdd_on_Icc' {Lz Tmax T : ℝ} {u : RealFlow}
    (hL : 0 < Lz) (hT : T ∈ Ioo 0 Tmax)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0,
      ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ → normH2Pipe Lz (fun x => u t x - u t0 x) < ε) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ t ∈ Icc 0 T, normH2Pipe Lz (u t) ≤ M₂ := by
  have hc : UpperSemicontinuousOn (fun t => normH2Pipe Lz (u t)) (Icc 0 T) := by
    intro t₀ h₀ b hb
    obtain ⟨δ, hδ, hclose⟩ := hH2_cont t₀ h₀.1 (h₀.2.trans_lt hT.2)
      (b - normH2Pipe Lz (u t₀)) (sub_pos.mpr hb)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ)]
      with t h hd
    rw [Metric.mem_ball, Real.dist_eq] at hd
    refine (normH2Pipe_le_add_sub hL (hH2_all t h.1 (h.2.trans_lt hT.2))
      (hH2_all t₀ h₀.1 (h₀.2.trans_lt hT.2))).trans_lt ?_
    exact lt_sub_iff_add_lt'.mp (hclose t h.1 (h.2.trans_lt hT.2) hd)
  obtain ⟨M, hM⟩ := hc.bddAbove_of_isCompact isCompact_Icc
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩

/-- `L⁴` bound for the mean-free fluctuation time derivative `dtW t` via `pipe_axial_poincare_vec`. -/
private lemma dtW_L4_le_grad {Lz ν μ Tmax t : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let V : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
    let vt : Space3 → Space3 := fun x => alongWithin Tmax Tdirection V (t, x)
    let dtW_t : Space3 → Space3 := fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t
    (∀ x ∈ PipeOpen, vt x = dtW_t x) ∧
    MemLp vt 4 (pipeMeasure Lz) ∧
    normLpPipe Lz 4 vt ≤ pipeL4Const Lz * (Lz + 1) * normGradL2Pipe Lz dtW_t ∧
    (∀ k : Fin 3, MemLp (partial3 k vt) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k vt) ≤ normGradL2Pipe Lz dtW_t) := by
  intro V vt dtW_t
  have hV : ContDiffOn ℝ ∞ V (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  have hVt : ContDiffOn ℝ ∞ (alongWithin Tmax Tdirection V) (closedTube Tmax) :=
    alongWithin_smooth hV Tdirection
  let vt_per : Space3 → Space3 := fun x => if x ∈ closedPipe then vt x else 0
  have hvt_on : ∀ x ∈ closedPipe, vt_per x = vt x := fun x hx => ite_eq_left hx
  have hvt_der : ∀ x ∈ closedPipe, HasDerivAt (fun s => V (s, x)) (vt x) t := fun x hx =>
    closedTube_hasDerivAt_time' hV ht hx
  have hvt_eq : ∀ x ∈ PipeOpen, vt x = dtW_t x := fun x hx =>
    (hvt_der x (open_sub_closed hx)).deriv.symm
  have hvt_sm : ContDiffOn ℝ ∞ vt_per closedPipe :=
    (hVt.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩).congr
      fun x hx => hvt_on x hx
  have hvt_per : IsAxialPeriodic Lz vt_per := by
    intro x
    by_cases hx : x ∈ closedPipe
    · have hsx : shiftZ Lz x ∈ closedPipe := hx
      rw [hvt_on (shiftZ Lz x) hsx, hvt_on x hx]
      have h1 := hvt_der (shiftZ Lz x) hsx
      have h2 := hvt_der x hx
      have heq : (fun s => V (s, x)) =ᶠ[𝓝 t] fun s => V (s, shiftZ Lz x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
        have hper := (hs.2.2.2.2.2.1 s hs'.1 hs'.2).2.1 x
        unfold V fluctuation nonZeroAxialR
        rw [hper]; rfl
      exact (h1.congr_of_eventuallyEq heq).unique h2
    · have hsx : shiftZ Lz x ∉ closedPipe := hx
      simp [vt_per, hx, hsx]
  have hvt_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, vt_per (mkSpace3 (x 0) (x 1) z) = 0 := by
    intro x hx
    have hV_zero (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) Tmax) :
        ∫ z in Ioo (0 : ℝ) Lz, V (s, mkSpace3 (x 0) (x 1) z) = 0 := by
      have hu := (hs.2.2.2.2.2.1 s hs'.1 hs'.2).1
      have hz := (smul_eq_zero.mp (mean_nonzero_zero hL hu.continuousOn hx)).resolve_left
        (inv_ne_zero hL.ne')
      dsimp only [V, fluctuation]
      rw [integral_smul, hz, smul_zero]
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
    set ε := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hcb : Metric.closedBall t ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs' =>
      hsub (lt_of_le_of_lt (Metric.mem_closedBall.mp hs') (half_lt_self hδ))
    have hK : IsCompact (Metric.closedBall t ε ×ˢ Icc (0 : ℝ) Lz) :=
      (isCompact_closedBall t ε).prod isCompact_Icc
    let γ : ℝ × ℝ → ℝ × Space3 := fun p => (p.1, mkSpace3 (x 0) (x 1) p.2)
    have hγ_c : Continuous γ := by
      have he : γ = fun p => (p.1, mkSpace3 (x 0) (x 1) 0 + p.2 • basis3 2) := by
        funext p; ext
        · rfl
        · rename_i c; fin_cases c <;> simp [γ, mkSpace3, basis3]
      rw [he]; fun_prop
    have hγ_maps : MapsTo γ (Metric.closedBall t ε ×ˢ Icc (0 : ℝ) Lz) (closedTube Tmax) :=
      fun p hp => ⟨hcb hp.1, open_sub_closed hx⟩
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (hVt.continuousOn.comp hγ_c.continuousOn hγ_maps)
    have hder_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioo (0 : ℝ) Lz))
      (F := fun s z => V (s, mkSpace3 (x 0) (x 1) z))
      (F' := fun s z => alongWithin Tmax Tdirection V (s, mkSpace3 (x 0) (x 1) z))
      (bound := fun _ => max M 0) (Metric.ball_mem_nhds t hε) ?_ ?_ ?_ ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_).2
    · have hzero_ev : (fun s => ∫ z in Ioo (0 : ℝ) Lz, V (s, mkSpace3 (x 0) (x 1) z)) =ᶠ[𝓝 t]
          fun _ => (0 : Space3) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using hV_zero s hs'
      have h0 : HasDerivAt (fun s => ∫ z in Ioo (0 : ℝ) Lz, V (s, mkSpace3 (x 0) (x 1) z)) 0 t :=
        (hasDerivAt_const t (0 : Space3)).congr_of_eventuallyEq hzero_ev
      have hval := hder_int.unique h0
      refine (setIntegral_congr_fun measurableSet_Ioo fun z _ =>
        hvt_on (mkSpace3 (x 0) (x 1) z) (open_sub_closed hx)).trans hval
    · filter_upwards [Metric.ball_mem_nhds t hε] with s hs'
      have hsc : ContinuousOn (fun z => V (s, mkSpace3 (x 0) (x 1) z)) (Icc 0 Lz) :=
        hV.continuousOn.comp (hγ_c.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun z _ => ⟨hcb (Metric.ball_subset_closedBall hs'), open_sub_closed hx⟩
      exact (hsc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    · exact ((hV.continuousOn.comp (hγ_c.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun z _ => ⟨ht, open_sub_closed hx⟩).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    · exact ((hVt.continuousOn.comp (hγ_c.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun z _ => ⟨ht, open_sub_closed hx⟩).mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz s hs'
      exact (hM (s, z) ⟨Metric.ball_subset_closedBall hs', Ioo_subset_Icc_self hz⟩).trans
        (le_max_left M 0)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z _ s hs'
      exact closedTube_hasDerivAt_time' hV (hcb (Metric.ball_subset_closedBall hs'))
        (open_sub_closed hx)
  have hae_per_vt : vt_per =ᵐ[pipeMeasure Lz] vt := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
      hvt_on x (open_sub_closed hx.1)
  have hae_per_dtW : vt_per =ᵐ[pipeMeasure Lz] dtW_t := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
      (hvt_on x (open_sub_closed hx.1)).trans (hvt_eq x hx.1)
  have hgrad_eq : normGradL2Pipe Lz vt_per = normGradL2Pipe Lz dtW_t := by
    unfold normGradL2Pipe
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := D3p_weak hL hvt_sm (fun x _ => hvt_per x) EventuallyEq.rfl k
    have h2 := D3p_weak hL hvt_sm (fun x _ => hvt_per x) hae_per_dtW k
    rw [normL2Pipe_congr_ae (h1.symm.trans h2)]
  have hpoin := pipe_axial_poincare_vec hL hvt_sm hvt_per hvt_zero
  obtain ⟨hm4_per, hL4_per⟩ := pipe_L4_le_L2_H1 hL hvt_sm fun x _ => hvt_per x
  have hH1_le : normH1Pipe Lz vt_per ≤ (Lz + 1) * normGradL2Pipe Lz vt_per := by
    have hG_nn : 0 ≤ normGradL2Pipe Lz vt_per := Real.sqrt_nonneg _
    apply le_of_sq_le_sq _ (by positivity)
    unfold normH1Pipe
    rw [Real.sq_sqrt (by positivity)]
    have hsq : normL2Pipe Lz vt_per ^ 2 ≤ (Lz * normGradL2Pipe Lz vt_per) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hpoin 2
    nlinarith [hsq, sq_nonneg (normGradL2Pipe Lz vt_per), hL]
  have hL4_bd : normLpPipe Lz 4 vt ≤ pipeL4Const Lz * (Lz + 1) * normGradL2Pipe Lz dtW_t := by
    rw [← normLpPipe_congr_ae' hae_per_vt, ← hgrad_eq]
    refine hL4_per.trans ?_
    have hG_nn : 0 ≤ normGradL2Pipe Lz vt_per := Real.sqrt_nonneg _
    have h1 : normL2Pipe Lz vt_per ≤ (Lz + 1) * normGradL2Pipe Lz vt_per :=
      hpoin.trans (by nlinarith)
    have hprod : normL2Pipe Lz vt_per ^ (1 / 4 : ℝ) * normH1Pipe Lz vt_per ^ (3 / 4 : ℝ) ≤
        (Lz + 1) * normGradL2Pipe Lz vt_per := by
      have hM_nn : 0 ≤ (Lz + 1) * normGradL2Pipe Lz vt_per := by positivity
      calc normL2Pipe Lz vt_per ^ (1 / 4 : ℝ) * normH1Pipe Lz vt_per ^ (3 / 4 : ℝ)
          ≤ ((Lz + 1) * normGradL2Pipe Lz vt_per) ^ (1 / 4 : ℝ) *
            ((Lz + 1) * normGradL2Pipe Lz vt_per) ^ (3 / 4 : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg h1 (by norm_num))
              (Real.rpow_le_rpow (Real.sqrt_nonneg _) hH1_le (by norm_num))
              (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hM_nn _)
        _ = (Lz + 1) * normGradL2Pipe Lz vt_per := by
            rw [← Real.rpow_add_of_nonneg hM_nn (by norm_num) (by norm_num)]; norm_num
    rw [mul_assoc (pipeL4Const Lz) (normL2Pipe Lz vt_per ^ (1 / 4 : ℝ))]
    exact (mul_le_mul_of_nonneg_left hprod (pipeL4Const_pos hL).le).trans_eq (mul_assoc _ _ _).symm
  refine ⟨hvt_eq, hm4_per.ae_eq hae_per_vt, hL4_bd, fun k => ?_⟩
  have hpk_ae : partial3 k vt =ᵐ[pipeMeasure Lz] partial3 k vt_per := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hev : vt =ᶠ[𝓝 x] vt_per := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using (hvt_on y (open_sub_closed hy)).symm
    exact partial3_germ hev k
  obtain ⟨hm_k, hbd_k⟩ := pipe_partial_L2_le_grad hL hvt_sm (fun x _ => hvt_per x) k
  rw [hgrad_eq] at hbd_k
  exact ⟨hm_k.ae_eq hpk_ae.symm, by rwa [normL2Pipe_congr_ae hpk_ae]⟩

set_option maxHeartbeats 400000 in
/-- Slicewise time-derivative bound for `weightedSelf`. -/
private lemma weightedSelf_dt_bound {Lz ν μ Tmax t C A T_dt : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hμ : 0 < μ) (hC : upperProductsConst Lz ≤ C)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hA_nn : 0 ≤ A) (hTdt_nn : 0 ≤ T_dt)
    (hA : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A)
    (hTdt : normL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) ≤ T_dt) :
    normL2Pipe Lz (fun x => deriv (fun s => weightedSelf Lz μ u s x) t) ≤
      C * (μ * A * normGradL2Pipe Lz (fluctuation Lz μ t (u t)) +
        T_dt * (normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
          normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
        A * normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) := by
  let w := fun s => fluctuation Lz μ s (u s)
  let dtW_t := fun x => deriv (fun s => w s x) t
  let U_v := normGradL2Pipe Lz (w t)
  let W_v := normH2Pipe Lz (w t) ^ (1 / 2 : ℝ) * normH3Pipe Lz (w t) ^ (1 / 2 : ℝ)
  let I_v := normGradL2Pipe Lz dtW_t
  change normL2Pipe Lz (fun x => deriv (fun s => weightedSelf Lz μ u s x) t) ≤
    C * (μ * A * U_v + T_dt * W_v + A * I_v)
  set c4 := pipeL4Const Lz
  set cA := pipeAgmonNoWallConst Lz
  set l4 := Lz ^ (1 / 4 : ℝ)
  set l2 := Lz ^ (1 / 2 : ℝ)
  have hc4_nn : 0 ≤ c4 := (pipeL4Const_pos hL).le
  have hcA_nn : 0 ≤ cA := (pipeAgmonNoWallConst_pos hL).le
  have hl4_nn : 0 ≤ l4 := Real.rpow_nonneg hL.le _
  have hl2_nn : 0 ≤ l2 := Real.rpow_nonneg hL.le _
  have hC_raw : 4 * (300 + 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) + 3 * l2) ≤ C :=
    (le_max_right _ _).trans hC
  have hU_nn : 0 ≤ U_v := Real.sqrt_nonneg _
  have hW_nn : 0 ≤ W_v := mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hI_nn : 0 ≤ I_v := Real.sqrt_nonneg _
  let V_f : Field := fun q => w q.1 q.2
  have hV_f : ContDiffOn ℝ ∞ V_f (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1
  let vt : Space3 → Space3 := fun x => alongWithin Tmax Tdirection V_f (t, x)
  obtain ⟨hvt_eq, _, _, hvt_d1_L2⟩ := dtW_L4_le_grad (μ := μ) hL hs ht
  have hv_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hV_f.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hv_per : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
    unfold w fluctuation nonZeroAxialR
    rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
  have hv_inf_m := (pipe_Linf_le_H1_H2 hL hv_sm hv_per).1
  have hv_m : AEStronglyMeasurable (w t) (pipeMeasure Lz) := hv_inf_m.aestronglyMeasurable
  have hv_ae_A : ∀ᵐ x ∂pipeMeasure Lz, ‖w t x‖ ≤ A :=
    (pipe_ae_le_Linf hv_inf_m).mono fun x hx => hx.trans hA
  have hv_d1_L2_U (k : Fin 3) : MemLp (partial3 k (w t)) 2 (pipeMeasure Lz) ∧
      normL2Pipe Lz (partial3 k (w t)) ≤ U_v := pipe_partial_L2_le_grad hL hv_sm hv_per k
  have hv_d1_Linf_m (k : Fin 3) : AEStronglyMeasurable (partial3 k (w t)) (pipeMeasure Lz) :=
    (pipe_partial_Linf_le hL hv_sm hv_per k).1.aestronglyMeasurable
  have hv_d1_Linf_W (k : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, ‖partial3 k (w t) x‖ ≤ cA * W_v := by
    obtain ⟨hm, hbd⟩ := pipe_partial_Linf_le hL hv_sm hv_per k
    exact (pipe_ae_le_Linf hm).mono fun x hx => hx.trans (hbd.trans_eq (mul_assoc _ _ _))
  have hvt_L2_m : MemLp vt 2 (pipeMeasure Lz) :=
    pipe_memLp_of_contOn 2
      ((alongWithin_smooth hV_f Tdirection).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
  have hvt_L2_bd : normL2Pipe Lz vt ≤ T_dt := by
    have hae : vt =ᵐ[pipeMeasure Lz] dtW_t := by
      filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hvt_eq x hx.1
    rw [normL2Pipe_congr_ae hae]; exact hTdt
  have hexp_le : Real.exp (-(μ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hμ, ht.1])
  have hexp_pos : 0 < Real.exp (-(μ * t)) := Real.exp_pos _
  have hae : (fun x => deriv (fun s => weightedSelf Lz μ u s x) t) =ᵐ[pipeMeasure Lz]
      fun x => ((-μ * Real.exp (-(μ * t))) • advect3R (w t) (w t) x) +
        (Real.exp (-(μ * t)) • (advect3R vt (w t) x + advect3R (w t) vt x)) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hd_adv := advect_hasDerivAt V_f V_f hV_f hV_f (a := w) (b := w)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ht hx.1
    have hd_exp : HasDerivAt (fun s => Real.exp (-(μ * s))) (-μ * Real.exp (-(μ * t))) t := by
      have h1 := ((hasDerivAt_id' t).const_mul μ).neg.exp
      refine h1.congr_deriv ?_
      dsimp only [Pi.neg_apply]; ring
    have hd_tot := hd_exp.fun_smul hd_adv
    change deriv (fun s => Real.exp (-(μ * s)) • advect3R (w s) (w s) x) t = _
    rw [hd_tot.deriv]
    change Real.exp (-(μ * t)) • (advect3R vt (w t) x + advect3R (w t) vt x) +
      (-μ * Real.exp (-(μ * t))) • advect3R (w t) (w t) x = _
    abel
  have ha1 := advect_L2_le_Linf_L2 hA_nn hU_nn hv_m hv_ae_A hv_d1_L2_U
  have ha2 := advect_L2_le_L2_Linf hTdt_nn (mul_nonneg hcA_nn hW_nn) hvt_L2_m hvt_L2_bd
    hv_d1_Linf_m hv_d1_Linf_W
  have ha3 := advect_L2_le_Linf_L2 hA_nn hI_nn hv_m hv_ae_A hvt_d1_L2
  rw [normL2Pipe_congr_ae hae]
  have hm1 : MemLp (fun x => (-μ * Real.exp (-(μ * t))) • advect3R (w t) (w t) x) 2 (pipeMeasure Lz) :=
    ha1.1.const_smul (-μ * Real.exp (-(μ * t)))
  have hm2 : MemLp (fun x => Real.exp (-(μ * t)) • (advect3R vt (w t) x + advect3R (w t) vt x)) 2
      (pipeMeasure Lz) := (ha2.1.add ha3.1).const_smul (Real.exp (-(μ * t)))
  have h1 := pipe_L2_add_le hm1 hm2
  rw [normL2Pipe_smul, normL2Pipe_smul, abs_of_pos hexp_pos,
    abs_mul, abs_neg, abs_of_pos hμ, abs_of_pos hexp_pos] at h1
  have h2 := pipe_L2_add_le ha2.1 ha3.1
  have hterm1 : μ * Real.exp (-(μ * t)) * normL2Pipe Lz (advect3R (w t) (w t)) ≤
      3 * (μ * A * U_v) := by
    calc μ * Real.exp (-(μ * t)) * normL2Pipe Lz (advect3R (w t) (w t))
        ≤ μ * 1 * (3 * A * U_v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hμ.le) ha1.2 ENNReal.toReal_nonneg
            (mul_nonneg hμ.le zero_le_one)
      _ = 3 * (μ * A * U_v) := by ring
  have hterm2 : Real.exp (-(μ * t)) *
      normL2Pipe Lz (fun x => advect3R vt (w t) x + advect3R (w t) vt x) ≤
      (3 * cA) * (T_dt * W_v) + 3 * (A * I_v) := by
    calc Real.exp (-(μ * t)) *
          normL2Pipe Lz (fun x => advect3R vt (w t) x + advect3R (w t) vt x)
        ≤ 1 * (3 * T_dt * (cA * W_v) + 3 * A * I_v) :=
          mul_le_mul hexp_le (h2.trans (add_le_add ha2.2 ha3.2)) ENNReal.toReal_nonneg zero_le_one
      _ = (3 * cA) * (T_dt * W_v) + 3 * (A * I_v) := by ring
  have hC3 : 3 ≤ C := by
    have : 0 ≤ 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) + 3 * l2 := by positivity
    linarith only [hC_raw, this]
  have hC3A : 3 * cA ≤ C := by
    have h1' : 3 * cA ≤ 4 * (9 * cA * (1 + l2)) := by nlinarith [hcA_nn, hl2_nn]
    have h2' : 0 ≤ 300 + 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 3 * l2 := by positivity
    linarith only [hC_raw, h1', h2']
  calc normL2Pipe Lz (fun x => (-μ * Real.exp (-(μ * t))) • advect3R (w t) (w t) x +
          Real.exp (-(μ * t)) • (advect3R vt (w t) x + advect3R (w t) vt x))
      ≤ μ * Real.exp (-(μ * t)) * normL2Pipe Lz (advect3R (w t) (w t)) +
        Real.exp (-(μ * t)) * normL2Pipe Lz (fun x => advect3R vt (w t) x + advect3R (w t) vt x) := h1
    _ ≤ 3 * (μ * A * U_v) + ((3 * cA) * (T_dt * W_v) + 3 * (A * I_v)) :=
        add_le_add hterm1 hterm2
    _ ≤ C * (μ * A * U_v) + (C * (T_dt * W_v) + C * (A * I_v)) :=
        add_le_add (mul_le_mul_of_nonneg_right hC3 (by positivity))
          (add_le_add (mul_le_mul_of_nonneg_right hC3A (mul_nonneg hTdt_nn hW_nn))
            (mul_le_mul_of_nonneg_right hC3 (mul_nonneg hA_nn hI_nn)))
    _ = C * (μ * A * U_v + T_dt * W_v + A * I_v) := by ring

/-- Slicewise time-derivative bound for `meanCross` with `streakField`. -/
private lemma streakCross_dt_bound {Lz ν μ Tmax t C A B Z : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hC : upperProductsConst Lz ≤ C)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hZ_nn : 0 ≤ Z)
    (hA : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A)
    (hB : normGradL2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
      normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) ≤ B)
    (hZ : normH2Disk (zeroModeAxial Lz (u t)) ≤ Z) :
    normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (streakField Lz u) s x) t) ≤
      C * (Z * normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) +
        B * normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t) +
        A * normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)) := by
  let w := fun s => fluctuation Lz μ s (u s)
  let I_v := normGradL2Pipe Lz (fun x => deriv (fun s => w s x) t)
  let V_v := normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)
  change normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (streakField Lz u) s x) t) ≤
    C * (Z * I_v + B * V_v + A * V_v)
  set c4 := pipeL4Const Lz
  set cA := pipeAgmonNoWallConst Lz
  set l4 := Lz ^ (1 / 4 : ℝ)
  set l2 := Lz ^ (1 / 2 : ℝ)
  have hc4_nn : 0 ≤ c4 := (pipeL4Const_pos hL).le
  have hcA_nn : 0 ≤ cA := (pipeAgmonNoWallConst_pos hL).le
  have hl4_nn : 0 ≤ l4 := Real.rpow_nonneg hL.le _
  have hl2_nn : 0 ≤ l2 := Real.rpow_nonneg hL.le _
  have hC_raw : 4 * (300 + 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) + 3 * l2) ≤ C :=
    (le_max_right _ _).trans hC
  have hI_nn : 0 ≤ I_v := Real.sqrt_nonneg _
  have hV_nn : 0 ≤ V_v := Real.sqrt_nonneg _
  let U_f : Field := fun q => u q.1 q.2
  have hU_f : ContDiffOn ℝ ∞ U_f (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  let M_f : Field := fun q => axialMeanR Lz (u q.1) q.2
  have hM_f : ContDiffOn ℝ ∞ M_f (closedTube Tmax) := mean_closed_smooth hL.le hU_f
  let V_f : Field := fun q => w q.1 q.2
  have hV_f : ContDiffOn ℝ ∞ V_f (closedTube Tmax) := fluctuation_closed_smooth hL.le μ hU_f
  let R_f : Field := fun q => horizontalPart (M_f q)
  have hR_f : ContDiffOn ℝ ∞ R_f (closedTube Tmax) :=
    horizontalPart.contDiff.comp_contDiffOn hM_f
  let Z_f : Field := fun q => M_f q - R_f q
  have hZ_f : ContDiffOn ℝ ∞ Z_f (closedTube Tmax) := hM_f.sub hR_f
  let vt : Space3 → Space3 := fun x => alongWithin Tmax Tdirection V_f (t, x)
  obtain ⟨_, hvt_L4_m, hvt_L4_bd, hvt_d1_L2⟩ := dtW_L4_le_grad (μ := μ) hL hs ht
  have hv_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hV_f.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hv_per : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
    unfold w fluctuation nonZeroAxialR
    rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
  have hv_inf_m := (pipe_Linf_le_H1_H2 hL hv_sm hv_per).1
  have hv_m : AEStronglyMeasurable (w t) (pipeMeasure Lz) := hv_inf_m.aestronglyMeasurable
  have hv_ae_A : ∀ᵐ x ∂pipeMeasure Lz, ‖w t x‖ ≤ A :=
    (pipe_ae_le_Linf hv_inf_m).mono fun x hx => hx.trans hA
  have hv_d1_L4_B (k : Fin 3) : MemLp (partial3 k (w t)) 4 (pipeMeasure Lz) ∧
      normLpPipe Lz 4 (partial3 k (w t)) ≤ c4 * B := by
    obtain ⟨hm, hbd⟩ := pipe_partial_L4_le hL hv_sm hv_per k
    exact ⟨hm, hbd.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB hc4_nn)⟩
  obtain ⟨_, hMz_sm, _⟩ := disk_mean_smooth hL hs
  have htu_d : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk) :=
    isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let Mt_z : ℝ × Space2 → ℝ := fun q =>
    fderivWithin ℝ (fun r : ℝ × Space2 => zeroModeAxial Lz (u r.1) r.2)
      (Ioo 0 Tmax ×ˢ ClosedDisk) q (1, 0)
  have hMtz_sm : ContDiffOn ℝ ∞ Mt_z (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hMz_sm.fderivWithin htu_d (m := ∞) (by simp)).clm_apply contDiffOn_const
  let bt_sm : Space2 → ℝ := fun y => Mt_z (t, y)
  have hbt_sm : ContDiffOn ℝ ∞ bt_sm ClosedDisk :=
    hMtz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hbt_ae : bt_sm =ᵐ[diskMeasure] fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    have hd := (hMz_sm.differentiableOn (by simp) (t, y) ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
    have hp : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hm : ∀ᶠ s in 𝓝 t, (s, y) ∈ Ioo 0 Tmax ×ˢ ClosedDisk := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using ⟨hs', disk_sub_closed hy⟩
    exact (hd.comp_hasDerivAt (f := fun s : ℝ => (s, y)) t hp hm).deriv.symm
  have hbt_H1_eq : normH1Disk bt_sm = V_v := by
    unfold normH1Disk
    rw [normL2Disk_congr_ae hbt_ae, normGradL2Disk_congr_ae hbt_ae]; rfl
  have hbt_grad_le : normGradL2Disk bt_sm ≤ V_v :=
    (normGradL2Disk_le_normH1Disk bt_sm).trans_eq hbt_H1_eq
  have hb_sm : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
    hMz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  obtain ⟨hφz_sm, _, _, _, hφz_H2, _⟩ := isometry_disk_norms embedAxialIso hb_sm
  obtain ⟨hφzt_sm, _, hφzt_G, hφzt_H1, _, _⟩ := isometry_disk_norms embedAxialIso hbt_sm
  let z_pipe : Space3 → Space3 := liftDisk (fun y => embedAxialIso (zeroModeAxial Lz (u t) y))
  let zt_pipe : Space3 → Space3 := liftDisk (fun y => embedAxialIso (bt_sm y))
  have hstreak_eq : streakField Lz u t = z_pipe := by
    funext x; ext c; fin_cases c <;>
      simp [streakField, rollField, z_pipe, liftDisk, embedAxialIso, zeroModeAxial, axialMeanR,
        mkSpace3, mkSpace2]
  have hZt_eq : ∀ x ∈ PipeOpen, alongWithin Tmax Tdirection Z_f (t, x) = zt_pipe x := by
    intro x hx
    have h1 := closedTube_hasDerivAt_time' hZ_f ht (open_sub_closed hx)
    have h2 : HasDerivAt (fun s => Z_f (s, x)) (zt_pipe x) t := by
      have he : (fun s => Z_f (s, x)) =
          fun s => embedAxialIso (zeroModeAxial Lz (u s) (mkSpace2 (x 0) (x 1))) := by
        funext s; ext c; fin_cases c <;>
          simp [Z_f, R_f, M_f, horizontalPart, embedAxialIso, zeroModeAxial, axialMeanR,
            mkSpace3, mkSpace2]
      rw [he]
      have hy : mkSpace2 (x 0) (x 1) ∈ Disk := hx
      have hdz : HasDerivAt (fun s => zeroModeAxial Lz (u s) (mkSpace2 (x 0) (x 1)))
          (bt_sm (mkSpace2 (x 0) (x 1))) t := by
        have hd := (hMz_sm.differentiableOn (by simp) (t, mkSpace2 (x 0) (x 1))
          ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
        have hp : HasDerivAt (fun s : ℝ => (s, mkSpace2 (x 0) (x 1))) (1, 0) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
        have hm : ∀ᶠ s in 𝓝 t, (s, mkSpace2 (x 0) (x 1)) ∈ Ioo 0 Tmax ×ˢ ClosedDisk := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using ⟨hs', disk_sub_closed hy⟩
        exact hd.comp_hasDerivAt (f := fun s : ℝ => (s, mkSpace2 (x 0) (x 1))) t hp hm
      exact embedAxialIso.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdz
    exact h1.unique h2
  have hae : (fun x => deriv (fun s => meanCross Lz μ u (streakField Lz u) s x) t) =ᵐ[pipeMeasure Lz]
      fun x => (advect3R zt_pipe (w t) x + advect3R z_pipe vt x) +
        (advect3R vt z_pipe x + advect3R (w t) zt_pipe x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hd1 := advect_hasDerivAt Z_f V_f hZ_f hV_f (a := streakField Lz u) (b := w)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ht hx.1
    have hd2 := advect_hasDerivAt V_f Z_f hV_f hZ_f (a := w) (b := streakField Lz u)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ht hx.1
    change deriv (fun s => advect3R (streakField Lz u s) (w s) x +
      advect3R (w s) (streakField Lz u s) x) t = _
    rw [(hd1.fun_add hd2).deriv, hstreak_eq]
    have h1eq : advect3R (fun y => alongWithin Tmax Tdirection Z_f (t, y)) (w t) x =
        advect3R zt_pipe (w t) x := by
      unfold advect3R; exact Finset.sum_congr rfl fun k _ => by dsimp only; rw [hZt_eq x hx.1]
    have h2eq : advect3R (w t) (fun y => alongWithin Tmax Tdirection Z_f (t, y)) x =
        advect3R (w t) zt_pipe x := by
      unfold advect3R
      refine Finset.sum_congr rfl fun k _ => ?_
      have hev : (fun y => alongWithin Tmax Tdirection Z_f (t, y)) =ᶠ[𝓝 x] zt_pipe := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using hZt_eq y hy
      rw [partial3_germ hev k]
    rw [h1eq, h2eq]
  obtain ⟨hz_inf, _, _, _, hz_d1_L4, _, _⟩ := liftDisk_pipe_bounds hL hφz_sm
  obtain ⟨_, _, hzt_L4, hzt_d1_L2, _, _, _⟩ := liftDisk_pipe_bounds hL hφzt_sm
  have ht1 := advect_L2_le_L4_L4 (Ma := 7 * l4 * V_v) (by positivity) (mul_nonneg hc4_nn hB_nn)
    hzt_L4.1 (hzt_L4.2.trans_eq (by rw [hφzt_H1, hbt_H1_eq])) hv_d1_L4_B
  have ht2 := advect_L2_le_Linf_L2 (by positivity) hI_nn
    (pipe_memLp_of_contOn 2 (liftDisk_smooth hφz_sm).continuousOn).aestronglyMeasurable
    (hz_inf.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_left (hφz_H2.trans_le hZ) (by norm_num)))
    hvt_d1_L2
  have ht3 := advect_L2_le_L4_L4 (by positivity) (by positivity) hvt_L4_m
    (show normLpPipe Lz 4 vt ≤ c4 * (Lz + 1) * I_v from hvt_L4_bd)
    (fun k => ⟨(hz_d1_L4 k).1, (hz_d1_L4 k).2.trans
      (mul_le_mul_of_nonneg_left (hφz_H2.trans_le hZ) (by positivity))⟩)
  have ht4 := advect_L2_le_Linf_L2 hA_nn (mul_nonneg hl2_nn hV_nn) hv_m hv_ae_A
    (fun k => ⟨(hzt_d1_L2 k).1, (hzt_d1_L2 k).2.trans
      (mul_le_mul_of_nonneg_left (hφzt_G.trans_le hbt_grad_le) hl2_nn)⟩)
  rw [normL2Pipe_congr_ae hae]
  have hsum := (pipe_L2_add_le (ht1.1.add ht2.1) (ht3.1.add ht4.1)).trans
    (add_le_add ((pipe_L2_add_le ht1.1 ht2.1).trans (add_le_add ht1.2 ht2.2))
      ((pipe_L2_add_le ht3.1 ht4.1).trans (add_le_add ht3.2 ht4.2)))
  have hC_ZI : 300 + 21 * c4 * (Lz + 1) * l4 ≤ C := by
    have h1 : 0 ≤ 9 * c4 ^ 2 + 9 * cA * (1 + l2) + 3 * l2 := by positivity
    have h2 : 0 ≤ c4 * (Lz + 1) * l4 := by positivity
    linarith only [hC_raw, h1, h2]
  have hC_BV : 21 * c4 * l4 ≤ C := by
    have h1 : c4 * l4 ≤ c4 * (Lz + 1) * l4 := by
      have : 0 ≤ c4 * Lz * l4 := by positivity
      nlinarith only [this]
    have h2 : 0 ≤ 300 + 9 * c4 ^ 2 + 9 * cA * (1 + l2) + 3 * l2 := by positivity
    have h3 : 0 ≤ c4 * (Lz + 1) * l4 := by positivity
    linarith only [hC_raw, h1, h2, h3]
  have hC_AV : 3 * l2 ≤ C := by
    have h1 : 0 ≤ 300 + 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) := by positivity
    linarith only [hC_raw, h1, hl2_nn]
  calc normL2Pipe Lz (fun x => (advect3R zt_pipe (w t) x + advect3R z_pipe vt x) +
          (advect3R vt z_pipe x + advect3R (w t) zt_pipe x))
      ≤ (3 * (7 * l4 * V_v) * (c4 * B) + 3 * (100 * Z) * I_v) +
        (3 * (c4 * (Lz + 1) * I_v) * (7 * l4 * Z) + 3 * A * (l2 * V_v)) := hsum
    _ = (300 + 21 * c4 * (Lz + 1) * l4) * (Z * I_v) + (21 * c4 * l4) * (B * V_v) +
        (3 * l2) * (A * V_v) := by ring
    _ ≤ C * (Z * I_v) + C * (B * V_v) + C * (A * V_v) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hC_ZI (mul_nonneg hZ_nn hI_nn))
          (mul_le_mul_of_nonneg_right hC_BV (mul_nonneg hB_nn hV_nn)))
          (mul_le_mul_of_nonneg_right hC_AV (mul_nonneg hA_nn hV_nn))
    _ = C * (Z * I_v + B * V_v + A * V_v) := by ring

/-- Slicewise time-derivative bound for `meanCross` with `rollField`. -/
private lemma rollCross_dt_bound {Lz ν μ Tmax t C A D N : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hC : upperProductsConst Lz ≤ C)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hA_nn : 0 ≤ A) (hD_nn : 0 ≤ D) (hN_nn : 0 ≤ N)
    (hA : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A)
    (hD : normH2Disk (zeroModeHoriz Lz (u t)) ≤ D)
    (hN : normL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t) ≤ N) :
    normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (rollField Lz u) s x) t) ≤
      C * (D * normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) +
        N * (normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
          normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
        A * normGradL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) := by
  let w := fun s => fluctuation Lz μ s (u s)
  let I_v := normGradL2Pipe Lz (fun x => deriv (fun s => w s x) t)
  let W_v := normH2Pipe Lz (w t) ^ (1 / 2 : ℝ) * normH3Pipe Lz (w t) ^ (1 / 2 : ℝ)
  let N_v := normGradL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)
  change normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (rollField Lz u) s x) t) ≤
    C * (D * I_v + N * W_v + A * N_v)
  set c4 := pipeL4Const Lz
  set cA := pipeAgmonNoWallConst Lz
  set l4 := Lz ^ (1 / 4 : ℝ)
  set l2 := Lz ^ (1 / 2 : ℝ)
  have hc4_nn : 0 ≤ c4 := (pipeL4Const_pos hL).le
  have hcA_nn : 0 ≤ cA := (pipeAgmonNoWallConst_pos hL).le
  have hl4_nn : 0 ≤ l4 := Real.rpow_nonneg hL.le _
  have hl2_nn : 0 ≤ l2 := Real.rpow_nonneg hL.le _
  have hC_raw : 4 * (300 + 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) + 3 * l2) ≤ C :=
    (le_max_right _ _).trans hC
  have hI_nn : 0 ≤ I_v := Real.sqrt_nonneg _
  have hW_nn : 0 ≤ W_v := mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hNv_nn : 0 ≤ N_v := Real.sqrt_nonneg _
  let U_f : Field := fun q => u q.1 q.2
  have hU_f : ContDiffOn ℝ ∞ U_f (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  let M_f : Field := fun q => axialMeanR Lz (u q.1) q.2
  have hM_f : ContDiffOn ℝ ∞ M_f (closedTube Tmax) := mean_closed_smooth hL.le hU_f
  let V_f : Field := fun q => w q.1 q.2
  have hV_f : ContDiffOn ℝ ∞ V_f (closedTube Tmax) := fluctuation_closed_smooth hL.le μ hU_f
  let R_f : Field := fun q => horizontalPart (M_f q)
  have hR_f : ContDiffOn ℝ ∞ R_f (closedTube Tmax) :=
    horizontalPart.contDiff.comp_contDiffOn hM_f
  let vt : Space3 → Space3 := fun x => alongWithin Tmax Tdirection V_f (t, x)
  obtain ⟨_, hvt_L4_m, hvt_L4_bd, hvt_d1_L2⟩ := dtW_L4_le_grad (μ := μ) hL hs ht
  have hv_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hV_f.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hv_per : ∀ x ∈ PipeOpen, w t (shiftZ Lz x) = w t x := fun x _ => by
    unfold w fluctuation nonZeroAxialR
    rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
  have hv_inf_m := (pipe_Linf_le_H1_H2 hL hv_sm hv_per).1
  have hv_m : AEStronglyMeasurable (w t) (pipeMeasure Lz) := hv_inf_m.aestronglyMeasurable
  have hv_ae_A : ∀ᵐ x ∂pipeMeasure Lz, ‖w t x‖ ≤ A :=
    (pipe_ae_le_Linf hv_inf_m).mono fun x hx => hx.trans hA
  have hv_d1_Linf_m (k : Fin 3) : AEStronglyMeasurable (partial3 k (w t)) (pipeMeasure Lz) :=
    (pipe_partial_Linf_le hL hv_sm hv_per k).1.aestronglyMeasurable
  have hv_d1_Linf_W (k : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, ‖partial3 k (w t) x‖ ≤ cA * W_v := by
    obtain ⟨hm, hbd⟩ := pipe_partial_Linf_le hL hv_sm hv_per k
    exact (pipe_ae_le_Linf hm).mono fun x hx => hx.trans (hbd.trans_eq (mul_assoc _ _ _))
  obtain ⟨hMh_sm, _, _⟩ := disk_mean_smooth hL hs
  have htu_d : UniqueDiffOn ℝ (Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk) :=
    isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  let Mt_h : ℝ × Space2 → Space2 := fun q =>
    fderivWithin ℝ (fun r : ℝ × Space2 => zeroModeHoriz Lz (u r.1) r.2)
      (Ioo 0 Tmax ×ˢ ClosedDisk) q (1, 0)
  have hMth_sm : ContDiffOn ℝ ∞ Mt_h (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (hMh_sm.fderivWithin htu_d (m := ∞) (by simp)).clm_apply contDiffOn_const
  let mt_sm : Space2 → Space2 := fun y => Mt_h (t, y)
  have hmt_sm : ContDiffOn ℝ ∞ mt_sm ClosedDisk :=
    hMth_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hmt_ae : mt_sm =ᵐ[diskMeasure] fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t := by
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    have hd := (hMh_sm.differentiableOn (by simp) (t, y) ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
    have hp : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hm : ∀ᶠ s in 𝓝 t, (s, y) ∈ Ioo 0 Tmax ×ˢ ClosedDisk := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using ⟨hs', disk_sub_closed hy⟩
    exact (hd.comp_hasDerivAt (f := fun s : ℝ => (s, y)) t hp hm).deriv.symm
  have hmt_L2_le : normL2Disk mt_sm ≤ N := by
    rw [normL2Disk_congr_ae hmt_ae]; exact hN
  have hmt_G_eq : normGradL2Disk mt_sm = N_v := normGradL2Disk_congr_ae hmt_ae
  have hm_sm : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
    hMh_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  obtain ⟨hφr_sm, _, _, _, hφr_H2, _⟩ := isometry_disk_norms embedHorizIso hm_sm
  obtain ⟨hφrt_sm, hφrt_L2, hφrt_G, _, _, _⟩ := isometry_disk_norms embedHorizIso hmt_sm
  let r_pipe : Space3 → Space3 := liftDisk (fun y => embedHorizIso (zeroModeHoriz Lz (u t) y))
  let rt_pipe : Space3 → Space3 := liftDisk (fun y => embedHorizIso (mt_sm y))
  have hroll_eq : rollField Lz u t = r_pipe := by
    funext x; ext c; fin_cases c <;>
      simp [rollField, r_pipe, liftDisk, embedHorizIso, zeroModeHoriz, axialMeanR,
        mkSpace3, mkSpace2]
  have hRt_eq : ∀ x ∈ PipeOpen, alongWithin Tmax Tdirection R_f (t, x) = rt_pipe x := by
    intro x hx
    have h1 := closedTube_hasDerivAt_time' hR_f ht (open_sub_closed hx)
    have h2 : HasDerivAt (fun s => R_f (s, x)) (rt_pipe x) t := by
      have he : (fun s => R_f (s, x)) =
          fun s => embedHorizIso (zeroModeHoriz Lz (u s) (mkSpace2 (x 0) (x 1))) := by
        funext s; ext c; fin_cases c <;>
          simp [R_f, M_f, horizontalPart, embedHorizIso, zeroModeHoriz, axialMeanR,
            mkSpace3, mkSpace2]
      rw [he]
      have hy : mkSpace2 (x 0) (x 1) ∈ Disk := hx
      have hdm : HasDerivAt (fun s => zeroModeHoriz Lz (u s) (mkSpace2 (x 0) (x 1)))
          (mt_sm (mkSpace2 (x 0) (x 1))) t := by
        have hd := (hMh_sm.differentiableOn (by simp) (t, mkSpace2 (x 0) (x 1))
          ⟨ht, disk_sub_closed hy⟩).hasFDerivWithinAt
        have hp : HasDerivAt (fun s : ℝ => (s, mkSpace2 (x 0) (x 1))) (1, 0) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
        have hm : ∀ᶠ s in 𝓝 t, (s, mkSpace2 (x 0) (x 1)) ∈ Ioo 0 Tmax ×ˢ ClosedDisk := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using ⟨hs', disk_sub_closed hy⟩
        exact hd.comp_hasDerivAt (f := fun s : ℝ => (s, mkSpace2 (x 0) (x 1))) t hp hm
      exact embedHorizIso.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdm
    exact h1.unique h2
  have hae : (fun x => deriv (fun s => meanCross Lz μ u (rollField Lz u) s x) t) =ᵐ[pipeMeasure Lz]
      fun x => (advect3R rt_pipe (w t) x + advect3R r_pipe vt x) +
        (advect3R vt r_pipe x + advect3R (w t) rt_pipe x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hd1 := advect_hasDerivAt R_f V_f hR_f hV_f (a := rollField Lz u) (b := w)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ht hx.1
    have hd2 := advect_hasDerivAt V_f R_f hV_f hR_f (a := w) (b := rollField Lz u)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ht hx.1
    change deriv (fun s => advect3R (rollField Lz u s) (w s) x +
      advect3R (w s) (rollField Lz u s) x) t = _
    rw [(hd1.fun_add hd2).deriv, hroll_eq]
    have h1eq : advect3R (fun y => alongWithin Tmax Tdirection R_f (t, y)) (w t) x =
        advect3R rt_pipe (w t) x := by
      unfold advect3R; exact Finset.sum_congr rfl fun k _ => by dsimp only; rw [hRt_eq x hx.1]
    have h2eq : advect3R (w t) (fun y => alongWithin Tmax Tdirection R_f (t, y)) x =
        advect3R (w t) rt_pipe x := by
      unfold advect3R
      refine Finset.sum_congr rfl fun k _ => ?_
      have hev : (fun y => alongWithin Tmax Tdirection R_f (t, y)) =ᶠ[𝓝 x] rt_pipe := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using hRt_eq y hy
      rw [partial3_germ hev k]
    rw [h1eq, h2eq]
  obtain ⟨hr_inf, _, _, _, hr_d1_L4, _, _⟩ := liftDisk_pipe_bounds hL hφr_sm
  obtain ⟨_, hrt_L2, _, hrt_d1_L2, _, _, _⟩ := liftDisk_pipe_bounds hL hφrt_sm
  have ht1 := advect_L2_le_L2_Linf (mul_nonneg hl2_nn hN_nn) (mul_nonneg hcA_nn hW_nn)
    hrt_L2.1 (hrt_L2.2.trans (mul_le_mul_of_nonneg_left (hφrt_L2.trans_le hmt_L2_le) hl2_nn))
    hv_d1_Linf_m hv_d1_Linf_W
  have ht2 := advect_L2_le_Linf_L2 (by positivity) hI_nn
    (pipe_memLp_of_contOn 2 (liftDisk_smooth hφr_sm).continuousOn).aestronglyMeasurable
    (hr_inf.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_left (hφr_H2.trans_le hD) (by norm_num)))
    hvt_d1_L2
  have ht3 := advect_L2_le_L4_L4 (by positivity) (by positivity) hvt_L4_m
    (show normLpPipe Lz 4 vt ≤ c4 * (Lz + 1) * I_v from hvt_L4_bd)
    (fun k => ⟨(hr_d1_L4 k).1, (hr_d1_L4 k).2.trans
      (mul_le_mul_of_nonneg_left (hφr_H2.trans_le hD) (by positivity))⟩)
  have ht4 := advect_L2_le_Linf_L2 hA_nn (mul_nonneg hl2_nn hNv_nn) hv_m hv_ae_A
    (fun k => ⟨(hrt_d1_L2 k).1, (hrt_d1_L2 k).2.trans
      (mul_le_mul_of_nonneg_left (hφrt_G.trans hmt_G_eq).le hl2_nn)⟩)
  rw [normL2Pipe_congr_ae hae]
  have hsum := (pipe_L2_add_le (ht1.1.add ht2.1) (ht3.1.add ht4.1)).trans
    (add_le_add ((pipe_L2_add_le ht1.1 ht2.1).trans (add_le_add ht1.2 ht2.2))
      ((pipe_L2_add_le ht3.1 ht4.1).trans (add_le_add ht3.2 ht4.2)))
  have hC_DI : 300 + 21 * c4 * (Lz + 1) * l4 ≤ C := by
    have h1 : 0 ≤ 9 * c4 ^ 2 + 9 * cA * (1 + l2) + 3 * l2 := by positivity
    have h2 : 0 ≤ c4 * (Lz + 1) * l4 := by positivity
    linarith only [hC_raw, h1, h2]
  have hC_NW : 3 * cA * l2 ≤ C := by
    have h1 : 3 * cA * l2 ≤ 4 * (9 * cA * (1 + l2)) := by nlinarith [hcA_nn, hl2_nn]
    have h2 : 0 ≤ 300 + 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 3 * l2 := by positivity
    linarith only [hC_raw, h1, h2]
  have hC_AN : 3 * l2 ≤ C := by
    have h1 : 0 ≤ 300 + 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) := by positivity
    linarith only [hC_raw, h1, hl2_nn]
  calc normL2Pipe Lz (fun x => (advect3R rt_pipe (w t) x + advect3R r_pipe vt x) +
          (advect3R vt r_pipe x + advect3R (w t) rt_pipe x))
      ≤ (3 * (l2 * N) * (cA * W_v) + 3 * (100 * D) * I_v) +
        (3 * (c4 * (Lz + 1) * I_v) * (7 * l4 * D) + 3 * A * (l2 * N_v)) := hsum
    _ = (300 + 21 * c4 * (Lz + 1) * l4) * (D * I_v) + (3 * cA * l2) * (N * W_v) +
        (3 * l2) * (A * N_v) := by ring
    _ ≤ C * (D * I_v) + C * (N * W_v) + C * (A * N_v) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hC_DI (mul_nonneg hD_nn hI_nn))
          (mul_le_mul_of_nonneg_right hC_NW (mul_nonneg hN_nn hW_nn)))
          (mul_le_mul_of_nonneg_right hC_AN (mul_nonneg hA_nn hNv_nn))
    _ = C * (D * I_v + N * W_v + A * N_v) := by ring

private def upperJetK (Lz : ℝ) : ℝ :=
  let c4 := pipeL4Const Lz
  let cA := pipeAgmonNoWallConst Lz
  let l4 := Lz ^ (1 / 4 : ℝ)
  let l2 := Lz ^ (1 / 2 : ℝ)
  300 + 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) + 3 * l2

private lemma upperProducts_const_ineqs {Lz C : ℝ} (hL : 0 < Lz) (hC : upperProductsConst Lz ≤ C) :
    0 ≤ upperJetK Lz ∧ 4 * upperJetK Lz ≤ C ∧ 3 + 9 * pipeL4Const Lz ^ 2 ≤ upperJetK Lz ∧
    300 + 63 * pipeL4Const Lz * Lz ^ (1 / 4 : ℝ) +
      9 * pipeAgmonNoWallConst Lz * Lz ^ (1 / 2 : ℝ) + 3 * Lz ^ (1 / 2 : ℝ) ≤ upperJetK Lz ∧
    3 ≤ C ∧ 300 + 21 * pipeL4Const Lz * Lz ^ (1 / 4 : ℝ) ≤ C := by
  set c4 := pipeL4Const Lz
  set cA := pipeAgmonNoWallConst Lz
  set l4 := Lz ^ (1 / 4 : ℝ)
  set l2 := Lz ^ (1 / 2 : ℝ)
  have hc4_nn : 0 ≤ c4 := (pipeL4Const_pos hL).le
  have hcA_nn : 0 ≤ cA := (pipeAgmonNoWallConst_pos hL).le
  have hl4_nn : 0 ≤ l4 := Real.rpow_nonneg hL.le _
  have hl2_nn : 0 ≤ l2 := Real.rpow_nonneg hL.le _
  have hC_raw : 4 * upperJetK Lz ≤ C := (le_max_right _ _).trans hC
  have hK_nn : 0 ≤ upperJetK Lz := by unfold upperJetK; dsimp only; positivity
  refine ⟨hK_nn, hC_raw, ?_, ?_, ?_, ?_⟩
  · unfold upperJetK; dsimp only
    have : 0 ≤ 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) + 3 * l2 := by positivity
    linarith only [this]
  · unfold upperJetK; dsimp only
    have h1 : 63 * c4 * l4 ≤ 63 * c4 * (Lz + 1) * l4 := by
      have : 0 ≤ 63 * c4 * Lz * l4 := by positivity
      nlinarith only [this]
    have h2 : 9 * cA * l2 ≤ 9 * cA * (1 + l2) := by nlinarith [hcA_nn]
    have h3 : 0 ≤ 9 * c4 ^ 2 := by positivity
    linarith only [h1, h2, h3]
  · unfold upperJetK at hC_raw; dsimp only at hC_raw
    have : 0 ≤ 9 * c4 ^ 2 + 63 * c4 * (Lz + 1) * l4 + 9 * cA * (1 + l2) + 3 * l2 := by positivity
    linarith only [hC_raw, this]
  · unfold upperJetK at hC_raw; dsimp only at hC_raw
    have h1 : 21 * c4 * l4 ≤ 63 * c4 * (Lz + 1) * l4 := by
      have ha : 0 ≤ c4 * Lz * l4 := by positivity
      have hb : 0 ≤ c4 * l4 := by positivity
      nlinarith only [ha, hb]
    have h2 : 0 ≤ 9 * c4 ^ 2 + 9 * cA * (1 + l2) + 3 * l2 := by positivity
    have h3 : 0 ≤ 63 * c4 * (Lz + 1) * l4 := by positivity
    linarith only [hC_raw, h1, h2, h3]

private lemma p_slice_spatial {Lz ν μ Tmax t C A B L : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hμ : 0 ≤ μ) (hC : upperProductsConst Lz ≤ C)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hL_nn : 0 ≤ L)
    (hA : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A)
    (hLbd : normH1Pipe Lz (fluctuation Lz μ t (u t)) ≤ L)
    (hB : normGradL2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
      normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) ≤ B) :
    normL2Pipe Lz (jetField (weightedSelf Lz μ u t) none) ≤ C * A * L ∧
    ∀ k : JetIndex, normL2Pipe Lz (jetField (weightedSelf Lz μ u t) k) ≤
      upperJetK Lz * (A * normH3Pipe Lz (fluctuation Lz μ t (u t)) +
        B * (normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
          normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ))) := by
  have hv_sm : ContDiffOn ℝ ∞ (fluctuation Lz μ t (u t)) closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hv_per : ∀ x ∈ PipeOpen, fluctuation Lz μ t (u t) (shiftZ Lz x) = fluctuation Lz μ t (u t) x :=
    fun x _ => by unfold fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
  obtain ⟨_, _, hK_p, _, hC_p0, _⟩ := upperProducts_const_ineqs hL hC
  have hG_nn : 0 ≤ normH3Pipe Lz (fluctuation Lz μ t (u t)) := Real.sqrt_nonneg _
  have hJ_nn : 0 ≤ normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
      normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  obtain ⟨hp_none, hp_jet⟩ := weightedSelf_slice_bounds (μ := μ) (t := t) hL hμ ht.1.le
    hA_nn hB_nn hL_nn hG_nn hJ_nn hv_sm hv_per hA
    ((normGradL2Pipe_le_normH1Pipe _).trans hLbd) hB le_rfl le_rfl
  refine ⟨hp_none.trans ?_, fun k => (hp_jet k).trans (mul_le_mul_of_nonneg_right hK_p (by positivity))⟩
  have : 0 ≤ A * L := mul_nonneg hA_nn hL_nn
  nlinarith only [hC_p0, this]

private lemma q_slice_spatial {Lz ν μ c0 Tmax t C A Z L : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hc0 : 0 < c0) (hC : upperProductsConst Lz ≤ C)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hA_nn : 0 ≤ A) (hZ_nn : 0 ≤ Z) (hL_nn : 0 ≤ L)
    (hA : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A)
    (hLbd : normH1Pipe Lz (fluctuation Lz μ t (u t)) ≤ L)
    (hZ : normH2Disk (zeroModeAxial Lz (u t)) ≤ Z) :
    normL2Pipe Lz (jetField (meanCross Lz μ u (streakField Lz u) t) none) ≤ C * Z * L ∧
    ∀ k : JetIndex, normL2Pipe Lz (jetField (meanCross Lz μ u (streakField Lz u) t) k) ≤
      upperJetK Lz * (Z * (normH3Pipe Lz (fluctuation Lz μ t (u t)) +
        normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
          normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) +
        normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
          normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
        A * (Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t)))) := by
  let w := fluctuation Lz μ t (u t)
  change normL2Pipe Lz (jetField (meanCross Lz μ u (streakField Lz u) t) none) ≤ C * Z * L ∧
    ∀ k : JetIndex, normL2Pipe Lz (jetField (meanCross Lz μ u (streakField Lz u) t) k) ≤
      upperJetK Lz * (Z * (normH3Pipe Lz w +
        normH2Pipe Lz w ^ (1 / 4 : ℝ) * normH3Pipe Lz w ^ (3 / 4 : ℝ) +
        normH2Pipe Lz w ^ (1 / 2 : ℝ) * normH3Pipe Lz w ^ (1 / 2 : ℝ)) +
        A * (Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))))
  have hv_sm : ContDiffOn ℝ ∞ w closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hv_per : ∀ x ∈ PipeOpen, w (shiftZ Lz x) = w x :=
    fun x _ => by unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
  obtain ⟨_, hMz_sm, _⟩ := disk_mean_smooth hL hs
  have hb_sm : ContDiffOn ℝ ∞ (zeroModeAxial Lz (u t)) ClosedDisk :=
    hMz_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  obtain ⟨hφz_sm, _, _, _, hφz_H2, hφz_H3⟩ := isometry_disk_norms embedAxialIso hb_sm
  have hstreak_eq : streakField Lz u t = liftDisk (fun y => embedAxialIso (zeroModeAxial Lz (u t) y)) := by
    funext x; ext c; fin_cases c <;>
      simp [streakField, rollField, liftDisk, embedAxialIso, zeroModeAxial, axialMeanR,
        mkSpace3, mkSpace2]
  have he1 : (1 : ℝ) ≤ Real.exp (c0 * ν * t) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg hc0.le hν.le) ht.1.le)
  have hG_nn : 0 ≤ normH3Pipe Lz w := Real.sqrt_nonneg _
  have hJ_nn : 0 ≤ normH2Pipe Lz w ^ (1 / 4 : ℝ) * normH3Pipe Lz w ^ (3 / 4 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hW_nn : 0 ≤ normH2Pipe Lz w ^ (1 / 2 : ℝ) * normH3Pipe Lz w ^ (1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hZ3_nn : 0 ≤ Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t)) :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  obtain ⟨_, _, _, hK_qs, _, hC_qs0⟩ := upperProducts_const_ineqs hL hC
  obtain ⟨hq_none, hq_jet⟩ := meanCross_slice_bounds hL hA_nn hL_nn hG_nn hJ_nn hW_nn
    hZ_nn hZ3_nn hv_sm hv_per hA hLbd le_rfl le_rfl le_rfl
    hφz_sm (hφz_H2.trans_le hZ) (hφz_H3.trans_le (le_mul_of_one_le_left (Real.sqrt_nonneg _) he1))
  constructor
  · change normL2Pipe Lz (jetField (fun x => advect3R (streakField Lz u t) w x +
        advect3R w (streakField Lz u t) x) none) ≤ _
    rw [hstreak_eq]
    exact hq_none.trans (by
      have : 0 ≤ Z * L := mul_nonneg hZ_nn hL_nn
      nlinarith only [hC_qs0, this])
  · intro k
    change normL2Pipe Lz (jetField (fun x => advect3R (streakField Lz u t) w x +
        advect3R w (streakField Lz u t) x) k) ≤ _
    rw [hstreak_eq]
    exact (hq_jet k).trans (mul_le_mul_of_nonneg_right hK_qs (by positivity))

private lemma s_slice_spatial {Lz ν μ c0 Tmax t C A D L : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hc0 : 0 < c0) (hC : upperProductsConst Lz ≤ C)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hA_nn : 0 ≤ A) (hD_nn : 0 ≤ D) (hL_nn : 0 ≤ L)
    (hA : normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A)
    (hLbd : normH1Pipe Lz (fluctuation Lz μ t (u t)) ≤ L)
    (hD : normH2Disk (zeroModeHoriz Lz (u t)) ≤ D) :
    normL2Pipe Lz (jetField (meanCross Lz μ u (rollField Lz u) t) none) ≤ C * D * L ∧
    ∀ k : JetIndex, normL2Pipe Lz (jetField (meanCross Lz μ u (rollField Lz u) t) k) ≤
      upperJetK Lz * (D * (normH3Pipe Lz (fluctuation Lz μ t (u t)) +
        normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
          normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) +
        normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
          normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
        A * (Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t)))) := by
  let w := fluctuation Lz μ t (u t)
  change normL2Pipe Lz (jetField (meanCross Lz μ u (rollField Lz u) t) none) ≤ C * D * L ∧
    ∀ k : JetIndex, normL2Pipe Lz (jetField (meanCross Lz μ u (rollField Lz u) t) k) ≤
      upperJetK Lz * (D * (normH3Pipe Lz w +
        normH2Pipe Lz w ^ (1 / 4 : ℝ) * normH3Pipe Lz w ^ (3 / 4 : ℝ) +
        normH2Pipe Lz w ^ (1 / 2 : ℝ) * normH3Pipe Lz w ^ (1 / 2 : ℝ)) +
        A * (Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t))))
  have hv_sm : ContDiffOn ℝ ∞ w closedPipe :=
    (fluctuation_closed_smooth hL.le μ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hv_per : ∀ x ∈ PipeOpen, w (shiftZ Lz x) = w x :=
    fun x _ => by unfold w fluctuation nonZeroAxialR; rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]; rfl
  obtain ⟨hMh_sm, _, _⟩ := disk_mean_smooth hL hs
  have hm_sm : ContDiffOn ℝ ∞ (zeroModeHoriz Lz (u t)) ClosedDisk :=
    hMh_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  obtain ⟨hφr_sm, _, _, _, hφr_H2, hφr_H3⟩ := isometry_disk_norms embedHorizIso hm_sm
  have hroll_eq : rollField Lz u t = liftDisk (fun y => embedHorizIso (zeroModeHoriz Lz (u t) y)) := by
    funext x; ext c; fin_cases c <;>
      simp [rollField, liftDisk, embedHorizIso, zeroModeHoriz, axialMeanR, mkSpace3, mkSpace2]
  have he1 : (1 : ℝ) ≤ Real.exp (c0 * ν * t) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg hc0.le hν.le) ht.1.le)
  have hG_nn : 0 ≤ normH3Pipe Lz w := Real.sqrt_nonneg _
  have hJ_nn : 0 ≤ normH2Pipe Lz w ^ (1 / 4 : ℝ) * normH3Pipe Lz w ^ (3 / 4 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hW_nn : 0 ≤ normH2Pipe Lz w ^ (1 / 2 : ℝ) * normH3Pipe Lz w ^ (1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hR3_nn : 0 ≤ Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t)) :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  obtain ⟨_, _, _, hK_qs, _, hC_qs0⟩ := upperProducts_const_ineqs hL hC
  obtain ⟨hs_none, hs_jet⟩ := meanCross_slice_bounds hL hA_nn hL_nn hG_nn hJ_nn hW_nn
    hD_nn hR3_nn hv_sm hv_per hA hLbd le_rfl le_rfl le_rfl
    hφr_sm (hφr_H2.trans_le hD) (hφr_H3.trans_le (le_mul_of_one_le_left (Real.sqrt_nonneg _) he1))
  constructor
  · change normL2Pipe Lz (jetField (fun x => advect3R (rollField Lz u t) w x +
        advect3R w (rollField Lz u t) x) none) ≤ _
    rw [hroll_eq]
    exact hs_none.trans (by
      have : 0 ≤ D * L := mul_nonneg hD_nn hL_nn
      nlinarith only [hC_qs0, this])
  · intro k
    change normL2Pipe Lz (jetField (fun x => advect3R (rollField Lz u t) w x +
        advect3R w (rollField Lz u t) x) k) ≤ _
    rw [hroll_eq]
    exact (hs_jet k).trans (mul_le_mul_of_nonneg_right hK_qs (by positivity))

private lemma closedTube_jet_memLp {Lz Tmax t : ℝ} {f0 : RealFlow} {W0 : Field}
    (hW0 : ContDiffOn ℝ ∞ W0 (closedTube Tmax)) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (he0 : ∀ t' ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen, f0 t' x = W0 (t', x)) (k : JetIndex) :
    MemLp (jetField (f0 t) k) 2 (pipeMeasure Lz) := by
  have hWo := hW0.mono (tube_sub_closedTube Tmax)
  rcases k with _ | ⟨i, _ | j⟩
  · refine (pipe_memLp_of_contOn 2
      (hW0.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx => ⟨ht, hx⟩)).ae_eq ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using (he0 t ht x hx.1).symm
  · refine (pipe_memLp_of_contOn 2
      ((alongWithin_smooth hW0 (axisDir i)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)).ae_eq ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hft : f0 t =ᶠ[𝓝 x] timeSlice W0 t := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using he0 t ht y hy
    change alongWithin Tmax (axisDir i) W0 (t, x) = partial3 i (f0 t) x
    rw [partial3_germ hft i, axis_slice hWo (p := (t, x)) ⟨ht, hx.1⟩ i,
      alongWithin_eq_along (p := (t, x)) ⟨ht, hx.1⟩]
  · refine (pipe_memLp_of_contOn 2
      ((alongWithin_smooth (alongWithin_smooth hW0 (axisDir j)) (axisDir i)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)).ae_eq ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have h1 : ∀ y ∈ PipeOpen, partial3 j (f0 t) y = alongWithin Tmax (axisDir j) W0 (t, y) := by
      intro y hy
      have hfy : f0 t =ᶠ[𝓝 y] timeSlice W0 t := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hy] with z hz using he0 t ht z hz
      rw [partial3_germ hfy j, axis_slice hWo (p := (t, y)) ⟨ht, hy⟩ j,
        alongWithin_eq_along (p := (t, y)) ⟨ht, hy⟩]
    have hev : partial3 j (f0 t) =ᶠ[𝓝 x] timeSlice (alongWithin Tmax (axisDir j) W0) t := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using h1 y hy
    change alongWithin Tmax (axisDir i) (alongWithin Tmax (axisDir j) W0) (t, x) =
      partial3 i (partial3 j (f0 t)) x
    rw [partial3_germ hev i,
      axis_slice ((alongWithin_smooth hW0 (axisDir j)).mono (tube_sub_closedTube Tmax))
        (p := (t, x)) ⟨ht, hx.1⟩ i,
      alongWithin_eq_along (p := (t, x)) ⟨ht, hx.1⟩]

private lemma closedTube_dt_memLp {Lz Tmax t : ℝ} {f0 : RealFlow} {W0 : Field}
    (hW0 : ContDiffOn ℝ ∞ W0 (closedTube Tmax)) (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (he0 : ∀ t' ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen, f0 t' x = W0 (t', x)) :
    MemLp (fun x => deriv (fun s => f0 s x) t) 2 (pipeMeasure Lz) := by
  refine (pipe_memLp_of_contOn 2
    ((alongWithin_smooth hW0 Tdirection).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)).ae_eq ?_
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  have hev : (fun s => f0 s x) =ᶠ[𝓝 t] fun s => W0 (s, x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs' using he0 s hs' x hx.1
  rw [hev.deriv_eq, (closedTube_hasDerivAt_time' hW0 ht (open_sub_closed hx.1)).deriv]
  rfl

private lemma forcing_jet_le_sum {Lz ν μ Tmax t : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax)
    {W_p W_q W_s : Field}
    (hW_p : ContDiffOn ℝ ∞ W_p (closedTube Tmax))
    (hW_q : ContDiffOn ℝ ∞ W_q (closedTube Tmax))
    (hW_s : ContDiffOn ℝ ∞ W_s (closedTube Tmax))
    (heq_p : ∀ t' ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen, weightedSelf Lz μ u t' x = W_p (t', x))
    (heq_q : ∀ t' ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen,
      meanCross Lz μ u (streakField Lz u) t' x = W_q (t', x))
    (heq_s : ∀ t' ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen,
      meanCross Lz μ u (rollField Lz u) t' x = W_s (t', x))
    (k : JetIndex) :
    normL2Pipe Lz (jetField (forcingField Lz μ u t) k) ≤
      normL2Pipe Lz (jetField (weightedSelf Lz μ u t) k) +
      normL2Pipe Lz (jetField (meanCross Lz μ u (streakField Lz u) t) k) +
      normL2Pipe Lz (jetField (meanCross Lz μ u (rollField Lz u) t) k) := by
  have hu_o : JointSmooth Tmax u :=
    hs.2.2.2.2.2.2.1.1.mono (Set.prod_mono Subset.rfl open_sub_closed)
  obtain ⟨hpa, hpb, hpc⟩ := smooth_products Lz μ hu_o
  have hper := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.1
  have htot_eq : jetField (forcingField Lz μ u t) k =ᵐ[pipeMeasure Lz]
      nonZeroAxialR Lz (fun x => jetField (weightedSelf Lz μ u t) k x +
        jetField (meanCross Lz μ u (streakField Lz u) t) k x +
        jetField (meanCross Lz μ u (rollField Lz u) t) k x) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [forcing_jet hL hu_o hper ht hx.1 k]
    have heq_j (y : Space3) (hy : y ∈ PipeOpen) :
        jetField (totalProduct Lz μ u t) k y =
          jetField (weightedSelf Lz μ u t) k y +
          jetField (meanCross Lz μ u (streakField Lz u) t) k y +
          jetField (meanCross Lz μ u (rollField Lz u) t) k y :=
      (jet_sum ((hpa.add hpb).spatial ht) (hpc.spatial ht) hy k).trans
        (congrArg (· + _) (jet_sum (hpa.spatial ht) (hpb.spatial ht) hy k))
    unfold nonZeroAxialR axialMeanR
    rw [heq_j x hx.1]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioo fun z _ => heq_j _ hx.1
  have hmp := closedTube_jet_memLp (Lz := Lz) hW_p ht heq_p k
  have hmq := closedTube_jet_memLp (Lz := Lz) hW_q ht heq_q k
  have hms := closedTube_jet_memLp (Lz := Lz) hW_s ht heq_s k
  have hsum_m : MemLp (fun x => jetField (weightedSelf Lz μ u t) k x +
      jetField (meanCross Lz μ u (streakField Lz u) t) k x +
      jetField (meanCross Lz μ u (rollField Lz u) t) k x) 2 (pipeMeasure Lz) :=
    (hmp.add hmq).add hms
  rw [normL2Pipe_congr_ae htot_eq]
  exact (nonZeroAxialR_memLp_and_norm_le hL hsum_m).2.trans (pipe_L2_add3_le hmp hmq hms)

private lemma forcing_dt_le_sum {Lz ν μ Tmax t : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax)
    {W_p W_q W_s : Field}
    (hW_p : ContDiffOn ℝ ∞ W_p (closedTube Tmax))
    (hW_q : ContDiffOn ℝ ∞ W_q (closedTube Tmax))
    (hW_s : ContDiffOn ℝ ∞ W_s (closedTube Tmax))
    (heq_p : ∀ t' ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen, weightedSelf Lz μ u t' x = W_p (t', x))
    (heq_q : ∀ t' ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen,
      meanCross Lz μ u (streakField Lz u) t' x = W_q (t', x))
    (heq_s : ∀ t' ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen,
      meanCross Lz μ u (rollField Lz u) t' x = W_s (t', x)) :
    normL2Pipe Lz (fun x => deriv (fun s => forcingField Lz μ u s x) t) ≤
      normL2Pipe Lz (fun x => deriv (fun s => weightedSelf Lz μ u s x) t) +
      normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (streakField Lz u) s x) t) +
      normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (rollField Lz u) s x) t) := by
  have hu_o : JointSmooth Tmax u :=
    hs.2.2.2.2.2.2.1.1.mono (Set.prod_mono Subset.rfl open_sub_closed)
  obtain ⟨hpa, hpb, hpc⟩ := smooth_products Lz μ hu_o
  have htot_eq : (fun x => deriv (fun s => forcingField Lz μ u s x) t) =ᵐ[pipeMeasure Lz]
      nonZeroAxialR Lz (fun x => deriv (fun s => weightedSelf Lz μ u s x) t +
        deriv (fun s => meanCross Lz μ u (streakField Lz u) s x) t +
        deriv (fun s => meanCross Lz μ u (rollField Lz u) s x) t) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    change timeField (forcingField Lz μ u) t x = _
    rw [forcing_time hL hu_o ht hx.1]
    have heq_t (y : Space3) (hy : y ∈ PipeOpen) :
        timeField (totalProduct Lz μ u) t y =
          deriv (fun s => weightedSelf Lz μ u s y) t +
          deriv (fun s => meanCross Lz μ u (streakField Lz u) s y) t +
          deriv (fun s => meanCross Lz μ u (rollField Lz u) s y) t :=
      (time_sum (hpa.add hpb) hpc ht hy).trans
        (congrArg (· + _) (time_sum hpa hpb ht hy))
    unfold nonZeroAxialR axialMeanR
    rw [heq_t x hx.1]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioo fun z _ => heq_t _ hx.1
  have hmp := closedTube_dt_memLp (Lz := Lz) hW_p ht heq_p
  have hmq := closedTube_dt_memLp (Lz := Lz) hW_q ht heq_q
  have hms := closedTube_dt_memLp (Lz := Lz) hW_s ht heq_s
  have hsum_m : MemLp (fun x => deriv (fun s => weightedSelf Lz μ u s x) t +
      deriv (fun s => meanCross Lz μ u (streakField Lz u) s x) t +
      deriv (fun s => meanCross Lz μ u (rollField Lz u) s x) t) 2 (pipeMeasure Lz) :=
    (hmp.add hmq).add hms
  rw [normL2Pipe_congr_ae htot_eq]
  exact (nonZeroAxialR_memLp_and_norm_le hL hsum_m).2.trans (pipe_L2_add3_le hmp hmq hms)

/-! ## 7. Main Theorem: `build_upper_products` -/

/-- Builds the four `TimeL2` jet/time-derivative slice pairs `(p, dp)`, `(q, dq)`, `(s, ds)`, `(F, dF)`. -/
private lemma build_all_jetSlices
    {Lz ν μ c0 Tmax T C A B D Z N T_dt : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hG_mem : MemLp (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T)))
    (hH3_mem : MemLp (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T)))
    (hJ_mem : MemLp (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
      normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ)) 2 (volume.restrict (Ioo 0 T)))
    (hW_mem : MemLp (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
      normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) 2 (volume.restrict (Ioo 0 T)))
    (hdtW_grad_mem : MemLp (fun t => normGradL2Pipe Lz
      (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) 2 (volume.restrict (Ioo 0 T)))
    (hmt_grad_mem : MemLp (fun t => normGradL2Disk
      (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hbt_mem : MemLp (fun t => normH1Disk
      (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hwh3_mem : MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t))) 2
      (volume.restrict (Ioo 0 T)))
    (hZ_H3_mem : MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) 2
      (volume.restrict (Ioo 0 T)))
    (hp_sp : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k : JetIndex,
      normL2Pipe Lz (jetField (weightedSelf Lz μ u t) k) ≤
        upperJetK Lz * (A * normH3Pipe Lz (fluctuation Lz μ t (u t)) +
          B * (normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ))))
    (hq_sp : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k : JetIndex,
      normL2Pipe Lz (jetField (meanCross Lz μ u (streakField Lz u) t) k) ≤
        upperJetK Lz * (Z * (normH3Pipe Lz (fluctuation Lz μ t (u t)) +
          normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) +
          normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
          A * (Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t)))))
    (hs_sp : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k : JetIndex,
      normL2Pipe Lz (jetField (meanCross Lz μ u (rollField Lz u) t) k) ≤
        upperJetK Lz * (D * (normH3Pipe Lz (fluctuation Lz μ t (u t)) +
          normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) +
          normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
          A * (Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t)))))
    (hp_dt : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (fun x => deriv (fun s => weightedSelf Lz μ u s x) t) ≤
        C * (μ * A * normGradL2Pipe Lz (fluctuation Lz μ t (u t)) +
          T_dt * (normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
          A * normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)))
    (hq_dt : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (streakField Lz u) s x) t) ≤
        C * (Z * normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) +
          B * normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t) +
          A * normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)))
    (hs_dt : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (rollField Lz u) s x) t) ≤
        C * (D * normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) +
          N * (normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
          A * normGradL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t))) :
    ∃ (p q s F : TimeL2 (PipeJet Lz)) (dp dq ds dF : TimeL2 (PipeSlice Lz)),
      jetSlices Lz T (forcingField Lz μ u) F dF ∧
      jetSlices Lz T (weightedSelf Lz μ u) p dp ∧
      jetSlices Lz T (meanCross Lz μ u (streakField Lz u)) q dq ∧
      jetSlices Lz T (meanCross Lz μ u (rollField Lz u)) s ds := by
  let w : RealFlow := fun t => fluctuation Lz μ t (u t)
  let U_f : Field := fun q => u q.1 q.2
  have hU_f : ContDiffOn ℝ ∞ U_f (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  let M_f : Field := fun q => axialMeanR Lz (u q.1) q.2
  have hM_f : ContDiffOn ℝ ∞ M_f (closedTube Tmax) := mean_closed_smooth hL.le hU_f
  let V_f : Field := fun q => w q.1 q.2
  have hV_f : ContDiffOn ℝ ∞ V_f (closedTube Tmax) := fluctuation_closed_smooth hL.le μ hU_f
  let R_f : Field := fun q => horizontalPart (M_f q)
  have hR_f : ContDiffOn ℝ ∞ R_f (closedTube Tmax) :=
    horizontalPart.contDiff.comp_contDiffOn hM_f
  let Z_f : Field := fun q => M_f q - R_f q
  have hZ_f : ContDiffOn ℝ ∞ Z_f (closedTube Tmax) := hM_f.sub hR_f
  let W_p : Field := fun q => Real.exp (-(μ * q.1)) • advClosed Tmax V_f V_f q
  have hW_p : ContDiffOn ℝ ∞ W_p (closedTube Tmax) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst).neg).contDiffOn).smul
      (advClosed_smooth hV_f hV_f)
  let W_q : Field := fun q => advClosed Tmax Z_f V_f q + advClosed Tmax V_f Z_f q
  have hW_q : ContDiffOn ℝ ∞ W_q (closedTube Tmax) :=
    (advClosed_smooth hZ_f hV_f).add (advClosed_smooth hV_f hZ_f)
  let W_s : Field := fun q => advClosed Tmax R_f V_f q + advClosed Tmax V_f R_f q
  have hW_s : ContDiffOn ℝ ∞ W_s (closedTube Tmax) :=
    (advClosed_smooth hR_f hV_f).add (advClosed_smooth hV_f hR_f)
  let W_F : Field := fun q => -forcingWithin Lz μ Tmax u q
  have hW_F : ContDiffOn ℝ ∞ W_F (closedTube Tmax) := (forcingWithin_smooth hL.le hU_f).neg
  have heq_p (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (x : Space3) (hx : x ∈ PipeOpen) :
      weightedSelf Lz μ u t x = W_p (t, x) := by
    dsimp only [weightedSelf, W_p]; congr 1
    exact advClosed_eq V_f V_f hV_f (a := w) (b := w) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ht hx
  have heq_q (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (x : Space3) (hx : x ∈ PipeOpen) :
      meanCross Lz μ u (streakField Lz u) t x = W_q (t, x) := by
    dsimp only [meanCross, W_q]
    rw [advClosed_eq Z_f V_f hV_f (a := streakField Lz u) (b := w) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) ht hx,
      advClosed_eq V_f Z_f hZ_f (a := w) (b := streakField Lz u) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) ht hx]
  have heq_s (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (x : Space3) (hx : x ∈ PipeOpen) :
      meanCross Lz μ u (rollField Lz u) t x = W_s (t, x) := by
    dsimp only [meanCross, W_s]
    rw [advClosed_eq R_f V_f hV_f (a := rollField Lz u) (b := w) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) ht hx,
      advClosed_eq V_f R_f hR_f (a := w) (b := rollField Lz u) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) ht hx]
  have heq_F (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) (x : Space3) (hx : x ∈ PipeOpen) :
      forcingField Lz μ u t x = W_F (t, x) := by
    unfold W_F
    rw [forcingWithin_eq hU_f (p := (t, x)) ⟨ht, hx⟩, neg_neg]
    unfold forcingField nonZeroAxialR weightedConvection fluctuation axialMeanR
    rw [integral_smul, smul_comm, ← smul_sub]; rfl
  have hMj_p_mem := ((hH3_mem.const_mul A).add (hJ_mem.const_mul B)).const_mul (upperJetK Lz)
  have hMj_q_mem := ((((hH3_mem.add hJ_mem).add hW_mem).const_mul Z).add
    (hZ_H3_mem.const_mul A)).const_mul (upperJetK Lz)
  have hMj_s_mem := ((((hH3_mem.add hJ_mem).add hW_mem).const_mul D).add
    (hwh3_mem.const_mul A)).const_mul (upperJetK Lz)
  have hMd_p_mem := (((hG_mem.const_mul (μ * A)).add (hW_mem.const_mul T_dt)).add
    (hdtW_grad_mem.const_mul A)).const_mul C
  have hMd_q_mem := (((hdtW_grad_mem.const_mul Z).add (hbt_mem.const_mul B)).add
    (hbt_mem.const_mul A)).const_mul C
  have hMd_s_mem := (((hdtW_grad_mem.const_mul D).add (hW_mem.const_mul N)).add
    (hmt_grad_mem.const_mul A)).const_mul C
  obtain ⟨p, dp, hp_sl⟩ := build_jetSlices_of_closedTube (Lz := Lz) hT hW_p heq_p
    hMj_p_mem hMd_p_mem
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hp_sp t ht)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hp_dt t ht)
  obtain ⟨q, dq, hq_sl⟩ := build_jetSlices_of_closedTube (Lz := Lz) hT hW_q heq_q
    hMj_q_mem hMd_q_mem
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hq_sp t ht)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hq_dt t ht)
  obtain ⟨s, ds, hs_sl⟩ := build_jetSlices_of_closedTube (Lz := Lz) hT hW_s heq_s
    hMj_s_mem hMd_s_mem
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hs_sp t ht)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hs_dt t ht)
  obtain ⟨F, dF, hF_sl⟩ := build_jetSlices_of_closedTube (Lz := Lz) hT hW_F heq_F
    ((hMj_p_mem.add hMj_q_mem).add hMj_s_mem) ((hMd_p_mem.add hMd_q_mem).add hMd_s_mem)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht k
      exact (forcing_jet_le_sum hL hs ⟨ht.1, ht.2.trans hT.2⟩ hW_p hW_q hW_s heq_p heq_q heq_s k).trans
        (add_le_add (add_le_add (hp_sp t ht k) (hq_sp t ht k)) (hs_sp t ht k)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (forcing_dt_le_sum hL hs ⟨ht.1, ht.2.trans hT.2⟩ hW_p hW_q hW_s heq_p heq_q heq_s).trans
        (add_le_add (add_le_add (hp_dt t ht) (hq_dt t ht)) (hs_dt t ht)))
  exact ⟨p, q, s, F, dp, dq, ds, dF, hF_sl, hp_sl, hq_sl, hs_sl⟩

private lemma real_norm_eq_of_nonneg {x y : ℝ} (h : x = y) (hy : 0 ≤ y) : ‖x‖ = y := by
  rw [h, Real.norm_of_nonneg hy]

private lemma ae_jet_bound {Lz T C : ℝ} {f : RealFlow}
    {p : TimeL2 (PipeJet Lz)} {dp : TimeL2 (PipeSlice Lz)}
    {M_sig M_val : ℝ → ℝ}
    (hC_nn : 0 ≤ C) (hK_nn : 0 ≤ upperJetK Lz) (hK4 : 4 * upperJetK Lz ≤ C)
    (hp_sl : jetSlices Lz T f p dp)
    (hM_sig_nn : ∀ t, 0 ≤ M_sig t)
    (hM_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → M_sig t = M_val t)
    (hsp : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k : JetIndex,
      normL2Pipe Lz (jetField (f t) k) ≤ upperJetK Lz * M_val t) :
    ∀ᵐ t : ℝ, ‖p t‖ ≤ C * M_sig t := by
  filter_upwards [hp_sl, hM_ae] with t hpt hMt
  by_cases ht : t ∈ Ioo (0 : ℝ) T
  · rw [ite_eq_left ht] at hpt
    have hMv_nn : 0 ≤ M_val t := by rw [← hMt ht]; exact hM_sig_nn t
    rw [hMt ht]
    refine (pipeJet_norm_le_four_mul (M := upperJetK Lz * M_val t)
      (mul_nonneg hK_nn hMv_nn) fun k => ?_).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK4 hMv_nn)
    rw [Lp.norm_def]; change normL2Pipe Lz (p t k) ≤ _
    rw [normL2Pipe_congr_ae (hpt.1 k)]; exact hsp t ht k
  · rw [ite_eq_right ht] at hpt; rw [hpt.1, norm_zero]
    exact mul_nonneg hC_nn (hM_sig_nn t)

private lemma ae_dt_bound {Lz T C : ℝ} {f : RealFlow}
    {p : TimeL2 (PipeJet Lz)} {dp : TimeL2 (PipeSlice Lz)}
    {M_sig M_val : ℝ → ℝ}
    (hC_nn : 0 ≤ C) (hp_sl : jetSlices Lz T f p dp)
    (hM_sig_nn : ∀ t, 0 ≤ M_sig t)
    (hM_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T → M_sig t = M_val t)
    (hdt : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (fun x => deriv (fun s => f s x) t) ≤ C * M_val t) :
    ∀ᵐ t : ℝ, ‖dp t‖ ≤ C * M_sig t := by
  filter_upwards [hp_sl, hM_ae] with t hpt hMt
  by_cases ht : t ∈ Ioo (0 : ℝ) T
  · rw [ite_eq_left ht] at hpt
    rw [hMt ht, Lp.norm_def]; change normL2Pipe Lz (dp t) ≤ _
    rw [normL2Pipe_congr_ae hpt.2]; exact hdt t ht
  · rw [ite_eq_right ht] at hpt; rw [hpt.2, norm_zero]
    exact mul_nonneg hC_nn (hM_sig_nn t)

private lemma ae_none_bound {Lz T B : ℝ} {f : RealFlow}
    {p : TimeL2 (PipeJet Lz)} {dp : TimeL2 (PipeSlice Lz)}
    (hB_nn : 0 ≤ B) (hp_sl : jetSlices Lz T f p dp)
    (h0 : ∀ t ∈ Ioo (0 : ℝ) T, normL2Pipe Lz (jetField (f t) none) ≤ B) :
    ∀ᵐ t : ℝ, ‖p t none‖ ≤ B := by
  filter_upwards [hp_sl] with t hpt
  by_cases ht : t ∈ Ioo (0 : ℝ) T
  · rw [ite_eq_left ht] at hpt
    rw [Lp.norm_def]; change normL2Pipe Lz (p t none) ≤ _
    rw [normL2Pipe_congr_ae (hpt.1 none)]; exact h0 t ht
  · rw [ite_eq_right ht] at hpt
    rw [hpt.1, PiLp.zero_apply, norm_zero]; exact hB_nn

private lemma fluct_JW_memLp {Lz ν μ Tmax T : ℝ} {u_in : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hμ : 0 ≤ μ)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo 0 T)) :
    MemLp (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T)) ∧
    MemLp (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T)) ∧
    MemLp (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T)) ∧
    MemLp (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
      normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ)) 2 (volume.restrict (Ioo 0 T)) ∧
    MemLp (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
      normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨hG_mem, hH2_mem, hH3_mem⟩ := high_time_signals_memLp hL hμ hs hT hH3_int
  have h2nn : ∀ t, 0 ≤ normH2Pipe Lz (fluctuation Lz μ t (u t)) := fun _ => normH2Pipe_nonneg Lz _
  have h3nn : ∀ t, 0 ≤ normH3Pipe Lz (fluctuation Lz μ t (u t)) := fun _ => normH3Pipe_nonneg Lz _
  refine ⟨hG_mem, hH2_mem, hH3_mem, ?_, ?_⟩
  · have hq := (quarterTime_bound hH2_mem hH3_mem h2nn h3nn).1
    exact hq.ae_eq (ae_of_all _ fun t => quarterTime_apply h2nn h3nn t)
  · have hg := (geomTime_bound hH2_mem hH3_mem h2nn h3nn).1
    exact hg.ae_eq (ae_of_all _ fun t => by
      dsimp only [geomTime]
      rw [Real.sqrt_mul (h2nn t), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow])

/-- Pure assembly of `UpperProducts` from the 9 scalar signals and 4 jet-slice pairs. -/
private lemma assemble_upper_products
    {Lz ν μ c0 T C A B D G J W R Z U I V N T_dt L : ℝ}
    {u : RealFlow}
    (hC_nn : 0 ≤ C) (hK_nn : 0 ≤ upperJetK Lz) (hK4 : 4 * upperJetK Lz ≤ C)
    (hμ_nn : 0 ≤ μ) (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hD_nn : 0 ≤ D) (hZ_nn : 0 ≤ Z)
    (hN_nn : 0 ≤ N) (hTdt_nn : 0 ≤ T_dt) (hL_nn : 0 ≤ L)
    (hG_mem : MemLp (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T)))
    (hH2_mem : MemLp (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T)))
    (hH3_mem : MemLp (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) 2 (volume.restrict (Ioo 0 T)))
    (hG_eq : timeL2 T (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) = G)
    (hJ_eq : timeL2 T (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) ^ (1 / 4 : ℝ) *
      timeL2 T (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) ^ (3 / 4 : ℝ) = J)
    (hW_eq : timeL2 T (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) ^ (1 / 2 : ℝ) *
      timeL2 T (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) ^ (1 / 2 : ℝ) = W)
    (hR_eq : timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t))) = R)
    (hU_eq : timeL2 T (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t))) = U)
    (hI_eq : timeL2 T (fun t => normGradL2Pipe Lz
      (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) = I)
    (hV_eq : timeL2 T (fun t => normH1Disk
      (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)) = V)
    (hdtW_grad_mem : MemLp (fun t => normGradL2Pipe Lz
      (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) 2 (volume.restrict (Ioo 0 T)))
    (hmt_grad_mem : MemLp (fun t => normGradL2Disk
      (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hmt_grad_bd : timeL2 T (fun t => normGradL2Disk
      (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) ≤ ν ^ (-(1 / 2 : ℝ)) * N)
    (hbt_mem : MemLp (fun t => normH1Disk
      (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hwh3_mem : MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t))) 2
      (volume.restrict (Ioo 0 T)))
    (hZ_H3_mem : MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) 2
      (volume.restrict (Ioo 0 T)))
    (hZ_H3_bd : timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) ≤
      ν ^ (-(1 / 2 : ℝ)) * Z)
    (p q s F : TimeL2 (PipeJet Lz)) (dp dq ds dF : TimeL2 (PipeSlice Lz))
    (hF_sl : jetSlices Lz T (forcingField Lz μ u) F dF)
    (hp_sl : jetSlices Lz T (weightedSelf Lz μ u) p dp)
    (hq_sl : jetSlices Lz T (meanCross Lz μ u (streakField Lz u)) q dq)
    (hs_sl : jetSlices Lz T (meanCross Lz μ u (rollField Lz u)) s ds)
    (hp_sp : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (jetField (weightedSelf Lz μ u t) none) ≤ C * A * L ∧
      ∀ k : JetIndex, normL2Pipe Lz (jetField (weightedSelf Lz μ u t) k) ≤
        upperJetK Lz * (A * normH3Pipe Lz (fluctuation Lz μ t (u t)) +
          B * (normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ))))
    (hq_sp : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (jetField (meanCross Lz μ u (streakField Lz u) t) none) ≤ C * Z * L ∧
      ∀ k : JetIndex, normL2Pipe Lz (jetField (meanCross Lz μ u (streakField Lz u) t) k) ≤
        upperJetK Lz * (Z * (normH3Pipe Lz (fluctuation Lz μ t (u t)) +
          normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) +
          normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
          A * (Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t)))))
    (hs_sp : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (jetField (meanCross Lz μ u (rollField Lz u) t) none) ≤ C * D * L ∧
      ∀ k : JetIndex, normL2Pipe Lz (jetField (meanCross Lz μ u (rollField Lz u) t) k) ≤
        upperJetK Lz * (D * (normH3Pipe Lz (fluctuation Lz μ t (u t)) +
          normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) +
          normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
          A * (Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t)))))
    (hp_dt : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (fun x => deriv (fun s => weightedSelf Lz μ u s x) t) ≤
        C * (μ * A * normGradL2Pipe Lz (fluctuation Lz μ t (u t)) +
          T_dt * (normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
          A * normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)))
    (hq_dt : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (streakField Lz u) s x) t) ≤
        C * (Z * normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) +
          B * normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t) +
          A * normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)))
    (hs_dt : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (fun x => deriv (fun s => meanCross Lz μ u (rollField Lz u) s x) t) ≤
        C * (D * normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) +
          N * (normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
            normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ)) +
          A * normGradL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t))) :
    UpperProducts u T Lz F C ν μ A B D G J W R Z U I V N T_dt L ‖dF‖
      (eLpNormEssSup (fun t => F t none) volume).toReal := by
  obtain ⟨g_sig, j_sig, w_sig, _, hg_n, hj_n, hw_n, _, hgjw_ae⟩ :=
    high_interpolation_signals (fun t => fluctuation Lz μ t (u t)) hG_mem hH2_mem hH3_mem
  obtain ⟨r_sig, hr_n, hr_ae⟩ := extendSignal hwh3_mem
  obtain ⟨z_sig, hz_n, hz_ae⟩ := extendSignal hZ_H3_mem
  obtain ⟨u_sig, hu_n, hu_ae⟩ := extendSignal hG_mem
  obtain ⟨i_sig, hi_n, hi_ae⟩ := extendSignal hdtW_grad_mem
  obtain ⟨v_sig, hv_n, hv_ae⟩ := extendSignal hbt_mem
  obtain ⟨n_sig, hn_n, hn_ae⟩ := extendSignal hmt_grad_mem
  have hgn_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ‖g_sig t‖ = normH3Pipe Lz (fluctuation Lz μ t (u t)) :=
    hgjw_ae.mono fun t h ht => by
      rw [ite_eq_left ht] at h; exact real_norm_eq_of_nonneg h.1 (Real.sqrt_nonneg _)
  have hjn_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ‖j_sig t‖ = normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
        normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) :=
    hgjw_ae.mono fun t h ht => by
      rw [ite_eq_left ht] at h
      exact real_norm_eq_of_nonneg h.2.1 (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  have hwn_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ‖w_sig t‖ = normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) *
        normH3Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 2 : ℝ) :=
    hgjw_ae.mono fun t h ht => by
      rw [ite_eq_left ht] at h
      exact real_norm_eq_of_nonneg h.2.2.1 (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  have hrn_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ‖r_sig t‖ = Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t)) :=
    hr_ae.mono fun t h ht => by
      rw [indicator_of_mem ht] at h
      exact real_norm_eq_of_nonneg h (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  have hzn_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ‖z_sig t‖ = Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t)) :=
    hz_ae.mono fun t h ht => by
      rw [indicator_of_mem ht] at h
      exact real_norm_eq_of_nonneg h (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  have hun_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ‖u_sig t‖ = normGradL2Pipe Lz (fluctuation Lz μ t (u t)) :=
    hu_ae.mono fun t h ht => by
      rw [indicator_of_mem ht] at h; exact real_norm_eq_of_nonneg h (Real.sqrt_nonneg _)
  have hin_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ‖i_sig t‖ = normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) :=
    hi_ae.mono fun t h ht => by
      rw [indicator_of_mem ht] at h; exact real_norm_eq_of_nonneg h (Real.sqrt_nonneg _)
  have hvn_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ‖v_sig t‖ = normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t) :=
    hv_ae.mono fun t h ht => by
      rw [indicator_of_mem ht] at h; exact real_norm_eq_of_nonneg h (Real.sqrt_nonneg _)
  have hnn_ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ‖n_sig t‖ = normGradL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t) :=
    hn_ae.mono fun t h ht => by
      rw [indicator_of_mem ht] at h; exact real_norm_eq_of_nonneg h (Real.sqrt_nonneg _)
  have hb_p : ∀ᵐ t : ℝ, ‖p t‖ ≤ C * (A * ‖g_sig t‖ + B * ‖j_sig t‖) :=
    ae_jet_bound hC_nn hK_nn hK4 hp_sl
      (fun t => add_nonneg (mul_nonneg hA_nn (norm_nonneg _)) (mul_nonneg hB_nn (norm_nonneg _)))
      (by filter_upwards [hgn_ae, hjn_ae] with t h1 h2 ht; rw [h1 ht, h2 ht])
      (fun t ht => (hp_sp t ht).2)
  have hb_q : ∀ᵐ t : ℝ, ‖q t‖ ≤ C * (Z * (‖g_sig t‖ + ‖j_sig t‖ + ‖w_sig t‖) + A * ‖z_sig t‖) :=
    ae_jet_bound hC_nn hK_nn hK4 hq_sl
      (fun t => add_nonneg (mul_nonneg hZ_nn
        (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))
        (mul_nonneg hA_nn (norm_nonneg _)))
      (by filter_upwards [hgn_ae, hjn_ae, hwn_ae, hzn_ae] with t h1 h2 h3 h4 ht; rw [h1 ht, h2 ht, h3 ht, h4 ht])
      (fun t ht => (hq_sp t ht).2)
  have hb_s : ∀ᵐ t : ℝ, ‖s t‖ ≤ C * (D * (‖g_sig t‖ + ‖j_sig t‖ + ‖w_sig t‖) + A * ‖r_sig t‖) :=
    ae_jet_bound hC_nn hK_nn hK4 hs_sl
      (fun t => add_nonneg (mul_nonneg hD_nn
        (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))
        (mul_nonneg hA_nn (norm_nonneg _)))
      (by filter_upwards [hgn_ae, hjn_ae, hwn_ae, hrn_ae] with t h1 h2 h3 h4 ht; rw [h1 ht, h2 ht, h3 ht, h4 ht])
      (fun t ht => (hs_sp t ht).2)
  have hb_dp : ∀ᵐ t : ℝ, ‖dp t‖ ≤ C * (μ * A * ‖u_sig t‖ + T_dt * ‖w_sig t‖ + A * ‖i_sig t‖) :=
    ae_dt_bound hC_nn hp_sl
      (fun t => add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hμ_nn hA_nn) (norm_nonneg _))
        (mul_nonneg hTdt_nn (norm_nonneg _))) (mul_nonneg hA_nn (norm_nonneg _)))
      (by filter_upwards [hun_ae, hwn_ae, hin_ae] with t h1 h2 h3 ht; rw [h1 ht, h2 ht, h3 ht])
      hp_dt
  have hb_dq : ∀ᵐ t : ℝ, ‖dq t‖ ≤ C * (Z * ‖i_sig t‖ + B * ‖v_sig t‖ + A * ‖v_sig t‖) :=
    ae_dt_bound hC_nn hq_sl
      (fun t => add_nonneg (add_nonneg (mul_nonneg hZ_nn (norm_nonneg _))
        (mul_nonneg hB_nn (norm_nonneg _))) (mul_nonneg hA_nn (norm_nonneg _)))
      (by filter_upwards [hin_ae, hvn_ae] with t h1 h2 ht; rw [h1 ht, h2 ht])
      hq_dt
  have hb_ds : ∀ᵐ t : ℝ, ‖ds t‖ ≤ C * (D * ‖i_sig t‖ + N * ‖w_sig t‖ + A * ‖n_sig t‖) :=
    ae_dt_bound hC_nn hs_sl
      (fun t => add_nonneg (add_nonneg (mul_nonneg hD_nn (norm_nonneg _))
        (mul_nonneg hN_nn (norm_nonneg _))) (mul_nonneg hA_nn (norm_nonneg _)))
      (by filter_upwards [hin_ae, hwn_ae, hnn_ae] with t h1 h2 h3 ht; rw [h1 ht, h2 ht, h3 ht])
      hs_dt
  have hb_p0 : ∀ᵐ t : ℝ, ‖p t none‖ ≤ C * A * L :=
    ae_none_bound (mul_nonneg (mul_nonneg hC_nn hA_nn) hL_nn) hp_sl (fun t ht => (hp_sp t ht).1)
  have hb_q0 : ∀ᵐ t : ℝ, ‖q t none‖ ≤ C * Z * L :=
    ae_none_bound (mul_nonneg (mul_nonneg hC_nn hZ_nn) hL_nn) hq_sl (fun t ht => (hq_sp t ht).1)
  have hb_s0 : ∀ᵐ t : ℝ, ‖s t none‖ ≤ C * D * L :=
    ae_none_bound (mul_nonneg (mul_nonneg hC_nn hD_nn) hL_nn) hs_sl (fun t ht => (hs_sp t ht).1)
  exact ⟨g_sig, j_sig, w_sig, r_sig, z_sig, u_sig, i_sig, v_sig, n_sig,
    p, q, s, dp, dq, ds, dF,
    hF_sl, hp_sl, hq_sl, hs_sl,
    (hg_n.trans hG_eq).le, hj_n.trans_eq hJ_eq, hw_n.trans_eq hW_eq, (hr_n.trans hR_eq).le,
    hz_n.trans_le hZ_H3_bd, (hu_n.trans hU_eq).le, (hi_n.trans hI_eq).le, (hv_n.trans hV_eq).le,
    hn_n.trans_le hmt_grad_bd, rfl, rfl,
    hb_p.and (hb_q.and (hb_s.and (hb_dp.and (hb_dq.and hb_ds)))),
    hb_p0.and (hb_q0.and hb_s0)⟩

/-- Parameterized core of `build_upper_products` with opaque scalar bounds to keep the kernel term small. -/
private lemma build_upper_products_aux
    {Lz ν μ c0 Tmax T C A B D G J W R Z U I V N T_dt L : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 < μ) (hc0 : 0 < c0)
    (hC : upperProductsConst Lz ≤ C)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo 0 T))
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hD_nn : 0 ≤ D) (hZ_nn : 0 ≤ Z)
    (hN_nn : 0 ≤ N) (hTdt_nn : 0 ≤ T_dt) (hL_nn : 0 ≤ L)
    (hA_le : ∀ t ∈ Ioo (0 : ℝ) T, normLinfPipe Lz (fluctuation Lz μ t (u t)) ≤ A)
    (hH1_le : ∀ t ∈ Ioo (0 : ℝ) T, normH1Pipe Lz (fluctuation Lz μ t (u t)) ≤ L)
    (hB_le : ∀ t ∈ Ioo (0 : ℝ) T,
      normGradL2Pipe Lz (fluctuation Lz μ t (u t)) ^ (1 / 4 : ℝ) *
        normH2Pipe Lz (fluctuation Lz μ t (u t)) ^ (3 / 4 : ℝ) ≤ B)
    (hD_le : ∀ t ∈ Ioo (0 : ℝ) T, normH2Disk (zeroModeHoriz Lz (u t)) ≤ D)
    (hZ_le : ∀ t ∈ Ioo (0 : ℝ) T, normH2Disk (zeroModeAxial Lz (u t)) ≤ Z)
    (hTdt_le : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t) ≤ T_dt)
    (hmt_sup : ∀ t ∈ Ioo (0 : ℝ) T,
      normL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t) ≤ N)
    (hG_eq : timeL2 T (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) = G)
    (hJ_eq : timeL2 T (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) ^ (1 / 4 : ℝ) *
      timeL2 T (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) ^ (3 / 4 : ℝ) = J)
    (hW_eq : timeL2 T (fun t => normH2Pipe Lz (fluctuation Lz μ t (u t))) ^ (1 / 2 : ℝ) *
      timeL2 T (fun t => normH3Pipe Lz (fluctuation Lz μ t (u t))) ^ (1 / 2 : ℝ) = W)
    (hR_eq : timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t))) = R)
    (hU_eq : timeL2 T (fun t => normGradL2Pipe Lz (fluctuation Lz μ t (u t))) = U)
    (hI_eq : timeL2 T (fun t => normGradL2Pipe Lz
      (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) = I)
    (hV_eq : timeL2 T (fun t => normH1Disk
      (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)) = V)
    (hdtW_grad_mem : MemLp (fun t => normGradL2Pipe Lz
      (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) 2 (volume.restrict (Ioo 0 T)))
    (hmt_grad_mem : MemLp (fun t => normGradL2Disk
      (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hmt_grad_bd : timeL2 T (fun t => normGradL2Disk
      (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) ≤ ν ^ (-(1 / 2 : ℝ)) * N)
    (hbt_mem : MemLp (fun t => normH1Disk
      (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hwh3_mem : MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t))) 2
      (volume.restrict (Ioo 0 T)))
    (hZ_H3_mem : MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) 2
      (volume.restrict (Ioo 0 T)))
    (hZ_H3_bd : timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) ≤
      ν ^ (-(1 / 2 : ℝ)) * Z) :
    ∃ (F : TimeL2 (PipeJet Lz)) (dth hsup : ℝ),
      UpperProducts u T Lz F C ν μ A B D G J W R Z U I V N T_dt L dth hsup := by
  have hC_nn : 0 ≤ C := zero_le_one.trans ((upperProductsConst_ge_one Lz).trans hC)
  obtain ⟨hK_nn, hK4, _, _, _, _⟩ := upperProducts_const_ineqs hL hC
  obtain ⟨hG_mem, hH2_mem, hH3_mem, hJ_mem, hW_mem⟩ := fluct_JW_memLp hL hμ.le hs hT hH3_int
  have hp_sp (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :=
    p_slice_spatial hL hμ.le hC hs ⟨ht.1, ht.2.trans hT.2⟩ hA_nn hB_nn hL_nn
      (hA_le t ht) (hH1_le t ht) (hB_le t ht)
  have hq_sp (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :=
    q_slice_spatial hL hν hc0 hC hs ⟨ht.1, ht.2.trans hT.2⟩ hA_nn hZ_nn hL_nn
      (hA_le t ht) (hH1_le t ht) (hZ_le t ht)
  have hs_sp (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :=
    s_slice_spatial hL hν hc0 hC hs ⟨ht.1, ht.2.trans hT.2⟩ hA_nn hD_nn hL_nn
      (hA_le t ht) (hH1_le t ht) (hD_le t ht)
  have hp_dt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :=
    weightedSelf_dt_bound hL hμ hC hs ⟨ht.1, ht.2.trans hT.2⟩ hA_nn hTdt_nn
      (hA_le t ht) (hTdt_le t ht)
  have hq_dt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :=
    streakCross_dt_bound hL hC hs ⟨ht.1, ht.2.trans hT.2⟩ hA_nn hB_nn hZ_nn
      (hA_le t ht) (hB_le t ht) (hZ_le t ht)
  have hs_dt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :=
    rollCross_dt_bound hL hC hs ⟨ht.1, ht.2.trans hT.2⟩ hA_nn hD_nn hN_nn
      (hA_le t ht) (hD_le t ht) (hmt_sup t ht)
  obtain ⟨p, q, s, F, dp, dq, ds, dF, hF_sl, hp_sl, hq_sl, hs_sl⟩ :=
    build_all_jetSlices (c0 := c0) (ν := ν) hL hs hT hG_mem hH3_mem hJ_mem hW_mem
      hdtW_grad_mem hmt_grad_mem hbt_mem hwh3_mem hZ_H3_mem
      (fun t ht => (hp_sp t ht).2) (fun t ht => (hq_sp t ht).2) (fun t ht => (hs_sp t ht).2)
      hp_dt hq_dt hs_dt
  exact ⟨F, ‖dF‖, (eLpNormEssSup (fun t => F t none) volume).toReal,
    assemble_upper_products hC_nn hK_nn hK4 hμ.le hA_nn hB_nn hD_nn hZ_nn hN_nn hTdt_nn hL_nn
      hG_mem hH2_mem hH3_mem hG_eq hJ_eq hW_eq hR_eq hU_eq hI_eq hV_eq
      hdtW_grad_mem hmt_grad_mem hmt_grad_bd hbt_mem hwh3_mem hZ_H3_mem hZ_H3_bd
      p q s F dp dq ds dF hF_sl hp_sl hq_sl hs_sl hp_sp hq_sp hs_sp hp_dt hq_dt hs_dt⟩

/-- Constructs `F : TimeL2 (PipeJet Lz)` and `(dth, hsup)` satisfying `UpperProducts`
directly from the solution regularity and witness bounds. -/
theorem build_upper_products {Lz ν μ c0 Tmax T C E0h_dt E0z2 : ℝ}
    {u_in : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 < μ) (_hμ1 : μ ≤ 1 / 2)
    (hc0 : 0 < c0) (_hc0μ : c0 * ν ≤ μ)
    (hC : upperProductsConst Lz ≤ C)
    (hs : IsStrongPertNSSolOn Lz ν u_in Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hH2_all : ∀ t, 0 ≤ t → t < Tmax → InH2Pipe Lz (u t))
    (hH2_cont : ∀ t0, 0 ≤ t0 → t0 < Tmax → ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < Tmax → |t - t0| < δ →
      normH2Pipe Lz (fun x => u t x - u t0 x) < ε)
    (hH3_int : IntegrableOn (fun t => normH3Pipe Lz (u t) ^ 2) (Ioo 0 T))
    (hE0h_dt_nn : 0 ≤ E0h_dt) (hE0z2_nn : 0 ≤ E0z2)
    (hdtW_bdd : BddAbove ((fun t => normL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) '' Ioo 0 T))
    (hdtW_grad_mem : MemLp (fun t => normGradL2Pipe Lz (fun x => deriv (fun s => fluctuation Lz μ s (u s) x) t)) 2 (volume.restrict (Ioo 0 T)))
    (hmt_sup : ∀ t ∈ Ioo (0 : ℝ) T, normL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t) ≤ E0h_dt)
    (hmt_grad_mem : MemLp (fun t => normGradL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hmt_grad_bd : timeL2 T (fun t => normGradL2Disk (fun y => deriv (fun s => zeroModeHoriz Lz (u s) y) t)) ≤ ν ^ (-(1 / 2 : ℝ)) * E0h_dt)
    (hbt_mem : MemLp (fun t => normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t)) 2 (volume.restrict (Ioo 0 T)))
    (hwh3_mem : MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t))) 2 (volume.restrict (Ioo 0 T)))
    (hZ_sup : ∀ t ∈ Ioo (0 : ℝ) T, Real.exp (c0 * ν * t) * normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2)
    (hZ_H3_mem : MemLp (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) 2 (volume.restrict (Ioo 0 T)))
    (hZ_H3_bd : timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeAxial Lz (u t))) ≤ ν ^ (-(1 / 2 : ℝ)) * E0z2) :
    let w := fun t => fluctuation Lz μ t (u t)
    let dtW := fun t x => deriv (fun s => w s x) t
    let v_LinfH1 := sSup ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfH2 := sSup ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T)
    let v_LinfLinf := sSup ((fun t => normLinfPipe Lz (w t)) '' Ioo 0 T)
    let gradv_L2L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let v_L2H2 := timeL2 T (fun t => normH2Pipe Lz (w t))
    let v_L2H3 := timeL2 T (fun t => normH3Pipe Lz (w t))
    let dv_LinfL4 := v_LinfH1 ^ (1 / 4 : ℝ) * v_LinfH2 ^ (3 / 4 : ℝ)
    let d2v_L2L4 := v_L2H2 ^ (1 / 4 : ℝ) * v_L2H3 ^ (3 / 4 : ℝ)
    let dv_L2Linf := v_L2H2 ^ (1 / 2 : ℝ) * v_L2H3 ^ (1 / 2 : ℝ)
    let wh_H2 := sSup ((fun t => Real.exp (c0 * ν * t) * normH2Disk (zeroModeHoriz Lz (u t))) '' Icc 0 T)
    let wh_H3 := timeL2 T (fun t => Real.exp (c0 * ν * t) * normH3Disk (zeroModeHoriz Lz (u t)))
    let grad_dtv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (dtW t))
    let dtuz := timeL2 T (fun t => normH1Disk (fun y => deriv (fun s => zeroModeAxial Lz (u s) y) t))
    let dtv_LinfL2 := sSup ((fun t => normL2Pipe Lz (dtW t)) '' Ioo 0 T)
    ∃ (F : TimeL2 (PipeJet Lz)) (dth hsup : ℝ),
      UpperProducts u T Lz F C ν μ v_LinfLinf dv_LinfL4 wh_H2 v_L2H3 d2v_L2L4 dv_L2Linf wh_H3 E0z2
        gradv_L2L2 grad_dtv_L2 dtuz E0h_dt dtv_LinfL2 v_LinfH1 dth hsup := by
  intro w dtW v_LinfH1 v_LinfH2 v_LinfLinf gradv_L2L2 v_L2H2 v_L2H3 dv_LinfL4 d2v_L2L4
    dv_L2Linf wh_H2 wh_H3 grad_dtv_L2 dtuz dtv_LinfL2
  have hc_H1 : ContinuousOn (fun t => normH1Pipe Lz (w t)) (Icc 0 T) :=
    fluctuation_normH1_continuousOn (μ := μ) hL hs hT.2
  have hc_H2 : ContinuousOn (fun t => normH2Pipe Lz (w t)) (Icc 0 T) :=
    (high_H2_continuous (μ := μ) hL hs hH2_all hH2_cont).mono
      fun _ ht => ⟨ht.1, ht.2.trans_lt hT.2⟩
  have hbdd_H1 : BddAbove ((fun t => normH1Pipe Lz (w t)) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image hc_H1
  have hbdd_H2 : BddAbove ((fun t => normH2Pipe Lz (w t)) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image hc_H2
  have hH1_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : normH1Pipe Lz (w t) ≤ v_LinfH1 :=
    le_csSup hbdd_H1 (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
  have hA_le : ∀ t ∈ Ioo (0 : ℝ) T, normLinfPipe Lz (w t) ≤ v_LinfLinf :=
    (high_agmon_sup (μ := μ) hL hs hT hH2_all hH2_cont).1
  have hB_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      normGradL2Pipe Lz (w t) ^ (1 / 4 : ℝ) * normH2Pipe Lz (w t) ^ (3 / 4 : ℝ) ≤ dv_LinfL4 :=
    high_quarter_uniform w hbdd_H1 hbdd_H2 ht
  have hTdt_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : normL2Pipe Lz (dtW t) ≤ dtv_LinfL2 :=
    le_csSup hdtW_bdd (mem_image_of_mem _ ht)
  have hbdd_wh : BddAbove ((fun t => Real.exp (c0 * ν * t) * normH2Disk (zeroModeHoriz Lz (u t))) '' Icc 0 T) := by
    obtain ⟨M2, _, hM2_bd⟩ := H2_bdd_on_Icc' hL hT hH2_all hH2_cont
    refine ⟨Real.exp (c0 * ν * T) * (Lz ^ (-(1 / 2 : ℝ)) * M2), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hexp : Real.exp (c0 * ν * t) ≤ Real.exp (c0 * ν * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hc0.le hν.le))
    have hzm := (zeroMode_H2_le_pipe hL (hH2_all t ht.1 (ht.2.trans_lt hT.2))).1.trans
      (mul_le_mul_of_nonneg_left (hM2_bd t ht) (Real.rpow_nonneg hL.le _))
    exact mul_le_mul hexp hzm (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hD_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : normH2Disk (zeroModeHoriz Lz (u t)) ≤ wh_H2 := by
    have he1 : (1 : ℝ) ≤ Real.exp (c0 * ν * t) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hc0.le hν.le) ht.1.le)
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) he1).trans
      (le_csSup hbdd_wh (mem_image_of_mem _ (Ioo_subset_Icc_self ht)))
  have hZ_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : normH2Disk (zeroModeAxial Lz (u t)) ≤ E0z2 := by
    have he1 : (1 : ℝ) ≤ Real.exp (c0 * ν * t) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hc0.le hν.le) ht.1.le)
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) he1).trans (hZ_sup t ht)
  obtain ⟨t_mid, ht_mid⟩ := nonempty_Ioo.mpr hT.1
  have hA_nn : 0 ≤ v_LinfLinf := ENNReal.toReal_nonneg.trans (hA_le t_mid ht_mid)
  have hL_nn : 0 ≤ v_LinfH1 := (Real.sqrt_nonneg _).trans (hH1_le t_mid ht_mid)
  have hB_nn : 0 ≤ dv_LinfL4 :=
    mul_nonneg (Real.rpow_nonneg hL_nn _)
      (Real.rpow_nonneg ((Real.sqrt_nonneg _).trans
        (le_csSup hbdd_H2 (mem_image_of_mem _ (Ioo_subset_Icc_self ht_mid)))) _)
  have hD_nn : 0 ≤ wh_H2 := (Real.sqrt_nonneg _).trans (hD_le t_mid ht_mid)
  have hTdt_nn : 0 ≤ dtv_LinfL2 := ENNReal.toReal_nonneg.trans (hTdt_le t_mid ht_mid)
  exact build_upper_products_aux hL hν hμ hc0 hC hs hT hH3_int hA_nn hB_nn hD_nn hE0z2_nn
    hE0h_dt_nn hTdt_nn hL_nn hA_le hH1_le hB_le hD_le hZ_le hTdt_le hmt_sup
    rfl rfl rfl rfl rfl rfl rfl
    hdtW_grad_mem hmt_grad_mem hmt_grad_bd hbt_mem hwh3_mem hZ_H3_mem hZ_H3_bd

end PipePoiseuille
