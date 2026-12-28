-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskGrisvardL4
public import PipePoiseuille.Proofs.LowSobolev
public import PipePoiseuille.Proofs.LowHolder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Pipe interpolation without wall boundary conditions

Proves the 3D pipe `L⁴` Gagliardo–Nirenberg inequality and the 3D pipe `L∞`
Agmon inequality for smooth axially periodic fields without requiring a zero
wall trace, together with derivative corollaries, `L⁴ × L⁴ → L²` Hölder
product bounds, and disk-to-pipe norm lifts.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-! ## 0. Shared Pipe-Slice and Classical-to-Weak Helpers -/

private def horizToSpace2 : Horizontal ≃ᵐ Space2 :=
  MeasurableEquiv.toLp 2 (Fin 2 → ℝ)

private def pipeDiskEquiv : Space2 × ℝ ≃ᵐ Space3 :=
  (horizToSpace2.symm.prodCongr (MeasurableEquiv.refl ℝ)).trans assemble

private lemma pipeDiskEquiv_apply (x' : Space2) (z : ℝ) :
    pipeDiskEquiv (x', z) = mkSpace3 (x' 0) (x' 1) z := by
  ext i
  fin_cases i <;> rfl

private lemma pipeDiskEquiv_preserving (Lz : ℝ) :
    MeasurePreserving pipeDiskEquiv
      (diskMeasure.prod (volume.restrict (Ioo (0 : ℝ) Lz))) (pipeMeasure Lz) := by
  have hdisk_mp : MeasurePreserving horizToSpace2.symm diskMeasure (volume.restrict splitDisk) := by
    have hvol : MeasurePreserving horizToSpace2.symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    have hpre : horizToSpace2.symm ⁻¹' splitDisk = Disk := by
      ext x'
      rfl
    rw [diskMeasure, ← hpre]
    exact hvol.restrict_preimage_emb horizToSpace2.symm.measurableEmbedding splitDisk
  exact (pipe_preserving Lz).comp (hdisk_mp.prod (MeasurePreserving.id _))

private lemma disk_measure_eq_pi : volume Disk = ENNReal.ofReal Real.pi := by
  have hball : Disk = Metric.ball (0 : Space2) 1 := by
    ext z
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg z),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Disk, Real.norm_eq_abs]
  rw [hball, EuclideanSpace.volume_ball_fin_two]
  simp

private lemma pipeFund_volume (Lz : ℝ) :
    volume (PipeFund Lz) = ENNReal.ofReal (Real.pi * Lz) := by
  have hmp := pipeDiskEquiv_preserving Lz
  have h1 : pipeMeasure Lz univ =
      (diskMeasure.prod (volume.restrict (Ioo (0 : ℝ) Lz))) univ := by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, preimage_univ]
  rw [pipeMeasure, Measure.restrict_apply_univ] at h1
  rw [h1, ← Set.univ_prod_univ, Measure.prod_prod, diskMeasure,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    disk_measure_eq_pi, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_mul Real.pi_pos.le]

private lemma pipeFund_volume_real {Lz : ℝ} (hL : 0 < Lz) :
    volume.real (PipeFund Lz) = Real.pi * Lz := by
  rw [Measure.real, pipeFund_volume Lz, ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hL.le)]

private lemma normLpPipe_congr_ae {Lz : ℝ} {p : ℝ≥0∞} {F : Type*} [NormedAddCommGroup F]
    {f g : Space3 → F} (h : f =ᵐ[pipeMeasure Lz] g) :
    normLpPipe Lz p f = normLpPipe Lz p g := by
  unfold normLpPipe
  rw [eLpNorm_congr_ae h]

private lemma pipe_memLp_of_continuousOn {Lz : ℝ} (p : ℝ≥0∞) {F : Type} [NormedAddCommGroup F]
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

private def D3 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : Space3 → F) (x : Space3) : F :=
  fderivWithin ℝ f closedPipe x (basis3 i)

private lemma smooth_D3 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe) (i : Fin 3) :
    ContDiffOn ℝ ∞ (D3 i f) closedPipe :=
  (hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

private lemma D3_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → F} (i : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
    D3 i f x = partial3 i f x := by
  unfold D3 partial3
  rw [fderivWithin_of_mem_nhds (mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]

private lemma D3_periodic {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → F} (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) (i : Fin 3) :
    ∀ x ∈ PipeOpen, D3 i f (shiftZ Lz x) = D3 i f x := by
  intro x hx
  have hx' : shiftZ Lz x ∈ PipeOpen := hx
  rw [D3_eq i hx', D3_eq i hx]
  unfold partial3
  have hev : (fun y => f (y + mkSpace3 0 0 Lz)) =ᶠ[𝓝 x] f := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
    have hsh : y + mkSpace3 0 0 Lz = shiftZ Lz y := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
    rw [hsh]; exact hp y hy
  have hsh : x + mkSpace3 0 0 Lz = shiftZ Lz x := by ext c; fin_cases c <;> simp [shiftZ, mkSpace3]
  have hfd := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right, hsh] at hfd
  exact congrArg (fun L => L (basis3 i)) hfd

private lemma D3_weak {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x)
    {g : Space3 → F} (he : f =ᵐ[pipeMeasure Lz] g) (i : Fin 3) :
    D3 i f =ᵐ[pipeMeasure Lz] weakDerivPipe Lz i g := by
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
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using D3_eq i hx.1

private lemma pipeFund_convex {Lz : ℝ} {x y : Space3}
    (hx : x ∈ PipeFund Lz) (hy : y ∈ PipeFund Lz) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ PipeFund Lz := by
  have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
  rw [heq]
  have hrad : ((1 - t) • x + t • y) 0 ^ 2 + ((1 - t) • x + t • y) 1 ^ 2 < 1 := by
    have hball : Convex ℝ (Metric.ball (0 : Space2) 1) := convex_ball _ _
    have hmem (z : Space3) (hz : z ∈ PipeOpen) : mkSpace2 (z 0) (z 1) ∈ Metric.ball (0 : Space2) 1 := by
      have hz' : z 0 ^ 2 + z 1 ^ 2 < 1 := hz
      rw [Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa [mkSpace2, Real.norm_eq_abs] using hz'
    have hc := hball (hmem x hx.1) (hmem y hy.1) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hc
    simpa [mkSpace2, Real.norm_eq_abs] using hc
  refine ⟨hrad, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hx.2.1
    · nlinarith [hx.2.1, hy.2.1, ht.2]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hx.2.2
    · nlinarith [hx.2.2, hy.2.2, ht.2]

private lemma pipeFund_seg_closed {Lz : ℝ} {x y : Space3}
    (hx : x ∈ PipeFund Lz) (hy : y ∈ compactPipe Lz) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ closedPipe := by
  have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
  rw [heq]
  exact closedPipe_convex (open_sub_closed hx.1) hy.1 (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-! ## 1. 3D Pipe Gagliardo–Nirenberg `L⁴` Inequality without Zero Wall Trace -/

/-- Explicit positive constant for the 3D pipe `L⁴` Gagliardo–Nirenberg inequality
without zero wall trace. -/
def pipeL4Const (Lz : ℝ) : ℝ :=
  (1600 * (Lz⁻¹ + 2)) ^ (1 / 4 : ℝ)

lemma pipeL4Const_pos {Lz : ℝ} (hL : 0 < Lz) : 0 < pipeL4Const Lz := by
  unfold pipeL4Const
  exact Real.rpow_pos_of_pos (by positivity) _

/-- 3D pipe Gagliardo–Nirenberg `L⁴` inequality without zero wall trace:
for any smooth `Lz`-periodic field `f` on `closedPipe`,
`‖f‖_{L⁴(Ω_L)} ≤ pipeL4Const Lz * ‖f‖_{L²(Ω_L)}^{1/4} * ‖f‖_{H¹(Ω_L)}^{3/4}`. -/
theorem pipe_L4_le_L2_H1 {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    MemLp f 4 (pipeMeasure Lz) ∧
    normLpPipe Lz 4 f ≤
      pipeL4Const Lz * normL2Pipe Lz f ^ (1 / 4 : ℝ) * normH1Pipe Lz f ^ (3 / 4 : ℝ) := by
  have hf_m4 : MemLp f 4 (pipeMeasure Lz) := pipe_memLp_of_continuousOn 4 hf.continuousOn
  refine ⟨hf_m4, ?_⟩
  have hmp := pipeDiskEquiv_preserving Lz
  have hLz_fin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Lz)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hD_fin : IsFiniteMeasure diskMeasure :=
    ⟨by rw [diskMeasure, Measure.restrict_apply_univ, disk_measure_eq_pi]; exact ENNReal.ofReal_lt_top⟩
  -- Horizontal slice at height `z`
  let sl (z : ℝ) : Space2 → F := fun x' => f (mkSpace3 (x' 0) (x' 1) z)
  have hinc_cd (z : ℝ) : ContDiff ℝ ∞ (fun x' : Space2 => mkSpace3 (x' 0) (x' 1) z) := by
    let p0 : Space2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
    let p1 : Space2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
    have he : (fun x' : Space2 => mkSpace3 (x' 0) (x' 1) z) =
        fun x' => p0 x' • basis3 0 + p1 x' • basis3 1 + z • basis3 2 := by
      funext x'; ext c; fin_cases c <;> simp [p0, p1, mkSpace3, basis3]
    rw [he]
    exact ((p0.contDiff.smul contDiff_const).add (p1.contDiff.smul contDiff_const)).add contDiff_const
  have hsl_sm (z : ℝ) : ContDiffOn ℝ ∞ (sl z) ClosedDisk :=
    hf.comp (hinc_cd z).contDiffOn fun x' hx' => by
      have hx'' : x' 0 ^ 2 + x' 1 ^ 2 ≤ 1 := hx'
      simpa [closedPipe, radSq3, mkSpace3] using hx''
  -- Step 1: Uniform-in-`z` bound on `normL2Disk (sl z) ^ 2` via 1D axial FTC
  have hf_m2 : MemLp f 2 (pipeMeasure Lz) := pipe_memLp_of_continuousOn 2 hf.continuousOn
  have hd2_m2 : MemLp (D3 2 f) 2 (pipeMeasure Lz) :=
    pipe_memLp_of_continuousOn 2 (smooth_D3 hf 2).continuousOn
  have hprod_int (φ : Space3 → ℝ) (hφ : ContinuousOn φ closedPipe) :
      Integrable (fun p : Space2 × ℝ => φ (mkSpace3 (p.1 0) (p.1 1) p.2))
        (diskMeasure.prod (volume.restrict (Ioo (0 : ℝ) Lz))) ∧
      (∫ p, φ (mkSpace3 (p.1 0) (p.1 1) p.2) ∂(diskMeasure.prod (volume.restrict (Ioo (0 : ℝ) Lz)))) =
        ∫ x in PipeFund Lz, φ x := by
    have hi : Integrable φ (pipeMeasure Lz) := continuous_pipe_integrable hφ
    have hc := (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
    have hcomp_eq : (φ ∘ pipeDiskEquiv) = fun p : Space2 × ℝ => φ (mkSpace3 (p.1 0) (p.1 1) p.2) := by
      funext ⟨x', z⟩; simp [pipeDiskEquiv_apply]
    rw [hcomp_eq] at hc
    refine ⟨hc, ?_⟩
    rw [← hcomp_eq]
    exact hmp.integral_comp pipeDiskEquiv.measurableEmbedding φ
  have hslice_L2_unif : ∀ z ∈ Ioo (0 : ℝ) Lz,
      normL2Disk (sl z) ^ 2 ≤ (Lz⁻¹ + 2) * normL2Pipe Lz f * normH1Pipe Lz f := by
    intro z hz
    rw [normL2Disk_sq_eq_integral (disk_memLp_two (hsl_sm z).continuousOn)]
    -- Pointwise axial FTC for `x' ∈ Disk`
    have hpt : ∀ x' ∈ Disk,
        ‖sl z x'‖ ^ 2 ≤
          Lz⁻¹ * (∫ s in Ioo (0 : ℝ) Lz, ‖f (mkSpace3 (x' 0) (x' 1) s)‖ ^ 2) +
          2 * (∫ s in Ioo (0 : ℝ) Lz,
            ‖f (mkSpace3 (x' 0) (x' 1) s)‖ * ‖D3 2 f (mkSpace3 (x' 0) (x' 1) s)‖) := by
      intro x' hx'
      let γ : ℝ → Space3 := fun s => mkSpace3 (x' 0) (x' 1) s
      have hγ_c : Continuous γ := by
        have he : γ = fun s => mkSpace3 (x' 0) (x' 1) 0 + s • basis3 2 := by
          funext s; ext c; fin_cases c <;> simp [γ, mkSpace3, basis3]
        rw [he]; fun_prop
      have hγ_open (s : ℝ) : γ s ∈ PipeOpen := by
        have hx'' : x' 0 ^ 2 + x' 1 ^ 2 < 1 := hx'
        simpa [PipeOpen, γ, mkSpace3] using hx''
      have hγ_cl : MapsTo γ (Icc (0 : ℝ) Lz) closedPipe := fun s _ => open_sub_closed (hγ_open s)
      have hγ_der (s : ℝ) : HasDerivAt γ (basis3 2) s := by
        have he : γ = fun s => mkSpace3 (x' 0) (x' 1) 0 + s • basis3 2 := by
          funext s; ext c; fin_cases c <;> simp [γ, mkSpace3, basis3]
        rw [he]; simpa [one_smul] using ((hasDerivAt_id' s).smul_const (basis3 2)).const_add (mkSpace3 (x' 0) (x' 1) 0)
      let g : ℝ → ℝ := fun s => ‖f (γ s)‖ ^ 2
      let gp : ℝ → ℝ := fun s => 2 * inner ℝ (f (γ s)) (D3 2 f (γ s))
      have hgd (s : ℝ) (_ : s ∈ Ioo (0 : ℝ) Lz) : HasDerivAt g (gp s) s := by
        have hfd := ((hf.mono open_sub_closed).contDiffAt
          (pipeOpen_isOpen.mem_nhds (hγ_open s))).differentiableAt (by simp)
        have hcomp : HasDerivAt (fun t => f (γ t)) (D3 2 f (γ s)) s := by
          refine (hfd.hasFDerivAt.comp_hasDerivAt s (hγ_der s)).congr_deriv ?_
          rw [D3_eq 2 (hγ_open s)]; rfl
        have hg_eq : g = fun t => inner ℝ (f (γ t)) (f (γ t)) :=
          funext fun t => (real_inner_self_eq_norm_sq _).symm
        rw [hg_eq]
        refine (hcomp.inner ℝ hcomp).congr_deriv ?_
        dsimp only [gp]; rw [real_inner_comm]; ring
      have hgp_c : ContinuousOn gp (Icc (0 : ℝ) Lz) :=
        continuousOn_const.mul ((hf.continuousOn.comp hγ_c.continuousOn hγ_cl).inner
          ((smooth_D3 hf 2).continuousOn.comp hγ_c.continuousOn hγ_cl))
      have hgp_int : IntegrableOn gp (Ioo (0 : ℝ) Lz) :=
        (hgp_c.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hg_c : ContinuousOn g (Icc (0 : ℝ) Lz) :=
        (hf.continuousOn.comp hγ_c.continuousOn hγ_cl).norm.pow 2
      have hftc := abs_le_avg_add_integral_deriv hL hg_c hgd hgp_int (Ioo_subset_Icc_self hz)
      rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hftc
      have h1 : (∫ s in Ioo (0 : ℝ) Lz, |g s|) = ∫ s in Ioo (0 : ℝ) Lz, ‖f (γ s)‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ => abs_of_nonneg (sq_nonneg _)
      have h2_int : IntegrableOn (fun s => 2 * (‖f (γ s)‖ * ‖D3 2 f (γ s)‖)) (Ioo (0 : ℝ) Lz) :=
        (((hf.continuousOn.norm.mul (smooth_D3 hf 2).continuousOn.norm).comp
          hγ_c.continuousOn hγ_cl).const_mul 2 |>.integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self
      have h2 : (∫ s in Ioo (0 : ℝ) Lz, |gp s|) ≤
          2 * ∫ s in Ioo (0 : ℝ) Lz, ‖f (γ s)‖ * ‖D3 2 f (γ s)‖ := by
        rw [← integral_const_mul]
        refine integral_mono_ae (by simpa only [Real.norm_eq_abs] using hgp_int.norm) h2_int ?_
        refine ae_of_all _ fun s => ?_
        dsimp only [gp]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      rw [h1] at hftc
      change g z ≤ _
      linarith only [hftc, h2]
    obtain ⟨hIf2, hEf2⟩ := hprod_int (fun x => ‖f x‖ ^ 2) (hf.continuousOn.norm.pow 2)
    obtain ⟨hIfd, hEfd⟩ := hprod_int (fun x => ‖f x‖ * ‖D3 2 f x‖)
      (hf.continuousOn.norm.mul (smooth_D3 hf 2).continuousOn.norm)
    have hmono := integral_mono_ae
      (continuous_disk_integrable ((hsl_sm z).continuousOn.norm.pow 2))
      ((hIf2.integral_prod_left.const_mul Lz⁻¹).add (hIfd.integral_prod_left.const_mul 2))
      (by filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with x' hx' using hpt x' hx')
    rw [integral_add' (hIf2.integral_prod_left.const_mul Lz⁻¹) (hIfd.integral_prod_left.const_mul 2),
      integral_const_mul, integral_const_mul,
      ← integral_prod _ hIf2, ← integral_prod _ hIfd, hEf2, hEfd] at hmono
    -- Bound `∫ ‖f‖²` and `∫ ‖f‖ * ‖D3 2 f‖`
    have hL2_bd : (∫ x in PipeFund Lz, ‖f x‖ ^ 2) ≤ normL2Pipe Lz f * normH1Pipe Lz f := by
      change (∫ x, ‖f x‖ ^ 2 ∂pipeMeasure Lz) ≤ _
      rw [← normL2Pipe_sq_eq_integral hf_m2, sq]
      exact mul_le_mul_of_nonneg_left (normL2Pipe_le_normH1Pipe f) ENNReal.toReal_nonneg
    have hcs_bd : (∫ x in PipeFund Lz, ‖f x‖ * ‖D3 2 f x‖) ≤ normL2Pipe Lz f * normH1Pipe Lz f := by
      have hi1 : Integrable (fun x => ‖f x‖ ^ 2) (pipeMeasure Lz) :=
        continuous_pipe_integrable (hf.continuousOn.norm.pow 2)
      have hi2 : Integrable (fun x => ‖D3 2 f x‖ ^ 2) (pipeMeasure Lz) :=
        continuous_pipe_integrable ((smooth_D3 hf 2).continuousOn.norm.pow 2)
      have hcs := integral_sqrt_mul_le hi1 hi2 (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ fun _ => sq_nonneg _)
      have heq : (∫ x in PipeFund Lz, ‖f x‖ * ‖D3 2 f x‖) =
          ∫ x, Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖D3 2 f x‖ ^ 2) ∂pipeMeasure Lz :=
        integral_congr_ae (ae_of_all _ fun x => by
          dsimp only; rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)])
      rw [heq]
      refine hcs.trans ?_
      have hs1 : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂pipeMeasure Lz) = normL2Pipe Lz f := by
        rw [← normL2Pipe_sq_eq_integral hf_m2,
          Real.sqrt_sq (show 0 ≤ normL2Pipe Lz f from ENNReal.toReal_nonneg)]
      have hs2 : Real.sqrt (∫ x, ‖D3 2 f x‖ ^ 2 ∂pipeMeasure Lz) ≤ normH1Pipe Lz f := by
        rw [← normL2Pipe_sq_eq_integral hd2_m2,
          Real.sqrt_sq (show 0 ≤ normL2Pipe Lz (D3 2 f) from ENNReal.toReal_nonneg),
          normL2Pipe_congr_ae (D3_weak hL hf hp EventuallyEq.rfl 2)]
        have hg : normL2Pipe Lz (weakDerivPipe Lz 2 f) ≤ normGradL2Pipe Lz f :=
          Real.le_sqrt_of_sq_le (Finset.single_le_sum
            (f := fun k => normL2Pipe Lz (weakDerivPipe Lz k f) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))
        exact hg.trans (normGradL2Pipe_le_normH1Pipe f)
      rw [hs1]
      exact mul_le_mul_of_nonneg_left hs2 ENNReal.toReal_nonneg
    have hmul1 := mul_le_mul_of_nonneg_left hL2_bd (inv_nonneg.mpr hL.le)
    have hmono' : (∫ x' in Disk, ‖sl z x'‖ ^ 2) ≤
        Lz⁻¹ * (∫ x in PipeFund Lz, ‖f x‖ ^ 2) +
        2 * (∫ x in PipeFund Lz, ‖f x‖ * ‖D3 2 f x‖) := hmono
    linarith only [hmono', hmul1, hcs_bd]
  -- Step 2: Identify `normH1Disk (sl z) ^ 2` with horizontal `H¹` integral on slice `z`
  let ΦH1 : Space3 → ℝ := fun x => ‖f x‖ ^ 2 + ‖D3 0 f x‖ ^ 2 + ‖D3 1 f x‖ ^ 2
  have hΦH1_c : ContinuousOn ΦH1 closedPipe :=
    ((hf.continuousOn.norm.pow 2).add ((smooth_D3 hf 0).continuousOn.norm.pow 2)).add
      ((smooth_D3 hf 1).continuousOn.norm.pow 2)
  have hslice_H1_eq (z : ℝ) :
      normH1Disk (sl z) ^ 2 = ∫ x' in Disk, ΦH1 (mkSpace3 (x' 0) (x' 1) z) := by
    have h1 : normH1Disk (sl z) ^ 2 = normL2Disk (sl z) ^ 2 + normGradL2Disk (sl z) ^ 2 := by
      unfold normH1Disk; rw [Real.sq_sqrt (by positivity)]
    rw [h1, normL2Disk_sq_eq_integral (disk_memLp_two (hsl_sm z).continuousOn),
      normGradL2Disk_sq_eq_classical (hsl_sm z)]
    have hpd (i : Fin 2) {x' : Space2} (hx' : x' ∈ Disk) :
        partial2 i (sl z) x' = D3 i.castSucc f (mkSpace3 (x' 0) (x' 1) z) := by
      have hm : mkSpace3 (x' 0) (x' 1) z ∈ PipeOpen := by
        have hx'' : x' 0 ^ 2 + x' 1 ^ 2 < 1 := hx'
        simpa [PipeOpen, mkSpace3] using hx''
      have hfd := ((hf.mono open_sub_closed).contDiffAt
        (pipeOpen_isOpen.mem_nhds hm)).differentiableAt (by simp)
      let p0 : Space2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
      let p1 : Space2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
      have hinc_fderiv : HasFDerivAt (fun y : Space2 => mkSpace3 (y 0) (y 1) z)
          (p0.smulRight (basis3 0) + p1.smulRight (basis3 1)) x' := by
        have he : (fun y : Space2 => mkSpace3 (y 0) (y 1) z) =
            fun y => p0 y • basis3 0 + p1 y • basis3 1 + z • basis3 2 := by
          funext y; ext c; fin_cases c <;> simp [p0, p1, mkSpace3, basis3]
        rw [he]
        exact ((p0.hasFDerivAt.smul_const (basis3 0)).add
          (p1.hasFDerivAt.smul_const (basis3 1))).add_const (z • basis3 2)
      have hc := hfd.hasFDerivAt.comp x' hinc_fderiv
      change fderiv ℝ (f ∘ fun y : Space2 => mkSpace3 (y 0) (y 1) z) x' (basis2 i) = _
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, D3_eq i.castSucc hm]
      unfold partial3
      congr 1
      fin_cases i <;> ext c <;> fin_cases c <;> simp [p0, p1, basis2, basis3]
    have hgrad_eq : (∫ x' in Disk, ∑ i : Fin 2, ‖partial2 i (sl z) x'‖ ^ 2) =
        ∫ x' in Disk, (‖D3 0 f (mkSpace3 (x' 0) (x' 1) z)‖ ^ 2 +
          ‖D3 1 f (mkSpace3 (x' 0) (x' 1) z)‖ ^ 2) :=
      setIntegral_congr_fun disk_isOpen.measurableSet fun x' hx' => by
        rw [Fin.sum_univ_two, hpd 0 hx', hpd 1 hx']; rfl
    rw [hgrad_eq]
    have hi0 : Integrable (fun x' => ‖sl z x'‖ ^ 2) diskMeasure :=
      continuous_disk_integrable ((hsl_sm z).continuousOn.norm.pow 2)
    have hi1 : Integrable (fun x' => ‖D3 0 f (mkSpace3 (x' 0) (x' 1) z)‖ ^ 2 +
        ‖D3 1 f (mkSpace3 (x' 0) (x' 1) z)‖ ^ 2) diskMeasure :=
      continuous_disk_integrable
        ((((smooth_D3 hf 0).continuousOn.norm.pow 2).comp (hinc_cd z).continuous.continuousOn
          fun x' hx' => by
            have hx'' : x' 0 ^ 2 + x' 1 ^ 2 ≤ 1 := hx'
            simpa [closedPipe, radSq3, mkSpace3] using hx'').add
         (((smooth_D3 hf 1).continuousOn.norm.pow 2).comp (hinc_cd z).continuous.continuousOn
          fun x' hx' => by
            have hx'' : x' 0 ^ 2 + x' 1 ^ 2 ≤ 1 := hx'
            simpa [closedPipe, radSq3, mkSpace3] using hx''))
    change (∫ x', ‖sl z x'‖ ^ 2 ∂diskMeasure) +
        (∫ x', (‖D3 0 f (mkSpace3 (x' 0) (x' 1) z)‖ ^ 2 +
          ‖D3 1 f (mkSpace3 (x' 0) (x' 1) z)‖ ^ 2) ∂diskMeasure) =
      ∫ x', ΦH1 (mkSpace3 (x' 0) (x' 1) z) ∂diskMeasure
    rw [← integral_add hi0 hi1]
    exact integral_congr_ae (ae_of_all _ fun x' => by dsimp only [ΦH1, sl]; ring)
  -- Step 3: Integrate the 2D Ladyzhenskaya slice bound over `z ∈ Ioo 0 Lz`
  obtain ⟨hIf4, hEf4⟩ := hprod_int (fun x => ‖f x‖ ^ 4) (hf.continuousOn.norm.pow 4)
  obtain ⟨hIΦ, hEΦ⟩ := hprod_int ΦH1 hΦH1_c
  set C := 1600 * ((Lz⁻¹ + 2) * normL2Pipe Lz f * normH1Pipe Lz f)
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (Real.sqrt_nonneg _))
  have h4_le : ∫ x in PipeFund Lz, ‖f x‖ ^ 4 ≤ C * normH1Pipe Lz f ^ 2 := by
    rw [← hEf4, integral_prod_symm _ hIf4]
    have hslice_le : ∀ z ∈ Ioo (0 : ℝ) Lz,
        (∫ x' in Disk, ‖f (mkSpace3 (x' 0) (x' 1) z)‖ ^ 4) ≤
          C * ∫ x' in Disk, ΦH1 (mkSpace3 (x' 0) (x' 1) z) := by
      intro z hz
      have h2d := disk_L4_sq_le_L2_H1 (hsl_sm z)
      rw [← hslice_H1_eq z]
      refine h2d.trans ?_
      dsimp only [C]
      have hL2 := hslice_L2_unif z hz
      have hH1_nn : 0 ≤ normH1Disk (sl z) ^ 2 := sq_nonneg _
      nlinarith only [hL2, hH1_nn]
    have hint_le := integral_mono_ae hIf4.integral_prod_right
      (hIΦ.integral_prod_right.const_mul C)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using hslice_le z hz)
    rw [integral_const_mul, ← integral_prod_symm _ hIΦ, hEΦ] at hint_le
    refine hint_le.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
    -- Bound `∫ ΦH1 ≤ normH1Pipe Lz f ^ 2`
    have hi0 : Integrable (fun x => ‖f x‖ ^ 2) (pipeMeasure Lz) :=
      continuous_pipe_integrable (hf.continuousOn.norm.pow 2)
    have hi1 : Integrable (fun x => ‖D3 0 f x‖ ^ 2) (pipeMeasure Lz) :=
      continuous_pipe_integrable ((smooth_D3 hf 0).continuousOn.norm.pow 2)
    have hi2 : Integrable (fun x => ‖D3 1 f x‖ ^ 2) (pipeMeasure Lz) :=
      continuous_pipe_integrable ((smooth_D3 hf 1).continuousOn.norm.pow 2)
    have hΦ_eq : (∫ x in PipeFund Lz, ΦH1 x) =
        normL2Pipe Lz f ^ 2 + normL2Pipe Lz (weakDerivPipe Lz 0 f) ^ 2 +
          normL2Pipe Lz (weakDerivPipe Lz 1 f) ^ 2 := by
      change (∫ x, (((fun y => ‖f y‖ ^ 2) + fun y => ‖D3 0 f y‖ ^ 2) +
          fun y => ‖D3 1 f y‖ ^ 2) x ∂pipeMeasure Lz) = _
      rw [integral_add' (hi0.add hi1) hi2, integral_add' hi0 hi1]
      rw [← normL2Pipe_sq_eq_integral hf_m2,
        ← normL2Pipe_sq_eq_integral (pipe_memLp_of_continuousOn 2 (smooth_D3 hf 0).continuousOn),
        ← normL2Pipe_sq_eq_integral (pipe_memLp_of_continuousOn 2 (smooth_D3 hf 1).continuousOn),
        normL2Pipe_congr_ae (D3_weak hL hf hp EventuallyEq.rfl 0),
        normL2Pipe_congr_ae (D3_weak hL hf hp EventuallyEq.rfl 1)]
    rw [hΦ_eq]
    have hH1_sq : normH1Pipe Lz f ^ 2 = normL2Pipe Lz f ^ 2 +
        (normL2Pipe Lz (weakDerivPipe Lz 0 f) ^ 2 + normL2Pipe Lz (weakDerivPipe Lz 1 f) ^ 2 +
         normL2Pipe Lz (weakDerivPipe Lz 2 f) ^ 2) := by
      unfold normH1Pipe normGradL2Pipe
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]
    rw [hH1_sq]
    linarith [sq_nonneg (normL2Pipe Lz (weakDerivPipe Lz 2 f))]
  -- Step 4: Take 4th root
  rw [pipe_normLp_pow_eq_integral (p := 4) (by norm_num) hf.continuousOn] at h4_le
  have h4_le' : normLpPipe Lz 4 f ^ 4 ≤
      (1600 * (Lz⁻¹ + 2)) * normL2Pipe Lz f * normH1Pipe Lz f ^ 3 := by
    dsimp only [C] at h4_le; linarith only [h4_le]
  have hL4_nn : 0 ≤ normLpPipe Lz 4 f := ENNReal.toReal_nonneg
  have hL2_nn : 0 ≤ normL2Pipe Lz f := ENNReal.toReal_nonneg
  have hH1_nn : 0 ≤ normH1Pipe Lz f := Real.sqrt_nonneg _
  have h1 := Real.rpow_le_rpow (pow_nonneg hL4_nn 4) h4_le' (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hlhs : (normLpPipe Lz 4 f ^ 4) ^ (1 / 4 : ℝ) = normLpPipe Lz 4 f := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hL4_nn]
    norm_num
  have hrhs : ((1600 * (Lz⁻¹ + 2)) * normL2Pipe Lz f * normH1Pipe Lz f ^ 3) ^ (1 / 4 : ℝ) =
      pipeL4Const Lz * normL2Pipe Lz f ^ (1 / 4 : ℝ) * normH1Pipe Lz f ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) hL2_nn) (pow_nonneg hH1_nn 3),
      Real.mul_rpow (by positivity) hL2_nn,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul hH1_nn]
    norm_num [pipeL4Const]
  rwa [hlhs, hrhs] at h1

/-! ## 2. 3D Pipe Agmon `L∞` Inequality without Zero Wall Trace -/

/-- Explicit positive constant for the 3D pipe Agmon `L∞` inequality without zero wall trace. -/
def pipeAgmonNoWallConst (Lz : ℝ) : ℝ :=
  let R := max (2 : ℝ) Lz
  2 * (Real.pi * Lz) ^ (-(1 / 2 : ℝ)) * (1 + 9 * R + 18 * R ^ 2)

lemma pipeAgmonNoWallConst_pos {Lz : ℝ} (hL : 0 < Lz) : 0 < pipeAgmonNoWallConst Lz := by
  unfold pipeAgmonNoWallConst
  dsimp only
  have hR : (0 : ℝ) < max (2 : ℝ) Lz := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hV : 0 < Real.pi * Lz := mul_pos Real.pi_pos hL
  have hpow : 0 < (Real.pi * Lz) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hV _
  positivity

/-- Contraction + Cauchy–Schwarz estimate on `PipeFund Lz`: for `x ∈ PipeFund Lz`, `s ∈ (0, 1]`,
and `g` continuous on `closedPipe`,
`∫_{y ∈ PipeFund Lz} ‖g(x + s • (y - x))‖ dy ≤ s^(-3/2) * √(π Lz) * ‖g‖_{L²(Ω_L)}`. -/
private lemma pipe_contract_slice_le {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : Space3 → F} (hg : ContinuousOn g closedPipe)
    {x : Space3} (hx : x ∈ PipeFund Lz) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (∫ y in PipeFund Lz, ‖g (x + s • (y - x))‖) ≤
      s ^ (-(3 / 2 : ℝ)) * Real.sqrt (Real.pi * Lz) * normL2Pipe Lz g := by
  let φ : Space3 → Space3 := fun y => (1 - s) • x + s • y
  let S : Set Space3 := φ '' PipeFund Lz
  have hφ_eq (y : Space3) : x + s • (y - x) = φ y := by dsimp only [φ]; module
  simp_rw [hφ_eq]
  have hS_meas : MeasurableSet S := by
    have h1 : S = (fun z => (1 - s) • x + z) '' ((fun y => s • y) '' PipeFund Lz) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨s • y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    rw [h1]
    exact (Homeomorph.addLeft ((1 - s) • x)).measurableEmbedding.measurableSet_image.mpr
      ((Homeomorph.smulOfNeZero s hs.1.ne').measurableEmbedding.measurableSet_image.mpr
        (fund_measurable Lz))
  have hS_sub : S ⊆ PipeFund Lz := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← hφ_eq y]
    exact pipeFund_convex hx hy ⟨hs.1.le, hs.2⟩
  have hcov_fn (ψ : Space3 → ℝ) :
      ∫ y in PipeFund Lz, ψ (φ y) = (s ^ 3)⁻¹ * ∫ z in S, ψ z := by
    rw [← integral_indicator (fund_measurable Lz), ← integral_indicator hS_meas]
    have hind : ∀ y : Space3, (PipeFund Lz).indicator (fun y => ψ (φ y)) y =
        S.indicator ψ ((1 - s) • x + s • y) := fun y => by
      by_cases hy : y ∈ PipeFund Lz
      · rw [indicator_of_mem hy, indicator_of_mem (show (1 - s) • x + s • y ∈ S from ⟨y, hy, rfl⟩)]
      · rw [indicator_of_notMem hy, indicator_of_notMem]
        rintro ⟨y', hy', heq⟩
        have : y' = y := smul_right_injective Space3 hs.1.ne' (add_left_cancel heq)
        exact hy (this ▸ hy')
    simp_rw [hind]
    have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
      (f := fun z => S.indicator ψ ((1 - s) • x + z)) s (hR := hs.1.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsc
    rw [hsc, integral_add_left_eq_self]
  have hS_vol_real : volume.real S = s ^ 3 * (Real.pi * Lz) := by
    have h1 := hcov_fn (fun _ => (1 : ℝ))
    simp only [setIntegral_const, smul_eq_mul, mul_one, pipeFund_volume_real hL] at h1
    have hs3 : (s ^ 3 : ℝ) ≠ 0 := pow_ne_zero 3 hs.1.ne'
    have h2 : s ^ 3 * (Real.pi * Lz) = volume.real S := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hs3, one_mul]
    exact h2.symm
  rw [hcov_fn (fun z => ‖g z‖)]
  -- Cauchy–Schwarz on `S ⊆ PipeFund Lz`
  have hS_fin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hS_sub).trans_lt (by rw [pipeFund_volume Lz]; exact ENNReal.ofReal_lt_top)⟩
  have hg2_int : IntegrableOn (fun z => ‖g z‖ ^ 2) S :=
    (continuous_pipe_integrable (hg.norm.pow 2)).mono_measure (Measure.restrict_mono hS_sub le_rfl)
  have hcs := integral_sqrt_mul_le (μ := volume.restrict S) (integrable_const (1 : ℝ)) hg2_int
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => sq_nonneg _)
  simp only [Real.sqrt_one, one_mul, Real.sqrt_sq (norm_nonneg _), integral_const,
    smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ] at hcs
  have hcs' : (∫ z in S, ‖g z‖) ≤ Real.sqrt (volume.real S) * normL2Pipe Lz g := by
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have hmono : (∫ z in S, ‖g z‖ ^ 2) ≤ ∫ z in PipeFund Lz, ‖g z‖ ^ 2 :=
      setIntegral_mono_set (continuous_pipe_integrable (hg.norm.pow 2))
        (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hS_sub)
    have hsq : (∫ z in PipeFund Lz, ‖g z‖ ^ 2) = normL2Pipe Lz g ^ 2 :=
      (normL2Pipe_sq_eq_integral (pipe_memLp_of_continuousOn 2 hg)).symm
    rw [hsq] at hmono
    exact (Real.sqrt_le_sqrt hmono).trans_eq (Real.sqrt_sq ENNReal.toReal_nonneg)
  rw [hS_vol_real, Real.sqrt_mul (pow_nonneg hs.1.le 3)] at hcs'
  have hs32 : Real.sqrt (s ^ 3) = s ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast s 3, ← Real.rpow_mul hs.1.le]; norm_num
  rw [hs32] at hcs'
  calc (s ^ 3)⁻¹ * ∫ z in S, ‖g z‖
      ≤ (s ^ 3)⁻¹ * (s ^ (3 / 2 : ℝ) * Real.sqrt (Real.pi * Lz) * normL2Pipe Lz g) :=
        mul_le_mul_of_nonneg_left hcs' (inv_nonneg.mpr (pow_nonneg hs.1.le 3))
    _ = ((s ^ 3)⁻¹ * s ^ (3 / 2 : ℝ)) * Real.sqrt (Real.pi * Lz) * normL2Pipe Lz g := by ring
    _ = s ^ (-(3 / 2 : ℝ)) * Real.sqrt (Real.pi * Lz) * normL2Pipe Lz g := by
        congr 2
        have h1 : (s ^ 3)⁻¹ = s ^ (-(3 : ℝ)) := by
          rw [← Real.rpow_natCast s 3, ← Real.rpow_neg hs.1.le]; rfl
        rw [h1, ← Real.rpow_add hs.1]
        congr 1; norm_num

/-- Cutoff Taylor bound along a segment inside `PipeFund Lz` for any `δ ∈ (0, 1]`. -/
private lemma pipe_taylor_cutoff {Lz : ℝ} {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    {x y : Space3} (hx : x ∈ PipeFund Lz) (hy : y ∈ PipeFund Lz)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    let R := max (2 : ℝ) Lz
    ‖f x‖ ≤ ‖f y‖ +
      R * (∑ j : Fin 3, ∫ s in Ioo δ 1, ‖D3 j f (x + s • (y - x))‖) +
      δ * R * (∑ j : Fin 3, ‖D3 j f (x + δ • (y - x))‖) +
      R ^ 2 * (∑ j : Fin 3, ∑ i : Fin 3, ∫ s in Ioo (0 : ℝ) δ, s * ‖D3 i (D3 j f) (x + s • (y - x))‖) := by
  intro R
  have hR : 0 ≤ R := le_trans (by norm_num) (le_max_left _ _)
  let v : Space3 := y - x
  have hv (i : Fin 3) : |v i| ≤ R := by
    have h01 (z : Space3) (hz : z ∈ PipeFund Lz) : |z 0| < 1 ∧ |z 1| < 1 := by
      have hz0 : z 0 ^ 2 < 1 := by linarith [hz.1, sq_nonneg (z 1)]
      have hz1 : z 1 ^ 2 < 1 := by linarith [hz.1, sq_nonneg (z 0)]
      exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
    fin_cases i
    · have : |y 0 - x 0| ≤ 2 := by
        rw [abs_le]; constructor <;>
          linarith [(abs_lt.mp (h01 x hx).1).1, (abs_lt.mp (h01 x hx).1).2,
            (abs_lt.mp (h01 y hy).1).1, (abs_lt.mp (h01 y hy).1).2]
      exact this.trans (le_max_left _ _)
    · have : |y 1 - x 1| ≤ 2 := by
        rw [abs_le]; constructor <;>
          linarith [(abs_lt.mp (h01 x hx).2).1, (abs_lt.mp (h01 x hx).2).2,
            (abs_lt.mp (h01 y hy).2).1, (abs_lt.mp (h01 y hy).2).2]
      exact this.trans (le_max_left _ _)
    · have : |y 2 - x 2| ≤ Lz := by
        rw [abs_le]; constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
      exact this.trans (le_max_right _ _)
  let γ : ℝ → Space3 := fun s => x + s • v
  have hγ_fund : MapsTo γ (Icc (0 : ℝ) 1) (PipeFund Lz) := fun _ ht => pipeFund_convex hx hy ht
  have hγ_c : Continuous γ := by unfold γ; fun_prop
  have hγ_der (s : ℝ) : HasDerivAt γ v s := by
    simpa [γ] using ((hasDerivAt_id s).smul_const v).const_add x
  have hv_decomp : v = ∑ i : Fin 3, v i • basis3 i := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three, basis3]
  have halong {g : Space3 → F} (hg : ContDiffOn ℝ ∞ g closedPipe) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => g (γ t)) (∑ i : Fin 3, v i • D3 i g (γ s)) s := by
    have hopen : γ s ∈ PipeOpen := (hγ_fund hs).1
    have hd := ((hg.mono open_sub_closed).contDiffAt (pipeOpen_isOpen.mem_nhds hopen)).differentiableAt (by simp)
    refine (hd.hasFDerivAt.comp_hasDerivAt s (hγ_der s)).congr_deriv ?_
    conv_lhs => rw [hv_decomp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, D3_eq i hopen]; rfl
  let h1 (s : ℝ) : F := ∑ j : Fin 3, v j • D3 j f (γ s)
  let h2 (s : ℝ) : F := ∑ j : Fin 3, v j • (∑ i : Fin 3, v i • D3 i (D3 j f) (γ s))
  have hd1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt h1 (h2 s) s :=
    HasDerivAt.fun_sum fun j _ => (halong (smooth_D3 hf j) hs).const_smul (v j)
  have hd_F (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) δ) :
      HasDerivAt (fun t => t • h1 t - f (γ t)) (s • h2 s) s := by
    rw [uIcc_of_le hδ.1.le] at hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hδ.2⟩
    refine (((hasDerivAt_id s).smul (hd1 s hs1)).sub (halong hf hs1)).congr_deriv ?_
    change s • h2 s + (1 : ℝ) • h1 s - h1 s = _
    rw [one_smul, add_sub_cancel_right]
  have hc1 (j : Fin 3) : ContinuousOn (fun s => D3 j f (γ s)) (Icc (0 : ℝ) 1) :=
    (smooth_D3 hf j).continuousOn.comp hγ_c.continuousOn fun _ hs => open_sub_closed (hγ_fund hs).1
  have hc2 (j i : Fin 3) : ContinuousOn (fun s => D3 i (D3 j f) (γ s)) (Icc (0 : ℝ) 1) :=
    (smooth_D3 (smooth_D3 hf j) i).continuousOn.comp hγ_c.continuousOn fun _ hs => open_sub_closed (hγ_fund hs).1
  have hh1_c : ContinuousOn h1 (Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum _ fun j _ => (hc1 j).const_smul (v j)
  have hh2_c : ContinuousOn (fun s => s • h2 s) (Icc (0 : ℝ) 1) :=
    continuousOn_id.smul (continuousOn_finsetSum _ fun j _ =>
      (continuousOn_finsetSum _ fun i _ => (hc2 j i).const_smul (v i)).const_smul (v j))
  -- FTC 1 on `[δ, 1]`
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => f (γ t)) (f' := h1) (a := δ) (b := 1)
    (fun s hs => by
      rw [uIcc_of_le hδ.2] at hs
      exact halong hf ⟨hδ.1.le.trans hs.1, hs.2⟩)
    ((hh1_c.mono (Icc_subset_Icc_left hδ.1.le)).intervalIntegrable_of_Icc hδ.2)
  -- FTC 2 on `[0, δ]`
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t • h1 t - f (γ t)) (f' := fun s => s • h2 s) (a := 0) (b := δ)
    hd_F ((hh2_c.mono (Icc_subset_Icc_right hδ.2)).intervalIntegrable_of_Icc hδ.1.le)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, v]
  have hformula : f x = f y - (∫ s in Ioo δ 1, h1 s) - δ • h1 δ +
      ∫ s in Ioo (0 : ℝ) δ, s • h2 s := by
    rw [intervalIntegral.integral_of_le hδ.2, integral_Ioc_eq_integral_Ioo, hγ1] at hftc1
    rw [intervalIntegral.integral_of_le hδ.1.le, integral_Ioc_eq_integral_Ioo, hγ0, zero_smul, zero_sub] at hftc2
    rw [hftc1, hftc2]
    abel
  -- Norm bounds on the 3 derivative terms
  have hdir (u : Fin 3 → F) : ‖∑ j : Fin 3, v j • u j‖ ≤ R * ∑ j : Fin 3, ‖u j‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)
  have hterm_int1 : ‖∫ s in Ioo δ 1, h1 s‖ ≤
      R * ∑ j : Fin 3, ∫ s in Ioo δ 1, ‖D3 j f (γ s)‖ := by
    have hint1 (j : Fin 3) : IntegrableOn (fun s => ‖D3 j f (γ s)‖) (Ioo δ 1) :=
      (((hc1 j).norm.mono (Icc_subset_Icc_left hδ.1.le)).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hsum1 : IntegrableOn (fun s => ∑ j : Fin 3, ‖D3 j f (γ s)‖) (Ioo δ 1) :=
      integrable_finsetSum _ fun j _ => hint1 j
    have hh1_int : IntegrableOn h1 (Ioo δ 1) :=
      ((hh1_c.mono (Icc_subset_Icc_left hδ.1.le)).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hm := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hh1_int.norm (hsum1.const_mul R)
        (ae_of_all _ fun s => hdir (fun j => D3 j f (γ s))))
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hint1 j] at hm
    exact hm
  have hterm_δ : ‖δ • h1 δ‖ ≤ δ * R * ∑ j : Fin 3, ‖D3 j f (γ δ)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hδ.1.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdir (fun j => D3 j f (γ δ))) hδ.1.le
  have hterm_int2 : ‖∫ s in Ioo (0 : ℝ) δ, s • h2 s‖ ≤
      R ^ 2 * ∑ j : Fin 3, ∑ i : Fin 3, ∫ s in Ioo (0 : ℝ) δ, s * ‖D3 i (D3 j f) (γ s)‖ := by
    have hint2 (j i : Fin 3) : IntegrableOn (fun s => s * ‖D3 i (D3 j f) (γ s)‖) (Ioo (0 : ℝ) δ) :=
      ((continuousOn_id.mul ((hc2 j i).norm.mono (Icc_subset_Icc_right hδ.2))).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hsum2 : IntegrableOn (fun s => ∑ j : Fin 3, ∑ i : Fin 3, s * ‖D3 i (D3 j f) (γ s)‖) (Ioo (0 : ℝ) δ) :=
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hint2 j i
    have hh2_int : IntegrableOn (fun s => s • h2 s) (Ioo (0 : ℝ) δ) :=
      ((hh2_c.mono (Icc_subset_Icc_right hδ.2)).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hm := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hh2_int.norm (hsum2.const_mul (R ^ 2)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_smul, Real.norm_of_nonneg hs.1.le]
        have h2b : ‖h2 s‖ ≤ R ^ 2 * ∑ j : Fin 3, ∑ i : Fin 3, ‖D3 i (D3 j f) (γ s)‖ := by
          refine (hdir (fun j => ∑ i : Fin 3, v i • D3 i (D3 j f) (γ s))).trans ?_
          have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
            hdir (fun i => D3 i (D3 j f) (γ s))
          rw [← Finset.mul_sum] at h
          calc R * ∑ j : Fin 3, ‖∑ i : Fin 3, v i • D3 i (D3 j f) (γ s)‖
              ≤ R * (R * ∑ j : Fin 3, ∑ i : Fin 3, ‖D3 i (D3 j f) (γ s)‖) :=
                mul_le_mul_of_nonneg_left h hR
            _ = R ^ 2 * ∑ j : Fin 3, ∑ i : Fin 3, ‖D3 i (D3 j f) (γ s)‖ := by ring
        calc s * ‖h2 s‖
            ≤ s * (R ^ 2 * ∑ j : Fin 3, ∑ i : Fin 3, ‖D3 i (D3 j f) (γ s)‖) :=
              mul_le_mul_of_nonneg_left h2b hs.1.le
          _ = R ^ 2 * ∑ j : Fin 3, ∑ i : Fin 3, s * ‖D3 i (D3 j f) (γ s)‖ := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _))
    rw [integral_const_mul, integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun i _ => hint2 j i] at hm
    simp only [integral_finsetSum _ fun i _ => hint2 _ i] at hm
    exact hm
  rw [hformula]
  have htri1 := norm_add_le (f y - (∫ s in Ioo δ 1, h1 s) - δ • h1 δ) (∫ s in Ioo (0 : ℝ) δ, s • h2 s)
  have htri2 := norm_sub_le (f y - ∫ s in Ioo δ 1, h1 s) (δ • h1 δ)
  have htri3 := norm_sub_le (f y) (∫ s in Ioo δ 1, h1 s)
  linarith only [htri1, htri2, htri3, hterm_int1, hterm_δ, hterm_int2]

/-- Pointwise 3D pipe Agmon inequality without zero wall trace:
for smooth `Lz`-periodic `f` on `closedPipe` and `x ∈ PipeFund Lz`,
`‖f x‖ ≤ pipeAgmonNoWallConst Lz * ‖f‖_{H¹(Ω_L)}^{1/2} * ‖f‖_{H²(Ω_L)}^{1/2}`. -/
theorem pipe_pointwise_le_H1_H2 {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x)
    {x : Space3} (hx : x ∈ PipeFund Lz) :
    ‖f x‖ ≤
      pipeAgmonNoWallConst Lz * normH1Pipe Lz f ^ (1 / 2 : ℝ) * normH2Pipe Lz f ^ (1 / 2 : ℝ) := by
  let R : ℝ := max (2 : ℝ) Lz
  have hR : 0 ≤ R := le_trans (by norm_num) (le_max_left _ _)
  let V : ℝ := Real.pi * Lz
  have hV_pos : 0 < V := mul_pos Real.pi_pos hL
  let C0 : ℝ := V ^ (-(1 / 2 : ℝ)) * (1 + 9 * R + 18 * R ^ 2)
  have hC0_nn : 0 ≤ C0 := mul_nonneg (Real.rpow_nonneg hV_pos.le _) (by positivity)
  -- Norm bounds on `f`, `D3 j f`, and `D3 i (D3 j f)`
  have hf_H1 : normL2Pipe Lz f ≤ normH1Pipe Lz f := normL2Pipe_le_normH1Pipe f
  have hd1_H1 (j : Fin 3) : normL2Pipe Lz (D3 j f) ≤ normH1Pipe Lz f := by
    rw [normL2Pipe_congr_ae (D3_weak hL hf hp EventuallyEq.rfl j)]
    have hg : normL2Pipe Lz (weakDerivPipe Lz j f) ≤ normGradL2Pipe Lz f :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun k => normL2Pipe Lz (weakDerivPipe Lz k f) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    exact hg.trans (normGradL2Pipe_le_normH1Pipe f)
  have hd2_H2 (j i : Fin 3) : normL2Pipe Lz (D3 i (D3 j f)) ≤ normH2Pipe Lz f := by
    have hwk := D3_weak hL (smooth_D3 hf j) (D3_periodic hp j)
      (D3_weak hL hf hp EventuallyEq.rfl j) i
    rw [normL2Pipe_congr_ae hwk]
    have hhess : normHessL2Pipe Lz f ≤ normH2Pipe Lz f :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    let a (k l : Fin 3) := normL2Pipe Lz (weakDerivPipe Lz k (weakDerivPipe Lz l f)) ^ 2
    have hrow : a i j ≤ ∑ l : Fin 3, a i l :=
      Finset.single_le_sum (f := a i) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
    have hsum : (∑ l : Fin 3, a i l) ≤ ∑ k : Fin 3, ∑ l : Fin 3, a k l :=
      Finset.single_le_sum (f := fun k => ∑ l : Fin 3, a k l)
        (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)
    exact (Real.le_sqrt_of_sq_le (hrow.trans hsum)).trans hhess
  -- Core parametric bound: for every `δ ∈ (0, 1]`,
  -- `‖f x‖ ≤ C0 * (δ^(-1/2) * ‖f‖_{H¹} + δ^(1/2) * ‖f‖_{H²})`
  have hparam : ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖f x‖ ≤ C0 * (δ ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f + δ ^ (1 / 2 : ℝ) * normH2Pipe Lz f) := by
    intro δ hδ
    have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
    have hδ_neg_ge_one : (1 : ℝ) ≤ δ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hδ.1.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ.1 _)]
      exact Real.rpow_le_one hδ.1.le hδ.2 (by norm_num)
    -- Term 1: `∫ ‖f y‖ dy ≤ √V * δ^(-1/2) * ‖f‖_{H¹}`
    have hT0_int : Integrable (fun y => ‖f y‖) (pipeMeasure Lz) :=
      continuous_pipe_integrable hf.continuousOn.norm
    have hT0_le : (∫ y in PipeFund Lz, ‖f y‖) ≤
        Real.sqrt V * δ ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f := by
      have h1 := pipe_contract_slice_le hL hf.continuousOn hx (s := 1) ⟨zero_lt_one, le_rfl⟩
      simp only [one_smul, add_sub_cancel, Real.one_rpow, one_mul] at h1
      calc ∫ y in PipeFund Lz, ‖f y‖
          ≤ Real.sqrt V * normL2Pipe Lz f := h1
        _ ≤ Real.sqrt V * normH1Pipe Lz f := mul_le_mul_of_nonneg_left hf_H1 (Real.sqrt_nonneg _)
        _ = Real.sqrt V * 1 * normH1Pipe Lz f := by ring
        _ ≤ Real.sqrt V * δ ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ_neg_ge_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    -- Term 2: `∫_y ∫_δ^1 ‖D3 j f(x + s(y-x))‖ ds dy ≤ 2 * δ^(-1/2) * √V * ‖f‖_{H¹}`
    have hT1 (j : Fin 3) :
        Integrable (fun y => ∫ s in Ioo δ 1, ‖D3 j f (x + s • (y - x))‖) (pipeMeasure Lz) ∧
        (∫ y in PipeFund Lz, ∫ s in Ioo δ 1, ‖D3 j f (x + s • (y - x))‖) ≤
          2 * δ ^ (-(1 / 2 : ℝ)) * Real.sqrt V * normH1Pipe Lz f := by
      let G : ℝ × Space3 → ℝ := fun p => ‖D3 j f (x + p.1 • (p.2 - x))‖
      have hG_c : ContinuousOn G (Icc δ 1 ×ˢ compactPipe Lz) :=
        ((smooth_D3 hf j).continuousOn.comp
          (by fun_prop : Continuous fun p : ℝ × Space3 => x + p.1 • (p.2 - x)).continuousOn
          fun p hp => pipeFund_seg_closed hx hp.2 ⟨hδ.1.le.trans hp.1.1, hp.1.2⟩).norm
      have hG_int : Integrable G ((volume.restrict (Ioo δ 1)).prod (pipeMeasure Lz)) := by
        rw [pipeMeasure, Measure.prod_restrict]
        exact (hG_c.integrableOn_compact (isCompact_Icc.prod (compactPipe_isCompact Lz))).mono_set
          (Set.prod_mono Ioo_subset_Icc_self (pipeFund_subset_compactPipe Lz))
      refine ⟨hG_int.integral_prod_right, ?_⟩
      have hfub : (∫ y in PipeFund Lz, ∫ s in Ioo δ 1, G (s, y)) =
          ∫ s in Ioo δ 1, ∫ y in PipeFund Lz, G (s, y) :=
        (integral_prod_symm G hG_int).symm.trans (integral_prod G hG_int)
      change (∫ y in PipeFund Lz, ∫ s in Ioo δ 1, G (s, y)) ≤ _
      rw [hfub]
      have hpow_int : IntegrableOn (fun s : ℝ => s ^ (-(3 / 2 : ℝ))) (Ioo δ 1) := by
        have hc : ContinuousOn (fun s : ℝ => s ^ (-(3 / 2 : ℝ))) (Icc δ 1) :=
          continuousOn_id.rpow_const fun s hs => Or.inl (lt_of_lt_of_le hδ.1 hs.1).ne'
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hpow_val : ∫ s in Ioo δ 1, s ^ (-(3 / 2 : ℝ)) ≤ 2 * δ ^ (-(1 / 2 : ℝ)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.2,
          integral_rpow (Or.inr ⟨by norm_num, by
            rw [uIcc_of_le hδ.2]; rintro ⟨h0, _⟩; linarith [hδ.1]⟩)]
        have h1 : ((1 : ℝ) ^ (-(3 / 2 : ℝ) + 1) - δ ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1) =
            2 * δ ^ (-(1 / 2 : ℝ)) - 2 := by
          norm_num; ring
        rw [h1]; linarith
      have hle := integral_mono_ae hG_int.integral_prod_left
        ((hpow_int.mul_const (Real.sqrt V)).mul_const (normL2Pipe Lz (D3 j f))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact pipe_contract_slice_le hL (smooth_D3 hf j).continuousOn hx
            ⟨hδ.1.trans hs.1, hs.2.le⟩)
      rw [integral_mul_const, integral_mul_const] at hle
      calc ∫ s in Ioo δ 1, ∫ y in PipeFund Lz, G (s, y)
          ≤ (∫ s in Ioo δ 1, s ^ (-(3 / 2 : ℝ))) * Real.sqrt V * normL2Pipe Lz (D3 j f) := hle
        _ ≤ (2 * δ ^ (-(1 / 2 : ℝ))) * Real.sqrt V * normH1Pipe Lz f :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpow_val (Real.sqrt_nonneg _))
              (hd1_H1 j) ENNReal.toReal_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hδ.1.le _)) (Real.sqrt_nonneg _))
    -- Term 3: `δ * ∫_y ‖D3 j f(x + δ(y-x))‖ dy ≤ δ^(-1/2) * √V * ‖f‖_{H¹}`
    have hT2 (j : Fin 3) :
        Integrable (fun y => ‖D3 j f (x + δ • (y - x))‖) (pipeMeasure Lz) ∧
        δ * (∫ y in PipeFund Lz, ‖D3 j f (x + δ • (y - x))‖) ≤
          δ ^ (-(1 / 2 : ℝ)) * Real.sqrt V * normH1Pipe Lz f := by
      have hc : ContinuousOn (fun y => ‖D3 j f (x + δ • (y - x))‖) (compactPipe Lz) :=
        ((smooth_D3 hf j).continuousOn.comp
          (by fun_prop : Continuous fun y : Space3 => x + δ • (y - x)).continuousOn
          fun y hy => pipeFund_seg_closed hx hy ⟨hδ.1.le, hδ.2⟩).norm
      refine ⟨(hc.integrableOn_compact (compactPipe_isCompact Lz)).mono_set
        (pipeFund_subset_compactPipe Lz), ?_⟩
      have h1 := pipe_contract_slice_le hL (smooth_D3 hf j).continuousOn hx hδ
      have hmul := mul_le_mul_of_nonneg_left h1 hδ.1.le
      have hδ_pow : δ * δ ^ (-(3 / 2 : ℝ)) = δ ^ (-(1 / 2 : ℝ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ.1]; congr 1; norm_num
      calc δ * ∫ y in PipeFund Lz, ‖D3 j f (x + δ • (y - x))‖
          ≤ δ * (δ ^ (-(3 / 2 : ℝ)) * Real.sqrt V * normL2Pipe Lz (D3 j f)) := hmul
        _ = (δ * δ ^ (-(3 / 2 : ℝ))) * Real.sqrt V * normL2Pipe Lz (D3 j f) := by ring
        _ = δ ^ (-(1 / 2 : ℝ)) * Real.sqrt V * normL2Pipe Lz (D3 j f) := by rw [hδ_pow]
        _ ≤ δ ^ (-(1 / 2 : ℝ)) * Real.sqrt V * normH1Pipe Lz f :=
            mul_le_mul_of_nonneg_left (hd1_H1 j)
              (mul_nonneg (Real.rpow_nonneg hδ.1.le _) (Real.sqrt_nonneg _))
    -- Term 4: `∫_y ∫_0^δ s * ‖D3 i (D3 j f)(x + s(y-x))‖ ds dy ≤ 2 * δ^(1/2) * √V * ‖f‖_{H²}`
    have hT3 (j i : Fin 3) :
        Integrable (fun y => ∫ s in Ioo (0 : ℝ) δ, s * ‖D3 i (D3 j f) (x + s • (y - x))‖)
          (pipeMeasure Lz) ∧
        (∫ y in PipeFund Lz, ∫ s in Ioo (0 : ℝ) δ, s * ‖D3 i (D3 j f) (x + s • (y - x))‖) ≤
          2 * δ ^ (1 / 2 : ℝ) * Real.sqrt V * normH2Pipe Lz f := by
      let G : ℝ × Space3 → ℝ := fun p => p.1 * ‖D3 i (D3 j f) (x + p.1 • (p.2 - x))‖
      have hG_c : ContinuousOn G (Icc (0 : ℝ) δ ×ˢ compactPipe Lz) :=
        continuousOn_fst.mul (((smooth_D3 (smooth_D3 hf j) i).continuousOn.comp
          (by fun_prop : Continuous fun p : ℝ × Space3 => x + p.1 • (p.2 - x)).continuousOn
          fun p hp => pipeFund_seg_closed hx hp.2 ⟨hp.1.1, hp.1.2.trans hδ.2⟩).norm)
      have hG_int : Integrable G ((volume.restrict (Ioo (0 : ℝ) δ)).prod (pipeMeasure Lz)) := by
        rw [pipeMeasure, Measure.prod_restrict]
        exact (hG_c.integrableOn_compact (isCompact_Icc.prod (compactPipe_isCompact Lz))).mono_set
          (Set.prod_mono Ioo_subset_Icc_self (pipeFund_subset_compactPipe Lz))
      refine ⟨hG_int.integral_prod_right, ?_⟩
      have hfub : (∫ y in PipeFund Lz, ∫ s in Ioo (0 : ℝ) δ, G (s, y)) =
          ∫ s in Ioo (0 : ℝ) δ, ∫ y in PipeFund Lz, G (s, y) :=
        (integral_prod_symm G hG_int).symm.trans (integral_prod G hG_int)
      change (∫ y in PipeFund Lz, ∫ s in Ioo (0 : ℝ) δ, G (s, y)) ≤ _
      rw [hfub]
      have hpow_int : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) δ) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.1.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (r := -(1 / 2 : ℝ)) (by norm_num))
      have hpow_val : ∫ s in Ioo (0 : ℝ) δ, s ^ (-(1 / 2 : ℝ)) = 2 * δ ^ (1 / 2 : ℝ) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.1.le,
          integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
        ring
      have hle := integral_mono_ae hG_int.integral_prod_left
        ((hpow_int.mul_const (Real.sqrt V)).mul_const (normL2Pipe Lz (D3 i (D3 j f)))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          dsimp only [G]
          rw [integral_const_mul]
          have h1 := pipe_contract_slice_le hL (smooth_D3 (smooth_D3 hf j) i).continuousOn hx
            ⟨hs.1, hs.2.le.trans hδ.2⟩
          have hs_pow : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
            conv_lhs => lhs; rw [← Real.rpow_one s]
            rw [← Real.rpow_add hs.1]; congr 1; norm_num
          calc s * ∫ y in PipeFund Lz, ‖D3 i (D3 j f) (x + s • (y - x))‖
              ≤ s * (s ^ (-(3 / 2 : ℝ)) * Real.sqrt V * normL2Pipe Lz (D3 i (D3 j f))) :=
                mul_le_mul_of_nonneg_left h1 hs.1.le
            _ = (s * s ^ (-(3 / 2 : ℝ))) * Real.sqrt V * normL2Pipe Lz (D3 i (D3 j f)) := by ring
            _ = s ^ (-(1 / 2 : ℝ)) * Real.sqrt V * normL2Pipe Lz (D3 i (D3 j f)) := by rw [hs_pow])
      rw [integral_mul_const, integral_mul_const, hpow_val] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (hd2_H2 j i)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hδ.1.le _)) (Real.sqrt_nonneg _)))
    -- Integrate `pipe_taylor_cutoff` over `y ∈ PipeFund Lz`
    have hi_S1 := (integrable_finsetSum Finset.univ fun j _ => (hT1 j).1).const_mul R
    have hi_S2 := (integrable_finsetSum Finset.univ fun j _ => (hT2 j).1).const_mul (δ * R)
    have hi_S3 := (integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun i _ => (hT3 j i).1).const_mul (R ^ 2)
    have hmono := integral_mono_ae (integrable_const (μ := pipeMeasure Lz) ‖f x‖)
      (((hT0_int.add hi_S1).add hi_S2).add hi_S3)
      (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with y hy using
            pipe_taylor_cutoff hf hx hy hδ)
    have havg : V * ‖f x‖ ≤
        (∫ y in PipeFund Lz, ‖f y‖) +
        R * (∑ j : Fin 3, ∫ y in PipeFund Lz, ∫ s in Ioo δ 1, ‖D3 j f (x + s • (y - x))‖) +
        R * (∑ j : Fin 3, δ * ∫ y in PipeFund Lz, ‖D3 j f (x + δ • (y - x))‖) +
        R ^ 2 * (∑ j : Fin 3, ∑ i : Fin 3,
          ∫ y in PipeFund Lz, ∫ s in Ioo (0 : ℝ) δ, s * ‖D3 i (D3 j f) (x + s • (y - x))‖) := by
      rw [integral_add' ((hT0_int.add hi_S1).add hi_S2) hi_S3,
        integral_add' (hT0_int.add hi_S1) hi_S2, integral_add' hT0_int hi_S1,
        integral_const, smul_eq_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun j _ => (hT1 j).1,
        integral_finsetSum _ fun j _ => (hT2 j).1,
        integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (hT3 j i).1] at hmono
      simp only [integral_finsetSum _ fun i _ => (hT3 _ i).1] at hmono
      have hvol_eq : (pipeMeasure Lz).real univ = V := by
        rw [Measure.real, pipeMeasure, Measure.restrict_apply_univ, pipeFund_volume Lz,
          ENNReal.toReal_ofReal hV_pos.le]
      rw [hvol_eq] at hmono
      have hδ_dist : δ * R * ∑ j : Fin 3, ∫ y in PipeFund Lz, ‖D3 j f (x + δ • (y - x))‖ =
          R * ∑ j : Fin 3, δ * ∫ y in PipeFund Lz, ‖D3 j f (x + δ • (y - x))‖ := by
        rw [← Finset.mul_sum]; ring
      change V * ‖f x‖ ≤
        (∫ y in PipeFund Lz, ‖f y‖) +
        R * (∑ j : Fin 3, ∫ y in PipeFund Lz, ∫ s in Ioo δ 1, ‖D3 j f (x + s • (y - x))‖) +
        δ * R * (∑ j : Fin 3, ∫ y in PipeFund Lz, ‖D3 j f (x + δ • (y - x))‖) +
        R ^ 2 * (∑ j : Fin 3, ∑ i : Fin 3,
          ∫ y in PipeFund Lz, ∫ s in Ioo (0 : ℝ) δ, s * ‖D3 i (D3 j f) (x + s • (y - x))‖) at hmono
      rwa [hδ_dist] at hmono
    have hsum1 : R * (∑ j : Fin 3, ∫ y in PipeFund Lz, ∫ s in Ioo δ 1, ‖D3 j f (x + s • (y - x))‖) ≤
        6 * R * Real.sqrt V * δ ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f := by
      have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hT1 j).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have hmul := mul_le_mul_of_nonneg_left hs hR
      linarith only [hmul]
    have hsum2 : R * (∑ j : Fin 3, δ * ∫ y in PipeFund Lz, ‖D3 j f (x + δ • (y - x))‖) ≤
        3 * R * Real.sqrt V * δ ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f := by
      have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hT2 j).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have hmul := mul_le_mul_of_nonneg_left hs hR
      linarith only [hmul]
    have hsum3 : R ^ 2 * (∑ j : Fin 3, ∑ i : Fin 3,
        ∫ y in PipeFund Lz, ∫ s in Ioo (0 : ℝ) δ, s * ‖D3 i (D3 j f) (x + s • (y - x))‖) ≤
        18 * R ^ 2 * Real.sqrt V * δ ^ (1 / 2 : ℝ) * normH2Pipe Lz f := by
      have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        Finset.sum_le_sum (s := Finset.univ) fun i _ => (hT3 j i).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg R)
      linarith only [hmul]
    have hA_nn : 0 ≤ Real.sqrt V * δ ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hδ.1.le _)) (Real.sqrt_nonneg _)
    have hB_nn : 0 ≤ Real.sqrt V * δ ^ (1 / 2 : ℝ) * normH2Pipe Lz f :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hδ.1.le _)) (Real.sqrt_nonneg _)
    have hV_le : V * ‖f x‖ ≤
        Real.sqrt V * (1 + 9 * R + 18 * R ^ 2) *
          (δ ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f + δ ^ (1 / 2 : ℝ) * normH2Pipe Lz f) := by
      have h18_nn : 0 ≤ 18 * R ^ 2 * (Real.sqrt V * δ ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f) :=
        mul_nonneg (by positivity) hA_nn
      have h19_nn : 0 ≤ (1 + 9 * R) * (Real.sqrt V * δ ^ (1 / 2 : ℝ) * normH2Pipe Lz f) :=
        mul_nonneg (by positivity) hB_nn
      linarith only [havg, hT0_le, hsum1, hsum2, hsum3, h18_nn, h19_nn]
    -- Divide by `V = Real.sqrt V ^ 2`
    have hV_div : V * C0 = Real.sqrt V * (1 + 9 * R + 18 * R ^ 2) := by
      dsimp only [C0]
      rw [← mul_assoc]
      congr 1
      rw [Real.sqrt_eq_rpow]
      conv_lhs => lhs; rw [← Real.rpow_one V]
      rw [← Real.rpow_add hV_pos]
      congr 1; norm_num
    apply le_of_mul_le_mul_left _ hV_pos
    rw [← mul_assoc, hV_div]
    exact hV_le
  -- Optimize `δ ∈ (0, 1]`
  have hconst_eq : pipeAgmonNoWallConst Lz = 2 * C0 := by
    unfold pipeAgmonNoWallConst; dsimp only [C0, V, R]; ring
  rw [hconst_eq]
  rcases (show 0 ≤ normH1Pipe Lz f from Real.sqrt_nonneg _).eq_or_lt with hH1_zero | hH1_pos
  · -- If `normH1Pipe Lz f = 0`, send `δ → 0+` to deduce `‖f x‖ = 0`!
    rw [← hH1_zero] at hparam ⊢
    have hfx_zero : ‖f x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      let M : ℝ := C0 * normH2Pipe Lz f + 1
      have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (mul_nonneg hC0_nn (Real.sqrt_nonneg _)) zero_lt_one
      let t : ℝ := min 1 (‖f x‖ / (2 * M))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le2 : t ≤ ‖f x‖ / (2 * M) := min_le_right _ _
      have hδ_mem : t ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨sq_pos_of_pos ht_pos, by nlinarith⟩
      have hbound := hparam (t ^ 2) hδ_mem
      rw [mul_zero, zero_add, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht_pos.le] at hbound
      have hlt : C0 * (t * normH2Pipe Lz f) < M * t := by
        dsimp only [M]; nlinarith
      have hle : M * t ≤ ‖f x‖ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left ht_le2 hM_pos.le
        have h2 : M * (‖f x‖ / (2 * M)) = ‖f x‖ / 2 := by field_simp [hM_pos.ne']
        linarith
      linarith
    rw [hfx_zero, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
  · -- `0 < normH1Pipe Lz f ≤ normH2Pipe Lz f`: take `δ = normH1Pipe Lz f / normH2Pipe Lz f ∈ (0, 1]`
    have h12 : normH1Pipe Lz f ≤ normH2Pipe Lz f := normH1Pipe_le_normH2Pipe f
    have hH2_pos : 0 < normH2Pipe Lz f := hH1_pos.trans_le h12
    let δ : ℝ := normH1Pipe Lz f / normH2Pipe Lz f
    have hδ_mem : δ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hH1_pos hH2_pos, (div_le_one hH2_pos).mpr h12⟩
    have hbound := hparam δ hδ_mem
    have htermA : δ ^ (-(1 / 2 : ℝ)) * normH1Pipe Lz f =
        normH1Pipe Lz f ^ (1 / 2 : ℝ) * normH2Pipe Lz f ^ (1 / 2 : ℝ) := by
      dsimp only [δ]
      rw [Real.div_rpow hH1_pos.le hH2_pos.le, Real.rpow_neg hH1_pos.le, Real.rpow_neg hH2_pos.le,
        div_inv_eq_mul, inv_mul_eq_div]
      have h1 : normH1Pipe Lz f = normH1Pipe Lz f ^ (1 / 2 : ℝ) * normH1Pipe Lz f ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hH1_pos]; norm_num
      have hpos1 : normH1Pipe Lz f ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hH1_pos _).ne'
      conv_lhs => rhs; rw [h1]
      field_simp [hpos1]
    have htermB : δ ^ (1 / 2 : ℝ) * normH2Pipe Lz f =
        normH1Pipe Lz f ^ (1 / 2 : ℝ) * normH2Pipe Lz f ^ (1 / 2 : ℝ) := by
      dsimp only [δ]
      rw [Real.div_rpow hH1_pos.le hH2_pos.le]
      have h2 : normH2Pipe Lz f = normH2Pipe Lz f ^ (1 / 2 : ℝ) * normH2Pipe Lz f ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hH2_pos]; norm_num
      have hpos2 : normH2Pipe Lz f ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hH2_pos _).ne'
      conv_lhs => rhs; rw [h2]
      field_simp [hpos2]
    rw [htermA, htermB] at hbound
    linarith only [hbound]

/-- 3D pipe Agmon `L∞` inequality without zero wall trace:
for smooth `Lz`-periodic `f` on `closedPipe`,
`MemLp f ∞ (pipeMeasure Lz)` and
`‖f‖_{L∞(Ω_L)} ≤ pipeAgmonNoWallConst Lz * ‖f‖_{H¹(Ω_L)}^{1/2} * ‖f‖_{H²(Ω_L)}^{1/2}`. -/
theorem pipe_Linf_le_H1_H2 {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {f : Space3 → F} (hf : ContDiffOn ℝ ∞ f closedPipe)
    (hp : ∀ x ∈ PipeOpen, f (shiftZ Lz x) = f x) :
    MemLp f ∞ (pipeMeasure Lz) ∧
    normLinfPipe Lz f ≤
      pipeAgmonNoWallConst Lz * normH1Pipe Lz f ^ (1 / 2 : ℝ) * normH2Pipe Lz f ^ (1 / 2 : ℝ) := by
  have hmeas : AEStronglyMeasurable f (pipeMeasure Lz) :=
    (hf.continuousOn.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
  set B : ℝ := pipeAgmonNoWallConst Lz * normH1Pipe Lz f ^ (1 / 2 : ℝ) * normH2Pipe Lz f ^ (1 / 2 : ℝ)
  have hB_nn : 0 ≤ B := mul_nonneg
    (mul_nonneg (pipeAgmonNoWallConst_pos hL).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hae : ∀ᵐ x ∂pipeMeasure Lz, ‖f x‖ ≤ B := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using
      pipe_pointwise_le_H1_H2 hL hf hp hx
  have heLp : eLpNorm f ∞ (pipeMeasure Lz) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound hae
  refine ⟨heLp.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  unfold normLinfPipe normLpPipe
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq (ENNReal.toReal_ofReal hB_nn)

/-! ## 3. Derivative Corollaries -/

private lemma D3_normL2_le_grad {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {v : Space3 → F} (hv : ContDiffOn ℝ ∞ v closedPipe)
    (hp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) (i : Fin 3) :
    normL2Pipe Lz (D3 i v) ≤ normGradL2Pipe Lz v := by
  rw [normL2Pipe_congr_ae (D3_weak hL hv hp EventuallyEq.rfl i)]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun k => normL2Pipe Lz (weakDerivPipe Lz k v) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private lemma D3_normH1_le_H2 {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {v : Space3 → F} (hv : ContDiffOn ℝ ∞ v closedPipe)
    (hp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) (i : Fin 3) :
    normH1Pipe Lz (D3 i v) ≤ normH2Pipe Lz v := by
  apply le_of_sq_le_sq _ (show 0 ≤ normH2Pipe Lz v from Real.sqrt_nonneg _)
  have hL_sq : normH1Pipe Lz (D3 i v) ^ 2 =
      normL2Pipe Lz (D3 i v) ^ 2 + ∑ a : Fin 3, normL2Pipe Lz (weakDerivPipe Lz a (D3 i v)) ^ 2 := by
    unfold normH1Pipe normGradL2Pipe
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hR_sq : normH2Pipe Lz v ^ 2 = normH1Pipe Lz v ^ 2 +
      ∑ a : Fin 3, ∑ b : Fin 3, normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b v)) ^ 2 := by
    unfold normH2Pipe normHessL2Pipe
    rw [Real.sq_sqrt (by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hL_sq, hR_sq]
  have h1 : normL2Pipe Lz (D3 i v) ^ 2 ≤ normH1Pipe Lz v ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((D3_normL2_le_grad hL hv hp i).trans (normGradL2Pipe_le_normH1Pipe v)) 2
  have h2 : (∑ a : Fin 3, normL2Pipe Lz (weakDerivPipe Lz a (D3 i v)) ^ 2) ≤
      ∑ a : Fin 3, ∑ b : Fin 3, normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b v)) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have heq : weakDerivPipe Lz a (D3 i v) =ᵐ[pipeMeasure Lz] weakDerivPipe Lz a (weakDerivPipe Lz i v) :=
      (D3_weak hL (smooth_D3 hv i) (D3_periodic hp i) EventuallyEq.rfl a).symm.trans
        (D3_weak hL (smooth_D3 hv i) (D3_periodic hp i) (D3_weak hL hv hp EventuallyEq.rfl i) a)
    rw [normL2Pipe_congr_ae heq]
    exact Finset.single_le_sum (f := fun b => normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b v)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

private lemma D3_normH2_le_H3 {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {v : Space3 → F} (hv : ContDiffOn ℝ ∞ v closedPipe)
    (hp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) (i : Fin 3) :
    normH2Pipe Lz (D3 i v) ≤ normH3Pipe Lz v := by
  apply le_of_sq_le_sq _ (show 0 ≤ normH3Pipe Lz v from Real.sqrt_nonneg _)
  have hL_sq : normH2Pipe Lz (D3 i v) ^ 2 = normH1Pipe Lz (D3 i v) ^ 2 +
      ∑ a : Fin 3, ∑ b : Fin 3, normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (D3 i v))) ^ 2 := by
    unfold normH2Pipe normHessL2Pipe
    rw [Real.sq_sqrt (by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hR_sq : normH3Pipe Lz v ^ 2 = normH2Pipe Lz v ^ 2 +
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (weakDerivPipe Lz c v))) ^ 2 := by
    unfold normH3Pipe normD3L2Pipe
    rw [Real.sq_sqrt (by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hL_sq, hR_sq]
  have h1 : normH1Pipe Lz (D3 i v) ^ 2 ≤ normH2Pipe Lz v ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (D3_normH1_le_H2 hL hv hp i) 2
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3,
        normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (D3 i v))) ^ 2) ≤
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (weakDerivPipe Lz c v))) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hbi1 := D3_weak hL (smooth_D3 hv i) (D3_periodic hp i) EventuallyEq.rfl b
    have hbi2 := D3_weak hL (smooth_D3 hv i) (D3_periodic hp i)
      (D3_weak hL hv hp EventuallyEq.rfl i) b
    have hab1 := D3_weak hL (smooth_D3 (smooth_D3 hv i) b) (D3_periodic (D3_periodic hp i) b) hbi1 a
    have hab2 := D3_weak hL (smooth_D3 (smooth_D3 hv i) b) (D3_periodic (D3_periodic hp i) b) hbi2 a
    rw [normL2Pipe_congr_ae (hab1.symm.trans hab2)]
    exact Finset.single_le_sum
      (f := fun c => normL2Pipe Lz (weakDerivPipe Lz a (weakDerivPipe Lz b (weakDerivPipe Lz c v))) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

/-- First-derivative `L⁴` Gagliardo–Nirenberg bound on the pipe:
`‖∂ᵢ v‖_{L⁴} ≤ pipeL4Const Lz * ‖∇ v‖_{L²}^{1/4} * ‖v‖_{H²}^{3/4}`. -/
theorem pipe_partial_L4_le {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {v : Space3 → F} (hv : ContDiffOn ℝ ∞ v closedPipe)
    (hp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) (i : Fin 3) :
    MemLp (partial3 i v) 4 (pipeMeasure Lz) ∧
    normLpPipe Lz 4 (partial3 i v) ≤
      pipeL4Const Lz * normGradL2Pipe Lz v ^ (1 / 4 : ℝ) * normH2Pipe Lz v ^ (3 / 4 : ℝ) := by
  have hae : D3 i v =ᵐ[pipeMeasure Lz] partial3 i v := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using D3_eq i hx.1
  obtain ⟨hm, hbd⟩ := pipe_L4_le_L2_H1 hL (smooth_D3 hv i) (D3_periodic hp i)
  refine ⟨hm.ae_eq hae, ?_⟩
  rw [← normLpPipe_congr_ae hae]
  refine hbd.trans ?_
  have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg (D3_normL2_le_grad hL hv hp i) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h2 := Real.rpow_le_rpow (Real.sqrt_nonneg _) (D3_normH1_le_H2 hL hv hp i) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (pipeL4Const_pos hL).le) h2
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (mul_nonneg (pipeL4Const_pos hL).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))

/-- Second-derivative `L⁴` Gagliardo–Nirenberg bound on the pipe:
`‖∂ᵢ ∂ⱼ v‖_{L⁴} ≤ pipeL4Const Lz * ‖v‖_{H²}^{1/4} * ‖v‖_{H³}^{3/4}`. -/
theorem pipe_partial2_L4_le {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {v : Space3 → F} (hv : ContDiffOn ℝ ∞ v closedPipe)
    (hp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) (i j : Fin 3) :
    MemLp (partial3 i (partial3 j v)) 4 (pipeMeasure Lz) ∧
    normLpPipe Lz 4 (partial3 i (partial3 j v)) ≤
      pipeL4Const Lz * normH2Pipe Lz v ^ (1 / 4 : ℝ) * normH3Pipe Lz v ^ (3 / 4 : ℝ) := by
  have hae : D3 i (D3 j v) =ᵐ[pipeMeasure Lz] partial3 i (partial3 j v) := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have hev : D3 j v =ᶠ[𝓝 x] partial3 j v := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx.1] with y hy using D3_eq j hy
    rw [D3_eq i hx.1]
    unfold partial3
    exact congrArg (fun L => L (basis3 i)) (hev.fderiv_eq (𝕜 := ℝ))
  obtain ⟨hm, hbd⟩ := pipe_L4_le_L2_H1 hL (smooth_D3 (smooth_D3 hv j) i)
    (D3_periodic (D3_periodic hp j) i)
  refine ⟨hm.ae_eq hae, ?_⟩
  rw [← normLpPipe_congr_ae hae]
  refine hbd.trans ?_
  have hL2 : normL2Pipe Lz (D3 i (D3 j v)) ≤ normH2Pipe Lz v :=
    ((D3_normL2_le_grad hL (smooth_D3 hv j) (D3_periodic hp j) i).trans
      (normGradL2Pipe_le_normH1Pipe (D3 j v))).trans (D3_normH1_le_H2 hL hv hp j)
  have hH1 : normH1Pipe Lz (D3 i (D3 j v)) ≤ normH3Pipe Lz v :=
    (D3_normH1_le_H2 hL (smooth_D3 hv j) (D3_periodic hp j) i).trans (D3_normH2_le_H3 hL hv hp j)
  have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg hL2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h2 := Real.rpow_le_rpow (Real.sqrt_nonneg _) hH1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (pipeL4Const_pos hL).le) h2
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (mul_nonneg (pipeL4Const_pos hL).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))

/-- First-derivative `L∞` Agmon bound on the pipe:
`‖∂ᵢ v‖_{L∞} ≤ pipeAgmonNoWallConst Lz * ‖v‖_{H²}^{1/2} * ‖v‖_{H³}^{1/2}`. -/
theorem pipe_partial_Linf_le {Lz : ℝ} (hL : 0 < Lz) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {v : Space3 → F} (hv : ContDiffOn ℝ ∞ v closedPipe)
    (hp : ∀ x ∈ PipeOpen, v (shiftZ Lz x) = v x) (i : Fin 3) :
    MemLp (partial3 i v) ∞ (pipeMeasure Lz) ∧
    normLinfPipe Lz (partial3 i v) ≤
      pipeAgmonNoWallConst Lz * normH2Pipe Lz v ^ (1 / 2 : ℝ) * normH3Pipe Lz v ^ (1 / 2 : ℝ) := by
  have hae : D3 i v =ᵐ[pipeMeasure Lz] partial3 i v := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using D3_eq i hx.1
  obtain ⟨hm, hbd⟩ := pipe_Linf_le_H1_H2 hL (smooth_D3 hv i) (D3_periodic hp i)
  refine ⟨hm.ae_eq hae, ?_⟩
  change normLpPipe Lz ∞ (partial3 i v) ≤ _
  rw [← normLpPipe_congr_ae hae]
  refine hbd.trans ?_
  have h1 := Real.rpow_le_rpow (Real.sqrt_nonneg _) (D3_normH1_le_H2 hL hv hp i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 := Real.rpow_le_rpow (Real.sqrt_nonneg _) (D3_normH2_le_H3 hL hv hp i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (pipeAgmonNoWallConst_pos hL).le) h2
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (mul_nonneg (pipeAgmonNoWallConst_pos hL).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))

/-! ## 4. Hölder `L⁴ × L⁴ → L²` Product Bounds on `pipeMeasure Lz` -/

private lemma holder_four_four : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h4 : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨h4, h4⟩),
    ← ENNReal.ofReal_toReal h2, ENNReal.toReal_add h4 h4]
  norm_num

/-- Hölder `L⁴ × L⁴ → L²` product bound for scalar multiplication on `pipeMeasure Lz`. -/
theorem pipe_L4_prod_le {Lz : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space3 → ℝ} {g : Space3 → F}
    (hf : MemLp f 4 (pipeMeasure Lz)) (hg : MemLp g 4 (pipeMeasure Lz)) :
    MemLp (fun x => f x • g x) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (fun x => f x • g x) ≤ normLpPipe Lz 4 f * normLpPipe Lz 4 g := by
  have := holder_four_four
  have he : eLpNorm (fun x => f x • g x) 2 (pipeMeasure Lz) ≤
      eLpNorm f 4 (pipeMeasure Lz) * eLpNorm g 4 (pipeMeasure Lz) :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 4) (q := 4) (by norm_num)
  refine ⟨he.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top), ?_⟩
  unfold normL2Pipe normLpPipe
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) he

/-- Hölder `L⁴ × L⁴ → L²` product bound for pointwise norms on `pipeMeasure Lz`. -/
theorem pipe_L4_norm_mul_le {Lz : ℝ} {E F : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Space3 → E} {g : Space3 → F}
    (hf : MemLp f 4 (pipeMeasure Lz)) (hg : MemLp g 4 (pipeMeasure Lz)) :
    MemLp (fun x => ‖f x‖ * ‖g x‖) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (fun x => ‖f x‖ * ‖g x‖) ≤ normLpPipe Lz 4 f * normLpPipe Lz 4 g := by
  have hfn : MemLp (fun x => ‖f x‖) 4 (pipeMeasure Lz) := hf.norm
  have hgn : MemLp (fun x => ‖g x‖) 4 (pipeMeasure Lz) := hg.norm
  obtain ⟨hm, hbd⟩ := pipe_L4_prod_le hfn hgn
  refine ⟨hm, hbd.trans_eq ?_⟩
  unfold normLpPipe
  rw [eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable]

/-! ## 5. Disk-to-Pipe Norm Lifts -/

private lemma disk_lift_continuousOn {F : Type} [NormedAddCommGroup F]
    {g : Space2 → F} (hg : ContinuousOn g ClosedDisk) :
    ContinuousOn (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) closedPipe := by
  have hproj : Continuous (fun x : Space3 => mkSpace2 (x 0) (x 1)) := by
    have he : (fun x : Space3 => mkSpace2 (x 0) (x 1)) =
        fun x => x 0 • basis2 0 + x 1 • basis2 1 := by
      funext x; ext c; fin_cases c <;> simp [mkSpace2, basis2]
    rw [he]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).smul continuous_const).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).smul continuous_const)
  exact hg.comp hproj.continuousOn fun x hx => by
    have hx' : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
    simpa [ClosedDisk, mkSpace2] using hx'

/-- Lifting a continuous function on `ClosedDisk` to the pipe multiplies `L^p` by `Lz^(1/p)`. -/
theorem disk_lift_Lp_eq {Lz : ℝ} (hL : 0 < Lz) {p : ℕ} (hp : 0 < p) {F : Type}
    [NormedAddCommGroup F] {g : Space2 → F} (hg : ContinuousOn g ClosedDisk) :
    MemLp (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) p (pipeMeasure Lz) ∧
    normLpPipe Lz p (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) =
      Lz ^ (1 / (p : ℝ)) * normLpDisk p g := by
  have hlc := disk_lift_continuousOn hg
  refine ⟨pipe_memLp_of_continuousOn p hlc, ?_⟩
  have hmp := pipeDiskEquiv_preserving Lz
  have hi_pipe : Integrable (fun x : Space3 => ‖g (mkSpace2 (x 0) (x 1))‖ ^ p) (pipeMeasure Lz) :=
    continuous_pipe_integrable (hlc.norm.pow p)
  have hi_prod := (hmp.integrable_comp hi_pipe.aestronglyMeasurable).mpr hi_pipe
  have hcomp_eq : (fun q : Space2 × ℝ => ‖g (mkSpace2 ((pipeDiskEquiv q) 0) ((pipeDiskEquiv q) 1))‖ ^ p) =
      fun q : Space2 × ℝ => ‖g q.1‖ ^ p := by
    funext ⟨x', z⟩
    have hmk : mkSpace2 ((pipeDiskEquiv (x', z)) 0) ((pipeDiskEquiv (x', z)) 1) = x' := by
      rw [pipeDiskEquiv_apply]; ext c; fin_cases c <;> simp [mkSpace2, mkSpace3]
    simp only [hmk]
  have hint_eq : (∫ x in PipeFund Lz, ‖g (mkSpace2 (x 0) (x 1))‖ ^ p) =
      Lz * ∫ x' in Disk, ‖g x'‖ ^ p := by
    change (∫ x, ‖g (mkSpace2 (x 0) (x 1))‖ ^ p ∂pipeMeasure Lz) = _
    rw [← hmp.integral_comp pipeDiskEquiv.measurableEmbedding (fun x : Space3 => ‖g (mkSpace2 (x 0) (x 1))‖ ^ p)]
    have hi_prod' : Integrable (fun q : Space2 × ℝ => ‖g q.1‖ ^ p)
        (diskMeasure.prod (volume.restrict (Ioo (0 : ℝ) Lz))) := by
      rwa [← hcomp_eq]
    rw [hcomp_eq, integral_prod _ hi_prod']
    simp only [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hL.le, smul_eq_mul]
    exact integral_const_mul Lz (fun x' => ‖g x'‖ ^ p)
  rw [pipe_normLp_pow_eq_integral hp hlc, disk_normLp_pow_eq_integral hp hg] at hint_eq
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpow := congrArg (fun u : ℝ => u ^ (1 / (p : ℝ))) hint_eq
  dsimp only at hpow
  have hLp_nn : 0 ≤ normLpPipe Lz p (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) := ENNReal.toReal_nonneg
  have hLd_nn : 0 ≤ normLpDisk p g := ENNReal.toReal_nonneg
  have hlhs : (normLpPipe Lz p (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) ^ p) ^ (1 / (p : ℝ)) =
      normLpPipe Lz p (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) := by
    rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hLp_nn,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hrhs : (Lz * normLpDisk p g ^ p) ^ (1 / (p : ℝ)) = Lz ^ (1 / (p : ℝ)) * normLpDisk p g := by
    rw [Real.mul_rpow hL.le (pow_nonneg hLd_nn p),
      ← Real.rpow_natCast _ p, ← Real.rpow_mul hLd_nn,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- Lifting a continuous function on `ClosedDisk` to the pipe multiplies `L²` by `Lz^(1/2)`. -/
theorem disk_lift_L2_eq {Lz : ℝ} (hL : 0 < Lz) {F : Type} [NormedAddCommGroup F]
    {g : Space2 → F} (hg : ContinuousOn g ClosedDisk) :
    MemLp (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) 2 (pipeMeasure Lz) ∧
    normL2Pipe Lz (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) =
      Lz ^ (1 / 2 : ℝ) * normL2Disk g := by
  simpa [normL2Pipe, normL2Disk] using disk_lift_Lp_eq hL (p := 2) (by norm_num) hg

/-- Lifting a continuous function on `ClosedDisk` to the pipe multiplies `L⁴` by `Lz^(1/4)`. -/
theorem disk_lift_L4_le {Lz : ℝ} (hL : 0 < Lz) {F : Type} [NormedAddCommGroup F]
    {g : Space2 → F} (hg : ContinuousOn g ClosedDisk) :
    MemLp (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) 4 (pipeMeasure Lz) ∧
    normLpPipe Lz 4 (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) ≤
      Lz ^ (1 / 4 : ℝ) * normLpDisk 4 g := by
  obtain ⟨hm, heq⟩ := disk_lift_Lp_eq hL (p := 4) (by norm_num) hg
  exact ⟨by simpa using hm, by simpa using heq.le⟩

/-- Lifting a continuous function on `ClosedDisk` to the pipe preserves `L∞`. -/
theorem disk_lift_Linf_le {Lz : ℝ} {F : Type} [NormedAddCommGroup F]
    {g : Space2 → F} (hg : ContinuousOn g ClosedDisk) :
    MemLp (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) ∞ (pipeMeasure Lz) ∧
    normLinfPipe Lz (fun x : Space3 => g (mkSpace2 (x 0) (x 1))) ≤ normLinfDisk g := by
  have hlc := disk_lift_continuousOn hg
  refine ⟨pipe_memLp_of_continuousOn ∞ hlc, ?_⟩
  let π : Space3 → Space2 := fun x => mkSpace2 (x 0) (x 1)
  have hπ_cont : Continuous π := by
    have he : π = fun x => x 0 • basis2 0 + x 1 • basis2 1 := by
      funext x; ext c; fin_cases c <;> simp [π, mkSpace2, basis2]
    rw [he]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).smul continuous_const).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).smul continuous_const)
  have hqmp : QuasiMeasurePreserving π (pipeMeasure Lz) diskMeasure := by
    refine ⟨hπ_cont.measurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
    rw [Measure.map_apply hπ_cont.measurable hs]
    have hmp := pipeDiskEquiv_preserving Lz
    rw [← hmp.measure_preimage_emb pipeDiskEquiv.measurableEmbedding]
    have hpre : pipeDiskEquiv ⁻¹' (π ⁻¹' s) = s ×ˢ univ := by
      ext ⟨x', z⟩
      have hmk : π (pipeDiskEquiv (x', z)) = x' := by
        rw [pipeDiskEquiv_apply]; ext c; fin_cases c <;> simp [π, mkSpace2, mkSpace3]
      simp [hmk]
    rw [hpre, Measure.prod_prod, hs0, zero_mul]
  have hg_meas : AEStronglyMeasurable g diskMeasure :=
    (hg.mono disk_sub_closed).aestronglyMeasurable disk_isOpen.measurableSet
  have hgp_meas : AEStronglyMeasurable (fun x => g (π x)) (pipeMeasure Lz) :=
    (hlc.mono (fun _ hx => open_sub_closed hx.1)).aestronglyMeasurable (fund_measurable Lz)
  have hae_disk : ∀ᵐ y ∂diskMeasure, ‖g y‖ₑ ≤ eLpNormEssSup g diskMeasure :=
    ae_le_eLpNormEssSup
  have hae_pipe : ∀ᵐ x ∂pipeMeasure Lz, ‖g (π x)‖ₑ ≤ eLpNormEssSup g diskMeasure :=
    hqmp.ae hae_disk
  have heLp : eLpNorm (fun x => g (π x)) ∞ (pipeMeasure Lz) ≤ eLpNorm g ∞ diskMeasure := by
    rw [eLpNorm_exponent_top hgp_meas, eLpNorm_exponent_top hg_meas]
    exact essSup_le_of_ae_le _ hae_pipe
  have hdisk_lt : eLpNorm g ∞ diskMeasure < ⊤ := by
    obtain ⟨M, hM⟩ := closedDisk_compact.bddAbove_image hg.norm
    rw [eLpNorm_exponent_top hg_meas]
    refine (eLpNormEssSup_le_of_ae_bound (C := max M 0) ?_).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [ae_restrict_mem disk_isOpen.measurableSet] with y hy
    exact (hM (mem_image_of_mem _ (disk_sub_closed hy))).trans (le_max_left _ _)
  unfold normLinfPipe normLinfDisk normLpPipe normLpDisk
  exact ENNReal.toReal_mono hdisk_lt.ne heLp

end PipePoiseuille
