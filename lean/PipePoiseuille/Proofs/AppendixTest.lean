-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.All
public import PipePoiseuille.Proofs.HighPipeStokesGen

/-!
# Lemma E.2, second inequality on positive time slices

The equation for the physical response has right side `-F`. Its weighted
fluctuation has right side `weightedForce Lz σ F`. For a mean-free source
this is simply `-exp (σ * t) • F t`.

Theorems `level2` and `level2_of_mean_free` use the actual norms.
For subsequent estimates `stokes_slice_ineq` accepts upper bounds and
gives the derivative explicitly as twice `gradWork`.

The time differentiation and Stokes test below adapt the private arguments
of `DrivenStokes`. The pressure approximation and the stationary bound use
`stokes_pressure_interpolation` and `pipe_stokes_H2_general`, respectively.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace AppendixTest
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-- The regularity and trace clauses of `DrivenOn`, with arbitrary source `-F`. -/
def GeneralOn (F : RealFlow) (Lz ν : ℝ) (u₀ : Space3 → Space3) (Tmax : ℝ)
    (u : RealFlow) (P : ℝ → Space3 → ℝ) : Prop :=
  0 < Tmax ∧
  (∀ t : ℝ, 0 ≤ t → t < Tmax → InH10SigmaPipeR Lz (u t)) ∧
  (∀ᵐ x ∂pipeMeasure Lz, u 0 x = u₀ x) ∧
  (∀ t₀ : ℝ, 0 ≤ t₀ → t₀ < Tmax → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, 0 ≤ t → t < Tmax → |t - t₀| < δ → normH1Pipe Lz (fun x => u t x - u t₀ x) < ε) ∧
  (∀ T : ℝ, 0 < T → T < Tmax →
    IntegrableOn (fun t : ℝ => normH2Pipe Lz (u t) ^ 2) (Ioo (0 : ℝ) T) volume) ∧
  (∀ t : ℝ, 0 < t → t < Tmax →
    ContDiffOn ℝ ∞ (u t) PipeOpen ∧ IsAxialPeriodic Lz (u t) ∧
    ContDiffOn ℝ ∞ (P t) PipeOpen ∧ IsAxialPeriodic Lz (P t) ∧
    (∀ x : Space3, radSq3 x = 1 → u t x = 0)) ∧
  (ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) ∧
    ∀ t ∈ Ioo (0 : ℝ) Tmax, InH2Pipe Lz (u t) ∧ InH3Pipe Lz (u t) ∧
      ContDiffOn ℝ ∞ (P t) closedPipe) ∧
  (∀ t : ℝ, 0 < t → t < Tmax → ∀ x : Space3, x ∈ PipeOpen →
    deriv (fun s : ℝ => u s x) t - ν • lap3R (u t) x + poiseuilleV x • partial3 2 (u t) x +
      mkSpace3 0 0 (-2 * WfieldR (u t) x) + grad3R (P t) x = -F t x ∧ div3R (u t) x = 0)

/-- Signed force in the weighted fluctuation equation. -/
def weightedForce (Lz σ : ℝ) (F : RealFlow) : RealFlow :=
  fun t x => -fluctuation Lz σ t (F t) x

theorem weightedForce_eq (Lz σ : ℝ) (F : RealFlow) (t : ℝ) :
    weightedForce Lz σ F t = nonZeroAxialR Lz (fun x => -Real.exp (σ * t) • F t x) := by
  funext x
  unfold weightedForce fluctuation nonZeroAxialR axialMeanR
  rw [integral_smul, smul_comm Lz⁻¹ (-Real.exp (σ * t)), ← smul_sub, neg_smul]

theorem weightedForce_of_mean_free {Lz σ t : ℝ} {F : RealFlow}
    (hF : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz (F t) x = 0) :
    weightedForce Lz σ F t =ᵐ[pipeMeasure Lz] fun x => -Real.exp (σ * t) • F t x := by
  filter_upwards [hF] with x hx
  simp [weightedForce, fluctuation, nonZeroAxialR, hx]

theorem norm_weightedForce_of_mean_free {Lz σ t : ℝ} {F : RealFlow}
    (hF : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz (F t) x = 0) :
    normL2Pipe Lz (weightedForce Lz σ F t) = Real.exp (σ * t) * normL2Pipe Lz (F t) := by
  rw [normL2Pipe_congr_ae (weightedForce_of_mean_free hF), normL2Pipe_smul, abs_neg,
    abs_of_pos (Real.exp_pos _)]

/-- The weighted momentum equation after subtracting the axial mean. -/
theorem fluctuation_equation {F : RealFlow} {Lz ν σ T t : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : GeneralOn F Lz ν u₀ T u P)
    (ht : t ∈ Ioo (0 : ℝ) T) {x : Space3} (hx : x ∈ PipeOpen) :
    let v := fun s => fluctuation Lz σ s (u s)
    deriv (fun s => v s x) t - ν • lap3R (v t) x + poiseuilleV x • partial3 2 (v t) x +
      fluctuation Lz σ t (grad3R (P t)) x =
    σ • v t x + (2 : ℝ) • pipeLift x (v t x) + weightedForce Lz σ F t x := by
  obtain ⟨_,_,_,_,_,hreg,hjoint,he⟩ := hs
  obtain ⟨hu,hup,hp,_,_⟩ := hreg t ht.1 ht.2
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 T ×ˢ PipeOpen) :=
    hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) (fun _ h => (show _ < (1 : ℝ) from h).le))
  let d := fun y => deriv (fun s => u s y) t
  have hd : IntegrableOn (fun z => d (setAxial (x,z))) (Ioo 0 Lz) :=
    (mean_time_vector (Lz := Lz) hc ht (x := mkSpace2 (x 0) (x 1)) hx).1.continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have heq (y) (hy : y ∈ PipeOpen) := (he t ht.1 ht.2 y hy).1
  simp_rw [pipeLift_neg] at heq
  have h := difference_momentum (μ := σ) (t := t) (ν := ν) (f := F t)
    hx hu.continuousOn hd (lap_continuous hu) (partial3_smooth hu 2).continuousOn (grad_continuous hp) heq
  dsimp only [weightedForce]
  rw [← sub_eq_add_neg]
  rw [fluctuation_time hc ht hx,fluctuation_lap hL hu hup hx,fluctuation_partial hL hu hup hx,
    add_sub_assoc, add_assoc (σ • _), add_assoc (σ • _), h, add_sub_assoc]

/-- Real mean-free Stokes action. Subtract the projection of the negative
Laplacian onto the closed space of zero-axial-mean pressure gradients. -/
def stokesAction {Lz : ℝ} {v : Space3 → Space3}
    (hΔ : MemLp (lap3R v) 2 (pipeMeasure Lz)) : PipeSlice Lz :=
  haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  let Δ := hΔ.toLp (lap3R v)
  (-Δ) + (closedZeroAxialGradSubmodule Lz).starProjection Δ

/-- The operator above is the orthogonal projection of `-Δv` onto the
orthogonal complement of the mean-free pressure gradients. -/
theorem stokesAction_eq_projection {Lz : ℝ} {v : Space3 → Space3}
    (hΔ : MemLp (lap3R v) 2 (pipeMeasure Lz)) :
    haveI : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
      (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
    stokesAction hΔ = (closedZeroAxialGradSubmodule Lz)ᗮ.starProjection (-hΔ.toLp (lap3R v)) := by
  have : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  dsimp only [stokesAction]
  rw [Submodule.starProjection_orthogonal_val, map_neg, sub_neg_eq_add]

theorem stokesAction_orthogonal {Lz : ℝ} {v : Space3 → Space3}
    (hΔ : MemLp (lap3R v) 2 (pipeMeasure Lz)) {g : PipeSlice Lz}
    (hg : g ∈ closedZeroAxialGradSubmodule Lz) :
    inner ℝ g (stokesAction hΔ) = 0 := by
  have : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  let Δ := hΔ.toLp (lap3R v)
  have he : stokesAction hΔ = -(Δ - (closedZeroAxialGradSubmodule Lz).starProjection Δ) := by
    unfold stokesAction
    dsimp only [Δ]
    abel
  rw [he, real_inner_comm, inner_neg_left, Submodule.starProjection_inner_eq_zero Δ g hg, neg_zero]

/-- Closed-tube smoothness gives an actual square-integrable Laplacian. -/
theorem lap_memLp {Lz T t : ℝ} {w : RealFlow}
    (hw : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 p.2) (closedTube T))
    (ht : t ∈ Ioo (0 : ℝ) T) : MemLp (lap3R (w t)) 2 (pipeMeasure Lz) := by
  have hc : ContinuousOn (fun x => lapWithin T (fun p => w p.1 p.2) (t, x)) closedPipe :=
    (lapWithin_smooth hw).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx => ⟨ht, hx⟩
  refine (continuousOn_closedPipe_memLp hc).ae_eq ?_
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  exact lapWithin_eq hw (p := (t, x)) ⟨ht, hx.1⟩

namespace GeneralOn

variable {F u : RealFlow} {Lz ν Tmax t : ℝ} {u₀ : Space3 → Space3} {P : ℝ → Space3 → ℝ}

theorem fluctuation_lap_memLp (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (hL : 0 < Lz) (σ : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    MemLp (lap3R (fluctuation Lz σ t (u t))) 2 (pipeMeasure Lz) :=
  lap_memLp (w := fun s => fluctuation Lz σ s (u s))
    (fluctuation_closed_smooth hL.le σ hs.2.2.2.2.2.2.1.1) ht

theorem fluctuation_periodic (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (σ : ℝ) (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    IsAxialPeriodic Lz (fluctuation Lz σ t (u t)) := fun x => by
  unfold fluctuation nonZeroAxialR
  rw [(hs.2.2.2.2.2.1 t ht.1 ht.2).2.1 x]
  rfl

end GeneralOn

/-! ## Stationary estimate with a smooth pressure -/

/-- Extend the pressure by zero outside the closed pipe. Periodicity reaches
the wall by taking an interior limit along each radius. -/
private lemma periodic_pressure {Lz : ℝ} {p : Space3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p closedPipe) (hper : ∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) :
    ∃ q : Space3 → ℝ, ContDiffOn ℝ ∞ q closedPipe ∧ IsAxialPeriodic Lz q ∧ EqOn q p closedPipe := by
  let q := closedPipe.indicator p
  have hq : EqOn q p closedPipe := fun _ hx => Set.indicator_of_mem hx _
  refine ⟨q, hp.congr hq, ?_, hq⟩
  intro x
  by_cases hx : x ∈ closedPipe
  · have hx' : shiftZ Lz x ∈ closedPipe := hx
    rw [hq hx', hq hx]
    have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨r, hr, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
    have hi (n : ℕ) : r n • x ∈ PipeOpen := by
      change (r n * x 0) ^ 2 + (r n * x 1) ^ 2 < 1
      rw [mul_pow, mul_pow, ← mul_add]
      have hr2 := pow_lt_one₀ (hr n).1.le (hr n).2 (by decide : 2 ≠ 0)
      exact (mul_le_of_le_one_right (sq_nonneg _) (show x 0 ^ 2 + x 1 ^ 2 ≤ 1 from hx)).trans_lt hr2
    have ht : Tendsto (fun n => r n • x) atTop (𝓝[closedPipe] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => open_sub_closed (hi n)⟩
      simpa only [one_smul] using hlim.smul (tendsto_const_nhds (x := x))
    have hshift : Continuous (shiftZ Lz) := by
      have he : shiftZ Lz = fun y => y + mkSpace3 0 0 Lz := by
        funext y
        ext i
        fin_cases i <;> simp [shiftZ, mkSpace3]
      rw [he]
      exact continuous_id.add continuous_const
    have hsp : ContinuousOn (fun y => p (shiftZ Lz y)) closedPipe :=
      hp.continuousOn.comp hshift.continuousOn (fun _ hy => hy)
    exact tendsto_nhds_unique ((hsp x hx).tendsto.comp ht)
      (((hp.continuousOn x hx).tendsto.comp ht).congr fun n => (hper _ (hi n)).symm)
  · have hx' : shiftZ Lz x ∉ closedPipe := hx
    simp [q, hx, hx']

/-- The stationary estimate for one pressure approximant. Only its gradient
on the open pipe enters the norm. -/
private lemma stokes_elliptic_smooth_pressure {Lz : ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    {w : Space3 → Space3} (hw : ContDiffOn ℝ ∞ w closedPipe) (hw_per : IsAxialPeriodic Lz w)
    (hw_wall : ∀ x, radSq3 x = 1 → w x = 0) (hw_div : ∀ x ∈ PipeOpen, div3R w x = 0)
    (hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo 0 Lz, w (mkSpace3 (x 0) (x 1) z) = 0)
    (hlap_m : MemLp (lap3R w) 2 (pipeMeasure Lz))
    {p : Space3 → ℝ} (hp : ContDiffOn ℝ ∞ p closedPipe)
    (hper : ∀ x ∈ PipeOpen, p (shiftZ Lz x) = p x) (hgp : MemLp (grad3R p) 2 (pipeMeasure Lz)) :
    normH2Pipe Lz w ≤ stokesKe Lz hL HL * ‖-hlap_m.toLp (lap3R w) + hgp.toLp (grad3R p)‖ := by
  obtain ⟨q, hq, hqp, hqe⟩ := periodic_pressure hp hper
  let Δ : Space3 → Space3 := fun x => ∑ i : Fin 3, pipeD i (pipeD i w) x
  let G : Space3 → Space3 := fun x =>
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv (fun i => pipeD i p x)
  let S : Space3 → Space3 := fun x => -Δ x + G x
  have hΔ : ContDiffOn ℝ ∞ Δ closedPipe := ContDiffOn.sum fun i _ => pipeD_smooth (pipeD_smooth hw i) i
  have hG : ContDiffOn ℝ ∞ G closedPipe :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => pipeD_smooth hp i)
  have hS : ContDiffOn ℝ ∞ S closedPipe := hΔ.neg.add hG
  have he (x : Space3) (hx : x ∈ PipeOpen) : -lap3R w x + grad3R p x = S x := by
    have hwo := hw.mono open_sub_closed
    have heΔ : lap3R w x = Δ x := by
      rw [lap_vector (hwo.differentiableOn (by simp))
        (fun i => (partial3_smooth hwo i).differentiableOn (by simp)) hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pipeD_eq_partial3 _ i hx]
      have hi : partial3 i w =ᶠ[𝓝 x] pipeD i w := by
        filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using (pipeD_eq_partial3 w i hy).symm
      exact congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) hi.fderiv_eq
    have heG : grad3R p x = G x := by
      ext i
      exact (pipeD_eq_partial3 p i hx).symm
    rw [heΔ, heG]
  have heq (x : Space3) (hx : x ∈ PipeOpen) : -((1 : ℝ) • lap3R w x) + grad3R q x = S x := by
    have heqp : q =ᶠ[𝓝 x] p := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hqe (open_sub_closed hy)
    have hgrad : grad3R q x = grad3R p x := by
      ext i
      change partial3 i q x = partial3 i p x
      unfold partial3
      rw [heqp.fderiv_eq]
    rw [one_smul, hgrad, he x hx]
  have hb := (pipe_stokes_H2_general hL HL one_pos hw hq hS hw_per hqp hw_wall hw_div hw_zero heq).1
  rw [one_mul] at hb
  refine hb.trans_eq (congrArg (stokesKe Lz hL HL * ·) ?_)
  rw [Lp.norm_def]
  apply normL2Pipe_congr_ae
  filter_upwards [ae_restrict_mem (fund_measurable Lz),
    Lp.coeFn_add (-hlap_m.toLp (lap3R w)) (hgp.toLp (grad3R p)),
    Lp.coeFn_neg (hlap_m.toLp (lap3R w)), hlap_m.coeFn_toLp, hgp.coeFn_toLp] with x hx ha hn hl hg
  rw [ha, Pi.add_apply, hn, Pi.neg_apply, hl, hg, he x hx.1]

private lemma fluctuation_zero_axial {Lz μ t : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : ContinuousOn f PipeOpen) {x : Space3} (hx : x ∈ PipeOpen) :
    ∫ z in Ioo (0 : ℝ) Lz, fluctuation Lz μ t f (mkSpace3 (x 0) (x 1) z) = 0 := by
  have hi : IntegrableOn (fun z => f (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
    axial_integrable Lz hx hf
  have hmc (z : ℝ) : axialMeanR Lz f (mkSpace3 (x 0) (x 1) z) = axialMeanR Lz f x := by
    unfold axialMeanR; simp [mkSpace3]
  unfold fluctuation nonZeroAxialR
  simp_rw [hmc]
  rw [integral_smul, integral_sub hi (integrableOn_const (by simp)), setIntegral_const,
    Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
  unfold axialMeanR
  rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_self, smul_zero]

private lemma closedPipe_slab_compact (Lz : ℝ) :
    IsCompact {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} := by
  have he : Prod.snd '' (Icc (0 : ℝ) 0 ×ˢ (closedPipe ∩ {x : Space3 | 0 ≤ x 2 ∧ x 2 ≤ Lz})) =
      {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} := by
    ext x
    exact ⟨by rintro ⟨⟨s, y⟩, ⟨_, hy⟩, rfl⟩; exact hy, fun hx => ⟨(0, x), ⟨⟨le_rfl, le_rfl⟩, hx⟩, rfl⟩⟩
  rw [← he]
  exact (slabBox_compact 0 0 Lz).image continuous_snd

private lemma inner_gradient_zero {Lz : ℝ} (hL : 0 < Lz) {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v closedPipe) (hp : IsAxialPeriodic Lz v)
    (hb : ∀ x, radSq3 x = 1 → v x = 0) (hd : ∀ x ∈ PipeOpen, div3R v x = 0)
    (hm : MemLp v 2 (pipeMeasure Lz)) {g : PipeSlice Lz}
    (hg : g ∈ closedZeroAxialGradSubmodule Lz) :
    inner ℝ (hm.toLp v) g = 0 := by
  have hc : g ∈ closure (zeroAxialGradSubmodule Lz : Set (PipeSlice Lz)) := hg
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp hc
  have hz (n : ℕ) : inner ℝ (hm.toLp v) (a n) = 0 := by
    obtain ⟨p, hsm, hper, _, he⟩ := ha n
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (pressure_work_zero hL hv hp hb hd hsm hper).2
    filter_upwards [hm.coeFn_toLp, he] with x hx hx'
    rw [hx, hx', real_inner_comm]
  exact tendsto_nhds_unique (tendsto_const_nhds.inner hlim)
    (tendsto_const_nhds.congr fun n => (hz n).symm)

/-! ## Time derivative of `‖∇ w(t)‖² / 2` and slicewise Stokes inequality -/

/-- Work integral for the derivative of half the squared gradient norm.
The integrand uses derivatives within the closed tube to include the wall. -/
def gradWork (Lz Tmax : ℝ) (w : RealFlow) (t : ℝ) : ℝ :=
  let D := fun i => alongWithin Tmax (axisDir i) (fun q => w q.1 q.2)
  ∫ x, ∑ i : Fin 3, inner ℝ (alongWithin Tmax Tdirection (D i) (t, x)) (D i (t, x)) ∂pipeMeasure Lz

private lemma time_rate {T t : ℝ} {w : Field} (hw : ContDiffOn ℝ ∞ w (closedTube T))
    (ht : t ∈ Ioo (0 : ℝ) T) {x : Space3} (hx : x ∈ closedPipe) :
    HasDerivAt (fun r => w (r, x)) (alongWithin T Tdirection w (t, x)) t := by
  have hd := (hw.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hl : HasDerivAt (fun r : ℝ => (r, x)) Tdirection t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hm : MapsTo (fun r : ℝ => (r, x)) (Ioo (0 : ℝ) T) (closedTube T) :=
    fun _ hr => ⟨hr, hx⟩
  exact (hd.comp_hasDerivWithinAt t hl.hasDerivWithinAt hm).hasDerivAt (isOpen_Ioo.mem_nhds ht)

private lemma time_smooth {T t : ℝ} {w : RealFlow}
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => w q.1 q.2) (closedTube T))
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ContDiffOn ℝ ∞ (fun x => deriv (fun s => w s x) t) closedPipe := by
  refine ((alongWithin_smooth hw Tdirection).comp (f := fun x : Space3 => (t, x))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩).congr ?_
  exact fun _ hx => (time_rate hw ht hx).deriv

set_option maxHeartbeats 800000 in
/-- Differentiate under the integral on a compact subinterval, commute time
and space derivatives, and use the no-slip condition on the time derivative. -/
private lemma gradient_test {Lz Tmax t : ℝ} {w : RealFlow} (hL : 0 < Lz)
    (hw_joint : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => w q.1 q.2) (closedTube Tmax))
    (hper : ∀ s ∈ Ioo (0 : ℝ) Tmax, IsAxialPeriodic Lz (w s))
    (hwall : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ x, radSq3 x = 1 → w s x = 0)
    (hdiv : ∀ s ∈ Ioo (0 : ℝ) Tmax, ∀ x ∈ PipeOpen, div3R (w s) x = 0)
    (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hdt_m : MemLp (fun x => deriv (fun s => w s x) t) 2 (pipeMeasure Lz))
    (hlap_m : MemLp (lap3R (w t)) 2 (pipeMeasure Lz)) :
    let dt_E := hdt_m.toLp (fun x => deriv (fun s => w s x) t)
    HasDerivAt (fun s => normGradL2Pipe Lz (w s) ^ 2 / 2) (gradWork Lz Tmax w t) t ∧
      inner ℝ dt_E (stokesAction hlap_m) = gradWork Lz Tmax w t := by
  intro dt_E
  let lap_E := hlap_m.toLp (lap3R (w t))
  have : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  let W : Field := fun p => w p.1 p.2
  have hw_open : ContDiffOn ℝ ∞ W (Tube Tmax) := hw_joint.mono (tube_sub_closedTube Tmax)
  let D_sp (i : Fin 3) := alongWithin Tmax (axisDir i) W
  let D_tsp (i : Fin 3) := alongWithin Tmax Tdirection (D_sp i)
  have hD_sp_sm (i : Fin 3) : ContDiffOn ℝ ∞ (D_sp i) (closedTube Tmax) :=
    alongWithin_smooth hw_joint _
  have hD_tsp_sm (i : Fin 3) : ContDiffOn ℝ ∞ (D_tsp i) (closedTube Tmax) :=
    alongWithin_smooth (hD_sp_sm i) _
  have hD_sp_eq (i : Fin 3) {s : ℝ} (hs_m : s ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ PipeOpen) :
      D_sp i (s, x) = partial3 i (w s) x := by
    exact (alongWithin_eq_along (p := (s,x)) (w := fun p => w p.1 p.2)
      (e := axisDir i) (T := Tmax) ⟨hs_m, hx⟩).trans
        (axis_slice (hw_joint.mono (tube_sub_closedTube Tmax)) (p := (s,x)) ⟨hs_m, hx⟩ i).symm
  have hD_sp_deriv (i : Fin 3) {s : ℝ} (hs_m : s ∈ Ioo (0 : ℝ) Tmax) {x : Space3} (hx : x ∈ closedPipe) :
      HasDerivAt (fun r => D_sp i (r, x)) (D_tsp i (s, x)) s := by
    exact time_rate (hD_sp_sm i) hs_m hx
  -- Bound the derivative on a compact time interval and one closed period.
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  set ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_sub : Metric.closedBall t ε ⊆ Ioo (0 : ℝ) Tmax := fun s hs_m => by
    rw [Metric.mem_closedBall] at hs_m
    have hε_eq : ε = δ / 2 := rfl
    exact hδ_sub (show dist s t < δ by linarith)
  let F : ℝ → Space3 → ℝ := fun s x => (∑ i : Fin 3, ‖D_sp i (s, x)‖ ^ 2) / 2
  let F' : ℝ → Space3 → ℝ := fun s x => ∑ i : Fin 3, inner ℝ (D_tsp i (s, x)) (D_sp i (s, x))
  have hF'_cont : ContinuousOn (fun q : ℝ × Space3 => F' q.1 q.2) (Ioo (0 : ℝ) Tmax ×ˢ closedPipe) :=
    continuousOn_finsetSum _ fun i _ => (hD_tsp_sm i).continuousOn.inner (hD_sp_sm i).continuousOn
  have hK_comp : IsCompact (Metric.closedBall t ε ×ˢ ({x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz})) :=
    (isCompact_closedBall t ε).prod (closedPipe_slab_compact Lz)
  have hK_sub : Metric.closedBall t ε ×ˢ {x : Space3 | radSq3 x ≤ 1 ∧ x 2 ∈ Icc (0 : ℝ) Lz} ⊆
      Ioo (0 : ℝ) Tmax ×ˢ closedPipe :=
    Set.prod_mono hε_sub fun _ hx => hx.1
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF'_cont.mono hK_sub)
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hbd_int : Integrable (fun _ : Space3 => max M 0) (pipeMeasure Lz) := integrable_const (max M 0)
  have hdiff_int : HasDerivAt (fun s => ∫ x, F s x ∂pipeMeasure Lz) (∫ x, F' t x ∂pipeMeasure Lz) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := fun _ => max M 0)
      (Metric.ball_mem_nhds t hε_pos) ?_ ?_ ?_ ?_ hbd_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hε_pos] with s hs_b
      have hsm : s ∈ Ioo (0 : ℝ) Tmax := hε_sub (Metric.ball_subset_closedBall hs_b)
      have hc : ContinuousOn (F s) closedPipe :=
        (continuousOn_finsetSum _ fun i _ =>
          ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hx => ⟨hsm, hx⟩).norm.pow 2).div_const 2
      exact (hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
    · have hc : ContinuousOn (F t) closedPipe :=
        (continuousOn_finsetSum _ fun i _ =>
          ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hx => ⟨ht, hx⟩).norm.pow 2).div_const 2
      exact continuous_pipe_integrable hc
    · have hc : ContinuousOn (F' t) closedPipe :=
        continuousOn_finsetSum _ fun i _ =>
          ((hD_tsp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩).inner
            ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
      exact (hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs_b
      have hs_cb : s ∈ Metric.closedBall t ε := Metric.ball_subset_closedBall hs_b
      have hq_mem : (s, x) ∈ Metric.closedBall t ε ×ˢ {y : Space3 | radSq3 y ≤ 1 ∧ y 2 ∈ Icc (0 : ℝ) Lz} :=
        ⟨hs_cb, open_sub_closed hx.1, hx.2.1.le, hx.2.2.le⟩
      exact (hM (s, x) hq_mem).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx s hs_b
      have hsm : s ∈ Ioo (0 : ℝ) Tmax := hε_sub (Metric.ball_subset_closedBall hs_b)
      have hx_cl : x ∈ closedPipe := open_sub_closed hx.1
      have hterm (i : Fin 3) : HasDerivAt (fun r => ‖D_sp i (r, x)‖ ^ 2)
          (2 * inner ℝ (D_tsp i (s, x)) (D_sp i (s, x))) s := by
        have hd := hD_sp_deriv i hsm hx_cl
        have h1 := hd.inner ℝ hd
        have heq : (fun r => inner ℝ (D_sp i (r, x)) (D_sp i (r, x))) = fun r => ‖D_sp i (r, x)‖ ^ 2 :=
          funext fun r => real_inner_self_eq_norm_sq _
        rw [heq] at h1
        refine h1.congr_deriv ?_
        rw [real_inner_comm (D_sp i (s, x)) (D_tsp i (s, x))]; ring
      have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
      have hdiv := hsum.div_const 2
      refine hdiv.congr_deriv ?_
      dsimp only [F']
      rw [← Finset.mul_sum]; ring
  -- `∫ F s = normGradL2Pipe Lz (w s) ^ 2 / 2` near `t`
  have hfeq : (fun s => ∫ x, F s x ∂pipeMeasure Lz) =ᶠ[𝓝 t]
      fun s => normGradL2Pipe Lz (w s) ^ 2 / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_m
    have hws_sm : ContDiffOn ℝ ∞ (w s) closedPipe :=
      hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hs_m, hx⟩
    have hws_per : ∀ x ∈ PipeOpen, w s (shiftZ Lz x) = w s x := fun x _ => hper s hs_m x
    rw [normGradL2Pipe_eq_classical hL hws_sm hws_per, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    dsimp only [F]; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hD_sp_eq i hs_m hx.1]
  have hd_grad := hdiff_int.congr_of_eventuallyEq hfeq.symm
  -- Identify `∫ F' t = inner ℝ dt_E (-lap_E + dq_E)`
  have hwt_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hwt_per := hper t ht
  let dt_g : Space3 → Space3 := fun x => deriv (fun s => w s x) t
  have hdt_sm : ContDiffOn ℝ ∞ dt_g closedPipe := time_smooth hw_joint ht
  have hdt_per : IsAxialPeriodic Lz dt_g := fun x => by
    have he : (fun s => w s (shiftZ Lz x)) =ᶠ[𝓝 t] fun s => w s x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hper s hs x
    exact he.deriv_eq
  have hdt_wall : ∀ x, radSq3 x = 1 → dt_g x = 0 := fun x hx => by
    have he : (fun s => w s x) =ᶠ[𝓝 t] fun _ => (0 : Space3) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hwall s hs x hx
    exact he.deriv_eq.trans (deriv_const _ _)
  have hdt_eq {x : Space3} (hx : x ∈ PipeOpen) :
      dt_g =ᶠ[𝓝 x] timeSlice (along Tdirection W) t := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using
      (tube_rate hw_open (p := (t, y)) ⟨ht, hy⟩).deriv
  have hdt_div : ∀ x ∈ PipeOpen, div3R dt_g x = 0 := fun x hx => by
    have ho : ∀ q ∈ Tube Tmax, div3R (timeSlice W q.1) q.2 = 0 :=
      fun q hq => hdiv _ hq.1 _ hq.2
    have hd := tested_div hw_open ho (some Tdirection) (p := (t, x)) ⟨ht, hx⟩
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hd
    have he : (fun y => dt_g y i) =ᶠ[𝓝 x] fun y => timeSlice (along Tdirection W) t y i :=
      (hdt_eq hx).mono fun _ hy => congrArg (fun v : Space3 => v i) hy
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) he.fderiv_eq
  have hsym (i : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
      D_tsp i (t, x) = partial3 i dt_g x := by
    have hp : (t, x) ∈ Tube Tmax := ⟨ht, hx⟩
    have he : D_sp i =ᶠ[𝓝 (t, x)] along (axisDir i) W := by
      filter_upwards [tube_open.mem_nhds hp] with q hq using alongWithin_eq_along hq
    calc D_tsp i (t, x) = along Tdirection (D_sp i) (t, x) := alongWithin_eq_along hp
      _ = along Tdirection (along (axisDir i) W) (t, x) :=
        congrArg (fun d : (ℝ × Space3) →L[ℝ] Space3 => d Tdirection) he.fderiv_eq
      _ = along (axisDir i) (along Tdirection W) (t, x) := along_commute hw_open hp _ _
      _ = partial3 i (timeSlice (along Tdirection W) t) x :=
        (axis_slice (along_smooth hw_open _) hp i).symm
      _ = partial3 i dt_g x :=
        congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (hdt_eq hx).symm.fderiv_eq
  -- Integration by parts: `∫ F' t = -∫ inner (dt_g x) (lap3R (w t) x) = inner dt_E (-lap_E)`
  have hibp : (∫ x, F' t x ∂pipeMeasure Lz) = inner ℝ dt_E (-lap_E) := by
    let f_div (i : Fin 3) (x : Space3) : ℝ := inner ℝ (dt_g x) (D_sp i (t, x))
    have hf_sm (i : Fin 3) : ContDiffOn ℝ ∞ (f_div i) closedPipe :=
      hdt_sm.inner ℝ ((hD_sp_sm i).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩)
    have hf_wall (i : Fin 3) (x : Space3) (hx : radSq3 x = 1) : f_div i x = 0 := by
      simp [f_div, hdt_wall x hx]
    have hf_per (i : Fin 3) (x : Space3) (hx : x ∈ PipeOpen) : f_div i (shiftZ Lz x) = f_div i x := by
      have hxs : shiftZ Lz x ∈ PipeOpen := hx
      dsimp only [f_div]
      rw [hdt_per x, hD_sp_eq i ht hxs, partial3_periodic hwt_per i, ← hD_sp_eq i ht hx]
    have hdiv_zero := integrate_divergence (f := f_div) (g := fun x => F' t x + inner ℝ (dt_g x) (lap3R (w t) x)) hL
      hf_wall hf_per hf_sm fun x hx => by
        have hwt_o := hwt_sm.mono open_sub_closed
        have hdt_o := hdt_sm.mono open_sub_closed
        rw [lap_vector (hwt_o.differentiableOn (by simp)) (fun i => (partial3_smooth hwt_o i).differentiableOn (by simp)) hx,
          inner_sum]
        dsimp only [F']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfeq_i : f_div i =ᶠ[𝓝 x] fun y => inner ℝ (dt_g y) (partial3 i (w t) y) := by
          filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
          simp only [f_div, hD_sp_eq i ht hy]
        have hd1 := (hdt_o.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
        have hd2 := ((partial3_smooth hwt_o i).contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp)
        have hfd_inner := fderiv_inner_apply ℝ hd1 hd2 (basis3 i)
        change inner ℝ (D_tsp i (t, x)) (D_sp i (t, x)) + inner ℝ (dt_g x) (partial3 i (partial3 i (w t)) x) =
          fderiv ℝ (f_div i) x (basis3 i)
        rw [hfeq_i.fderiv_eq, hfd_inner, hsym i hx, hD_sp_eq i ht hx]
        change inner ℝ (partial3 i dt_g x) (partial3 i (w t) x) + inner ℝ (dt_g x) (partial3 i (partial3 i (w t)) x) =
          inner ℝ (dt_g x) (partial3 i (partial3 i (w t)) x) + inner ℝ (partial3 i dt_g x) (partial3 i (w t) x)
        rw [add_comm]
    have hi_F' : Integrable (fun x => F' t x) (pipeMeasure Lz) :=
      continuous_pipe_integrable (continuousOn_finsetSum _ fun i _ =>
        ((hD_tsp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩).inner
          ((hD_sp_sm i).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩))
    have hi_lap : Integrable (fun x => inner ℝ (dt_g x) (lap3R (w t) x)) (pipeMeasure Lz) :=
      real_inner_integrable hdt_m hlap_m
    have hsum0 : (∫ x, (F' t x + inner ℝ (dt_g x) (lap3R (w t) x)) ∂pipeMeasure Lz) = 0 := hdiv_zero.2
    rw [integral_add hi_F' hi_lap] at hsum0
    rw [inner_neg_right, L2.inner_def]
    have hcongr : (∫ x, inner ℝ (dt_E x) (lap_E x) ∂pipeMeasure Lz) =
        ∫ x, inner ℝ (dt_g x) (lap3R (w t) x) ∂pipeMeasure Lz := by
      refine integral_congr_ae ?_
      filter_upwards [hdt_m.coeFn_toLp, hlap_m.coeFn_toLp] with x a b
      rw [a, b]
    rw [hcongr]
    linarith
  refine ⟨hd_grad, ?_⟩
  have hz := inner_gradient_zero hL hdt_sm hdt_per hdt_wall hdt_div hdt_m
    ((closedZeroAxialGradSubmodule Lz).starProjection_apply_mem lap_E)
  change inner ℝ dt_E (-lap_E + (closedZeroAxialGradSubmodule Lz).starProjection lap_E) = _
  rw [inner_add_right, hz, add_zero]
  exact hibp.symm

/-! ## The radial derivative -/

/-- The real radial component has the expected weak axial derivative, including
at the axis in the a.e. sense. -/
theorem hasWeakDerivPipe_compR_R_two {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hp : IsAxialPeriodic Lz w) :
    HasWeakDerivPipe Lz 2 (compR_R w) (compR_R (partial3 2 w)) := by
  have hc := hasWeakDerivPipe_compR_C_two hL hw hp
  have he : compR_C (fun x => realToComplex (w x)) = fun x => (compR_R w x : ℂ) := by
    funext x
    unfold compR_C compR_R WfieldC WfieldR realToComplex mkSpace3C
    split_ifs <;> simp
  rw [he] at hc
  refine ⟨(Complex.reCLM.comp_memLp' hc.1).ae_eq (ae_of_all _ fun _ => by simp),
    (Complex.reCLM.comp_memLp' hc.2.1).ae_eq (ae_of_all _ fun _ => by simp), ?_⟩
  intro φ hφ
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ← integral_complex_ofReal, ← integral_complex_ofReal]
  simpa only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul] using hc.2.2 φ hφ

/-- The pressure work contains `r ∂z v_r`, whose norm is bounded by that of
the weak derivative of `v_r` on the unit pipe. -/
theorem norm_W_dz_le {Lz : ℝ} (hL : 0 < Lz) {w : Space3 → Space3}
    (hw : ContDiffOn ℝ ∞ w closedPipe) (hp : IsAxialPeriodic Lz w) :
    normL2Pipe Lz (WfieldR (partial3 2 w)) ≤ normL2Pipe Lz (weakDerivPipe Lz 2 (compR_R w)) := by
  have hd := hasWeakDerivPipe_compR_R_two hL hw hp
  have hex : ∃ g, HasWeakDerivPipe Lz 2 (compR_R w) g := ⟨_, hd⟩
  have hch : HasWeakDerivPipe Lz 2 (compR_R w) (weakDerivPipe Lz 2 (compR_R w)) := by
    unfold weakDerivPipe
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  rw [normL2Pipe_congr_ae (weak_unique hL hch hd)]
  let f := partial3 2 w
  have hf : MemLp f 2 (pipeMeasure Lz) := by
    refine (continuousOn_closedPipe_memLp (pipeD_smooth hw 2).continuousOn).ae_eq ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using pipeD_eq_partial3 w 2 hx.1
  change normL2Pipe Lz (WfieldR f) ≤ normL2Pipe Lz (compR_R f)
  have hW_meas : AEStronglyMeasurable (WfieldR f) (pipeMeasure Lz) := by
    have hm_pair : AEStronglyMeasurable (fun x : Space3 => (x, f x)) (pipeMeasure Lz) :=
      measurable_id.aestronglyMeasurable.prodMk hf.aestronglyMeasurable
    have hm_W : Measurable (fun p : Space3 × Space3 => p.1 0 * p.2 0 + p.1 1 * p.2 1) := by fun_prop
    exact (hm_W.comp_aemeasurable hm_pair.aemeasurable).aestronglyMeasurable
  unfold normL2Pipe normLpPipe
  refine ENNReal.toReal_mono hd.2.1.eLpNorm_lt_top.ne (eLpNorm_mono_ae hW_meas ?_)
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  unfold compR_R
  split_ifs with hr
  · have hsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      have h1 : rad3 x ^ 2 = 0 := by rw [hr]; simp
      unfold rad3 radSq3 at h1
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    simp [WfieldR, hx0, hx1]
  · have hpos : 0 < rad3 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hle1 : rad3 x ≤ 1 := by
      unfold rad3; exact (Real.sqrt_le_sqrt hx.1.le).trans_eq Real.sqrt_one
    rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos]
    exact mul_le_of_le_one_right (abs_nonneg _) hle1

/-! ## Testing with the real Stokes projection -/

set_option maxHeartbeats 1400000 in
/-- Single-slice Stokes test with upper bounds on the three data norms.
The first bound retains the full Stokes dissipation. The second applies
the stationary estimate to the same projection. -/
theorem stokes_slice_ineq {F : RealFlow} {Lz ν σ Tmax t D_t R_t H_t : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hσ : σ ∈ Icc (0 : ℝ) (1 / 2)) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hDt : normL2Pipe Lz (WfieldR (partial3 2 (fluctuation Lz σ t (u t)))) ≤ D_t)
    (hRt : normL2Pipe Lz (WfieldR (fluctuation Lz σ t (u t))) ≤ R_t)
    (hHt : normL2Pipe Lz (weightedForce Lz σ F t) ≤ H_t) :
    let w := fun s => fluctuation Lz σ s (u s)
    let G := fun s => normGradL2Pipe Lz (w s)
    let dG2 := 2 * gradWork Lz Tmax w t
    let A := stokesAction (hs.fluctuation_lap_memLp hL σ ht)
    let rhs := (16 + 2 * stokesCp Lz hL HL) *
      (G t ^ 2 + ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ) +
       ν ^ (-(1 : ℝ)) * R_t ^ 2 + ν ^ (-(1 : ℝ)) * H_t ^ 2)
    HasDerivAt (fun s => G s ^ 2) dG2 t ∧
      dG2 + ν * ‖A‖ ^ 2 ≤ rhs ∧
      dG2 + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2 ≤ rhs := by
  intro w G dG2 A rhs
  have : CompleteSpace (closedZeroAxialGradSubmodule Lz) :=
    (zeroAxialGradSubmodule Lz).isClosed_topologicalClosure.completeSpace_coe
  have hw_joint : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => w q.1 q.2) (closedTube Tmax) :=
    fluctuation_closed_smooth hL.le σ hs.2.2.2.2.2.2.1.1
  have hper (s : ℝ) (h : s ∈ Ioo 0 Tmax) : IsAxialPeriodic Lz (w s) :=
    hs.fluctuation_periodic σ h
  have hwall (s : ℝ) (h : s ∈ Ioo 0 Tmax) : ∀ x, radSq3 x = 1 → w s x = 0 := fun x hx => by
    have hb := (hs.2.2.2.2.2.1 s h.1 h.2).2.2.2.2
    have he (z : ℝ) : u s (mkSpace3 (x 0) (x 1) z) = 0 := hb _ hx
    simp [w, fluctuation, nonZeroAxialR, axialMeanR, hb x hx, he]
  have hdiv (s : ℝ) (h : s ∈ Ioo 0 Tmax) : ∀ x ∈ PipeOpen, div3R (w s) x = 0 := fun _ hx =>
    fluctuation_div hL (hs.2.2.2.2.2.1 s h.1 h.2).1 (hs.2.2.2.2.2.1 s h.1 h.2).2.1
      (fun y hy => (hs.2.2.2.2.2.2.2 s h.1 h.2 y hy).2) σ s hx
  have hw_sm : ContDiffOn ℝ ∞ (w t) closedPipe :=
    hw_joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hw_per := hper t ht
  have hw_wall := hwall t ht
  have hw_div := hdiv t ht
  have hw_dz_div : ∀ x ∈ PipeOpen, div3R (partial3 2 (w t)) x = 0 := fun x hx => by
    have hd := pipeD2_div hw_sm hw_div hx
    unfold div3R partial3 at hd ⊢
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hd
    have he : (fun y => partial3 2 (w t) y i) =ᶠ[𝓝 x] fun y => pipeD 2 (w t) y i := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy
      rw [pipeD_eq_partial3 _ 2 hy]
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) he.fderiv_eq
  have hw_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, w t (mkSpace3 (x 0) (x 1) z) = 0 :=
    fun _ hx => fluctuation_zero_axial hL (hs.2.2.2.2.2.1 t ht.1 ht.2).1.continuousOn hx
  -- MemLp for all terms in `fluctuation_equation`
  have hmem_of_cont {E : Type} [NormedAddCommGroup E] {f g : Space3 → E}
      (hf : ContinuousOn f closedPipe) (hae : ∀ x ∈ PipeOpen, f x = g x) : MemLp g 2 (pipeMeasure Lz) :=
    ((memLp_two_iff_integrable_sq_norm
      ((hf.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
      (continuous_pipe_integrable (hf.norm.pow 2))).ae_eq
      (by filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hae x hx.1)
  have hw_m : MemLp (w t) 2 (pipeMeasure Lz) := hmem_of_cont hw_sm.continuousOn fun _ _ => rfl
  have hdt_m : MemLp (fun x => deriv (fun s => w s x) t) 2 (pipeMeasure Lz) :=
    continuousOn_closedPipe_memLp (time_smooth (w := w) hw_joint ht).continuousOn
  have hlap_m : MemLp (lap3R (w t)) 2 (pipeMeasure Lz) := hs.fluctuation_lap_memLp hL σ ht
  have hadv_m : MemLp (shear (w t)) 2 (pipeMeasure Lz) := by
    refine hmem_of_cont (base_smooth.continuous.continuousOn.smul
      (pipeD_smooth hw_sm 2).continuousOn) ?_
    intro x hx
    change poiseuilleV x • pipeD 2 (w t) x = poiseuilleV x • partial3 2 (w t) x
    rw [pipeD_eq_partial3 _ 2 hx]
  have hlift_m : MemLp (fun x => pipeLift x (w t x)) 2 (pipeMeasure Lz) :=
    continuousOn_closedPipe_memLp ((liftField_closed_smooth hw_joint).continuousOn.comp
      (f := fun x : Space3 => (t, x)) (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩)
  -- Pressure potential `p_P x := exp(σ t) * nonZeroAxialScalar Lz (P t) x` has gradient in `zeroAxialGradSubmodule Lz`.
  have hP_sm : ContDiffOn ℝ ∞ (P t) closedPipe := (hs.2.2.2.2.2.2.1.2 t ht).2.2
  have hP_per : IsAxialPeriodic Lz (P t) := (hs.2.2.2.2.2.1 t ht.1 ht.2).2.2.2.1
  let p_P : Space3 → ℝ := fun x => Real.exp (σ * t) * nonZeroAxialScalar Lz (P t) x
  have hpot := grad_fluctuation_scalar (μ := σ) (t := t) hL hP_sm hP_per
  have hpP_sm : ContDiffOn ℝ ∞ p_P closedPipe := hpot.1
  have hpP_per : ∀ x ∈ PipeOpen, p_P (shiftZ Lz x) = p_P x := hpot.2.1
  have hpP_zero : ∀ x ∈ PipeOpen, ∫ z in Ioo (0 : ℝ) Lz, p_P (mkSpace3 (x 0) (x 1) z) = 0 := fun x hx => by
    have hline_c : Continuous (fun z : ℝ => mkSpace3 (x 0) (x 1) z) := by
      have he : (fun z => mkSpace3 (x 0) (x 1) z) = fun z => x 0 • basis3 0 + x 1 • basis3 1 + z • basis3 2 := by
        funext z; ext i; fin_cases i <;> simp [mkSpace3, basis3]
      rw [he]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hi : IntegrableOn (fun z => P t (mkSpace3 (x 0) (x 1) z)) (Ioo (0 : ℝ) Lz) :=
      ((hP_sm.continuousOn.comp hline_c.continuousOn fun z _ => by
        simpa [closedPipe, radSq3, mkSpace3] using open_sub_closed hx).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hmc (z : ℝ) : axialMeanScalar Lz (P t) (mkSpace3 (x 0) (x 1) z) = axialMeanScalar Lz (P t) x := by
      unfold axialMeanScalar; simp [mkSpace3]
    unfold p_P nonZeroAxialScalar; simp_rw [hmc]
    rw [integral_const_mul, integral_sub hi (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
    unfold axialMeanScalar; field_simp [hL.ne']; ring
  have hgradP_ae : ∀ᵐ x ∂pipeMeasure Lz, fluctuation Lz σ t (grad3R (P t)) x = grad3R p_P x := by
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx using hpot.2.2 x hx.1
  have hgradP_m : MemLp (fluctuation Lz σ t (grad3R (P t))) 2 (pipeMeasure Lz) :=
    (grad3R_memLp_closed hpP_sm).ae_eq (hgradP_ae.mono fun _ h => h.symm)
  have hh_m : MemLp (weightedForce Lz σ F t) 2 (pipeMeasure Lz) := by
    -- The equation itself supplies the slice integrability of the weighted force.
    have h2lift : MemLp (fun x => (2 : ℝ) • pipeLift x (w t x)) 2 (pipeMeasure Lz) := hlift_m.const_smul (2 : ℝ)
    have hrhs_m : MemLp (fun x => deriv (fun s => w s x) t - ν • lap3R (w t) x + shear (w t) x +
        fluctuation Lz σ t (grad3R (P t)) x - σ • w t x - (2 : ℝ) • pipeLift x (w t x)) 2 (pipeMeasure Lz) :=
      ((((hdt_m.sub (hlap_m.const_smul ν)).add hadv_m).add hgradP_m).sub (hw_m.const_smul σ)).sub h2lift
    refine hrhs_m.ae_eq ?_
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    have heq := fluctuation_equation (σ := σ) hL hs ht hx.1
    dsimp only at heq
    change deriv (fun s => w s x) t - ν • lap3R (w t) x + poiseuilleV x • partial3 2 (w t) x +
      fluctuation Lz σ t (grad3R (P t)) x - σ • w t x - (2 : ℝ) • pipeLift x (w t x) =
      weightedForce Lz σ F t x
    rw [← sub_eq_zero] at heq ⊢; rw [← heq]; abel
  -- Build `PipeSlice Lz` elements
  let v_E : PipeSlice Lz := hw_m.toLp (w t)
  let dt_E : PipeSlice Lz := hdt_m.toLp (fun x => deriv (fun s => w s x) t)
  let lap_E : PipeSlice Lz := hlap_m.toLp (lap3R (w t))
  let dq_E : PipeSlice Lz := (closedZeroAxialGradSubmodule Lz).starProjection lap_E
  let A_E : PipeSlice Lz := -lap_E + dq_E
  let adv_E : PipeSlice Lz := hadv_m.toLp (shear (w t))
  let gradP_E : PipeSlice Lz := hgradP_m.toLp (fluctuation Lz σ t (grad3R (P t)))
  let lift_E : PipeSlice Lz := hlift_m.toLp (fun x => pipeLift x (w t x))
  let h_E : PipeSlice Lz := hh_m.toLp (weightedForce Lz σ F t)
  -- Momentum equation in `PipeSlice Lz`
  have hmom : dt_E + ν • A_E + adv_E + (gradP_E - ν • dq_E) = σ • v_E + (2 : ℝ) • lift_E + h_E := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (dt_E + ν • A_E + adv_E) (gradP_E - ν • dq_E),
      Lp.coeFn_add (dt_E + ν • A_E) adv_E, Lp.coeFn_add dt_E (ν • A_E),
      Lp.coeFn_smul ν A_E, Lp.coeFn_add (-lap_E) dq_E, Lp.coeFn_neg lap_E,
      Lp.coeFn_sub gradP_E (ν • dq_E), Lp.coeFn_smul ν dq_E,
      Lp.coeFn_add (σ • v_E + (2 : ℝ) • lift_E) h_E, Lp.coeFn_add (σ • v_E) ((2 : ℝ) • lift_E),
      Lp.coeFn_smul σ v_E, Lp.coeFn_smul (2 : ℝ) lift_E,
      hdt_m.coeFn_toLp, hlap_m.coeFn_toLp, hadv_m.coeFn_toLp, hgradP_m.coeFn_toLp,
      hw_m.coeFn_toLp, hlift_m.coeFn_toLp, hh_m.coeFn_toLp,
      ae_restrict_mem (fund_measurable Lz)] with x e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
        fdt flap fadv fgp fv flift fh hx
    simp only [e1, e2, e3, e4, e7, e8, e9, e10, e11, e12, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    have hA_x : A_E x = -(lap3R (w t) x) + dq_E x := by
      change (-lap_E + dq_E) x = _; rw [e5, Pi.add_apply, e6, Pi.neg_apply, flap]
    rw [hA_x,
      show dt_E x = deriv (fun s => w s x) t from fdt,
      show adv_E x = shear (w t) x from fadv,
      show gradP_E x = fluctuation Lz σ t (grad3R (P t)) x from fgp,
      show v_E x = w t x from fv,
      show lift_E x = pipeLift x (w t x) from flift,
      show h_E x = weightedForce Lz σ F t x from fh]
    have heq := fluctuation_equation (σ := σ) hL hs ht hx.1
    dsimp only at heq
    change deriv (fun s => w s x) t - ν • lap3R (w t) x + shear (w t) x +
      fluctuation Lz σ t (grad3R (P t)) x =
      σ • w t x + (2 : ℝ) • pipeLift x (w t x) + weightedForce Lz σ F t x at heq
    rw [smul_add, smul_neg]
    rw [← sub_eq_zero] at heq ⊢
    rw [← heq]
    abel
  have hA_orth : ∀ g ∈ closedZeroAxialGradSubmodule Lz, inner ℝ g A_E = 0 :=
    fun _ hg => stokesAction_orthogonal hlap_m hg
  have hgp_mem : gradP_E ∈ closedZeroAxialGradSubmodule Lz :=
    Submodule.le_topologicalClosure (zeroAxialGradSubmodule Lz)
      ⟨p_P, hpP_sm, hpP_per, hpP_zero, by
        filter_upwards [hgradP_m.coeFn_toLp, hgradP_ae] with x a b; exact a.trans b⟩
  have hdq_mem : dq_E ∈ closedZeroAxialGradSubmodule Lz :=
    (closedZeroAxialGradSubmodule Lz).starProjection_apply_mem lap_E
  have hpress_orth : inner ℝ (gradP_E - ν • dq_E) A_E = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hA_orth gradP_E hgp_mem, hA_orth dq_E hdq_mem]
    simp
  -- Extract `q_t` and `p_seq` from `stokes_pressure_interpolation`
  obtain ⟨q_t, p_seq, hp_m, hgp_m, hp_prop, hq_tend, hgrad_tend, hq_norm⟩ :=
    stokes_pressure_interpolation hL hw_sm hw_per hw_zero hlap_m
  -- Work identities: `⟨v_E, A_E⟩ = G t ^ 2` and `⟨adv_E, A_E⟩ = -2 ⟨M, G_arr⟩ + 2 ⟨N, q_t⟩`
  have hwork_v : inner ℝ v_E A_E = G t ^ 2 := by
    have h_dq0 : inner ℝ v_E dq_E = 0 :=
      inner_gradient_zero hL hw_sm hw_per hw_wall hw_div hw_m hdq_mem
    have h_lap : inner ℝ v_E (-lap_E) = G t ^ 2 := by
      rw [inner_neg_right, real_inner_comm, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      have hlz := lap_work_zero hL hw_sm hw_per hw_wall
      have hL_i : Integrable (fun x => inner ℝ (lap3R (w t) x) (w t x)) (pipeMeasure Lz) :=
        real_inner_integrable hlap_m hw_m
      have hG_i : Integrable (fun x => ‖gradArray (w t) x‖ ^ 2) (pipeMeasure Lz) :=
        (hlz.1.sub hL_i).congr (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring)
      have hsum0 := hlz.2; erw [integral_add hG_i hL_i] at hsum0
      have hc1 : (∫ x, inner ℝ (lap_E x) (v_E x) ∂pipeMeasure Lz) = ∫ x, inner ℝ (lap3R (w t) x) (w t x) ∂pipeMeasure Lz :=
        integral_congr_ae (by filter_upwards [hlap_m.coeFn_toLp, hw_m.coeFn_toLp] with x a b; rw [a, b])
      have hc2 : (∫ x, ‖gradArray (w t) x‖ ^ 2 ∂pipeMeasure Lz) = ∫ x, ∑ i : Fin 3, ‖partial3 i (w t) x‖ ^ 2 ∂pipeMeasure Lz :=
        integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [PiLp.norm_sq_eq_of_L2]; rfl)
      rw [hc1, ← hc2]; linarith
    dsimp only [A_E]; rw [inner_add_right, h_lap, h_dq0, add_zero]
  have hGarr_m : MemLp (gradArray (w t)) 2 (pipeMeasure Lz) := by
    let gc : Space3 → PiLp 2 (fun _ : Fin 3 => Space3) := fun x =>
      WithLp.toLp 2 fun i => fderivWithin ℝ (w t) closedPipe x (basis3 i)
    have hc : ContinuousOn gc closedPipe :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → Space3)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i =>
          ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
    refine hmem_of_cont hc fun x hx => ?_
    ext i : 1; change fderivWithin ℝ (w t) closedPipe x (basis3 i) = partial3 i (w t) x
    unfold partial3; rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hM_m : MemLp (fun x => shearTensor x (partial3 2 (w t) x)) 2 (pipeMeasure Lz) := by
    let mc : Space3 → PiLp 2 (fun _ : Fin 3 => Space3) := fun x =>
      shearTensor x (fderivWithin ℝ (w t) closedPipe x (basis3 2))
    have hc : ContinuousOn mc closedPipe :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → Space3)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i => by
          have hco : ContinuousOn (coordH i) closedPipe := by
            unfold coordH; split_ifs
            · exact continuousOn_const
            · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.continuousOn
          exact hco.smul ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
    refine hmem_of_cont hc fun x hx => ?_
    unfold mc partial3; rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  have hN_m : MemLp (WfieldR (partial3 2 (w t))) 2 (pipeMeasure Lz) := by
    let nc : Space3 → ℝ := fun x =>
      x 0 * fderivWithin ℝ (w t) closedPipe x (basis3 2) 0 + x 1 * fderivWithin ℝ (w t) closedPipe x (basis3 2) 1
    have hd2 : ContinuousOn (fun x => fderivWithin ℝ (w t) closedPipe x (basis3 2)) closedPipe :=
      ((hw_sm.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have hc : ContinuousOn nc closedPipe :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hd2)).add
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hd2))
    refine hmem_of_cont hc fun x hx => ?_
    unfold nc WfieldR partial3
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]
  let G_E := hGarr_m.toLp (gradArray (w t))
  let M_E := hM_m.toLp (fun x => shearTensor x (partial3 2 (w t) x))
  let N_E := hN_m.toLp (WfieldR (partial3 2 (w t)))
  have hG_E_norm : ‖G_E‖ = G t := by
    apply le_antisymm
    · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [hGarr_m.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]; rfl
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, normGradL2Pipe_eq_classical hL hw_sm (fun x _ => hw_per x)]
      refine le_of_eq (integral_congr_ae ?_).symm
      filter_upwards [hGarr_m.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]; rfl
  have hM_E_le : ‖M_E‖ ≤ G t := by
    rw [← hG_E_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hM_m.coeFn_toLp, hGarr_m.coeFn_toLp, ae_restrict_mem (fund_measurable Lz)] with x a b hx
    rw [a, b]; exact shearTensor_bound hx.1 (gradArray (w t) x)
  have hwork_adv : inner ℝ adv_E A_E = -2 * inner ℝ M_E G_E + 2 * inner ℝ N_E q_t := by
    have ht1 : Tendsto (fun m => inner ℝ adv_E (-lap_E + (hgp_m m).toLp (grad3R (p_seq m))) +
        2 * inner ℝ M_E G_E - 2 * inner ℝ N_E ((hp_m m).toLp (p_seq m))) atTop
        (𝓝 (inner ℝ adv_E A_E + 2 * inner ℝ M_E G_E - 2 * inner ℝ N_E q_t)) :=
      ((tendsto_const_nhds.inner (tendsto_const_nhds.add hgrad_tend)).add tendsto_const_nhds).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.inner hq_tend))
    have hz (m : ℕ) : inner ℝ adv_E (-lap_E + (hgp_m m).toLp (grad3R (p_seq m))) +
        2 * inner ℝ M_E G_E - 2 * inner ℝ N_E ((hp_m m).toLp (p_seq m)) = 0 := by
      have i1 := L2.integrable_inner (𝕜 := ℝ) adv_E (-lap_E + (hgp_m m).toLp (grad3R (p_seq m)))
      have i2 := (L2.integrable_inner (𝕜 := ℝ) M_E G_E).const_mul (2 : ℝ)
      have i3 := (L2.integrable_inner (𝕜 := ℝ) N_E ((hp_m m).toLp (p_seq m))).const_mul (2 : ℝ)
      rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_const_mul]
      erw [← integral_add i1 i2, ← integral_sub (i1.add i2) i3]
      refine (integral_congr_ae ?_).trans
        (shear_work_zero hL hw_sm (hp_prop m).1 hw_per (hp_prop m).2.1 hw_dz_div)
      filter_upwards [hadv_m.coeFn_toLp, Lp.coeFn_add (-lap_E) ((hgp_m m).toLp (grad3R (p_seq m))),
        Lp.coeFn_neg lap_E, hlap_m.coeFn_toLp, (hgp_m m).coeFn_toLp, hM_m.coeFn_toLp, hGarr_m.coeFn_toLp,
        hN_m.coeFn_toLp, (hp_m m).coeFn_toLp] with x a b c d e f g h1 h2
      change inner ℝ (adv_E x) ((-lap_E + (hgp_m m).toLp (grad3R (p_seq m))) x) +
        2 * inner ℝ (M_E x) (G_E x) - 2 * inner ℝ (N_E x) (((hp_m m).toLp (p_seq m)) x) = _
      rw [a, b, Pi.add_apply, c, Pi.neg_apply, d, e, f, g, h1, h2, Real.inner_apply]
    have hlim0 := tendsto_nhds_unique ht1 (tendsto_const_nhds.congr fun m => (hz m).symm)
    linarith
  -- Norm bounds on `N_E`, `lift_E`, `h_E`, `q_t`
  have hN_le : ‖N_E‖ ≤ D_t := by rw [Lp.norm_toLp _ hN_m]; exact hDt
  have hlift_le : ‖lift_E‖ ≤ R_t := by
    refine le_trans ?_ hRt
    rw [Lp.norm_toLp _ hlift_m]
    unfold normL2Pipe normLpPipe
    have hwm : MemLp (WfieldR (w t)) 2 (pipeMeasure Lz) := by
      have hc : ContinuousOn (WfieldR (w t)) closedPipe :=
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn)).add
          ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.continuousOn.mul
            ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hw_sm.continuousOn))
      exact (memLp_two_iff_integrable_sq_norm
        ((hc.mono fun _ hx => open_sub_closed hx.1).aestronglyMeasurable (fund_measurable Lz))).mpr
        (continuous_pipe_integrable (hc.norm.pow 2))
    refine ENNReal.toReal_mono hwm.eLpNorm_lt_top.ne (eLpNorm_mono_ae hlift_m.aestronglyMeasurable (ae_of_all _ fun x => ?_))
    have he : ‖pipeLift x (w t x)‖ = ‖WfieldR (w t) x‖ := by
      apply le_antisymm <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [pipeLift, mkSpace3, WfieldR]
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [pipeLift, mkSpace3, WfieldR]
    exact he.le
  have hh_le : ‖h_E‖ ≤ H_t := by
    rw [Lp.norm_toLp _ hh_m]
    exact hHt
  obtain ⟨hdt_deriv, hwork⟩ := gradient_test hL hw_joint hper hwall hdiv ht hdt_m hlap_m
  have hdG2 : dG2 = 2 * inner ℝ dt_E A_E := congrArg (2 * ·) hwork.symm
  have h2_deriv : HasDerivAt (fun s => G s ^ 2) dG2 t := by
    have h1 := hdt_deriv.const_mul 2
    have heq : (fun s => 2 * (normGradL2Pipe Lz (w s) ^ 2 / 2)) = fun s => G s ^ 2 := funext fun s => by ring
    rw [heq] at h1
    exact h1
  -- Approximate the projected gradient in L² and pass the stationary bound to the limit.
  have hell : normH2Pipe Lz (w t) ≤ stokesKe Lz hL HL * ‖A_E‖ := by
    have hlim : Tendsto (fun m => stokesKe Lz hL HL *
        ‖-lap_E + (hgp_m m).toLp (grad3R (p_seq m))‖) atTop (𝓝 (stokesKe Lz hL HL * ‖A_E‖)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hgrad_tend).norm
    exact ge_of_tendsto hlim (Eventually.of_forall fun m =>
      stokes_elliptic_smooth_pressure hL HL hw_sm hw_per hw_wall hw_div hw_zero hlap_m
        (hp_prop m).1 (hp_prop m).2.1 (hgp_m m))
  have hKe_ge1 := stokesKe_ge_one Lz hL HL
  have hKe_pos : 0 < stokesKe Lz hL HL := by linarith
  have hq_bd : ‖q_t‖ ≤ stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ) := by
    have hrpow_le : normH2Pipe Lz (w t) ^ (1 / 2 : ℝ) ≤ (stokesKe Lz hL HL * ‖A_E‖) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hell (by norm_num)
    calc ‖q_t‖ ≤ (5 + 4 * Lz) * G t ^ (1 / 2 : ℝ) * normH2Pipe Lz (w t) ^ (1 / 2 : ℝ) := hq_norm
      _ ≤ (5 + 4 * Lz) * G t ^ (1 / 2 : ℝ) * (stokesKe Lz hL HL * ‖A_E‖) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (by linarith) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      _ = stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow hKe_pos.le (norm_nonneg _)]; unfold stokesPc; ring
  have hG_nn : 0 ≤ G t := Real.sqrt_nonneg _
  have hD_nn : 0 ≤ D_t := ENNReal.toReal_nonneg.trans hDt
  have hR_nn : 0 ≤ R_t := ENNReal.toReal_nonneg.trans hRt
  have hH_nn : 0 ≤ H_t := ENNReal.toReal_nonneg.trans hHt
  have htest := congrArg (fun x => inner ℝ x A_E) hmom
  simp only [inner_add_left, real_inner_smul_left, hwork_v, hwork_adv, hpress_orth,
    real_inner_self_eq_norm_sq, add_zero] at htest
  -- Slicewise identity + Cauchy-Schwarz + Young
  have h1 : inner ℝ M_E G_E ≤ G t ^ 2 := by
    calc inner ℝ M_E G_E ≤ ‖M_E‖ * ‖G_E‖ := real_inner_le_norm _ _
      _ ≤ G t * G t := mul_le_mul hM_E_le hG_E_norm.le (norm_nonneg _) hG_nn
      _ = G t ^ 2 := (sq _).symm
  have h2 : -(inner ℝ N_E q_t) ≤ D_t * (stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ)) := by
    calc -(inner ℝ N_E q_t) ≤ |inner ℝ N_E q_t| := neg_le_abs _
      _ ≤ ‖N_E‖ * ‖q_t‖ := abs_real_inner_le_norm _ _
      _ ≤ D_t * (stokesPc Lz hL HL * G t ^ (1 / 2 : ℝ) * ‖A_E‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul hN_le hq_bd (norm_nonneg _) hD_nn
  have h3 : inner ℝ lift_E A_E ≤ R_t * ‖A_E‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hlift_le (norm_nonneg _))
  have h4 : inner ℝ h_E A_E ≤ H_t * ‖A_E‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hh_le (norm_nonneg _))
  have hP_young : (2 * stokesPc Lz hL HL * D_t * G t ^ (1 / 2 : ℝ)) * ‖A_E‖ ^ (1 / 2 : ℝ) ≤
      ν / 8 * ‖A_E‖ ^ 2 + stokesCp Lz hL HL * (ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ)) := by
    have hPc := stokesPc_nonneg Lz hL HL
    apply le_trans (young_four_four_thirds (by positivity) (norm_nonneg A_E) hν)
    have hp : (G t ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) = G t ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul hG_nn]; norm_num
    unfold stokesCp
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hG_nn _), hp,
      Real.mul_rpow (by positivity) hD_nn, Real.div_rpow zero_le_two hν.le, Real.rpow_neg hν.le]
    exact le_of_eq (by ring)
  have hR_young : 2 * R_t * ‖A_E‖ ≤ ν / 8 * ‖A_E‖ ^ 2 + 8 * (ν ^ (-(1 : ℝ)) * R_t ^ 2) := by
    rw [Real.rpow_neg_one]; field_simp; nlinarith only [sq_nonneg (ν * ‖A_E‖ - 8 * R_t)]
  have hH_young : H_t * ‖A_E‖ ≤ ν / 8 * ‖A_E‖ ^ 2 + 8 * (ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
    have h1 : 2 * H_t * ‖A_E‖ ≤ ν / 8 * ‖A_E‖ ^ 2 + 8 * (ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
      rw [Real.rpow_neg_one]; field_simp; nlinarith only [sq_nonneg (ν * ‖A_E‖ - 8 * H_t)]
    linarith [mul_nonneg hH_nn (norm_nonneg A_E)]
  have hH2_le_A : (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2 ≤ ν * ‖A_E‖ ^ 2 := by
    have hsq : normH2Pipe Lz (w t) ^ 2 ≤ stokesKe Lz hL HL ^ 2 * ‖A_E‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hell 2
    calc (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (w t) ^ 2
        ≤ (ν / stokesKe Lz hL HL ^ 2) * (stokesKe Lz hL HL ^ 2 * ‖A_E‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ν * ‖A_E‖ ^ 2 := by field_simp [(pow_pos hKe_pos 2).ne']
  have hCp_nn := stokesCp_nonneg Lz hL HL
  have hbase : 2 * inner ℝ dt_E A_E + ν * ‖A_E‖ ^ 2 ≤
      (16 + 2 * stokesCp Lz hL HL) *
        (G t ^ 2 +
         ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ) +
         ν ^ (-(1 : ℝ)) * R_t ^ 2 +
         ν ^ (-(1 : ℝ)) * H_t ^ 2) := by
    have hrem : 0 ≤ 2 * stokesCp Lz hL HL *
        (G t ^ 2 + ν ^ (-(1 : ℝ)) * R_t ^ 2 + ν ^ (-(1 : ℝ)) * H_t ^ 2) := by positivity
    have hrem2 : 0 ≤ 16 * (ν ^ (-(1 / 3 : ℝ)) * D_t ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ)) := by positivity
    have hrem3 : 0 ≤ (12 - 2 * σ) * G t ^ 2 :=
      mul_nonneg (by linarith [hσ.2]) (sq_nonneg _)
    have hrem4 : 0 ≤ (ν / 4) * ‖A_E‖ ^ 2 := by positivity
    linarith only [htest, h1, h2, h3, h4, hP_young, hR_young, hH_young, hrem, hrem2, hrem3, hrem4]
  refine ⟨h2_deriv, ?_, ?_⟩
  · rw [hdG2]
    exact hbase
  · rw [hdG2]
    exact (add_le_add_right hH2_le_A _).trans hbase

/-- Lemma E.2, second inequality, for the smooth weighted fluctuation at
every positive time. Both dissipation bounds have the same right side.
The radial derivative is a real weak derivative. -/
theorem level2 {F : RealFlow} {Lz ν σ Tmax t : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hσ : σ ∈ Icc (0 : ℝ) (1 / 2)) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    let v := fun s => fluctuation Lz σ s (u s)
    let G := fun s => normGradL2Pipe Lz (v s)
    let dG2 := deriv (fun s => G s ^ 2) t
    let A := stokesAction (hs.fluctuation_lap_memLp hL σ ht)
    let D := normL2Pipe Lz (weakDerivPipe Lz 2 (compR_R (v t)))
    let W := normL2Pipe Lz (WfieldR (v t))
    let H := normL2Pipe Lz (weightedForce Lz σ F t)
    let rhs := (16 + 2 * stokesCp Lz hL HL) *
      (G t ^ 2 + ν ^ (-(1 / 3 : ℝ)) * D ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ) +
       ν ^ (-(1 : ℝ)) * W ^ 2 + ν ^ (-(1 : ℝ)) * H ^ 2)
    HasDerivAt (fun s => G s ^ 2) dG2 t ∧
      dG2 + ν * ‖A‖ ^ 2 ≤ rhs ∧
      dG2 + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (v t) ^ 2 ≤ rhs := by
  intro v G dG2 A D W H rhs
  have hv : ContDiffOn ℝ ∞ (v t) closedPipe :=
    (fluctuation_closed_smooth hL.le σ hs.2.2.2.2.2.2.1.1).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  have hp : IsAxialPeriodic Lz (v t) := hs.fluctuation_periodic σ ht
  obtain ⟨hd, ha, he⟩ := stokes_slice_ineq hL HL hν hσ hs ht
    (norm_W_dz_le hL hv hp) le_rfl le_rfl
  have hd' : dG2 = 2 * gradWork Lz Tmax v t := hd.deriv
  rw [hd']
  exact ⟨hd, ha, he⟩

/-- In the mean-free case the force contribution uses the given source
itself, with a single exponential weight before squaring. -/
theorem level2_of_mean_free {F : RealFlow} {Lz ν σ Tmax t : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hσ : σ ∈ Icc (0 : ℝ) (1 / 2)) (hs : GeneralOn F Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax)
    (hF : ∀ᵐ x ∂pipeMeasure Lz, axialMeanR Lz (F t) x = 0) :
    let v := fun s => fluctuation Lz σ s (u s)
    let G := fun s => normGradL2Pipe Lz (v s)
    let dG2 := deriv (fun s => G s ^ 2) t
    let A := stokesAction (hs.fluctuation_lap_memLp hL σ ht)
    let D := normL2Pipe Lz (weakDerivPipe Lz 2 (compR_R (v t)))
    let W := normL2Pipe Lz (WfieldR (v t))
    let H := Real.exp (σ * t) * normL2Pipe Lz (F t)
    let rhs := (16 + 2 * stokesCp Lz hL HL) *
      (G t ^ 2 + ν ^ (-(1 / 3 : ℝ)) * D ^ (4 / 3 : ℝ) * G t ^ (2 / 3 : ℝ) +
       ν ^ (-(1 : ℝ)) * W ^ 2 + ν ^ (-(1 : ℝ)) * H ^ 2)
    HasDerivAt (fun s => G s ^ 2) dG2 t ∧
      dG2 + ν * ‖A‖ ^ 2 ≤ rhs ∧
      dG2 + (ν / stokesKe Lz hL HL ^ 2) * normH2Pipe Lz (v t) ^ 2 ≤ rhs := by
  simpa only [norm_weightedForce_of_mean_free hF] using level2 hL HL hν hσ hs ht

end AppendixTest
end PipePoiseuille
