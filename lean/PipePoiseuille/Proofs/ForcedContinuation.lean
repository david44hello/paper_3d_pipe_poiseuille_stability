-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.FluctuationOrbit
public import PipePoiseuille.Proofs.ForcedPairing
public import PipePoiseuille.Proofs.OrbitIteration
public import PipePoiseuille.Proofs.Dissipation

/-!
# Continuation of the physical fluctuation after time T

Glues the weighted physical fluctuation on [0, T] with the exponentially weighted
homogeneous linear orbit on [T, ∞) provided by `LinearInputs.orbit_exists` and
the faster decay rate `faster_rate` from Theorem 1.1. Produces `ForcedOrbit`,
`ForcedFields`, and `ForcedResponse` with no assumed continuation.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

section Helpers

lemma real_value_le_H1 (Lz : ℝ) (f : Space3 → Space3) :
    normL2Pipe Lz f ≤ normH1Pipe Lz f := by
  unfold normH1Pipe
  exact (Real.sqrt_sq ENNReal.toReal_nonneg).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

/-- Compact cylinder covering `PipeFund Lz`. -/
def compactPipe (Lz : ℝ) : Set Space3 :=
  closedPipe ∩ Metric.closedBall (0 : Space3) (Real.sqrt (1 + Lz ^ 2))

lemma compactPipe_isCompact (Lz : ℝ) : IsCompact (compactPipe Lz) :=
  (isCompact_closedBall (0 : Space3) (Real.sqrt (1 + Lz ^ 2))).inter_left closed_rad

lemma pipeFund_subset_compactPipe (Lz : ℝ) : PipeFund Lz ⊆ compactPipe Lz := by
  intro x hx
  refine ⟨hx.1.le, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  exact add_le_add hx.1.le (pow_le_pow_left₀ hx.2.1.le hx.2.2.le _)

/-- Time derivative of a jointly smooth field on `(0, Tmax) × closedPipe`,
continuous up to the wall. -/
def wallTimeDeriv (Tmax : ℝ) (u : RealFlow) (r : ℝ) (x : Space3) : Space3 :=
  fderivWithin ℝ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) (r, x) (1, 0)

lemma wallTimeDeriv_continuous {Tmax : ℝ} {u : RealFlow}
    (hjoint : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe)) :
    ContinuousOn (fun p : ℝ × Space3 => wallTimeDeriv Tmax u p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) := by
  have huniq : UniqueDiffOn ℝ (Ioo 0 Tmax ×ˢ closedPipe) :=
    isOpen_Ioo.uniqueDiffOn.prod closedPipe_unique
  exact ((hjoint.fderivWithin huniq (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn

lemma wallTimeDeriv_eq_deriv {Tmax r : ℝ} {u : RealFlow} {x : Space3}
    (hjoint : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe))
    (hr : r ∈ Ioo (0 : ℝ) Tmax) (hx : x ∈ PipeOpen) :
    wallTimeDeriv Tmax u r x = deriv (fun s => u s x) r := by
  have hmem : (r, x) ∈ Ioo 0 Tmax ×ˢ PipeOpen := ⟨hr, hx⟩
  have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ PipeOpen) := isOpen_Ioo.prod pipeOpen_isOpen
  have hsub : Ioo (0 : ℝ) Tmax ×ˢ PipeOpen ⊆ Ioo 0 Tmax ×ˢ closedPipe :=
    Set.prod_mono Subset.rfl open_sub_closed
  have hd : DifferentiableAt ℝ (fun p : ℝ × Space3 => u p.1 p.2) (r, x) :=
    (hjoint.mono hsub).contDiffAt (hopen.mem_nhds hmem) |>.differentiableAt (by simp)
  have hfw : fderivWithin ℝ (fun p : ℝ × Space3 => u p.1 p.2) (Ioo 0 Tmax ×ˢ closedPipe) (r, x) =
      fderiv ℝ (fun p : ℝ × Space3 => u p.1 p.2) (r, x) :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hmem) hsub)
  unfold wallTimeDeriv
  rw [hfw]
  have hcomp : HasDerivAt (fun s : ℝ => u s x)
      ((fderiv ℝ (fun p : ℝ × Space3 => u p.1 p.2) (r, x)) (1, 0)) r := by
    have h1 : HasDerivAt (fun s : ℝ => (s, x)) (1, (0 : Space3)) r :=
      (hasDerivAt_id' r).prodMk (hasDerivAt_const r x)
    exact hd.hasFDerivAt.comp_hasDerivAt r h1
  exact hcomp.deriv.symm

/-- Continuity of the axial mean of a jointly continuous function on `[a, b] × closedPipe`. -/
lemma joint_mean_continuous {a b : ℝ} (Lz : ℝ) {f : ℝ × Space3 → Space3}
    (hf : ContinuousOn f (Icc a b ×ˢ closedPipe)) :
    ContinuousOn (fun p : ℝ × Space3 => axialMeanR Lz (fun y => f (p.1, y)) p.2) (Icc a b ×ˢ closedPipe) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := Icc a b ×ˢ closedPipe
  have hg : Continuous (fun q : S × ℝ => f (q.1.val.1, mkSpace3 (q.1.val.2 0) (q.1.val.2 1) q.2)) := by
    refine hf.comp_continuous ?_ fun q => ⟨q.1.property.1, q.1.property.2⟩
    have he : (fun q : S × ℝ => mkSpace3 (q.1.val.2 0) (q.1.val.2 1) q.2) =
        fun q => (q.1.val.2 0) • basis3 0 + (q.1.val.2 1) • basis3 1 + q.2 • basis3 2 := by
      funext q; ext c; fin_cases c <;> simp [mkSpace3, basis3]
    exact Continuous.prodMk (continuous_fst.comp continuous_subtype_val |>.comp continuous_fst)
      (by rw [he]; fun_prop)
  have : LocallyCompactSpace S := (isClosed_Icc.prod closed_rad).locallyCompactSpace
  have hi := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (p : S) (z : ℝ) => f (p.val.1, mkSpace3 (p.val.2 0) (p.val.2 1) z)) hg
    (isCompact_Icc (a := (0 : ℝ)) (b := Lz))
  refine (hi.const_smul (Lz⁻¹ : ℝ)).congr fun p => ?_
  change _ = Lz⁻¹ • ∫ z in Ioo 0 Lz, f (p.val.1, mkSpace3 (p.val.2 0) (p.val.2 1) z)
  rw [← integral_Icc_eq_integral_Ioo]
  rfl

lemma continuousOn_closedPipe_memLp {Lz : ℝ} {f : Space3 → Space3}
    (hf : ContinuousOn f closedPipe) : MemLp f 2 (pipeMeasure Lz) := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  have hmeas : AEStronglyMeasurable f (pipeMeasure Lz) :=
    (hf.mono (fun _ hx => hx.1.le)).aestronglyMeasurable (pipeFund_open Lz).measurableSet
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  exact continuous_pipe_integrable (Lz := Lz) (hf.norm.pow 2)

lemma integrableOn_exp_neg_scale {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t))) (Ioi (0 : ℝ)) := by
  have h0 : IntegrableOn (fun t : ℝ => Real.exp ((-a) * t)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  exact h0.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi

lemma real_weak {Lz : ℝ} {f : Space3 → Space3} (hf : InH1Pipe Lz f) (i : Fin 3) :
    HasWeakDerivPipe Lz i f (weakDerivPipe Lz i f) := by
  rw [weakDerivPipe, dite_eq_left (hf.2 i)]
  exact (hf.2 i).choose_spec

lemma real_weak_sub {Lz : ℝ} {i : Fin 3} {f g f' g' : Space3 → Space3}
    (hf : HasWeakDerivPipe Lz i f g) (hf' : HasWeakDerivPipe Lz i f' g') :
    HasWeakDerivPipe Lz i (fun x => f x - f' x) (fun x => g x - g' x) := by
  refine ⟨hf.1.sub hf'.1, hf.2.1.sub hf'.2.1, fun φ hφ => ?_⟩
  have hc := hφ.1.1.continuous
  have hd := test_partial_continuous hφ.1.1 i
  have h1 : Integrable (fun x => partial3 i φ x • f x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hd Lz).smul hf.1)
  have h2 : Integrable (fun x => partial3 i φ x • f' x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hd Lz).smul hf'.1)
  have h3 : Integrable (fun x => φ x • g x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hc Lz).smul hf.2.1)
  have h4 : Integrable (fun x => φ x • g' x) (pipeMeasure Lz) :=
    memLp_one_iff_integrable.mp ((pipe_continuous_l2 hc Lz).smul hf'.2.1)
  simp only [smul_sub]
  erw [integral_sub h1 h2, integral_sub h3 h4, hf.2.2 φ hφ, hf'.2.2 φ hφ]
  abel

lemma normH1_continuous_on_Icc {Lz ν Tmax m : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hm : m < Tmax) : ContinuousOn (fun s => normH1Pipe Lz (u s)) (Icc (0 : ℝ) m) := by
  have htri (a b : Space3 → Space3) (ha : InH1Pipe Lz a) (hb : InH1Pipe Lz b) :
      normH1Pipe Lz a ≤ normH1Pipe Lz b + normH1Pipe Lz (fun x => a x - b x) := by
    have hsub : InH1Pipe Lz (fun x => a x - b x) :=
      ⟨ha.1.sub hb.1, fun i => ⟨_, real_weak_sub (real_weak ha i) (real_weak hb i)⟩⟩
    let mkH1 (f : Space3 → Space3) (hf : InH1Pipe Lz f) :
        PiLp 2 (fun _ : Option (Fin 3) => Lp Space3 2 (pipeMeasure Lz)) :=
      WithLp.toLp 2 fun k => match k with
        | none => hf.1.toLp f
        | some i => (real_weak hf i).2.1.toLp (weakDerivPipe Lz i f)
    have hnorm_mk (f : Space3 → Space3) (hf : InH1Pipe Lz f) :
        ‖mkH1 f hf‖ = normH1Pipe Lz f := by
      have hsq : ‖mkH1 f hf‖ ^ 2 = normH1Pipe Lz f ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
        unfold normH1Pipe normGradL2Pipe
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        congr 1
        · exact congrArg (· ^ 2) (pipe_norm_ae hf.1.coeFn_toLp)
        · refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (pipe_norm_ae (real_weak hf i).2.1.coeFn_toLp)
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans ((congrArg Real.sqrt hsq).trans
        (Real.sqrt_sq (normH1Pipe_nonneg _ _)))
    have hmk_eq : mkH1 a ha = mkH1 b hb + mkH1 (fun x => a x - b x) hsub := by
      ext k : 1
      cases k with
      | none =>
        apply Lp.ext
        filter_upwards [ha.1.coeFn_toLp, Lp.coeFn_add (hb.1.toLp b) (hsub.1.toLp _),
          hb.1.coeFn_toLp, hsub.1.coeFn_toLp] with x h1 h2 h3 h4
        change (ha.1.toLp a) x = (hb.1.toLp b + hsub.1.toLp _) x
        rw [h1, h2, Pi.add_apply, h3, h4, add_sub_cancel]
      | some i =>
        have hw_sum : HasWeakDerivPipe Lz i a (fun x => weakDerivPipe Lz i b x +
            weakDerivPipe Lz i (fun y => a y - b y) x) := by
          have hw_s := weak_unique hL (real_weak hsub i) (real_weak_sub (real_weak ha i) (real_weak hb i))
          refine weak_congr (real_weak ha i) (ae_of_all _ fun _ => rfl) ?_
          filter_upwards [hw_s] with x hx
          rw [hx, add_sub_cancel]
        have hu := weak_unique hL (real_weak ha i) hw_sum
        apply Lp.ext
        filter_upwards [(real_weak ha i).2.1.coeFn_toLp,
          Lp.coeFn_add ((real_weak hb i).2.1.toLp _) ((real_weak hsub i).2.1.toLp _),
          (real_weak hb i).2.1.coeFn_toLp, (real_weak hsub i).2.1.coeFn_toLp, hu] with x h1 h2 h3 h4 h5
        change ((real_weak ha i).2.1.toLp _) x = ((real_weak hb i).2.1.toLp _ + (real_weak hsub i).2.1.toLp _) x
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
    rw [← hnorm_mk a ha, ← hnorm_mk b hb, ← hnorm_mk _ hsub, hmk_eq]
    exact norm_add_le _ _
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcl⟩ := hs.2.2.2.1 s₀ hs₀.1 (hs₀.2.trans_lt hm) ε hε
  refine ⟨δ, hδ, fun s hs_in hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have h1 := hcl s hs_in.1 (hs_in.2.trans_lt hm) hd
  have h_u1 := (hs.2.1 s hs_in.1 (hs_in.2.trans_lt hm)).1.1
  have h_u0 := (hs.2.1 s₀ hs₀.1 (hs₀.2.trans_lt hm)).1.1
  have hle1 := htri (u s) (u s₀) h_u1 h_u0
  have hle2 := htri (u s₀) (u s) h_u0 h_u1
  have hneg_norm : normH1Pipe Lz (fun x => u s₀ x - u s x) = normH1Pipe Lz (fun x => u s x - u s₀ x) := by
    have hsub1 : InH1Pipe Lz (fun x => u s x - u s₀ x) :=
      ⟨h_u1.1.sub h_u0.1, fun i => ⟨_, real_weak_sub (real_weak h_u1 i) (real_weak h_u0 i)⟩⟩
    have hsub2 : InH1Pipe Lz (fun x => u s₀ x - u s x) :=
      ⟨h_u0.1.sub h_u1.1, fun i => ⟨_, real_weak_sub (real_weak h_u0 i) (real_weak h_u1 i)⟩⟩
    unfold normH1Pipe normGradL2Pipe
    have hL2 : normL2Pipe Lz (fun x => u s₀ x - u s x) = normL2Pipe Lz (fun x => u s x - u s₀ x) := by
      unfold normL2Pipe normLpPipe
      congr 1; exact eLpNorm_congr_norm_ae hsub2.1.aestronglyMeasurable hsub1.1.aestronglyMeasurable
        (ae_of_all _ fun x => norm_sub_rev _ _)
    rw [hL2]
    congr 4; refine Finset.sum_congr rfl fun i _ => ?_
    have hw_neg : HasWeakDerivPipe Lz i (fun x => u s₀ x - u s x)
        (fun x => -(weakDerivPipe Lz i (fun y => u s y - u s₀ y) x)) := by
      have h1' := real_weak hsub1 i
      refine ⟨hsub2.1, h1'.2.1.neg, fun φ hφ => ?_⟩
      have he1 : (fun x => partial3 i φ x • (u s₀ x - u s x)) = fun x => -(partial3 i φ x • (u s x - u s₀ x)) := by
        funext x; rw [← smul_neg, neg_sub]
      have he2 : (fun x => φ x • -(weakDerivPipe Lz i (fun y => u s y - u s₀ y) x)) =
          fun x => -(φ x • weakDerivPipe Lz i (fun y => u s y - u s₀ y) x) := by
        funext x; rw [smul_neg]
      rw [he1, he2, integral_neg, integral_neg, h1'.2.2 φ hφ]
    have hwi := weak_unique hL (real_weak hsub2 i) hw_neg
    have hni : normL2Pipe Lz (weakDerivPipe Lz i (fun x => u s₀ x - u s x)) =
        normL2Pipe Lz (weakDerivPipe Lz i (fun x => u s x - u s₀ x)) := by
      rw [norm_congr hwi]
      unfold normL2Pipe normLpPipe
      congr 1; exact eLpNorm_congr_norm_ae (real_weak hsub1 i).2.1.neg.aestronglyMeasurable
        (real_weak hsub1 i).2.1.aestronglyMeasurable (ae_of_all _ fun x => norm_neg _)
    rw [hni]
  rw [hneg_norm] at hle2
  exact abs_sub_lt_iff.mpr ⟨by linarith only [hle1, h1], by linarith only [hle2, h1]⟩

end Helpers

section LeftCurve

variable {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}

/-- Continuity on `[0, T]` of a curve representing `realToComplex ∘ fluctuation Lz μ s (u s)`. -/
lemma fluctuation_left_cont (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) {V : ℝ → PipeVelocity Lz}
    (hV : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x)) :
    ContinuousOn V (Icc (0 : ℝ) T) := by
  obtain ⟨_, hH10, _, hcontH1, _, _, _, _⟩ := hs
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hM0 : 0 ≤ normL2Pipe Lz (u s₀) := ENNReal.toReal_nonneg
  have hE0 : 0 < Real.exp (μ * s₀) := Real.exp_pos _
  have hexp_cont : ContinuousAt (fun r => Real.exp (μ * r)) s₀ := by fun_prop
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hexp_cont
    (min (Real.exp (μ * s₀)) (ε / (2 * (normL2Pipe Lz (u s₀) + 1))))
    (lt_min hE0 (div_pos hε (by positivity)))
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := hcontH1 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)
    (ε / (4 * Real.exp (μ * s₀))) (div_pos hε (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs_in hdist => ?_⟩
  rw [Real.dist_eq] at hdist
  have hd1 := hδ₁_bd (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _))
  rw [Real.dist_eq] at hd1
  have hd2 := hδ₂_bd s hs_in.1 (hs_in.2.trans_lt hT.2) (lt_of_lt_of_le hdist (min_le_right _ _))
  have hexp_le : Real.exp (μ * s) ≤ 2 * Real.exp (μ * s₀) := by
    have h1 : |Real.exp (μ * s) - Real.exp (μ * s₀)| < Real.exp (μ * s₀) :=
      lt_of_lt_of_le hd1 (min_le_left _ _)
    linarith [(abs_lt.mp h1).2]
  have hdiff_ae : ∀ᵐ x ∂pipeMeasure Lz, (V s - V s₀) x =
      realToComplex ((Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x +
        Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x) := by
    filter_upwards [Lp.coeFn_sub (V s) (V s₀), hV s hs_in, hV s₀ hs₀,
      nonZeroAxialR_sub_ae (hH10 s hs_in.1 (hs_in.2.trans_lt hT.2)).1.1.1
        (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃]
    change realToComplex (Real.exp (μ * s) • nonZeroAxialR Lz (u s) x) -
      realToComplex (Real.exp (μ * s₀) • nonZeroAxialR Lz (u s₀) x) = _
    rw [← realToComplexCLM_apply, ← realToComplexCLM_apply, ← realToComplexCLM_apply, ← map_sub, h₄]
    congr 1
    rw [sub_smul, smul_sub]
    abel
  have hmem_a : MemLp (fun x => (Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x) 2 (pipeMeasure Lz) :=
    (nonZeroAxialR_memLp hL (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1).const_smul (Real.exp (μ * s) - Real.exp (μ * s₀))
  have hmem_b : MemLp (fun x => Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x) 2 (pipeMeasure Lz) :=
    (nonZeroAxialR_memLp hL ((hH10 s hs_in.1 (hs_in.2.trans_lt hT.2)).1.1.1.sub
      (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1)).const_smul (Real.exp (μ * s))
  have hmem_sum : MemLp (fun x => (Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x +
      Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x) 2 (pipeMeasure Lz) :=
    hmem_a.add hmem_b
  rw [dist_eq_norm, pipe_norm_ae hdiff_ae, real_to_complex_normL2 hmem_sum]
  have htri : normL2Pipe Lz (fun x => (Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x +
      Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x) ≤
      |Real.exp (μ * s) - Real.exp (μ * s₀)| * normL2Pipe Lz (nonZeroAxialR Lz (u s₀)) +
      Real.exp (μ * s) * normL2Pipe Lz (nonZeroAxialR Lz (fun y => u s y - u s₀ y)) := by
    have hlp := norm_add_le (hmem_a.toLp _) (hmem_b.toLp _)
    have hsum_ae : ∀ᵐ x ∂pipeMeasure Lz, (hmem_a.toLp _ + hmem_b.toLp _) x =
        (Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀) x +
        Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y) x := by
      filter_upwards [Lp.coeFn_add (hmem_a.toLp _) (hmem_b.toLp _), hmem_a.coeFn_toLp, hmem_b.coeFn_toLp]
        with x h₁ h₂ h₃
      rw [h₁, Pi.add_apply, h₂, h₃]
    rw [← pipe_norm_ae hsum_ae]
    refine hlp.trans (add_le_add ?_ ?_)
    · rw [pipe_norm_ae hmem_a.coeFn_toLp]
      unfold normL2Pipe normLpPipe
      change (eLpNorm ((Real.exp (μ * s) - Real.exp (μ * s₀)) • nonZeroAxialR Lz (u s₀)) 2 (pipeMeasure Lz)).toReal ≤ _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    · rw [pipe_norm_ae hmem_b.coeFn_toLp]
      unfold normL2Pipe normLpPipe
      change (eLpNorm (Real.exp (μ * s) • nonZeroAxialR Lz (fun y => u s y - u s₀ y)) 2 (pipeMeasure Lz)).toReal ≤ _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have h1_lt : |Real.exp (μ * s) - Real.exp (μ * s₀)| * normL2Pipe Lz (nonZeroAxialR Lz (u s₀)) < ε / 2 := by
    have hle := nonZeroAxialR_normL2_le hL (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1
    have hlt : |Real.exp (μ * s) - Real.exp (μ * s₀)| < ε / (2 * (normL2Pipe Lz (u s₀) + 1)) :=
      lt_of_lt_of_le hd1 (min_le_right _ _)
    calc |Real.exp (μ * s) - Real.exp (μ * s₀)| * normL2Pipe Lz (nonZeroAxialR Lz (u s₀))
        ≤ |Real.exp (μ * s) - Real.exp (μ * s₀)| * normL2Pipe Lz (u s₀) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ ≤ |Real.exp (μ * s) - Real.exp (μ * s₀)| * (normL2Pipe Lz (u s₀) + 1) := by
          linarith [abs_nonneg (Real.exp (μ * s) - Real.exp (μ * s₀))]
      _ < (ε / (2 * (normL2Pipe Lz (u s₀) + 1))) * (normL2Pipe Lz (u s₀) + 1) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ε / 2 := by field_simp
  have h2_lt : Real.exp (μ * s) * normL2Pipe Lz (nonZeroAxialR Lz (fun y => u s y - u s₀ y)) < ε / 2 := by
    have hle := (nonZeroAxialR_normL2_le hL ((hH10 s hs_in.1 (hs_in.2.trans_lt hT.2)).1.1.1.sub
      (hH10 s₀ hs₀.1 (hs₀.2.trans_lt hT.2)).1.1.1)).trans (real_value_le_H1 _ _)
    calc Real.exp (μ * s) * normL2Pipe Lz (nonZeroAxialR Lz (fun y => u s y - u s₀ y))
        ≤ (2 * Real.exp (μ * s₀)) * normH1Pipe Lz (fun y => u s y - u s₀ y) :=
          mul_le_mul hexp_le hle ENNReal.toReal_nonneg (by positivity)
      _ < (2 * Real.exp (μ * s₀)) * (ε / (4 * Real.exp (μ * s₀))) :=
          mul_lt_mul_of_pos_left hd2 (by positivity)
      _ = ε / 2 := by field_simp; ring
  linarith only [htri, h1_lt, h2_lt]

/-- Differentiability on `(0, T)` of a curve representing `realToComplex ∘ fluctuation Lz μ s (u s)`. -/
lemma fluctuation_left_diff (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) {V : ℝ → PipeVelocity Lz}
    (hV : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x))
    {s : ℝ} (hs_in : s ∈ Ioo (0 : ℝ) T) :
    ∃ D : PipeVelocity Lz, HasDerivAt V D s ∧
      ∀ᵐ x ∂pipeMeasure Lz, D x = realToComplex (deriv (fun r => fluctuation Lz μ r (u r) x) s) := by
  have hjoint := hs.2.2.2.2.2.2.1.1
  let a := s / 2
  let b := (s + T) / 2
  have ha0 : 0 < a := half_pos hs_in.1
  have has : a < s := half_lt_self hs_in.1
  have hsb : s < b := by dsimp only [b]; linarith [hs_in.2]
  have hbT : b < T := by dsimp only [b]; linarith [hs_in.2]
  have hsub_ab : Icc a b ×ˢ closedPipe ⊆ Ioo 0 Tmax ×ˢ closedPipe :=
    Set.prod_mono (fun r hr => ⟨ha0.trans_le hr.1, hr.2.trans_lt (hbT.trans hT.2)⟩) Subset.rfl
  let wdt : ℝ × Space3 → Space3 := fun p =>
    μ • (Real.exp (μ * p.1) • (u p.1 p.2 - axialMeanR Lz (u p.1) p.2)) +
    Real.exp (μ * p.1) • (wallTimeDeriv Tmax u p.1 p.2 -
      axialMeanR Lz (wallTimeDeriv Tmax u p.1) p.2)
  have hwdt_cont : ContinuousOn wdt (Icc a b ×ˢ closedPipe) := by
    have hu_c : ContinuousOn (fun p : ℝ × Space3 => u p.1 p.2) (Icc a b ×ˢ closedPipe) :=
      hjoint.continuousOn.mono hsub_ab
    have hud_c : ContinuousOn (fun p : ℝ × Space3 => wallTimeDeriv Tmax u p.1 p.2) (Icc a b ×ˢ closedPipe) :=
      (wallTimeDeriv_continuous hjoint).mono hsub_ab
    have hm1 := joint_mean_continuous Lz hu_c
    have hm2 := joint_mean_continuous Lz hud_c
    have hexp : ContinuousOn (fun p : ℝ × Space3 => Real.exp (μ * p.1)) (Icc a b ×ˢ closedPipe) :=
      (by fun_prop : Continuous fun p : ℝ × Space3 => Real.exp (μ * p.1)).continuousOn
    exact ((continuousOn_const (c := μ)).smul (hexp.smul (hu_c.sub hm1))).add (hexp.smul (hud_c.sub hm2))
  have hwdt_eq : ∀ r ∈ Icc a b, ∀ x ∈ PipeOpen,
      wdt (r, x) = deriv (fun τ => fluctuation Lz μ τ (u τ) x) r := fun r hr x hx => by
    have hr' : r ∈ Ioo (0 : ℝ) Tmax := ⟨ha0.trans_le hr.1, hr.2.trans_lt (hbT.trans hT.2)⟩
    have hj_open : JointSmooth Tmax u := hjoint.mono (Set.prod_mono Subset.rfl open_sub_closed)
    rw [fluctuation_time hj_open hr' hx]
    unfold wdt fluctuation nonZeroAxialR
    congr 1; congr 1
    rw [wallTimeDeriv_eq_deriv hjoint hr' hx]
    congr 1; unfold axialMeanR; congr 1
    apply integral_congr_ae; filter_upwards with z
    exact wallTimeDeriv_eq_deriv hjoint hr' (show mkSpace3 (x 0) (x 1) z ∈ PipeOpen from hx)
  have hD_mem : MemLp (fun x => realToComplex (wdt (s, x))) 2 (pipeMeasure Lz) := by
    have hc : ContinuousOn (fun x => wdt (s, x)) closedPipe :=
      hwdt_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨⟨has.le, hsb.le⟩, hx⟩)
    exact realToComplexCLM.comp_memLp' (continuousOn_closedPipe_memLp hc)
  let D : PipeVelocity Lz := hD_mem.toLp _
  have hD_ae : ∀ᵐ x ∂pipeMeasure Lz, D x = realToComplex (deriv (fun r => fluctuation Lz μ r (u r) x) s) := by
    filter_upwards [hD_mem.coeFn_toLp, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x h₁ hx
    rw [h₁, hwdt_eq s ⟨has.le, hsb.le⟩ x hx.1]
  refine ⟨D, ?_, hD_ae⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  set vol := (pipeMeasure Lz univ).toReal
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  set η := ε / (2 * Real.sqrt (vol + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hK_comp : IsCompact (Icc a b ×ˢ compactPipe Lz) := isCompact_Icc.prod (compactPipe_isCompact Lz)
  have huc : UniformContinuousOn wdt (Icc a b ×ˢ compactPipe Lz) :=
    hK_comp.uniformContinuousOn_of_continuous (hwdt_cont.mono (Set.prod_mono Subset.rfl fun _ h => h.1))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, huc_bd⟩ := huc η hη_pos
  set δ := min δ₀ (min (s - a) (b - s))
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min (sub_pos.mpr has) (sub_pos.mpr hsb))
  refine ⟨δ, hδ_pos, fun h hh hh_dist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_dist
  have hsh_ab : s + h ∈ Icc a b := by
    have h1 := (abs_lt.mp (lt_of_lt_of_le hh_dist (min_le_right _ _))).1
    have h2 := (abs_lt.mp (lt_of_lt_of_le hh_dist (min_le_right _ _))).2
    exact ⟨by linarith [min_le_left (s - a) (b - s)], by linarith [min_le_right (s - a) (b - s)]⟩
  have hsh_0T : s + h ∈ Icc (0 : ℝ) T := ⟨ha0.le.trans hsh_ab.1, hsh_ab.2.trans hbT.le⟩
  have hs_0T : s ∈ Icc (0 : ℝ) T := ⟨hs_in.1.le, hs_in.2.le⟩
  have hpt : ∀ x ∈ PipeFund Lz,
      ‖h⁻¹ • (fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - wdt (s, x)‖ ≤ η := by
    intro x hx
    have hxK : x ∈ compactPipe Lz := pipeFund_subset_compactPipe Lz hx
    have hsub_seg : uIcc s (s + h) ⊆ Icc a b :=
      Set.uIcc_subset_Icc ⟨has.le, hsb.le⟩ hsh_ab
    have hderiv_seg : ∀ r ∈ uIcc s (s + h),
        HasDerivAt (fun τ => fluctuation Lz μ τ (u τ) x - τ • wdt (s, x)) (wdt (r, x) - wdt (s, x)) r := by
      intro r hr
      have hr_ab : r ∈ Icc a b := hsub_seg hr
      have hr' : r ∈ Ioo (0 : ℝ) Tmax := ⟨ha0.trans_le hr_ab.1, hr_ab.2.trans_lt (hbT.trans hT.2)⟩
      have hj_open : JointSmooth Tmax u := hjoint.mono (Set.prod_mono Subset.rfl open_sub_closed)
      have hfl_sm : JointSmooth Tmax (fun τ => fluctuation Lz μ τ (u τ)) :=
        (hj_open.sub (hj_open.mean Lz)).exp_weight μ
      have hc_r : ContDiffOn ℝ ∞ (fun τ => fluctuation Lz μ τ (u τ) x) (Ioo 0 Tmax) :=
        hfl_sm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun τ hτ => ⟨hτ, hx.1⟩)
      have hda : DifferentiableAt ℝ (fun τ => fluctuation Lz μ τ (u τ) x) r :=
        (hc_r.contDiffAt (isOpen_Ioo.mem_nhds hr')).differentiableAt (by simp)
      have h1 : HasDerivAt (fun τ => fluctuation Lz μ τ (u τ) x) (wdt (r, x)) r := by
        rw [hwdt_eq r hr_ab x hx.1]; exact hda.hasDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => τ • wdt (s, x)) (wdt (s, x)) r := by
        simpa using (hasDerivAt_id' r).smul_const (wdt (s, x))
      exact h1.sub h2
    have hbound_seg : ∀ r ∈ uIcc s (s + h), ‖wdt (r, x) - wdt (s, x)‖ ≤ η := by
      intro r hr
      have hr_ab : r ∈ Icc a b := hsub_seg hr
      have hdist_rs : dist (r, x) (s, x) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have habs : |r - s| ≤ |h| := by
          rcases le_total s (s + h) with hle | hle
          · rw [uIcc_of_le hle] at hr
            rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (by linarith)]; linarith [hr.2]
          · rw [uIcc_of_ge hle] at hr
            rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (by linarith)]; linarith [hr.1]
        exact habs.trans_lt (lt_of_lt_of_le hh_dist (min_le_left _ _))
      have huc' := huc_bd (r, x) ⟨hr_ab, hxK⟩ (s, x) ⟨⟨has.le, hsb.le⟩, hxK⟩ hdist_rs
      rw [dist_eq_norm] at huc'
      exact huc'.le
    have hint_seg : IntervalIntegrable (fun r => wdt (r, x) - wdt (s, x)) volume s (s + h) := by
      have hc1 : ContinuousOn (fun r : ℝ => wdt (r, x)) (uIcc s (s + h)) :=
        hwdt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr => ⟨hsub_seg hr, hxK.1⟩)
      exact (hc1.sub continuousOn_const).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_seg hint_seg
    have hnorm_sub : ‖(fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - h • wdt (s, x)‖ ≤
        η * |h| := by
      have hrew : (fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - h • wdt (s, x) =
          (fluctuation Lz μ (s + h) (u (s + h)) x - (s + h) • wdt (s, x)) -
          (fluctuation Lz μ s (u s) x - s • wdt (s, x)) := by rw [add_smul]; abel
      rw [hrew, ← hftc]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + h) (C := η)
        (fun r hr => hbound_seg r (uIoc_subset_uIcc hr))
      simpa only [add_sub_cancel_left] using h1
    have hrew2 : h⁻¹ • (fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - wdt (s, x) =
        h⁻¹ • ((fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - h • wdt (s, x)) := by
      symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul]
    rw [hrew2, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |h|⁻¹ * ‖(fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - h • wdt (s, x)‖
        ≤ |h|⁻¹ * (η * |h|) := mul_le_mul_of_nonneg_left hnorm_sub (inv_nonneg.mpr (abs_nonneg _))
      _ = η := by field_simp [abs_ne_zero.mpr hh]
  have hdiff_slope : ∀ᵐ x ∂pipeMeasure Lz, (h⁻¹ • (V (s + h) - V s) - D) x =
      realToComplex (h⁻¹ • (fluctuation Lz μ (s + h) (u (s + h)) x - fluctuation Lz μ s (u s) x) - wdt (s, x)) := by
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (V (s + h) - V s)) D, Lp.coeFn_smul h⁻¹ (V (s + h) - V s),
      Lp.coeFn_sub (V (s + h)) (V s), hV (s + h) hsh_0T, hV s hs_0T, hD_mem.coeFn_toLp]
      with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, h₅, h₆]
    simp only [← realToComplexCLM_apply, map_sub, map_smul]
  rw [dist_eq_norm]
  have hsq : ‖h⁻¹ • (V (s + h) - V s) - D‖ ^ 2 ≤ η ^ 2 * vol := by
    rw [pipe_signal_sq]
    have hint_lhs : Integrable (fun x => ‖(h⁻¹ • (V (s + h) - V s) - D) x‖ ^ 2) (pipeMeasure Lz) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have hmono := integral_mono_ae hint_lhs (integrable_const (η ^ 2)) (by
      filter_upwards [hdiff_slope, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hx'
      rw [hx, realToComplex_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpt x hx') 2)
    rw [integral_const, smul_eq_mul] at hmono
    simpa only [Measure.real, mul_comm] using hmono
  have hlt : ‖h⁻¹ • (V (s + h) - V s) - D‖ ≤ η * Real.sqrt (vol + 1) := by
    have hsq' : ‖h⁻¹ • (V (s + h) - V s) - D‖ ^ 2 ≤ (η * Real.sqrt (vol + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [sq_nonneg η, hsq]
    exact (Real.le_sqrt_of_sq_le hsq').trans_eq (Real.sqrt_sq (by positivity))
  calc ‖h⁻¹ • (V (s + h) - V s) - D‖ ≤ η * Real.sqrt (vol + 1) := hlt
    _ = ε / 2 := by dsimp only [η]; field_simp
    _ < ε := half_lt_self hε

/-- Gradient bound at positive times for the lifted fluctuation curve. -/
lemma fluctuation_left_grad (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) {V : ℝ → PipeVelocity Lz}
    (hV : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x))
    {s : ℝ} (hs_in : s ∈ Ioo (0 : ℝ) T) :
    normGradL2Pipe Lz (V s) ≤ Real.exp (μ * s) * normH1Pipe Lz (u s) := by
  obtain ⟨_, hH10, _, _, _, hreg, hjoint, _⟩ := id hs
  have hsm : ContDiffOn ℝ ∞ (u s) closedPipe :=
    hjoint.1.comp (f := fun x : Space3 => (s, x)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun x hx => ⟨⟨hs_in.1, hs_in.2.trans hT.2⟩, hx⟩)
  have hopen : ContDiffOn ℝ ∞ (u s) PipeOpen := (hreg s hs_in.1 (hs_in.2.trans hT.2)).1
  have hper : IsAxialPeriodic Lz (u s) := (hreg s hs_in.1 (hs_in.2.trans hT.2)).2.1
  have hpos := fluctuation_at_positive_time (μ := μ) hL hs ⟨hs_in.1, hs_in.2.trans hT.2⟩
  set_option maxHeartbeats 400000 in
  have hcomp (i : Fin 3) : normL2Pipe Lz (weakDerivPipe Lz i (V s)) ≤
      Real.exp (μ * s) * normL2Pipe Lz (weakDerivPipe Lz i (u s)) := by
    have hw_V : HasWeakDerivPipe Lz i (V s) (fun x => realToComplex (partial3 i (fluctuation Lz μ s (u s)) x)) :=
      weak_congr (weak_congr (hpos.1.1.1.weak i) (ae_of_all _ fun _ => rfl) (hpos.2.2.1 i))
        ((hV s ⟨hs_in.1.le, hs_in.2.le⟩).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl)
    have hw_V_spec : HasWeakDerivPipe Lz i (V s) (weakDerivPipe Lz i (V s)) := by
      rw [weakDerivPipe, dite_eq_left ⟨_, hw_V⟩]
      exact (⟨_, hw_V⟩ : ∃ g, HasWeakDerivPipe Lz i _ g).choose_spec
    have hu_V := weak_unique hL hw_V_spec hw_V
    have hpi_mem : MemLp (partial3 i (u s)) 2 (pipeMeasure Lz) :=
      (continuousOn_closedPipe_memLp (wallPartial_smooth hsm i).continuousOn).ae_eq (by
        filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
        exact wallPartial_inside (u s) i hx.1)
    have hfl_ae : ∀ᵐ x ∂pipeMeasure Lz,
        realToComplex (partial3 i (fluctuation Lz μ s (u s)) x) =
        realToComplex (Real.exp (μ * s) • nonZeroAxialR Lz (partial3 i (u s)) x) := by
      filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
      rw [fluctuation_partial hL hopen hper hx.1 i]; rfl
    have hmc : MemLp (fun x => Real.exp (μ * s) • nonZeroAxialR Lz (partial3 i (u s)) x) 2 (pipeMeasure Lz) :=
      (nonZeroAxialR_memLp hL hpi_mem).const_smul (Real.exp (μ * s))
    have hV_fl : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (V s) x =
        realToComplex (Real.exp (μ * s) • nonZeroAxialR Lz (partial3 i (u s)) x) := by
      filter_upwards [hu_V, hfl_ae] with x h1 h2 using h1.trans h2
    rw [norm_congr hV_fl, real_to_complex_normL2 hmc]
    have hsc : normL2Pipe Lz (fun x => Real.exp (μ * s) • nonZeroAxialR Lz (partial3 i (u s)) x) =
        Real.exp (μ * s) * normL2Pipe Lz (nonZeroAxialR Lz (partial3 i (u s))) := by
      unfold normL2Pipe normLpPipe
      change (eLpNorm (Real.exp (μ * s) • nonZeroAxialR Lz (partial3 i (u s))) 2 (pipeMeasure Lz)).toReal = _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [hsc]
    have hvc_u := vector_classical hL hsm.continuousOn (hopen.differentiableOn (by simp))
      (wallPartial_smooth hsm i).continuousOn (fun x hx => (wallPartial_inside (u s) i hx).symm)
      (fun x _ => hper x)
    have hvc_u' := weak_congr hvc_u (ae_of_all _ fun _ => rfl) (by
      filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
      rw [wallPartial_inside (u s) i hx.1])
    have hw_real : HasWeakDerivPipe Lz i (u s) (partial3 i (u s)) := by
      refine ⟨(hH10 s hs_in.1.le (hs_in.2.trans hT.2)).1.1.1, hpi_mem, fun χ hχ => ?_⟩
      have h1 := hvc_u'.2.2 χ hχ
      have hi₁ : Integrable (fun x => partial3 i χ x • u s x) (pipeMeasure Lz) :=
        memLp_one_iff_integrable.mp ((pipe_continuous_l2 (test_partial_continuous hχ.1.1 i) Lz).smul
          (hH10 s hs_in.1.le (hs_in.2.trans hT.2)).1.1.1)
      have hi₂ : Integrable (fun x => χ x • partial3 i (u s) x) (pipeMeasure Lz) :=
        memLp_one_iff_integrable.mp ((pipe_continuous_l2 hχ.1.1.continuous Lz).smul hpi_mem)
      have e₁ : ∫ x in PipeFund Lz, partial3 i χ x • realToComplex (u s x) =
          realToComplexCLM (∫ x in PipeFund Lz, partial3 i χ x • u s x) := by
        erw [← realToComplexCLM.integral_comp_comm hi₁]
        exact integral_congr_ae (ae_of_all _ fun x => (realToComplexCLM.map_smul _ _).symm)
      have e₂ : ∫ x in PipeFund Lz, χ x • realToComplex (partial3 i (u s) x) =
          realToComplexCLM (∫ x in PipeFund Lz, χ x • partial3 i (u s) x) := by
        erw [← realToComplexCLM.integral_comp_comm hi₂]
        exact integral_congr_ae (ae_of_all _ fun x => (realToComplexCLM.map_smul _ _).symm)
      rw [e₁, e₂, ← map_neg] at h1
      ext j
      have hj := congrArg (fun z : Space3C => (z j).re) h1
      fin_cases j <;> simpa [realToComplexCLM, realToComplex, mkSpace3C] using hj
    have hw_u_spec : HasWeakDerivPipe Lz i (u s) (weakDerivPipe Lz i (u s)) := by
      rw [weakDerivPipe, dite_eq_left ⟨_, hw_real⟩]
      exact (⟨_, hw_real⟩ : ∃ g, HasWeakDerivPipe Lz i _ g).choose_spec
    have hwd_u := weak_unique hL hw_u_spec hw_real
    exact mul_le_mul_of_nonneg_left ((nonZeroAxialR_normL2_le hL hpi_mem).trans_eq (norm_congr hwd_u).symm)
      (Real.exp_pos _).le
  unfold normGradL2Pipe normH1Pipe
  have hsq : ∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (V s)) ^ 2 ≤
      (Real.exp (μ * s) * Real.sqrt (normL2Pipe Lz (u s) ^ 2 +
        Real.sqrt (∑ i : Fin 3, normL2Pipe Lz (weakDerivPipe Lz i (u s)) ^ 2) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_add, Finset.mul_sum]
    refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ =>
      (pow_le_pow_left₀ ENNReal.toReal_nonneg (hcomp i) 2).trans_eq (mul_pow _ _ _))
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Lift the weighted fluctuation on `[0, T]` to a continuous `L²`-valued curve
differentiable on `(0, T)`. -/
theorem fluctuation_left_curve (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) :
    ∃ V : ℝ → PipeVelocity Lz,
      (∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x)) ∧
      ContinuousOn V (Icc (0 : ℝ) T) ∧
      ‖V 0‖ ≤ normL2Pipe Lz u₀ ∧
      (∀ s ∈ Ioo (0 : ℝ) T, ∃ D : PipeVelocity Lz, HasDerivAt V D s ∧
        ∀ᵐ x ∂pipeMeasure Lz, D x = realToComplex (deriv (fun r => fluctuation Lz μ r (u r) x) s)) ∧
      (∀ s ∈ Ioo (0 : ℝ) T, normGradL2Pipe Lz (V s) ≤ Real.exp (μ * s) * normH1Pipe Lz (u s)) := by
  have hmem (s : ℝ) (h : s ∈ Icc (0 : ℝ) T) :
      MemLp (fun x => realToComplex (fluctuation Lz μ s (u s) x)) 2 (pipeMeasure Lz) :=
    realToComplexCLM.comp_memLp'
      ((nonZeroAxialR_memLp hL (hs.2.1 s h.1 (h.2.trans_lt hT.2)).1.1.1).const_smul (Real.exp (μ * s)))
  let V : ℝ → PipeVelocity Lz := fun s => if h : s ∈ Icc (0 : ℝ) T then (hmem s h).toLp _ else 0
  have hV (s : ℝ) (h : s ∈ Icc (0 : ℝ) T) :
      ∀ᵐ x ∂pipeMeasure Lz, V s x = realToComplex (fluctuation Lz μ s (u s) x) := by
    unfold V; rw [dite_eq_left h]; exact (hmem s h).coeFn_toLp
  have hV0 : ‖V 0‖ ≤ normL2Pipe Lz u₀ := by
    have hm0 : MemLp (fluctuation Lz μ 0 (u 0)) 2 (pipeMeasure Lz) :=
      (nonZeroAxialR_memLp hL (hs.2.1 0 le_rfl (hT.1.trans hT.2)).1.1.1).const_smul (Real.exp (μ * 0))
    rw [pipe_norm_ae (hV 0 ⟨le_rfl, hT.1.le⟩), real_to_complex_normL2 hm0]
    have h0 : fluctuation Lz μ 0 (u 0) = nonZeroAxialR Lz (u 0) := by
      funext x; simp [fluctuation]
    rw [h0]
    exact (nonZeroAxialR_normL2_le hL (hs.2.1 0 le_rfl (hT.1.trans hT.2)).1.1.1).trans_eq
      (norm_congr hs.2.2.1)
  exact ⟨V, hV, fluctuation_left_cont hL hs hT hV, hV0,
    fun s hs_in => fluctuation_left_diff hs hT hV hs_in,
    fun s hs_in => fluctuation_left_grad hL hs hT hV hs_in⟩

end LeftCurve

section GluedOrbit

variable {Lz ν μ T Tmax M N : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}

/-- Energy derivative integrability on `(0, min 1 T]` for the left part of the glued orbit. -/
private lemma left_energy_integrable {V₀ : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)}
    (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 < μ) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax) (hV₀_cont : ContinuousOn V₀ (Ici 0))
    (hV₀_diff : ∀ s, 0 < s → s ≠ T → DifferentiableAt ℝ V₀ s)
    (hV₀_grad : ∀ s ∈ Ioo (0 : ℝ) T, normGradL2Pipe Lz (V₀ s) ≤ Real.exp (μ * s) * normH1Pipe Lz (u s))
    (hPDE_ae : ∀ᵐ s : ℝ, 0 < s → V₀ s = U s ∧ InDomainLnu Lz (U s) ∧
      ∃ q, InH1Pipe Lz q ∧ ∀ᵐ x ∂pipeMeasure Lz,
        deriv V₀ s x - (ν : ℂ) • weakLapPipe Lz (U s) x +
          (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
          weakGradPipeC Lz q x = μ • U s x + H s x) :
    IntegrableOn (fun s => 2 * inner ℝ (V₀ s) (deriv V₀ s)) (Ioc (0 : ℝ) (min 1 T)) := by
  let m := min 1 T
  have hmT : m ≤ T := min_le_right _ _
  have hH1_cont : ContinuousOn (fun s => normH1Pipe Lz (u s)) (Icc 0 m) :=
    normH1_continuous_on_Icc hL hs (hmT.trans_lt hT.2)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hH1_cont
  obtain ⟨M_V, hM_V⟩ := isCompact_Icc.bddAbove_image
    (hV₀_cont.mono (Icc_subset_Ici_self : Icc 0 m ⊆ Ici 0)).norm
  set M₁' := max M₁ 0
  set M_V' := max M_V 0
  set C_bd := 2 * ν * (Real.exp (μ * m) * M₁') ^ 2 + (4 + 2 * μ) * M_V' ^ 2
  have hdom_int : IntegrableOn (fun s => C_bd + 2 * M_V' * ‖H s‖) (Ioc 0 m) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) m)) := ⟨by simp⟩
    have hH_int : IntegrableOn (fun s => ‖H s‖) (Ioc 0 m) :=
      ((Lp.memLp H).norm.mono_measure Measure.restrict_le_self).integrable (by norm_num)
    exact (integrableOn_const (by simp)).add (hH_int.const_mul (2 * M_V'))
  have hmeas_der : AEStronglyMeasurable (fun s => 2 * inner ℝ (V₀ s) (deriv V₀ s))
      (volume.restrict (Ioc 0 m)) := by
    have hV_m : AEStronglyMeasurable V₀ (volume.restrict (Ioc 0 m)) :=
      (hV₀_cont.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
    have hD_m : AEStronglyMeasurable (deriv V₀) (volume.restrict (Ioc 0 m)) := by
      have hseq (n : ℕ) : AEStronglyMeasurable
          (fun s => ((n : ℝ) + 1) • (V₀ (s + ((n : ℝ) + 1)⁻¹) - V₀ s)) (volume.restrict (Ioc 0 m)) := by
        have hshift_c : ContinuousOn (fun s => V₀ (s + ((n : ℝ) + 1)⁻¹)) (Icc 0 m) :=
          hV₀_cont.comp (continuous_id.add continuous_const).continuousOn
            (fun s hs_in => show 0 ≤ s + ((n : ℝ) + 1)⁻¹ from add_nonneg hs_in.1 (by positivity))
        have h1 := ((hshift_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).sub hV_m
        exact h1.const_smul ((n : ℝ) + 1)
      refine aestronglyMeasurable_of_tendsto_ae atTop hseq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume m)] with s hs_in hne_m
      have hs_oo : s ∈ Ioo 0 T := ⟨hs_in.1, (lt_of_le_of_ne hs_in.2 hne_m).trans_le hmT⟩
      have hd := (hV₀_diff s hs_oo.1 hs_oo.2.ne).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      have hinv_t : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n => inv_ne_zero (by positivity))
      simpa only [Function.comp_def, slope_def_module, vsub_eq_sub, inv_inv] using hd.comp hinv_t
    exact (hV_m.inner hD_m).const_mul 2
  refine hdom_int.mono' hmeas_der ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hPDE_ae,
    ae_restrict_of_ae (Measure.ae_ne volume m)] with s hs_in hpe hne_m
  have hs_oo : s ∈ Ioo 0 m := ⟨hs_in.1, lt_of_le_of_ne hs_in.2 hne_m⟩
  have hs_0T : s ∈ Ioo 0 T := ⟨hs_oo.1, hs_oo.2.trans_le hmT⟩
  obtain ⟨hVU, hdomU, q, hqH1, hqEq⟩ := hpe hs_0T.1
  rw [← hVU] at hdomU hqEq
  obtain ⟨hR_m, hZ_m, hW_m⟩ := cylindrical_mem (Lp.memLp (V₀ s))
  let r_s := hR_m.toLp _; let z_s := hZ_m.toLp _; let w_s := hW_m.toLp _
  have hr_s : ‖w_s‖ ≤ ‖V₀ s‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hW_m.coeFn_toLp, ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx hx'
    rw [hx, radial_moment_identity, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ rad3 x from Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hx'.1.le)).trans (radial_le _ x)
  have hz_s : ‖z_s‖ ≤ ‖V₀ s‖ := Lp.norm_le_norm_of_ae_le
    (hZ_m.coeFn_toLp.mono fun x hx => by rw [hx]; exact axial_le _ x)
  have hstep : ∀ᵐ x ∂pipeMeasure Lz, inner ℝ (V₀ s x) (deriv V₀ s x) =
      ν * inner ℝ (V₀ s x) (weakLapPipe Lz (V₀ s) x) -
      inner ℝ (V₀ s x) ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (V₀ s) x) +
      2 * inner ℝ (w_s x) (z_s x) - inner ℝ (V₀ s x) (weakGradPipeC Lz q x) +
      μ * inner ℝ (V₀ s x) (V₀ s x) + inner ℝ (V₀ s x) (H s x) := by
    filter_upwards [hqEq, hW_m.coeFn_toLp, hZ_m.coeFn_toLp] with x hx hwx hzx
    have h := congrArg (fun y => inner ℝ (V₀ s x) y) hx
    rw [show (ν : ℂ) • weakLapPipe Lz (V₀ s) x = ν • weakLapPipe Lz (V₀ s) x by rw [Complex.coe_smul]] at h
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, lift_work] at h
    rw [hwx, hzx]; linarith only [h]
  obtain ⟨⟨hLap, h₁⟩, ⟨hAdv, h₂⟩, hgrad⟩ := weak_green hL (V₀ s) hdomU
  obtain ⟨hPress, h₃⟩ := hgrad q hqH1
  have hI := L2.integrable_inner (𝕜 := ℝ) w_s z_s
  have hJ := (hLap.const_mul ν).sub hAdv
  have hQ := (hJ.add (hI.const_mul 2)).sub hPress
  have hM := (L2.integrable_inner (𝕜 := ℝ) (V₀ s) (V₀ s)).const_mul μ
  have hi : inner ℝ (V₀ s) (deriv V₀ s) = _ :=
    (L2.inner_def (𝕜 := ℝ) (V₀ s) (deriv V₀ s)).trans (integral_congr_ae hstep)
  erw [integral_add (hQ.add hM) (L2.integrable_inner (𝕜 := ℝ) (V₀ s) (H s)), integral_add hQ hM,
    integral_sub (hJ.add (hI.const_mul 2)) hPress, integral_add hJ (hI.const_mul 2),
    integral_sub (hLap.const_mul ν) hAdv, integral_const_mul, integral_const_mul, integral_const_mul,
    h₁, h₂, h₃, ← L2.inner_def, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq] at hi
  have hVs_le : ‖V₀ s‖ ≤ M_V' := (hM_V (mem_image_of_mem _ ⟨hs_oo.1.le, hs_oo.2.le⟩)).trans (le_max_left _ _)
  have hus_le : normH1Pipe Lz (u s) ≤ M₁' :=
    (hM₁ (mem_image_of_mem _ ⟨hs_oo.1.le, hs_oo.2.le⟩)).trans (le_max_left _ _)
  have hg_le : normGradL2Pipe Lz (V₀ s) ≤ Real.exp (μ * m) * M₁' :=
    (hV₀_grad s hs_0T).trans (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs_oo.2, hμ]))
      hus_le (normH1Pipe_nonneg _ _) (Real.exp_pos _).le)
  have h1_abs : |inner ℝ w_s z_s| ≤ M_V' ^ 2 :=
    (abs_real_inner_le_norm w_s z_s).trans
      ((mul_le_mul (hr_s.trans hVs_le) (hz_s.trans hVs_le) (norm_nonneg _) (le_max_right _ _)).trans_eq (sq _).symm)
  have h2_abs : |inner ℝ (V₀ s) (H s)| ≤ M_V' * ‖H s‖ :=
    (abs_real_inner_le_norm (V₀ s) (H s)).trans (mul_le_mul_of_nonneg_right hVs_le (norm_nonneg _))
  have h3_sq : normGradL2Pipe Lz (V₀ s) ^ 2 ≤ (Real.exp (μ * m) * M₁') ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_le 2
  have h4_sq : ‖V₀ s‖ ^ 2 ≤ M_V' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hVs_le 2
  rw [Real.norm_eq_abs, hi]
  have habs : |2 * (ν * -(normGradL2Pipe Lz (V₀ s) ^ 2) - 0 + 2 * inner ℝ w_s z_s - 0 +
      μ * ‖V₀ s‖ ^ 2 + inner ℝ (V₀ s) (H s))| ≤
      2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2 + 4 * |inner ℝ w_s z_s| + 2 * μ * ‖V₀ s‖ ^ 2 +
      2 * |inner ℝ (V₀ s) (H s)| := by
    have hrew : 2 * (ν * -(normGradL2Pipe Lz (V₀ s) ^ 2) - 0 + 2 * inner ℝ w_s z_s - 0 +
        μ * ‖V₀ s‖ ^ 2 + inner ℝ (V₀ s) (H s)) =
        -(2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2) + 4 * inner ℝ w_s z_s + 2 * μ * ‖V₀ s‖ ^ 2 +
        2 * inner ℝ (V₀ s) (H s) := by ring
    rw [hrew]
    have ha1 := abs_add_le (-(2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2) + 4 * inner ℝ w_s z_s + 2 * μ * ‖V₀ s‖ ^ 2)
      (2 * inner ℝ (V₀ s) (H s))
    have ha2 := abs_add_le (-(2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2) + 4 * inner ℝ w_s z_s) (2 * μ * ‖V₀ s‖ ^ 2)
    have ha3 := abs_add_le (-(2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2)) (4 * inner ℝ w_s z_s)
    have hnn1 : 0 ≤ 2 * ν * normGradL2Pipe Lz (V₀ s) ^ 2 := mul_nonneg (mul_nonneg zero_le_two hν.le) (sq_nonneg _)
    have hnn2 : 0 ≤ 2 * μ * ‖V₀ s‖ ^ 2 := mul_nonneg (mul_nonneg zero_le_two hμ.le) (sq_nonneg _)
    rw [abs_neg, abs_of_nonneg hnn1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at ha3
    rw [abs_of_nonneg hnn2] at ha2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha1
    linarith only [ha1, ha2, ha3]
  dsimp only [C_bd]
  linarith [habs, mul_le_mul_of_nonneg_left h3_sq (by positivity : 0 ≤ 2 * ν),
    mul_le_mul_of_nonneg_left h1_abs (by norm_num : (0 : ℝ) ≤ 4),
    mul_le_mul_of_nonneg_left h4_sq (by positivity : 0 ≤ 2 * μ),
    mul_le_mul_of_nonneg_left h2_abs (by norm_num : (0 : ℝ) ≤ 2)]

set_option maxHeartbeats 600000 in
/-- Construct the full `ForcedOrbit` and `ForcedFields` by gluing the weighted physical
fluctuation on `[0, T]` with the exponentially weighted homogeneous linear orbit on `[T, ∞)`. -/
theorem build_forced_orbit {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (F : TimeL2 (Lp Space3 2 (pipeMeasure Lz)))
    (hF : ∀ᵐ s : ℝ, if s ∈ Ioo (0 : ℝ) T then
        ∀ᵐ x ∂pipeMeasure Lz, F s x = nonZeroAxialR Lz (weightedConvection μ s (u s)) x
      else F s = 0) :
    ∃ (V₀ : ℝ → PipeVelocity Lz) (U H : TimeL2 (PipeVelocity Lz)),
      (∀ᵐ x ∂pipeMeasure Lz, V₀ 0 x = realToComplex (nonZeroAxialR Lz (u 0) x)) ∧
      ‖V₀ 0‖ ≤ normL2Pipe Lz u₀ ∧
      ForcedFields Lz μ T u F U H ∧ ForcedOrbit Lz ν μ T V₀ U H := by
  obtain ⟨V_left, hVl_ae, hVl_cont, hVl_0, hVl_diff, hVl_grad⟩ :=
    fluctuation_left_curve (μ := μ) hL hs hT
  let negRTC : Lp Space3 2 (pipeMeasure Lz) →L[ℝ] PipeVelocity Lz :=
    (-realToComplexCLM).compLpL 2 (pipeMeasure Lz)
  let H : TimeL2 (PipeVelocity Lz) := negRTC.compLp F
  have hH_ae : ∀ᵐ s : ℝ, ∀ᵐ x ∂pipeMeasure Lz, H s x = -realToComplex (F s x) := by
    filter_upwards [negRTC.coeFn_compLp F] with s hs_eq
    rw [hs_eq]
    filter_upwards [(-realToComplexCLM).coeFn_compLp (F s)] with x hx
    exact hx
  have hH_zero : ∀ᵐ s : ℝ, s ∉ Ioo (0 : ℝ) T → H s = 0 := by
    filter_upwards [negRTC.coeFn_compLp F, hF] with s h1 h2 hs_not
    rw [ite_eq_right hs_not] at h2
    rw [h1, h2, map_zero]
  have hpos_T := fluctuation_at_positive_time (μ := μ) hL hs hT
  have hVT_inH : InHPipeC Lz (V_left T) := by
    rw [← state_iff hL (ae_of_all _ fun _ => rfl)]
    exact (state_iff hL (hVl_ae T ⟨hT.1.le, le_rfl⟩)).mpr hpos_T.2.1
  obtain ⟨w, hwg⟩ := HL.orbit_exists ν hν (V_left T) hVT_inH
  obtain ⟨W_orb, hW_ae, hW_cont⟩ := lift_orbit hwg
  have hW0 : W_orb 0 = V_left T := by
    apply Lp.ext
    filter_upwards [hW_ae 0 le_rfl, hwg.2.1] with x h1 h2 using h1.trans h2
  let V₀ : ℝ → PipeVelocity Lz := fun s =>
    if s ≤ T then V_left s else Real.exp (μ * (s - T)) • W_orb (s - T)
  have hV₀_left : ∀ s ≤ T, V₀ s = V_left s := fun s h => ite_eq_left h
  have hV₀_right : ∀ s ≥ T, V₀ s = Real.exp (μ * (s - T)) • W_orb (s - T) := fun s h => by
    unfold V₀
    split_ifs with hle
    · have heq : s = T := le_antisymm hle h
      rw [heq, sub_self, mul_zero, Real.exp_zero, one_smul, hW0]
    · rfl
  have hV₀_cont : ContinuousOn V₀ (Ici 0) := by
    have h1 : ContinuousOn V₀ (Icc 0 T) := hVl_cont.congr fun s hs_in => hV₀_left s hs_in.2
    have h2 : ContinuousOn V₀ (Ici T) := by
      have hcr : ContinuousOn (fun s => Real.exp (μ * (s - T)) • W_orb (s - T)) (Ici T) :=
        (by fun_prop : Continuous fun s => Real.exp (μ * (s - T))).continuousOn.smul
          (hW_cont.comp (continuous_id.sub continuous_const).continuousOn
            (fun s hs_in => sub_nonneg.mpr hs_in))
      exact hcr.congr fun s hs_in => hV₀_right s hs_in
    have hunion : Ici (0 : ℝ) = Icc 0 T ∪ Ici T := by
      ext s; simp only [mem_Ici, mem_union, mem_Icc]
      constructor
      · intro hs0; rcases le_total s T with h | h; exact Or.inl ⟨hs0, h⟩; exact Or.inr h
      · rintro (⟨hs0, _⟩ | h); exact hs0; exact hT.1.le.trans h
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  have hV₀_diff : ∀ s, 0 < s → s ≠ T → DifferentiableAt ℝ V₀ s := by
    intro s hs0 hsT
    rcases lt_or_gt_of_ne hsT with hlt | hgt
    · obtain ⟨D, hD, _⟩ := hVl_diff s ⟨hs0, hlt⟩
      refine (hD.congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [Iio_mem_nhds hlt] with r hr using hV₀_left r hr.le
    · obtain ⟨D, hD, _⟩ := strong_resolvent_pair hwg hW_ae 0 (s - T) (sub_pos.mpr hgt)
      have h1 : HasDerivAt (fun r => Real.exp (μ * (r - T))) (Real.exp (μ * (s - T)) * μ) s := by
        simpa only [mul_one] using (((hasDerivAt_id' s).sub_const T).const_mul μ).exp
      have h2 : HasDerivAt (fun r => W_orb (r - T)) D s := by
        simpa only [Function.comp_def, one_smul] using hD.scomp s ((hasDerivAt_id' s).sub_const T)
      refine ((h1.smul h2).congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [Ioi_mem_nhds hgt] with r hr using hV₀_right r hr.le
  -- Faster decay makes U ∈ TimeL2
  obtain ⟨C_dec, hC_dec⟩ := faster_rate HL hν hres2 hμ hμ1 (V_left T) w hVT_inH hwg
  set δ_rate := rateStep M
  have hδ_pos : 0 < δ_rate := rateStep_pos M
  let U_raw : ℝ → PipeVelocity Lz := fun s => if 0 < s then V₀ s else 0
  have hU_mem : MemLp U_raw 2 volume := by
    have hmeas : AEStronglyMeasurable U_raw volume := by
      have h1 : AEStronglyMeasurable (Set.Ioi (0 : ℝ) |>.indicator V₀) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
          ((hV₀_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      exact h1.congr (ae_of_all _ fun s => by simp [U_raw, Set.indicator])
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have h0 : IntegrableOn (fun s => ‖U_raw s‖ ^ 2) (Iic 0) :=
      (integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
        (fun s hs => by simp [U_raw, not_lt.mpr hs]) measurableSet_Iic
    have h1 : IntegrableOn (fun s => ‖U_raw s‖ ^ 2) (Ioc 0 T) := by
      have hc : ContinuousOn (fun s => ‖V₀ s‖ ^ 2) (Icc 0 T) :=
        (hV₀_cont.mono Icc_subset_Ici_self).norm.pow 2
      exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun s hs => by simp [U_raw, hs.1]) measurableSet_Ioc
    have h2 : IntegrableOn (fun s => ‖U_raw s‖ ^ 2) (Ioi T) := by
      have hshift : IntegrableOn (fun s => C_dec ^ 2 * Real.exp (-(2 * δ_rate * (s - T)))) (Ioi T) := by
        have hi : IntegrableOn (fun s => (C_dec ^ 2 * Real.exp (2 * δ_rate * T)) * Real.exp ((-(2 * δ_rate)) * s)) (Ioi T) :=
          (integrableOn_exp_mul_Ioi (a := -(2 * δ_rate)) (by linarith) T).const_mul _
        refine hi.congr_fun (fun s _ => ?_) measurableSet_Ioi
        dsimp only
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      refine hshift.mono' ((hmeas.norm.pow 2).mono_measure Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs_gt
      have hs0 : 0 < s := hT.1.trans hs_gt
      have hst : 0 ≤ s - T := sub_nonneg.mpr hs_gt.le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [U_raw, ite_eq_left hs0, hV₀_right s hs_gt.le, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, pipe_norm_ae (hW_ae (s - T) hst)]
      have hwn : 0 ≤ normL2Pipe Lz (w (s - T)) := ENNReal.toReal_nonneg
      have hb : Real.exp (μ * (s - T)) * normL2Pipe Lz (w (s - T)) ≤
          C_dec * Real.exp (-δ_rate * (s - T)) := by
        calc Real.exp (μ * (s - T)) * normL2Pipe Lz (w (s - T))
            ≤ Real.exp (μ * (s - T)) * (C_dec * Real.exp (-(μ + δ_rate) * (s - T))) :=
              mul_le_mul_of_nonneg_left (hC_dec (s - T) hst) (Real.exp_pos _).le
          _ = C_dec * (Real.exp (μ * (s - T)) * Real.exp (-(μ + δ_rate) * (s - T))) := by ring
          _ = C_dec * Real.exp (-δ_rate * (s - T)) := by
              rw [← Real.exp_add]; congr 2; ring
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hwn) hb 2
      have hrhs : (C_dec * Real.exp (-δ_rate * (s - T))) ^ 2 =
          C_dec ^ 2 * Real.exp (-(2 * δ_rate * (s - T))) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      exact hsq.trans_eq hrhs
    have hunion : (univ : Set ℝ) = Iic 0 ∪ (Ioc 0 T ∪ Ioi T) := by
      ext s; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
      rcases le_or_gt s 0 with h | h
      · exact Or.inl h
      · rcases le_or_gt s T with h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr h')
    rw [← integrableOn_univ, hunion]
    exact h0.union (h1.union h2)
  let U : TimeL2 (PipeVelocity Lz) := hU_mem.toLp U_raw
  have hU_ae : ∀ᵐ s : ℝ, U s = U_raw s := hU_mem.coeFn_toLp
  -- PDE on (0, T) and (T, ∞)
  have hPDE_ae : ∀ᵐ s : ℝ, (s ≤ 0 → U s = 0 ∧ H s = 0) ∧ (0 < s → V₀ s = U s ∧ InDomainLnu Lz (U s) ∧
      InHPipeC Lz (U s) ∧ (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H s) x = 0) ∧
      ∃ q, InH1Pipe Lz q ∧ IsAxialPeriodic Lz q ∧ ∀ᵐ x ∂pipeMeasure Lz,
        deriv V₀ s x - (ν : ℂ) • weakLapPipe Lz (U s) x +
          (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
          weakGradPipeC Lz q x = μ • U s x + H s x) := by
    filter_upwards [hU_ae, hH_ae, hH_zero, hF, Measure.ae_ne volume T] with s hUs hHs hHz hFs hneT
    constructor
    · intro hs0
      refine ⟨by rw [hUs]; simp [U_raw, not_lt.mpr hs0], hHz (fun h => not_lt.mpr hs0 h.1)⟩
    · intro hs0
      have hVU : V₀ s = U s := by rw [hUs]; simp [U_raw, hs0]
      rcases lt_or_gt_of_ne hneT with hlt | hgt
      · -- s ∈ (0, T)
        rw [ite_eq_left ⟨hs0, hlt⟩] at hFs
        have hpos := fluctuation_at_positive_time (μ := μ) hL hs ⟨hs0, hlt.trans hT.2⟩
        obtain ⟨hdom, hH, hwd1, hlap, q, hqH1, hqPer, hqEq⟩ := hpos
        obtain ⟨D, hD, hD_ae⟩ := hVl_diff s ⟨hs0, hlt⟩
        have hder_eq : deriv V₀ s = D :=
          (hD.congr_of_eventuallyEq (by
            filter_upwards [Iio_mem_nhds hlt] with r hr using hV₀_left r hr.le)).deriv
        have hU_eq : ∀ᵐ x ∂pipeMeasure Lz, U s x = realToComplex (fluctuation Lz μ s (u s) x) := by
          rw [← hVU, hV₀_left s hlt.le]; exact hVl_ae s ⟨hs0.le, hlt.le⟩
        have hdomU : InDomainLnu Lz (U s) := by
          have h1 : InH1Pipe Lz (U s) := hdom.1.1.congr (hU_eq.mono fun _ h => h.symm)
          have h2 : InH2Pipe Lz (U s) := ⟨h1, fun i => (hdom.1.2 i).congr
            (weak_unique hL (weak_congr (hdom.1.1.weak i) (hU_eq.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
              (h1.weak i))⟩
          have h3 : InH10Pipe Lz (U s) := ⟨h1, fun ε hε => by
            obtain ⟨φ, hφ, hcl⟩ := hdom.2.1.2 ε hε
            refine ⟨φ, hφ, ?_⟩
            have he_sub : ∀ᵐ x ∂pipeMeasure Lz, U s x - φ x =
                realToComplex (fluctuation Lz μ s (u s) x) - φ x :=
              hU_eq.mono fun x hx => by rw [hx]
            have h1_sub : InH1Pipe Lz (fun x => realToComplex (fluctuation Lz μ s (u s) x) - φ x) :=
              (hdom.1.1.mix (hφ.1.h1 hL) 1 (-1)).congr (ae_of_all _ fun x => by simp [sub_eq_add_neg])
            have h1_sub' : InH1Pipe Lz (fun x => U s x - φ x) := h1_sub.congr (he_sub.mono fun _ h => h.symm)
            have hnorm_eq : normH1Pipe Lz (fun x => U s x - φ x) =
                normH1Pipe Lz (fun x => realToComplex (fluctuation Lz μ s (u s) x) - φ x) := by
              unfold normH1Pipe normGradL2Pipe
              rw [norm_congr he_sub]
              congr 4
              refine Finset.sum_congr rfl fun i _ => ?_
              exact congrArg (· ^ 2) (norm_congr (weak_unique hL (h1_sub'.weak i)
                (weak_congr (h1_sub.weak i) (he_sub.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))))
            rwa [hnorm_eq]⟩
          have h4 : IsSolenoidalPipeC Lz (U s) :=
            ⟨Lp.memLp _, fun φ hφ => by
              rw [← hdom.2.2.2 φ hφ]
              apply integral_congr_ae
              filter_upwards [hU_eq] with x hx; rw [hx]⟩
          exact ⟨h2, h3, h4⟩
        have hHU : InHPipeC Lz (U s) :=
          (state_iff hL (ae_of_all _ fun _ => rfl)).mp ((state_iff hL hU_eq).mpr hH)
        have hHm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H s) x = 0 := by
          have hsm_s : ContDiffOn ℝ ∞ (u s) closedPipe :=
            hs.2.2.2.2.2.2.1.1.comp (f := fun x : Space3 => (s, x))
              (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨⟨hs0, hlt.trans hT.2⟩, hx⟩)
          have hwc_c : ContinuousOn (fun x => Real.exp (μ * s) • ∑ i : Fin 3, u s x i • wallPartial i (u s) x) closedPipe :=
            (continuousOn_const (c := Real.exp (μ * s))).smul (continuousOn_finsetSum _ fun i _ =>
              ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).continuous.comp_continuousOn hsm_s.continuousOn).smul
                (wallPartial_smooth hsm_s i).continuousOn)
          have hwc_mem : MemLp (weightedConvection μ s (u s)) 2 (pipeMeasure Lz) :=
            (continuousOn_closedPipe_memLp hwc_c).ae_eq (by
              filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx
              unfold weightedConvection advect3R
              simp only [wallPartial_inside (u s) _ hx.1])
          have hmc : MemLp (fun x => realToComplex (nonZeroAxialR Lz (weightedConvection μ s (u s)) x)) 2 (pipeMeasure Lz) :=
            realToComplexCLM.comp_memLp' (nonZeroAxialR_memLp hL hwc_mem)
          have h0 := axialMeanC_nonZeroAxialR hL hwc_mem
          have hHs_eq : ∀ᵐ x ∂pipeMeasure Lz, H s x =
              ((-1 : ℂ) • fun y => realToComplex (nonZeroAxialR Lz (weightedConvection μ s (u s)) y)) x := by
            filter_upwards [hHs, hFs] with x h1 h2
            rw [h1, h2, Pi.smul_apply, neg_one_smul]
          have hmf : H s ∈ meanFree Lz := (meanFree_iff hL hHs_eq).mpr (by
            filter_upwards [h0, axial_mix hmc hmc (-1 : ℂ) 0] with x hx hm
            simpa only [zero_smul, add_zero, hx, smul_zero] using hm)
          exact (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp hmf
        refine ⟨hVU, hdomU, hHU, hHm, q, hqH1, hqPer, ?_⟩
        have hwd_U (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz i (U s) x =
            weakDerivPipe Lz i (fun y => realToComplex (fluctuation Lz μ s (u s) y)) x :=
          weak_unique hL (hdomU.1.1.weak i)
            (weak_congr (hdom.1.1.weak i) (hU_eq.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
        have hlap_U : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz (U s) x =
            weakLapPipe Lz (fun y => realToComplex (fluctuation Lz μ s (u s) y)) x := by
          have he2 (i : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
              weakDerivPipe Lz i (weakDerivPipe Lz i (U s)) x =
              weakDerivPipe Lz i (weakDerivPipe Lz i (fun y => realToComplex (fluctuation Lz μ s (u s) y))) x :=
            weak_unique hL ((hdomU.1.2 i).weak i)
              (weak_congr ((hdom.1.2 i).weak i) ((hwd_U i).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
          filter_upwards [ae_all_iff.mpr he2] with x hx
          unfold weakLapPipe; exact Finset.sum_congr rfl fun i _ => hx i
        filter_upwards [hqEq, hU_eq, hwd_U 2, hlap_U, hD_ae, hHs, hFs] with x h1 h2 h3 h4 h5 h6 h7
        rw [hder_eq, h5, h4, h3, h6, h7]
        have hw_eq : WfieldC (U s) x = WfieldC (fun y => realToComplex (fluctuation Lz μ s (u s) y)) x := by
          unfold WfieldC; rw [h2]
        rw [hw_eq, h2, ← sub_eq_add_neg]
        exact h1
      · -- s > T
        have hH0 : H s = 0 := hHz (fun h => hgt.not_gt h.2)
        set τ := s - T
        have hτ : 0 < τ := sub_pos.mpr hgt
        set e := Real.exp (μ * τ)
        obtain ⟨hdom_w, dtw, pw, hdtw_H, hpw_H1, hpw_per, hdtw_der, hpw_eq⟩ := hwg.2.2.2 τ hτ
        let D_w : PipeVelocity Lz := hdtw_H.1.1.toLp dtw
        have hD_w : HasDerivAt W_orb D_w τ :=
          strong_orbit_deriv hτ hW_ae hdtw_H.1.1.coeFn_toLp hdtw_der
        have hder_V₀ : deriv V₀ s = e • D_w + (e * μ) • W_orb τ := by
          have h1 : HasDerivAt (fun r => Real.exp (μ * (r - T))) (e * μ) s := by
            simpa only [τ, e, mul_one] using (((hasDerivAt_id' s).sub_const T).const_mul μ).exp
          have h2 : HasDerivAt (fun r => W_orb (r - T)) D_w s := by
            simpa only [τ, Function.comp_def, one_smul] using hD_w.scomp s ((hasDerivAt_id' s).sub_const T)
          exact ((h1.smul h2).congr_of_eventuallyEq (by
            filter_upwards [Ioi_mem_nhds hgt] with r hr using hV₀_right r hr.le)).deriv
        have hU_eq : ∀ᵐ x ∂pipeMeasure Lz, U s x = (e : ℂ) • w τ x := by
          rw [← hVU, hV₀_right s hgt.le]
          filter_upwards [Lp.coeFn_smul e (W_orb τ), hW_ae τ hτ.le] with x h1 h2
          rw [h1, Pi.smul_apply, h2, Complex.coe_smul]
        have hscaled : SobolevResolvent Lz ν 0 (-((e : ℂ) • dtw)) ((e : ℂ) • w τ) := by
          have hraw : SobolevResolvent Lz ν 0 (-dtw) (w τ) := by
            refine ⟨hdom_w, hwg.1 τ hτ.le, pw, hpw_H1, hpw_per, ?_⟩
            filter_upwards [hpw_eq] with x hx
            rw [zero_smul, Pi.neg_apply]
            exact sub_eq_zero.mp (by rw [zero_sub]; exact Eq.trans (by abel) hx)
          have hmix := hraw.mix hL hraw (e : ℂ) 0
          simpa only [zero_smul, add_zero, smul_neg, neg_zero] using hmix
        have hU_sol : SobolevResolvent Lz ν 0 (-((e : ℂ) • dtw)) (U s) :=
          hscaled.congr ((state_iff hL (ae_of_all _ fun _ => rfl)).mp
            ((state_iff hL hU_eq).mpr hscaled.2.1)) (hU_eq.mono fun _ h => h.symm)
        obtain ⟨hdomU, hHU, q, hqH1, hqPer, hqEq⟩ := hU_sol
        have hHm : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (H s) x = 0 := by
          rw [hH0]
          exact (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp (meanFree Lz).zero_mem
        refine ⟨hVU, hdomU, hHU, hHm, q, hqH1, hqPer, ?_⟩
        filter_upwards [hqEq, hU_eq, Lp.coeFn_add (e • D_w) ((e * μ) • W_orb τ),
          Lp.coeFn_smul (e * μ) (W_orb τ), Lp.coeFn_smul e D_w, hW_ae τ hτ.le,
          hdtw_H.1.1.coeFn_toLp, Lp.coeFn_zero Space3C 2 (pipeMeasure Lz)]
          with x h1 h2 h3 h4 h5 h6 h7 h8
        rw [hder_V₀, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7, hH0, h8,
          Pi.zero_apply, add_zero]
        rw [zero_smul, zero_sub] at h1
        have hmul : (e * μ) • w τ x = μ • U s x := by
          rw [h2, Complex.coe_smul, mul_comm e μ, mul_smul]
        rw [hmul]
        have h1' : -((ν : ℂ) • weakLapPipe Lz (U s) x) +
            (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
            weakGradPipeC Lz q x = -(e • dtw x) := by
          simpa only [Pi.neg_apply, Pi.smul_apply, Complex.coe_smul] using h1
        rw [← sub_eq_zero]
        have h1'' : -((ν : ℂ) • weakLapPipe Lz (U s) x) +
            (poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (U s) x + mkSpace3C 0 0 (-2 * WfieldC (U s) x) +
            weakGradPipeC Lz q x + e • dtw x = 0 := by rw [h1', neg_add_cancel]
        rw [← h1'']
        abel
  -- Integrability on (0, 1]
  have hInt01 : IntegrableOn (fun s => 2 * inner ℝ (V₀ s) (deriv V₀ s)) (Ioc (0 : ℝ) 1) := by
    let m := min 1 T
    have hm0 : 0 < m := lt_min zero_lt_one hT.1
    have hm1 : m ≤ 1 := min_le_left _ _
    have hLeft := left_energy_integrable hL hν hμ hs hT hV₀_cont hV₀_diff
      (fun s hs_in => by rw [hV₀_left s hs_in.2.le]; exact hVl_grad s hs_in)
      (hPDE_ae.mono fun s h hs0 => by
        obtain ⟨h1, h2, _, _, q, hq, _, he⟩ := h.2 hs0
        exact ⟨h1, h2, q, hq, he⟩)
    have hRight : IntegrableOn (fun s => 2 * inner ℝ (V₀ s) (deriv V₀ s)) (Ioc m 1) := by
      rcases le_or_gt 1 T with h1T | hT1
      · have hm_eq : m = 1 := min_eq_left h1T
        rw [hm_eq, Ioc_self]; exact integrableOn_empty
      · have hm_eq : m = T := min_eq_right hT1.le
        rw [hm_eq]
        obtain ⟨W_wk, hW_wk_cont, hW_wk⟩ := continuous_work hL hν hVT_inH hwg
        have hcont_U : ContinuousOn (fun τ => normL2Pipe Lz (w τ)) (Ici 0) :=
          hW_cont.norm.congr fun τ hτ => (pipe_norm_ae (hW_ae τ hτ)).symm
        obtain ⟨hD_int, _⟩ := dissipation_balance (μ := μ) hcont_U hW_wk_cont (sub_nonneg.mpr hT1.le)
          (fun τ hτ => (hW_wk τ hτ).1) (fun τ _ => by positivity)
        let B : ℝ → ℝ := fun τ => Real.exp (μ * τ) ^ 2 * (2 * μ * normL2Pipe Lz (w τ) ^ 2 + W_wk τ)
        have hB_int : IntegrableOn B (Ioc 0 (1 - T)) :=
          ((by unfold B; fun_prop : ContinuousOn B (Ici 0)).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        have htot : IntegrableOn (fun τ => B τ - Real.exp (μ * τ) ^ 2 * (2 * ν * normGradL2Pipe Lz (w τ) ^ 2))
            (Ioc 0 (1 - T)) := hB_int.sub hD_int
        have hshift : IntegrableOn (fun s => B (s - T) - Real.exp (μ * (s - T)) ^ 2 *
            (2 * ν * normGradL2Pipe Lz (w (s - T)) ^ 2)) (Ioc T 1) := by
          have hind : Integrable ((Ioc (0 : ℝ) (1 - T)).indicator
              (fun τ => B τ - Real.exp (μ * τ) ^ 2 * (2 * ν * normGradL2Pipe Lz (w τ) ^ 2))) volume :=
            (integrable_indicator_iff measurableSet_Ioc).mpr htot
          have hcomp := hind.comp_sub_right T
          rw [← integrable_indicator_iff measurableSet_Ioc]
          refine hcomp.congr (ae_of_all _ fun s => ?_)
          change (Ioc (0 : ℝ) (1 - T)).indicator _ (s - T) = (Ioc T 1).indicator _ s
          by_cases h : s ∈ Ioc T 1
          · have h' : s - T ∈ Ioc (0 : ℝ) (1 - T) := ⟨sub_pos.mpr h.1, by linarith [h.2]⟩
            rw [indicator_of_mem h', indicator_of_mem h]
          · have h' : s - T ∉ Ioc (0 : ℝ) (1 - T) := fun hc => h ⟨by linarith [hc.1], by linarith [hc.2]⟩
            rw [indicator_of_notMem h', indicator_of_notMem h]
        refine hshift.congr_fun (fun s hs_in => ?_) measurableSet_Ioc
        set τ := s - T
        have hτ : 0 < τ := sub_pos.mpr hs_in.1
        have h1 : HasDerivAt (fun r => ‖V₀ r‖ ^ 2) (2 * inner ℝ (V₀ s) (deriv V₀ s)) s :=
          (hV₀_diff s (hT.1.trans hs_in.1) hs_in.1.ne').hasDerivAt.norm_sq
        have h2 : HasDerivAt (fun r => ‖V₀ r‖ ^ 2)
            (B τ - Real.exp (μ * τ) ^ 2 * (2 * ν * normGradL2Pipe Lz (w τ) ^ 2)) s := by
          have hnorm_eq : (fun r => ‖V₀ r‖ ^ 2) =ᶠ[𝓝 s]
              fun r => Real.exp (μ * (r - T)) ^ 2 * normL2Pipe Lz (w (r - T)) ^ 2 := by
            filter_upwards [Ioi_mem_nhds hs_in.1] with r hr
            rw [hV₀_right r hr.le, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
              pipe_norm_ae (hW_ae (r - T) (sub_nonneg.mpr hr.le))]
          have he : HasDerivAt (fun r => Real.exp (μ * (r - T))) (Real.exp (μ * τ) * μ) s := by
            simpa only [τ, mul_one] using (((hasDerivAt_id' s).sub_const T).const_mul μ).exp
          have hw_d : HasDerivAt (fun r => normL2Pipe Lz (w (r - T)) ^ 2)
              (W_wk τ - 2 * ν * normGradL2Pipe Lz (w τ) ^ 2) s := by
            simpa only [τ, Function.comp_def, mul_one] using (hW_wk τ hτ).1.comp s ((hasDerivAt_id' s).sub_const T)
          exact (((he.pow 2).mul hw_d).congr_of_eventuallyEq hnorm_eq).congr_deriv (by
            dsimp only [B, Pi.pow_apply]; ring)
        exact h2.unique h1
    rw [← Ioc_union_Ioc_eq_Ioc hm0.le hm1]
    exact hLeft.union hRight
  refine ⟨V₀, U, H, ?_, ?_, ?_, hV₀_cont, hV₀_diff, hInt01, hPDE_ae⟩
  · rw [hV₀_left 0 hT.1.le]
    filter_upwards [hVl_ae 0 ⟨le_rfl, hT.1.le⟩] with x hx
    simpa [fluctuation] using hx
  · rw [hV₀_left 0 hT.1.le]; exact hVl_0
  · filter_upwards [hU_ae, hH_ae] with s hUs hHs
    refine ⟨fun hs_in => ?_, hHs⟩
    rw [hUs]; simp only [U_raw, ite_eq_left hs_in.1, hV₀_left s hs_in.2.le]
    exact hVl_ae s ⟨hs_in.1.le, hs_in.2.le⟩

/-- Derive `ForcedResponse` directly from `build_forced_orbit` for the H¹ route (Theorem 1.3). -/
theorem build_forced_response {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {p q r : TimeL2 ℝ} {F : TimeL2 (Lp Space3 2 (pipeMeasure Lz))}
    (hprod : ProductSlices Lz μ T u p q r F) :
    ForcedResponse u Lz ν μ T (normH1Pipe Lz u₀)
      (timeL2 T (fun s => normL2Pipe Lz (compR_R (fluctuation Lz μ s (u s)))) +
       timeL2 T (fun s => normL2Pipe Lz (fun x => fluctuation Lz μ s (u s) x 2)))
      (timeL2 T (fun s => normL2Pipe Lz (fluctuation Lz μ s (u s)))) F := by
  have hF : ∀ᵐ s : ℝ, if s ∈ Ioo (0 : ℝ) T then
      ∀ᵐ x ∂pipeMeasure Lz, F s x = nonZeroAxialR Lz (weightedConvection μ s (u s)) x
    else F s = 0 := by
    filter_upwards [hprod] with s hs_p
    split at hs_p
    · rename_i h
      simp only [h, ↓reduceIte]
      obtain ⟨_, _, _, _, _, _, hrep⟩ := hs_p
      exact hrep.mono fun _ hx => hx.1
    · rename_i h
      simp only [h, ↓reduceIte]
      exact hs_p
  obtain ⟨V₀, U, H, _, hV0_L2, hfields, horb⟩ :=
    build_forced_orbit HL hν hμ hμ1 hres2 hs hT F hF
  refine ⟨V₀, U, H, hV0_L2.trans (real_value_le_H1 Lz u₀), hfields, horb, ?_, ?_⟩
  · have hR : timeL2 T (fun s => normL2Pipe Lz (compR_R (fluctuation Lz μ s (u s)))) =
        timeL2 T (fun s => normL2Pipe Lz (compR_C (U s))) := by
      unfold timeL2 timeLp
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfields] with s hs_in hf
      unfold normL2Pipe normLpPipe
      congr 1
      have h1 : ∀ᵐ x ∂pipeMeasure Lz, compR_C (U s) x = ((compR_R (fluctuation Lz μ s (u s)) x : ℝ) : ℂ) := by
        filter_upwards [hf.1 hs_in] with x hx
        unfold compR_C compR_R WfieldC WfieldR
        rw [hx]
        split_ifs with h0
        · simp
        · simp only [realToComplex, mkSpace3C, WithLp.equiv_symm_apply, PiLp.toLp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          push_cast; ring
      have hmemU := (cylindrical_mem (Lp.memLp (U s))).1
      have hmemR : MemLp (compR_R (fluctuation Lz μ s (u s))) 2 (pipeMeasure Lz) :=
        (Complex.reCLM.comp_memLp' hmemU).ae_eq (h1.mono fun x hx => by simp [hx])
      exact eLpNorm_congr_norm_ae hmemR.aestronglyMeasurable hmemU.aestronglyMeasurable
        (h1.mono fun x hx => by rw [hx, Complex.norm_real])
    have hZ : timeL2 T (fun s => normL2Pipe Lz (fun x => fluctuation Lz μ s (u s) x 2)) =
        timeL2 T (fun s => normL2Pipe Lz (compZ_C (U s))) := by
      unfold timeL2 timeLp
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfields] with s hs_in hf
      unfold normL2Pipe normLpPipe
      congr 1
      have h1 : ∀ᵐ x ∂pipeMeasure Lz, compZ_C (U s) x = ((fluctuation Lz μ s (u s) x 2 : ℝ) : ℂ) := by
        filter_upwards [hf.1 hs_in] with x hx
        simp [compZ_C, hx, realToComplex, mkSpace3C]
      have hmemU := (cylindrical_mem (Lp.memLp (U s))).2.1
      have hmemZ : MemLp (fun x => fluctuation Lz μ s (u s) x 2) 2 (pipeMeasure Lz) :=
        (Complex.reCLM.comp_memLp' hmemU).ae_eq (h1.mono fun x hx => by simp [hx])
      exact eLpNorm_congr_norm_ae hmemZ.aestronglyMeasurable hmemU.aestronglyMeasurable
        (h1.mono fun x hx => by rw [hx, Complex.norm_real])
    rw [hR, hZ]
  · unfold localNorm timeL2 timeLp
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfields] with s hs_in hf
    rw [pipe_norm_ae (hf.1 hs_in)]
    have hm : MemLp (fluctuation Lz μ s (u s)) 2 (pipeMeasure Lz) :=
      (nonZeroAxialR_memLp hL (hs.2.1 s hs_in.1.le (hs_in.2.trans hT.2)).1.1.1).const_smul (Real.exp (μ * s))
    exact (real_to_complex_normL2 hm).symm

end GluedOrbit

end PipePoiseuille
