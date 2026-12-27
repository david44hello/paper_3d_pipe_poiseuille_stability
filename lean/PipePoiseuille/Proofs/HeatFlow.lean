-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.StokesBasis
public import PipePoiseuille.Proofs.ForcedContinuation
public import PipePoiseuille.Proofs.HeatTransfer
public import PipePoiseuille.Proofs.ModeBounds
public import PipePoiseuille.Proofs.ForceJets
public import PipePoiseuille.Proofs.PipeSobolevLinf
public import PipePoiseuille.Proofs.StokesDataBuild

/-!
# Spectral Stokes heat flow and derivation of `HeatResponse`

Constructs the damped Stokes heat flow `V₀(t) = e^{-((1-μ) + ν A_S) t} v₀`
explicitly in the countable joint Stokes/axial Hilbert basis built in
`StokesBasis.lean`, defines its H² jet `U`, axial derivative H² jet `Z`,
and polynomial drift H² jet `B`, verifies `HeatOrbit` and both `DampedGraph`
expansions, and combines with `build_forced_orbit` from `ForcedContinuation.lean`
to prove `build_heat_response` with zero new axioms.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

section RealToComplexH3

variable {Lz : ℝ}

lemma real_to_complex_H1 (hL : 0 < Lz) {u : Space3 → Space3} (hu : InH1Pipe Lz u) :
    InH1Pipe Lz (fun x => realToComplex (u x)) ∧
    ∀ i : Fin 3, ∀ᵐ x ∂pipeMeasure Lz,
      weakDerivPipe Lz i (fun y => realToComplex (u y)) x =
      realToComplex (weakDerivPipe Lz i u x) := by
  have hw (i : Fin 3) : HasWeakDerivPipe Lz i (fun x => realToComplex (u x))
      (fun x => realToComplex (weakDerivPipe Lz i u x)) :=
    real_to_complex_weak (real_weak hu i)
  have h1 : InH1Pipe Lz (fun x => realToComplex (u x)) :=
    ⟨realToComplexCLM.comp_memLp' hu.1, fun i => ⟨_, hw i⟩⟩
  exact ⟨h1, fun i => weak_unique hL (h1.weak i) (hw i)⟩

lemma real_to_complex_H2 (hL : 0 < Lz) {u : Space3 → Space3} (hu : InH2Pipe Lz u) :
    InH2Pipe Lz (fun x => realToComplex (u x)) ∧
    ∀ i j : Fin 3, ∀ᵐ x ∂pipeMeasure Lz,
      weakDerivPipe Lz i (weakDerivPipe Lz j (fun y => realToComplex (u y))) x =
      realToComplex (weakDerivPipe Lz i (weakDerivPipe Lz j u) x) := by
  obtain ⟨h1, hwd1⟩ := real_to_complex_H1 hL hu.1
  have h2_each (j : Fin 3) := real_to_complex_H1 hL (hu.2 j)
  have h2 : InH2Pipe Lz (fun x => realToComplex (u x)) :=
    ⟨h1, fun j => (h2_each j).1.congr ((hwd1 j).mono fun _ h => h.symm)⟩
  refine ⟨h2, fun i j => ?_⟩
  have hw_j := weak_congr (real_to_complex_weak (real_weak (hu.2 j) i))
    ((hwd1 j).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl)
  exact weak_unique hL ((h2.2 j).weak i) hw_j

lemma InH2Pipe.congr_ae (hL : 0 < Lz) {u v : Space3 → Space3C}
    (hu : InH2Pipe Lz u) (he : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) : InH2Pipe Lz v :=
  ⟨hu.1.congr he, fun i => (hu.2 i).congr
    (weak_unique hL (weak_congr (hu.1.weak i) he (ae_of_all _ fun _ => rfl))
      ((hu.1.congr he).weak i))⟩

lemma real_to_complex_H3 (hL : 0 < Lz) {u : Space3 → Space3} (hu : InH3Pipe Lz u) :
    InH3Pipe Lz (fun x => realToComplex (u x)) ∧
    ∀ i j k : Fin 3, ∀ᵐ x ∂pipeMeasure Lz,
      weakDerivPipe Lz i (weakDerivPipe Lz j (weakDerivPipe Lz k (fun y => realToComplex (u y)))) x =
      realToComplex (weakDerivPipe Lz i (weakDerivPipe Lz j (weakDerivPipe Lz k u)) x) := by
  obtain ⟨h1, hwd1⟩ := real_to_complex_H1 hL hu.1.1
  obtain ⟨h2, _⟩ := real_to_complex_H2 hL hu.1
  have h3_each (k : Fin 3) := real_to_complex_H2 hL (hu.2 k)
  have h3 : InH3Pipe Lz (fun x => realToComplex (u x)) :=
    ⟨h2, fun k => (h3_each k).1.congr_ae hL ((hwd1 k).mono fun _ h => h.symm)⟩
  refine ⟨h3, fun i j k => ?_⟩
  have hwk_j : ∀ᵐ x ∂pipeMeasure Lz,
      weakDerivPipe Lz j (weakDerivPipe Lz k (fun y => realToComplex (u y))) x =
      realToComplex (weakDerivPipe Lz j (weakDerivPipe Lz k u) x) :=
    (real_to_complex_H2 hL hu.1).2 j k
  have hw_ij := weak_congr (real_to_complex_weak (real_weak ((hu.2 k).2 j) i))
    (hwk_j.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl)
  exact weak_unique hL (((h3.2 k).2 j).weak i) hw_ij

lemma real_to_complex_H10Sigma (hL : 0 < Lz) {u₀ u_in : Space3 → Space3}
    (hu0 : InH10SigmaPipeR Lz u₀) (he : ∀ᵐ x ∂pipeMeasure Lz, u₀ x = u_in x) :
    InH10SigmaPipeC Lz (fun x => realToComplex (u_in x)) := by
  have heC : ∀ᵐ x ∂pipeMeasure Lz, realToComplex (u₀ x) = realToComplex (u_in x) :=
    he.mono fun _ h => by rw [h]
  obtain ⟨h1_u0, _⟩ := real_to_complex_H1 hL hu0.1.1
  have h1_in : InH1Pipe Lz (fun x => realToComplex (u_in x)) := h1_u0.congr heC
  refine ⟨⟨h1_in, fun ε hε => ?_⟩, ⟨h1_in.1, fun φ hφ => ?_⟩⟩
  · obtain ⟨φ, hφ, hcl⟩ := hu0.1.2 ε hε
    let φC : Space3 → Space3C := fun x => realToComplex (φ x)
    have hφC : IsSmoothPeriodicPipeTest Lz φC := by
      obtain ⟨⟨hc, hper⟩, r0, hr0, hvan⟩ := hφ
      exact ⟨⟨realToComplexCLM.contDiff.comp hc, fun x => congrArg realToComplex (hper x)⟩,
        r0, hr0, fun x hx => by simp [φC, hvan x hx, realToComplex, mkSpace3C]⟩
    refine ⟨φC, hφC, ?_⟩
    have hsub_ae : ∀ᵐ x ∂pipeMeasure Lz, realToComplex (u_in x) - φC x =
        realToComplex (u₀ x - φ x) := by
      filter_upwards [he] with x hx
      rw [← hx]; exact (realToComplexCLM.map_sub (u₀ x) (φ x)).symm
    have hsub_r : InH1Pipe Lz (fun x => u₀ x - φ x) :=
      ⟨hu0.1.1.1.sub (pipe_continuous_l2 hφ.1.1.continuous Lz), fun i =>
        ⟨_, real_weak_sub (real_weak hu0.1.1 i)
          ⟨pipe_continuous_l2 hφ.1.1.continuous Lz,
            pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz,
            fun χ hχ => by
              have h1 := (smooth_weak hL (u := fun x => realToComplex (φ x))
                ⟨realToComplexCLM.contDiff.comp hφ.1.1, fun x => congrArg realToComplex (hφ.1.2 x)⟩ i).2.2 χ hχ
              have hp (x : Space3) : partial3 i (fun y => realToComplex (φ y)) x =
                  realToComplex (partial3 i φ x) := by
                unfold partial3
                have hd := (realToComplexCLM.hasFDerivAt.comp x
                  ((hφ.1.1.differentiable (by simp)) x).hasFDerivAt).fderiv
                change (fderiv ℝ (realToComplexCLM ∘ φ) x) (basis3 i) = _
                rw [hd]; rfl
              simp_rw [hp] at h1
              have i1 : Integrable (fun x => partial3 i χ x • φ x) (pipeMeasure Lz) :=
                memLp_one_iff_integrable.mp
                  ((pipe_continuous_l2 (test_partial_continuous hχ.1.1 i) Lz).smul
                    (pipe_continuous_l2 hφ.1.1.continuous Lz))
              have i2 : Integrable (fun x => χ x • partial3 i φ x) (pipeMeasure Lz) :=
                memLp_one_iff_integrable.mp
                  ((pipe_continuous_l2 hχ.1.1.continuous Lz).smul
                    (pipe_continuous_l2 (test_partial_continuous hφ.1.1 i) Lz))
              have e1 : ∫ x in PipeFund Lz, partial3 i χ x • realToComplex (φ x) =
                  realToComplexCLM (∫ x in PipeFund Lz, partial3 i χ x • φ x) := by
                erw [← realToComplexCLM.integral_comp_comm i1]
                exact integral_congr_ae (ae_of_all _ fun x => (realToComplexCLM.map_smul _ _).symm)
              have e2 : ∫ x in PipeFund Lz, χ x • realToComplex (partial3 i φ x) =
                  realToComplexCLM (∫ x in PipeFund Lz, χ x • partial3 i φ x) := by
                erw [← realToComplexCLM.integral_comp_comm i2]
                exact integral_congr_ae (ae_of_all _ fun x => (realToComplexCLM.map_smul _ _).symm)
              rw [e1, e2, ← map_neg] at h1
              ext j
              have hj := congrArg (fun z : Space3C => (z j).re) h1
              fin_cases j <;> simpa [realToComplexCLM, realToComplex, mkSpace3C] using hj⟩⟩⟩
    obtain ⟨h1_sub, hwd_sub⟩ := real_to_complex_H1 hL hsub_r
    have hnorm : normH1Pipe Lz (fun x => realToComplex (u_in x) - φC x) =
        normH1Pipe Lz (fun x => u₀ x - φ x) := by
      rw [normH1_congr hsub_ae]
      unfold normH1Pipe normGradL2Pipe
      rw [real_to_complex_normL2 hsub_r.1]
      congr 4
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_congr (hwd_sub i), real_to_complex_normL2 (real_weak hsub_r i).2.1]
    rwa [hnorm]
  · let φr : Space3 → ℝ := fun x => (φ x).re
    let φi : Space3 → ℝ := fun x => (φ x).im
    have hφr : IsSmoothPeriodicPipe Lz φr :=
      ⟨Complex.reCLM.contDiff.comp hφ.1, fun x => congrArg Complex.re (hφ.2 x)⟩
    have hφi : IsSmoothPeriodicPipe Lz φi :=
      ⟨Complex.imCLM.contDiff.comp hφ.1, fun x => congrArg Complex.im (hφ.2 x)⟩
    have hpart (j : Fin 3) (x : Space3) :
        partial3 j φ x = ((partial3 j φr x : ℝ) : ℂ) + Complex.I * ((partial3 j φi x : ℝ) : ℂ) := by
      have hfd := (hφ.1.differentiable (by simp) x).hasFDerivAt
      have hr : partial3 j φr x = (partial3 j φ x).re := by
        unfold partial3
        change (fderiv ℝ (Complex.reCLM ∘ φ) x) (basis3 j) = _
        rw [(Complex.reCLM.hasFDerivAt.comp x hfd).fderiv]; rfl
      have hi : partial3 j φi x = (partial3 j φ x).im := by
        unfold partial3
        change (fderiv ℝ (Complex.imCLM ∘ φ) x) (basis3 j) = _
        rw [(Complex.imCLM.hasFDerivAt.comp x hfd).fderiv]; rfl
      rw [hr, hi]
      exact (Complex.re_add_im _).symm.trans (by ring)
    have hr_comp (v : Space3) (j : Fin 3) : realToComplex v j = (v j : ℂ) := by
      fin_cases j <;> rfl
    have hpt : ∀ᵐ x ∂pipeMeasure Lz,
        inner ℂ (realToComplex (u_in x)) (grad3C φ x) =
        (inner ℝ (u₀ x) (grad3R φr x) : ℂ) + Complex.I * (inner ℝ (u₀ x) (grad3R φi x) : ℂ) := by
      filter_upwards [he] with x hx
      rw [← hx, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hgC (j : Fin 3) : grad3C φ x j = partial3 j φ x := rfl
      have hgR (ψ : Space3 → ℝ) (j : Fin 3) : grad3R ψ x j = partial3 j ψ x := rfl
      simp only [hgC, hgR, hr_comp, hpart, RCLike.inner_apply, Complex.conj_ofReal]
      change _ = (((partial3 0 φr x * u₀ x 0 + partial3 1 φr x * u₀ x 1 + partial3 2 φr x * u₀ x 2 : ℝ) : ℂ)) +
        Complex.I * (((partial3 0 φi x * u₀ x 0 + partial3 1 φi x * u₀ x 1 + partial3 2 φi x * u₀ x 2 : ℝ) : ℂ))
      push_cast; ring
    have ir_real : Integrable (fun x => inner ℝ (u₀ x) (grad3R φr x)) (pipeMeasure Lz) := by
      have hc : Continuous (grad3R φr) := by
        have heq : grad3R φr = fun x => partial3 0 φr x • basis3 0 +
            partial3 1 φr x • basis3 1 + partial3 2 φr x • basis3 2 := by
          funext x; ext c; fin_cases c <;> simp [grad3R, basis3]
        rw [heq]
        exact (((test_partial_continuous hφr.1 0).smul continuous_const).add
          ((test_partial_continuous hφr.1 1).smul continuous_const)).add
          ((test_partial_continuous hφr.1 2).smul continuous_const)
      exact real_inner_integrable hu0.2.1 (pipe_continuous_l2 hc Lz)
    have ii_real : Integrable (fun x => inner ℝ (u₀ x) (grad3R φi x)) (pipeMeasure Lz) := by
      have hc : Continuous (grad3R φi) := by
        have heq : grad3R φi = fun x => partial3 0 φi x • basis3 0 +
            partial3 1 φi x • basis3 1 + partial3 2 φi x • basis3 2 := by
          funext x; ext c; fin_cases c <;> simp [grad3R, basis3]
        rw [heq]
        exact (((test_partial_continuous hφi.1 0).smul continuous_const).add
          ((test_partial_continuous hφi.1 1).smul continuous_const)).add
          ((test_partial_continuous hφi.1 2).smul continuous_const)
      exact real_inner_integrable hu0.2.1 (pipe_continuous_l2 hc Lz)
    have ir : Integrable (fun x => (inner ℝ (u₀ x) (grad3R φr x) : ℂ)) (pipeMeasure Lz) :=
      Complex.ofRealCLM.integrable_comp ir_real
    have ii : Integrable (fun x => Complex.I * (inner ℝ (u₀ x) (grad3R φi x) : ℂ)) (pipeMeasure Lz) :=
      (Complex.ofRealCLM.integrable_comp ii_real).const_mul Complex.I
    change ∫ x, inner ℂ (realToComplex (u_in x)) (grad3C φ x) ∂pipeMeasure Lz = 0
    rw [integral_congr_ae hpt, integral_add ir ii, integral_const_mul]
    have hr0 : (∫ x, (inner ℝ (u₀ x) (grad3R φr x) : ℂ) ∂pipeMeasure Lz) = 0 := by
      change (∫ x, Complex.ofRealCLM (inner ℝ (u₀ x) (grad3R φr x)) ∂pipeMeasure Lz) = 0
      rw [Complex.ofRealCLM.integral_comp_comm ir_real]
      erw [hu0.2.2 φr hφr]; exact map_zero _
    have hi0 : (∫ x, (inner ℝ (u₀ x) (grad3R φi x) : ℂ) ∂pipeMeasure Lz) = 0 := by
      change (∫ x, Complex.ofRealCLM (inner ℝ (u₀ x) (grad3R φi x)) ∂pipeMeasure Lz) = 0
      rw [Complex.ofRealCLM.integral_comp_comm ii_real]
      erw [hu0.2.2 φi hφi]; exact map_zero _
    rw [hr0, hi0, mul_zero, add_zero]

lemma lap_norms_le_H3 (hL : 0 < Lz) {u_in : Space3 → Space3} (hu3 : InH3Pipe Lz u_in) :
    let u_C : Space3 → Space3C := fun x => realToComplex (u_in x)
    normL2Pipe Lz (-weakLapPipe Lz u_C) ^ 2 ≤ 3 * normH3Pipe Lz u_in ^ 2 ∧
    normL2Pipe Lz (-weakLapPipe Lz (weakDerivPipe Lz 2 u_C)) ^ 2 ≤ 3 * normH3Pipe Lz u_in ^ 2 := by
  intro u_C
  obtain ⟨h2C, hwd2C⟩ := real_to_complex_H2 hL hu3.1
  obtain ⟨h3C, hwd3C⟩ := real_to_complex_H3 hL hu3
  have hsum3 (f : Fin 3 → Space3 → Space3C) (hf : ∀ j, MemLp (f j) 2 (pipeMeasure Lz)) :
      normL2Pipe Lz (fun x => ∑ j : Fin 3, f j x) ^ 2 ≤ 3 * ∑ j : Fin 3, normL2Pipe Lz (f j) ^ 2 := by
    have htri : normL2Pipe Lz (fun x => ∑ j : Fin 3, f j x) ≤ ∑ j : Fin 3, normL2Pipe Lz (f j) := by
      let S : PipeVelocity Lz := ∑ j : Fin 3, (hf j).toLp (f j)
      have hS_ae : ∀ᵐ x ∂pipeMeasure Lz, S x = ∑ j : Fin 3, f j x := by
        have h0 : ∀ᵐ x ∂pipeMeasure Lz, (∑ j : Fin 3, (hf j).toLp (f j)) x =
            ∑ j : Fin 3, ((hf j).toLp (f j)) x := by
          simp only [Fin.sum_univ_three]
          filter_upwards [Lp.coeFn_add ((hf 0).toLp (f 0) + (hf 1).toLp (f 1)) ((hf 2).toLp (f 2)),
            Lp.coeFn_add ((hf 0).toLp (f 0)) ((hf 1).toLp (f 1))] with x h1 h2
          rw [h1, Pi.add_apply, h2, Pi.add_apply]
        filter_upwards [h0, ae_all_iff.mpr fun j => (hf j).coeFn_toLp] with x h1 h2
        rw [h1]; exact Finset.sum_congr rfl fun j _ => h2 j
      rw [← pipe_norm_ae hS_ae]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [pipe_norm_ae (hf j).coeFn_toLp]
    have hsq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    calc normL2Pipe Lz (fun x => ∑ j : Fin 3, f j x) ^ 2
        ≤ (∑ j : Fin 3, normL2Pipe Lz (f j)) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg htri 2
      _ ≤ 3 * ∑ j : Fin 3, normL2Pipe Lz (f j) ^ 2 := by
          simp only [Fin.sum_univ_three]; exact hsq3 _ _ _
  have hneg (g : Space3 → Space3C) (hg : MemLp g 2 (pipeMeasure Lz)) :
      normL2Pipe Lz (-g) = normL2Pipe Lz g := by
    unfold normL2Pipe normLpPipe
    congr 1
    exact eLpNorm_congr_norm_ae hg.neg.aestronglyMeasurable hg.aestronglyMeasurable
      (ae_of_all _ fun x => norm_neg (g x))
  have hH3_sq : normH3Pipe Lz u_in ^ 2 = normH2Pipe Lz u_in ^ 2 + normD3L2Pipe Lz u_in ^ 2 := by
    unfold normH3Pipe; rw [Real.sq_sqrt (by positivity)]
  have hH2_sq : normH2Pipe Lz u_in ^ 2 = normH1Pipe Lz u_in ^ 2 + normHessL2Pipe Lz u_in ^ 2 := by
    unfold normH2Pipe; rw [Real.sq_sqrt (by positivity)]
  constructor
  · rw [hneg _ (lap_mem h2C)]
    have h1 := hsum3 (fun j => weakDerivPipe Lz j (weakDerivPipe Lz j u_C))
      (fun j => ((h2C.2 j).weak j).2.1)
    have h2 : ∑ j : Fin 3, normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz j u_C)) ^ 2 ≤
        normHessL2Pipe Lz u_in ^ 2 := by
      unfold normHessL2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_congr (hwd2C j j), real_to_complex_normL2 (real_weak (hu3.1.2 j) j).2.1]
      exact Finset.single_le_sum (f := fun k : Fin 3 =>
        normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz k u_in)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h3 : normHessL2Pipe Lz u_in ^ 2 ≤ normH3Pipe Lz u_in ^ 2 := by
      linarith only [hH3_sq, hH2_sq, sq_nonneg (normH1Pipe Lz u_in), sq_nonneg (normD3L2Pipe Lz u_in)]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num))
  · rw [hneg _ (lap_mem (h3C.2 2))]
    have h1 := hsum3 (fun j => weakDerivPipe Lz j (weakDerivPipe Lz j (weakDerivPipe Lz 2 u_C)))
      (fun j => (((h3C.2 2).2 j).weak j).2.1)
    have h2 : ∑ j : Fin 3,
        normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz j (weakDerivPipe Lz 2 u_C))) ^ 2 ≤
        normD3L2Pipe Lz u_in ^ 2 := by
      unfold normD3L2Pipe
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_congr (hwd3C j j 2), real_to_complex_normL2 (real_weak ((hu3.2 2).2 j) j).2.1]
      have hinner : normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz j (weakDerivPipe Lz 2 u_in))) ^ 2 ≤
          ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz j (weakDerivPipe Lz k u_in))) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin 3 =>
          normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz j (weakDerivPipe Lz k u_in))) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
      exact hinner.trans (Finset.single_le_sum (f := fun m : Fin 3 =>
        ∑ k : Fin 3, normL2Pipe Lz (weakDerivPipe Lz j (weakDerivPipe Lz m (weakDerivPipe Lz k u_in))) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have h3 : normD3L2Pipe Lz u_in ^ 2 ≤ normH3Pipe Lz u_in ^ 2 := by
      linarith only [hH3_sq, sq_nonneg (normH2Pipe Lz u_in)]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num))

end RealToComplexH3

section SpectralSemigroup

lemma lp2_norm_sq {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

lemma lp2_summable_sq {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i => ‖x i‖ ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

def mkLp2 {ι : Type*} (f : ι → ℂ) (hf : Summable (fun i => ‖f i‖ ^ 2)) :
    lp (fun _ : ι => ℂ) 2 :=
  ⟨f, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf)⟩

/-- Exponentially damped diagonal semigroup on `lp (fun _ : ι => ℂ) 2`. -/
def semigroupLp {ι : Type*} (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (w : lp (fun _ : ι => ℂ) 2) (t : ℝ) : lp (fun _ : ι => ℂ) 2 :=
  mkLp2 (fun i => (Real.exp (-α i * max t 0) : ℂ) * w i) <|
    (lp2_summable_sq w).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have hexp : Real.exp (-α i * max t 0) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα i)) (le_max_right _ _))
      have hexp2 : Real.exp (-α i * max t 0) ^ 2 ≤ 1 := by
        nlinarith [Real.exp_pos (-α i * max t 0), hexp]
      exact mul_le_of_le_one_left (sq_nonneg _) hexp2

lemma semigroupLp_apply {ι : Type*} (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (w : lp (fun _ : ι => ℂ) 2) (t : ℝ) (i : ι) :
    semigroupLp α hα w t i = (Real.exp (-α i * max t 0) : ℂ) * w i := rfl

lemma semigroupLp_zero {ι : Type*} (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (w : lp (fun _ : ι => ℂ) 2) : semigroupLp α hα w 0 = w := by
  ext i; simp [semigroupLp_apply]

lemma semigroupLp_norm_le {ι : Type*} (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (w : lp (fun _ : ι => ℂ) 2) {c t : ℝ} (hc : ∀ i, c ≤ α i) (ht : 0 ≤ t) :
    ‖semigroupLp α hα w t‖ ≤ Real.exp (-c * t) * ‖w‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rw [lp2_norm_sq, mul_pow, lp2_norm_sq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) (lp2_summable_sq _) ((lp2_summable_sq w).mul_left _)
  rw [semigroupLp_apply, max_eq_left ht, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have he : Real.exp (-α i * t) ≤ Real.exp (-c * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hc i)) ht)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (sq_nonneg _)

lemma semigroupLp_continuousOn {ι : Type*} (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (w : lp (fun _ : ι => ℂ) 2) : ContinuousOn (semigroupLp α hα w) (Ici 0) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hsum : Tendsto (fun s : Finset ι => ∑ i ∈ s, ‖w i‖ ^ 2) atTop (𝓝 (∑' i, ‖w i‖ ^ 2)) :=
    (lp2_summable_sq w).hasSum
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨S, hS⟩ := hsum (ε ^ 2 / 16) (by positivity)
  have htail : ∑' i : ↑(S : Set ι)ᶜ, ‖w i.1‖ ^ 2 ≤ ε ^ 2 / 16 := by
    have hsplit := (lp2_summable_sq w).sum_add_tsum_compl (s := S)
    have hdiff := hS S le_rfl
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith only [hsplit, hdiff.1]
  have hfin_cont : ContinuousAt
      (fun t : ℝ => ∑ i ∈ S, ‖((Real.exp (-α i * t) : ℂ) - (Real.exp (-α i * t₀) : ℂ)) * w i‖ ^ 2) t₀ := by
    fun_prop
  obtain ⟨δ, hδ, hfin_lt⟩ := Metric.continuousAt_iff.mp hfin_cont (ε ^ 2 / 4) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  rw [dist_eq_norm]
  have hfin_bd := hfin_lt hdist
  simp only [sub_self, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, Real.dist_eq, sub_zero] at hfin_bd
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hfin_bd
  have hsq : ‖semigroupLp α hα w t - semigroupLp α hα w t₀‖ ^ 2 < ε ^ 2 := by
    rw [lp2_norm_sq]
    have hsplit : (∑' i, ‖(semigroupLp α hα w t - semigroupLp α hα w t₀) i‖ ^ 2) =
        (∑ i ∈ S, ‖(semigroupLp α hα w t - semigroupLp α hα w t₀) i‖ ^ 2) +
        ∑' i : ↑(S : Set ι)ᶜ, ‖(semigroupLp α hα w t - semigroupLp α hα w t₀) i.1‖ ^ 2 := by
      have hs := lp2_summable_sq (semigroupLp α hα w t - semigroupLp α hα w t₀)
      exact (hs.sum_add_tsum_compl (s := S)).symm
    rw [hsplit]
    have hpart1 : (∑ i ∈ S, ‖(semigroupLp α hα w t - semigroupLp α hα w t₀) i‖ ^ 2) < ε ^ 2 / 4 := by
      refine (le_of_eq ?_).trans_lt hfin_bd
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖semigroupLp α hα w t i - semigroupLp α hα w t₀ i‖ ^ 2 = _
      rw [semigroupLp_apply, semigroupLp_apply, max_eq_left ht, max_eq_left ht₀, sub_mul]
    have hpart2 : (∑' i : ↑(S : Set ι)ᶜ,
        ‖(semigroupLp α hα w t - semigroupLp α hα w t₀) i.1‖ ^ 2) ≤ 4 * (ε ^ 2 / 16) := by
      have hterm (i : ↑(S : Set ι)ᶜ) :
          ‖(semigroupLp α hα w t - semigroupLp α hα w t₀) i.1‖ ^ 2 ≤ 4 * ‖w i.1‖ ^ 2 := by
        change ‖semigroupLp α hα w t i.1 - semigroupLp α hα w t₀ i.1‖ ^ 2 ≤ _
        rw [semigroupLp_apply, semigroupLp_apply, max_eq_left ht, max_eq_left ht₀, ← sub_mul,
          norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have h1 : Real.exp (-α i.1 * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα i.1)) ht)
        have h2 : Real.exp (-α i.1 * t₀) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα i.1)) ht₀)
        have habs : |Real.exp (-α i.1 * t) - Real.exp (-α i.1 * t₀)| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [Real.exp_pos (-α i.1 * t), Real.exp_pos (-α i.1 * t₀)]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)) (sq_nonneg _)
      have hs1 : Summable (fun i : ↑(S : Set ι)ᶜ =>
          ‖(semigroupLp α hα w t - semigroupLp α hα w t₀) i.1‖ ^ 2) :=
        (lp2_summable_sq _).subtype _
      have hs2 : Summable (fun i : ↑(S : Set ι)ᶜ => ‖w i.1‖ ^ 2) :=
        (lp2_summable_sq w).subtype _
      calc ∑' i : ↑(S : Set ι)ᶜ, ‖(semigroupLp α hα w t - semigroupLp α hα w t₀) i.1‖ ^ 2
          ≤ ∑' i : ↑(S : Set ι)ᶜ, 4 * ‖w i.1‖ ^ 2 := hs1.tsum_le_tsum hterm (hs2.mul_left 4)
        _ = 4 * ∑' i : ↑(S : Set ι)ᶜ, ‖w i.1‖ ^ 2 := tsum_mul_left
        _ ≤ 4 * (ε ^ 2 / 16) := mul_le_mul_of_nonneg_left htail (by norm_num)
    linarith only [hpart1, hpart2, sq_pos_of_pos hε]
  nlinarith [hsq, norm_nonneg (semigroupLp α hα w t - semigroupLp α hα w t₀), hε]

private lemma exp_slope_bound {α t h : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hh : h ≠ 0) (hh2 : |h| ≤ t / 2) :
    |h⁻¹ * (Real.exp (-α * (t + h)) - Real.exp (-α * t)) + α * Real.exp (-α * t)| ≤
      (2 / t) * α * |h| := by
  have hseg : ∀ r ∈ uIcc t (t + h), t / 2 ≤ r := by
    intro r hr
    have h1 : t / 2 ≤ t + h := by linarith [(abs_le.mp hh2).1]
    have h2 : t / 2 ≤ t := by linarith
    rcases le_total t (t + h) with hle | hle
    · rw [uIcc_of_le hle] at hr; linarith [hr.1]
    · rw [uIcc_of_ge hle] at hr; linarith [hr.1]
  have hgp_bd : ∀ s ∈ uIcc t (t + h), |α ^ 2 * Real.exp (-α * s)| ≤ (2 / t) * α := by
    intro s hs
    have hs2 := hseg s hs
    rw [abs_of_nonneg (by positivity)]
    have hu : 0 ≤ α * (t / 2) := by positivity
    have hexp_u : α * (t / 2) * Real.exp (-(α * (t / 2))) ≤ 1 := by
      have hle : α * (t / 2) ≤ Real.exp (α * (t / 2)) := by linarith [Real.add_one_le_exp (α * (t / 2))]
      calc α * (t / 2) * Real.exp (-(α * (t / 2)))
          ≤ Real.exp (α * (t / 2)) * Real.exp (-(α * (t / 2))) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmono : Real.exp (-α * s) ≤ Real.exp (-(α * (t / 2))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc α ^ 2 * Real.exp (-α * s)
        ≤ α ^ 2 * Real.exp (-(α * (t / 2))) := mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      _ = (2 / t) * α * (α * (t / 2) * Real.exp (-(α * (t / 2)))) := by field_simp
      _ ≤ (2 / t) * α * 1 := mul_le_mul_of_nonneg_left hexp_u (by positivity)
      _ = (2 / t) * α := mul_one _
  have hdiff_gp : ∀ r ∈ uIcc t (t + h),
      |-α * Real.exp (-α * r) - (-α * Real.exp (-α * t))| ≤ (2 / t) * α * |h| := by
    intro r hr
    have hftc : (∫ s in t..r, α ^ 2 * Real.exp (-α * s)) =
        -α * Real.exp (-α * r) - (-α * Real.exp (-α * t)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => -α * Real.exp (-α * s)) (fun s _ => ?_)
        ((by fun_prop : Continuous fun s : ℝ => α ^ 2 * Real.exp (-α * s)).intervalIntegrable _ _)
      have hd : HasDerivAt (fun s => Real.exp (-α * s)) (Real.exp (-α * s) * (-α)) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-α)).exp
      exact (hd.const_mul (-α)).congr_deriv (by ring)
    rw [← hftc, ← Real.norm_eq_abs]
    have hsub : uIoc t r ⊆ uIcc t (t + h) :=
      uIoc_subset_uIcc.trans (uIcc_subset_uIcc left_mem_uIcc hr)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := r) (C := (2 / t) * α)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hgp_bd s (hsub hs))
    have hrt : |r - t| ≤ |h| := by
      rcases le_total t (t + h) with hle | hle
      · rw [uIcc_of_le hle] at hr
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (by linarith)]; linarith [hr.2]
      · rw [uIcc_of_ge hle] at hr
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (by linarith)]; linarith [hr.1]
    exact hb.trans (mul_le_mul_of_nonneg_left hrt (by positivity))
  have hftc2 : (∫ r in t..(t + h), (-α * Real.exp (-α * r) - (-α * Real.exp (-α * t)))) =
      (Real.exp (-α * (t + h)) - Real.exp (-α * t)) - h * (-α * Real.exp (-α * t)) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => Real.exp (-α * r) - r * (-α * Real.exp (-α * t)))
      (f' := fun r => -α * Real.exp (-α * r) - (-α * Real.exp (-α * t)))
      (a := t) (b := t + h) (fun r _ => by
        have hd1 : HasDerivAt (fun r => Real.exp (-α * r)) (Real.exp (-α * r) * (-α)) r := by
          simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (-α)).exp
        have hd2 : HasDerivAt (fun r => r * (-α * Real.exp (-α * t))) (-α * Real.exp (-α * t)) r := by
          simpa only [one_mul] using (hasDerivAt_id' r).mul_const (-α * Real.exp (-α * t))
        exact (hd1.sub hd2).congr_deriv (by ring))
      ((by fun_prop : Continuous fun r : ℝ => -α * Real.exp (-α * r) - (-α * Real.exp (-α * t))).intervalIntegrable _ _)
    exact h1.trans (by ring)
  have hrem : |(Real.exp (-α * (t + h)) - Real.exp (-α * t)) + h * (α * Real.exp (-α * t))| ≤
      (2 / t) * α * |h| * |h| := by
    have heq : (Real.exp (-α * (t + h)) - Real.exp (-α * t)) + h * (α * Real.exp (-α * t)) =
        (Real.exp (-α * (t + h)) - Real.exp (-α * t)) - h * (-α * Real.exp (-α * t)) := by ring
    rw [heq, ← hftc2, ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
      (C := (2 / t) * α * |h|) (fun r hr => by rw [Real.norm_eq_abs]; exact hdiff_gp r (uIoc_subset_uIcc hr))
    simpa only [add_sub_cancel_left] using hb
  have hfac : h⁻¹ * (Real.exp (-α * (t + h)) - Real.exp (-α * t)) + α * Real.exp (-α * t) =
      h⁻¹ * ((Real.exp (-α * (t + h)) - Real.exp (-α * t)) + h * (α * Real.exp (-α * t))) := by
    field_simp [hh]
  rw [hfac, abs_mul, abs_inv]
  calc |h|⁻¹ * |(Real.exp (-α * (t + h)) - Real.exp (-α * t)) + h * (α * Real.exp (-α * t))|
      ≤ |h|⁻¹ * ((2 / t) * α * |h| * |h|) := mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr (abs_nonneg _))
    _ = (2 / t) * α * |h| := by field_simp [abs_ne_zero.mpr hh]

lemma semigroupLp_hasDerivAt {ι : Type*} (α : ι → ℝ) (hα : ∀ i, 0 < α i)
    (w w' : lp (fun _ : ι => ℂ) 2) (hw' : ∀ i, w' i = (α i : ℂ) * w i)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (semigroupLp α (fun i => (hα i).le) w)
      (-semigroupLp α (fun i => (hα i).le) w' t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set M := (2 / t) * (‖w'‖ + 1)
  have hM : 0 < M := by positivity
  refine ⟨min (t / 2) (ε / M), lt_min (half_pos ht) (div_pos hε hM), fun h hh hdist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist
  have hh2 : |h| ≤ t / 2 := (lt_of_lt_of_le hdist (min_le_left _ _)).le
  have hth_nn : 0 ≤ t + h := by linarith [(abs_le.mp hh2).1]
  rw [dist_eq_norm, sub_neg_eq_add]
  have hsq : ‖h⁻¹ • (semigroupLp α (fun i => (hα i).le) w (t + h) -
      semigroupLp α (fun i => (hα i).le) w t) +
      semigroupLp α (fun i => (hα i).le) w' t‖ ^ 2 ≤ ((2 / t) * |h| * ‖w'‖) ^ 2 := by
    rw [lp2_norm_sq, mul_pow, lp2_norm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) (lp2_summable_sq _) ((lp2_summable_sq w').mul_left _)
    have hcoeff : (h⁻¹ • (semigroupLp α (fun i => (hα i).le) w (t + h) -
        semigroupLp α (fun i => (hα i).le) w t) +
        semigroupLp α (fun i => (hα i).le) w' t) i =
        ((h⁻¹ * (Real.exp (-α i * (t + h)) - Real.exp (-α i * t)) +
          α i * Real.exp (-α i * t) : ℝ) : ℂ) * w i := by
      change (h⁻¹ : ℝ) • (semigroupLp α (fun i => (hα i).le) w (t + h) i -
          semigroupLp α (fun i => (hα i).le) w t i) +
          semigroupLp α (fun i => (hα i).le) w' t i = _
      rw [semigroupLp_apply, semigroupLp_apply, semigroupLp_apply,
        max_eq_left hth_nn, max_eq_left ht.le, hw' i, Complex.real_smul]
      push_cast; ring
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hb := exp_slope_bound (hα i) ht hh hh2
    have hwi : ‖w' i‖ = α i * ‖w i‖ := by
      rw [hw' i, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα i).le]
    have hbd : |h⁻¹ * (Real.exp (-α i * (t + h)) - Real.exp (-α i * t)) +
        α i * Real.exp (-α i * t)| * ‖w i‖ ≤ (2 / t) * |h| * ‖w' i‖ := by
      calc _ ≤ ((2 / t) * α i * |h|) * ‖w i‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        _ = (2 / t) * |h| * (α i * ‖w i‖) := by ring
        _ = (2 / t) * |h| * ‖w' i‖ := by rw [hwi]
    calc |h⁻¹ * (Real.exp (-α i * (t + h)) - Real.exp (-α i * t)) +
            α i * Real.exp (-α i * t)| ^ 2 * ‖w i‖ ^ 2
        = (|h⁻¹ * (Real.exp (-α i * (t + h)) - Real.exp (-α i * t)) +
            α i * Real.exp (-α i * t)| * ‖w i‖) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ ((2 / t) * |h| * ‖w' i‖) ^ 2 := pow_le_pow_left₀ (by positivity) hbd 2
      _ = ((2 / t) * |h|) ^ 2 * ‖w' i‖ ^ 2 := mul_pow _ _ _
  have hle : ‖h⁻¹ • (semigroupLp α (fun i => (hα i).le) w (t + h) -
      semigroupLp α (fun i => (hα i).le) w t) +
      semigroupLp α (fun i => (hα i).le) w' t‖ ≤ (2 / t) * |h| * ‖w'‖ :=
    le_of_sq_le_sq hsq (by positivity)
  have hlt : |h| < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
  calc _ ≤ (2 / t) * |h| * ‖w'‖ := hle
    _ ≤ M * |h| := by dsimp only [M]; nlinarith [abs_nonneg h, div_pos two_pos ht]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

end SpectralSemigroup

section MultJetCLM

variable {Lz : ℝ}

/-- Continuous linear map taking `X : stateSpace Lz` to the H² jet of
`pipeMultiplier a b c (D.S X)`. -/
def multJetStokes (hL : 0 < Lz) (D : StokesInverseData Lz) (a b c : ℂ) :
    stateSpace Lz →L[ℂ] H2Data Lz := by
  let f (X : stateSpace Lz) : H2Data Lz := h2JetOf Lz (mult_h2 hL (D.hS_H2 X).1.1 (a := a) (b := b) (c := c))
  have hf_ae (X : stateSpace Lz) (k : JetIndex) :
      ∀ᵐ x ∂pipeMeasure Lz, f X k x = weakJet Lz (pipeMultiplier a b c (D.S X).val) k x :=
    h2JetOf_ae Lz _ k
  have hf_norm (X : stateSpace Lz) :
      ‖f X‖ = normH2Pipe Lz (pipeMultiplier a b c (D.S X).val) :=
    h2JetOf_norm hL _
  have hpm_mix (X Y : stateSpace Lz) (α β : ℂ) :
      ∀ᵐ x ∂pipeMeasure Lz,
        pipeMultiplier a b c (D.S (α • X + β • Y)).val x =
        α • pipeMultiplier a b c (D.S X).val x + β • pipeMultiplier a b c (D.S Y).val x := by
    have hS : D.S (α • X + β • Y) = α • D.S X + β • D.S Y := by rw [map_add, map_smul, map_smul]
    filter_upwards [Lp.coeFn_add (α • (D.S X).val) (β • (D.S Y).val),
      Lp.coeFn_smul α (D.S X).val, Lp.coeFn_smul β (D.S Y).val] with x e1 e2 e3
    have hval : (D.S (α • X + β • Y)).val x = α • (D.S X).val x + β • (D.S Y).val x := by
      rw [hS]; change (α • (D.S X).val + β • (D.S Y).val) x = _
      rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply]
    unfold pipeMultiplier WfieldC
    rw [hval]
    ext j; fin_cases j <;> simp [mkSpace3C] <;> ring
  have hf_mix (X Y : stateSpace Lz) (α β : ℂ) : f (α • X + β • Y) = α • f X + β • f Y := by
    have hX := mult_h2 hL (D.hS_H2 X).1.1 (a := a) (b := b) (c := c)
    have hY := mult_h2 hL (D.hS_H2 Y).1.1 (a := a) (b := b) (c := c)
    have hZ := mult_h2 hL (D.hS_H2 (α • X + β • Y)).1.1 (a := a) (b := b) (c := c)
    have hcomb_h2 : InH2Pipe Lz (α • pipeMultiplier a b c (D.S X).val + β • pipeMultiplier a b c (D.S Y).val) :=
      ⟨hX.1.mix hY.1 α β, fun j => ((hX.2 j).mix (hY.2 j) α β).congr
        ((weak_mix hL hX.1 hY.1 α β j).mono fun _ h => h.symm)⟩
    have e0 : ∀ᵐ x ∂pipeMeasure Lz, (f (α • X + β • Y)) none x = (α • f X + β • f Y) none x := by
      filter_upwards [hf_ae (α • X + β • Y) none, hpm_mix X Y α β,
        Lp.coeFn_add (α • f X none) (β • f Y none), Lp.coeFn_smul α (f X none),
        Lp.coeFn_smul β (f Y none), hf_ae X none, hf_ae Y none] with x h1 h2 h3 h4 h5 h6 h7
      change (f (α • X + β • Y)) none x = (α • f X none + β • f Y none) x
      rw [h1, weakJet, h2, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7]; rfl
    have e1 (j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
        (f (α • X + β • Y)) (some (j, none)) x = (α • f X + β • f Y) (some (j, none)) x := by
      have hw1 := weak_unique hL (hZ.1.weak j)
        (weak_congr (hcomb_h2.1.weak j) ((hpm_mix X Y α β).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
      have hw2 := weak_mix hL hX.1 hY.1 α β j
      filter_upwards [hf_ae (α • X + β • Y) (some (j, none)), hw1, hw2,
        Lp.coeFn_add (α • f X (some (j, none))) (β • f Y (some (j, none))),
        Lp.coeFn_smul α (f X (some (j, none))), Lp.coeFn_smul β (f Y (some (j, none))),
        hf_ae X (some (j, none)), hf_ae Y (some (j, none))] with x h1 h2 h3 h4 h5 h6 h7 h8
      change (f (α • X + β • Y)) (some (j, none)) x =
        (α • f X (some (j, none)) + β • f Y (some (j, none))) x
      rw [h1, weakJet, h2, h3, h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h7, h8]; rfl
    have e2 (i j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
        (f (α • X + β • Y)) (some (i, some j)) x = (α • f X + β • f Y) (some (i, some j)) x := by
      have hwdj : ∀ᵐ x ∂pipeMeasure Lz,
          weakDerivPipe Lz j (pipeMultiplier a b c (D.S (α • X + β • Y)).val) x =
          α • weakDerivPipe Lz j (pipeMultiplier a b c (D.S X).val) x +
            β • weakDerivPipe Lz j (pipeMultiplier a b c (D.S Y).val) x := by
        filter_upwards [weak_unique hL (hZ.1.weak j)
          (weak_congr (hcomb_h2.1.weak j) ((hpm_mix X Y α β).mono fun _ h => h.symm)
            (ae_of_all _ fun _ => rfl)), weak_mix hL hX.1 hY.1 α β j] with x h1 h2
        exact h1.trans h2
      have hw1 := weak_unique hL ((hZ.2 j).weak i)
        (weak_congr (((hX.2 j).mix (hY.2 j) α β).weak i) (hwdj.mono fun _ h => h.symm)
          (ae_of_all _ fun _ => rfl))
      have hw2 := weak_mix hL (hX.2 j) (hY.2 j) α β i
      filter_upwards [hf_ae (α • X + β • Y) (some (i, some j)), hw1, hw2,
        Lp.coeFn_add (α • f X (some (i, some j))) (β • f Y (some (i, some j))),
        Lp.coeFn_smul α (f X (some (i, some j))), Lp.coeFn_smul β (f Y (some (i, some j))),
        hf_ae X (some (i, some j)), hf_ae Y (some (i, some j))] with x h1 h2 h3 h4 h5 h6 h7 h8
      change (f (α • X + β • Y)) (some (i, some j)) x =
        (α • f X (some (i, some j)) + β • f Y (some (i, some j))) x
      rw [h1, weakJet, h2, h3, h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h7, h8]; rfl
    ext k : 1; apply Lp.ext
    rcases k with _ | ⟨i, _ | j⟩
    · exact e0
    · exact e1 i
    · exact e2 i j
  have hf_bd (X : stateSpace Lz) :
      ‖f X‖ ≤ (40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * D.K_st) * ‖X‖ := by
    rw [hf_norm X]
    calc normH2Pipe Lz (pipeMultiplier a b c (D.S X).val)
        ≤ 40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * normH2Pipe Lz (D.S X).val :=
          (mult_bounds (a := a) (b := b) (c := c) hL (D.hS_H2 X).1.1).2
      _ ≤ 40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * (D.K_st * ‖X‖) :=
          mul_le_mul_of_nonneg_left (D.hS_H2 X).2 (by positivity)
      _ = (40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * D.K_st) * ‖X‖ := by ring
  exact LinearMap.mkContinuous
    { toFun := f
      map_add' := fun X Y => by simpa using hf_mix X Y 1 1
      map_smul' := fun α X => by simpa using hf_mix X X α 0 }
    (40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * D.K_st) hf_bd

lemma multJetStokes_ae (hL : 0 < Lz) (D : StokesInverseData Lz) (a b c : ℂ)
    (X : stateSpace Lz) (k : JetIndex) :
    ∀ᵐ x ∂pipeMeasure Lz,
      multJetStokes hL D a b c X k x = weakJet Lz (pipeMultiplier a b c (D.S X).val) k x :=
  h2JetOf_ae Lz (mult_h2 hL (D.hS_H2 X).1.1 (a := a) (b := b) (c := c)) k

lemma multJetStokes_norm_le (hL : 0 < Lz) (D : StokesInverseData Lz) (a b c : ℂ)
    (X : stateSpace Lz) :
    ‖multJetStokes hL D a b c X‖ ≤ 40 * (‖a‖ + ‖b‖ + 2 * ‖c‖) * ‖D.jetStokes X‖ := by
  rw [show ‖multJetStokes hL D a b c X‖ = normH2Pipe Lz (pipeMultiplier a b c (D.S X).val) from
    h2JetOf_norm hL (mult_h2 hL (D.hS_H2 X).1.1 (a := a) (b := b) (c := c)), D.hjet_norm X]
  exact (mult_bounds (a := a) (b := b) (c := c) hL (D.hS_H2 X).1.1).2

lemma multJetStokes_jetData (hL : 0 < Lz) (D : StokesInverseData Lz) (a b c : ℂ)
    (X : stateSpace Lz) : JetData Lz (multJetStokes hL D a b c X) :=
  h2JetOf_jetData hL (mult_h2 hL (D.hS_H2 X).1.1 (a := a) (b := b) (c := c))

private lemma clm_comp_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {v : E} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun s => L (f s)) (L v) t :=
  L.hasFDerivAt.comp_hasDerivAt t hf

end MultJetCLM

section TimeHelpers

lemma memLp_pos_exp {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf_cont : ContinuousOn f (Ici 0)) {C c : ℝ} (hc : 0 < c) (_hC : 0 ≤ C)
    (hbd : ∀ t ≥ 0, ‖f t‖ ≤ C * Real.exp (-c * t)) :
    MemLp (fun t => if 0 < t then f t else 0) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun t => if 0 < t then f t else 0) volume := by
    have h1 : AEStronglyMeasurable ((Ioi (0 : ℝ)).indicator f) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
        ((hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    exact h1.congr (ae_of_all _ fun t => by simp [Set.indicator])
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have h0 : IntegrableOn (fun t => ‖if 0 < t then f t else 0‖ ^ 2) (Iic 0) :=
    (integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
      (fun t ht => by simp [not_lt.mpr ht]) measurableSet_Iic
  have h1 : IntegrableOn (fun t => ‖if 0 < t then f t else 0‖ ^ 2) (Ioi 0) := by
    have hdom : IntegrableOn (fun t => C ^ 2 * Real.exp (-(2 * c) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -(2 * c)) (by linarith) 0).const_mul (C ^ 2)
    refine hdom.mono' ((hmeas.norm.pow 2).mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), ite_eq_left (show 0 < t from ht)]
    calc ‖f t‖ ^ 2 ≤ (C * Real.exp (-c * t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd t ht.le) 2
      _ = C ^ 2 * Real.exp (-(2 * c) * t) := by rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  have hunion : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := by
    ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Ioi, true_iff]; exact le_or_gt t 0
  rw [← integrableOn_univ, hunion]
  exact h0.union h1

lemma build_damped_graph {ι : Type} [Countable ι] {ν μ K a : ℝ}
    (hν : 0 < ν) (hμ1 : μ ≤ 1 / 2) (_hK : 0 ≤ K) (hKa : 0 ≤ K * a)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {w : ι → ℝ} (hw_sum : Summable (fun i => w i ^ 2))
    (hw_bd : ∑' i, w i ^ 2 ≤ (K * a) ^ 2)
    {S : ℝ → ℝ}
    (hS_ae : ∀ᵐ t : ℝ, (t ≤ 0 → S t = 0) ∧
      (0 < t → S t ≤ K * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * d i) * t) * w i) ^ 2))) :
    DampedGraph ν μ K a S := by
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat ι
  let d_nat : ℕ → ℝ := fun n => if h : ∃ i : ι, e i = n then d h.choose else 1
  let b_nat : ℕ → ℝ := fun n => if h : ∃ i : ι, e i = n then w h.choose else 0
  let A₀ : ℝ := Real.sqrt (∑' i, w i ^ 2)
  let A : ℝ → ℝ := fun t => Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * d i) * t) * w i) ^ 2)
  have hd_nat : ∀ n, 0 < d_nat n := fun n => by
    dsimp only [d_nat]; split_ifs with h
    · exact hd h.choose
    · exact one_pos
  have he_d (i : ι) : d_nat (e i) = d i := by
    dsimp only [d_nat]
    have hex : ∃ j : ι, e j = e i := ⟨i, rfl⟩
    rw [dite_eq_left hex, he_inj hex.choose_spec]
  have he_b (i : ι) : b_nat (e i) = w i := by
    dsimp only [b_nat]
    have hex : ∃ j : ι, e j = e i := ⟨i, rfl⟩
    rw [dite_eq_left hex, he_inj hex.choose_spec]
  have hb_zero {n : ℕ} (hn : n ∉ Set.range e) : b_nat n = 0 := by
    dsimp only [b_nat]; rw [dite_eq_right]; exact fun ⟨i, hi⟩ => hn ⟨i, hi⟩
  have hA₀_sq : A₀ ^ 2 = ∑' i, w i ^ 2 :=
    Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  have hb_hasSum : HasSum (fun n => b_nat n ^ 2) (A₀ ^ 2) := by
    rw [hA₀_sq]
    have hcomp : HasSum (fun i : ι => b_nat (e i) ^ 2) (∑' i, w i ^ 2) := by
      simpa only [he_b] using hw_sum.hasSum
    exact (Function.Injective.hasSum_iff he_inj (fun n hn => by rw [hb_zero hn]; norm_num)).mp hcomp
  have hA₀_le : A₀ ≤ K * a :=
    (Real.sqrt_le_sqrt hw_bd).trans_eq (Real.sqrt_sq hKa)
  refine ⟨d_nat, b_nat, A, A₀, hd_nat, hb_hasSum, Real.sqrt_nonneg _, hA₀_le, ?_⟩
  filter_upwards [hS_ae] with t ht
  refine ⟨ht.1, fun ht0 => ⟨ht.2 ht0, ?_⟩⟩
  have hexp_sum : Summable (fun i : ι => (Real.exp ((μ - 1 - ν * d i) * t) * w i) ^ 2) := by
    refine hw_sum.of_nonneg_of_le (fun _ => sq_nonneg _) fun i => ?_
    rw [mul_pow]
    have h1 : Real.exp ((μ - 1 - ν * d i) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith [hd i, hν, hμ1]) ht0.le)
    have h2 : Real.exp ((μ - 1 - ν * d i) * t) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos ((μ - 1 - ν * d i) * t), h1]
    exact mul_le_of_le_one_left (sq_nonneg _) h2
  have hAt_sq : A t ^ 2 = ∑' i, (Real.exp ((μ - 1 - ν * d i) * t) * w i) ^ 2 :=
    Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  rw [hAt_sq]
  have hcomp : HasSum (fun i : ι => (Real.exp ((μ - 1 - ν * d_nat (e i)) * t) * b_nat (e i)) ^ 2)
      (∑' i, (Real.exp ((μ - 1 - ν * d i) * t) * w i) ^ 2) := by
    simpa only [he_d, he_b] using hexp_sum.hasSum
  exact (Function.Injective.hasSum_iff he_inj (fun n hn => by
    rw [hb_zero hn, mul_zero]; norm_num)).mp hcomp

/-- Componentwise `-realToComplex` lifting `PipeJet Lz` to `H2Data Lz`. -/
def negComplexJetCLM (Lz : ℝ) : PipeJet Lz →L[ℝ] H2Data Lz := by
  let negC : Lp Space3 2 (pipeMeasure Lz) →L[ℝ] PipeVelocity Lz :=
    (-realToComplexCLM).compLpL 2 (pipeMeasure Lz)
  let f : PipeJet Lz →ₗ[ℝ] H2Data Lz :=
    { toFun := fun X => WithLp.toLp 2 fun k => negC (X k)
      map_add' := fun X Y => by ext k : 1; exact map_add negC (X k) (Y k)
      map_smul' := fun r X => by ext k : 1; exact map_smul negC r (X k) }
  have hnegC_norm (u : Lp Space3 2 (pipeMeasure Lz)) : ‖negC u‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(-realToComplexCLM).coeFn_compLp u] with x hx
    change ‖((-realToComplexCLM).compLp u) x‖ ≤ ‖u x‖
    rw [hx, neg_apply, norm_neg, realToComplexCLM_norm]
  exact f.mkContinuous 1 fun X => by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hnegC_norm (X k)) 2

lemma negComplexJetCLM_ae (Lz : ℝ) (X : PipeJet Lz) (k : JetIndex) :
    ∀ᵐ x ∂pipeMeasure Lz, negComplexJetCLM Lz X k x = -realToComplex (X k x) := by
  filter_upwards [(-realToComplexCLM).coeFn_compLp (X k)] with x hx
  exact hx

end TimeHelpers

section HeatResponseProof

variable {Lz : ℝ}

/-- Explicit constant `K` depending only on `Lz` and `LinearInputs Lz hL`. -/
def heatK (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  let K_st := (build_stokes_inverse HL).choose.K_st
  let κ_L := 1 + 2 * (Lz / (2 * Real.pi)) ^ 2
  max 80 (max (2 * Real.pi * Lz)⁻¹ (max (Real.sqrt 3) (K_st * κ_L)))

/-- Explicit transfer constant `C` for `HeatResponse`, dominating `HL.C_pde`, `32 * K ^ 6`,
    `8 * Lz`, `32 * (max 1 (2 * π * Lz)) ^ 2`, `sobolevLinfConst Lz`, and `stokesConst Lz hL HL`. -/
def heatConst (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) : ℝ :=
  max (max (max (max (max HL.C_pde (32 * heatK Lz hL HL ^ 6)) (8 * Lz)) (32 * (max 1 (2 * Real.pi * Lz)) ^ 2))
    (sobolevLinfConst Lz)) (stokesConst Lz hL HL)

lemma heatConst_ge_Cpde (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    HL.C_pde ≤ heatConst Lz hL HL :=
  ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)

lemma heatConst_ge_one (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    1 ≤ heatConst Lz hL HL := HL.hC_pde.trans (heatConst_ge_Cpde Lz hL HL)

lemma heatConst_ge_eight_Lz (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    8 * Lz ≤ heatConst Lz hL HL := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)

lemma heatConst_ge_kinetic (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    32 * (max 1 (2 * Real.pi * Lz)) ^ 2 ≤ heatConst Lz hL HL := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

lemma heatConst_ge_sobolev (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    sobolevLinfConst Lz ≤ heatConst Lz hL HL := (le_max_right _ _).trans (le_max_left _ _)

lemma heatConst_ge_stokes (Lz : ℝ) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    stokesConst Lz hL HL ≤ heatConst Lz hL HL := le_max_right _ _

set_option maxHeartbeats 400000 in
private lemma build_stokes_heat_orbit {ν μ Tmax : ℝ} {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hu3 : InH3Pipe Lz u₀) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hTmax : 0 < Tmax) :
    ∃ (V₀ : ℝ → PipeVelocity Lz) (U Z B : TimeL2 (H2Data Lz)),
      HeatOrbit Lz ν μ u V₀ U Z B ∧
      DampedGraph ν μ (heatK Lz hL HL) (normH3Pipe Lz u₀) (fun t => ‖U t‖) ∧
      DampedGraph ν μ (heatK Lz hL HL) (normH3Pipe Lz u₀) (fun t => ‖Z t‖) ∧
      ‖B‖ ≤ heatK Lz hL HL * (‖U‖ + ‖Z‖) := by
  -- 1. Extract Stokes inverse `D` and countable simultaneous eigenbasis `B`
  let D : StokesInverseData Lz := (build_stokes_inverse HL).choose
  obtain ⟨B⟩ := build_stokes_joint_basis (hL := hL) D
  have : Countable B.ι := B.hCount
  let κ_L : ℝ := 1 + 2 * (Lz / (2 * Real.pi)) ^ 2
  let K : ℝ := heatK Lz hL HL
  have hK_80 : 80 ≤ K := le_max_left _ _
  have hK_1 : 1 ≤ K := by linarith only [hK_80]
  have hK_sqrt3 : Real.sqrt 3 ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK_st_κ : D.K_st * κ_L ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hκ_pos : 0 < κ_L := by dsimp only [κ_L]; positivity
  -- 2. Lift initial data `u₀` to `u_C ∈ InH3Pipe ∩ InH10SigmaPipeC` and `v₀ : stateSpace Lz`
  let u_C : Space3 → Space3C := fun x => realToComplex (u₀ x)
  have hu3C : InH3Pipe Lz u_C := (real_to_complex_H3 hL hu3).1
  have hu0_H10 : InH10SigmaPipeR Lz (u 0) := hs.2.1 0 le_rfl hTmax
  have hu10C : InH10SigmaPipeC Lz u_C := real_to_complex_H10Sigma hL hu0_H10 hs.2.2.1
  have hv0_mem : MemLp (fun x => realToComplex (nonZeroAxialR Lz (u 0) x)) 2 (pipeMeasure Lz) :=
    realToComplexCLM.comp_memLp' (nonZeroAxialR_memLp hL hu0_H10.1.1.1)
  have hv0_inH : InHPipeC Lz (fun x => realToComplex (nonZeroAxialR Lz (u 0) x)) := by
    have hsol0 : IsSolenoidalPipeC Lz (fun x => realToComplex (nonZeroAxialR Lz (u 0) x)) := by
      simpa only [one_smul] using fluctuation_solenoidal hL hu0_H10.2 1
    exact ⟨hsol0, axialMeanC_nonZeroAxialR hL hu0_H10.1.1.1⟩
  let v₀ : stateSpace Lz :=
    ⟨hv0_mem.toLp _, (state_iff hL hv0_mem.coeFn_toLp).mpr hv0_inH⟩
  have hv0_ae_u0 : ∀ᵐ x ∂pipeMeasure Lz, v₀.val x = realToComplex (nonZeroAxialR Lz (u 0) x) :=
    hv0_mem.coeFn_toLp
  have hv0_ae_uC : ∀ᵐ x ∂pipeMeasure Lz, v₀.val x = nonZeroAxialC Lz u_C x := by
    have hu0_eq : ∀ᵐ x ∂pipeMeasure Lz,
        realToComplex (nonZeroAxialR Lz (u 0) x) = nonZeroAxialC Lz u_C x := by
      have hslice_u0 := pipe_slice_ae_real hu0_H10.1.1.1
      have hdiff_z : ∀ᵐ x ∂pipeMeasure Lz,
          axialMeanR Lz (u 0) x = axialMeanR Lz u₀ x := by
        -- `u 0 =ᵃᵉ u₀` implies their `z`-integrals agree for a.e. horizontal slice
        have hzero : ∀ᵐ x ∂pipeMeasure Lz,
            axialMeanR Lz (fun y => u 0 y - u₀ y) x = 0 := by
          have hsub_ae : ∀ᵐ y ∂pipeMeasure Lz, u 0 y - u₀ y = 0 :=
            hs.2.2.1.mono fun y hy => sub_eq_zero.mpr hy
          have hnorm0 : normL2Pipe Lz (fun y => u 0 y - u₀ y) = 0 := by
            rw [norm_congr hsub_ae]; unfold normL2Pipe normLpPipe; simp
          have hsub_mem : MemLp (fun y => u 0 y - u₀ y) 2 (pipeMeasure Lz) :=
            hu0_H10.1.1.1.sub hu3.1.1.1
          have hnz := nonZeroAxialR_normL2_le hL hsub_mem
          have hmean_mem : MemLp (axialMeanR Lz (fun y => u 0 y - u₀ y)) 2 (pipeMeasure Lz) := by
            have heq : axialMeanR Lz (fun y => u 0 y - u₀ y) =
                fun y => (u 0 y - u₀ y) - nonZeroAxialR Lz (fun z => u 0 z - u₀ z) y := by
              funext y; simp [nonZeroAxialR]
            rw [heq]; exact hsub_mem.sub (nonZeroAxialR_memLp hL hsub_mem)
          have hmn0 : normL2Pipe Lz (axialMeanR Lz (fun y => u 0 y - u₀ y)) = 0 := by
            have h1 : normL2Pipe Lz (nonZeroAxialR Lz (fun y => u 0 y - u₀ y)) = 0 :=
              le_antisymm (hnz.trans_eq hnorm0) ENNReal.toReal_nonneg
            have htri : normL2Pipe Lz (axialMeanR Lz (fun y => u 0 y - u₀ y)) ≤
                normL2Pipe Lz (fun y => u 0 y - u₀ y) +
                normL2Pipe Lz (nonZeroAxialR Lz (fun y => u 0 y - u₀ y)) := by
              have hlp := norm_sub_le (hsub_mem.toLp _) ((nonZeroAxialR_memLp hL hsub_mem).toLp _)
              have hsub2 : ∀ᵐ y ∂pipeMeasure Lz,
                  (hsub_mem.toLp _ - (nonZeroAxialR_memLp hL hsub_mem).toLp _) y =
                  axialMeanR Lz (fun z => u 0 z - u₀ z) y := by
                filter_upwards [Lp.coeFn_sub (hsub_mem.toLp _)
                  ((nonZeroAxialR_memLp hL hsub_mem).toLp _), hsub_mem.coeFn_toLp,
                  (nonZeroAxialR_memLp hL hsub_mem).coeFn_toLp] with y e1 e2 e3
                rw [e1, Pi.sub_apply, e2, e3]; simp [nonZeroAxialR]
              rw [← pipe_norm_ae hsub2, ← pipe_norm_ae hsub_mem.coeFn_toLp,
                ← pipe_norm_ae (nonZeroAxialR_memLp hL hsub_mem).coeFn_toLp]
              exact hlp
            exact le_antisymm (by linarith only [htri, hnorm0, h1]) ENNReal.toReal_nonneg
          have hzero_lp : hmean_mem.toLp _ = 0 := by
            apply norm_eq_zero.mp
            rw [pipe_norm_ae hmean_mem.coeFn_toLp]; exact hmn0
          filter_upwards [hmean_mem.coeFn_toLp, Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x hx hz
          rw [← hx, hzero_lp, hz]; rfl
        filter_upwards [hzero, pipe_slice_ae_real hu0_H10.1.1.1, pipe_slice_ae_real hu3.1.1.1]
          with x hz hi1 hi2
        have hsub : axialMeanR Lz (fun y => u 0 y - u₀ y) x =
            axialMeanR Lz (u 0) x - axialMeanR Lz u₀ x := by
          unfold axialMeanR; rw [integral_sub hi1 hi2, smul_sub]
        exact sub_eq_zero.mp (hsub.symm.trans hz)
      filter_upwards [hs.2.2.1, hdiff_z, pipe_slice_ae_real hu3.1.1.1] with x hx hm hi
      unfold nonZeroAxialR nonZeroAxialC u_C
      rw [hx, hm]
      unfold axialMeanC axialMeanR
      change realToComplex (u₀ x - Lz⁻¹ • ∫ z in Ioo 0 Lz, u₀ (mkSpace3 (x 0) (x 1) z)) =
        realToComplex (u₀ x) - Lz⁻¹ • ∫ z in Ioo 0 Lz, realToComplex (u₀ (mkSpace3 (x 0) (x 1) z))
      rw [← realToComplexCLM_apply, map_sub, map_smul, ← realToComplexCLM.integral_comp_comm hi]
      rfl
    filter_upwards [hv0_ae_u0, hu0_eq] with x h1 h2 using h1.trans h2
  -- 3. Eigenbasis coefficients and Bessel bounds from `stokes_basis_lap_coeffs`
  let c : B.ι → ℂ := fun i => B.b.repr v₀ i
  have hc_eq (i : B.ι) : c i = inner ℂ (B.b i) v₀ := B.b.repr_apply_apply v₀ i
  let lapU : PipeVelocity Lz := (lap_mem hu3C.1).neg.toLp (-weakLapPipe Lz u_C)
  let lapZ : PipeVelocity Lz := (lap_mem (hu3C.2 2)).neg.toLp (-weakLapPipe Lz (weakDerivPipe Lz 2 u_C))
  have hlap_coeff (i : B.ι) := stokes_basis_lap_coeffs (hL := hL) B hu3C hu10C v₀ hv0_ae_uC i
  have hBessel (G : PipeVelocity Lz) :
      Summable (fun i : B.ι => ‖inner ℂ (B.b i).val G‖ ^ 2) ∧
      (∑' i : B.ι, ‖inner ℂ (B.b i).val G‖ ^ 2) ≤ ‖G‖ ^ 2 := by
    have horth : Orthonormal ℂ (fun i : B.ι => (B.b i).val) := B.b.orthonormal
    have hfin (s : Finset B.ι) : (∑ i ∈ s, ‖inner ℂ (B.b i).val G‖ ^ 2) ≤ ‖G‖ ^ 2 := by
      have h1 := horth.sum_inner_products_le (s := s) G
      simpa only [RCLike.norm_sq_eq_def] using h1
    exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hfin,
      Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hfin⟩
  have hlapU_norm : ‖lapU‖ ^ 2 ≤ 3 * normH3Pipe Lz u₀ ^ 2 := by
    rw [pipe_norm_ae (lap_mem hu3C.1).neg.coeFn_toLp]
    exact (lap_norms_le_H3 hL hu3).1
  have hlapZ_norm : ‖lapZ‖ ^ 2 ≤ 3 * normH3Pipe Lz u₀ ^ 2 := by
    rw [pipe_norm_ae (lap_mem (hu3C.2 2)).neg.coeFn_toLp]
    exact (lap_norms_le_H3 hL hu3).2
  have hU_bessel : Summable (fun i : B.ι => (B.d i * ‖c i‖) ^ 2) ∧
      (∑' i : B.ι, (B.d i * ‖c i‖) ^ 2) ≤ 3 * normH3Pipe Lz u₀ ^ 2 := by
    have heq : (fun i : B.ι => (B.d i * ‖c i‖) ^ 2) = fun i => ‖inner ℂ (B.b i).val lapU‖ ^ 2 := by
      funext i
      rw [← (hlap_coeff i).1, ← hc_eq i, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (B.hd_pos i).le]
    rw [heq]
    exact ⟨(hBessel lapU).1, (hBessel lapU).2.trans hlapU_norm⟩
  have hZ_bessel : Summable (fun i : B.ι => (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) ^ 2) ∧
      (∑' i : B.ι, (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) ^ 2) ≤ 3 * normH3Pipe Lz u₀ ^ 2 := by
    have heq : (fun i : B.ι => (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) ^ 2) =
        fun i => ‖inner ℂ (B.b i).val lapZ‖ ^ 2 := by
      funext i
      rw [← (hlap_coeff i).2, ← hc_eq i, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (B.hd_pos i).le]
    rw [heq]
    exact ⟨(hBessel lapZ).1, (hBessel lapZ).2.trans hlapZ_norm⟩
  -- 4. Build initial `lp 2` vectors for `V_st`, `f_st`, `g_st`, `D_st`
  have h2d_le (i : B.ι) : 2 + B.d i ≤ κ_L * B.d i := by
    have hd_lo := B.hd_lower i
    have hd_pos := B.hd_pos i
    have hdiv : 2 / B.d i ≤ 2 * (Lz / (2 * Real.pi)) ^ 2 := by
      rw [div_le_iff₀ hd_pos]
      have h1 : (2 * Real.pi / Lz) ^ 2 * (Lz / (2 * Real.pi)) ^ 2 = 1 := by
        field_simp [hL.ne', Real.pi_ne_zero]
      nlinarith [hd_lo, h1]
    have h2 : 2 ≤ 2 * (Lz / (2 * Real.pi)) ^ 2 * B.d i := (div_le_iff₀ hd_pos).mp hdiv
    dsimp only [κ_L]; linarith
  let w_V : lp (fun _ : B.ι => ℂ) 2 := B.b.repr v₀
  let w_f : lp (fun _ : B.ι => ℂ) 2 :=
    mkLp2 (fun i => ((2 + B.d i : ℝ) : ℂ) * c i) <|
      (hU_bessel.1.mul_left (κ_L ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
        have h2d_nn : 0 ≤ 2 + B.d i := by linarith [B.hd_pos i]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2d_nn, mul_pow]
        have h1 : (2 + B.d i) * ‖c i‖ ≤ κ_L * (B.d i * ‖c i‖) := by
          nlinarith [h2d_le i, norm_nonneg (c i)]
        calc (2 + B.d i) ^ 2 * ‖c i‖ ^ 2 = ((2 + B.d i) * ‖c i‖) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (κ_L * (B.d i * ‖c i‖)) ^ 2 := pow_le_pow_left₀ (mul_nonneg h2d_nn (norm_nonneg _)) h1 2
          _ = κ_L ^ 2 * (B.d i * ‖c i‖) ^ 2 := mul_pow _ _ _
  let w_g : lp (fun _ : B.ι => ℂ) 2 :=
    mkLp2 (fun i => ((2 + B.d i : ℝ) : ℂ) * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) * c i) <|
      (hZ_bessel.1.mul_left (κ_L ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
        have hdi := B.hd_pos i
        have h2d_nn : 0 ≤ 2 + B.d i := by linarith
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg h2d_nn, Real.norm_eq_abs]
        have h1 : (2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖ ≤
            κ_L * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) := by
          calc (2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖
              ≤ (κ_L * B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖ := by gcongr; exact h2d_le i
            _ = κ_L * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) := by ring
        exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg h2d_nn (abs_nonneg _)) (norm_nonneg _)) h1 2).trans_eq
          (mul_pow _ _ _)
  let α : B.ι → ℝ := fun i => 1 - μ + ν * B.d i
  have hα_half (i : B.ι) : (1 / 2 : ℝ) ≤ α i := by
    dsimp only [α]; linarith [mul_pos hν (B.hd_pos i), hμ1]
  have hα_pos (i : B.ι) : 0 < α i := lt_of_lt_of_le (by norm_num) (hα_half i)
  let w_D : lp (fun _ : B.ι => ℂ) 2 :=
    mkLp2 (fun i => (α i : ℂ) * c i) <|
      ((lp2_summable_sq w_f).mul_left ((max 1 ν) ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
        have hαi := hα_pos i
        have hα_le : α i ≤ max 1 ν * (2 + B.d i) := by
          dsimp only [α]
          have h1 : 1 - μ ≤ max 1 ν * 2 := by nlinarith [le_max_left (1 : ℝ) ν, hμ]
          have h2 : ν * B.d i ≤ max 1 ν * B.d i :=
            mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ν) (B.hd_pos i).le
          linarith
        have hwf_norm : ‖w_f i‖ = (2 + B.d i) * ‖c i‖ := by
          change ‖((2 + B.d i : ℝ) : ℂ) * c i‖ = _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [B.hd_pos i])]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hαi.le, hwf_norm]
        have h1 : α i * ‖c i‖ ≤ max 1 ν * ((2 + B.d i) * ‖c i‖) := by
          nlinarith [hα_le, norm_nonneg (c i)]
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (mul_pow _ _ _)
  -- 5. Define spectral curves in `stateSpace Lz`
  let V_st : ℝ → stateSpace Lz := fun t => B.b.repr.symm (semigroupLp α (fun i => (hα_pos i).le) w_V t)
  let f_st : ℝ → stateSpace Lz := fun t => B.b.repr.symm (semigroupLp α (fun i => (hα_pos i).le) w_f t)
  let g_st : ℝ → stateSpace Lz := fun t => B.b.repr.symm (semigroupLp α (fun i => (hα_pos i).le) w_g t)
  let D_st : ℝ → stateSpace Lz := fun t => B.b.repr.symm (-semigroupLp α (fun i => (hα_pos i).le) w_D t)
  let V₀ : ℝ → PipeVelocity Lz := fun t => (V_st t).val
  -- Helper: action of `D.S` in basis `B.b`
  have hS_repr (X : stateSpace Lz) (i : B.ι) :
      B.b.repr (D.S X) i = (((2 + B.d i : ℝ) : ℂ)⁻¹) * B.b.repr X i := by
    rw [B.b.repr_apply_apply, B.b.repr_apply_apply]
    have hsym := D.hS_symm (B.b i) X
    change inner ℂ (D.S (B.b i)) X = inner ℂ (B.b i) (D.S X) at hsym
    rw [← hsym, B.hS_eig i]
    change inner ℂ ((((2 + B.d i : ℝ) : ℂ)⁻¹) • (B.b i).val) X.val = _
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal]; rfl
  have hS_fst (t : ℝ) : D.S (f_st t) = V_st t := by
    apply B.b.repr.injective; ext i
    rw [hS_repr, B.b.repr.apply_symm_apply, B.b.repr.apply_symm_apply,
      semigroupLp_apply, semigroupLp_apply]
    change (((2 + B.d i : ℝ) : ℂ)⁻¹) * ((Real.exp (-α i * max t 0) : ℂ) * (((2 + B.d i : ℝ) : ℂ) * c i)) =
      (Real.exp (-α i * max t 0) : ℂ) * c i
    have hne : ((2 + B.d i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [B.hd_pos i])
    field_simp [hne]
  have hD_rel (t : ℝ) :
      D_st t = ((μ - 1 + 2 * ν : ℝ) : ℂ) • V_st t - (ν : ℂ) • f_st t := by
    apply B.b.repr.injective; ext i
    rw [map_sub, map_smul, map_smul, B.b.repr.apply_symm_apply, B.b.repr.apply_symm_apply,
      B.b.repr.apply_symm_apply]
    change -(semigroupLp α (fun i => (hα_pos i).le) w_D t i) =
      ((μ - 1 + 2 * ν : ℝ) : ℂ) * semigroupLp α (fun i => (hα_pos i).le) w_V t i -
      (ν : ℂ) * semigroupLp α (fun i => (hα_pos i).le) w_f t i
    rw [semigroupLp_apply, semigroupLp_apply, semigroupLp_apply]
    change -((Real.exp (-α i * max t 0) : ℂ) * ((α i : ℂ) * c i)) =
      ((μ - 1 + 2 * ν : ℝ) : ℂ) * ((Real.exp (-α i * max t 0) : ℂ) * c i) -
      (ν : ℂ) * ((Real.exp (-α i * max t 0) : ℂ) * (((2 + B.d i : ℝ) : ℂ) * c i))
    dsimp only [α]; push_cast; ring
  -- Axial weak derivative of `V_st t` is `D.S (g_st t)`!
  have hdz_V (t : ℝ) : HasWeakDerivPipe Lz 2 (V_st t).val (D.S (g_st t)).val := by
    refine ⟨Lp.memLp _, Lp.memLp _, fun φ hφ => ?_⟩
    -- Define continuous linear functionals `L, R : stateSpace Lz →L[ℂ] Space3C`
    let Lfun (ψ : Space3 → ℝ) (hψ : Continuous ψ) : stateSpace Lz →L[ℂ] Space3C := by
      have hψm : MemLp ψ 2 (pipeMeasure Lz) := pipe_continuous_l2 hψ Lz
      let f : stateSpace Lz →ₗ[ℂ] Space3C :=
        { toFun := fun X => ∫ x in PipeFund Lz, ψ x • X.val x
          map_add' := fun X Y => by
            have iX : Integrable (fun x => ψ x • X.val x) (pipeMeasure Lz) :=
              memLp_one_iff_integrable.mp (hψm.smul (Lp.memLp X.val))
            have iY : Integrable (fun x => ψ x • Y.val x) (pipeMeasure Lz) :=
              memLp_one_iff_integrable.mp (hψm.smul (Lp.memLp Y.val))
            erw [← integral_add iX iY]
            exact integral_congr_ae ((Lp.coeFn_add X.val Y.val).mono fun x hx => by
              change ψ x • (X.val + Y.val) x = _; rw [hx, Pi.add_apply, smul_add])
          map_smul' := fun a X => by
            dsimp only [RingHom.id_apply]
            have h1 : (∫ x in PipeFund Lz, ψ x • (a • X).val x) =
                ∫ x in PipeFund Lz, a • (ψ x • X.val x) :=
              integral_congr_ae ((Lp.coeFn_smul a X.val).mono fun x hx => by
                change ψ x • (a • X.val) x = _; rw [hx, Pi.smul_apply, smul_comm])
            rw [h1, integral_smul] }
      refine f.mkContinuous (normL2Pipe Lz ψ) fun X => ?_
      change ‖∫ x, ψ x • X.val x ∂pipeMeasure Lz‖ ≤ normL2Pipe Lz ψ * ‖X‖
      have hi : Integrable (fun x => ‖ψ x‖ * ‖X.val x‖) (pipeMeasure Lz) :=
        hψm.norm.integrable_mul (Lp.memLp X.val).norm
      have h1 : ‖∫ x, ψ x • X.val x ∂pipeMeasure Lz‖ ≤
          ∫ x, ‖ψ x‖ * ‖X.val x‖ ∂pipeMeasure Lz :=
        (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun x => norm_smul (ψ x) (X.val x)))
      have hcs : ∫ x, ‖ψ x‖ * ‖X.val x‖ ∂pipeMeasure Lz ≤
          normL2Pipe Lz ψ * ‖X‖ := by
        have h2 := real_inner_le_norm (hψm.norm.toLp (fun x => ‖ψ x‖))
          ((Lp.memLp X.val).norm.toLp (fun x => ‖X.val x‖))
        rw [L2.inner_def] at h2
        have heq : (∫ x, inner ℝ ((hψm.norm.toLp (fun y => ‖ψ y‖)) x)
            (((Lp.memLp X.val).norm.toLp (fun y => ‖X.val y‖)) x) ∂pipeMeasure Lz) =
            ∫ x, ‖ψ x‖ * ‖X.val x‖ ∂pipeMeasure Lz := by
          apply integral_congr_ae
          filter_upwards [hψm.norm.coeFn_toLp, (Lp.memLp X.val).norm.coeFn_toLp] with x e1 e2
          rw [e1, e2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
        rw [heq, pipe_norm_ae hψm.norm.coeFn_toLp, pipe_norm_ae (Lp.memLp X.val).norm.coeFn_toLp] at h2
        have hn1 : normL2Pipe Lz (fun x => ‖ψ x‖) = normL2Pipe Lz ψ := by
          unfold normL2Pipe normLpPipe; congr 1
          exact eLpNorm_congr_norm_ae hψm.norm.aestronglyMeasurable hψm.aestronglyMeasurable
            (ae_of_all _ fun x => norm_norm _)
        have hn2 : normL2Pipe Lz (fun x => ‖X.val x‖) = ‖X‖ := by
          have hXnorm : ‖X‖ = normL2Pipe Lz X.val := pipe_norm_ae (ae_of_all _ fun _ => rfl)
          rw [hXnorm]
          unfold normL2Pipe normLpPipe; congr 1
          exact eLpNorm_congr_norm_ae (Lp.memLp X.val).norm.aestronglyMeasurable
            (Lp.memLp X.val).aestronglyMeasurable (ae_of_all _ fun x => norm_norm _)
        rwa [hn1, hn2] at h2
      exact h1.trans hcs
    let L := Lfun (partial3 2 φ) (test_partial_continuous hφ.1.1 2)
    let R := -Lfun φ hφ.1.1.continuous
    have hL_sum : HasSum (fun i => B.b.repr (V_st t) i • L (B.b i)) (L (V_st t)) := by
      simpa only [Function.comp_def, map_smul, ContinuousLinearMap.coe_coe] using
        (B.b.hasSum_repr (V_st t)).map L.toLinearMap L.continuous
    have hR_sum : HasSum (fun i => B.b.repr (D.S (g_st t)) i • R (B.b i)) (R (D.S (g_st t))) := by
      simpa only [Function.comp_def, map_smul, ContinuousLinearMap.coe_coe] using
        (B.b.hasSum_repr (D.S (g_st t))).map R.toLinearMap R.continuous
    have hterm (i : B.ι) :
        B.b.repr (V_st t) i • L (B.b i) = B.b.repr (D.S (g_st t)) i • R (B.b i) := by
      have hdz_i := (B.h_dz i).2.2 φ hφ
      have hLi : L (B.b i) = (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) • R (B.b i) := by
        change ∫ x in PipeFund Lz, partial3 2 φ x • (B.b i).val x =
          (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) • -(∫ x in PipeFund Lz, φ x • (B.b i).val x)
        rw [hdz_i, smul_neg]
        congr 1
        have h1 : (fun x => φ x • ((Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) • (B.b i).val x)) =
            fun x => (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) • (φ x • (B.b i).val x) := by
          funext x; rw [smul_comm]
        rw [h1, integral_smul]
      have hcoeff : B.b.repr (D.S (g_st t)) i =
          B.b.repr (V_st t) i * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) := by
        rw [hS_repr, B.b.repr.apply_symm_apply, B.b.repr.apply_symm_apply,
          semigroupLp_apply, semigroupLp_apply]
        change (((2 + B.d i : ℝ) : ℂ)⁻¹) * ((Real.exp (-α i * max t 0) : ℂ) *
            (((2 + B.d i : ℝ) : ℂ) * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) * c i)) =
          ((Real.exp (-α i * max t 0) : ℂ) * c i) * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ))
        have hne : ((2 + B.d i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [B.hd_pos i])
        field_simp [hne]
      rw [hLi, hcoeff, smul_smul]
    simp_rw [hterm] at hL_sum
    exact hL_sum.unique hR_sum
  -- 6. Build `U, Z, B : TimeL2 (H2Data Lz)`
  let U_raw : ℝ → H2Data Lz := fun t => if 0 < t then D.jetStokes (f_st t) else 0
  let Z_raw : ℝ → H2Data Lz := fun t => if 0 < t then D.jetStokes (g_st t) else 0
  let M_trans : stateSpace Lz →L[ℂ] H2Data Lz := multJetStokes hL D 0 1 0
  let M_lift : stateSpace Lz →L[ℂ] H2Data Lz := multJetStokes hL D 0 0 1
  let B_raw : ℝ → H2Data Lz := fun t => if 0 < t then M_trans (g_st t) + M_lift (f_st t) else 0
  have hf_cont : ContinuousOn f_st (Ici 0) :=
    B.b.repr.symm.continuous.comp_continuousOn (semigroupLp_continuousOn α (fun i => (hα_pos i).le) w_f)
  have hg_cont : ContinuousOn g_st (Ici 0) :=
    B.b.repr.symm.continuous.comp_continuousOn (semigroupLp_continuousOn α (fun i => (hα_pos i).le) w_g)
  have hV_cont : ContinuousOn V₀ (Ici 0) :=
    continuous_subtype_val.comp_continuousOn
      (B.b.repr.symm.continuous.comp_continuousOn (semigroupLp_continuousOn α (fun i => (hα_pos i).le) w_V))
  have hU_mem : MemLp U_raw 2 volume :=
    memLp_pos_exp (D.jetStokes.continuous.comp_continuousOn hf_cont) (c := 1 / 2) (by norm_num)
      (mul_nonneg D.hK_st (norm_nonneg w_f)) fun t ht => by
        calc ‖D.jetStokes (f_st t)‖ = normH2Pipe Lz (D.S (f_st t)).val := D.hjet_norm _
          _ ≤ D.K_st * ‖f_st t‖ := (D.hS_H2 _).2
          _ = D.K_st * ‖semigroupLp α (fun i => (hα_pos i).le) w_f t‖ := by rw [B.b.repr.symm.norm_map]
          _ ≤ D.K_st * (Real.exp (-(1 / 2) * t) * ‖w_f‖) :=
              mul_le_mul_of_nonneg_left (semigroupLp_norm_le α _ w_f hα_half ht) D.hK_st
          _ = D.K_st * ‖w_f‖ * Real.exp (-(1 / 2) * t) := by ring
  have hZ_mem : MemLp Z_raw 2 volume :=
    memLp_pos_exp (D.jetStokes.continuous.comp_continuousOn hg_cont) (c := 1 / 2) (by norm_num)
      (mul_nonneg D.hK_st (norm_nonneg w_g)) fun t ht => by
        calc ‖D.jetStokes (g_st t)‖ = normH2Pipe Lz (D.S (g_st t)).val := D.hjet_norm _
          _ ≤ D.K_st * ‖g_st t‖ := (D.hS_H2 _).2
          _ = D.K_st * ‖semigroupLp α (fun i => (hα_pos i).le) w_g t‖ := by rw [B.b.repr.symm.norm_map]
          _ ≤ D.K_st * (Real.exp (-(1 / 2) * t) * ‖w_g‖) :=
              mul_le_mul_of_nonneg_left (semigroupLp_norm_le α _ w_g hα_half ht) D.hK_st
          _ = D.K_st * ‖w_g‖ * Real.exp (-(1 / 2) * t) := by ring
  have hB_pt (t : ℝ) : ‖B_raw t‖ ≤ 80 * (‖U_raw t‖ + ‖Z_raw t‖) := by
    by_cases ht : 0 < t
    · simp only [B_raw, U_raw, Z_raw, ite_eq_left ht]
      have h1 : ‖M_trans (g_st t)‖ ≤ 40 * ‖D.jetStokes (g_st t)‖ := by
        simpa using multJetStokes_norm_le hL D 0 1 0 (g_st t)
      have h2 : ‖M_lift (f_st t)‖ ≤ 80 * ‖D.jetStokes (f_st t)‖ := by
        calc ‖M_lift (f_st t)‖
            ≤ 40 * (‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + 2 * ‖(1 : ℂ)‖) * ‖D.jetStokes (f_st t)‖ :=
              multJetStokes_norm_le hL D 0 0 1 (f_st t)
          _ = 80 * ‖D.jetStokes (f_st t)‖ := by norm_num
      linarith only [norm_add_le (M_trans (g_st t)) (M_lift (f_st t)), h1, h2,
        norm_nonneg (D.jetStokes (g_st t)), norm_nonneg (D.jetStokes (f_st t))]
    · simp [B_raw, U_raw, Z_raw, ht]
  have hB_mem : MemLp B_raw 2 volume := by
    have hcont : ContinuousOn (fun t => M_trans (g_st t) + M_lift (f_st t)) (Ici 0) :=
      (M_trans.continuous.comp_continuousOn hg_cont).add (M_lift.continuous.comp_continuousOn hf_cont)
    have hKst_nn := D.hK_st
    refine memLp_pos_exp hcont (c := 1 / 2) (by norm_num)
      (by positivity : 0 ≤ 80 * (D.K_st * ‖w_f‖ + D.K_st * ‖w_g‖)) fun t ht => ?_
    have h1 : ‖M_trans (g_st t) + M_lift (f_st t)‖ ≤
        80 * (‖D.jetStokes (f_st t)‖ + ‖D.jetStokes (g_st t)‖) := by
      have hm1 : ‖M_trans (g_st t)‖ ≤ 40 * ‖D.jetStokes (g_st t)‖ := by
        simpa using multJetStokes_norm_le hL D 0 1 0 (g_st t)
      have hm2 : ‖M_lift (f_st t)‖ ≤ 80 * ‖D.jetStokes (f_st t)‖ := by
        calc ‖M_lift (f_st t)‖
            ≤ 40 * (‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + 2 * ‖(1 : ℂ)‖) * ‖D.jetStokes (f_st t)‖ :=
              multJetStokes_norm_le hL D 0 0 1 (f_st t)
          _ = 80 * ‖D.jetStokes (f_st t)‖ := by norm_num
      linarith only [norm_add_le (M_trans (g_st t)) (M_lift (f_st t)), hm1, hm2,
        norm_nonneg (D.jetStokes (g_st t))]
    have hf_b : ‖D.jetStokes (f_st t)‖ ≤ D.K_st * ‖w_f‖ * Real.exp (-(1 / 2) * t) := by
      rw [D.hjet_norm]
      calc normH2Pipe Lz (D.S (f_st t)).val ≤ D.K_st * ‖f_st t‖ := (D.hS_H2 _).2
        _ = D.K_st * ‖semigroupLp α (fun i => (hα_pos i).le) w_f t‖ := by rw [B.b.repr.symm.norm_map]
        _ ≤ D.K_st * (Real.exp (-(1 / 2) * t) * ‖w_f‖) :=
            mul_le_mul_of_nonneg_left (semigroupLp_norm_le α _ w_f hα_half ht) D.hK_st
        _ = _ := by ring
    have hg_b : ‖D.jetStokes (g_st t)‖ ≤ D.K_st * ‖w_g‖ * Real.exp (-(1 / 2) * t) := by
      rw [D.hjet_norm]
      calc normH2Pipe Lz (D.S (g_st t)).val ≤ D.K_st * ‖g_st t‖ := (D.hS_H2 _).2
        _ = D.K_st * ‖semigroupLp α (fun i => (hα_pos i).le) w_g t‖ := by rw [B.b.repr.symm.norm_map]
        _ ≤ D.K_st * (Real.exp (-(1 / 2) * t) * ‖w_g‖) :=
            mul_le_mul_of_nonneg_left (semigroupLp_norm_le α _ w_g hα_half ht) D.hK_st
        _ = _ := by ring
    linarith only [h1, hf_b, hg_b]
  let U_sig : TimeL2 (H2Data Lz) := hU_mem.toLp U_raw
  let Z_sig : TimeL2 (H2Data Lz) := hZ_mem.toLp Z_raw
  let B_sig : TimeL2 (H2Data Lz) := hB_mem.toLp B_raw
  -- 7. Verify `‖B_sig‖ ≤ K * (‖U_sig‖ + ‖Z_sig‖)`
  have hB_norm : ‖B_sig‖ ≤ K * (‖U_sig‖ + ‖Z_sig‖) := by
    have h80 : ‖B_sig‖ ≤ 80 * (‖U_sig‖ + ‖Z_sig‖) := by
      have h1 : eLpNorm B_sig 2 volume ≤ ENNReal.ofReal 80 * (eLpNorm U_sig 2 volume + eLpNorm Z_sig 2 volume) := by
        calc eLpNorm B_sig 2 volume
            ≤ eLpNorm (fun t => (80 : ℝ) * (‖U_sig t‖ + ‖Z_sig t‖)) 2 volume := by
              refine eLpNorm_mono_ae (Lp.aestronglyMeasurable B_sig) ?_
              filter_upwards [hB_mem.coeFn_toLp, hU_mem.coeFn_toLp, hZ_mem.coeFn_toLp] with t hB hU hZ
              rw [hB, hU, hZ, Real.norm_of_nonneg (by positivity)]; exact hB_pt t
          _ = ENNReal.ofReal 80 * eLpNorm (fun t => ‖U_sig t‖ + ‖Z_sig t‖) 2 volume := by
              have he : (fun t => (80 : ℝ) * (‖U_sig t‖ + ‖Z_sig t‖)) =
                  (80 : ℝ) • fun t => ‖U_sig t‖ + ‖Z_sig t‖ := rfl
              rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num)]
          _ ≤ ENNReal.ofReal 80 * (eLpNorm (fun t => ‖U_sig t‖) 2 volume +
                eLpNorm (fun t => ‖Z_sig t‖) 2 volume) := by
              gcongr
              exact eLpNorm_add_le (f := fun t => ‖U_sig t‖) (g := fun t => ‖Z_sig t‖) (by norm_num)
          _ = ENNReal.ofReal 80 * (eLpNorm U_sig 2 volume + eLpNorm Z_sig 2 volume) := by
              rw [eLpNorm_norm _ (Lp.aestronglyMeasurable U_sig), eLpNorm_norm _ (Lp.aestronglyMeasurable Z_sig)]
      have hfin : ENNReal.ofReal 80 * (eLpNorm U_sig 2 volume + eLpNorm Z_sig 2 volume) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr ⟨(Lp.memLp U_sig).ne, (Lp.memLp Z_sig).ne⟩)
      have h2 := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_add (Lp.memLp U_sig).ne (Lp.memLp Z_sig).ne] at h2
      simpa only [Lp.norm_def] using h2
    exact h80.trans (mul_le_mul_of_nonneg_right hK_80 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  -- 8. Verify `HeatOrbit Lz ν μ u V₀ U_sig Z_sig B_sig`
  have hHeatOrbit : HeatOrbit Lz ν μ u V₀ U_sig Z_sig B_sig := by
    refine ⟨hV_cont, ?_, ?_, ?_⟩
    · have hV0_eq : V₀ 0 = v₀.val := by
        dsimp only [V₀, V_st]; rw [semigroupLp_zero, B.b.repr.symm_apply_apply]
      rw [hV0_eq]; exact hv0_ae_u0
    · intro t ht
      have hV_deriv : HasDerivAt V₀ (D_st t).val t := by
        let L_emb : (lp (fun _ : B.ι => ℂ) 2) →L[ℝ] PipeVelocity Lz :=
          ((stateSpace Lz).subtypeL.comp
            B.b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
        exact clm_comp_hasDerivAt L_emb (semigroupLp_hasDerivAt α hα_pos w_V w_D (fun _ => rfl) ht)
      have hdom_V : InDomainLnu Lz (V₀ t) := by
        dsimp only [V₀]; rw [← hS_fst t]; exact (D.hS_H2 (f_st t)).1
      have hH_V : InHPipeC Lz (V₀ t) :=
        (state_iff hL (ae_of_all _ fun _ => rfl)).mp (V_st t).2
      refine ⟨hV_deriv.differentiableAt, hdom_V, hH_V, ?_⟩
      obtain ⟨w, hw, hSw⟩ := D.hS_sol (f_st t)
      obtain ⟨hdw, _, _, _, _, q, hqH1, hqPer, hqEq⟩ := hw
      have hVw : ∀ᵐ x ∂pipeMeasure Lz, V₀ t x = w x := by
        dsimp only [V₀]; rw [← hS_fst t]; exact hSw
      have hlap_Vw : ∀ᵐ x ∂pipeMeasure Lz, weakLapPipe Lz (V₀ t) x = weakLapPipe Lz w x := by
        have h1 (j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz j (V₀ t) x = weakDerivPipe Lz j w x :=
          weak_unique hL (hdom_V.1.1.weak j)
            (weak_congr (hdw.1.1.weak j) (hVw.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
        have h2 (j : Fin 3) : ∀ᵐ x ∂pipeMeasure Lz,
            weakDerivPipe Lz j (weakDerivPipe Lz j (V₀ t)) x = weakDerivPipe Lz j (weakDerivPipe Lz j w) x :=
          weak_unique hL ((hdom_V.1.2 j).weak j)
            (weak_congr ((hdw.1.2 j).weak j) ((h1 j).mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
        filter_upwards [ae_all_iff.mpr h2] with x hx
        unfold weakLapPipe; exact Finset.sum_congr rfl fun j _ => hx j
      let p : Space3 → ℂ := (ν : ℂ) • q
      have hpH1 : InH1Pipe Lz p := by
        simpa only [zero_smul, add_zero] using hqH1.mix hqH1 (ν : ℂ) 0
      have hpPer : IsAxialPeriodic Lz p := fun x => by simp [p, hqPer x]
      have hpGrad : ∀ᵐ x ∂pipeMeasure Lz, weakGradPipeC Lz p x = (ν : ℂ) • weakGradPipeC Lz q x := by
        filter_upwards [grad_mix hL hqH1 hqH1 (ν : ℂ) 0] with x hx
        simpa only [zero_smul, add_zero] using hx
      refine ⟨p, hpH1, hpPer, ?_⟩
      have hD_ae : ∀ᵐ x ∂pipeMeasure Lz, deriv V₀ t x =
          ((μ - 1 + 2 * ν : ℝ) : ℂ) • V₀ t x - (ν : ℂ) • (f_st t).val x := by
        rw [hV_deriv.deriv]
        have heq : (D_st t).val =
            ((μ - 1 + 2 * ν : ℝ) : ℂ) • (V_st t).val - (ν : ℂ) • (f_st t).val := by
          rw [hD_rel t]; rfl
        rw [heq]
        filter_upwards [Lp.coeFn_sub (((μ - 1 + 2 * ν : ℝ) : ℂ) • (V_st t).val) ((ν : ℂ) • (f_st t).val),
          Lp.coeFn_smul ((μ - 1 + 2 * ν : ℝ) : ℂ) (V_st t).val,
          Lp.coeFn_smul (ν : ℂ) (f_st t).val] with x e1 e2 e3
        rw [e1, Pi.sub_apply, e2, e3]; rfl
      filter_upwards [hD_ae, hqEq, hVw, hlap_Vw, hpGrad] with x e1 e2 e3 e4 e5
      rw [e1, e4, e5]
      have hsc := congrArg ((ν : ℂ) • ·) e2
      simp only [smul_add, smul_sub, Complex.ofReal_one, one_smul] at hsc
      rw [← hsc, ← e3]
      change ((μ - 1 + 2 * ν : ℝ) : ℂ) • V₀ t x -
          ((ν : ℂ) • ((2 : ℂ) • V₀ t x) - (ν : ℂ) • weakLapPipe Lz w x + (ν : ℂ) • weakGradPipeC Lz q x) -
          (ν : ℂ) • weakLapPipe Lz w x + (ν : ℂ) • weakGradPipeC Lz q x = (μ - 1) • V₀ t x
      rw [← Complex.coe_smul (μ - 1) (V₀ t x)]
      push_cast; module
    · filter_upwards [hU_mem.coeFn_toLp, hZ_mem.coeFn_toLp, hB_mem.coeFn_toLp] with t hUt hZt hBt
      by_cases ht : 0 < t
      · rw [ite_eq_left ht]
        rw [hUt, hZt, hBt]
        simp only [U_raw, Z_raw, B_raw, ite_eq_left ht]
        have hV_dom : InDomainLnu Lz (V₀ t) := by
          dsimp only [V₀]; rw [← hS_fst t]; exact (D.hS_H2 (f_st t)).1
        have hV_inH : InHPipeC Lz (V₀ t) :=
          (state_iff hL (ae_of_all _ fun _ => rfl)).mp (V_st t).2
        have hdz_eq : ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz 2 (V₀ t) x = (D.S (g_st t)).val x :=
          weak_unique hL (hV_dom.1.1.weak 2) (hdz_V t)
        have hdz_H2 : InH2Pipe Lz (weakDerivPipe Lz 2 (V₀ t)) :=
          (D.hS_H2 (g_st t)).1.1.congr_ae hL (hdz_eq.mono fun _ h => h.symm)
        have hB_jet : JetData Lz (M_trans (g_st t) + M_lift (f_st t)) :=
          (jetSpace Lz).add_mem (multJetStokes_jetData hL D 0 1 0 (g_st t))
            (multJetStokes_jetData hL D 0 0 1 (f_st t))
        have hB_H2 : InH2Pipe Lz ((M_trans (g_st t) + M_lift (f_st t)) none) :=
          hB_jet.regular hL
        have hB_drift : ∀ᵐ x ∂pipeMeasure Lz,
            (M_trans (g_st t) + M_lift (f_st t)) none x = driftField Lz (V₀ t) x := by
          filter_upwards [Lp.coeFn_add (M_trans (g_st t) none) (M_lift (f_st t) none),
            multJetStokes_ae hL D 0 1 0 (g_st t) none, multJetStokes_ae hL D 0 0 1 (f_st t) none,
            hdz_eq] with x e1 e2 e3 e4
          change (M_trans (g_st t) none + M_lift (f_st t) none) x = _
          rw [e1, Pi.add_apply, e2, e3, weakJet, weakJet]
          simp only [pipeMultiplier, zero_smul, zero_add, one_smul, add_zero, driftField]
          have h5 : D.S (f_st t) = V_st t := hS_fst t
          rw [← e4, h5]; rfl
        have hB_orth : ∀ w, IsSolenoidalPipeC Lz w →
            ∫ x in PipeFund Lz, inner ℂ ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (V₀ t) x +
              mkSpace3C 0 0 (-2 * WfieldC (V₀ t) x) - (M_trans (g_st t) + M_lift (f_st t)) none x) (w x) = 0 := by
          intro w _
          have h0 : ∀ᵐ x ∂pipeMeasure Lz,
              inner ℂ ((poiseuilleV x : ℂ) • weakDerivPipe Lz 2 (V₀ t) x +
                mkSpace3C 0 0 (-2 * WfieldC (V₀ t) x) - (M_trans (g_st t) + M_lift (f_st t)) none x) (w x) = 0 :=
            hB_drift.mono fun x hx => by
              change inner ℂ (driftField Lz (V₀ t) x - (M_trans (g_st t) + M_lift (f_st t)) none x) (w x) = 0
              rw [hx, sub_self, inner_zero_left]
          exact integral_eq_zero_of_ae h0
        have hB_mean : ∀ᵐ x ∂pipeMeasure Lz,
            axialMeanC Lz ((M_trans (g_st t) + M_lift (f_st t)) none) x = 0 := by
          have hmf : (M_trans (g_st t) + M_lift (f_st t)) none ∈ meanFree Lz :=
            (meanFree_iff hL hB_drift).mpr (drift_mean hL hV_dom hV_inH)
          exact (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp hmf
        refine ⟨hB_orth, hB_mean, hdz_H2, hB_H2, fun k => ?_⟩
        have hU_k : ∀ᵐ x ∂pipeMeasure Lz, D.jetStokes (f_st t) k x = weakJet Lz (V₀ t) k x := by
          dsimp only [V₀]; rw [← hS_fst t]; exact D.hjet_ae (f_st t) k
        have hZ_k : ∀ᵐ x ∂pipeMeasure Lz,
            D.jetStokes (g_st t) k x = weakJet Lz (weakDerivPipe Lz 2 (V₀ t)) k x := by
          have hwk_eq : ∀ᵐ x ∂pipeMeasure Lz,
              weakJet Lz (D.S (g_st t)).val k x = weakJet Lz (weakDerivPipe Lz 2 (V₀ t)) k x := by
            rcases k with _ | ⟨i, _ | j⟩
            · exact hdz_eq.mono fun _ h => h.symm
            · exact weak_unique hL ((D.hS_H2 (g_st t)).1.1.1.weak i)
                (weak_congr (hdz_H2.1.weak i) hdz_eq (ae_of_all _ fun _ => rfl))
            · have hj := weak_unique hL ((D.hS_H2 (g_st t)).1.1.1.weak j)
                (weak_congr (hdz_H2.1.weak j) hdz_eq (ae_of_all _ fun _ => rfl))
              exact weak_unique hL (((D.hS_H2 (g_st t)).1.1.2 j).weak i)
                (weak_congr ((hdz_H2.2 j).weak i) (hj.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl))
          filter_upwards [D.hjet_ae (g_st t) k, hwk_eq] with x e1 e2 using e1.trans e2
        have hB_k : ∀ᵐ x ∂pipeMeasure Lz,
            (M_trans (g_st t) + M_lift (f_st t)) k x =
            weakJet Lz ((M_trans (g_st t) + M_lift (f_st t)) none) k x := by
          rcases k with _ | ⟨i, _ | j⟩
          · exact ae_of_all _ fun _ => rfl
          · exact weak_unique hL (hB_jet.1 i) (hB_H2.1.weak i)
          · have hj := weak_unique hL (hB_jet.1 j) (hB_H2.1.weak j)
            exact weak_unique hL
              (weak_congr (hB_jet.2 i j) hj (ae_of_all _ fun _ => rfl))
              ((hB_H2.2 j).weak i)
        filter_upwards [hU_k, hZ_k, hB_k] with x e1 e2 e3 using ⟨e1, e2, e3⟩
      · rw [ite_eq_right ht, hUt, hZt, hBt]
        simp [U_raw, Z_raw, B_raw, ht]
  -- 9. Verify `DampedGraph` for `U_sig` and `Z_sig`
  have hDamp_U : DampedGraph ν μ K (normH3Pipe Lz u₀) (fun t => ‖U_sig t‖) := by
    refine build_damped_graph hν hμ1 (by linarith only [hK_1])
      (mul_nonneg (by linarith only [hK_1]) (normH3Pipe_nonneg _ _))
      B.hd_pos hU_bessel.1 ?_ ?_
    · calc ∑' i, (B.d i * ‖c i‖) ^ 2 ≤ 3 * normH3Pipe Lz u₀ ^ 2 := hU_bessel.2
        _ = (Real.sqrt 3 * normH3Pipe Lz u₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
        _ ≤ (K * normH3Pipe Lz u₀) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (normH3Pipe_nonneg _ _))
              (mul_le_mul_of_nonneg_right hK_sqrt3 (normH3Pipe_nonneg _ _)) 2
    · filter_upwards [hU_mem.coeFn_toLp] with t hUt
      rw [hUt]
      refine ⟨fun ht => by simp [U_raw, not_lt.mpr ht], fun ht => ?_⟩
      simp only [U_raw, ite_eq_left ht]
      have h1 : ‖D.jetStokes (f_st t)‖ ≤ D.K_st * ‖f_st t‖ := by
        rw [D.hjet_norm]; exact (D.hS_H2 _).2
      have h2 : ‖f_st t‖ ^ 2 ≤ κ_L ^ 2 * ∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2 := by
        rw [B.b.repr.symm.norm_map, lp2_norm_sq, ← tsum_mul_left]
        have hs_rhs : Summable (fun i : B.ι => (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2) := by
          refine hU_bessel.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun i => ?_
          rw [mul_pow]
          have hle1 : Real.exp ((μ - 1 - ν * B.d i) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [B.hd_pos i, hν, hμ1]) ht.le)
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [Real.exp_pos ((μ - 1 - ν * B.d i) * t), hle1])
        refine Summable.tsum_le_tsum (fun i => ?_) (lp2_summable_sq _) (hs_rhs.mul_left _)
        rw [semigroupLp_apply, max_eq_left ht.le]
        have h2d_nn : 0 ≤ 2 + B.d i := by linarith [B.hd_pos i]
        change ‖(Real.exp (-α i * t) : ℂ) * (((2 + B.d i : ℝ) : ℂ) * c i)‖ ^ 2 ≤ _
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg h2d_nn]
        have hexp_eq : -α i * t = (μ - 1 - ν * B.d i) * t := by dsimp only [α]; ring
        rw [hexp_eq]
        have hle : Real.exp ((μ - 1 - ν * B.d i) * t) * ((2 + B.d i) * ‖c i‖) ≤
            κ_L * (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) := by
          have h3 : (2 + B.d i) * ‖c i‖ ≤ κ_L * (B.d i * ‖c i‖) := by
            nlinarith [h2d_le i, norm_nonneg (c i)]
          have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos ((μ - 1 - ν * B.d i) * t)).le
          linarith only [h4]
        exact (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (mul_nonneg h2d_nn (norm_nonneg _))) hle 2).trans_eq
          (mul_pow _ _ _)
      have h3 : ‖f_st t‖ ≤ κ_L * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2) :=
        (Real.le_sqrt_of_sq_le h2).trans_eq (by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ_pos.le])
      calc ‖D.jetStokes (f_st t)‖ ≤ D.K_st * ‖f_st t‖ := h1
        _ ≤ (D.K_st * κ_L) * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 D.hK_st
        _ ≤ K * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (B.d i * ‖c i‖)) ^ 2) :=
            mul_le_mul_of_nonneg_right hK_st_κ (Real.sqrt_nonneg _)
  have hDamp_Z : DampedGraph ν μ K (normH3Pipe Lz u₀) (fun t => ‖Z_sig t‖) := by
    refine build_damped_graph hν hμ1 (by linarith only [hK_1])
      (mul_nonneg (by linarith only [hK_1]) (normH3Pipe_nonneg _ _))
      B.hd_pos hZ_bessel.1 ?_ ?_
    · calc ∑' i, (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) ^ 2 ≤ 3 * normH3Pipe Lz u₀ ^ 2 := hZ_bessel.2
        _ = (Real.sqrt 3 * normH3Pipe Lz u₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
        _ ≤ (K * normH3Pipe Lz u₀) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (normH3Pipe_nonneg _ _))
              (mul_le_mul_of_nonneg_right hK_sqrt3 (normH3Pipe_nonneg _ _)) 2
    · filter_upwards [hZ_mem.coeFn_toLp] with t hZt
      rw [hZt]
      refine ⟨fun ht => by simp [Z_raw, not_lt.mpr ht], fun ht => ?_⟩
      simp only [Z_raw, ite_eq_left ht]
      have h1 : ‖D.jetStokes (g_st t)‖ ≤ D.K_st * ‖g_st t‖ := by
        rw [D.hjet_norm]; exact (D.hS_H2 _).2
      have h2 : ‖g_st t‖ ^ 2 ≤
          κ_L ^ 2 * ∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2 := by
        rw [B.b.repr.symm.norm_map, lp2_norm_sq, ← tsum_mul_left]
        have hs_rhs : Summable (fun i : B.ι =>
            (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2) := by
          refine hZ_bessel.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun i => ?_
          rw [mul_pow]
          have hle1 : Real.exp ((μ - 1 - ν * B.d i) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [B.hd_pos i, hν, hμ1]) ht.le)
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [Real.exp_pos ((μ - 1 - ν * B.d i) * t), hle1])
        refine Summable.tsum_le_tsum (fun i => ?_) (lp2_summable_sq _) (hs_rhs.mul_left _)
        rw [semigroupLp_apply, max_eq_left ht.le]
        have h2d_nn : 0 ≤ 2 + B.d i := by linarith [B.hd_pos i]
        change ‖(Real.exp (-α i * t) : ℂ) *
            (((2 + B.d i : ℝ) : ℂ) * (Complex.I * (axialWave Lz (B.mode i).2.1 : ℂ)) * c i)‖ ^ 2 ≤ _
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg h2d_nn,
          Real.norm_eq_abs]
        have hexp_eq : -α i * t = (μ - 1 - ν * B.d i) * t := by dsimp only [α]; ring
        rw [hexp_eq]
        have hle : Real.exp ((μ - 1 - ν * B.d i) * t) * ((2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖) ≤
            κ_L * (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) := by
          have h3 : (2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖ ≤
              κ_L * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) := by
            calc (2 + B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖
                ≤ (κ_L * B.d i) * |axialWave Lz (B.mode i).2.1| * ‖c i‖ := by gcongr; exact h2d_le i
              _ = κ_L * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖) := by ring
          have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos ((μ - 1 - ν * B.d i) * t)).le
          linarith only [h4]
        exact (pow_le_pow_left₀
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg h2d_nn (abs_nonneg _)) (norm_nonneg _)))
          hle 2).trans_eq (mul_pow _ _ _)
      have h3 : ‖g_st t‖ ≤
          κ_L * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2) :=
        (Real.le_sqrt_of_sq_le h2).trans_eq (by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ_pos.le])
      calc ‖D.jetStokes (g_st t)‖ ≤ D.K_st * ‖g_st t‖ := h1
        _ ≤ (D.K_st * κ_L) * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 D.hK_st
        _ ≤ K * Real.sqrt (∑' i, (Real.exp ((μ - 1 - ν * B.d i) * t) * (|axialWave Lz (B.mode i).2.1| * B.d i * ‖c i‖)) ^ 2) :=
            mul_le_mul_of_nonneg_right hK_st_κ (Real.sqrt_nonneg _)
  exact ⟨V₀, U_sig, Z_sig, B_sig, hHeatOrbit, hDamp_U, hDamp_Z, hB_norm⟩

private lemma scalar_weakDeriv_ae {Lz : ℝ} (i : Fin 3) {f g : Space3 → ℂ}
    (h : ∀ᵐ x ∂pipeMeasure Lz, f x = g x) :
    weakDerivPipe Lz i f = weakDerivPipe Lz i g := by
  have heq : (fun d => HasWeakDerivPipe Lz i f d) = (fun d => HasWeakDerivPipe Lz i g d) := by
    funext d
    exact propext ⟨fun hd => weak_congr hd h (ae_of_all _ fun _ => rfl),
      fun hd => weak_congr hd (h.mono fun _ e => e.symm) (ae_of_all _ fun _ => rfl)⟩
  unfold weakDerivPipe; simp_rw [heq]

/-- Derive `HeatResponse` for H³ data from `LinearInputs`, a strong solution,
the L² resolvent bounds in `hres2` and the forcing representatives in `jetSlices`. -/
theorem build_heat_response {ν μ T Tmax M N : ℝ} {hL : 0 < Lz} (HL : LinearInputs Lz hL)
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hres2 : ∀ (s : ℂ) (g v : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
      IsResolventSol Lz ν s g v →
      normL2Pipe Lz (compR_C v) + normL2Pipe Lz (compZ_C v) ≤ N * normL2Pipe Lz g ∧
      normL2Pipe Lz v ≤ M * normL2Pipe Lz g)
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hu3 : InH3Pipe Lz u₀) (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P)
    (hT : T ∈ Ioo (0 : ℝ) Tmax)
    {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (Lp Space3 2 (pipeMeasure Lz))}
    (hjets : jetSlices Lz T (forcingField Lz μ u) F dF) :
    let fl : ℝ → Space3 → Space3C := fun t x => realToComplex (fluctuation Lz μ t (u t) x)
    HeatResponse u Lz ν μ T (heatConst Lz hL HL) (normH3Pipe Lz u₀)
      (timeL2 T (fun t => normL2Pipe Lz (compR_C (fl t))))
      (timeL2 T (fun t => normL2Pipe Lz (fl t)))
      (∑' p : ℤ × ℤ, ∫ t in Set.Ioo (0 : ℝ) T,
        radL2Norm (modeHatR Lz (fl t) p.1 p.2) * radL2Norm (modeHatZ Lz (fl t) p.1 p.2))
      (timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))) +
       timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t))))) F := by
  intro fl
  let K : ℝ := heatK Lz hL HL
  have hK_80 : 80 ≤ K := le_max_left _ _
  have hK_1 : 1 ≤ K := by linarith only [hK_80]
  have hK_vol : (2 * Real.pi * Lz)⁻¹ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge : 32 * K ^ 6 ≤ heatConst Lz hL HL :=
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  obtain ⟨V₀, U_sig, Z_sig, B_sig, hHeatOrbit, hDamp_U, hDamp_Z, hB_norm⟩ :=
    build_stokes_heat_orbit HL hν hμ hμ1 hu3 hs (hT.1.trans hT.2)
  -- 10. Build forced orbit `(Y, X, H_none)` via `build_forced_orbit` and lift `H := negComplexJetCLM.compLp F`
  let projNone : PipeJet Lz →L[ℝ] Lp Space3 2 (pipeMeasure Lz) :=
    PiLp.proj 2 (fun _ : JetIndex => Lp Space3 2 (pipeMeasure Lz)) none
  let F_none : TimeL2 (Lp Space3 2 (pipeMeasure Lz)) := projNone.compLp F
  have hF_none : ∀ᵐ s : ℝ, if s ∈ Ioo (0 : ℝ) T then
      ∀ᵐ x ∂pipeMeasure Lz, F_none s x = nonZeroAxialR Lz (weightedConvection μ s (u s)) x
    else F_none s = 0 := by
    filter_upwards [hjets, projNone.coeFn_compLp F] with s hs_j hs_p
    rw [hs_p]
    split_ifs with hm
    · rw [ite_eq_left hm] at hs_j
      exact hs_j.1 none
    · rw [ite_eq_right hm] at hs_j
      rw [hs_j.1]; rfl
  obtain ⟨Y, X, H_none, hY0_ae, _, hfields_none, horb_none⟩ :=
    build_forced_orbit HL hν hμ hμ1 hres2 hs hT F_none hF_none
  let H_sig : TimeL2 (H2Data Lz) := (negComplexJetCLM Lz).compLp F
  have hH_ae : ∀ᵐ t : ℝ, ∀ k, ∀ᵐ x ∂pipeMeasure Lz, H_sig t k x = -realToComplex (F t k x) := by
    filter_upwards [(negComplexJetCLM Lz).coeFn_compLp F] with t ht k
    rw [ht]; exact negComplexJetCLM_ae Lz (F t) k
  have hH_eq_none : ∀ᵐ t : ℝ, H_sig t none = H_none t := by
    filter_upwards [hH_ae, hfields_none, projNone.coeFn_compLp F] with t hHt hf hp
    apply Lp.ext
    filter_upwards [hHt none, hf.2] with x h1 h2
    rw [h1, h2, hp]; rfl
  have hY0_eq_V0 : Y 0 = V₀ 0 := by
    apply Lp.ext
    filter_upwards [hY0_ae, hHeatOrbit.2.1] with x h1 h2 using h1.trans h2.symm
  have hForcedOrbit : ForcedOrbit Lz ν μ T Y X (fun t => H_sig t none) := by
    obtain ⟨hc, hd, hi, hpe⟩ := horb_none
    refine ⟨hc, hd, hi, ?_⟩
    filter_upwards [hpe, hH_eq_none] with s hs_e hs_H
    rw [hs_H]; exact hs_e
  have hForcedFields : ForcedFields Lz μ T u (fun t => F t none) X (fun t => H_sig t none) := by
    filter_upwards [hfields_none, hH_ae] with s hf hHs
    exact ⟨hf.1, hHs none⟩
  -- 11. Match `Vr, V, Prod, Dz` between `fl` and `X` on `(0, T)`
  have hVr_eq : timeL2 T (fun t => normL2Pipe Lz (compR_C (fl t))) =
      timeL2 T (fun t => normL2Pipe Lz (compR_C (X t))) := by
    unfold timeL2 timeLp; congr 1
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
    exact (norm_congr ((hf.1 ht).mono fun x hx => by unfold compR_C WfieldC; rw [hx])).symm
  have hV_eq : timeL2 T (fun t => normL2Pipe Lz (fl t)) = localNorm T X := by
    unfold localNorm timeL2 timeLp; congr 1
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
    exact (pipe_norm_ae (hf.1 ht)).symm
  have hProd_eq :
      (∑' p : ℤ × ℤ, ∫ t in Set.Ioo (0 : ℝ) T,
        radL2Norm (modeHatR Lz (fl t) p.1 p.2) * radL2Norm (modeHatZ Lz (fl t) p.1 p.2)) =
      ∑' p : ℤ × ℤ, ∫ t in Set.Ioo (0 : ℝ) T,
        radL2Norm (modeHatR Lz (X t) p.1 p.2) * radL2Norm (modeHatZ Lz (X t) p.1 p.2) := by
    obtain ⟨R₀, hR₀⟩ := radial_map Lz
    obtain ⟨Z₀, hZ₀⟩ := axial_map Lz
    obtain ⟨Q, hQ⟩ := mode_maps hL
    congr 1; funext p
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
    have hR_m : radL2Norm (modeHatR Lz (fl t) p.1 p.2) = radL2Norm (modeHatR Lz (X t) p.1 p.2) :=
      ((mode_value hR₀ hQ (hf.1 ht) p).1).symm.trans (mode_value hR₀ hQ (ae_of_all _ fun _ => rfl) p).1
    have hZ_m : radL2Norm (modeHatZ Lz (fl t) p.1 p.2) = radL2Norm (modeHatZ Lz (X t) p.1 p.2) :=
      ((mode_value hZ₀ hQ (hf.1 ht) p).2).symm.trans (mode_value hZ₀ hQ (ae_of_all _ fun _ => rfl) p).2
    rw [hR_m, hZ_m]
  have hDz_eq :
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (fl t)))) +
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (fl t)))) =
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C (X t)))) +
      timeL2 T (fun t => normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C (X t)))) := by
    congr 1
    · unfold timeL2 timeLp; congr 1
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
      have hR_ae : ∀ᵐ x ∂pipeMeasure Lz, compR_C (fl t) x = compR_C (X t) x :=
        (hf.1 ht).mono fun x hx => by unfold compR_C WfieldC; rw [hx]
      rw [scalar_weakDeriv_ae 2 hR_ae]
    · unfold timeL2 timeLp; congr 1
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hForcedFields] with t ht hf
      have hZ_ae : ∀ᵐ x ∂pipeMeasure Lz, compZ_C (fl t) x = compZ_C (X t) x :=
        (hf.1 ht).mono fun x hx => by unfold compZ_C; rw [hx]
      rw [scalar_weakDeriv_ae 2 hZ_ae]
  exact ⟨K, V₀, Y, X, H_sig, U_sig, Z_sig, B_sig, hK_1, hK_vol, hC_ge,
    hHeatOrbit, hY0_eq_V0, hForcedOrbit, hForcedFields, hH_ae,
    hDamp_U, hDamp_Z, hB_norm, hVr_eq, hV_eq, hProd_eq, hDz_eq⟩

end HeatResponseProof

end PipePoiseuille
