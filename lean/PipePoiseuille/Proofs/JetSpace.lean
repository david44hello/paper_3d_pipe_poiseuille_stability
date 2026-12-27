-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ForcedFourier
public import PipePoiseuille.Proofs.ModeSobolev

/-!
# Fields with their weak derivatives form a closed subspace

A square-integrable signal of such data keeps this property under the
transform in time. Its norm is the H² norm of the first entry.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

variable {Lz : ℝ}

/-- The entries are the weak derivatives of the first one. -/
def JetData (Lz : ℝ) (h : H2Data Lz) : Prop :=
  (∀ i, HasWeakDerivPipe Lz i (h none) (h (some (i,none)))) ∧
    ∀ i j, HasWeakDerivPipe Lz i (h (some (j,none))) (h (some (i,some j)))

lemma weak_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {i : Fin 3} {u v g k : Space3 → F} (h : HasWeakDerivPipe Lz i u g)
    (hu : ∀ᵐ x ∂pipeMeasure Lz, u x = v x) (hg : ∀ᵐ x ∂pipeMeasure Lz, g x = k x) : HasWeakDerivPipe Lz i v k := by
  refine ⟨h.1.ae_eq hu,h.2.1.ae_eq hg,fun φ hφ => ?_⟩
  have h₁ : ∫ x in PipeFund Lz, partial3 i φ x • v x = ∫ x in PipeFund Lz, partial3 i φ x • u x :=
    integral_congr_ae (hu.mono fun x hx => by simp only [hx])
  have h₂ : ∫ x in PipeFund Lz, φ x • k x = ∫ x in PipeFund Lz, φ x • g x :=
    integral_congr_ae (hg.mono fun x hx => by simp only [hx])
  rw [h₁,h₂,h.2.2 φ hφ]

lemma jet_data (h : H2Data Lz) (h₂ : InH2Pipe Lz (h none)) (he : ∀ i, ∀ᵐ x ∂pipeMeasure Lz, h i x = weakJet Lz (h none) i x) :
    JetData Lz h := by
  refine ⟨fun i => weak_congr (h₂.1.weak i) (ae_of_all _ fun _ => rfl) ((he (some (i,none))).mono fun x hx => hx.symm),
    fun i j => weak_congr ((h₂.2 j).weak i) ((he (some (j,none))).mono fun x hx => hx.symm)
      ((he (some (i,some j))).mono fun x hx => hx.symm)⟩

lemma JetData.first (hL : 0 < Lz) {h : H2Data Lz} (hj : JetData Lz h) (i : Fin 3) :
    ∀ᵐ x ∂pipeMeasure Lz, h (some (i,none)) x = weakDerivPipe Lz i (h none) x :=
  weak_unique hL (hj.1 i) ((show InH1Pipe Lz (h none) from ⟨Lp.memLp _,fun i => ⟨_,hj.1 i⟩⟩).weak i)

lemma JetData.second (hL : 0 < Lz) {h : H2Data Lz} (hj : JetData Lz h) (i j : Fin 3) :
    HasWeakDerivPipe Lz i (weakDerivPipe Lz j (h none)) (h (some (i,some j))) :=
  weak_congr (hj.2 i j) (hj.first hL j) (ae_of_all _ fun _ => rfl)

lemma JetData.regular (hL : 0 < Lz) {h : H2Data Lz} (hj : JetData Lz h) : InH2Pipe Lz (h none) :=
  ⟨⟨Lp.memLp _,fun i => ⟨_,hj.1 i⟩⟩,fun j => ⟨(hj.second hL 0 j).1,fun i => ⟨_,hj.second hL i j⟩⟩⟩

theorem JetData.norm (hL : 0 < Lz) {h : H2Data Lz} (hj : JetData Lz h) : ‖h‖ = normH2Pipe Lz (h none) := by
  have h₀ : ‖h none‖ = normL2Pipe Lz (h none) := pipe_norm_ae (ae_of_all _ fun _ => rfl)
  have h₁ (i : Fin 3) : ‖h (some (i,none))‖ = normL2Pipe Lz (weakDerivPipe Lz i (h none)) := pipe_norm_ae (hj.first hL i)
  have h₂ (i j : Fin 3) : ‖h (some (i,some j))‖ = normL2Pipe Lz (weakDerivPipe Lz i (weakDerivPipe Lz j (h none))) :=
    pipe_norm_ae (weak_unique hL (hj.second hL i j) (((hj.regular hL).2 j).weak i))
  have hs : ‖h‖ ^ 2 = normH2Pipe Lz (h none) ^ 2 := by
    unfold normH2Pipe normH1Pipe normGradL2Pipe normHessL2Pipe
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_prod_type,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    simp_rw [Fintype.sum_option,h₀,h₁,h₂]
    rw [Finset.sum_add_distrib,add_assoc]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hs

/-- A continuous scalar function in one coordinate direction. -/
def testVec (Lz : ℝ) (q : {q : Space3 → ℝ // Continuous q}) (c : Fin 3) : PipeVelocity Lz :=
  (pipe_continuous_l2 (f := fun x => q.1 x • unitC c) (q.2.smul continuous_const) Lz).toLp _

/-- Integrate against a continuous function, one component at a time. -/
lemma test_pair (X : PipeVelocity Lz) (q : {q : Space3 → ℝ // Continuous q}) (c : Fin 3) :
    inner ℂ (testVec Lz q c) X = (∫ x in PipeFund Lz, q.1 x • X x) c := by
  have h := (projC c).integral_comp_comm (test_integrable (Lp.memLp X) q.2)
  refine Eq.trans ?_ h
  rw [L2.inner_def]
  apply integral_congr_ae
  have hc : ∀ᵐ x ∂pipeMeasure Lz, testVec Lz q c x = q.1 x • unitC c := MemLp.coeFn_toLp _
  filter_upwards [hc] with x hx
  rw [hx]
  change inner ℂ (q.1 x • unitC c) (X x) = (q.1 x • X x) c
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left]
  simp [unitC,EuclideanSpace.inner_single_left]

lemma weak_closed (i : Fin 3) (a b : JetIndex) : IsClosed {h : H2Data Lz | HasWeakDerivPipe Lz i (h a) (h b)} := by
  let q (φ : {φ : Space3 → ℝ // IsSmoothPeriodicPipeTest Lz φ}) : {q : Space3 → ℝ // Continuous q} := ⟨φ.1,φ.2.1.1.continuous⟩
  let d (φ : {φ : Space3 → ℝ // IsSmoothPeriodicPipeTest Lz φ}) : {q : Space3 → ℝ // Continuous q} :=
    ⟨partial3 i φ.1,test_partial_continuous φ.2.1.1 i⟩
  have he : {h : H2Data Lz | HasWeakDerivPipe Lz i (h a) (h b)} =
      ⋂ φ, ⋂ c : Fin 3, {h | inner ℂ (testVec Lz (d φ) c) (h a) = -inner ℂ (testVec Lz (q φ) c) (h b)} := by
    ext h
    simp only [mem_iInter]
    constructor
    · intro hh φ c
      change inner ℂ (testVec Lz (d φ) c) (h a) = -inner ℂ (testVec Lz (q φ) c) (h b)
      rw [test_pair,test_pair]
      exact congrArg (fun v : Space3C => v c) (hh.2.2 φ.1 φ.2)
    · intro hh
      refine ⟨Lp.memLp _,Lp.memLp _,fun φ hφ => ?_⟩
      ext c
      have h₁ : inner ℂ (testVec Lz (d ⟨φ,hφ⟩) c) (h a) = -inner ℂ (testVec Lz (q ⟨φ,hφ⟩) c) (h b) := hh ⟨φ,hφ⟩ c
      rw [test_pair,test_pair] at h₁
      exact h₁
  rw [he]
  refine isClosed_iInter fun φ => isClosed_iInter fun c => isClosed_eq ?_ ?_
  · exact continuous_const.inner (PiLp.continuous_apply 2 _ a)
  · exact (continuous_const.inner (PiLp.continuous_apply 2 _ b)).neg

def jetSpace (Lz : ℝ) : Submodule ℂ (H2Data Lz) where
  carrier := {h | JetData Lz h}
  zero_mem' := by
    have h (i : Fin 3) : HasWeakDerivPipe Lz i ((0 : PipeVelocity Lz) : Space3 → Space3C) (0 : PipeVelocity Lz) := by
      have hz : HasWeakDerivPipe Lz i (0 : Space3 → Space3C) 0 := ⟨MemLp.zero,MemLp.zero,fun φ _ => by simp⟩
      exact weak_congr hz ((Lp.coeFn_zero _ _ _).mono fun x hx => hx.symm) ((Lp.coeFn_zero _ _ _).mono fun x hx => hx.symm)
    exact ⟨fun i => h i,fun i _ => h i⟩
  add_mem' := by
    intro h k hh hk
    have hs {i : Fin 3} {a b : JetIndex} (h₁ : HasWeakDerivPipe Lz i (h a) (h b)) (h₂ : HasWeakDerivPipe Lz i (k a) (k b)) :
        HasWeakDerivPipe Lz i ((h + k) a) ((h + k) b) :=
      weak_congr (h₁.add h₂) ((Lp.coeFn_add (h a) (k a)).mono fun x hx => hx.symm) ((Lp.coeFn_add (h b) (k b)).mono fun x hx => hx.symm)
    exact ⟨fun i => hs (hh.1 i) (hk.1 i),fun i j => hs (hh.2 i j) (hk.2 i j)⟩
  smul_mem' := by
    intro c h hh
    have hs {i : Fin 3} {a b : JetIndex} (h₁ : HasWeakDerivPipe Lz i (h a) (h b)) : HasWeakDerivPipe Lz i ((c • h) a) ((c • h) b) :=
      weak_congr (h₁.smul c) ((Lp.coeFn_smul c (h a)).mono fun x hx => hx.symm) ((Lp.coeFn_smul c (h b)).mono fun x hx => hx.symm)
    exact ⟨fun i => hs (hh.1 i),fun i j => hs (hh.2 i j)⟩

lemma jetSpace_closed (Lz : ℝ) : IsClosed (jetSpace Lz : Set (H2Data Lz)) := by
  have he : (jetSpace Lz : Set (H2Data Lz)) = (⋂ i, {h | HasWeakDerivPipe Lz i (h none) (h (some (i,none)))}) ∩
      ⋂ i, ⋂ j, {h | HasWeakDerivPipe Lz i (h (some (j,none))) (h (some (i,some j)))} := by
    ext h
    simp only [mem_inter_iff,mem_iInter]
    rfl
  rw [he]
  exact (isClosed_iInter fun i => weak_closed i _ _).inter (isClosed_iInter fun i => isClosed_iInter fun j => weak_closed i _ _)

end PipePoiseuille
