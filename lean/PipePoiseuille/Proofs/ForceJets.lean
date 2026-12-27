-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AxialPairing
public import PipePoiseuille.Proofs.JetProjection

/-!
# The classical derivatives of the force are weak derivatives

Within the pipe the convection agrees with a field which is smooth up to the
wall. Its axial mean is continuous there, together with the mean of the first
two derivatives, so the classical derivatives of the complement are weak ones.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz μ T : ℝ}

/-- A partial derivative within the closed pipe. -/
def wallPartial (i : Fin 3) (f : Space3 → Space3) (x : Space3) : Space3 := fderivWithin ℝ f closedPipe x (basis3 i)

lemma wallPartial_smooth {f : Space3 → Space3} (hf : ContDiffOn ℝ ∞ f closedPipe) (i : Fin 3) :
    ContDiffOn ℝ ∞ (wallPartial i f) closedPipe :=
  (hf.fderivWithin closedPipe_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma wallPartial_inside (f : Space3 → Space3) (i : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) : wallPartial i f x = partial3 i f x := by
  unfold wallPartial partial3
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (pipeOpen_isOpen.mem_nhds hx) open_sub_closed)]

def wallJet (E : Space3 → Space3) : JetIndex → Space3 → Space3
  | none => E
  | some (i,none) => wallPartial i E
  | some (i,some k) => wallPartial i (wallPartial k E)

lemma wallJet_smooth {E : Space3 → Space3} (hE : ContDiffOn ℝ ∞ E closedPipe) (j : JetIndex) : ContDiffOn ℝ ∞ (wallJet E j) closedPipe := by
  rcases j with _|⟨i,_|k⟩
  · exact hE
  · exact wallPartial_smooth hE i
  · exact wallPartial_smooth (wallPartial_smooth hE k) i

lemma wallJet_inside {A E : Space3 → Space3} (he : ∀ x ∈ PipeOpen, A x = E x) (j : JetIndex) {x : Space3} (hx : x ∈ PipeOpen) :
    wallJet E j x = jetField A j x := by
  have hd {f g : Space3 → Space3} (h : ∀ x ∈ PipeOpen, f x = g x) (i : Fin 3) {x : Space3} (hx : x ∈ PipeOpen) :
      wallPartial i g x = partial3 i f x := by
    rw [wallPartial_inside g i hx]
    have hn : g =ᶠ[𝓝 x] f := by filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using (h y hy).symm
    exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (hn.fderiv_eq (𝕜 := ℝ))
  rcases j with _|⟨i,_|k⟩
  · exact (he x hx).symm
  · exact hd he i hx
  · exact hd (fun y hy => (hd he k hy).symm) i hx

lemma complement_agree {A B : Space3 → Space3} (h : ∀ x ∈ PipeOpen, A x = B x) {x : Space3} (hx : x ∈ PipeOpen) :
    nonZeroAxialR Lz A x = nonZeroAxialR Lz B x := by
  unfold nonZeroAxialR axialMeanR
  rw [h x hx]
  congr 2
  apply integral_congr_ae
  filter_upwards with z
  exact h _ (show mkSpace3 (x 0) (x 1) z ∈ PipeOpen from hx)

/-- The classical jet of the axial complement consists of weak derivatives. -/
theorem complement_weak (hL : 0 < Lz) {A E : Space3 → Space3} (hp : IsAxialPeriodic Lz A) (hE : ContDiffOn ℝ ∞ E closedPipe)
    (he : ∀ x ∈ PipeOpen, A x = E x) {i : Fin 3} {a b : JetIndex}
    (hab : jetField (nonZeroAxialR Lz A) b = partial3 i (jetField (nonZeroAxialR Lz A) a))
    (hpa : IsAxialPeriodic Lz (jetField A a)) :
    HasWeakDerivPipe Lz i (fun x => realToComplex (jetField (nonZeroAxialR Lz A) a x)) (fun x => realToComplex (jetField (nonZeroAxialR Lz A) b x)) := by
  have hA : ContDiffOn ℝ ∞ A PipeOpen := (hE.mono open_sub_closed).congr he
  let f (j : JetIndex) : Space3 → Space3 := nonZeroAxialR Lz (wallJet E j)
  have hc (j : JetIndex) : ContinuousOn (f j) closedPipe :=
    (wallJet_smooth hE j).continuousOn.sub (mean_continuous Lz (wallJet_smooth hE j).continuousOn)
  have hf (j : JetIndex) {x : Space3} (hx : x ∈ PipeOpen) : f j x = jetField (nonZeroAxialR Lz A) j x := by
    rw [jet_complement hL hA hp hx j]
    exact complement_agree (fun y hy => wallJet_inside he j hy) hx
  have hs : DifferentiableOn ℝ (f a) PipeOpen := by
    have hj : JointSmooth 1 (fun _ => wallJet E a) :=
      ((wallJet_smooth hE a).mono open_sub_closed).comp (f := fun p : ℝ × Space3 => p.2) contDiffOn_snd (fun p hp => hp.2)
    exact ((hj.sub (hj.mean Lz)).spatial (t := 1 / 2) (by norm_num)).differentiableOn (by simp)
  have hd := vector_classical hL (hc a) hs (hc b) (i := i) (fun x hx => by
      rw [hf b hx,hab]
      have hn : f a =ᶠ[𝓝 x] jetField (nonZeroAxialR Lz A) a := by filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using hf a hy
      exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (hn.fderiv_eq (𝕜 := ℝ)))
    (fun x hx => by
      have hx' : shiftZ Lz x ∈ PipeOpen := hx
      change wallJet E a (shiftZ Lz x) - axialMeanR Lz (wallJet E a) (shiftZ Lz x) = wallJet E a x - axialMeanR Lz (wallJet E a) x
      rw [wallJet_inside he a hx',wallJet_inside he a hx,hpa]
      rfl)
  have hin : ∀ᵐ x ∂pipeMeasure Lz, x ∈ PipeOpen := by
    filter_upwards [ae_restrict_mem (pipeFund_open Lz).measurableSet] with x hx using hx.1
  exact weak_congr hd (hin.mono fun x hx => by rw [hf a hx]) (hin.mono fun x hx => by rw [hf b hx])

/-- Complex representatives of the classical jet of the force carry weak derivatives. -/
theorem force_jets (hL : 0 < Lz) {ν Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hs : IsStrongPertNSSolOn Lz ν u₀ Tmax u P) (hT : T < Tmax) {F : TimeL2 (PipeJet Lz)} {dF : TimeL2 (Lp Space3 2 (pipeMeasure Lz))}
    (hF : jetSlices Lz T (forcingField Lz μ u) F dF) :
    ∀ᵐ t : ℝ, ∀ h : H2Data Lz, (∀ i, ∀ᵐ x ∂pipeMeasure Lz, h i x = -realToComplex (F t i x)) → JetData Lz h := by
  obtain ⟨_,_,_,_,_,hreg,hjoint,_⟩ := hs
  filter_upwards [hF] with t ht h hh
  by_cases hm : t ∈ Ioo (0 : ℝ) T
  · rw [ite_eq_left hm] at ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hm.1,hm.2.trans hT⟩
    have hu : ContDiffOn ℝ ∞ (u t) closedPipe :=
      hjoint.1.comp (f := fun x : Space3 => (t,x)) (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨htm,hx⟩)
    have hup : IsAxialPeriodic Lz (u t) := (hreg t htm.1 htm.2).2.1
    let A := weightedConvection μ t (u t)
    let E : Space3 → Space3 := fun x => Real.exp (μ * t) • ∑ i : Fin 3, u t x i • wallPartial i (u t) x
    have hE : ContDiffOn ℝ ∞ E closedPipe := by
      refine (ContDiffOn.sum (s := Finset.univ) fun i _ => ?_).const_smul (Real.exp (μ * t))
      exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hu).smul (wallPartial_smooth hu i)
    have he (x : Space3) (hx : x ∈ PipeOpen) : A x = E x := by
      change Real.exp (μ * t) • advect3R (u t) (u t) x = _
      unfold advect3R
      simp only [E,wallPartial_inside (u t) _ hx]
    have hA : IsAxialPeriodic Lz A := by
      intro x
      change Real.exp (μ * t) • advect3R (u t) (u t) (shiftZ Lz x) = Real.exp (μ * t) • advect3R (u t) (u t) x
      unfold advect3R
      simp only [hup x,partial3_periodic hup _ x]
    have hval (j : JetIndex) : ∀ᵐ x ∂pipeMeasure Lz, ((-1 : ℂ) • fun x => realToComplex (jetField (nonZeroAxialR Lz A) j x)) x = h j x := by
      filter_upwards [hh j,ht.1 j] with x h₁ h₂
      rw [h₁,h₂,Pi.smul_apply,neg_one_smul]
      rfl
    refine ⟨fun i => ?_,fun i k => ?_⟩
    · exact weak_congr ((complement_weak hL hA hE he (a := none) (b := some (i,none)) rfl hA).smul (-1)) (hval _) (hval _)
    · exact weak_congr ((complement_weak hL hA hE he (a := some (k,none)) (b := some (i,some k)) rfl (partial3_periodic hA k)).smul (-1)) (hval _) (hval _)
  · rw [ite_eq_right hm] at ht
    have hz : h = 0 := by
      ext i : 1
      apply Lp.ext
      filter_upwards [hh i,Lp.coeFn_zero Space3C 2 (pipeMeasure Lz),Lp.coeFn_zero Space3 2 (pipeMeasure Lz)] with x h₁ h₂ h₃
      have h₄ : F t i x = 0 := by
        rw [ht.1]
        exact h₃
      rw [h₁,h₄]
      refine Eq.trans ?_ h₂.symm
      ext c
      fin_cases c <;> simp [realToComplex,mkSpace3C]
    rw [hz]
    exact (jetSpace Lz).zero_mem

end PipePoiseuille
