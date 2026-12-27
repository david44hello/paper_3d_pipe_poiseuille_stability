-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ProjectedDerivatives

/-!
# The weighted equation on the nonzero modes

Project the strong momentum equation along each axial line. Multiplication
by the base speed and the linear lift both commute with this projection.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

def pipeLift (x : Space3) : Space3 →L[ℝ] Space3 :=
  ({ toFun := fun v => mkSpace3 0 0 (x 0 * v 0 + x 1 * v 1)
     map_add' := by intro v w; ext i; fin_cases i <;> simp [mkSpace3]; ring
     map_smul' := by intro a v; ext i; fin_cases i <;> simp [mkSpace3]; ring } :
    Space3 →ₗ[ℝ] Space3).toContinuousLinearMap

lemma pipeLift_neg (x : Space3) (u : Space3 → Space3) :
    mkSpace3 0 0 (-2 * WfieldR u x) = (-2 : ℝ) • pipeLift x (u x) := by
  ext i
  fin_cases i <;> simp [WfieldR,pipeLift,mkSpace3]

lemma average_momentum {Lz ν : ℝ} {x : Space3} (hx : x ∈ PipeOpen)
    {u d l a p f : Space3 → Space3}
    (hu : ContinuousOn u PipeOpen)
    (hd : IntegrableOn (fun z => d (setAxial (x,z))) (Ioo 0 Lz))
    (hl : ContinuousOn l PipeOpen) (ha : ContinuousOn a PipeOpen) (hp : ContinuousOn p PipeOpen)
    (he : ∀ y ∈ PipeOpen, d y - ν • l y + poiseuilleV y • a y +
      (-2 : ℝ) • pipeLift y (u y) + p y = -f y) :
    axialMeanR Lz d x - ν • axialMeanR Lz l x + poiseuilleV x • axialMeanR Lz a x +
      (-2 : ℝ) • pipeLift x (axialMeanR Lz u x) + axialMeanR Lz p x = -axialMeanR Lz f x := by
  let b := fun z => setAxial (x,z)
  have h₁ := (axial_integrable Lz hx hl).smul ν
  have h₂ := (axial_integrable Lz hx ha).smul (poiseuilleV x)
  have h₃ := (pipeLift x).integrable_comp (axial_integrable Lz hx hu)
  have h₄ := h₃.smul (-2 : ℝ)
  have h₅ := axial_integrable Lz hx hp
  have h₆ := hd.sub h₁
  have h₇ := h₆.add h₂
  have h₈ := h₇.add h₄
  have eq : (fun z => d (b z) - ν • l (b z) + poiseuilleV x • a (b z) +
      (-2 : ℝ) • pipeLift x (u (b z)) + p (b z)) = (fun z => -f (b z)) := by
    funext z
    exact he (b z) hx
  have h := congrArg (fun g => ∫ z in Ioo 0 Lz, g z) eq
  dsimp only at h
  erw [integral_add h₈ h₅,integral_add h₇ h₄,integral_add h₆ h₂,integral_sub hd h₁,
    integral_neg] at h
  simp only [Pi.smul_apply,integral_smul] at h
  erw [(pipeLift x).integral_comp_comm (axial_integrable Lz hx hu)] at h
  change Lz⁻¹ • (∫ z in Ioo 0 Lz, d (b z)) - ν • Lz⁻¹ • (∫ z in Ioo 0 Lz, l (b z)) +
    poiseuilleV x • Lz⁻¹ • (∫ z in Ioo 0 Lz, a (b z)) +
    (-2 : ℝ) • pipeLift x (Lz⁻¹ • ∫ z in Ioo 0 Lz, u (b z)) +
    Lz⁻¹ • (∫ z in Ioo 0 Lz, p (b z)) = -(Lz⁻¹ • ∫ z in Ioo 0 Lz, f (b z))
  rw [map_smul]
  have hw := congrArg (fun v => Lz⁻¹ • v) h
  simp only [smul_add,smul_sub,smul_neg,smul_comm Lz⁻¹] at hw
  exact hw

lemma difference_momentum {Lz ν μ t : ℝ} {x : Space3} (hx : x ∈ PipeOpen)
    {u d l a p f : Space3 → Space3}
    (hu : ContinuousOn u PipeOpen)
    (hd : IntegrableOn (fun z => d (setAxial (x,z))) (Ioo 0 Lz))
    (hl : ContinuousOn l PipeOpen) (ha : ContinuousOn a PipeOpen) (hp : ContinuousOn p PipeOpen)
    (he : ∀ y ∈ PipeOpen, d y - ν • l y + poiseuilleV y • a y +
      (-2 : ℝ) • pipeLift y (u y) + p y = -f y) :
    fluctuation Lz μ t d x - ν • fluctuation Lz μ t l x +
      poiseuilleV x • fluctuation Lz μ t a x + fluctuation Lz μ t p x =
      (2 : ℝ) • pipeLift x (fluctuation Lz μ t u x) - fluctuation Lz μ t f x := by
  have hav := average_momentum (Lz := Lz) hx hu hd hl ha hp he
  have h := he x hx
  unfold fluctuation nonZeroAxialR
  rw [map_smul, map_sub]
  rw [← neg_eq_iff_eq_neg.mpr h, ← neg_eq_iff_eq_neg.mpr hav]
  module

lemma lap_continuous {u : Space3 → Space3} (hu : ContDiffOn ℝ ∞ u PipeOpen) :
    ContinuousOn (lap3R u) PipeOpen := by
  have hc : ContinuousOn (fun x => ∑ i, partial3 i (partial3 i u) x) PipeOpen :=
    continuousOn_finsetSum _ (fun i _ => (partial3_smooth (partial3_smooth hu i) i).continuousOn)
  exact hc.congr (fun x hx => lap_vector (hu.differentiableOn (by simp))
    (fun i => (partial3_smooth hu i).differentiableOn (by simp)) hx)

lemma grad_continuous {p : Space3 → ℝ} (hp : ContDiffOn ℝ ∞ p PipeOpen) :
    ContinuousOn (grad3R p) PipeOpen := by
  have hc : ContinuousOn (fun x i => partial3 i p x) PipeOpen :=
    continuousOn_pi.mpr fun i => (partial3_smooth hp i).continuousOn
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn hc

theorem fluctuation_equation {Lz ν μ T t : ℝ} {u₀ : Space3 → Space3} {u : ℝ → Space3 → Space3}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : IsStrongPertNSSolOn Lz ν u₀ T u P)
    (ht : t ∈ Ioo (0 : ℝ) T) {x : Space3} (hx : x ∈ PipeOpen) :
    let v := fun s => fluctuation Lz μ s (u s)
    deriv (fun s => v s x) t - ν • lap3R (v t) x + poiseuilleV x • partial3 2 (v t) x +
      fluctuation Lz μ t (grad3R (P t)) x =
    μ • v t x + (2 : ℝ) • pipeLift x (v t x) - fluctuation Lz μ t (advect3R (u t) (u t)) x := by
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
  have h := difference_momentum (μ := μ) (t := t) (ν := ν) (f := advect3R (u t) (u t))
    hx hu.continuousOn hd (lap_continuous hu) (partial3_smooth hu 2).continuousOn (grad_continuous hp) heq
  dsimp only
  rw [fluctuation_time hc ht hx,fluctuation_lap hL hu hup hx,fluctuation_partial hL hu hup hx,
    add_sub_assoc, add_assoc (μ • _), add_assoc (μ • _), h, add_sub_assoc]

end PipePoiseuille
