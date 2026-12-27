-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.HighSplit

/-!
# The H² projection and the derivative in time

Each of the thirteen spatial entries and the time derivative is
the axial complement of the sum of the corresponding derivatives.
All assertions are on the open cylinder.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {f g : Space3 → Space3} {x : Space3} {Lz μ T t : ℝ}

lemma jet_germ (he : f =ᶠ[𝓝 x] g) (i : JetIndex) : jetField f i x = jetField g i x := by
  rcases i with _|⟨i,_|j⟩
  · exact he.eq_of_nhds
  · exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (he.fderiv_eq (𝕜 := ℝ))
  · have hd : partial3 j f =ᶠ[𝓝 x] partial3 j g := by
      filter_upwards [he.eventuallyEq_nhds] with y hy
      exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 j)) (hy.fderiv_eq (𝕜 := ℝ))
    exact congrArg (fun d : Space3 →L[ℝ] Space3 => d (basis3 i)) (hd.fderiv_eq (𝕜 := ℝ))

lemma partial_sum (hf : ContDiffOn ℝ ∞ f PipeOpen) (hg : ContDiffOn ℝ ∞ g PipeOpen)
    (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i (f + g) x = (partial3 i f + partial3 i g) x := by
  unfold partial3
  rw [fderiv_add ((hf.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (pipeOpen_isOpen.mem_nhds hx)).differentiableAt (by simp))]
  rfl

lemma jet_sum (hf : ContDiffOn ℝ ∞ f PipeOpen) (hg : ContDiffOn ℝ ∞ g PipeOpen)
    (hx : x ∈ PipeOpen) (i : JetIndex) :
    jetField (f + g) i x = jetField f i x + jetField g i x := by
  rcases i with _|⟨i,_|j⟩
  · rfl
  · exact partial_sum hf hg hx i
  · have hd : partial3 j (f + g) =ᶠ[𝓝 x] partial3 j f + partial3 j g := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using partial_sum hf hg hy j
    exact (jet_germ hd (some (i,none))).trans (partial_sum (partial3_smooth hf j) (partial3_smooth hg j) hx i)

lemma partial_complement (hL : 0 < Lz) (hf : ContDiffOn ℝ ∞ f PipeOpen)
    (hp : IsAxialPeriodic Lz f) (hx : x ∈ PipeOpen) (i : Fin 3) :
    partial3 i (nonZeroAxialR Lz f) x = nonZeroAxialR Lz (partial3 i f) x := by
  have hz (g : Space3 → Space3) : fluctuation Lz 0 0 g = nonZeroAxialR Lz g := by
    funext y
    simp [fluctuation]
  simpa only [hz] using
    (fluctuation_partial (μ := 0) (t := 0) hL hf hp hx i)

lemma jet_complement (hL : 0 < Lz) (hf : ContDiffOn ℝ ∞ f PipeOpen)
    (hp : IsAxialPeriodic Lz f) (hx : x ∈ PipeOpen) (i : JetIndex) :
    jetField (nonZeroAxialR Lz f) i x = nonZeroAxialR Lz (jetField f i) x := by
  rcases i with _|⟨i,_|j⟩
  · rfl
  · exact partial_complement hL hf hp hx i
  · have hd : partial3 j (nonZeroAxialR Lz f) =ᶠ[𝓝 x] nonZeroAxialR Lz (partial3 j f) := by
      filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using partial_complement hL hf hp hy j
    exact (jet_germ hd (some (i,none))).trans (partial_complement hL
      (partial3_smooth hf j) (partial3_periodic hp j) hx i)

def timeField (f : RealFlow) (t : ℝ) (x : Space3) := deriv (fun s => f s x) t

lemma time_sum {u v : RealFlow} (hu : JointSmooth T u) (hv : JointSmooth T v)
    (ht : t ∈ Ioo (0 : ℝ) T) (hx : x ∈ PipeOpen) :
    timeField (u + v) t x = timeField u t x + timeField v t x := by
  have hd {w : RealFlow} (h : JointSmooth T w) : DifferentiableAt ℝ (fun s => w s x) t := by
    have hc : ContDiffOn ℝ ∞ (fun s => w s x) (Ioo 0 T) :=
      ContDiffOn.comp h (f := fun s => (s,x)) (contDiffOn_id.prodMk contDiffOn_const)
        (fun _ hs => ⟨hs,hx⟩)
    exact (hc.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  exact ((hd hu).hasDerivAt.add (hd hv).hasDerivAt).deriv

lemma smooth_total {u : RealFlow} (hu : JointSmooth T u) (Lz μ : ℝ) :
    JointSmooth T (totalProduct Lz μ u) := by
  obtain ⟨h₁,h₂,h₃⟩ := smooth_products Lz μ hu
  exact (h₁.add h₂).add h₃

theorem forcing_jet {u : RealFlow} (hL : 0 < Lz) (hu : JointSmooth T u)
    (hp : IsAxialPeriodic Lz (u t)) (ht : t ∈ Ioo (0 : ℝ) T) (hx : x ∈ PipeOpen) (i : JetIndex) :
    jetField (forcingField Lz μ u t) i x =
      nonZeroAxialR Lz (jetField (totalProduct Lz μ u t) i) x := by
  have he : forcingField Lz μ u t =ᶠ[𝓝 x] nonZeroAxialR Lz (totalProduct Lz μ u t) := by
    filter_upwards [pipeOpen_isOpen.mem_nhds hx] with y hy using projected_total hL μ hu ht hy
  exact (jet_germ he i).trans (jet_complement hL ((smooth_total hu Lz μ).spatial ht)
    (total_periodic μ hp) hx i)

theorem forcing_time {u : RealFlow} (hL : 0 < Lz) (hu : JointSmooth T u)
    (ht : t ∈ Ioo (0 : ℝ) T) (hx : x ∈ PipeOpen) :
    timeField (forcingField Lz μ u) t x = nonZeroAxialR Lz (timeField (totalProduct Lz μ u) t) x := by
  have he : (fun s => forcingField Lz μ u s x) =ᶠ[𝓝 t]
      (fun s => nonZeroAxialR Lz (totalProduct Lz μ u s) x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using projected_total hL μ hu hs hx
  unfold timeField
  rw [he.deriv_eq]
  simpa only [fluctuation, zero_mul, Real.exp_zero, one_smul,zero_smul,zero_add] using
    (fluctuation_time (Lz := Lz) (μ := 0) (smooth_total hu Lz μ) ht hx)

end PipePoiseuille
