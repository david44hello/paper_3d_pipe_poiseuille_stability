-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JetProjection
public import PipePoiseuille.Proofs.ProjectedEquation

/-!
# The two mixed terms vanish under axial averaging
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {u : Space3 → Space3} {Lz : ℝ} {x : Space3}

lemma mean_constant_integral {f : Space3 → Space3} (hL : 0 < Lz) (x : Space3)
    (h : ∀ z, f (setAxial (x,z)) = f x) : axialMeanR Lz f x = f x := by
  change Lz⁻¹ • (∫ z in Ioo 0 Lz, f (setAxial (x,z))) = f x
  simp_rw [h,setIntegral_const]
  simp only [Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hL.le,inv_smul_smul₀ hL.ne']

lemma mean_nonzero_zero (hL : 0 < Lz) (hu : ContinuousOn u PipeOpen) (hx : x ∈ PipeOpen) :
    axialMeanR Lz (nonZeroAxialR Lz u) x = 0 := by
  let m := axialMeanR Lz u
  have he (z) : m (setAxial (x,z)) = m x := rfl
  have hi : IntegrableOn (fun z => m (setAxial (x,z))) (Ioo 0 Lz) :=
    integrableOn_const (C := m x) (by simp : volume (Ioo 0 Lz) ≠ ⊤)
  change Lz⁻¹ • (∫ z in Ioo 0 Lz, u (setAxial (x,z)) - m (setAxial (x,z))) = 0
  rw [integral_sub (axial_integrable Lz hx hu) hi,smul_sub]
  exact sub_eq_zero.mpr (mean_constant_integral hL x he).symm

lemma mean_mixed_zero (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u PipeOpen)
    (hp : IsAxialPeriodic Lz u) (hx : x ∈ PipeOpen) (i : Fin 3) :
    let m := axialMeanR Lz u
    let n := nonZeroAxialR Lz u
    (∫ z in Ioo 0 Lz, m (setAxial (x,z)) i • partial3 i n (setAxial (x,z))) = 0 ∧
    (∫ z in Ioo 0 Lz, n (setAxial (x,z)) i • partial3 i m (setAxial (x,z))) = 0 := by
  intro m n
  let y := fun z => setAxial (x,z)
  have hm (z) : m (y z) = m x := rfl
  have hn (z) : partial3 i n (y z) = nonZeroAxialR Lz (partial3 i u) (y z) :=
    partial_complement hL hu hp (show y z ∈ PipeOpen from hx) i
  have hd (z) : partial3 i m (y z) = partial3 i m x := by
    unfold m
    rw [mean_partial hL hu hp (show y z ∈ PipeOpen from hx),mean_partial hL hu hp hx]
    rfl
  have hz {f : Space3 → Space3} (hf : ContinuousOn f PipeOpen) :
      (∫ z in Ioo 0 Lz, nonZeroAxialR Lz f (y z)) = 0 := by
    have he := mean_nonzero_zero hL hf hx
    exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero hL.ne')
  constructor
  · change (∫ z in Ioo 0 Lz, m (y z) i • partial3 i n (y z)) = 0
    simp_rw [hm,hn,integral_smul,hz (partial3_smooth hu i).continuousOn,smul_zero]
  · let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ i
    have hm' : ContinuousOn m PipeOpen :=
      fun _ hx => (mean_derivative Lz hu hx).continuousAt.continuousWithinAt
    have hi : IntegrableOn (fun z => n (y z)) (Ioo 0 Lz) :=
      axial_integrable Lz hx (hu.continuousOn.sub hm')
    change (∫ z in Ioo 0 Lz, e (n (y z)) • partial3 i m (y z)) = 0
    simp_rw [hd,integral_smul_const,e.integral_comp_comm hi]
    rw [show (∫ z in Ioo 0 Lz, n (y z)) = 0 from hz hu.continuousOn,map_zero,zero_smul]

lemma advect_term {v w : Space3 → Space3} (hv : ContDiffOn ℝ ∞ v PipeOpen)
    (hw : ContDiffOn ℝ ∞ w PipeOpen) (i : Fin 3) :
    ContinuousOn (fun y => v y i • partial3 i w y) PipeOpen := by
  let e : Space3 →L[ℝ] ℝ := PiLp.proj 2 _ i
  exact (e.continuous.comp_continuousOn hv.continuousOn).smul (partial3_smooth hw i).continuousOn

lemma mean_convection (hL : 0 < Lz) (hu : ContDiffOn ℝ ∞ u PipeOpen)
    (hm : ContDiffOn ℝ ∞ (axialMeanR Lz u) PipeOpen)
    (hp : IsAxialPeriodic Lz u) (hx : x ∈ PipeOpen) :
    let m := axialMeanR Lz u
    let n := nonZeroAxialR Lz u
    axialMeanR Lz (advect3R u u) x = advect3R m m x + axialMeanR Lz (advect3R n n) x := by
  intro m n
  let y := fun z => setAxial (x,z)
  have hn : ContDiffOn ℝ ∞ n PipeOpen := hu.sub hm
  have hs (z) : advect3R u u (y z) = advect3R m m (y z) +
       (advect3R n n (y z) + advect3R m n (y z) + advect3R n m (y z)) := by
    have hzy := pipeOpen_isOpen.mem_nhds (show y z ∈ PipeOpen from hx)
    have h := convection_split Lz 0 0 ((hu.contDiffAt hzy).differentiableAt (by simp))
      ((hm.contDiffAt hzy).differentiableAt (by simp))
    have he : fluctuation Lz 0 0 u = n := funext fun x => by simp [fluctuation,n]
    simp only [interactions,he,weightedConvection,zero_mul,neg_zero,Real.exp_zero,one_smul] at h
    exact (eq_add_of_sub_eq' h.symm)
  have hi {v w : Space3 → Space3} (hv : ContDiffOn ℝ ∞ v PipeOpen)
      (hw : ContDiffOn ℝ ∞ w PipeOpen) :
      IntegrableOn (fun z => advect3R v w (y z)) (Ioo 0 Lz) :=
    axial_integrable Lz hx (continuousOn_finsetSum _ (fun i _ => advect_term hv hw i))
  have h₁ : (∫ z in Ioo 0 Lz, advect3R m n (y z)) = 0 := by
    unfold advect3R
    rw [integral_finsetSum _ (fun i _ => axial_integrable Lz hx (advect_term hm hn i))]
    exact Finset.sum_eq_zero fun i _ => (mean_mixed_zero hL hu hp hx i).1
  have h₂ : (∫ z in Ioo 0 Lz, advect3R n m (y z)) = 0 := by
    unfold advect3R
    rw [integral_finsetSum _ (fun i _ => axial_integrable Lz hx (advect_term hn hm i))]
    exact Finset.sum_eq_zero fun i _ => (mean_mixed_zero hL hu hp hx i).2
  have hconst : axialMeanR Lz (advect3R m m) x = advect3R m m x := by
    refine mean_constant_integral hL x ?_
    intro z
    have he : x + mkSpace3 0 0 (z - x 2) = setAxial (x,z) := by
      ext i
      fin_cases i <;> simp [setAxial,mkSpace3]
    rw [← he]
    exact mean_transport_invariant Lz u x _
  change Lz⁻¹ • (∫ z in Ioo 0 Lz, advect3R u u (y z)) = _
  simp_rw [hs]
  erw [integral_add (hi hm hm) (((hi hn hn).add (hi hm hn)).add (hi hn hm)),
    integral_add ((hi hn hn).add (hi hm hn)) (hi hn hm),integral_add (hi hn hn) (hi hm hn),
    h₁,h₂,add_zero,add_zero,smul_add]
  exact congrArg (· + _) hconst

end PipePoiseuille
