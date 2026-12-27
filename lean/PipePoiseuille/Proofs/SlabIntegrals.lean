-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DirectionalFlow
public import PipePoiseuille.Proofs.AxialProjection
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Physical time endpoints and skew transport

First restrict the scalar product to the common space-time domain.
Then use Fubini and the ordinary fundamental theorem of calculus
in time or in the periodic coordinate.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff Classical

variable {b c T Lz : ℝ} {w : Field}

lemma fund_measurable (Lz : ℝ) : MeasurableSet (PipeFund Lz) := by
  have hz : Measurable (fun x : Space3 => x 2) := by fun_prop
  exact pipeOpen_isOpen.measurableSet.inter
    ((measurableSet_lt (measurable_const (a := (0 : ℝ))) hz).inter
      (measurableSet_lt hz (measurable_const (a := Lz))))

lemma slab_inner {v d : SlabVector} {f g : Field}
    (h : ∀ᵐ p : ℝ × Space3, if p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz then d p = f p ∧ v p = g p
      else d p = 0 ∧ v p = 0) :
    inner ℝ d v = ∫ p, inner ℝ (f p) (g p) ∂(volume.restrict (Ioo b c)).prod (pipeMeasure Lz) ∧
    Integrable (fun p => inner ℝ (f p) (g p)) ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) := by
  let s := Ioo b c ×ˢ PipeFund Lz
  have hm : MeasurableSet s := measurableSet_Ioo.prod (fund_measurable _)
  have he : (fun p => inner ℝ (d p) (v p)) =ᵐ[volume] s.indicator (fun p => inner ℝ (f p) (g p)) := by
    filter_upwards [h] with p hp
    split at hp
    · rename_i ht
      rw [indicator_of_mem (show p ∈ s from ht),hp.1,hp.2]
    · rename_i ht
      rw [indicator_of_notMem (show p ∉ s from ht),hp.1,inner_zero_left]
  unfold pipeMeasure
  rw [Measure.prod_restrict, L2.inner_def, integral_congr_ae he,integral_indicator hm]
  exact ⟨rfl,(integrable_indicator_iff hm).mp ((L2.integrable_inner d v).congr he)⟩

lemma energy_increment {f d : ℝ → Space3} (hbc : b ≤ c) (hd : ∀ t ∈ Icc b c, HasDerivAt f (d t) t)
    (hc : ContinuousOn d (Icc b c)) :
    (∫ t in Ioo b c, inner ℝ (d t) (f t)) = (‖f c‖ ^ 2 - ‖f b‖ ^ 2) / 2 := by
  have hf : ContinuousOn f (Icc b c) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => 2 * inner ℝ (f t) (d t)) volume b c :=
    ContinuousOn.intervalIntegrable_of_Icc hbc (continuousOn_const.mul (hf.inner hc))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (hd t (by rwa [uIcc_of_le hbc] at ht)).norm_sq) hi
  rw [intervalIntegral.integral_of_le hbc,integral_Ioc_eq_integral_Ioo,integral_const_mul] at he
  have heq : (fun t => inner ℝ (d t) (f t)) = fun t => inner ℝ (f t) (d t) :=
    funext fun _ => real_inner_comm _ _
  rw [heq]
  linarith

lemma time_work (hw : ContDiffOn ℝ ∞ w (Tube T)) (hb : 0 < b) (hbc : b ≤ c) (hc : c < T)
    (hi : Integrable (fun p => inner ℝ (along Tdirection w p) (w p))
      ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz)))
    (h₀ : Integrable (fun x => ‖w (b,x)‖ ^ 2) (pipeMeasure Lz))
    (h₁ : Integrable (fun x => ‖w (c,x)‖ ^ 2) (pipeMeasure Lz)) :
    (∫ p, inner ℝ (along Tdirection w p) (w p) ∂(volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) =
      ((∫ x, ‖w (c,x)‖ ^ 2 ∂pipeMeasure Lz) - ∫ x, ‖w (b,x)‖ ^ 2 ∂pipeMeasure Lz) / 2 := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  rw [integral_prod_symm _ hi, ← integral_sub h₁ h₀, ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
  have hm : MapsTo (fun t => (t,x)) (Icc b c) (Tube T) :=
    fun t ht => ⟨⟨hb.trans_le ht.1,ht.2.trans_lt hc⟩,hx.1⟩
  exact energy_increment (f := fun t => w (t,x)) (d := fun t => along Tdirection w (t,x)) hbc
    (fun _ ht => tube_rate hw (hm ht)) ((along_smooth hw Tdirection).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hm)

lemma transport_work (hL : 0 < Lz) (hw : ContDiffOn ℝ ∞ w (Tube T))
    (hper : ∀ t ∈ Ioo (0 : ℝ) T, IsAxialPeriodic Lz (fun x => w (t,x)))
    (hb : 0 ≤ b) (hc : c ≤ T)
    (hi : Integrable (fun p => inner ℝ (poiseuilleV p.2 • along Zdirection w p) (w p))
      ((volume.restrict (Ioo b c)).prod (pipeMeasure Lz))) :
    (∫ p, inner ℝ (poiseuilleV p.2 • along Zdirection w p) (w p)
      ∂(volume.restrict (Ioo b c)).prod (pipeMeasure Lz)) = 0 := by
  have : IsFiniteMeasure (pipeMeasure Lz) := pipe_finite Lz
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae,ae_restrict_mem measurableSet_Ioo] with t hti ht
  have ht' : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans_lt ht.1,ht.2.trans_le hc⟩
  let f := fun x => inner ℝ (poiseuilleV x • along Zdirection w (t,x)) (w (t,x))
  have hf : Integrable f (pipeMeasure Lz) := hti
  have hp := pipe_preserving Lz
  have hfi := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  change ∫ x, f x ∂pipeMeasure Lz = 0
  rw [← hp.integral_comp assemble.measurableEmbedding f]
  change (∫ x, (f ∘ assemble) x ∂_) = 0
  rw [integral_prod _ hfi]
  apply integral_eq_zero_of_ae
  have hmd : MeasurableSet splitDisk := by
    apply measurableSet_lt _ measurable_const
    fun_prop
  filter_upwards [ae_restrict_mem hmd] with y hy
  let a := axialLine (mkSpace2 (y 0) (y 1))
  let g := fun z => w (t,a z)
  let d := fun z => along Zdirection w (t,a z)
  have hm (z) : (t,a z) ∈ Tube T := ⟨ht',hy⟩
  have ha (z) : HasDerivAt (fun s => (t,a s)) Zdirection z :=
    (hasDerivAt_const z t).prodMk (axialLine_deriv (mkSpace2 (y 0) (y 1)) z)
  have hder (z) : HasDerivAt g (d z) z :=
    ((hw.contDiffAt (tube_open.mem_nhds (hm z))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ (ha z)
  have hcont : Continuous d := (along_smooth hw Zdirection).continuousOn.comp_continuous
    (continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt) hm
  have he : g Lz = g 0 := by
    have hz : shiftZ Lz (a 0) = a Lz := by
      change mkSpace3 (y 0) (y 1) (0 + Lz) = _
      rw [zero_add]
      rfl
    exact (congrArg (fun x => w (t,x)) hz.symm).trans (hper t ht' (a 0))
  have hz := energy_increment hL.le (fun z _ => hder z) hcont.continuousOn
  rw [he,sub_self,zero_div] at hz
  simp only [Function.comp_apply,f,assemble_point,real_inner_smul_left]
  change (∫ z in Ioo 0 Lz, (1 - (y 0 ^ 2 + y 1 ^ 2)) * inner ℝ (d z) (g z)) = 0
  rw [integral_const_mul,hz,mul_zero]

end PipePoiseuille
