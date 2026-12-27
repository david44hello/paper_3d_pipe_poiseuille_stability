-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeFrame
public import PipePoiseuille.Proofs.OrbitEquation

/-!
# The reconstructed velocity mode and its Sobolev norms
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set
open scoped ENNReal ContDiff

variable {Lz : ℝ} {f g : Space3 → Space3C}

def vecComp (f : Space3 → Space3C) (c : Fin 3) (x : Space3) : ℂ := f x c
def joinComp (T : Fin 3 → Space3 → ℂ) (x : Space3) : Space3C := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun c => T c x

/-- The mode reconstructed by the averages of its circular components. -/
def vecAvg (Lz : ℝ) (n k : ℤ) (f : Space3 → Space3C) : Space3 → Space3C :=
  joinComp (Frame.vector.avg Lz n k (vecComp f))

abbrev projC (c : Fin 3) : Space3C →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 3 => ℂ) c
def unitC (c : Fin 3) : Space3C := EuclideanSpace.single c (1 : ℂ)

lemma join_sum (T : Fin 3 → Space3 → ℂ) (x : Space3) : joinComp T x = ∑ c, T c x • unitC c := by
  ext i
  fin_cases i <;> simp [joinComp,unitC,Fin.sum_univ_three]

lemma comp_join (T : Fin 3 → Space3 → ℂ) : vecComp (joinComp T) = T := rfl

lemma join_comp (f : Space3 → Space3C) : joinComp (vecComp f) = f := by
  funext x
  ext i
  rfl

lemma vecComp_mem (h : MemLp f 2 (pipeMeasure Lz)) (c : Fin 3) : MemLp (vecComp f c) 2 (pipeMeasure Lz) :=
  (projC c).comp_memLp' h

lemma join_mem {T : Fin 3 → Space3 → ℂ} (h : ∀ c, MemLp (T c) 2 (pipeMeasure Lz)) : MemLp (joinComp T) 2 (pipeMeasure Lz) := by
  have he : joinComp T = fun x => ∑ c, T c x • unitC c := funext (join_sum T)
  rw [he]
  exact memLp_finsetSum _ fun c _ => ((ContinuousLinearMap.id ℂ ℂ).smulRight (unitC c)).comp_memLp' (h c)

lemma vecComp_weak {i : Fin 3} (h : HasWeakDerivPipe Lz i f g) (c : Fin 3) :
    HasWeakDerivPipe Lz i (vecComp f c) (vecComp g c) := by
  refine ⟨vecComp_mem h.1 c,vecComp_mem h.2.1 c,fun χ hχ => ?_⟩
  have h₁ := (projC c).integral_comp_comm (test_integrable h.1 (test_partial_continuous hχ.1.1 i))
  have h₂ := (projC c).integral_comp_comm (test_integrable h.2.1 hχ.1.1.continuous)
  have h₃ := congrArg (projC c) (h.2.2 χ hχ)
  rw [map_neg] at h₃
  exact (h₁.trans h₃).trans (congrArg Neg.neg h₂.symm)

lemma join_weak {i : Fin 3} {T D : Fin 3 → Space3 → ℂ} (h : ∀ c, HasWeakDerivPipe Lz i (T c) (D c)) :
    HasWeakDerivPipe Lz i (joinComp T) (joinComp D) := by
  have hT := join_mem fun c => (h c).1
  have hD := join_mem fun c => (h c).2.1
  refine ⟨hT,hD,fun χ hχ => ?_⟩
  ext c
  have h₁ := (projC c).integral_comp_comm (test_integrable hT (test_partial_continuous hχ.1.1 i))
  have h₂ := (projC c).integral_comp_comm (test_integrable hD hχ.1.1.continuous)
  change projC c (∫ x in PipeFund Lz, partial3 i χ x • joinComp T x) = projC c (-∫ x in PipeFund Lz, χ x • joinComp D x)
  rw [map_neg]
  exact (h₁.symm.trans ((h c).2.2 χ hχ)).trans (congrArg Neg.neg h₂)

lemma vector_norm (h : MemLp f 2 (pipeMeasure Lz)) : normL2Pipe Lz f ^ 2 = ∑ c, normL2Pipe Lz (vecComp f c) ^ 2 := by
  rw [Frame.sum_norm_sq (vecComp_mem h),pipe_norm_sq h.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.aestronglyMeasurable_fun_sum _ fun c _ => (vecComp_mem h c).aestronglyMeasurable.norm.pow 2)]
  congr 1
  apply lintegral_congr
  intro x
  have hx : ∑ c, ‖vecComp f c x‖ ^ 2 = ‖f x‖ ^ 2 := (EuclideanSpace.norm_sq_eq (f x)).symm
  rw [hx,← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]

lemma hat_norm (φ : ℝ → ℂ) : radL2Norm (reflectNoSlip φ) = radL2Norm φ := by
  unfold radL2Norm
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  simp only [reflectNoSlip,not_lt.mpr hr.1.le,not_lt.mpr hr.2.le,ite_false]

lemma hat_value (φ : ℝ → ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : reflectNoSlip φ r = φ r := by
  simp only [reflectNoSlip,not_lt.mpr hr.1.le,not_lt.mpr hr.2.le,ite_false]

lemma theta_mem (h : MemLp f 2 (pipeMeasure Lz)) : MemLp (compTheta_C f) 2 (pipeMeasure Lz) := by
  have hj := join_mem (T := ![vecComp f 1,fun x => -vecComp f 0 x,fun _ => 0]) (Lz := Lz) (by
    intro c
    fin_cases c
    · exact vecComp_mem h 1
    · exact (vecComp_mem h 0).neg
    · exact MemLp.zero)
  have he : compTheta_C f = compR_C (joinComp ![vecComp f 1,fun x => -vecComp f 0 x,fun _ => 0]) := by
    funext x
    simp only [compTheta_C,compR_C,WfieldC]
    congr 2
    change _ = (x 0 : ℂ) * f x 1 + (x 1 : ℂ) * -(f x 0)
    ring
  rw [he]
  exact (cylindrical_mem hj).1

abbrev halfRoot : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma halfRoot_square : halfRoot * halfRoot = 1 / 2 := by
  rw [halfRoot,← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma frame_zero (f : Space3 → Space3C) (x : Space3) :
    Frame.vector.comp (vecComp f) 0 x = halfRoot * f x 0 + halfRoot * Complex.I * f x 1 := by
  simp [Frame.comp,Frame.vector,circ,Fin.sum_univ_three,vecComp]

lemma frame_one (f : Space3 → Space3C) (x : Space3) :
    Frame.vector.comp (vecComp f) 1 x = halfRoot * f x 0 - halfRoot * Complex.I * f x 1 := by
  simp [Frame.comp,Frame.vector,circ,Fin.sum_univ_three,vecComp]
  ring

lemma frame_two (f : Space3 → Space3C) (x : Space3) : Frame.vector.comp (vecComp f) 2 x = compZ_C f x := by
  simp [Frame.comp,Frame.vector,circ,Fin.sum_univ_three,vecComp,compZ_C]

private lemma radial_point {r : ℝ} (hr : 0 < r) (θ z : ℝ) : compR_C f (cylPt r θ z) =
    (Real.cos θ : ℂ) * f (cylPt r θ z) 0 + (Real.sin θ : ℂ) * f (cylPt r θ z) 1 := by
  have h : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [compR_C,rad_cyl hr.le,ite_eq_right hr.ne',WfieldC,show cylPt r θ z 0 = r * Real.cos θ from rfl,
    show cylPt r θ z 1 = r * Real.sin θ from rfl]
  push_cast
  field_simp

private lemma theta_point {r : ℝ} (hr : 0 < r) (θ z : ℝ) : compTheta_C f (cylPt r θ z) =
    -(Real.sin θ : ℂ) * f (cylPt r θ z) 0 + (Real.cos θ : ℂ) * f (cylPt r θ z) 1 := by
  have h : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [compTheta_C,rad_cyl hr.le,ite_eq_right hr.ne',show cylPt r θ z 0 = r * Real.cos θ from rfl,
    show cylPt r θ z 1 = r * Real.sin θ from rfl]
  push_cast
  field_simp

lemma coeff_shift {φ ψ : Space3 → ℂ} {r : ℝ} {m n k : ℤ}
    (h : ∀ θ z, φ (cylPt r θ z) * cylWave Lz m k (θ,z) = ψ (cylPt r θ z) * cylWave Lz n k (θ,z)) :
    fourierCoeffCyl Lz φ m k r = fourierCoeffCyl Lz ψ n k r := by
  rw [coeff_raw,coeff_raw]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun θ => integral_congr_ae (ae_of_all _ fun z => h θ z))

/-- Coefficients of the circular components in terms of the polar ones. -/
lemma coeff_circular (hf : MemLp f 2 (pipeMeasure Lz)) : ∀ᵐ r ∂radialMeasure, ∀ n k,
    fourierCoeffCyl Lz (Frame.vector.comp (vecComp f) 0) (n + 1) k r =
      halfRoot * fourierCoeffCyl Lz (compR_C f) n k r + halfRoot * Complex.I * fourierCoeffCyl Lz (compTheta_C f) n k r ∧
    fourierCoeffCyl Lz (Frame.vector.comp (vecComp f) 1) (n + -1) k r =
      halfRoot * fourierCoeffCyl Lz (compR_C f) n k r + -(halfRoot * Complex.I) * fourierCoeffCyl Lz (compTheta_C f) n k r ∧
    fourierCoeffCyl Lz (Frame.vector.comp (vecComp f) 2) n k r = fourierCoeffCyl Lz (compZ_C f) n k r := by
  have hR := (cylindrical_mem hf).1
  have hT := theta_mem hf
  filter_upwards [radial_unit,coeff_linear hR hT halfRoot (halfRoot * Complex.I),
    coeff_linear hR hT halfRoot (-(halfRoot * Complex.I))] with r hr h₁ h₂ n k
  refine ⟨?_,?_,?_⟩
  · rw [← h₁ n k]
    apply coeff_shift
    intro θ z
    rw [wave_turn,exp_turn,frame_zero,radial_point hr.1,theta_point hr.1]
    linear_combination (halfRoot * (Real.sin θ : ℂ) * f (cylPt r θ z) 1 * cylWave Lz n k (θ,z)) * (-Complex.I_sq)
  · rw [← h₂ n k]
    apply coeff_shift
    intro θ z
    rw [wave_turn,exp_turn',frame_one,radial_point hr.1,theta_point hr.1]
    linear_combination (halfRoot * (Real.sin θ : ℂ) * f (cylPt r θ z) 1 * cylWave Lz n k (θ,z)) * (-Complex.I_sq)
  · congr 1
    funext x
    exact frame_two f x

/-- The smooth average agrees almost everywhere with the reconstructed mode. -/
theorem modeLift_avg (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    ∀ᵐ x ∂pipeMeasure Lz, modeLift Lz f n k x = vecAvg Lz n k f x := by
  filter_upwards [rad_unit,radial_ae (coeff_circular hf)] with x hr hc
  obtain ⟨h₀,h₁,h₂⟩ := hc n k
  have hx : (rad3 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  let a : ℂ := (x 0 : ℂ) / (rad3 x : ℂ)
  let b : ℂ := (x 1 : ℂ) / (rad3 x : ℂ)
  let R := fourierCoeffCyl Lz (compR_C f) n k (rad3 x)
  let T := fourierCoeffCyl Lz (compTheta_C f) n k (rad3 x)
  let Z := fourierCoeffCyl Lz (compZ_C f) n k (rad3 x)
  have hab : a * a + b * b = 1 := by
    have h : (rad3 x : ℂ) * (rad3 x : ℂ) = (x 0 : ℂ) * (x 0 : ℂ) + (x 1 : ℂ) * (x 1 : ℂ) := by
      have hs : rad3 x * rad3 x = x 0 * x 0 + x 1 * x 1 := by
        rw [rad3,Real.mul_self_sqrt (by unfold radSq3; positivity)]
        unfold radSq3
        ring
      exact_mod_cast hs
    unfold a b
    field_simp
    linear_combination -h
  have hw : (a + Complex.I * b) * (a - Complex.I * b) = 1 := by linear_combination hab - b * b * Complex.I_sq
  have hne : a + Complex.I * b ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have hi : (a + Complex.I * b)⁻¹ = a - Complex.I * b := inv_eq_of_mul_eq_one_right hw
  let E := (a + Complex.I * b) ^ n * axialPhase Lz k x
  have e₀ : modeAvg Lz (Frame.vector.comp (vecComp f) 0) (n + 1) k x =
      E * (a + Complex.I * b) * (halfRoot * R + halfRoot * Complex.I * T) := by
    rw [modeAvg_phase Lz _ _ k hr.1.ne',h₀,zpow_add_one₀ hne]
    ring
  have e₁ : modeAvg Lz (Frame.vector.comp (vecComp f) 1) (n + -1) k x =
      E * (a - Complex.I * b) * (halfRoot * R + -(halfRoot * Complex.I) * T) := by
    rw [modeAvg_phase Lz _ _ k hr.1.ne',h₁,← sub_eq_add_neg,zpow_sub_one₀ hne,hi]
    ring
  have e₂ : modeAvg Lz (Frame.vector.comp (vecComp f) 2) (n + 0) k x = E * Z := by
    rw [modeAvg_phase Lz _ _ k hr.1.ne',add_zero,h₂]
  have hlift : modeLift Lz f n k x = E • mkSpace3C (a * R - b * T) (b * R + a * T) Z := by
    unfold modeLift modeHatR modeHatTheta modeHatZ
    simp only [hat_value _ hr]
    rfl
  rw [hlift]
  ext c
  change _ = Frame.vector.avg Lz n k (vecComp f) c x
  fin_cases c
  · have h : Frame.vector.avg Lz n k (vecComp f) 0 x =
        halfRoot * modeAvg Lz (Frame.vector.comp (vecComp f) 0) (n + 1) k x +
        halfRoot * modeAvg Lz (Frame.vector.comp (vecComp f) 1) (n + -1) k x := by
      simp [Frame.avg,Fin.sum_univ_three,Frame.vector,circ,spin]
    refine Eq.trans ?_ h.symm
    rw [e₀,e₁]
    simp only [mkSpace3C,PiLp.smul_apply,smul_eq_mul]
    change E * (a * R - b * T) = _
    linear_combination (-2 * E * (a * R + Complex.I ^ 2 * b * T)) * halfRoot_square - (E * b * T) * Complex.I_sq
  · have h : Frame.vector.avg Lz n k (vecComp f) 1 x =
        -(halfRoot * Complex.I) * modeAvg Lz (Frame.vector.comp (vecComp f) 0) (n + 1) k x +
        halfRoot * Complex.I * modeAvg Lz (Frame.vector.comp (vecComp f) 1) (n + -1) k x := by
      simp [Frame.avg,Fin.sum_univ_three,Frame.vector,circ,spin]
    refine Eq.trans ?_ h.symm
    rw [e₀,e₁]
    simp only [mkSpace3C,PiLp.smul_apply,smul_eq_mul]
    change E * (b * R + a * T) = _
    linear_combination (2 * E * Complex.I ^ 2 * (b * R + a * T)) * halfRoot_square + (E * (b * R + a * T)) * Complex.I_sq
  · have h : Frame.vector.avg Lz n k (vecComp f) 2 x = modeAvg Lz (Frame.vector.comp (vecComp f) 2) (n + 0) k x := by
      simp [Frame.avg,Fin.sum_univ_three,Frame.vector,circ,spin]
    refine Eq.trans ?_ h.symm
    rw [e₂]
    rfl

lemma vecAvg_mem (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) : MemLp (vecAvg Lz n k f) 2 (pipeMeasure Lz) :=
  join_mem fun c => Frame.avg_mem hL (vecComp_mem hf) n k c

lemma vecAvg_norm (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    normL2Pipe Lz (vecAvg Lz n k f) ^ 2 = ∑ c, normL2Pipe Lz (Frame.vector.avg Lz n k (vecComp f) c) ^ 2 :=
  vector_norm (vecAvg_mem hL hf n k)

/-- The normalized modal L² norm agrees with the physical norm of the projection. -/
theorem modeNormL2_avg (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    2 * Real.pi * Lz * modeNormL2 Lz f n k ^ 2 = normL2Pipe Lz (vecAvg Lz n k f) ^ 2 := by
  have hR := (cylindrical_mem hf).1
  have hT := theta_mem hf
  have hZ := (cylindrical_mem hf).2.1
  let G : Fin 3 → Space3 → ℂ := ![modeAvg Lz (compR_C f) n k,modeAvg Lz (compTheta_C f) n k,modeAvg Lz (compZ_C f) n k]
  have hG (j : Fin 3) : MemLp (G j) 2 (pipeMeasure Lz) := by
    fin_cases j
    · exact modeAvg_mem hL hR n k
    · exact modeAvg_mem hL hT n k
    · exact modeAvg_mem hL hZ n k
  have hs : normL2Pipe Lz (vecAvg Lz n k f) ^ 2 = ∑ j, normL2Pipe Lz (G j) ^ 2 := by
    rw [vecAvg_norm hL hf,Frame.sum_norm_sq (Frame.avg_mem hL (vecComp_mem hf) n k),Frame.sum_norm_sq hG]
    apply integral_congr_ae
    filter_upwards [radial_ae (coeff_circular hf)] with x hc
    obtain ⟨h₀,h₁,h₂⟩ := hc n k
    rw [Frame.avg_square]
    simp only [Fin.sum_univ_three,modeAvg_norm]
    change ‖fourierCoeffCyl Lz (Frame.vector.comp (vecComp f) 0) (n + 1) k (rad3 x)‖ ^ 2 +
      ‖fourierCoeffCyl Lz (Frame.vector.comp (vecComp f) 1) (n + -1) k (rad3 x)‖ ^ 2 +
      ‖fourierCoeffCyl Lz (Frame.vector.comp (vecComp f) 2) (n + 0) k (rad3 x)‖ ^ 2 =
      ‖modeAvg Lz (compR_C f) n k x‖ ^ 2 + ‖modeAvg Lz (compTheta_C f) n k x‖ ^ 2 + ‖modeAvg Lz (compZ_C f) n k x‖ ^ 2
    rw [h₀,h₁,add_zero,h₂,modeAvg_norm,modeAvg_norm,modeAvg_norm]
    have h := circ_square ![fourierCoeffCyl Lz (compR_C f) n k (rad3 x),fourierCoeffCyl Lz (compTheta_C f) n k (rad3 x),
      fourierCoeffCyl Lz (compZ_C f) n k (rad3 x)]
    simpa [Fin.sum_univ_three,circ] using h
  rw [hs,Fin.sum_univ_three]
  change _ = normL2Pipe Lz (modeAvg Lz (compR_C f) n k) ^ 2 + normL2Pipe Lz (modeAvg Lz (compTheta_C f) n k) ^ 2 +
    normL2Pipe Lz (modeAvg Lz (compZ_C f) n k) ^ 2
  rw [modeAvg_norm_sq hL hR,modeAvg_norm_sq hL hT,modeAvg_norm_sq hL hZ,modeNormL2,Real.sq_sqrt (by positivity)]
  unfold modeHatR modeHatTheta modeHatZ
  rw [hat_norm,hat_norm]
  ring

end PipePoiseuille
