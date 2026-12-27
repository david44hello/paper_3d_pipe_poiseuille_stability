-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AxisMomentum

/-!
# The wall identities for smooth physical modes

The periodic representative vanishes pointwise at the wall. We use the
interior equations and one-sided limits for derivatives of the profiles.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology MeasureTheory

theorem physical_wall {Lz ν : ℝ} {s : ℂ} {f u : Space3 → Space3C}
    (h : IsResolventSol Lz ν s f u) (n k : ℤ) :
    modeHatR Lz u n k 1 = 0 ∧ modeHatTheta Lz u n k 1 = 0 ∧ modeHatZ Lz u n k 1 = 0 := by
  have hw := h.2.2.2.2.1
  have he (θ z : ℝ) : u (cylPt 1 θ z) = 0 := by
    apply hw
    change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 = (1 : ℝ)
    simp only [one_mul, Real.cos_sq_add_sin_sq]
  simp [modeHatR, modeHatTheta, modeHatZ, reflectNoSlip, fourierCoeffCyl,
    compR_C, compTheta_C, compZ_C, WfieldC, he]

private lemma wall_limit {φ ψ : ℝ → ℂ} (hφ : ContinuousWithinAt φ (Ioo 0 1) 1)
    (hψ : ContinuousWithinAt ψ (Ioo 0 1) 1) (he : ∀ x ∈ Ioo (0 : ℝ) 1, φ x = ψ x) :
    φ 1 = ψ 1 := by
  have heq : φ =ᶠ[𝓝[Ioo 0 1] 1] ψ := by filter_upwards [self_mem_nhdsWithin] with r hr using he r hr
  have : NeBot (𝓝[Ioo (0 : ℝ) 1] 1) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.mpr zero_le_one)
  exact tendsto_nhds_unique (hφ.tendsto.congr' heq) hψ.tendsto

theorem nonaxis_wall {n : ℤ} (hn : n ≠ 0) (l : ℝ) {R T Z W Y U : ℝ → ℂ}
    (hr : IsRadialBoundedCont R) (ht : IsRadialBoundedCont T) (hz : IsRadialBoundedCont Z)
    (hw : IsRadialStrongZero W) (hy : IsRadialStrongZero Y) (hu : IsRadialStrongZero U)
    (h0 : R 1 = 0 ∧ T 1 = 0 ∧ Z 1 = 0)
    (hkin : ∀ r ∈ Ioo (0 : ℝ) 1, R r = W r / (r : ℂ) ∧
      deltaHat n l W r = Y r + (delta1Coeff n l r : ℂ) * deriv W r ∧
      2 * Complex.I * (l : ℂ) * Z r = U r - deltaHat n l W r ∧
      Complex.I * (n : ℂ) * T r = -deriv W r - Complex.I * (l : ℂ) * (r : ℂ) * Z r) :
    W 1 = 0 ∧ deriv W 1 = 0 ∧ U 1 = Y 1 := by
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
  have h2 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hr' := (hr.1 1 h1).mono Ioo_subset_Ioc_self
  have ht' := (ht.1 1 h1).mono Ioo_subset_Ioc_self
  have hz' := (hz.1 1 h1).mono Ioo_subset_Ioc_self
  have hd := (hw.2.1 1 h2).mono Ioo_subset_Icc_self
  have hc : ContinuousWithinAt (fun x : ℝ => (x : ℂ)) (Ioo 0 1) 1 :=
    Complex.continuous_ofReal.continuousWithinAt
  have hW := wall_limit ((hw.1 1 h2).mono Ioo_subset_Icc_self) (hr'.mul hc)
    (fun r hr => ((eq_div_iff (Complex.ofReal_ne_zero.mpr hr.1.ne')).mp (hkin r hr).1).symm)
  have hW' : deriv W 1 = 0 := by
    have hT : ContinuousWithinAt (fun x => -(Complex.I * (n : ℂ) * T x) -
        Complex.I * (l : ℂ) * (x : ℂ) * Z x) (Ioo 0 1) 1 :=
      (continuousWithinAt_const.mul ht').neg.sub ((continuousWithinAt_const.mul hc).mul hz')
    have hh := wall_limit hd hT (fun r hr => by linear_combination (hkin r hr).2.2.2)
    simpa [h0.2.1,h0.2.2] using hh
  have hcoef : ContinuousWithinAt (fun x => (delta1Coeff n l x : ℂ)) (Ioo 0 1) 1 := by
    have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    unfold delta1Coeff
    fun_prop (disch := positivity)
  have h₃ : ContinuousWithinAt (fun x => Y x + (delta1Coeff n l x : ℂ) * deriv W x +
      2 * Complex.I * (l : ℂ) * Z x) (Ioo 0 1) 1 :=
    (((hy.1 1 h2).mono Ioo_subset_Icc_self).add (hcoef.mul hd)).add (continuousWithinAt_const.mul hz')
  have hU := wall_limit ((hu.1 1 h2).mono Ioo_subset_Icc_self) h₃
    (fun r hr => by linear_combination -(hkin r hr).2.2.1 + (hkin r hr).2.1)
  exact ⟨by simpa [h0.1] using hW,hW',by simpa [hW',h0.2.2] using hU⟩

theorem axis_wall {l ν : ℝ} {s : ℂ} {R Z Ω F B G : ℝ → ℂ}
    (hR : IsRadialStrongZero R) (hz : IsRadialBoundedCont Z)
    (h : AxisMomentum l ν s R Z Ω F B G) (hr0 : R 1 = 0) (hz0 : Z 1 = 0) : deriv R 1 = 0 := by
  obtain ⟨P,h⟩ := h
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hz' := (hz.1 1 ⟨one_pos,le_rfl⟩).mono Ioo_subset_Ioc_self
  have hr' := (hR.1 1 h1).mono Ioo_subset_Icc_self
  have hd := (hR.2.1 1 h1).mono Ioo_subset_Icc_self
  have hc : ContinuousWithinAt (fun x : ℝ => (x : ℂ)) (Ioo 0 1) 1 :=
    Complex.continuous_ofReal.continuousWithinAt
  have h₁ : ContinuousWithinAt (fun x => -(Complex.I * (l : ℂ) * Z x) - R x / (x : ℂ)) (Ioo 0 1) 1 :=
    (continuousWithinAt_const.mul hz').neg.sub (hr'.div hc (by simp))
  have ht := wall_limit hd h₁ (fun x hx => by
    obtain ⟨_,_,_,_,_,hdiv,_,_⟩ := h x hx
    unfold radialDivergence at hdiv
    linear_combination hdiv)
  simpa [hr0,hz0] using ht

end PipePoiseuille
