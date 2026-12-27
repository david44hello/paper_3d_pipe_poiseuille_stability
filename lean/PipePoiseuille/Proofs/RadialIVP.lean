-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.RadialPower
public import PipePoiseuille.Proofs.Volterra

/-!
# Regular initial conditions for a system of radial equations

For the indicial exponent p = m+1, put u = r^p y and v = r y'.
The radial Poisson equation reads v' + 2p v/r = f, y' = v/r.
The primitive with exponent 2p gives v and the difference of the primitives
with exponents 0 and 2p gives 2p times the increment of y.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set Filter Topology

section System
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma volterra_system (p : ℕ) (A B : C(Radius, E →L[ℝ] E)) (a : E) :
    ∃ f : ℝ → E, Continuous f ∧ ∀ r : Radius,
      let v := eulerPrimitive p f r.val
      let y := a + (p : ℝ)⁻¹ • (eulerPrimitive 0 f r.val - v)
      f r.val = r.val • (A r y + B r v) := by
  let A₁ : C(Radius, E →L[ℝ] E) :=
    ⟨fun t => (t.val * (p : ℝ)⁻¹) • A t, by fun_prop⟩
  let B₁ : C(Radius, E →L[ℝ] E) := ⟨fun t => t.val • B t - A₁ t, by fun_prop⟩
  let g : C(Radius, E) := ⟨fun t => t.val • A t a, by fun_prop⟩
  obtain ⟨f, hf, he⟩ := euler_equation p A₁ B₁ g
  refine ⟨f, hf, fun t => ?_⟩
  rw [he t]
  simp only [A₁, B₁, g, ContinuousMap.coe_mk, map_add, map_sub, map_smul, smul_apply,
    sub_apply, smul_sub, smul_add, mul_smul]
  abel

lemma abs_primitive_continuous {f : ℝ → E} (hf : Continuous f) (p : ℕ) :
    Continuous (fun r : ℝ => eulerPrimitive p f |r|) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  rcases (abs_nonneg r).eq_or_lt with he|he
  · have hmem : ∀ᶠ x in 𝓝 r, |x| ∈ Radius := by
      filter_upwards [continuous_abs.continuousAt.eventually
        (gt_mem_nhds (show |r| < 1 by rw [← he]; exact zero_lt_one))] with x hx
      exact ⟨abs_nonneg x, hx.le⟩
    have hext := (eulerPrimitive_continuous p hf).continuousWithinAt
      (show |r| ∈ Radius by rw [← he]; exact left_mem_Icc.mpr zero_le_one)
    exact hext.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨continuous_abs.continuousAt, hmem⟩)
  · exact (eulerPrimitive_continuousAt p hf he).comp continuous_abs.continuousAt

lemma abs_primitive_deriv {f : ℝ → E} (hf : Continuous f) (p : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => eulerPrimitive p f |t|)
      (f r - ((p : ℝ) / r) • eulerPrimitive p f |r|) r := by
  rw [abs_of_pos hr]
  exact (eulerPrimitive_deriv p hf hr).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds hr] with t ht; simp [abs_of_pos ht])

end System

variable {ι : Type} [Fintype ι]

private lemma component_deriv {f : ℝ → ι → ℂ} {d : ι → ℂ} {r : ℝ} (hd : HasDerivAt f d r) (i : ι) :
    HasDerivAt (fun t => f t i) (d i) r :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).hasFDerivAt.comp_hasDerivAt r hd

private lemma euler_pair (p : ℕ) (hp : p ≠ 0) (a : ι → ℂ)
    (f : ℝ → ι → ℂ) (hf : Continuous f) :
    let v := fun t : ℝ => eulerPrimitive p f |t|
    let y := fun t : ℝ => a + (p : ℝ)⁻¹ • (eulerPrimitive 0 f |t| - v t)
    ∀ i : ι, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun x => y x i) (v t i / (t : ℂ)) t ∧
      HasDerivAt (fun x => v x i) (f t i - (p : ℂ) / (t : ℂ) * v t i) t := by
  intro v y i t ht
  have hv := abs_primitive_deriv hf p ht
  have h₀ := abs_primitive_deriv hf 0 ht
  have hy := (((h₀.sub hv).const_smul ((p : ℝ)⁻¹)).const_add a)
  constructor
  · convert component_deriv hy i using 1
    · have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      simp [v, Complex.real_smul]
      field_simp
  · simpa [Complex.real_smul, v] using component_deriv hv i

abbrev MatrixCurve (ι : Type) [Fintype ι] := C(Radius, (ι → ℂ) →L[ℝ] (ι → ℂ))

/-- System with continuous zeroth order coefficients and a first order term
whose coefficient is r times a continuous matrix. -/
def RadialSystem (n : ℤ) (l : ℝ) (P Q : MatrixCurve ι) (u : ι → ℝ → ℂ) : Prop :=
  (∀ i, IsRadialStrongZero (u i)) ∧ ∀ r : Radius, r.val ∈ Ioo (0 : ℝ) 1 → ∀ i,
    deltaHat n l (u i) r.val =
      P r (fun j => u j r.val) i + Q r (fun j => (r.val : ℂ) * deriv (u j) r.val) i

/-- Existence for arbitrary leading coefficient at the axis. -/
theorem radial_initial_value (m : ℕ) {n : ℤ} (hn : (n : ℝ) ^ 2 = ((m : ℝ) + 1) ^ 2)
    (l : ℝ) (P Q : MatrixCurve ι) (a : ι → ℂ) :
    ∃ y : ℝ → ι → ℂ, Continuous y ∧ y 0 = a ∧
      RadialSystem n l P Q (fun i => radialPower m (fun r => y r i)) := by
  let p := 2 * (m + 1)
  have hp : p ≠ 0 := by unfold p; omega
  let A : MatrixCurve ι :=
    ⟨fun r => P r + ((m : ℝ) + 1) • Q r + l ^ 2 • ContinuousLinearMap.id ℝ (ι → ℂ), by fun_prop⟩
  obtain ⟨f, hf, he⟩ := volterra_system p A Q a
  let v := fun t : ℝ => eulerPrimitive p f |t|
  let y := fun t : ℝ => a + (p : ℝ)⁻¹ • (eulerPrimitive 0 f |t| - v t)
  have hv : Continuous v := abs_primitive_continuous hf p
  have hy : Continuous y := continuous_const.add
    (((abs_primitive_continuous hf 0).sub hv).const_smul ((p : ℝ)⁻¹))
  have hpair := euler_pair p hp a f hf
  have hy' (i : ι) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      HasDerivAt (fun t => y t i) (v r i / (r : ℂ)) r := (hpair i r hr.1).1
  refine ⟨y, hy, by simp [y, v, eulerPrimitive_zero], ?_, ?_⟩
  · intro i
    have hci := (continuous_apply i).comp hy
    have hvi := (continuous_apply i).comp hv
    refine radialPower_regular m (fun t => y t i) (fun t => v t i)
      (fun r => f r i - (p : ℂ) / (r : ℂ) * v r i) hci.continuousAt hci.continuousOn
      hvi.continuousOn (by simp [v, eulerPrimitive_zero]) ?_ (hy' i) (fun r hr => (hpair i r hr.1).2)
    exact ((continuous_apply i).comp hf).continuousOn.sub
      ((continuousOn_const.div Complex.continuous_ofReal.continuousOn
        (fun _ hr => Complex.ofReal_ne_zero.mpr hr.1.ne')).mul hvi.continuousOn)
  · intro r hr i
    have hv' : HasDerivAt (fun t => v t i)
        (f r.val i - 2 * ((m : ℂ) + 1) / (r.val : ℂ) * v r.val i) r.val := by
      simpa [p] using (hpair i r.val hr.1).2
    rw [radialPower_lap m hn l _ _ (hy' i) hr hv']
    have hyvec : (fun j => radialPower m (fun t => y t j) r.val) =
        r.val ^ (m + 1) • y r.val := by
      funext j; simp [radialPower, Complex.real_smul]
    have hdvec : (fun j => (r.val : ℂ) * deriv (radialPower m (fun t => y t j)) r.val) =
        r.val ^ (m + 1) • (((m : ℝ) + 1) • y r.val + v r.val) := by
      funext j
      rw [(radialPower_at_pos m (fun t => y t j) (fun t => v t j) hr.1 (hy' j _ (Ioo_subset_Ioc_self hr))).deriv]
      simp [Complex.real_smul, pow_succ]
      ring
    have hfr : f r.val = r.val • (A r (y r.val) + Q r (v r.val)) := by
      simpa only [y, v, abs_of_pos hr.1] using he r
    rw [hyvec, hdvec, hfr]
    simp only [A, ContinuousMap.coe_mk, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_add, map_smul, Pi.smul_apply, Pi.add_apply, Complex.real_smul, radialPower]
    push_cast
    ring

end PipePoiseuille
