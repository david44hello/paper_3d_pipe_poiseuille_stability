-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Subtracting the normalized boundary solution

For a physical solution the common wall trace itself is the coefficient of the
homogeneous correction. Subtraction constructs the artificial Dirichlet solution
and recovers its wall derivative. The normalized homogeneous solutions and the
physical ODEs are inputs.
-/

@[expose] public section

noncomputable section
namespace PipePoiseuille
open Set Filter Topology

def subtractProfile (φ ψ : ℝ → ℂ) (c : ℂ) (r : ℝ) : ℂ := φ r - c * ψ r

section Differential
variable {φ ψ : ℝ → ℂ} (hφ : IsRadialStrongZero φ) (hψ : IsRadialStrongZero ψ)
include hφ hψ

lemma deriv_subtractProfile (c : ℂ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    deriv (subtractProfile φ ψ c) r = deriv φ r - c * deriv ψ r := by
  unfold subtractProfile
  erw [deriv_sub (hφ.2.2.1 r hr) ((hψ.2.2.1 r hr).const_mul c), deriv_const_mul c (hψ.2.2.1 r hr)]

lemma regular_subtractProfile (c : ℂ) : IsRadialStrongZero (subtractProfile φ ψ c) := by
  refine ⟨hφ.1.sub (continuousOn_const.mul hψ.1), ?_,
    fun r hr => (hφ.2.2.1 r hr).sub ((hψ.2.2.1 r hr).const_mul c),
    by simp [subtractProfile, hφ.2.2.2.1, hψ.2.2.2.1], hφ.2.2.2.2.sub (contDiffOn_const.mul hψ.2.2.2.2)⟩
  exact (hφ.2.1.sub (continuousOn_const.mul hψ.2.1)).congr fun r hr =>
    deriv_subtractProfile hφ hψ c hr

lemma lap_subtractProfile (n : ℤ) (l : ℝ) (c : ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deltaHat n l (subtractProfile φ ψ c) r = deltaHat n l φ r - c * deltaHat n l ψ r := by
  have hd (f : ℝ → ℂ) (hf : IsRadialStrongZero f) :
      DifferentiableAt ℝ (fun s : ℝ => (s : ℂ) * deriv f s) r := by
    have h1 : ContDiffOn ℝ 1 (deriv f) (Ioo 0 1) := hf.2.2.2.2.deriv_of_isOpen isOpen_Ioo le_rfl
    exact (Complex.ofRealCLM.differentiableAt).mul ((h1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hr))
  have heq : (fun s : ℝ => (s : ℂ) * deriv (subtractProfile φ ψ c) s) =ᶠ[𝓝 r]
      (fun s : ℝ => (s : ℂ) * deriv φ s - c * ((s : ℂ) * deriv ψ s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    rw [deriv_subtractProfile hφ hψ c (Ioo_subset_Icc_self hs)]
    ring
  unfold deltaHat
  erw [heq.deriv_eq, deriv_sub (hd φ hφ) ((hd ψ hψ).const_mul c), deriv_const_mul c (hd ψ hψ)]
  unfold subtractProfile
  ring

lemma delta1_subtractProfile (n : ℤ) (l : ℝ) (c : ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    delta1 n l (subtractProfile φ ψ c) r = delta1 n l φ r - c * delta1 n l ψ r := by
  unfold delta1
  rw [lap_subtractProfile hφ hψ n l c hr, deriv_subtractProfile hφ hψ c (Ioo_subset_Icc_self hr)]
  ring

lemma adj_subtractProfile (n : ℤ) (l : ℝ) (c : ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    delta1Adj n l (subtractProfile φ ψ c) r = delta1Adj n l φ r - c * delta1Adj n l ψ r := by
  unfold delta1Adj
  rw [lap_subtractProfile hφ hψ n l c hr, deriv_subtractProfile hφ hψ c (Ioo_subset_Icc_self hr)]
  unfold subtractProfile
  ring

end Differential

/-- Construct the artificial solution for the particular physical forcing.
No existence theorem for general inhomogeneous Dirichlet data is needed here. -/
lemma coupled_artificial {n : ℤ} {l ν : ℝ} {lam : ℂ} {W W1 U Wb W1b Ub F1 F2 : ℝ → ℂ}
    (hw : IsRadialStrongZero W) (hw1 : IsRadialStrongZero W1) (hu : IsRadialStrongZero U)
    (hb : IsRadialStrongZero Wb) (hb1 : IsRadialStrongZero W1b) (hub : IsRadialStrongZero Ub)
    (hp : CoupledODE n l ν lam W W1 U F1 F2) (hc : CoupledODE n l ν lam Wb W1b Ub 0 0)
    (hw0 : W 1 = 0) (hd : deriv W 1 = 0) (ht : U 1 = W1 1)
    (hw0b : Wb 1 = 0) (htb : W1b 1 = 1) (hvb : Ub 1 = 1) :
    ∃ P Q S : ℝ → ℂ, IsRadialStrongZero P ∧ IsRadialStrongZero Q ∧ IsRadialStrongZero S ∧
      P 1 = 0 ∧ Q 1 = 0 ∧ S 1 = 0 ∧ CoupledODE n l ν lam P Q S F1 F2 ∧
      ∃ β : ℂ, β * deriv Wb 1 = -deriv P 1 ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, W1 r = Q r + β * W1b r ∧ U r = S r + β * Ub r := by
  let β := W1 1
  refine ⟨_, _, _, regular_subtractProfile hw hb β, regular_subtractProfile hw1 hb1 β,
    regular_subtractProfile hu hub β, ?_, ?_, ?_, ?_, β, ?_, ?_⟩
  · simp [subtractProfile, hw0, hw0b]
  · simp [subtractProfile, htb, β]
  · simp [subtractProfile, ht, hvb, β]
  · intro r hr
    obtain ⟨h1,h2,h3⟩ := hp r hr
    obtain ⟨b1,b2,b3⟩ := hc r hr
    simp only [Pi.zero_apply] at b1 b2
    rw [lap_subtractProfile hu hub n l β hr, adj_subtractProfile hw1 hb1 n l β hr,
      delta1_subtractProfile hu hub n l β hr, delta1_subtractProfile hw hb n l β hr]
    dsimp only [subtractProfile]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h1 - β * b1
    · linear_combination h2 - β * b2
    · rw [h3, b3]
  · rw [deriv_subtractProfile hw hb β (right_mem_Icc.mpr zero_le_one), hd]
    ring
  · intro r _
    simp [subtractProfile]

lemma meridional_artificial {l ν : ℝ} {lam : ℂ} {Ω W Ωb Wb G : ℝ → ℂ}
    (ho : IsRadialStrongZero Ω) (hw : IsRadialStrongZero W)
    (hob : IsRadialStrongZero Ωb) (hb : IsRadialStrongZero Wb)
    (hp : MeridionalODE l ν lam Ω W G) (hc : MeridionalODE l ν lam Ωb Wb 0)
    (hw0 : W 1 = 0) (hd : deriv W 1 = 0) (hw0b : Wb 1 = 0) (htb : Ωb 1 = 1) :
    ∃ P Q : ℝ → ℂ, IsRadialStrongZero P ∧ IsRadialStrongZero Q ∧
      Q 1 = 0 ∧ P 1 = 0 ∧ MeridionalODE l ν lam P Q G ∧
      ∃ β : ℂ, β * deriv Wb 1 = -deriv Q 1 ∧ ∀ r ∈ Ioo (0 : ℝ) 1, Ω r = P r + β * Ωb r := by
  let β := Ω 1
  refine ⟨_, _, regular_subtractProfile ho hob β, regular_subtractProfile hw hb β,
    ?_, ?_, ?_, β, ?_, ?_⟩
  · simp [subtractProfile, hw0, hw0b]
  · simp [subtractProfile, htb, β]
  · intro r hr
    obtain ⟨h1, h2⟩ := hp r hr
    obtain ⟨b1, b2⟩ := hc r hr
    simp only [Pi.zero_apply, deltaAxi] at h1 h2 b1 b2
    unfold deltaAxi
    rw [lap_subtractProfile ho hob 1 l β hr, lap_subtractProfile hw hb 1 l β hr]
    simp only [subtractProfile, h2, b2, and_true]
    linear_combination h1 - β * b1
  · rw [deriv_subtractProfile hw hb β (right_mem_Icc.mpr zero_le_one), hd]
    ring
  · intro r _
    simp [subtractProfile]

/-- Equations for the error between the coupled and scalar boundary profiles. -/
lemma boundary_error_ode {n : ℤ} {l ν : ℝ} {lam : ℂ} {Wb W1b Ub Ua Wa : ℝ → ℂ}
    (hb : IsRadialStrongZero Wb) (hb1 : IsRadialStrongZero W1b) (hub : IsRadialStrongZero Ub)
    (ha : IsRadialStrongZero Ua) (hwa : IsRadialStrongZero Wa)
    (hc : CoupledODE n l ν lam Wb W1b Ub 0 0)
    (hs : ∀ r ∈ Ioo (0 : ℝ) 1,
      -(ν : ℂ) * delta1 n l Ua r + Complex.I * (l : ℂ) * (lam - ((r ^ 2 : ℝ) : ℂ)) * Ua r = 0 ∧
      delta1 n l Wa r = Ua r) :
    CoupledODE n l ν lam (fun s => Wb s - Wa s) (fun s => W1b s - Ua s) (fun s => Ub s - Ua s)
      (fun r => (ν : ℂ) * (2 * deltaHat n l Ua r - delta1Adj n l Ua r - delta1 n l Ua r))
      (fun r => -(((4 * (n : ℝ) ^ 2 * l / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) : ℝ) : ℂ) * Complex.I * Wa r)) := by
  intro r hr
  obtain ⟨b1,b2,b3⟩ := hc r hr
  obtain ⟨a1,a2⟩ := hs r hr
  simp only [Pi.zero_apply] at b1 b2
  have lap := lap_subtractProfile hub ha n l 1 hr
  have adj := adj_subtractProfile hb1 ha n l 1 hr
  have du := delta1_subtractProfile hub ha n l 1 hr
  have dw := delta1_subtractProfile hb hwa n l 1 hr
  have hone (f g : ℝ → ℂ) : subtractProfile f g 1 = (fun r => f r - g r) := by
    funext r; simp [subtractProfile]
  simp only [hone, one_mul] at lap adj du dw
  rw [lap, adj, du, dw]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination b1 - a1
  · linear_combination b2 - a1
  · exact congrArg₂ (· - ·) b3 a2.symm

/-- The first power of r is a nonzero regular profile. -/
lemma linear_profile_regular : IsRadialStrongZero (fun r => (r : ℂ)) := by
  refine ⟨by fun_prop, ?_, fun r _ => Complex.ofRealCLM.differentiableAt, Complex.ofReal_zero,
    Complex.ofRealCLM.contDiff.contDiffOn⟩
  exact (continuousOn_const (c := Complex.ofRealCLM (1 : ℝ))).congr
    (fun r _ => (Complex.ofRealCLM.hasDerivAt (x := r)).deriv)

end PipePoiseuille
