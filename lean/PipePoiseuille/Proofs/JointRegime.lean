-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.JointDefs

/-! The three larger-data regimes. With b ≥ k+1/2 the two mean bounds lose
only the indicated power of ν, including equality at the H¹ threshold. -/
@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set

structure JointRegime where
  a₀ : ℝ
  a₁ : ℝ
  f₀ : ℝ
  f₁ : ℝ
  k : ℝ
  b : ℝ
  cost : k = 1/2 + a₀/2 + 3*a₁/2
  gain₀ : k + f₀ - a₀ ≤ b
  gain₁ : k + f₁ - a₁ ≤ b
  small : k + 1/2 ≤ b
  large : 1 ≤ b
  low : a₀ ≤ 1
  high : 1 ≤ a₁

def roughViscous : JointRegime :=
  ⟨1, 5/3, 3/2, 13/6, 7/2, 4, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

def smoothViscous : JointRegime :=
  ⟨5/8, 5/4, 3/2, 13/6, 43/16, 173/48, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

def smoothFast : JointRegime :=
  ⟨5/8, 5/4, 33/16, 131/48, 43/16, 25/6, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The two estimates needed on every finite interval. The initial norm d
and the actual projected, weighted force are kept separate. -/
def JointLinear (p : JointRegime) (Lz ν σ D d : ℝ) (u : RealFlow) (Tmax : ℝ) : Prop :=
  ∀ T ∈ Ioo (0 : ℝ) Tmax,
    let H := lowForcingNorm Lz σ u T
    jointE0 Lz ν σ u T ≤ D * (ν ^ (-p.a₀) * d + ν ^ (-p.f₀) * H) ∧
    jointE1 Lz ν σ u T ≤ D * (ν ^ (-p.a₁) * d + ν ^ (-p.f₁) * H)

def jointSmall (C η : ℝ) : ℝ := min 1 (min (1 / (10 * C^5)) (η / (4 * C^3)))

lemma jointSmall_pos {C η : ℝ} (hc : 1 ≤ C) (he : 0 < η) : 0 < jointSmall C η := by
  have hc' : 0 < C := one_pos.trans_le hc
  unfold jointSmall
  positivity

lemma jointSmall_bounds {ν C η A : ℝ} {p : JointRegime}
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hc : 1 ≤ C) (he : 0 < η)
    (ha : A ≤ jointSmall C η * ν ^ p.b) :
    A ≤ ν ^ (p.k + 1/2) ∧ 10*C^5*A ≤ ν ^ p.b ∧ 2*C^3*A ≤ η*ν/2 := by
  have hc' : 0 < C := one_pos.trans_le hc
  have he₁ : jointSmall C η ≤ 1 := min_le_left _ _
  have he₂ : jointSmall C η ≤ 1 / (10 * C^5) := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : jointSmall C η ≤ η / (4 * C^3) := (min_le_right _ _).trans (min_le_right _ _)
  have hb := Real.rpow_nonneg hn.le p.b
  refine ⟨ha.trans ((mul_le_of_le_one_left hb he₁).trans
    (Real.rpow_le_rpow_of_exponent_ge hn hn1 p.small)), ?_, ?_⟩
  · have h := (le_div_iff₀' (by positivity : 0 < 10 * C^5)).mp he₂
    exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 10*C^5)).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left hb h)
  · have h := (le_div_iff₀' (by positivity : 0 < 4 * C^3)).mp he₃
    have hn' : ν ^ p.b ≤ ν := (Real.rpow_le_rpow_of_exponent_ge hn hn1 p.large).trans_eq
      (Real.rpow_one _)
    have h' := mul_le_mul h hn' hb he.le
    linarith only [h', mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*C^3)]

lemma joint_gain {ν D C d A H a f k b : ℝ}
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hc : 1 ≤ C) (hD : 0 ≤ D) (hDC : 2*D ≤ C)
    (ha : 0 ≤ A) (hd : d ≤ A) (hex : k + f - a ≤ b)
    (hsmall : 10*C^5*A ≤ ν ^ b) (hH : H ≤ 2 * (5*C^5 * ν ^ (-k) * A^2)) :
    D * (ν ^ (-a) * d + ν ^ (-f) * H) ≤ C * ν ^ (-a) * A := by
  have h₀ := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hn.le (-a))
  have h₁ : ν ^ (-f) * H ≤ ν ^ (-a) * A := by
    calc
      _ ≤ ν ^ (-f) * (2 * (5*C^5 * ν ^ (-k) * A^2)) := by gcongr
      _ = (ν ^ (-f) * ν ^ (-k)) * (10*C^5*A) * A := by ring
      _ ≤ (ν ^ (-f) * ν ^ (-k)) * ν ^ b * A := by gcongr
      _ ≤ ν ^ (-a) * A := by
        rw [← Real.rpow_add hn, ← Real.rpow_add hn]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hn hn1 (by linarith only [hex])) ha
  calc
    _ ≤ D * (ν ^ (-a) * A + ν ^ (-a) * A) := mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) hD
    _ = 2 * D * ν ^ (-a) * A := by ring
    _ ≤ _ := by gcongr

/-- The first four estimates concern the modes, the last two the total velocity. -/
def JointPoint (p : JointRegime) (Lz ν σ C d : ℝ) (u : RealFlow) (t : ℝ) : Prop :=
  normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-p.a₀) * Real.exp (-σ * t) * d ∧
  normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-p.a₁) * Real.exp (-σ * t) * d ∧
  normH1Disk (zeroModeHoriz Lz (u t)) ≤ C * Real.exp (-(c0Const * ν * t)) * d ∧
  normH1Disk (zeroModeAxial Lz (u t)) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c0Const * ν * t)) * d ∧
  normL2Pipe Lz (u t) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c0Const * ν * t)) * d ∧
  normH1Pipe Lz (u t) ≤ C * ν ^ (-p.a₁) * Real.exp (-(c0Const * ν * t)) * d

def JointUnique (Lz ν : ℝ) (u₀ : Space3 → Space3) (u : RealFlow) : Prop :=
  ∀ (u' : RealFlow) (P' : ℝ → Space3 → ℝ), (∀ T > 0, StrongCompetitor Lz ν u₀ T u' P') →
    ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x

end PipePoiseuille
