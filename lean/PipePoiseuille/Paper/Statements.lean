-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Background
public import PipePoiseuille.Defs.All
public import PipePoiseuille.Defs.Representatives
public import PipePoiseuille.Defs.Semigroup
public import PipePoiseuille.Defs.Dissipation
import PipePoiseuille.Proofs.Dissipation
import PipePoiseuille.Proofs.WeakRepresentatives
import PipePoiseuille.Proofs.Theorem11Main
import PipePoiseuille.Proofs.Theorem12
import PipePoiseuille.Proofs.Theorem13
public import PipePoiseuille.Proofs.JointAssembly
public import PipePoiseuille.Proofs.TransportConclusion

/-!
# Main Theorems (Compared in `RegistryChallenge.lean`)

Under the stated radial and PDE background hypotheses, this file derives all five main
theorems of *Laminar 3D Periodic Pipe Flow Resists Turbulence Below a Power-Law Threshold at
High Reynolds Number* with no paper-specific nonlinear estimates assumed:
- `theorem_1_1` (`thm:linear`): Quantitative uniform resolvent and enhanced-dissipation semigroup bounds.
- `theorem_1_2` (`thm:main`): `H³` nonlinear stability with transition threshold `β = 135/32`.
- `theorem_1_3` (`thm:H1`): Pure-`H¹` nonlinear stability with transition threshold `β = 45/8`.
- `theorem_1_4` and `theorem_1_5` give the larger data ranges in Appendix E.
-/

@[expose] public section

namespace PipePoiseuille

/-- **Theorem 1.1** (`thm:linear`, Quantitative resolvent and enhanced-dissipation semigroup bounds):
    There exists a universal constant `c_* > 0` (independent of `L_z` and `ν`) such that for every
    axial period `L_z > 0` (under `CWZ2023Inputs` and `LinearBackground L_z`), there exist
    `ν₀ = ν₀(L_z) ∈ (0, 1)` and `C = C(L_z) > 0` such that for all `ν ∈ (0, ν₀]` and
    `μ = c_* (ν / L_z)^{1/2}`:
    (i) for `Re s ≥ -μ` and `f ∈ H²(Ω_L)` with `P₀ f = 0`, the unique solution `u = (s - L_ν|_H)⁻¹ ℙ f`
    satisfies eqs. (1.3)--(1.5) (`ν^{-5/8}`, `ν^{-27/32}`, bilinear `ν^{-5/4}`, `∂_z` `ν^{-17/16}`);
    (ii) for `Re s ≥ -μ` and `g ∈ H`, `u = (s - L_ν|_H)⁻¹ g` satisfies eq. (1.6)
    (`ν^{-33/16}`, `ν^{-37/16}`), and the unique evolution on `H` satisfies eq. (1.7)
    (`‖e^{t L_ν} u_in‖_{L²} ≤ C ν^{-33/16} e^{-μ t} ‖u_in‖_{L²}`). The operator statement includes the Laplace representation on the closed half-plane. -/
theorem theorem_1_1 (hCWZ : CWZ2023Inputs) :
    ∃ cStar : ℝ, 0 < cStar ∧
      ∀ (Lz : ℝ) (hLz : 0 < Lz) (_lin : LinearBackground Lz),
        ∃ ν0 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            (∀ (s : ℂ) (f : Space3 → Space3C), -μ ≤ s.re → InH2Pipe Lz f →
              (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
              ∃ u : Space3 → Space3C, IsResolventSol Lz ν s f u ∧
                (∀ u' : Space3 → Space3C, IsResolventSol Lz ν s f u' → ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                (∀ u' : Space3 → Space3C, SobolevResolvent Lz ν s f u' →
                  ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                normL2Pipe Lz (compR_C u) ≤ C * ν ^ (-(5 / 8 : ℝ)) * normH2Pipe Lz f ∧
                normL2Pipe Lz u ≤ C * ν ^ (-(27 / 32 : ℝ)) * normH2Pipe Lz f ∧
                Summable (fun p : ℤ × ℤ => if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ∧
                (∑' p : ℤ × ℤ, if p.2 = 0 then 0 else radL2Norm (modeHatR Lz u p.1 p.2) * radL2Norm (modeHatZ Lz u p.1 p.2)) ≤
                  C * ν ^ (-(5 / 4 : ℝ)) * normH2Pipe Lz f ^ 2 ∧
                normL2Pipe Lz (weakDerivPipe Lz 2 (compR_C u)) + normL2Pipe Lz (weakDerivPipe Lz 2 (compZ_C u)) ≤
                  C * ν ^ (-(17 / 16 : ℝ)) * normH2Pipe Lz f) ∧
            (∀ (s : ℂ) (g : Space3 → Space3C), -μ ≤ s.re → InHPipeC Lz g →
              ∃ u : Space3 → Space3C, IsResolventSol Lz ν s g u ∧
                (∀ u' : Space3 → Space3C, IsResolventSol Lz ν s g u' → ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                (∀ u' : Space3 → Space3C, SobolevResolvent Lz ν s g u' →
                  ∀ᵐ x ∂pipeMeasure Lz, u' x = u x) ∧
                normL2Pipe Lz (compR_C u) + normL2Pipe Lz (compZ_C u) ≤ C * ν ^ (-(33 / 16 : ℝ)) * normL2Pipe Lz g ∧
                normL2Pipe Lz u ≤ C * ν ^ (-(37 / 16 : ℝ)) * normL2Pipe Lz g) ∧
            (∀ (u_in : Space3 → Space3C), InHPipeC Lz u_in →
              ∃ u : ℝ → Space3 → Space3C, IsSemigroupSol Lz ν u_in u ∧
                (∀ v : ℝ → Space3 → Space3C, IsSemigroupSol Lz ν u_in v →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, v t x = u t x) ∧
                ∀ t : ℝ, 0 ≤ t → normL2Pipe Lz (u t) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normL2Pipe Lz u_in) ∧
            SemigroupBound Lz ν μ C ∧ DissipationBound Lz ν μ C :=
  by
    refine ⟨cStarOf hCWZ,cStarOf_pos hCWZ,?_⟩
    intro Lz hLz lin
    let pde := lin.inputs hLz
    obtain ⟨C,hC₁,hbody⟩ := theorem_1_1_at_cStar hCWZ Lz hLz pde
    obtain ⟨h₀,h₁⟩ := nu0Of_pos_and_lt_one hCWZ hLz pde
    have hC := zero_lt_one.trans_le hC₁
    refine ⟨nu0Of hCWZ Lz,C,h₀,h₁,hC,?_⟩
    intro ν hn hν μ
    obtain ⟨hA,hB,hS⟩ := hbody ν hn hν
    refine ⟨?_,?_,?_,?_⟩
    · intro s f hs hf hmean
      obtain ⟨⟨u,hu,huniq⟩,hest⟩ := hA s f hs hf hmean
      obtain ⟨b₁,b₂,b₃,b₄,b₅,_⟩ := hest u hu
      exact ⟨u,hu,huniq,fun _ hv => sobolev_unique pde hn hf.1.1 hmean huniq hv,b₁,b₂,b₃,b₄,b₅⟩
    · intro s g hs hg
      obtain ⟨⟨u,hu,huniq⟩,hest⟩ := hB s g hs hg
      exact ⟨u,hu,huniq,fun _ hv => sobolev_unique pde hn hg.1.1 hg.2 huniq hv,hest u hu⟩
    · intro u₀ hi
      obtain ⟨u,hu,hdec⟩ := hS u₀ hi
      exact ⟨u,hu,fun v hv => orbit_unique (orbit_energy hLz) (difference_orbit hLz) hn hi hv hu,hdec⟩
    have hμ : 0 < μ := mul_pos (cStarOf_pos _) (Real.rpow_pos_of_pos (div_pos hn hLz) _)
    have hμ' : μ ≤ 1/2 :=
      (nu0_properties hCWZ hLz pde hn hν (l := 2 * Real.pi / Lz)
        (by rw [abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hLz)])).2.2.1
    have hctrl : ResolventControl Lz ν μ C := fun s g v hs hg hv => (hB s g hs hg).2 v hv
    exact ⟨semigroup_bound pde hn hμ hμ' hC hctrl hS,orbit_dissipation pde hn hμ hμ' hctrl⟩

/-- **Theorem 1.2** (`thm:main`, Nonlinear stability and transition threshold in `H³`):
    There exist universal constants `c_* > 0` and `c₀ ∈ (0, λ₁(D)/4)` such that for every
    `L_z > 0` (under `CWZ2023Inputs` and `LinearBackground L_z`, `LocalExistence L_z`), there exist `ν₀ ∈ (0, 1)`,
    `ε₀ > 0`, and `C > 0` such that whenever `ν ∈ (0, ν₀]` and `u_in ∈ H³(Ω_L) ∩ H¹_{0,σ}(Ω_L)`
    satisfies `‖u_in‖_{H³} ≤ ε₀ ν^{135/32}`, the perturbed 3D pipe Navier--Stokes system (1.2)
    admits a unique global strong `H²/H³` solution (smooth for `t > 0`) obeying (1.9)--(1.11) with 2C for the comparison of the two right-hand sides. -/
theorem theorem_1_2 (hCWZ : CWZ2023Inputs) :
    ∃ cStar c0 : ℝ, 0 < cStar ∧ 0 < c0 ∧ c0 = 1/4 ∧ c0 < (1/4 : ℝ) * lambda1Disk ∧
      ∀ (Lz : ℝ) (hLz : 0 < Lz) (_lin : LinearBackground Lz) (_loc : LocalExistence Lz),
        ∃ ν0 ε0 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < ε0 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            ∀ u_in : Space3 → Space3, InH3Pipe Lz u_in → InH10SigmaPipeR Lz u_in →
              normH3Pipe Lz u_in ≤ ε0 * ν ^ (135 / 32 : ℝ) →
              ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
                IsGlobalH3StrongPertNSSol Lz ν u_in u P ∧
                (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
                  (∀ T > 0, StrongCompetitor Lz ν u_in T u' P') →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
                (∀ t : ℝ, 0 ≤ t →
                  normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH1Disk (zeroModeHoriz Lz (u t)) ≤ C * Real.exp (-(c0 * ν * t)) * normH3Pipe Lz u_in ∧
                  normH2Disk (zeroModeAxial Lz (u t)) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c0 * ν * t)) * normH3Pipe Lz u_in ∧
                  normLinfPipe Lz (u t) ≤ C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c0 * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * normH3Pipe Lz u_in ∧
                  C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c0 * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) *
                    normH3Pipe Lz u_in ≤ (2 * C) * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c0 * ν * t)) ∧
                  normLinfPipe Lz (u t) ≤ C * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c0 * ν * t))) := by
  obtain ⟨c,d,_,hd₀,hc,hd,h⟩ := theorem_1_2_proof hCWZ
  exact ⟨c,d,hc,hd,hd₀,by linarith only [hd₀, lambda1_disk_gt],
    fun L hL lin loc => (h L hL ⟨lin.inputs hL, localTheoryOfExistence hL loc⟩).2⟩

/-- **Theorem 1.3** (`thm:H1`, Pure-`H¹` nonlinear stability and transition threshold):
    There exist universal constants `c_* > 0` and `c₀ ∈ (0, λ₁(D)/4)` such that for every
    `L_z > 0` (under `CWZ2023Inputs` and `LinearBackground L_z`, `LocalExistence L_z`), there exist `ν₀ ∈ (0, 1)`,
    `ε₁ > 0`, and `C > 0` such that whenever `ν ∈ (0, ν₀]` and `u_in ∈ H¹_{0,σ}(Ω_L)`
    satisfies `‖u_in‖_{H¹} ≤ ε₁ ν^{45/8}`, the perturbed 3D pipe Navier--Stokes system (1.2)
    admits a unique global strong solution (smooth for `t > 0`) obeying the decay bounds of
    Theorem 1.3 (`ν^{-33/16}`, `ν^{-131/48}`, `ν^{-1/2}`, `ν^{-3/2}`). -/
theorem theorem_1_3 (hCWZ : CWZ2023Inputs) :
    ∃ cStar c0 : ℝ, 0 < cStar ∧ 0 < c0 ∧ c0 = 1/4 ∧ c0 < (1/4 : ℝ) * lambda1Disk ∧
      ∀ (Lz : ℝ) (hLz : 0 < Lz) (_lin : LinearBackground Lz) (_loc : LocalExistence Lz),
        ∃ ν0 ε1 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < ε1 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            ∀ u_in : Space3 → Space3, InH10SigmaPipeR Lz u_in →
              normH1Pipe Lz u_in ≤ ε1 * ν ^ (45 / 8 : ℝ) →
              ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
                IsGlobalStrongPertNSSol Lz ν u_in u P ∧
                (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
                  (∀ T > 0, StrongCompetitor Lz ν u_in T u' P') →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
                (∀ t : ℝ, 0 ≤ t →
                  normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normH1Pipe Lz u_in ∧
                  normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(131 / 48 : ℝ)) * Real.exp (-μ * t) * normH1Pipe Lz u_in ∧
                  normH1Disk (zeroModeHoriz Lz (u t)) ≤ C * ν ^ (-(1 / 2 : ℝ)) * Real.exp (-(c0 * ν * t)) * normH1Pipe Lz u_in ∧
                  normH1Disk (zeroModeAxial Lz (u t)) ≤ C * ν ^ (-(3 / 2 : ℝ)) * Real.exp (-(c0 * ν * t)) * normH1Pipe Lz u_in) := by
  obtain ⟨c,d,hd₀,hc,hd,h⟩ := theorem_1_3_proof hCWZ
  exact ⟨c,d,hc,hd,hd₀,by linarith only [hd₀, lambda1_disk_gt],
    fun L hL lin loc => (h L hL ⟨lin.inputs hL, localTheoryOfExistence hL loc⟩).2⟩

open MeasureTheory

/-- **Theorem 1.4** (`thm:stability`). Given the radial and linear hypotheses,
    local strong-solution theory and qualitative existence for transported Stokes,
    the H¹ radius ε₂ν⁴ suffices at each fixed period. -/
theorem theorem_1_4 (cwz : CWZ2023Inputs) :
    ∃ c : ℝ, 0 < c ∧ c = 1/4 ∧
      ∀ (Lz : ℝ) (hL : 0 < Lz) (_lin : LinearBackground Lz)
        (_loc : LocalExistence Lz) (_tr : TransportRegularity Lz),
        ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
        ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
        ∀ u₀ : Space3 → Space3, InH10SigmaPipeR Lz u₀ →
          normH1Pipe Lz u₀ ≤ ε * ν ^ (4 : ℕ) →
          ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
            (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
              (∀ T > 0, StrongCompetitor Lz ν u₀ T u' P') →
              ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧ ∀ t ≥ 0,
            normL2Pipe Lz (u t) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c*ν*t)) * normH1Pipe Lz u₀ ∧
            normH1Pipe Lz (u t) ≤ C * ν ^ (-(5/3 : ℝ)) * Real.exp (-(c*ν*t)) * normH1Pipe Lz u₀ := by
  refine ⟨1/4, by norm_num, rfl, ?_⟩
  intro Lz hL lin hex tr
  let HL := lin.inputs hL
  let loc := localTheoryOfExistence hL hex
  have hc : c0Const = 1/4 := by
    unfold c0Const; rw [min_eq_right (by linarith only [lambda1_disk_gt])]; ring
  have hd := (viscous_transfers cwz hL HL (two_factors cwz hL HL tr)).1
  have result := rough_reduction hL HL loc hd
  rw [hc] at result
  exact result

/-- **Theorem 1.5** (`thm:smooth`). Under the hypotheses of Theorem 1.4
    and qualitative regularity of the homogeneous linear flow, H³ data
    of order ν^(173/48) give viscous decay. At order ν^(25/6) the very
    same solution has enhanced decay of the nonzero axial modes.
    The same two rate constants also work in Theorem 1.2. -/
theorem theorem_1_5 (cwz : CWZ2023Inputs) :
    ∃ cStar c₀ : ℝ, 0 < cStar ∧ 0 < c₀ ∧ c₀ = 1/4 ∧ c₀ < (1/4 : ℝ) * lambda1Disk ∧
      (∀ (Lz : ℝ) (hLz : 0 < Lz) (_lin : LinearBackground Lz) (_loc : LocalExistence Lz),
        ∃ ν0 ε0 C : ℝ, 0 < ν0 ∧ ν0 < 1 ∧ 0 < ε0 ∧ 0 < C ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν0 →
            let μ := cStar * (ν / Lz) ^ (1 / 2 : ℝ)
            ∀ u_in : Space3 → Space3, InH3Pipe Lz u_in → InH10SigmaPipeR Lz u_in →
              normH3Pipe Lz u_in ≤ ε0 * ν ^ (135 / 32 : ℝ) →
              ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ),
                IsGlobalH3StrongPertNSSol Lz ν u_in u P ∧
                (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
                  (∀ T > 0, StrongCompetitor Lz ν u_in T u' P') →
                  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
                (∀ t : ℝ, 0 ≤ t →
                  normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(5 / 4 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH2Pipe Lz (nonZeroAxialR Lz (u t)) ≤ C * ν ^ (-(33 / 16 : ℝ)) * Real.exp (-μ * t) * normH3Pipe Lz u_in ∧
                  normH1Disk (zeroModeHoriz Lz (u t)) ≤ C * Real.exp (-(c₀ * ν * t)) * normH3Pipe Lz u_in ∧
                  normH2Disk (zeroModeAxial Lz (u t)) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c₀ * ν * t)) * normH3Pipe Lz u_in ∧
                  normLinfPipe Lz (u t) ≤ C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c₀ * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) * normH3Pipe Lz u_in ∧
                  C * (ν ^ (-(1 : ℝ)) * Real.exp (-(c₀ * ν * t)) + ν ^ (-(53 / 32 : ℝ)) * Real.exp (-μ * t)) *
                    normH3Pipe Lz u_in ≤ (2 * C) * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c₀ * ν * t)) ∧
                  normLinfPipe Lz (u t) ≤ C * ε0 * ν ^ (41 / 16 : ℝ) * Real.exp (-(c₀ * ν * t)))) ∧
      ∀ (Lz : ℝ) (hL : 0 < Lz) (_lin : LinearBackground Lz)
        (_loc : LocalExistence Lz) (_tr : TransportRegularity Lz) (_reg : LinearRegularity Lz),
        ∃ ν₀ ε C : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧ 0 < ε ∧ 0 < C ∧
        ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
        let μ := cStar * (ν/Lz) ^ (1/2 : ℝ)
        ∀ u₀ : Space3 → Space3, InH3Pipe Lz u₀ → InH10SigmaPipeR Lz u₀ →
          normH3Pipe Lz u₀ ≤ ε * ν ^ (173/48 : ℝ) →
          ∃ (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ), IsGlobalStrongPertNSSol Lz ν u₀ u P ∧
            (∀ (u' : ℝ → Space3 → Space3) (P' : ℝ → Space3 → ℝ),
              (∀ T > 0, StrongCompetitor Lz ν u₀ T u' P') →
              ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂pipeMeasure Lz, u' t x = u t x) ∧
            (∀ t ≥ 0,
              normL2Pipe Lz (u t) ≤ C * ν ^ (-(1 : ℝ)) * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀ ∧
              normH1Pipe Lz (u t) ≤ C * ν ^ (-(5/4 : ℝ)) * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀) ∧
            (normH3Pipe Lz u₀ ≤ ε * ν ^ (25/6 : ℝ) → ∀ t ≥ 0,
              normL2Pipe Lz (nonZeroAxialR Lz (u t)) ≤
                C * ν ^ (-(5/8 : ℝ)) * Real.exp (-μ*t) * normH3Pipe Lz u₀ ∧
              normH1Pipe Lz (nonZeroAxialR Lz (u t)) ≤
                C * ν ^ (-(5/4 : ℝ)) * Real.exp (-μ*t) * normH3Pipe Lz u₀ ∧
              normH1Disk (zeroModeHoriz Lz (u t)) ≤
                C * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀ ∧
              normH1Disk (zeroModeAxial Lz (u t)) ≤
                C * ν ^ (-(1 : ℝ)) * Real.exp (-(c₀*ν*t)) * normH3Pipe Lz u₀) := by
  obtain ⟨_,_,rfl,rfl,_,_,h₁₂⟩ := theorem_1_2_proof cwz
  refine ⟨cStarOf cwz, 1/4, cStarOf_pos cwz, by norm_num, rfl,
    by linarith only [lambda1_disk_gt],
    fun L hL lin loc => (h₁₂ L hL ⟨lin.inputs hL, localTheoryOfExistence hL loc⟩).2, ?_⟩
  intro Lz hL lin hex tr reg
  let HL := lin.inputs hL
  let loc := localTheoryOfExistence hL hex
  have hc : c0Const = 1/4 := by
    unfold c0Const; rw [min_eq_right (by linarith only [lambda1_disk_gt])]; ring
  have hd := (viscous_transfers cwz hL HL (two_factors cwz hL HL tr)).2 reg
  have result := smooth_reduction hL HL loc hd
  rw [hc] at result
  exact result

end PipePoiseuille
