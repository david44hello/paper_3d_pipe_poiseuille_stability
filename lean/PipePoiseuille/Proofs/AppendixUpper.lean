-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.AppendixUpperOrbit
public import PipePoiseuille.Proofs.AppendixViscous
public import PipePoiseuille.Proofs.AppendixFastLinear

/-!
# The H¹ step of Appendix E for regular physical responses

The standalone estimate is AppendixUpper.stokes_energy_W. The theorems
viscous_H1 and fast_H1 use only its two lower estimates. Here we supply
these estimates from the half-line theorems for an orbit agreeing with
the physical fluctuation and signed weighted source on the observation
interval. Existence of such an orbit is separate.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace AppendixUpper
open MeasureTheory Set AppendixTest

variable {Lz : ℝ}

private lemma upper_constant (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    {C : ℝ} (hc : 1 ≤ C) : 1 ≤ 2 * Real.sqrt (stokesConst Lz hL HL) * C := by
  have hj : 1 ≤ Real.sqrt (stokesConst Lz hL HL) := by
    simpa using Real.sqrt_le_sqrt (stokesConst_ge_one Lz hL HL)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hj) hc

/-- Proposition E.1, upper estimate for the fluctuation of a regular response.
The assumptions on the continued orbit are those of appendix_viscous_L2. -/
theorem viscous_H1_orbit (cwz : CWZ2023Inputs) (hL : 0 < Lz)
    (HL : LinearInputs Lz hL) (reg : TransportRegularity Lz) :
    ∃ ν₀ C : ℝ, 0 < ν₀ ∧ ν₀ ≤ nu0Of cwz Lz ∧ 1 ≤ C ∧
      ∀ {ν T Tmax : ℝ}, 0 < ν → ν ≤ ν₀ → T ∈ Ioo (0 : ℝ) Tmax →
      ∀ {F u : RealFlow} {u₀ : Space3 → Space3} {P : ℝ → Space3 → ℝ}
        {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)},
      GeneralOn F Lz ν u₀ Tmax u P →
      ForcedOrbit Lz ν (c0Const * ν) T V U H → TruncatedSource Lz T H →
      (∀ b > (0 : ℝ), IntegrableOn (fun t => normGradL2Pipe Lz (U t) ^ 2) (Ioc 0 b)) →
      RepresentsOn Lz T U (fun t => fluctuation Lz (c0Const * ν) t (u t)) →
      RepresentsOn Lz T H (weightedForce Lz (c0Const * ν) F) →
      jointE1 Lz ν (c0Const * ν) u T ≤
        C * ν ^ (-(5/3:ℝ)) * viscousSize ν (normH1Pipe Lz u₀) ‖H‖ := by
  obtain ⟨ν₀,C,h₀,hv,hc,hlower⟩ := appendix_viscous_L2 cwz hL HL reg
  refine ⟨ν₀,_,h₀,hv,upper_constant hL HL hc,?_⟩
  intro ν T Tmax hn hn₀ ht F u u₀ P V U H hs ho htr hi hu hh
  have hn1 := hn₀.trans (hv.trans (nu0Of_pos_and_lt_one cwz hL HL).2.le)
  obtain ⟨hg,hw,he⟩ := hlower hn hn₀ ht.1 ho htr hi
  have hc₀ := zero_le_one.trans hc
  have hd : viscousSize ν ‖V 0‖ ‖H‖ ≤ viscousSize ν (normH1Pipe Lz u₀) ‖H‖ :=
    add_le_add (initial_of_slices hL hs ht ho hu) le_rfl
  have h := (he 0 le_rfl).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  obtain ⟨hf,ha⟩ := force_of_slices hh
  refine viscous_H1 hL HL hn hn1 hs ht hf hc ha ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (gradient_of_slices hL hs ht hu hg) (Real.sqrt_nonneg _)).trans
      ((le_add_of_nonneg_left (norm_nonneg (V 0))).trans
        ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans h))
  · exact (moment_of_slices hu hw).trans ((le_add_of_nonneg_left
      (add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg))).trans h)

/-- Lemma E.5, upper estimate for a regular physical response. The gradient
comes from appendix_fast_linear and the radial bound from appendix_fast_time. -/
theorem fast_H1_orbit (cwz : CWZ2023Inputs) (hL : 0 < Lz) (HL : LinearInputs Lz hL) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ν T Tmax : ℝ}, 0 < ν → ν ≤ nu0Of cwz Lz → T ∈ Ioo (0 : ℝ) Tmax →
      ∀ {F u : RealFlow} {u₀ : Space3 → Space3} {P : ℝ → Space3 → ℝ}
        {V : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)},
      GeneralOn F Lz ν u₀ Tmax u P →
      ForcedOrbit Lz ν (muOf cwz Lz ν) T V U H →
      (∀ b > (0 : ℝ), IntegrableOn (fun t => normGradL2Pipe Lz (U t) ^ 2) (Ioc 0 b)) →
      RepresentsOn Lz T U (fun t => fluctuation Lz (muOf cwz Lz ν) t (u t)) →
      RepresentsOn Lz T H (weightedForce Lz (muOf cwz Lz ν) F) →
      jointE1 Lz ν (muOf cwz Lz ν) u T ≤
        C * ν ^ (-(131/48:ℝ)) * (normH1Pipe Lz u₀ + ‖H‖) := by
  obtain ⟨C,hc,hlower⟩ := appendix_fast_linear cwz hL HL
  obtain ⟨D,_,htime⟩ := appendix_fast_time cwz hL HL
  have hk := hc.trans (le_max_left C D)
  refine ⟨_,upper_constant hL HL hk,?_⟩
  intro ν T Tmax hn hv ht F u u₀ P V U H hs ho hi hu hh
  obtain ⟨_,hg,he⟩ := hlower hn hv ht.1 ho hi
  obtain ⟨_,R,Z,hr,hrz⟩ := htime hn hv ho
  obtain ⟨hf,ha⟩ := force_of_slices hh
  have hd := add_le_add (initial_of_slices hL hs ht ho hu) (le_refl ‖H‖)
  have hsize (K : ℝ) (hl : K ≤ max C D) :
      K * ν ^ (-(33/16:ℝ)) * (‖V 0‖ + ‖H‖) ≤
      max C D * ν ^ (-(33/16:ℝ)) * (normH1Pipe Lz u₀ + ‖H‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity)) hd (by positivity)
      (mul_nonneg (zero_le_one.trans hk) (by positivity))
  refine fast_H1 cwz hL HL hn hv hs ht hf hk ha ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (gradient_of_slices hL hs ht hu hg) (Real.sqrt_nonneg _)).trans
      ((le_add_of_nonneg_left (norm_nonneg (V 0))).trans
        ((he 0 le_rfl).trans (hsize C (le_max_left _ _))))
  · have hr' : ∀ᵐ t : ℝ, ∀ᵐ x ∂pipeMeasure Lz, R t x = compR_C (U t) x :=
      hr.mono fun _ h => h.mono fun _ hx => hx.1
    exact (moment_of_radial hL hs ht hu hr').trans ((le_add_of_nonneg_right (norm_nonneg Z)).trans
      (hrz.trans (hsize D (le_max_right _ _))))

/-- Standalone estimate with an L² representative of the entire weighted
forcing. Its mean need not vanish. Only agreement on the observation
interval is required and the right side uses its global time norm. -/
theorem stokes_energy_physical {F u : RealFlow} {ν σ T Tmax : ℝ} {u₀ : Space3 → Space3}
    {P : ℝ → Space3 → ℝ} {g : TimeL2 (PipeSlice Lz)}
    (hL : 0 < Lz) (HL : LinearInputs Lz hL)
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hσ : σ ∈ Icc (0 : ℝ) (1/2))
    (hs : GeneralOn F Lz ν u₀ Tmax u P) (ht : T ∈ Ioo (0 : ℝ) Tmax)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∀ᵐ x ∂pipeMeasure Lz, g t x = -Real.exp (σ * t) • F t x) :
    jointE1 Lz ν σ u T ^ 2 ≤ stokesConst Lz hL HL *
      (normH1Pipe Lz u₀ ^ 2 + ν ^ (-(1/3:ℝ)) * gradTimeL2 Lz σ u T ^ 2 +
        ν⁻¹ * WtimeL2 Lz σ u T ^ 2 + ν⁻¹ * ‖g‖ ^ 2) := by
  have hh : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      normL2Pipe Lz (weightedForce Lz σ F t) ≤ ‖g t‖ := by
    filter_upwards [hg] with t he
    rw [weightedForce_eq, pipe_norm_ae he]
    exact (nonZeroAxialR_memLp_and_norm_le hL ((Lp.memLp (g t)).ae_eq he)).2
  have he := stokes_energy_W_bound hL HL hn hn1 hσ hs ht
    (fluctuation_W_memLp (μ := σ) hL hs ht.2) ((Lp.memLp g).norm.restrict _)
    (ae_of_all _ fun _ => le_rfl) hh
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ localNorm T g from ENNReal.toReal_nonneg) (localNorm_le T g) 2)
    (inv_nonneg.mpr hn.le))) (zero_le_one.trans (stokesConst_ge_one Lz hL HL)))

end AppendixUpper
end PipePoiseuille
