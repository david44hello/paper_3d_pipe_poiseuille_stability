-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.Theorem11
public import PipePoiseuille.Proofs.ComponentBound
public import PipePoiseuille.Proofs.ResolventMix

/-!
# Density transfer for the mode estimates in Theorem 1.1

Only smooth forcing enters the radial differential equations. We pass the
bounds to the given data using the qualitative bounded inverse at a fixed
spectral parameter. Its norm disappears in the limit.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille

open MeasureTheory Filter Topology

private lemma resolvent_approximation (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : LinearInputs Lz hLz) {ν : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz)
    {s : ℂ} (hs : -muOf hCWZ Lz ν ≤ s.re) {f u : Space3 → Space3C}
    (hf : MemLp f 2 (pipeMeasure Lz)) (hsol : IsResolventSol Lz ν s f u)
    (hax : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) (n k : ℤ) :
    ∃ F V : ℕ → Space3 → Space3C,
      (∀ j, IsSmoothPeriodicPipe Lz (F j) ∧ InH2Pipe Lz (F j) ∧
        (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (F j) x = 0) ∧ IsResolventSol Lz ν s (F j) (V j)) ∧
      Tendsto (fun j => modeNormL2 Lz (F j) n k) atTop (𝓝 (modeNormL2 Lz f n k)) ∧
      (InH1Pipe Lz f → Tendsto (fun j => modeNormH1 Lz (F j) n k) atTop (𝓝 (modeNormH1 Lz f n k))) ∧
      (InH2Pipe Lz f → Tendsto (fun j => modeNormH2 Lz (F j) n k) atTop (𝓝 (modeNormH2 Lz f n k))) ∧
      ∀ m ∈ ({modeHatR, modeHatTheta, modeHatZ} : Set _),
        Tendsto (fun j => radL2Norm (m Lz (V j) n k)) atTop (𝓝 (radL2Norm (m Lz u n k))) := by
  have hμ : 0 < muOf hCWZ Lz ν :=
    mul_pos (cStarOf_pos _) (Real.rpow_pos_of_pos (div_pos hν0 hLz) _)
  have hker := lemma_3_4_spectral_margin hCWZ hLz hPDE hν0 hν s (by linarith only [hs, hμ])
  obtain ⟨F, hF, hlim, hfreq⟩ := hPDE.smooth_modal f hf hax
  obtain ⟨B, _, hB⟩ := hPDE.fixed_bound hν0 s hker
  choose V hV using fun j => (hB (F j) (hF j).2.1.1.1 (hF j).2.2).1
  obtain ⟨h0, h1, h2⟩ := hfreq n k
  refine ⟨F, V, fun j => ⟨(hF j).1, (hF j).2.1, (hF j).2.2, hV j⟩, h0, h1, h2, ?_⟩
  intro m hm
  obtain ⟨K, _, _, st⟩ := hPDE.modal_stokes
  obtain ⟨D, hD0, hD⟩ := component_bound hLz hPDE hν0 hker
  have hbound (f₁ f₂ v₁ v₂) (h₁ : IsResolventSol Lz ν s f₁ v₁)
      (h₂ : IsResolventSol Lz ν s f₂ v₂)
      (hm₁ : MemLp f₁ 2 (pipeMeasure Lz)) (hm₂ : MemLp f₂ 2 (pipeMeasure Lz))
      (ha₁ : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f₁ x = 0)
      (ha₂ : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f₂ x = 0) :
      radL2Norm (m Lz v₁ n k) ≤ D * (B * normL2Pipe Lz (f₁ - f₂)) + radL2Norm (m Lz v₂ n k) := by
    have hd := h₁.sub hLz h₂
    have hax' : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz (f₁-f₂) x = 0 := by
      filter_upwards [axial_mix hm₁ hm₂ 1 (-1),ha₁,ha₂] with x hx hy hz
      simpa only [neg_smul,one_smul,← sub_eq_add_neg,hy,hz,sub_zero] using hx
    have htri := st.triangle v₁ (v₁ - v₂) h₁.2.1 hd.2.1 n k m hm
    rw [sub_sub_cancel] at htri
    exact htri.trans (add_le_add ((hD _ hd.2.1 n k m hm).trans
      (mul_le_mul_of_nonneg_left ((hB _ (hm₁.sub hm₂) hax').2 _ hd) hD0.le)) le_rfl)
  have he : Tendsto (fun j => D * (B * normL2Pipe Lz (F j - f))) atTop (𝓝 0) := by
    simpa using (hlim.const_mul B).const_mul D
  have hc := tendsto_const_nhds (x := radL2Norm (m Lz u n k)) (f := (atTop : Filter ℕ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun j => radL2Norm (m Lz u n k) - D * (B * normL2Pipe Lz (F j - f))) atTop _
      from by simpa using hc.sub he)
    (show Tendsto (fun j => D * (B * normL2Pipe Lz (F j - f)) + radL2Norm (m Lz u n k)) atTop _
      from by simpa using he.add hc)
  · intro j
    have h := hbound _ _ _ _ hsol (hV j) hf (hF j).2.1.1.1 hax (hF j).2.2
    have heq : normL2Pipe Lz (f - F j) = normL2Pipe Lz (F j - f) := by
      unfold normL2Pipe normLpPipe
      rw [eLpNorm_sub_comm]
    rw [heq] at h
    linarith only [h]
  · exact fun j => hbound _ _ _ _ (hV j) hsol (hF j).2.1.1.1 hf (hF j).2.2 hax

lemma nonaxi_box_mode_bounds (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : LinearInputs Lz hLz) {ν : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz)
    {s : ℂ} (hs : -muOf hCWZ Lz ν ≤ s.re) {f u : Space3 → Space3C}
    (hfH2 : InH2Pipe Lz f) (hsol : IsResolventSol Lz ν s f u) (hax : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0)
    {n k : ℤ} (hn : n ≠ 0) (hk : k ≠ 0)
    (hbox : ν * modeKappa n (axialWave Lz k) ^ 2 < 4) :
    let l := axialWave Lz k
    let fH2 := modeNormH2 Lz f n k
    let C_box := (4 * hPDE.C_pde) * (hCWZ.C_cwz * max 1 ((2 * Real.pi / Lz) ^ (-(1 : ℝ))) +
      (Real.sqrt 2 * hCWZ.C_cwz + 2 * hCWZ.C_cwz ^ 2) * hCWZ.C_cwz ^ 2 * (16 * max 1 ((2 * Real.pi / Lz) ^ (-(1 : ℝ)))))
    radL2Norm (modeHatR Lz u n k) ≤
      (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / (|(n : ℝ)| * Real.sqrt ((n : ℝ) ^ 2 + l ^ 2))) * fH2 ∧
    radL2Norm (modeHatZ Lz u n k) ≤
      (2 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |l|) * fH2 ∧
    radL2Norm (modeHatTheta Lz u n k) ≤
      (3 * C_box) * ν ^ (-(5 / 8 : ℝ)) * ((|(n : ℝ)| ^ (1 / 4 : ℝ) + |l| ^ (7 / 8 : ℝ)) / |(n : ℝ)|) * fH2 := by
  intro l fH2 C_box
  obtain ⟨F, V, hV, _, _, hF, hlim⟩ :=
    resolvent_approximation hCWZ hLz hPDE hν0 hν hs hfH2.1.1 hsol hax n k
  have hbd (j : ℕ) := nonaxi_box_mode_bounds_smooth hCWZ hLz hPDE hν0 hν hs
    (hV j).1 (hV j).2.1 (hV j).2.2.2 (hV j).2.2.1 hn hk hbox
  exact ⟨le_of_tendsto_of_tendsto (hlim modeHatR (by simp)) ((hF hfH2).const_mul _)
      (Eventually.of_forall fun j => (hbd j).1),
    le_of_tendsto_of_tendsto (hlim modeHatZ (by simp)) ((hF hfH2).const_mul _)
      (Eventually.of_forall fun j => (hbd j).2.1),
    le_of_tendsto_of_tendsto (hlim modeHatTheta (by simp)) ((hF hfH2).const_mul _)
      (Eventually.of_forall fun j => (hbd j).2.2)⟩

lemma axi_mode_bounds (hCWZ : CWZ2023Inputs) {Lz : ℝ} (hLz : 0 < Lz)
    (hPDE : LinearInputs Lz hLz) {ν : ℝ} (hν0 : 0 < ν) (hν : ν ≤ nu0Of hCWZ Lz)
    {s : ℂ} (hs : -muOf hCWZ Lz ν ≤ s.re) {f u : Space3 → Space3C}
    (hf : MemLp f 2 (pipeMeasure Lz)) (hsol : IsResolventSol Lz ν s f u) (hax : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0)
    {k : ℤ} (hk : k ≠ 0) :
    let l := axialWave Lz k
    let C_l := max (1 : ℝ) ((2 * Real.pi / Lz) ^ (-(1 : ℝ)))
    let C_axi := 2 * hPDE.C_pde * (hCWZ.C_cwz * C_l +
      4 * (8 * hCWZ.C_cwz ^ 2 * max 1 hCWZ.c8⁻¹) * hCWZ.C_cwz * C_l)
    radL2Norm (modeHatTheta Lz u 0 k) ≤ (hCWZ.C_cwz * C_l) * ν ^ (-(1 / 2 : ℝ)) * modeNormL2 Lz f 0 k ∧
    (InH1Pipe Lz f →
      |l| * (radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k)) ≤
        C_axi * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k ∧
      radL2Norm (modeHatR Lz u 0 k) + radL2Norm (modeHatZ Lz u 0 k) ≤
        (C_l * C_axi) * ν ^ (-(5 / 8 : ℝ)) * modeNormH1 Lz f 0 k) := by
  intro l C_l C_axi
  obtain ⟨F, V, hV, h0, h1, _, hlim⟩ :=
    resolvent_approximation hCWZ hLz hPDE hν0 hν hs hf hsol hax 0 k
  have hbd (j : ℕ) := axi_mode_bounds_smooth hCWZ hLz hPDE hν0 hν hs
    (hV j).1 (hV j).2.2.2 (hV j).2.2.1 hk
  refine ⟨le_of_tendsto_of_tendsto (hlim modeHatTheta (by simp)) (h0.const_mul _)
    (Eventually.of_forall fun j => (hbd j).1), ?_⟩
  intro hf1
  have hrz := (hlim modeHatR (by simp)).add (hlim modeHatZ (by simp))
  have hmer (j : ℕ) := (hbd j).2 (hV j).2.1.1
  exact ⟨le_of_tendsto_of_tendsto (hrz.const_mul |l|) ((h1 hf1).const_mul _)
      (Eventually.of_forall fun j => (hmer j).1),
    le_of_tendsto_of_tendsto hrz ((h1 hf1).const_mul _)
      (Eventually.of_forall fun j => (hmer j).2)⟩

end PipePoiseuille
