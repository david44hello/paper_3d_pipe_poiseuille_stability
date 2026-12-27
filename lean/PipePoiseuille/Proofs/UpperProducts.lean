-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Defs.Products
public import PipePoiseuille.Proofs.ExponentAudit
public import PipePoiseuille.Proofs.IntegratedProjection

/-!
# Spatial product inequalities and time integration in Proposition 5.3

We take the pointwise spatial inequalities before integration, including
the H³ norm of the axial mean when three spatial derivatives fall on it.
The common L² time comparison below accommodates both orders of mixed
products without interchanging an integral and a supremum.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform

private lemma add_three {E : Type} [NormedAddCommGroup E] {a b c : E} {x y z : ℝ}
    (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) (hc : ‖c‖ ≤ z) : ‖a + b + c‖ ≤ x + y + z :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

theorem upper_products {sol : RealFlow} {τ Tmax : ℝ} {u₀ : Space3 → Space3} {P : ℝ → Space3 → ℝ}
    {Lz C ν μ A B D G J W R Z U I V N T L Y Yt Ysup : ℝ}
    (hc : 0 ≤ C) (hm : 0 ≤ μ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hz : 0 ≤ Z)
    (hn : 0 ≤ N) (ht : 0 ≤ T)
    (hL : 0 < Lz) (hτ : τ < Tmax) (hsol : IsStrongPertNSSolOn Lz ν u₀ Tmax sol P)
    {F : TimeL2 (PipeJet Lz)} (hY : Y = ‖F‖)
    (data : UpperProducts sol τ Lz F C ν μ A B D G J W R Z U I V N T L Yt Ysup) :
    Y ≤ C * (A * G + B * J + Z * (G + J + W + ν ^ (-(1 / 2 : ℝ)) * A) +
        D * (G + J + W) + R * A) ∧
    Yt ≤ C * ((μ * A * U + T * W + A * I) + Z * I + V * B + A * V + D * I + N * W +
        A * (ν ^ (-(1 / 2 : ℝ)) * N)) ∧
    Ysup ≤ C * (A * L + (Z + D) * L) := by
  obtain ⟨g,j,w,r,z,u,i,v,n,p,q,s,dp,dq,ds,dF,hF,hp₀,hq₀,hs₀,hg,hj,hw,hr,hz',
    hu,hi,hv,hn',hYt,hYs,hp,hmax⟩ := data
  obtain ⟨hh,hh',hsup⟩ := integrated_projection hL hτ hsol hF hp₀ hq₀ hs₀
  rw [hY,hYt,hYs]
  have g₀ := TimeMajorant.of_signal hg
  have j₀ := TimeMajorant.of_signal hj
  have w₀ := TimeMajorant.of_signal hw
  have i₀ := TimeMajorant.of_signal hi
  have v₀ := TimeMajorant.of_signal hv
  have hmix := (g₀.add j₀).add w₀
  have h₁ := ((g₀.mul ha).add (j₀.mul hb) |>.mul hc).norm_le
    (v := p) (hp.mono fun _ h => h.1)
  have h₂ := (((hmix.mul hz).add ((TimeMajorant.of_signal hz').mul ha)).mul hc).norm_le
    (v := q) (hp.mono fun _ h => h.2.1)
  have h₃ := (((hmix.mul hd).add ((TimeMajorant.of_signal hr).mul ha)).mul hc).norm_le
    (v := s) (hp.mono fun _ h => h.2.2.1)
  have h₄ := (((((TimeMajorant.of_signal hu).mul (mul_nonneg hm ha)).add
      (w₀.mul ht)).add (i₀.mul ha)).mul hc).norm_le (v := dp) (hp.mono fun _ h => h.2.2.2.1)
  have h₅ := ((((i₀.mul hz).add (v₀.mul hb)).add (v₀.mul ha)).mul hc).norm_le
    (v := dq) (hp.mono fun _ h => h.2.2.2.2.1)
  have h₆ := ((((i₀.mul hd).add (w₀.mul hn)).add
      ((TimeMajorant.of_signal hn').mul ha)).mul hc).norm_le (v := ds) (hp.mono fun _ h => h.2.2.2.2.2)
  refine ⟨(hh.trans (add_three h₁ h₂ h₃)).trans_eq (by ring),
    (hh'.trans (add_three h₄ h₅ h₆)).trans_eq (by ring), ?_⟩
  have hs : ∀ᵐ t : ℝ, ‖F t none‖ ≤ C * (A * L + (Z + D) * L) := by
    filter_upwards [hsup,hmax] with t h₁ h₂
    exact (h₁.trans (add_three h₂.1 h₂.2.1 h₂.2.2)).trans_eq (by ring)
  have hnn := (norm_nonneg _).trans hs.exists.choose_spec
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hs)).trans_eq
    (ENNReal.toReal_ofReal hnn)

/-- In the mixed H² products the largest rate is the H³ time norm of v.
This bound includes the two derivative terms and the high derivative on
the streak. -/
lemma mixed_product_rates {ν X A B G J W L : ℝ}
    (hn : 0 < ν) (hn1 : ν ≤ 1) (hx : 0 ≤ X) (ha : 1 ≤ A) (hb : 4 * A ≤ B)
    (hg : G ≤ A * ν ^ (-(41 / 16 : ℝ)) * X)
    (hj : J ≤ A * ν ^ (-(151 / 64 : ℝ)) * X)
    (hw : W ≤ A * ν ^ (-(69 / 32 : ℝ)) * X)
    (hl : L ≤ A * ν ^ (-(53 / 32 : ℝ)) * X) :
    G + J + W + ν ^ (-(1 / 2 : ℝ)) * L ≤ B * ν ^ (-(41 / 16 : ℝ)) * X ∧
    G + J + W ≤ B * ν ^ (-(41 / 16 : ℝ)) * X := by
  have ha0 := zero_le_one.trans ha
  have h1 : J ≤ A * ν ^ (-(41 / 16 : ℝ)) * X :=
    hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_neg_le_rpow_neg hn hn1 (by norm_num)) ha0) hx)
  have h2 : W ≤ A * ν ^ (-(41 / 16 : ℝ)) * X :=
    hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_neg_le_rpow_neg hn hn1 (by norm_num)) ha0) hx)
  have h3 : ν ^ (-(1 / 2 : ℝ)) * L ≤ A * ν ^ (-(41 / 16 : ℝ)) * X := by
    have he : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(53 / 32 : ℝ)) = ν ^ (-(69 / 32 : ℝ)) := by
      rw [← Real.rpow_add hn]; norm_num
    calc
      _ ≤ ν ^ (-(1 / 2 : ℝ)) * (A * ν ^ (-(53 / 32 : ℝ)) * X) := by gcongr
      _ = A * ν ^ (-(69 / 32 : ℝ)) * X := by rw [← he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_neg_le_rpow_neg hn hn1 (by norm_num)) ha0) hx
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (Real.rpow_nonneg hn.le (-(41 / 16 : ℝ)))) hx
  constructor <;> linarith only [hg,h1,h2,h3,h4,show 0 ≤ A * ν ^ (-(41 / 16 : ℝ)) * X by positivity]

end PipePoiseuille
