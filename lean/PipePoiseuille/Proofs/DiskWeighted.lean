-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskScaling
public import PipePoiseuille.Proofs.DiskIntegrate
public import PipePoiseuille.Proofs.DiskTimeParts

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace


/-! The time trace at zero is taken in H¹. Spatial tests and the quadratic
identity use only compact intervals of positive time. -/

lemma disk_B_mem {T Tmax α : ℝ} {f : ℝ → ℝ} (hT : T ∈ Ioo (0 : ℝ) Tmax)
    (hc : ContinuousOn f (Ioo 0 Tmax))
    (hi : IntegrableOn (fun s => (Real.exp (α * s) * f s) ^ 2) (Ioo 0 T)) :
    MemLp (fun s => Real.exp (α * s) * f s) 2 (volume.restrict (Ioo 0 T)) := by
  have hm : ContinuousOn (fun s => Real.exp (α * s) * f s) (Ioo 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc).mono
      (Ioo_subset_Ioo le_rfl hT.2.le)
  apply (memLp_two_iff_integrable_sq_norm (hm.aestronglyMeasurable measurableSet_Ioo)).mpr
  exact hi.congr (ae_of_all _ fun t => by simp only [Real.norm_eq_abs, sq_abs])

lemma disk_weighted_loss {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    {T Tmax ν α K a F : ℝ} {f : ℝ → Space2 → E} {J Q : ℝ → ℝ}
    (hT : T ∈ Ioo (0 : ℝ) Tmax) (hν : 0 < ν) (hk : 1 ≤ K) (ha : 0 ≤ a) (hf : 0 ≤ F)
    (hl : 1 ≤ lambda1Disk)
    (hs : ContDiffOn ℝ ∞ (fun q : ℝ × Space2 => f q.1 q.2) (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hG : ContinuousOn (fun s => normGradL2Disk (f s)) (Ico 0 Tmax))
    (hA : ContinuousOn (fun s => normH1Disk (f s)) (Ico 0 Tmax))
    (hpoin : ∀ t ∈ Ioo 0 Tmax, lambda1Disk * normL2Disk (f t) ^ 2 ≤ normGradL2Disk (f t) ^ 2)
    (hzero : normH1Disk (f 0) ≤ K * a)
    (hB : MemLp (fun s => Real.exp (α * s) * normH2Disk (f s)) 2 (volume.restrict (Ioo 0 T)))
    (hQ : IntegrableOn Q (Ioo 0 T)) (hQpos : ∀ t, 0 ≤ Q t)
    (hF : (∫ t in Ioo 0 T, Q t) ≤ (K * F) ^ 2)
    (hJ : ∀ b c : ℝ, 0 < b → b < c → c ≤ T →
      IntegrableOn J (Ioo b c) ∧ (∫ t in Ioo b c, J t) =
        (normGradL2Disk (fun y => Real.exp (α * c) • f c y) ^ 2 -
          normGradL2Disk (fun y => Real.exp (α * b) • f b y) ^ 2) / 2)
    (hloss : ∀ᵐ t : ℝ, t ∈ Ioo 0 T →
      J t + (ν / (4 * K ^ 2)) * normH2Disk (fun y => Real.exp (α * t) • f t y) ^ 2 ≤
        (2 / ν) * Q t) :
    Real.sqrt (sSup ((fun s => Real.exp (α * s) * normH1Disk (f s)) '' Icc 0 T) ^ 2 +
      ν * timeL2 T (fun s => Real.exp (α * s) * normH2Disk (f s)) ^ 2) ≤
        8 * K ^ 3 * (a + ν ^ (-(1 / 2 : ℝ)) * F) := by
  have hs' (s : ℝ) (ht : s ∈ Ioo 0 Tmax) : ContDiffOn ℝ ∞ (f s) ClosedDisk :=
    hs.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have he : Continuous (fun t => Real.exp (α * t)) := by fun_prop
  refine disk_integrate_loss (G := fun t => Real.exp (α * t) * normGradL2Disk (f t)) (J := J) hT.1 hν hk ha hf
    ((he.continuousOn.mul hG).mono (Icc_subset_Ico_right hT.2))
    ((he.continuousOn.mul hA).mono (Icc_subset_Ico_right hT.2))
    (fun t _ => mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) ?_ ?_ hB hQ hQpos hF ?_ ?_
  · intro t ht
    have h := (le_mul_of_one_le_left (sq_nonneg _) hl).trans (hpoin t ⟨ht.1, ht.2.trans hT.2⟩)
    rw [mul_pow, mul_pow, normH1Disk, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (Real.exp (α * t)))]
  · rw [mul_zero, Real.exp_zero, one_mul]
    exact pow_le_pow_left₀ (show 0 ≤ normGradL2Disk (f 0) from Real.sqrt_nonneg _)
      ((Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans hzero) 2
  · intro b c hb hbc hc
    obtain ⟨hi, heq⟩ := hJ b c hb hbc hc
    refine ⟨hi, ?_⟩
    rw [heq, (disk_weight_norms (hs' c ⟨hb.trans hbc, hc.trans_lt hT.2⟩) (Real.exp_pos _).le).1,
      (disk_weight_norms (hs' b ⟨hb, hbc.trans (hc.trans_lt hT.2)⟩) (Real.exp_pos _).le).1]
  · filter_upwards [hloss] with t h ht
    have heq := (disk_weight_norms (hs' t ⟨ht.1, ht.2.trans hT.2⟩) (Real.exp_pos (α * t)).le).2.2
    rw [← heq]
    exact h ht

lemma disk_forcing_integral {T K : ℝ} (p : TimeL2 ℝ) :
    IntegrableOn (fun s => (K * ‖p s‖) ^ 2) (Ioo 0 T) ∧
    (∫ s in Ioo 0 T, (K * ‖p s‖) ^ 2) ≤ (K * ‖p‖) ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p)).mp (Lp.memLp p)
  have h : (∫ s, ‖p s‖ ^ 2) = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := p), L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun t => (real_inner_self_eq_norm_sq _).symm)
  simp_rw [mul_pow]
  refine ⟨(hi.const_mul (K ^ 2)).integrableOn, ?_⟩
  rw [integral_const_mul, ← h]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)) (sq_nonneg _)

lemma disk_streak_forcing {T K ν R : ℝ} {B : ℝ → ℝ} (p : TimeL2 ℝ)
    (hk : 2 ≤ K) (hn : 0 < ν) (hr : 0 ≤ R) (hm : MemLp B 2 (volume.restrict (Ioo 0 T)))
    (he : ν * timeL2 T B ^ 2 ≤ R ^ 2) :
    IntegrableOn (fun s => (K * ‖p s‖) ^ 2 + (2 * B s) ^ 2) (Ioo 0 T) ∧
    (∫ s in Ioo 0 T, (K * ‖p s‖) ^ 2 + (2 * B s) ^ 2) ≤
      (K * (ν ^ (-(1 / 2 : ℝ)) * R + ‖p‖)) ^ 2 := by
  obtain ⟨hi, hp⟩ := disk_forcing_integral (T := T) (K := K) p
  have hB : IntegrableOn (fun t => B t ^ 2) (Ioo 0 T) :=
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).congr
      (ae_of_all _ fun t => by simp [Real.norm_eq_abs])
  have h2 : IntegrableOn (fun s => (2 * B s) ^ 2) (Ioo 0 T) := by
    simp_rw [mul_pow]
    exact hB.const_mul _
  have hT : timeL2 T B ^ 2 ≤ (ν ^ (-(1 / 2 : ℝ)) * R) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn.le,
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    exact (le_inv_mul_iff₀ hn).mpr he
  refine ⟨hi.add h2, ?_⟩
  rw [integral_add hi h2]
  have hle : (∫ s in Ioo 0 T, (2 * B s) ^ 2) ≤ K ^ 2 * (ν ^ (-(1 / 2 : ℝ)) * R) ^ 2 := by
    simp_rw [mul_pow (2 : ℝ)]
    rw [integral_const_mul, ← timeL2_sq_eq_integral hm]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hk 2) hT (sq_nonneg _) (sq_nonneg _)
  linarith only [hp, hle, show 0 ≤ K ^ 2 * (ν ^ (-(1 / 2 : ℝ)) * R) * ‖p‖ by positivity]

end PipePoiseuille
