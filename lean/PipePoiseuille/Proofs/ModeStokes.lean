-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.ModeResolvent
public import PipePoiseuille.Proofs.PositiveParameter

/-!
# Isolate one frequency of the resolvent and Stokes problems
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {Lz ν : ℝ} {s : ℂ} {φ ψ : Space3 → ℂ} {f g u v w : Space3 → Space3C}

lemma coeff_avg (hL : 0 < Lz) (φ : Space3 → ℂ) (m k : ℤ) (r : ℝ) :
    fourierCoeffCyl Lz (modeAvg Lz φ m k) m k r = fourierCoeffCyl Lz φ m k r := by
  have h (θ z : ℝ) : modeAvg Lz φ m k (cylPt r θ z) *
      Complex.exp (-Complex.I * (((m : ℝ) * θ + axialWave Lz k * z : ℝ) : ℂ)) = fourierCoeffCyl Lz φ m k r := by
    rw [modeAvg_cyl,mul_right_comm,← Complex.exp_add,show Complex.I * (((m : ℝ) * θ + axialWave Lz k * z : ℝ) : ℂ) +
      -Complex.I * (((m : ℝ) * θ + axialWave Lz k * z : ℝ) : ℂ) = 0 by ring,Complex.exp_zero,one_mul]
  have hA : (2 * Real.pi * Lz : ℝ) ≠ 0 := by positivity
  conv_lhs => unfold fourierCoeffCyl
  simp_rw [h]
  rw [setIntegral_const,setIntegral_const]
  simp only [Real.volume_real_Ioo_of_le hL.le,Real.volume_real_Ioo_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),sub_zero,smul_smul]
  rw [show (2 * Real.pi * Lz)⁻¹ * (2 * Real.pi * Lz) = 1 from inv_mul_cancel₀ hA,one_smul]

lemma modeAvg_idem (hL : 0 < Lz) (φ : Space3 → ℂ) (m k : ℤ) (x : Space3) :
    modeAvg Lz (modeAvg Lz φ m k) m k x = modeAvg Lz φ m k x := by
  obtain ⟨α,hα⟩ := cyl_surjective x
  rw [hα,modeAvg_cyl,modeAvg_cyl,coeff_avg hL]

theorem vecAvg_idem (hL : 0 < Lz) (f : Space3 → Space3C) (n k : ℤ) : vecAvg Lz n k (vecAvg Lz n k f) = vecAvg Lz n k f := by
  funext x
  ext c
  rw [vecAvg_apply,vecAvg_apply]
  apply Finset.sum_congr rfl
  intro α _
  have h : Frame.vector.comp (vecComp (vecAvg Lz n k f)) α = modeAvg Lz (Frame.vector.comp (vecComp f) α) (n + spin α) k := by
    funext y
    exact Frame.vector.coinverse (fun β => modeAvg Lz (Frame.vector.comp (vecComp f) β) (n + spin β) k y) α
  rw [h,modeAvg_idem hL]

lemma single_iff (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    SingleMode Lz n k f ↔ ∀ᵐ x ∂pipeMeasure Lz, vecAvg Lz n k f x = f x := by
  unfold SingleMode
  constructor <;> intro h <;> filter_upwards [h,modeLift_avg hf n k] with x h₁ h₂
  · rw [← h₂,h₁]
  · rw [h₂,h₁]

lemma single_avg (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) : SingleMode Lz n k (vecAvg Lz n k f) :=
  (single_iff (vecAvg_mem hL hf n k) n k).mpr (ae_of_all _ fun x => congrFun (vecAvg_idem hL f n k) x)

lemma rad_congr {a b : ℝ → ℂ} (h : ∀ᵐ r ∂radialMeasure, a r = b r) (ha : AEStronglyMeasurable a radialMeasure)
    (hb : AEStronglyMeasurable b radialMeasure) : radL2Norm a = radL2Norm b := by
  rw [rad_norm ha,rad_norm hb,eLpNorm_congr_ae h]

/-- The projection keeps all three coefficients at its frequency. -/
theorem hat_avg (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    ∀ m ∈ ({modeHatR, modeHatTheta, modeHatZ} : Set _), radL2Norm (m Lz (vecAvg Lz n k f) n k) = radL2Norm (m Lz f n k) := by
  have hv := vecAvg_mem hL hf n k
  have key {c : (Space3 → Space3C) → Space3 → ℂ} (h₁ : MemLp (c f) 2 (pipeMeasure Lz)) (h₂ : MemLp (c (vecAvg Lz n k f)) 2 (pipeMeasure Lz))
      (he : ∀ᵐ x ∂pipeMeasure Lz, c (vecAvg Lz n k f) x = modeAvg Lz (c f) n k x) :
      radL2Norm (fourierCoeffCyl Lz (c (vecAvg Lz n k f)) n k) = radL2Norm (fourierCoeffCyl Lz (c f) n k) := by
    apply rad_congr _ (coeff_measurable h₂ n k) (coeff_measurable h₁ n k)
    filter_upwards [coeff_congr he] with r hr
    rw [hr n k,coeff_avg hL]
  intro m hm
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl
  · unfold modeHatR
    rw [hat_norm,hat_norm]
    exact key (cylindrical_mem hf).1 (cylindrical_mem hv).1 ((vecAvg_polar hf n k).mono fun _ h => h.2.1)
  · unfold modeHatTheta
    rw [hat_norm,hat_norm]
    exact key (theta_mem hf) (theta_mem hv) ((vecAvg_polar hf n k).mono fun _ h => h.2.2)
  · exact key (c := compZ_C) (cylindrical_mem hf).2.1 (cylindrical_mem hv).2.1 (ae_of_all _ fun x => vecAvg_axial n k f x)

lemma modeNormL2_self (hL : 0 < Lz) (hf : MemLp f 2 (pipeMeasure Lz)) (n k : ℤ) :
    modeNormL2 Lz (vecAvg Lz n k f) n k = modeNormL2 Lz f n k := by
  have h := hat_avg hL hf n k
  unfold modeNormL2
  rw [h modeHatR (by simp),h modeHatTheta (by simp),h modeHatZ (by simp)]

theorem mode_project (hL : 0 < Lz) (hg : InHPipeC Lz g) (hu : IsResolventSol Lz ν s g u) (n k : ℤ) (hk : k ≠ 0) :
    ∃ f v, SingleMode Lz n k f ∧ InHPipeC Lz f ∧ IsResolventSol Lz ν s f v ∧
      modeNormL2 Lz f n k = modeNormL2 Lz g n k ∧
      ∀ m ∈ ({modeHatR, modeHatTheta, modeHatZ} : Set _), radL2Norm (m Lz u n k) = radL2Norm (m Lz v n k) :=
  ⟨vecAvg Lz n k g,vecAvg Lz n k u,single_avg hL hg.1.1 n k,vecAvg_state hL hg n hk,hu.project hL n hk,
    modeNormL2_self hL hg.1.1 n k,fun m hm => (hat_avg hL hu.1.1.1.1 n k m hm).symm⟩

lemma coeff_triangle (hL : 0 < Lz) (hφ : MemLp φ 2 (pipeMeasure Lz)) (hψ : MemLp ψ 2 (pipeMeasure Lz)) (n k : ℤ) :
    radL2Norm (fourierCoeffCyl Lz φ n k) ≤ radL2Norm (fourierCoeffCyl Lz ψ n k) +
      radL2Norm (fourierCoeffCyl Lz (fun x => φ x - ψ x) n k) := by
  have hd : MemLp (fun x => φ x - ψ x) 2 (pipeMeasure Lz) := hφ.sub hψ
  have h₁ := coeff_finite hL hψ n k
  have h₂ := coeff_finite hL hd n k
  have he : ∀ᵐ r ∂radialMeasure, fourierCoeffCyl Lz φ n k r =
      (fourierCoeffCyl Lz ψ n k + fourierCoeffCyl Lz (fun x => φ x - ψ x) n k) r := by
    filter_upwards [coeff_linear hψ hd 1 1] with r hr
    have h := hr n k
    simp only [one_mul,add_sub_cancel] at h
    rw [h,Pi.add_apply]
  rw [rad_norm (coeff_measurable hφ n k),rad_norm h₁.aestronglyMeasurable,rad_norm h₂.aestronglyMeasurable,
    eLpNorm_congr_ae he,← ENNReal.toReal_add h₁.ne h₂.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁.ne,h₂.ne⟩)
    (eLpNorm_add_le (by norm_num))

theorem mode_triangle (hL : 0 < Lz) (hv : MemLp v 2 (pipeMeasure Lz)) (hw : MemLp w 2 (pipeMeasure Lz)) (n k : ℤ) :
    ∀ m ∈ ({modeHatR, modeHatTheta, modeHatZ} : Set _),
      radL2Norm (m Lz v n k) ≤ radL2Norm (m Lz w n k) + radL2Norm (m Lz (v - w) n k) := by
  have hR : compR_C (v-w) = fun x => compR_C v x - compR_C w x := by
    funext x
    by_cases h : rad3 x = 0 <;> simp [compR_C,WfieldC,h]
    ring
  have hT : compTheta_C (v-w) = fun x => compTheta_C v x - compTheta_C w x := by
    funext x
    by_cases h : rad3 x = 0 <;> simp [compTheta_C,h]
    ring
  intro m hm
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl
  · unfold modeHatR
    rw [hat_norm,hat_norm,hat_norm,hR]
    exact coeff_triangle hL (cylindrical_mem hv).1 (cylindrical_mem hw).1 n k
  · unfold modeHatTheta
    rw [hat_norm,hat_norm,hat_norm,hT]
    exact coeff_triangle hL (theta_mem hv) (theta_mem hw) n k
  · exact coeff_triangle hL (cylindrical_mem hv).2.1 (cylindrical_mem hw).2.1 n k

theorem mode_axial {n k : ℤ} (hL : 0 < Lz) (hs : SingleMode Lz n k w) (hw : InH1Pipe Lz w) :
    ∀ᵐ x ∂pipeMeasure Lz, weakDerivPipe Lz 2 w x = (Complex.I * (axialWave Lz k : ℂ)) • w x := by
  have he := (single_iff hw.1 n k).mp hs
  rw [← weak_derivative_ae 2 he]
  filter_upwards [weak_unique hL ((vecAvg_h1 hL hw n k).weak 2) (vecAvg_dz hL (hw.weak 2) n k).1,he] with x h₁ h₂
  rw [h₁,h₂]

/-- A shifted Stokes problem has at most one velocity for a positive real shift. -/
theorem shifted_stokes_unique (hL : 0 < Lz) (hν : 0 < ν) (hs : 0 < s.re) (hv : ShiftedStokes Lz ν s f v)
    (hw : ShiftedStokes Lz ν s f w) : ∀ᵐ x ∂pipeMeasure Lz, v x = w x := by
  obtain ⟨dv,_,_,_,_,p,hp,_,ev⟩ := hv
  obtain ⟨dw,_,_,_,_,q,hq,_,ew⟩ := hw
  let d := (1 : ℂ) • v + (-1 : ℂ) • w
  have hd : InDomainLnu Lz d := dv.mix hL dw 1 (-1)
  have hP := hp.mix hq 1 (-1)
  have he : ∀ᵐ x ∂pipeMeasure Lz, s • d x = (ν : ℂ) • weakLapPipe Lz d x - weakGradPipeC Lz ((1 : ℂ) • p + (-1 : ℂ) • q) x := by
    filter_upwards [ev,ew,lap_mix hL dv.1 dw.1 1 (-1),grad_mix hL hp hq 1 (-1)] with x h₁ h₂ h₃ h₄
    rw [h₃,h₄]
    change s • ((1 : ℂ) • v x + (-1 : ℂ) • w x) = _
    have h := sub_eq_zero.mpr (h₁.trans h₂.symm)
    rw [← sub_eq_zero,← h]
    module
  obtain ⟨⟨hi₁,hg₁⟩,_,hpress⟩ := weak_green hL d hd
  obtain ⟨hi₂,hg₂⟩ := hpress _ hP
  have hsq := pipe_square hd.1.1.1
  have hself : Integrable (fun x => inner ℝ (d x) (d x)) (pipeMeasure Lz) := l2_real_dot hd.1.1.1 hd.1.1.1
  have hre (a b : Space3C) (z : ℂ) : inner ℝ a (z • b) = z.re * inner ℝ a b + z.im * inner ℝ a (Complex.I • b) := by
    conv_lhs => rw [← Complex.re_add_im z,add_smul,mul_smul,inner_add_right]
    rw [show ((z.re : ℂ) • b) = z.re • b from Complex.coe_smul _ _,show ((z.im : ℂ) • Complex.I • b) = z.im • Complex.I • b from Complex.coe_smul _ _,
      real_inner_smul_right,real_inner_smul_right]
  have hrot (a : Space3C) : inner ℝ a (Complex.I • a) = (0 : ℝ) := by
    have h : inner ℝ a (Complex.I • a) = (inner ℂ a (Complex.I • a)).re := real_inner_eq_re_inner ℂ _ _
    rw [h,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hpt : ∀ᵐ x ∂pipeMeasure Lz, s.re * inner ℝ (d x) (d x) =
      ν * inner ℝ (d x) (weakLapPipe Lz d x) - inner ℝ (d x) (weakGradPipeC Lz ((1 : ℂ) • p + (-1 : ℂ) • q) x) := by
    filter_upwards [he] with x hx
    have h := congrArg (fun y => inner ℝ (d x) y) hx
    simp only [inner_sub_right] at h
    rw [hre,hrot,mul_zero,add_zero,show ((ν : ℂ) • weakLapPipe Lz d x) = ν • weakLapPipe Lz d x from Complex.coe_smul _ _,
      real_inner_smul_right] at h
    exact h
  have hint := integral_congr_ae hpt
  rw [integral_const_mul,integral_sub (hi₁.const_mul ν) hi₂,integral_const_mul,hg₁,hg₂,hsq,sub_zero] at hint
  have hz : normL2Pipe Lz d ^ 2 = 0 := by
    have h₁ : 0 ≤ s.re * normL2Pipe Lz d ^ 2 := by positivity
    have h₂ : ν * -(normGradL2Pipe Lz d ^ 2) ≤ 0 := by
      have := sq_nonneg (normGradL2Pipe Lz d)
      nlinarith
    have h₃ : s.re * normL2Pipe Lz d ^ 2 = 0 := le_antisymm (hint.trans_le h₂) h₁
    exact (mul_eq_zero.mp h₃).resolve_left hs.ne'
  have hzero : eLpNorm d 2 (pipeMeasure Lz) = 0 := by
    have h : (eLpNorm d 2 (pipeMeasure Lz)).toReal = 0 := pow_eq_zero_iff (by norm_num) |>.mp hz
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right hd.1.1.1.ne
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).mp hzero] with x hx
  change (1 : ℂ) • v x + (-1 : ℂ) • w x = 0 at hx
  rw [one_smul,neg_one_smul,← sub_eq_add_neg] at hx
  exact sub_eq_zero.mp hx

/-- Rescale all fields in a spectral expansion. -/
lemma StokesExpansion.scale {K G U H₁ H₂ : ℝ} (h : StokesExpansion s ν K G U H₁ H₂) (c : ℝ) :
    StokesExpansion s ν K (c * G) (c * U) (c * H₁) (c * H₂) := by
  obtain ⟨d,g,v,A,B,hv,hg,hu,ha,hb,h₁,h₂⟩ := h
  have hn (z : ℂ) : ‖(c : ℂ) * z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine ⟨d,fun i => c * g i,fun i => c * v i,c^2*A,c^2*B,fun i => ⟨(hv i).1,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · change _ * ((c : ℂ) * v i) = (c : ℂ) * g i
    rw [← (hv i).2]
    ring
  · simp_rw [hn,mul_pow]; exact hg.mul_left _
  · simp_rw [hn,mul_pow]; exact hu.mul_left _
  · simp_rw [hn,mul_left_comm (d _)]; exact ha.mul_left _
  · simp_rw [hn,mul_left_comm (d _ ^ 2)]; exact hb.mul_left _
  · rw [mul_pow,mul_left_comm]; exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg c)
  · rw [mul_pow,mul_left_comm]; exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg c)

lemma norm_scale {a b A : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : A * a ^ 2 = b ^ 2) : a = (Real.sqrt A)⁻¹ * b := by
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  rw [eq_inv_mul_iff_mul_eq₀ hs.ne']
  exact (sq_eq_sq₀ (by positivity) hb).mp (by rw [mul_pow,Real.sq_sqrt hA.le,h])

/-- Restrict the spectral expansion of the Stokes operator to one frequency. -/
theorem mode_spectrum (hL : 0 < Lz) {K : ℝ}
    (hst : ∀ g, InHPipeC Lz g → ∃ w, ShiftedStokes Lz ν s g w ∧
      StokesExpansion s ν K (normL2Pipe Lz g) (normL2Pipe Lz w) (normH1Pipe Lz w) (normH2Pipe Lz w))
    (hν : 0 < ν) (hs : 1 ≤ s.re) (hg : InHPipeC Lz g) {n k : ℤ} (hk : k ≠ 0)
    (hm : SingleMode Lz n k g) :
    ∃ w, ShiftedStokes Lz ν s g w ∧ SingleMode Lz n k w ∧
      StokesExpansion s ν K (modeNormL2 Lz g n k) (modeNormL2 Lz w n k) (modeNormH1 Lz w n k) (modeNormH2 Lz w n k) := by
  have hA : 0 < 2 * Real.pi * Lz := by positivity
  obtain ⟨w,hw,he⟩ := hst g hg
  have hwm := hw.1.1.1.1
  have hge := (single_iff hg.1.1 n k).mp hm
  have hsingle : SingleMode Lz n k w := by
    have hp : ShiftedStokes Lz ν s g (vecAvg Lz n k w) := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,P,h₆,h₇,h₈⟩ := hw.project hL n hk
      refine ⟨h₁,h₂,h₃,h₄,h₅,P,h₆,h₇,?_⟩
      filter_upwards [h₈,hge] with x hx hy
      rw [hx,hy]
    exact (single_iff hwm n k).mpr (shifted_stokes_unique hL hν (zero_lt_one.trans_le hs) hp hw)
  have hwe := (single_iff hwm n k).mp hsingle
  refine ⟨w,hw,hsingle,?_⟩
  have h := he.scale (Real.sqrt (2 * Real.pi * Lz))⁻¹
  have e₀ : modeNormL2 Lz g n k = (Real.sqrt (2 * Real.pi * Lz))⁻¹ * normL2Pipe Lz g :=
    norm_scale hA (Real.sqrt_nonneg _) ENNReal.toReal_nonneg (by rw [modeNormL2_avg hL hg.1.1,norm_congr hge])
  have e₁ : modeNormL2 Lz w n k = (Real.sqrt (2 * Real.pi * Lz))⁻¹ * normL2Pipe Lz w :=
    norm_scale hA (Real.sqrt_nonneg _) ENNReal.toReal_nonneg (by rw [modeNormL2_avg hL hwm,norm_congr hwe])
  have e₂ : modeNormH1 Lz w n k = (Real.sqrt (2 * Real.pi * Lz))⁻¹ * normH1Pipe Lz w :=
    norm_scale hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by rw [modeNormH1_avg hL hwm,normH1_congr hwe])
  have e₃ : modeNormH2 Lz w n k = (Real.sqrt (2 * Real.pi * Lz))⁻¹ * normH2Pipe Lz w :=
    norm_scale hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by rw [modeNormH2_avg hL hwm,normH2_congr hwe])
  rw [e₀,e₁,e₂,e₃]
  exact h

end PipePoiseuille
