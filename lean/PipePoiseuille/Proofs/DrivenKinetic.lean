-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenDefs

/-!
# Kinetic energy for the driven linear flow

The carrier determines the forcing on every slab. The velocity traces,
dissipation and pressure potential all belong to the response.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
namespace Driven
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace

/-- Slab observations of the response with the carrier's projected forcing. -/
def flowSlab (carrier : RealFlow) (Lz μ T : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ)
    (dir : Option (ℝ × Space3)) (bounds : ℝ → ℝ → Prop) : SlabLaw := fun v d l a r q h G =>
  let w := fun t => fluctuation Lz μ t (u t)
  ∃ b c : ℝ, 0 ≤ b ∧ b ≤ c ∧ c ≤ T ∧ bounds b c ∧ ∀ᵐ p : ℝ × Space3,
    if p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz then
      Observed dir p (fun y => w y.1 y.2) (v p) ∧
      Observed dir p (fun y => deriv (fun s => w s y.2) y.1) (d p) ∧
      Observed dir p (fun y => lap3R (w y.1) y.2) (l p) ∧
      Observed dir p (fun y => poiseuilleV y.2 • partial3 2 (w y.1) y.2) (a p) ∧
      Observed dir p (fun y => mkSpace3 0 0 (WfieldR (w y.1) y.2)) (r p) ∧
      Observed dir p (fun y => fluctuation Lz μ y.1 (grad3R (P y.1)) y.2) (q p) ∧
      Observed dir p (fun y => -fluctuation Lz μ y.1 (advect3R (carrier y.1) (carrier y.1)) y.2) (h p) ∧
      ∀ i, Observed dir p (fun y => partial3 i (w y.1) y.2) (G p i)
    else v p = 0 ∧ d p = 0 ∧ l p = 0 ∧ a p = 0 ∧ r p = 0 ∧ q p = 0 ∧ h p = 0 ∧ G p = 0

/-- Positive-time traces and spatial regularity for a driven kinetic test. -/
def kineticSlabLaw (carrier : RealFlow) (Lz μ T : ℝ) (u : ℝ → Space3 → Space3) (P : ℝ → Space3 → ℝ)
    (dir : Option (ℝ × Space3)) (i f : ℝ) : SlabLaw :=
  let w := fun p : ℝ × Space3 => fluctuation Lz μ p.1 (u p.1) p.2
  let z := tested dir w
  flowSlab carrier Lz μ T u P dir (fun b c => 0 < b ∧ kineticTrace Lz b i z ∧ kineticTrace Lz c f z ∧
    KineticSpatial Lz μ b c w P dir)

/-- The driven equation holds in the slab L² space for any compatible observations. -/
theorem physical_slab {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T < Tmax) (dir : Option (ℝ × Space3)) (bounds : ℝ → ℝ → Prop) :
    SlabEquation (flowSlab carrier Lz μ T u P dir bounds) ν μ := by
  intro v d l a r q h G htest
  obtain ⟨b,c,hb,_,hc,_,hobs⟩ := htest
  apply Lp.ext
  filter_upwards [hobs, Lp.coeFn_add (d - ν • l + a) q, Lp.coeFn_add (d - ν • l) a,
    Lp.coeFn_sub d (ν • l), Lp.coeFn_smul ν l, Lp.coeFn_add (μ • v + (2 : ℝ) • r) h,
    Lp.coeFn_add (μ • v) ((2 : ℝ) • r), Lp.coeFn_smul μ v,
    Lp.coeFn_smul (2 : ℝ) r] with p hp h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  split at hp
  · rename_i hpt
    obtain ⟨hv,hd,hl,ha,hr,hq,hh,_⟩ := hp
    refine (((hd.sub (hl.scale ν)).add ha).add hq).eq (((hv.scale μ).add (hr.scale 2)).add hh) ?_
    have hp' : p ∈ Ioo 0 Tmax ×ˢ PipeOpen :=
      ⟨⟨hb.trans_lt hpt.1.1, hpt.1.2.trans (hc.trans_lt hT)⟩,hpt.2.1⟩
    filter_upwards [(isOpen_Ioo.prod pipeOpen_isOpen).mem_nhds hp'] with y hy
    exact (fluctuation_equation (μ := μ) hL hs hy.1 hy.2).trans (sub_eq_add_neg _ _)
  · obtain ⟨hv,hd,hl,ha,hr,hq,hh,_⟩ := hp
    simp [hv,hd,hl,ha,hr,hq,hh]

/-- The tested equation and the four work identities for the driven response. -/
theorem kinetic_equation {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hcar : CarrierSmooth Tmax carrier) (hT : T < Tmax)
    (dir : Option (ℝ × Space3)) (hdir : axialOrTemporal dir) :
    KineticEquation (kineticSlabLaw carrier Lz μ T u P dir) ν μ := by
  -- Constructing slab observations uses carrier smoothness. Here the law already supplies them.
  clear hcar
  intro i f v d l a r q h G htest
  let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
  let z := tested dir w
  let bounds := fun b c => 0 < b ∧ kineticTrace Lz b i z ∧ kineticTrace Lz c f z ∧
    KineticSpatial Lz μ b c w P dir
  refine ⟨physical_slab (μ := μ) hL hs hT dir bounds htest, ?_⟩
  obtain ⟨b,c,hb,hbc,hc,⟨hb',hi,hf,hsp⟩,hobs⟩ := htest
  obtain ⟨_,_,_,_,_,hreg,hjoint,heq⟩ := hs
  have hu : JointSmooth Tmax u := hjoint.1.mono (Set.prod_mono (Set.Subset.refl _) open_sub_closed)
  have hw : ContDiffOn ℝ ∞ w (Tube Tmax) := (hu.sub (hu.mean Lz)).exp_weight μ
  have hz := tested_smooth hw dir
  have hp (t) (ht : t ∈ Ioo (0 : ℝ) Tmax) : IsAxialPeriodic Lz (fun x => w (t,x)) := by
    intro x
    dsimp only [w,fluctuation,nonZeroAxialR]
    rw [(hreg t ht.1 ht.2).2.1]
    rfl
  have hv : ∀ᵐ p : ℝ × Space3, if p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz then
      v p = z p ∧ d p = along Tdirection z p ∧ a p = poiseuilleV p.2 • along Zdirection z p
    else v p = 0 ∧ d p = 0 ∧ a p = 0 := by
    filter_upwards [hobs] with p hp
    split at hp
    · rename_i hpt
      simp only [hpt]
      have hy : p ∈ Tube Tmax := ⟨⟨hb.trans_lt hpt.1.1,hpt.1.2.trans (hc.trans_lt hT)⟩,hpt.2.1⟩
      exact ⟨hp.1.eq (observed_value hw hy) (EventuallyEq.rfl),observed_rate hw hy hp.2.1,
        observed_transport hw hy hdir hp.2.2.2.1⟩
    · rename_i hpt
      simp only [hpt, ↓reduceIte]
      exact ⟨hp.1,hp.2.1,hp.2.2.2.1⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨he,hint⟩ := slab_inner (b := b) (c := c) (Lz := Lz) (v := v) (d := d)
      (f := along Tdirection z) (g := z) (by
        filter_upwards [hv] with p hp
        split <;> rename_i hpt <;> simp only [hpt, ↓reduceIte] at hp <;> exact ⟨hp.2.1,hp.1⟩)
    rw [he,time_work hz hb' hbc (hc.trans_lt hT) hint hi.1 hf.1,hf.2,hi.2]
  · obtain ⟨he,hint⟩ := slab_inner (b := b) (c := c) (Lz := Lz) (v := v) (d := a)
      (f := fun p => poiseuilleV p.2 • along Zdirection z p) (g := z) (by
        filter_upwards [hv] with p hp
        split <;> rename_i hpt <;> simp only [hpt, ↓reduceIte] at hp <;> exact ⟨hp.2.2,hp.1⟩)
    exact he.trans (transport_work hL hz (fun _ ht => tested_periodic dir hp ht) hb (hc.trans hT.le) hint)
  · have hwall (t) (ht : t ∈ Ioo (0 : ℝ) Tmax) (x) (hx : radSq3 x = 1) : w (t,x) = 0 := by
      have hu₀ := (hreg t ht.1 ht.2).2.2.2.2
      have he (s) : u t (mkSpace3 (x 0) (x 1) s) = 0 := hu₀ _ hx
      simp [w,fluctuation,nonZeroAxialR,axialMeanR,hu₀ x hx,he]
    have hdiv (y) (hy : y ∈ Tube Tmax) : div3R (timeSlice w y.1) y.2 = 0 :=
      fluctuation_div hL (hu.spatial hy.1) (hreg _ hy.1.1 hy.1.2).2.1
        (fun _ hx => (heq _ hy.1.1 hy.1.2 _ hx).2) μ y.1 hy.2
    apply slab_green hL hb (hc.trans hT.le) hw hp hwall hdiv hdir hsp
    filter_upwards [hobs] with p hp
    split at hp
    · rename_i hpt
      simp only [hpt]
      exact ⟨hp.1,hp.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.2⟩
    · rename_i hpt
      simp only [hpt, ↓reduceIte]
      exact ⟨hp.1,hp.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.2⟩

private lemma projected_h1 {Lz : ℝ} (hL : 0 < Lz) {f : Space3 → Space3}
    (hf : InH1Pipe Lz f) : InH1Pipe Lz (nonZeroAxialR Lz f) :=
  ⟨(nonZeroAxialR_memLp_and_norm_le hL hf.1).1, fun i => ⟨_, nonZeroAxialR_hasWeakDerivPipe hL hf i⟩⟩

/-- The same H¹ continuity argument applies to both the L² norm and gradient seminorm. -/
private lemma projected_norm_continuousOn {carrier : RealFlow} {Lz ν μ T Tmax : ℝ}
    {u₀ : Space3 → Space3} {u : RealFlow} {P : ℝ → Space3 → ℝ}
    (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P) (hT : T < Tmax)
    (N : (Space3 → Space3) → ℝ)
    (hsmul : ∀ c : ℝ, ∀ {f}, InH1Pipe Lz f → N (fun x => c • f x) = |c| * N f)
    (hdist : ∀ {f g}, InH1Pipe Lz f → InH1Pipe Lz g →
      |N f - N g| ≤ normH1Pipe Lz (fun x => f x - g x)) :
    ContinuousOn (fun t => N (fluctuation Lz μ t (u t))) (Icc 0 T) := by
  have hu (t) (ht : t ∈ Icc (0 : ℝ) T) : InH1Pipe Lz (u t) :=
    (hs.2.1 t ht.1 (ht.2.trans_lt hT)).1.1
  have heq : EqOn (fun t => N (fluctuation Lz μ t (u t)))
      (fun t => Real.exp (μ * t) * N (nonZeroAxialR Lz (u t))) (Icc 0 T) := by
    intro t ht
    dsimp only
    unfold fluctuation
    rw [hsmul _ (projected_h1 hL (hu t ht)), abs_of_pos (Real.exp_pos _)]
  refine ContinuousOn.congr ?_ heq
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
  rw [Metric.continuousOn_iff]
  intro t0 ht0 ε hε
  obtain ⟨δ, hδ, hcont⟩ := hs.2.2.2.1 t0 ht0.1 (ht0.2.trans_lt hT) ε hε
  refine ⟨δ, hδ, fun t ht hdt => ?_⟩
  have hsub {f g : Space3 → Space3} (hf : InH1Pipe Lz f) (hg : InH1Pipe Lz g) :
      InH1Pipe Lz (fun x => f x - g x) :=
    ⟨hf.1.sub hg.1, fun i => ⟨_, real_weak_sub (real_weak hf i) (real_weak hg i)⟩⟩
  have h1 := hu t ht
  have h2 := hu t0 ht0
  have hnz1 := projected_h1 hL h1
  have hnz2 := projected_h1 hL h2
  rw [Real.dist_eq]
  refine (hdist hnz1 hnz2).trans_lt ?_
  rw [normH1Pipe_congr_ae hL (hsub hnz1 hnz2) (nonZeroAxialR_sub hL h1.1 h2.1).symm]
  exact (nonZeroAxialR_normH1_le hL (hsub h1 h2)).trans_lt
    (hcont t ht.1 (ht.2.trans_lt hT) (by rwa [Real.dist_eq] at hdt))

/-- Continuity of `t ↦ normL2Pipe Lz (fluctuation Lz μ t (u t))` on `Icc 0 T`. -/
lemma fluctuation_normL2_continuousOn {carrier : RealFlow} {Lz ν μ T Tmax : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hT : T < Tmax) :
    ContinuousOn (fun t => normL2Pipe Lz (fluctuation Lz μ t (u t))) (Icc 0 T) :=
  projected_norm_continuousOn hL hs hT (normL2Pipe Lz)
    (fun c _ _ => normL2Pipe_smul c _)
    (fun hf hg => (normL2Pipe_sub_le hf.1 hg.1).trans (normL2Pipe_le_normH1Pipe _))

/-- The weighted fluctuation gradient is bounded by the weighted H² norm of the response. -/
lemma fluctuation_grad_le_H2 {carrier : RealFlow} {Lz ν μ Tmax t : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    normGradL2Pipe Lz (fluctuation Lz μ t (u t)) ≤ Real.exp (μ * t) * normH2Pipe Lz (u t) := by
  have hu : InH1Pipe Lz (u t) := (hs.2.1 t ht.1.le ht.2).1.1
  unfold fluctuation
  rw [normGradL2Pipe_smul hL _ (projected_h1 hL hu), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((nonZeroAxialR_normGrad_le hL hu).trans
    ((normGradL2Pipe_le_normH1Pipe _).trans (normH1Pipe_le_normH2Pipe _))) (Real.exp_pos _).le

/-- On a positive slab the pressure gradient has a continuous representative
obtained by solving the driven equation for that term. -/
private theorem build_slab_none {carrier : RealFlow} {Lz ν μ T Tmax b c : ℝ} {u₀ : Space3 → Space3} {u : RealFlow}
    {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hs : DrivenOn carrier Lz ν u₀ Tmax u P)
    (hcar : CarrierSmooth Tmax carrier) (hb : 0 < b) (hbc : b ≤ c) (hcT : c ≤ T) (hT : T < Tmax) :
    let v := fun t => fluctuation Lz μ t (u t)
    ∃ s : KineticSlab ν μ,
      kineticSlabLaw carrier Lz μ T u P none s.initial s.final s.v s.dt s.lap s.adv s.lift s.gradP s.h s.G ∧
      s.initial = normL2Pipe Lz (v b) ∧ s.final = normL2Pipe Lz (v c) ∧
      ‖s.v‖ ^ 2 = ∫ t in Ioo b c, normL2Pipe Lz (v t) ^ 2 ∧
      ‖s.G‖ ^ 2 = ∫ t in Ioo b c, normGradL2Pipe Lz (v t) ^ 2 ∧
      ‖s.h‖ ^ 2 = ∫ t in Ioo b c, ∫ x, ‖forcingWithin Lz μ Tmax carrier (t, x)‖ ^ 2 ∂pipeMeasure Lz := by
  intro v
  have hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => u p.1 p.2) (closedTube Tmax) := hs.2.2.2.2.2.2.1.1
  have hreg := hs.2.2.2.2.2.1
  let w : Field := fun p => fluctuation Lz μ p.1 (u p.1) p.2
  have hw_c : ContDiffOn ℝ ∞ w (closedTube Tmax) := fluctuation_closed_smooth hL.le μ hu
  have hw_o : ContDiffOn ℝ ∞ w (Tube Tmax) := hw_c.mono (tube_sub_closedTube Tmax)
  have hsub_tube : Icc b c ×ˢ closedPipe ⊆ closedTube Tmax :=
    Set.prod_mono (fun t ht => ⟨hb.trans_le ht.1, ht.2.trans_lt (hcT.trans_lt hT)⟩) Set.Subset.rfl
  have hslice (t) (ht : t ∈ Ioo (0 : ℝ) Tmax) : ContDiffOn ℝ ∞ (v t) closedPipe :=
    hw_c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have htrace (t) (ht : t ∈ Ioo (0 : ℝ) Tmax) :
      kineticTrace Lz t (normL2Pipe Lz (v t)) w :=
    ⟨continuous_pipe_integrable ((hslice t ht).continuousOn.norm.pow 2),
      normL2Pipe_sq_eq_integral (continuousOn_closedPipe_memLp (hslice t ht).continuousOn)⟩
  have hsp : KineticSpatial Lz μ b c w P none := by
    intro t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hT)⟩
    obtain ⟨hp_sm, hp_per, hp_grad⟩ :=
      grad_fluctuation_scalar (μ := μ) (t := t) hL (hs.2.2.2.2.2.2.1.2 t htm).2.2
        (hreg t htm.1 htm.2).2.2.2.1
    exact ⟨hslice t htm, _, hp_sm, hp_per, fun x hx => hp_grad x hx⟩
  let fd := alongWithin Tmax Tdirection w
  let fl := lapWithin Tmax w
  let fa : Field := fun p => poiseuilleV p.2 • alongWithin Tmax Zdirection w p
  let fr : Field := fun p => mkSpace3 0 0 (WfieldR (timeSlice w p.1) p.2)
  let fh := forcingWithin Lz μ Tmax carrier
  let fq : Field := fun p => μ • w p + (2 : ℝ) • fr p + fh p - (fd p - ν • fl p + fa p)
  let fG : ℝ × Space3 → PiLp 2 (fun _ : Fin 3 => Space3) :=
    fun p => WithLp.toLp 2 (fun i : Fin 3 => alongWithin Tmax (axisDir i) w p)
  have hfv_c := hw_c.continuousOn.mono hsub_tube
  have hfd_c : ContinuousOn fd (Icc b c ×ˢ closedPipe) :=
    (alongWithin_smooth hw_c Tdirection).continuousOn.mono hsub_tube
  have hfl_c : ContinuousOn fl (Icc b c ×ˢ closedPipe) :=
    (lapWithin_smooth hw_c).continuousOn.mono hsub_tube
  have hfa_c : ContinuousOn fa (Icc b c ×ˢ closedPipe) :=
    ((poiseuilleV_closed_smooth Tmax).smul (alongWithin_smooth hw_c Zdirection)).continuousOn.mono hsub_tube
  have hfr_c : ContinuousOn fr (Icc b c ×ˢ closedPipe) :=
    (liftField_closed_smooth hw_c).continuousOn.mono hsub_tube
  have hfh_c : ContinuousOn fh (Icc b c ×ˢ closedPipe) :=
    (forcingWithin_smooth (u := carrier) (T := Tmax) (μ := μ) hL.le hcar).continuousOn.mono hsub_tube
  have hfq_c : ContinuousOn fq (Icc b c ×ˢ closedPipe) :=
    (((hfv_c.const_smul μ).add (hfr_c.const_smul (2 : ℝ))).add hfh_c).sub
      ((hfd_c.sub (hfl_c.const_smul ν)).add hfa_c)
  have hfG_c : ContinuousOn fG (Icc b c ×ˢ closedPipe) := by
    have hcomp (i : Fin 3) : ContinuousOn (alongWithin Tmax (axisDir i) w) (Icc b c ×ˢ closedPipe) :=
      (alongWithin_smooth hw_c (axisDir i)).continuousOn.mono hsub_tube
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => Space3)).comp_continuousOn (continuousOn_pi.mpr hcomp)
  let s : KineticSlab ν μ := {
    v := slabLp (b := b) (c := c) (Lz := Lz) hfv_c
    dt := slabLp (b := b) (c := c) (Lz := Lz) hfd_c
    lap := slabLp (b := b) (c := c) (Lz := Lz) hfl_c
    adv := slabLp (b := b) (c := c) (Lz := Lz) hfa_c
    lift := slabLp (b := b) (c := c) (Lz := Lz) hfr_c
    gradP := slabLp (b := b) (c := c) (Lz := Lz) hfq_c
    h := slabLp (b := b) (c := c) (Lz := Lz) hfh_c
    G := slabLp (b := b) (c := c) (Lz := Lz) hfG_c
    initial := normL2Pipe Lz (v b)
    final := normL2Pipe Lz (v c)
  }

  have haxis (p : ℝ × Space3) (hp : p ∈ Tube Tmax) (i : Fin 3) :
      partial3 i (v p.1) p.2 = fG p i :=
    (axis_slice hw_o hp i).trans (alongWithin_eq_along hp).symm
  refine ⟨s, ?_, rfl, rfl, ?_, ?_, slabLp_norm_sq hfh_c⟩
  · refine ⟨b, c, hb.le, hbc, hcT, ⟨hb, htrace b ⟨hb, (hbc.trans hcT).trans_lt hT⟩,
      htrace c ⟨hb.trans_le hbc, hcT.trans_lt hT⟩, hsp⟩, ?_⟩
    filter_upwards [slabLp_ae (b := b) (c := c) (Lz := Lz) hfv_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfd_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfl_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfa_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfr_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfq_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfh_c,
      slabLp_ae (b := b) (c := c) (Lz := Lz) hfG_c] with p hv hd hl ha hr hq hh hG
    by_cases hp : p.1 ∈ Ioo b c ∧ p.2 ∈ PipeFund Lz
    · simp only [hp] at hv hd hl ha hr hq hh hG ⊢
      have hpt : p ∈ Tube Tmax := ⟨⟨hb.trans hp.1.1, hp.1.2.trans (hcT.trans_lt hT)⟩, hp.2.1⟩
      rw [hv, hd, hl, ha, hr, hq, hh, hG]
      have hdt : deriv (fun s => v s p.2) p.1 = fd p :=
        (tube_rate hw_o hpt).deriv.trans (alongWithin_eq_along hpt).symm
      have hlap : lap3R (v p.1) p.2 = fl p := (lapWithin_eq hw_c hpt).symm
      have hadv : poiseuilleV p.2 • partial3 2 (v p.1) p.2 = fa p :=
        congrArg (poiseuilleV p.2 • ·) ((tube_axial hw_o hpt).trans (alongWithin_eq_along hpt).symm)
      have hforce : -fluctuation Lz μ p.1 (advect3R (carrier p.1) (carrier p.1)) p.2 = fh p :=
        (forcingWithin_eq (u := carrier) (T := Tmax) hcar hpt).symm
      refine ⟨rfl, hdt, hlap, hadv, rfl, ?_, hforce, haxis p hpt⟩
      change fluctuation Lz μ p.1 (grad3R (P p.1)) p.2 = fq p
      dsimp only [fq]
      rw [← hdt, ← hlap, ← hadv, ← hforce]
      exact eq_sub_of_add_eq' ((fluctuation_equation (μ := μ) hL hs hpt.1 hpt.2).trans (sub_eq_add_neg _ _))
    · simp only [hp] at hv hd hl ha hr hq hh hG ⊢
      exact ⟨hv, hd, hl, ha, hr, hq, hh, hG⟩
  · rw [slabLp_norm_sq hfv_c]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hT)⟩
    exact (htrace t htm).2.symm
  · rw [slabLp_norm_sq hfG_c]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨hb.trans ht.1, ht.2.trans (hcT.trans_lt hT)⟩
    have hwp : ∀ x ∈ PipeOpen, v t (shiftZ Lz x) = v t x := fun x _ => by
      unfold v fluctuation nonZeroAxialR
      rw [(hreg t htm.1 htm.2).2.1 x]
      rfl
    rw [normGradL2Pipe_eq_classical hL (hslice t htm) hwp]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (fund_measurable Lz)] with x hx
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => by rw [← haxis (t, x) ⟨htm, hx.1⟩ i]

private lemma nonZeroAxialR_weightedConvection (Lz μ t : ℝ) (u : Space3 → Space3) (x : Space3) :
    nonZeroAxialR Lz (weightedConvection μ t u) x = fluctuation Lz μ t (advect3R u u) x := by
  unfold nonZeroAxialR weightedConvection fluctuation axialMeanR
  rw [integral_smul, smul_comm, ← smul_sub]
  rfl

/-- Construct the undifferentiated kinetic data on [0,T] using positive subintervals. -/
theorem build_kinetic_data_none {carrier : RealFlow} {Lz ν μ T Tmax K C a B H : ℝ} {u₀ : Space3 → Space3}
    {u : RealFlow} {P : ℝ → Space3 → ℝ} (hL : 0 < Lz) (hν : 0 < ν) (hμ : 0 ≤ μ)
    (hs : DrivenOn carrier Lz ν u₀ Tmax u P) (hcar : CarrierSmooth Tmax carrier)
    (hTm : T ∈ Ioo (0 : ℝ) Tmax)
    (hK : 1 ≤ K) (hC : 32 * K ^ 2 ≤ C)
    (D : ℝ) (hDK : D ≤ K)
    (ha_u0 : normL2Pipe Lz u₀ ≤ K * a) (ha_nn : 0 ≤ a)
    {F_sig : TimeL2 (PipeSlice Lz)} (hH_norm : ‖F_sig‖ ≤ H)
    (hH_slices : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) T →
      ∀ᵐ x ∂pipeMeasure Lz, F_sig t x = nonZeroAxialR Lz (weightedConvection μ t (carrier t)) x) :
    let w : ℝ → Space3 → Space3 := fun t => fluctuation Lz μ t (u t)
    let v_LinfL2 := sSup ((fun t => normL2Pipe Lz (w t)) '' Icc 0 T)
    let gradv_L2 := timeL2 T (fun t => normGradL2Pipe Lz (w t))
    let v_L2 := timeL2 T (fun t => normL2Pipe Lz (w t))
    KineticData (kineticSlabLaw carrier Lz μ T u P none) (some D) C ν μ a v_L2 B H
      (2 * (v_LinfL2 ^ 2 + ν * gradv_L2 ^ 2)) := by
  -- These sign hypotheses match the energy estimate. The slab construction works for any signs.
  clear hν hμ ha_nn
  intro w v_LinfL2 gradv_L2 v_L2
  have hcont_v : ContinuousOn (fun t => normL2Pipe Lz (w t)) (Icc 0 T) :=
    fluctuation_normL2_continuousOn hL hs hTm.2
  have hgrad_cont : ContinuousOn (fun t => normGradL2Pipe Lz (w t)) (Icc 0 T) :=
    projected_norm_continuousOn hL hs hTm.2 (normGradL2Pipe Lz)
      (fun c _ hf => normGradL2Pipe_smul hL c hf)
      (fun hf hg => (normGradL2Pipe_sub_le hL hf hg).trans (normGradL2Pipe_le_normH1Pipe _))
  have hmem {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
      MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine (memLp_two_iff_integrable_sq_norm
      ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr ?_
    exact (hf.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hv_memLp := hmem hcont_v
  have hgrad_memLp := hmem hgrad_cont
  have hgrad_sq_int : IntegrableOn (fun t => normGradL2Pipe Lz (w t) ^ 2) (Ioo 0 T) :=
    (hgrad_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hslab_bounds (b c : ℝ) (hb : 0 < b) (hbc : b ≤ c) (hcT : c ≤ T) :
      ∃ s : KineticSlab ν μ,
        kineticSlabLaw carrier Lz μ T u P none s.initial s.final s.v s.dt s.lap s.adv s.lift s.gradP s.h s.G ∧
        s.initial = normL2Pipe Lz (w b) ∧
        s.final = normL2Pipe Lz (w c) ∧
        ‖s.v‖ ≤ v_L2 ∧ ‖s.h‖ ≤ H ∧
        ‖s.G‖ ^ 2 = ∫ t in Ioo b c, normGradL2Pipe Lz (w t) ^ 2 := by
    obtain ⟨s, hlaw, hi, hf, hv_sq, hG_sq, hh_sq⟩ :=
      build_slab_none (μ := μ) hL hs hcar hb hbc hcT hTm.2
    refine ⟨s, hlaw, hi, hf, ?_, ?_, hG_sq⟩
    · apply le_of_sq_le_sq _ ENNReal.toReal_nonneg
      rw [hv_sq]
      exact integral_Ioo_le_timeL2_sq hb.le hcT hv_memLp
    · apply le_of_sq_le_sq _ ((norm_nonneg F_sig).trans hH_norm)
      have hF_sq : ‖F_sig‖ ^ 2 = ∫ t : ℝ, ‖F_sig t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (x := F_sig), L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
      have hF_int : Integrable (fun t : ℝ => ‖F_sig t‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F_sig)).mp (Lp.memLp F_sig)
      rw [hh_sq]
      have hcongr : (∫ t in Ioo b c, ∫ x, ‖forcingWithin Lz μ Tmax carrier (t, x)‖ ^ 2 ∂pipeMeasure Lz) =
          ∫ t in Ioo b c, ‖F_sig t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hH_slices] with t ht hFt
        have ht0T : t ∈ Ioo (0 : ℝ) T := ⟨hb.trans ht.1, ht.2.trans_le hcT⟩
        have htm : t ∈ Ioo (0 : ℝ) Tmax := ⟨ht0T.1, ht0T.2.trans hTm.2⟩
        rw [← real_inner_self_eq_norm_sq (x := F_sig t), L2.inner_def]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (fund_measurable Lz), hFt ht0T] with x hx hFx
        rw [real_inner_self_eq_norm_sq, hFx, nonZeroAxialR_weightedConvection,
          forcingWithin_eq (u := carrier) (T := Tmax) hcar (p := (t, x)) ⟨htm, hx.1⟩, norm_neg]
      rw [hcongr]
      exact (setIntegral_le_integral hF_int (ae_of_all _ fun _ => sq_nonneg _)).trans
        (hF_sq.symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) hH_norm 2))
  -- Attained maximum `t_* ∈ Icc 0 T` of `normL2Pipe Lz (w t)`
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hTm.1.le⟩
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_v
  have hv_sup_eq : v_LinfL2 = normL2Pipe Lz (w t_star) :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨_, ⟨t_star, ht_star_mem, rfl⟩⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact ht_star_max ht)
      (fun y hy => ⟨normL2Pipe Lz (w t_star), ⟨t_star, ht_star_mem, rfl⟩, hy⟩)
  -- Initial L² bound.
  have hw0_le : normL2Pipe Lz (w 0) ≤ K * a := by
    have hu0_eq : u 0 =ᵐ[pipeMeasure Lz] u₀ := hs.2.2.1
    have hu0_mem : MemLp (u 0) 2 (pipeMeasure Lz) := (hs.2.1 0 le_rfl (hTm.1.trans hTm.2)).1.1.1
    have hw0_eq : normL2Pipe Lz (w 0) = normL2Pipe Lz (nonZeroAxialR Lz (u 0)) := by
      unfold w fluctuation; simp_rw [mul_zero, Real.exp_zero, one_smul]
    rw [hw0_eq]
    exact ((nonZeroAxialR_memLp_and_norm_le hL hu0_mem).2.trans_eq (normL2Pipe_congr_ae hu0_eq)).trans ha_u0
  have hw0_sq_le : normL2Pipe Lz (w 0) ^ 2 ≤ K ^ 2 * a ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hw0_le 2
  -- Approach the maximum by slabs with left endpoints tending to zero.
  -- If the maximum occurs at zero, use equal positive endpoints.
  let b_s : ℕ → ℝ := fun j => if t_star = 0 then T / ((j : ℝ) + 2) else t_star / ((j : ℝ) + 2)
  let c_s : ℕ → ℝ := fun j => if t_star = 0 then T / ((j : ℝ) + 2) else t_star
  have hb_s_pos (j : ℕ) : 0 < b_s j := by
    dsimp only [b_s]; split_ifs with h0
    · exact div_pos hTm.1 (by positivity)
    · exact div_pos (lt_of_le_of_ne ht_star_mem.1 (Ne.symm h0)) (by positivity)
  have hbc_s (j : ℕ) : b_s j ≤ c_s j := by
    dsimp only [b_s, c_s]; split_ifs with h0
    · exact le_rfl
    · exact div_le_self ht_star_mem.1 (by linarith)
  have hc_s_le (j : ℕ) : c_s j ≤ T := by
    dsimp only [c_s]; split_ifs with h0
    · exact div_le_self hTm.1.le (by linarith)
    · exact ht_star_mem.2
  have hbs_tend : Tendsto b_s atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    dsimp only [b_s]; split_ifs with h0
    · simpa [div_eq_mul_inv] using hinv.const_mul T
    · simpa [div_eq_mul_inv] using hinv.const_mul t_star
  choose s hs_law hs_i hs_f hs_v hs_h _ using fun j => hslab_bounds (b_s j) (c_s j) (hb_s_pos j) (hbc_s j) (hc_s_le j)
  -- Slabs ending at T exhaust the full dissipation integral.
  let b_t : ℕ → ℝ := fun j => T / ((j : ℝ) + 2)
  have hb_t_pos (j : ℕ) : 0 < b_t j := div_pos hTm.1 (by positivity)
  have hb_t_le (j : ℕ) : b_t j ≤ T := div_le_self hTm.1.le (by linarith)
  have hbt_tend : Tendsto b_t atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b_t, div_eq_mul_inv] using hinv.const_mul T
  choose t ht_law ht_i _ ht_v ht_h ht_G using fun j => hslab_bounds (b_t j) T (hb_t_pos j) (hb_t_le j) le_rfl
  -- Limits at `t = 0` and `t = t_*` / `T`
  have hlim_zero {seq : ℕ → ℝ} (hpos : ∀ j, 0 < seq j) (hle : ∀ j, seq j ≤ T)
      (htend : Tendsto seq atTop (𝓝 0)) :
      Tendsto (fun j => normL2Pipe Lz (w (seq j)) ^ 2) atTop (𝓝 (normL2Pipe Lz (w 0) ^ 2)) := by
    have h1 : Tendsto seq atTop (𝓝[Icc 0 T] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall fun j => ⟨(hpos j).le, hle j⟩)
    exact ((hcont_v 0 ⟨le_rfl, hTm.1.le⟩).tendsto.comp h1).pow 2
  refine ⟨K, s, t, v_LinfL2 ^ 2, gradv_L2 ^ 2, hK, hC, fun _ hD => Option.some.inj hD ▸ hDK, ?_, ?_, le_rfl, ?_⟩
  · -- `(s j).final ^ 2 → v_LinfL2 ^ 2`
    simp_rw [hs_f, hv_sup_eq]
    dsimp only [c_s]
    split_ifs with h0
    · rw [h0]
      exact hlim_zero hb_t_pos hb_t_le hbt_tend
    · exact tendsto_const_nhds
  · -- `‖(t j).G‖ ^ 2 → gradv_L2 ^ 2`
    simp_rw [ht_G]
    rw [timeL2_sq_eq_integral hgrad_memLp]
    exact tendsto_setIntegral_Ioo_left hTm.1 hgrad_sq_int hb_t_pos hb_t_le hbt_tend
  · -- Both sequences `s` and `t`
    intro seq hseq
    rcases hseq with rfl | rfl
    · refine ⟨normL2Pipe Lz (w 0) ^ 2, hw0_sq_le, ?_, fun j => ⟨hs_law j, hs_v j, hs_h j, by simp⟩⟩
      simp_rw [hs_i]
      exact hlim_zero hb_s_pos (fun j => (hbc_s j).trans (hc_s_le j)) hbs_tend
    · refine ⟨normL2Pipe Lz (w 0) ^ 2, hw0_sq_le, ?_, fun j => ⟨ht_law j, ht_v j, ht_h j, by simp⟩⟩
      simp_rw [ht_i]
      exact hlim_zero hb_t_pos hb_t_le hbt_tend

end Driven
end PipePoiseuille
