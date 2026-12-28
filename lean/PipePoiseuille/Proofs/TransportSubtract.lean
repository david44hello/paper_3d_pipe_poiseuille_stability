-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DrivenDefs
public import PipePoiseuille.Proofs.HeatRemainder
public import PipePoiseuille.Proofs.ViscousAxialLift

/-!
# Subtraction of the transported Stokes flow

Both trajectories have the same source. Subtracting their equations leaves
the axial forcing `2 W(E) e_z` in equation (zeta). Their initial values agree,
so the difference extends by zero for the time Fourier transform.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology

variable {Lz ν σ T : ℝ} {V E : ℝ → PipeVelocity Lz} {U H : TimeL2 (PipeVelocity Lz)}
  {J : ℝ → H2Data Lz} {Y : TimeL2 (H2Data Lz)}
  {A : PipeVelocity Lz →L[ℂ] PipeVelocity Lz}

/-- Physical equation for the difference, including the zero extensions of
the velocity and the axial force and the mean constraint on the source. -/
theorem transport_subtract_equation (hL : 0 < Lz)
    (ho : ForcedOrbit Lz ν σ T V U H) (he : TransportOrbit Lz ν σ T H E J)
    (hy : ∀ᵐ t : ℝ, Y t = J t)
    (hA : ∀ (X : PipeVelocity Lz) (f : Space3 → Space3C),
      (∀ᵐ x ∂pipeMeasure Lz, X x = f x) → ∀ᵐ x ∂pipeMeasure Lz, A X x = viscousLift f x) :
    let η := (firstEntry Lz).compLp Y
    let G := A.compLp η
    ∀ᵐ t : ℝ, (t ≤ 0 → (U - η) t = 0 ∧ G t = 0) ∧
      (0 < t → (U - η) t = (V - E) t ∧
        ∃ f : Space3 → Space3C, (∀ᵐ x ∂pipeMeasure Lz, (G t - deriv (V - E) t) x = f x) ∧
          (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) ∧
          SobolevResolvent Lz ν ((-σ : ℝ) : ℂ) f ((V - E) t)) := by
  intro η G
  have hV := orbit_state hL ho.1 (ho.2.2.2.mono fun t ht hp => ⟨(ht.2 hp).1, (ht.2 hp).2.2.1⟩)
  have hE := orbit_state hL he.cont (U := E)
    (he.field.mono fun t ht hp => ⟨rfl, (ht.2 hp).2.2.1⟩)
  have hstate (r : ℝ) (hr : 0 < r) : (V - E) r ∈ stateSpace Lz :=
    (stateSpace Lz).sub_mem (hV r hr) (hE r hr)
  have hη : ∀ᵐ t : ℝ, η t = J t none := by
    filter_upwards [(firstEntry Lz).coeFn_compLp Y, hy] with t h₁ h₂
    rw [h₁, h₂]
    rfl
  filter_upwards [ho.2.2.2, he.field, Lp.coeFn_sub U η, hη, A.coeFn_compLp η,
    Measure.ae_ne volume T] with t hv heq hu hj hg hT
  rw [hu, Pi.sub_apply, hg, hj]
  constructor
  · intro ht
    rw [(hv.1 ht).1, heq.1 ht]
    simp
  intro ht
  obtain ⟨hvu, du, hu', _, p, hp, hpper, hpde⟩ := hv.2 ht
  obtain ⟨hje, de, he', _, _, q, hq, hqper, hqde⟩ := heq.2 ht
  rw [hje, ← hvu]
  refine ⟨rfl, ?_⟩
  have hdv := ho.2.1 t ht hT
  have hde := he.diff t ht hT
  have hd : deriv (V - E) t ∈ stateSpace Lz :=
    deriv_mem (stateSpace Lz) (by filter_upwards [Ioi_mem_nhds ht] with r hr using hstate r hr)
      (hdv.sub hde)
  have hlift := hA (E t) (E t) (ae_of_all _ fun _ => rfl)
  have hm : A (E t) ∈ meanFree Lz :=
    (meanFree_iff hL hlift).mpr (viscous_lift_mean hL (Lp.memLp _) he'.2)
  let f₁ := fun x => H t x - deriv V t x
  let f₂ := fun x => H t x - deriv E t x - viscousLift (E t) x
  have hf : ∀ᵐ x ∂pipeMeasure Lz, (A (E t) - deriv (V - E) t) x = (f₁ - f₂) x := by
    rw [_root_.deriv_sub hdv hde]
    filter_upwards [hlift, Lp.coeFn_sub (A (E t)) (deriv V t - deriv E t),
      Lp.coeFn_sub (deriv V t) (deriv E t)] with x h₁ h₂ h₃
    rw [h₂, Pi.sub_apply, h₁, h₃, Pi.sub_apply, Pi.sub_apply]
    unfold f₁ f₂
    abel
  refine ⟨f₁ - f₂, hf, (meanFree_iff hL hf).mp ((meanFree Lz).sub_mem hm hd.1), ?_⟩
  have s₁ : SobolevResolvent Lz ν ((-σ : ℝ) : ℂ) f₁ (V t) := by
    rw [hvu]
    refine ⟨du, hu', p, hp, hpper, ?_⟩
    filter_upwards [hpde] with x hx
    rw [← Complex.coe_smul σ] at hx
    rw [Complex.ofReal_neg, neg_smul, ← sub_eq_zero]
    refine Eq.trans ?_ (sub_eq_zero.mpr hx)
    unfold f₁
    abel
  have s₂ : SobolevResolvent Lz ν ((-σ : ℝ) : ℂ) f₂ (E t) := by
    refine ⟨de, he', q, hq, hqper, ?_⟩
    filter_upwards [hqde] with x hx
    have hneg : mkSpace3C 0 0 (-2 * WfieldC (E t) x) = -viscousLift (E t) x := by
      ext i
      fin_cases i <;> simp [viscousLift, mkSpace3C]
    rw [← Complex.coe_smul σ] at hx
    rw [hneg, Complex.ofReal_neg, neg_smul, ← sub_eq_zero]
    refine Eq.trans ?_ (sub_eq_zero.mpr hx)
    unfold f₂
    abel
  have hs : SobolevResolvent Lz ν ((-σ : ℝ) : ℂ) (f₁ - f₂)
      ((V t : Space3 → Space3C) - (E t : Space3 → Space3C)) := by
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using s₁.mix hL s₂ 1 (-1)
  refine hs.congr ((state_iff hL (ae_of_all _ fun _ => rfl)).mp (hstate t ht)) ?_
  exact (Lp.coeFn_sub (V t) (E t)).symm

/-- The Fourier transform of the remainder solves the resolvent equation
with the transformed axial lift on the right-hand side. -/
theorem transport_subtract (hL : 0 < Lz) (HL : LinearInputs Lz hL) (hn : 0 < ν)
    (hk : ∀ v, IsResolventSol Lz ν ((-σ : ℝ) : ℂ) 0 v → ∀ᵐ x ∂pipeMeasure Lz, v x = 0)
    (ho : ForcedOrbit Lz ν σ T V U H) (he : TransportOrbit Lz ν σ T H E J)
    (h₀ : E 0 = V 0) (hy : ∀ᵐ t : ℝ, Y t = J t)
    (hA : ∀ (X : PipeVelocity Lz) (f : Space3 → Space3C),
      (∀ᵐ x ∂pipeMeasure Lz, X x = f x) → ∀ᵐ x ∂pipeMeasure Lz, A X x = viscousLift f x) :
    let η := (firstEntry Lz).compLp Y
    let G := A.compLp η
    ∀ᵐ ξ : ℝ, ∃ v : Space3 → Space3C, (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz ((𝓕 G) ξ) x = 0) ∧
      IsResolventSol Lz ν (verticalLine σ ξ) ((𝓕 G) ξ) v ∧
      ∀ᵐ x ∂pipeMeasure Lz, (𝓕 (U - η)) ξ x = v x := by
  exact equation_fourier HL hn hk (S := {T}) (countable_singleton T) (ho.1.sub he.cont)
    (by simp [h₀]) (fun t ht hs => (ho.2.1 t ht hs).sub (he.diff t ht hs))
    (transport_subtract_equation hL ho he hy hA)

end PipePoiseuille
