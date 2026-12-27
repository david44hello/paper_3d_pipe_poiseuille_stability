-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.CoerciveResolvent
public import PipePoiseuille.Proofs.MeanFreeSpace

/-!
# The L² solution operator at parameter two
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set FourierTransform
open Filter Topology
open scoped ContDiff

variable {Lz ν : ℝ} {u v f g : Space3 → Space3C} {s : ℂ}

lemma IsResolventSol.forcing_ae (hu : IsResolventSol Lz ν s f u)
    (he : ∀ᵐ x ∂pipeMeasure Lz, f x = g x) : IsResolventSol Lz ν s g u := by
  obtain ⟨hd,hh,hc,hp,hw,p,h₁,h₂,h₃⟩ := hu
  exact ⟨hd,hh,hc,hp,hw,p,h₁,h₂,h₃.mp (he.mono fun _ hx hy => hy.trans hx)⟩

lemma positive_unique (hL : 0 < Lz) (hν : 0 < ν)
    (hu : SobolevResolvent Lz ν 2 f u) (hv : SobolevResolvent Lz ν 2 f v) :
    ∀ᵐ x ∂pipeMeasure Lz, u x = v x := by
  have hd : SobolevResolvent Lz ν 2 0 (u-v) := by
    simpa only [one_smul,neg_smul,← sub_eq_add_neg,sub_self] using hu.mix hL hv 1 (-1)
  filter_upwards [coercive_kernel hL hν hd] with x hx using sub_eq_zero.mp hx

abbrev MeanField (Lz : ℝ) := ↥(meanFree Lz)

/-- The output has a continuous representative solving the physical equation. -/
def AtTwo (Lz ν : ℝ) (T : MeanField Lz →L[ℂ] MeanField Lz) : Prop :=
  ∀ X : MeanField Lz, ∃ v, IsResolventSol Lz ν 2 X.val v ∧
    ∀ᵐ x ∂pipeMeasure Lz, (T X).val x = v x

def asField (hL : 0 < Lz) (hm : MemLp f 2 (pipeMeasure Lz))
    (hf : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) : MeanField Lz :=
  ⟨hm.toLp f, (meanFree_iff hL hm.coeFn_toLp).mpr hf⟩

lemma asField_ae (hL : 0 < Lz) (hm : MemLp f 2 (pipeMeasure Lz))
    (hf : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) :
    ∀ᵐ x ∂pipeMeasure Lz, (asField hL hm hf).val x = f x := hm.coeFn_toLp

lemma asField_norm (hL : 0 < Lz) (hm : MemLp f 2 (pipeMeasure Lz))
    (hf : ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) :
    ‖asField hL hm hf‖ = normL2Pipe Lz f := pipe_norm_ae (asField_ae hL hm hf)

lemma meanField_ae (hL : 0 < Lz) (X : MeanField Lz) :
    ∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz X.val x = 0 :=
  (meanFree_iff hL (ae_of_all _ fun _ => rfl)).mp X.property

lemma meanField_mix (X Y : MeanField Lz) (a b : ℂ) :
    ∀ᵐ x ∂pipeMeasure Lz, (a • X + b • Y).val x = (a • (X.val : Space3 → Space3C) +
        b • (Y.val : Space3 → Space3C)) x := by
  change ∀ᵐ x ∂pipeMeasure Lz, (a • X.val + b • Y.val) x = _
  filter_upwards [Lp.coeFn_smul a X.val,Lp.coeFn_smul b Y.val,
    Lp.coeFn_add (a • X.val) (b • Y.val)] with x h₁ h₂ h₃
  simp only [h₃,Pi.add_apply,h₁,h₂,Pi.smul_apply]

theorem static_inverse (hL : 0 < Lz) (hν : 0 < ν)
    (hsol : ∀ f, MemLp f 2 (pipeMeasure Lz) → (∀ᵐ x ∂pipeMeasure Lz, axialMeanC Lz f x = 0) →
      ∃ v, IsResolventSol Lz ν 2 f v) :
    ∃ T, AtTwo Lz ν T := by
  choose w hw using fun X : MeanField Lz => hsol X.val (Lp.memLp _) (meanField_ae hL X)
  let R (X : MeanField Lz) := asField hL (hw X).2.1.1.1 (hw X).2.1.2
  have he (X : MeanField Lz) : ∀ᵐ x ∂pipeMeasure Lz, (R X).val x = w X x :=
    asField_ae hL _ _
  have hl (X Y : MeanField Lz) (a b : ℂ) : R (a • X + b • Y) = a • R X + b • R Y := by
    have h := positive_unique hL hν ((hw _).forcing_ae (meanField_mix X Y a b)).sobolev
      ((hw X).sobolev.mix hL (hw Y).sobolev a b)
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [h,he (a • X + b • Y),he X,he Y,meanField_mix (R X) (R Y) a b]
      with x h₁ h₂ h₃ h₄ h₅
    simp only [h₂,h₁,h₅,Pi.add_apply,Pi.smul_apply,h₃,h₄]
  let A : MeanField Lz →ₗ[ℂ] MeanField Lz :=
    { toFun := R
      map_add' := fun X Y => by simpa using hl X Y 1 1
      map_smul' := fun a X => by simpa using hl X X a 0 }
  have hA (X : MeanField Lz) : ‖A X‖ ≤ 1 * ‖X‖ := by
    change ‖(R X).val‖ ≤ 1 * ‖X.val‖
    rw [one_mul,pipe_norm_ae (he X),pipe_norm_ae (v := X.val) (f := X.val) (ae_of_all _ fun _ => rfl)]
    exact (positive_estimate hL hν (Lp.memLp _) (hw X).sobolev).1
  exact ⟨A.mkContinuous 1 hA, fun X => ⟨_,hw X,he X⟩⟩

end PipePoiseuille
