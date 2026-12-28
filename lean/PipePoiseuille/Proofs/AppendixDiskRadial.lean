-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskAnalysis

/-!
# A positive polynomial supersolution on the unit disk

With z = (5.781/4) r² use the first six terms of the series for
J₀(2√z). The truncation leaves a nonnegative residual in the
eigenvalue equation and is still positive at the boundary.
-/

@[expose] public section
noncomputable section
namespace PipePoiseuille
open Set
open scoped ContDiff

namespace DiskRadial

def b : ℝ := 5781/4000
def p (z : ℝ) := 1 - z + z^2/4 - z^3/36 + z^4/576 - z^5/14400
def q (z : ℝ) := -1 + z/2 - z^2/12 + z^3/144 - z^4/2880
def w (z : ℝ) := 1/2 - z/6 + z^2/48 - z^3/720

lemma p_deriv (z : ℝ) : HasDerivAt p (q z) z := by
  have h := hasDerivAt_id' z
  have h2 := ((hasDerivAt_const z (1 : ℝ)).sub h).add ((h.pow 2).div_const 4)
  have h4 := (h2.sub ((h.pow 3).div_const 36)).add ((h.pow 4).div_const 576)
  refine (h4.sub ((h.pow 5).div_const 14400)).congr_deriv ?_
  simp only [q]
  ring

lemma q_deriv (z : ℝ) : HasDerivAt q (w z) z := by
  have h := hasDerivAt_id' z
  refine (((((hasDerivAt_const z (-1 : ℝ)).add (h.div_const 2)).sub ((h.pow 2).div_const 12)).add
    ((h.pow 3).div_const 144)).sub ((h.pow 4).div_const 2880)).congr_deriv ?_
  simp only [w]
  ring

lemma p_pos {z : ℝ} (hz : z ∈ Icc 0 b) : 0 < p z := by
  have hm : AntitoneOn p (Icc 0 b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (p_deriv x).continuousAt.continuousWithinAt) (f' := q)
    · exact fun x _ => (p_deriv x).hasDerivWithinAt
    rw [interior_Icc]
    intro x hx
    have ht : x ≤ 3/2 := hx.2.le.trans (by norm_num [b])
    have h3 := pow_le_pow_left₀ hx.1.le ht 3
    unfold q
    linarith only [ht, h3, sq_nonneg x, pow_nonneg hx.1.le 4]
  exact lt_of_lt_of_le (by norm_num [p, b] : 0 < p b)
    (hm hz (right_mem_Icc.mpr (hz.1.trans hz.2)) hz.2)

def z (x : Space2) := b * radSq2 x

lemma z_smooth : ContDiff ℝ ∞ z := contDiff_const.mul radSq2_contDiff

lemma p_smooth : ContDiff ℝ ∞ (p ∘ z) := by
  have hc : ContDiff ℝ ∞ p := by unfold p; fun_prop
  exact hc.comp z_smooth

lemma z_deriv (x : Space2) (i : Fin 2) : partial2 i z x = 2 * b * x i := by
  have hd (j : Fin 2) : HasFDerivAt (fun y : Space2 => y j ^ 2)
      ((2 * x j) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ)) x := by
    simpa [pow_one] using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).hasFDerivAt.pow 2
  have hz := ((hd 0).add (hd 1)).const_mul b
  simp only [Pi.add_apply] at hz
  unfold partial2 z radSq2
  rw [hz.fderiv]
  fin_cases i <;> simp [basis2, smul_eq_mul] <;> ring

lemma p_partial (i : Fin 2) :
    partial2 i (p ∘ z) = fun x => q (z x) * (2 * b * x i) := by
  funext x
  have h := (p_deriv (z x)).comp_hasFDerivAt x
    ((z_smooth.differentiable (by simp)) x).hasFDerivAt
  rw [← z_deriv]
  unfold partial2
  rw [h.fderiv]
  rfl

lemma p_second (x : Space2) (i : Fin 2) :
    partial2 i (partial2 i (p ∘ z)) x =
      w (z x) * (2 * b * x i)^2 + q (z x) * (2*b) := by
  have h := (q_deriv (z x)).comp_hasFDerivAt x
    ((z_smooth.differentiable (by simp)) x).hasFDerivAt
  have hc : HasFDerivAt (fun y : Space2 => 2 * b * y i)
      ((2*b) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ)) x :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).hasFDerivAt.const_mul (2*b)
  have hz := z_deriv x i
  unfold partial2 basis2 at hz
  rw [p_partial]
  change partial2 i (fun y => (q ∘ z) y * (2*b*y i)) x = _
  unfold partial2
  rw [(h.fun_mul hc).fderiv]
  simp [smul_eq_mul, hz, basis2]
  ring

lemma residual (x : Space2) :
    (5781 / 1000 : ℝ) * (p ∘ z) x ≤ - (∑ i : Fin 2, partial2 i (partial2 i (p ∘ z)) x) := by
  rw [Fin.sum_univ_two, p_second, p_second, Function.comp_apply]
  have hid : (2 * b * x 0)^2 + (2 * b * x 1)^2 = 4 * b * z x := by
    unfold z radSq2
    ring
  have hz : 0 ≤ z x := by unfold z radSq2 b; positivity
  have hres : 0 ≤ - (w (z x) * (4*b*z x) + q (z x) * (4*b)) - 5781/1000 * p (z x) := by
    rw [show - (w (z x) * (4*b*z x) + q (z x) * (4*b)) - 5781/1000 * p (z x) =
        5781/1000 * ((z x)^5/14400) by unfold p q w b; ring]
    positivity
  linarith only [hres, congrArg (fun y => w (z x) * y) hid]

end DiskRadial
end PipePoiseuille
