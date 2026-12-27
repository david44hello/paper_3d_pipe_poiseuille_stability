-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskStokesRegularity

/-! # Divergence under spatial and time differentiation on the disk -/

public section
namespace PipePoiseuille
open Set Filter Topology
open scoped ContDiff

/-- The componentwise positive Laplacian preserves zero divergence in the open disk. -/
theorem disk_div_neg_lap {w : Space2 → Space2} (hw : ContDiffOn ℝ ∞ w ClosedDisk)
    (hd : ∀ y ∈ Disk, div2R w y = 0) {y : Space2} (hy : y ∈ Disk) :
    div2R (lap2RVec w) y = 0 := by
  have hpartial {g : Space2 → ℝ} (hg : ContDiffOn ℝ ∞ g Disk) (i : Fin 2) :
      ContDiffOn ℝ ∞ (partial2 i g) Disk :=
    (hg.fderiv_of_isOpen disk_isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hsum (g : Fin 2 → Space2 → ℝ) (hg : ∀ j, ContDiffOn ℝ ∞ (g j) Disk)
      (i : Fin 2) {x : Space2} (hx : x ∈ Disk) :
      partial2 i (fun z => ∑ j, g j z) x = ∑ j, partial2 i (g j) x := by
    unfold partial2
    rw [fderiv_fun_sum (A := g) fun j _ =>
      ((hg j).contDiffAt (disk_isOpen.mem_nhds hx)).differentiableAt (by simp),
      sum_apply]
  -- Commute one partial derivative through the divergence, then apply this twice.
  have hstep (g : Fin 2 → Space2 → ℝ) (hg : ∀ j, ContDiffOn ℝ ∞ (g j) Disk)
      (hz : ∀ x ∈ Disk, ∑ j, partial2 j (g j) x = 0) (i : Fin 2) :
      ∀ x ∈ Disk, ∑ j, partial2 j (partial2 i (g j)) x = 0 := by
    intro x hx
    have hzero : (fun z => ∑ j, partial2 j (g j) z) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [disk_isOpen.mem_nhds hx] with z hz' using hz z hz'
    calc
      _ = ∑ j, partial2 i (partial2 j (g j)) x := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc := (hg j).contDiffAt (disk_isOpen.mem_nhds hx)
        have hdd := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
        have heval (a b : Fin 2) : partial2 a (partial2 b (g j)) x =
            fderiv ℝ (fderiv ℝ (g j)) x (basis2 a) (basis2 b) :=
          congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 a))
            ((ContinuousLinearMap.apply ℝ ℝ (basis2 b)).hasFDerivAt.comp x hdd.hasFDerivAt).fderiv
        rw [heval j i, heval i j]
        exact (hc.isSymmSndFDerivAt (by simp)).eq (basis2 j) (basis2 i)
      _ = partial2 i (fun z => ∑ j, partial2 j (g j) z) x :=
        (hsum _ (fun j => hpartial (hg j) j) i hx).symm
      _ = 0 := by rw [partial2, hzero.fderiv_eq]; simp
  let f (j : Fin 2) (z : Space2) := w z j
  have hf (j : Fin 2) : ContDiffOn ℝ ∞ (f j) Disk :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hw.mono disk_sub_closed)
  calc
    div2R (lap2RVec w) y = ∑ j, ∑ i, partial2 j (partial2 i (partial2 i (f j))) y := by
      unfold div2R
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (fun z => lap2RVec w z j) = lap2R (f j) := by fin_cases j <;> rfl
      rw [hj]
      exact hsum _ (fun i => hpartial (hpartial (hf j) i) i) j hy
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ =>
        hstep _ (fun j => hpartial (hf j) i) (hstep f hf hd i) i y hy

/-- The time derivative extends smoothly to the closed disk, with zero divergence
in the interior and zero trace at the wall. -/
theorem disk_div_time {Tmax t : ℝ} {h : ℝ → Space2 → Space2}
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => h p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hd : ∀ s ∈ Ioo 0 Tmax, ∀ y ∈ Disk, div2R (h s) y = 0)
    (hw : ∀ s ∈ Ioo 0 Tmax, ∀ y : Space2, radSq2 y = 1 → h s y = 0)
    (ht : t ∈ Ioo (0 : ℝ) Tmax) :
    ∃ v : Space2 → Space2, ContDiffOn ℝ ∞ v ClosedDisk ∧
      (∀ y ∈ Disk, v y = deriv (fun s => h s y) t) ∧
      (∀ y ∈ Disk, div2R v y = 0) ∧ (∀ y : Space2, radSq2 y = 1 → v y = 0) := by
  let U := Ioo (0 : ℝ) Tmax ×ˢ ClosedDisk
  let H (p : ℝ × Space2) := h p.1 p.2
  let v (y : Space2) := fderivWithin ℝ H U (t, y) (1, 0)
  have hu : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod closedDisk_unique
  have hline (z : Space2) : HasDerivAt (fun s : ℝ => (s, z)) (1, 0) t :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z).hasDerivAt
  have hv (y : Space2) (hy : y ∈ ClosedDisk) : HasDerivAt (fun s => h s y) (v y) t := by
    have hpath : ∀ᶠ s in 𝓝 t, (s, y) ∈ U := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ⟨hs, hy⟩
    exact (hh.differentiableOn (by simp) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt.comp_hasDerivAt t
      (hline y) hpath
  refine ⟨v, ?_, fun y hy => (hv y (disk_sub_closed hy)).deriv.symm, ?_, ?_⟩
  · have hsm : ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ H U p (1, 0)) U :=
      (hh.fderivWithin hu (m := ∞) (by simp)).clm_apply contDiffOn_const
    exact hsm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  · intro y hy
    -- Differentiate each term of the divergence in time, using symmetry on the interior.
    have hterm (j : Fin 2) : HasDerivAt (fun s => partial2 j (fun z => h s z j) y)
        (partial2 j (fun z => v z j) y) t := by
      let P : Space2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) j
      let F (p : ℝ × Space2) := h p.1 p.2 j
      have hF : ContDiffOn ℝ ∞ F (Ioo 0 Tmax ×ˢ Disk) :=
        P.contDiff.comp_contDiffOn (hh.mono (Set.prod_mono Subset.rfl disk_sub_closed))
      have hopen : IsOpen (Ioo (0 : ℝ) Tmax ×ˢ Disk) := isOpen_Ioo.prod disk_isOpen
      have hF_at {s : ℝ} {z : Space2} (hs : s ∈ Ioo 0 Tmax) (hz : z ∈ Disk) :
          ContDiffAt ℝ ∞ F (s, z) := hF.contDiffAt (hopen.mem_nhds ⟨hs, hz⟩)
      have hc := hF_at ht hy
      have hdd := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      have heval (d : ℝ × Space2) :=
        (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp (t, y) hdd.hasFDerivAt
      have ht_eq : (fun z => v z j) =ᶠ[𝓝 y] fun z => fderiv ℝ F (t, z) (1, 0) := by
        filter_upwards [disk_isOpen.mem_nhds hy] with z hz
        have hdz := (hF_at ht hz).differentiableAt (by simp)
        exact (P.hasFDerivAt.comp_hasDerivAt t (hv z (disk_sub_closed hz))).unique
          (hdz.hasFDerivAt.comp_hasDerivAt t (hline z))
      have hmix : partial2 j (fun z => v z j) y =
          fderiv ℝ (fderiv ℝ F) (t, y) (1, 0) (0, basis2 j) := by
        unfold partial2
        rw [ht_eq.fderiv_eq, (hc.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, basis2 j)]
        exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 j))
          ((heval (1, 0)).comp y (hasFDerivAt_prodMk_right t y)).fderiv
      rw [hmix]
      have htime := (heval (0, basis2 j)).comp_hasDerivAt t (hline y)
      refine htime.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hds := (hF_at hs hy).differentiableAt (by simp)
      exact congrArg (fun L : Space2 →L[ℝ] ℝ => L (basis2 j))
        (hds.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv
    have hdiv : HasDerivAt (fun s => div2R (h s) y) (div2R v y) t :=
      HasDerivAt.fun_sum fun j _ => hterm j
    apply hdiv.unique
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hd s hs y hy
  · intro y hy
    apply (hv y hy.le).unique
    refine (hasDerivAt_const t (0 : Space2)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hw s hs y hy

end PipePoiseuille
