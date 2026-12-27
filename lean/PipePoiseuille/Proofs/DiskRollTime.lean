-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePoiseuille.Proofs.DiskRollSlice
public import PipePoiseuille.Proofs.DiskWeighted

@[expose] public section
noncomputable section
namespace PipePoiseuille
open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace


private lemma disk_coord_rate {Tmax t : ℝ} {h : ℝ → Space2 → Space2}
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => h p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk))
    (ht : t ∈ Ioo (0 : ℝ) Tmax) (j : Fin 2) {y : Space2} (hy : y ∈ Disk) :
    deriv (fun s => h s y) t j = deriv (fun s => h s y j) t := by
  let e : Space2 →L[ℝ] ℝ := PiLp.proj 2 _ j
  have hc : ContDiffOn ℝ ∞ (fun s => h s y) (Ioo 0 Tmax) :=
    hh.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => ⟨hs, disk_sub_closed hy⟩
  have hd := (hc.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  exact (e.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm

lemma disk_roll_parts {Tmax b c : ℝ} {h : ℝ → Space2 → Space2}
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => h p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk))
    (hw : ∀ t ∈ Ioo 0 Tmax, ∀ y : Space2, radSq2 y = 1 → h t y = 0)
    (hb : 0 < b) (hbc : b < c) (hc : c < Tmax) :
    let J := fun t => diskRollWork (fun y => deriv (fun s => h s y) t) (h t)
    IntegrableOn J (Ioo b c) ∧ (∫ t in Ioo b c, J t) =
        (normGradL2Disk (h c) ^ 2 - normGradL2Disk (h b) ^ 2) / 2 := by
  intro J
  let f := fun (i : Fin 2) (s : ℝ) (y : Space2) => h s y i
  let I := fun (i : Fin 2) (t : ℝ) => ∫ y in Disk, deriv (fun s => f i s y) t * (-lap2R (f i t) y)
  have hf (i : Fin 2) : ContDiffOn ℝ ∞ (fun p : ℝ × Space2 => f i p.1 p.2) (Ioo 0 Tmax ×ˢ ClosedDisk) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Space2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hh
  have hfw (i : Fin 2) : ∀ t ∈ Ioo 0 Tmax, ∀ y : Space2, radSq2 y = 1 → f i t y = 0 := by
    intro t ht y hy
    unfold f; rw [hw t ht y hy]; rfl
  have hI (i : Fin 2) : IntegrableOn (I i) (Ioo b c) :=
    disk_time_parts_integrable (hf i) (hfw i) hb hbc.le hc
  have hJ : J =ᵐ[volume.restrict (Ioo b c)] fun t => ∑ i : Fin 2, I i t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_congr_fun disk_isOpen.measurableSet fun y hy => ?_
    rw [disk_coord_rate hh ⟨hb.trans ht.1, ht.2.trans hc⟩ i hy]
  have hs (t : ℝ) (ht : t ∈ Ioo 0 Tmax) : ContDiffOn ℝ ∞ (h t) ClosedDisk :=
    hh.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  have hp (i : Fin 2) : (∫ t in Ioo b c, I i t) =
      (normGradL2Disk (f i c) ^ 2 - normGradL2Disk (f i b) ^ 2) / 2 :=
    disk_time_parts_scalar (hf i) (hfw i) hb hbc.le hc
  refine ⟨(integrable_finsetSum _ (fun i _ => hI i)).congr hJ.symm, ?_⟩
  rw [integral_congr_ae hJ, integral_finsetSum _ (fun i _ => hI i), Fin.sum_univ_two, hp, hp,
    disk_grad_split (hs c ⟨hb.trans hbc, hc⟩), disk_grad_split (hs b ⟨hb, hbc.trans hc⟩)]
  dsimp only [f]
  ring

end PipePoiseuille
