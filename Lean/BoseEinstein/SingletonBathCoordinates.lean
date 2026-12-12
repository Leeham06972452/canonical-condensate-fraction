import BoseEinstein.HardSphereCellAnnihilationOperator
import BoseEinstein.SingletonPermutation

/-!
# Annihilation coordinates on the smaller particle sector

The unremoved labels are identified with the labels of the smaller
sector. The identification preserves physical volume, hard-sphere
separation and relabelling of the remaining particles.
-/

namespace BoseEinstein

open MeasureTheory Filter

noncomputable section

/-- The smaller-sector labels are the full labels other than the root. -/
def singletonBathLabel {m : ℕ} (root : Fin (m + 1)) : Fin m ≃ {i : Fin (m + 1) // i ≠ root} := by
  let e := singletonLabelSplit root
  let f (i : Fin m) : {i : Fin (m + 1) // i ≠ root} := ⟨e (.inl i), by
    intro h
    exact Sum.inl_ne_inr (e.injective (h.trans (singletonLabelSplit_inr root 0).symm))⟩
  refine Equiv.ofBijective f ⟨fun i j h ↦ Sum.inl.inj (e.injective (congrArg Subtype.val h)), ?_⟩
  intro i
  obtain ⟨s, hs⟩ := e.surjective i.val
  cases s with
  | inl j => exact ⟨j, Subtype.ext hs⟩
  | inr j => exact (i.property (hs.symm.trans (singletonLabelSplit_inr root j))).elim

@[simp] theorem singletonBathLabel_val {m : ℕ} (root : Fin (m + 1)) (j : Fin m) :
    (singletonBathLabel root j).val = singletonLabelSplit root (.inl j) := rfl

/-- Reindex a smaller-sector position as the bath of the full sector. -/
def singletonBathConfiguration (b : Box) (m : ℕ) (root : Fin (m + 1)) :
    Configuration (b.withParticles m) ≃ᵐ BathConfiguration (b.withParticles (m + 1)) root :=
  MeasurableEquiv.piCongrLeft (fun _ : {i : Fin (m + 1) // i ≠ root} ↦ Torus b.side)
    (singletonBathLabel root)

theorem measurePreserving_singletonBathConfiguration (b : Box) (m : ℕ) (root : Fin (m + 1)) :
    MeasurePreserving (singletonBathConfiguration b m root) volume volume :=
  volume_measurePreserving_piCongrLeft
    (fun _ : {i : Fin (m + 1) // i ≠ root} ↦ Torus b.side) (singletonBathLabel root)

@[simp] theorem singletonBathConfiguration_apply_label (b : Box) (m : ℕ) (root : Fin (m + 1))
    (Y : Configuration (b.withParticles m)) (j : Fin m) :
    singletonBathConfiguration b m root Y (singletonBathLabel root j) = Y j :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

/-- Combine a root position with a configuration of the smaller sector. -/
def mergeSingletonBath (b : Box) (m : ℕ) (root : Fin (m + 1))
    (p : Torus b.side × Configuration (b.withParticles m)) : Configuration (b.withParticles (m + 1)) :=
  (splitRootConfiguration (b.withParticles (m + 1)) root).symm
    (p.1, singletonBathConfiguration b m root p.2)

@[simp] theorem mergeSingletonBath_root (b : Box) (m : ℕ) (root : Fin (m + 1))
    (x : Torus b.side) (Y : Configuration (b.withParticles m)) :
    mergeSingletonBath b m root (x, Y) root = x := mergeRootConfiguration_root _ _ _ _

@[simp] theorem mergeSingletonBath_bath (b : Box) (m : ℕ) (root : Fin (m + 1))
    (x : Torus b.side) (Y : Configuration (b.withParticles m)) (i : Fin m) :
    mergeSingletonBath b m root (x, Y) (singletonLabelSplit root (.inl i)) = Y i := by
  unfold mergeSingletonBath
  rw [← singletonBathLabel_val, mergeRootConfiguration_bath, singletonBathConfiguration_apply_label]

theorem measurePreserving_mergeSingletonBath (b : Box) (m : ℕ) (root : Fin (m + 1)) :
    MeasurePreserving (mergeSingletonBath b m root)
      ((volume : Measure (Torus b.side)).prod (volume : Measure (Configuration (b.withParticles m)))) volume := by
  let e := splitRootConfiguration (b.withParticles (m + 1)) root
  let f := singletonBathConfiguration b m root
  have hf : MeasurePreserving (Prod.map id f)
      ((volume : Measure (Torus b.side)).prod (volume : Measure (Configuration (b.withParticles m))))
      ((volume : Measure (Torus b.side)).prod (volume : Measure (BathConfiguration (b.withParticles (m + 1)) root))) :=
    (MeasurePreserving.id _).prod (measurePreserving_singletonBathConfiguration b m root)
  exact ((measurePreserving_splitRootConfiguration (b.withParticles (m + 1)) root).symm e).comp hf

/-- Every allowed full configuration has an allowed smaller-sector bath. -/
theorem mem_hardSphereDomain_bath_of_merge (b : Box) (m : ℕ) (root : Fin (m + 1)) {a : ℝ}
    {x : Torus b.side} {Y : Configuration (b.withParticles m)}
    (hXY : mergeSingletonBath b m root (x, Y) ∈ hardSphereDomain (b.withParticles (m + 1)) a) :
    Y ∈ hardSphereDomain (b.withParticles m) a := by
  apply (mem_hardSphereDomain_iff_ne _ _ _).mpr
  intro i j hij
  have hNe : singletonLabelSplit root (.inl i) ≠ singletonLabelSplit root (.inl j) :=
    fun h ↦ hij (Sum.inl.inj ((singletonLabelSplit root).injective h))
  have h := (mem_hardSphereDomain_iff_ne _ _ _).mp hXY _ _ hNe
  simpa only [mergeSingletonBath_bath] using h

/-- Relabelling the bath fixes the removed particle's position. -/
theorem mergeSingletonBath_relabel (b : Box) (m : ℕ) (root : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (x : Torus b.side) (Y : Configuration (b.withParticles m)) :
    mergeSingletonBath b m root (x, relabelConfiguration (b.withParticles m) τ Y) =
      relabelConfiguration (b.withParticles (m + 1)) (adjoinSingletonPermutation root τ)
        (mergeSingletonBath b m root (x, Y)) := by
  funext i
  obtain ⟨j, rfl⟩ := (singletonLabelSplit root).surjective i
  cases j with
  | inl j =>
    simp only [mergeSingletonBath_bath, relabelConfiguration_apply, adjoinSingletonPermutation_bath]
  | inr j =>
    simp only [singletonLabelSplit_inr, mergeSingletonBath_root, relabelConfiguration_apply,
      adjoinSingletonPermutation_fixed]

end
end BoseEinstein
