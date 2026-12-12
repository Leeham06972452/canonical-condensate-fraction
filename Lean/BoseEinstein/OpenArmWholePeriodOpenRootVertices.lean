import BoseEinstein.OpenArmWholePeriodOpenRootLaw
import BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

/-! The fixed open root leaves product volume on the unobserved joints and exposed bath positions. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev RootName (root : s.Active) := s.first root.val
abbrev OpenRootVertexData (root : s.Active) := WholePeriodOpenRootData b (s.RootName root)
abbrev OpenRootExposedArray (root : s.Active) := s.RootRemovedExposed root → Torus b.side

private theorem openRootVertexPosition_eq_of_ne (root : s.Active) (z : s.OpenRootVertexData root)
    (x y : Torus b.side) (q : Bool × Fin b.particles) (hq : q ≠ (true, root.val)) :
    wholePeriodVertexPosition b s.first ((subperiodDiagonalEndpointEquiv b (s.RootName root)).symm (x, z)) q =
      wholePeriodVertexPosition b s.first ((subperiodDiagonalEndpointEquiv b (s.RootName root)).symm (y, z)) q := by
  rcases q with ⟨c, i⟩
  cases c
  · rfl
  · have hi : s.first i ≠ s.RootName root := fun h ↦ hq (Prod.ext rfl (s.first.injective h))
    simp only [wholePeriodVertexPosition, ite_true, relabelConfiguration_apply]
    change (splitRootConfiguration b (s.RootName root)).symm (x, z.2) (s.first i) =
      (splitRootConfiguration b (s.RootName root)).symm (y, z.2) (s.first i)
    exact (mergeRootConfiguration_bath b (s.RootName root) x z.2 ⟨s.first i, hi⟩).trans
      (mergeRootConfiguration_bath b (s.RootName root) y z.2 ⟨s.first i, hi⟩).symm

/-- At fixed original midpoint and bath positions, split all other
vertices into per-arm strict joints and exposed records. -/
def openRootVertexRecords (root : s.Active) (z : s.OpenRootVertexData root) :
    s.JointArray × s.OpenRootExposedArray root :=
  let e := (subperiodDiagonalEndpointEquiv b (s.RootName root)).symm (0, z)
  let v := s.vertexRecords e
  (v.1, (s.splitRootExposed root v.2).2)

theorem measurable_openRootVertexRecords (root : s.Active) : Measurable (s.openRootVertexRecords root) := by
  let hv := s.vertexRecords.measurable.comp
    ((subperiodDiagonalEndpointEquiv b (s.RootName root)).symm.measurable.comp
      (measurable_const.prodMk measurable_id : Measurable (fun z : s.OpenRootVertexData root ↦ ((0 : Torus b.side), z))))
  exact hv.fst.prodMk ((s.splitRootExposed root).measurable.snd.comp hv.snd)

/-- Inserting a root position restores the full exposed record and keeps
all per-arm strict joints unchanged. -/
theorem vertexRecords_openRootInsert (root : s.Active) (z : s.OpenRootVertexData root) (x : Torus b.side) :
    s.vertexRecords ((subperiodDiagonalEndpointEquiv b (s.RootName root)).symm (x, z)) =
      ((s.openRootVertexRecords root z).1, (s.splitRootExposed root).symm (x, (s.openRootVertexRecords root z).2)) := by
  let e (u : Torus b.side) := (subperiodDiagonalEndpointEquiv b (s.RootName root)).symm (u, z)
  apply Prod.ext
  · funext a j i
    rw [Subsingleton.elim i (0 : Fin 1)]
    change (s.vertexRecords (e x)).1 a j 0 = (s.vertexRecords (e 0)).1 a j 0
    rw [s.vertexRecords_joint, s.vertexRecords_joint]
    exact s.openRootVertexPosition_eq_of_ne root z x 0 _ fun h ↦
      (s.rootExposedVertex root).property ⟨s.jointIndex (a, j), h⟩
  · apply (s.splitRootExposed root).injective
    rw [MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · rw [s.splitRootExposed_root, s.vertexRecords_exposed]
      simp only [rootExposedVertex, wholePeriodVertexPosition, ite_true]
      change relabelConfiguration b s.first ((splitRootConfiguration b (s.RootName root)).symm (x, z.2)) root.val = x
      rw [relabelConfiguration_apply, mergeRootConfiguration_root]
    · funext q
      change (s.vertexRecords (e x)).2 q.val = (s.vertexRecords (e 0)).2 q.val
      rw [s.vertexRecords_exposed, s.vertexRecords_exposed]
      exact s.openRootVertexPosition_eq_of_ne root z x 0 _ (fun h ↦ q.property (Subtype.ext h))

/-- Recover the open root data from the strict joints and exposed bath
vertices. The auxiliary common position disappears from this readout. -/
def openRootVertexUnsplit (root : s.Active) (p : s.JointArray × s.OpenRootExposedArray root) :
    s.OpenRootVertexData root :=
  (subperiodDiagonalEndpointEquiv b (s.RootName root)
    (s.vertexRecords.symm (p.1, (s.splitRootExposed root).symm (0, p.2)))).2

theorem measurable_openRootVertexUnsplit (root : s.Active) : Measurable (s.openRootVertexUnsplit root) :=
  (subperiodDiagonalEndpointEquiv b (s.RootName root)).measurable.snd.comp
    (s.vertexRecords.symm.measurable.comp (measurable_fst.prodMk
      ((s.splitRootExposed root).symm.measurable.comp (measurable_const.prodMk measurable_snd))))

theorem openRootVertexUnsplit_records (root : s.Active) (z : s.OpenRootVertexData root) :
    s.openRootVertexUnsplit root (s.openRootVertexRecords root z) = z := by
  unfold openRootVertexUnsplit
  rw [← s.vertexRecords_openRootInsert root z 0, s.vertexRecords.symm_apply_apply, MeasurableEquiv.apply_symm_apply]

theorem openRootVertexRecords_unsplit (root : s.Active) (p : s.JointArray × s.OpenRootExposedArray root) :
    s.openRootVertexRecords root (s.openRootVertexUnsplit root p) = p := by
  let e := subperiodDiagonalEndpointEquiv b (s.RootName root)
  let z := s.vertexRecords.symm (p.1, (s.splitRootExposed root).symm (0, p.2))
  have h := s.vertexRecords_openRootInsert root (e z).2 (e z).1
  rw [Prod.eta, e.symm_apply_apply] at h
  have hz : s.vertexRecords z = (p.1, (s.splitRootExposed root).symm (0, p.2)) :=
    s.vertexRecords.apply_symm_apply _
  rw [hz] at h
  change ((p.1, (s.splitRootExposed root).symm (0, p.2)) : s.JointArray × s.ExposedArray) = _ at h
  have h1 : (s.openRootVertexRecords root (s.openRootVertexUnsplit root p)).1 = p.1 :=
    congrArg (fun q : s.JointArray × s.ExposedArray ↦ q.1) h.symm
  refine Prod.ext h1 ?_
  have h' := congrArg (fun q : s.JointArray × s.ExposedArray ↦ (s.splitRootExposed root q.2).2) h
  simpa only [MeasurableEquiv.apply_symm_apply, openRootVertexUnsplit, e, z] using h'.symm

/-- Each remaining coordinate retains physical volume after separating
the fixed root point. This holds for the open-root data at all pins. -/
theorem measurePreserving_openRootVertexRecords [Fintype s.Exposed] (root : s.Active) :
    MeasurePreserving (s.openRootVertexRecords root)
      ((volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b (s.RootName root))))
      (s.jointVolume.prod (s.rootRemovedExposedVolume root)) := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b (s.RootName root)))
  let η := s.jointVolume
  let κ := s.rootRemovedExposedVolume root
  let e := subperiodDiagonalEndpointEquiv b (s.RootName root)
  let R := s.openRootVertexRecords root
  let H := (((e.symm.trans s.vertexRecords).trans
    ((MeasurableEquiv.refl s.JointArray).prodCongr (s.splitRootExposed root))).trans
    MeasurableEquiv.prodAssoc.symm).trans
      ((MeasurableEquiv.prodComm : s.JointArray × Torus b.side ≃ᵐ Torus b.side × s.JointArray).prodCongr
        (MeasurableEquiv.refl (s.OpenRootExposedArray root))) |>.trans MeasurableEquiv.prodAssoc
  have hH : MeasurePreserving H (μ.prod ν) (μ.prod (η.prod κ)) := by
    have h1 := (measurePreserving_subperiodDiagonalEndpointEquiv b (s.RootName root)).symm e
    have h2 := s.measurePreserving_vertexRecords
    have h3 := (MeasurePreserving.id η).prod (s.measurePreserving_splitRootExposed root)
    have h4 := (measurePreserving_prodAssoc η μ κ).symm MeasurableEquiv.prodAssoc
    have h5 := (Measure.measurePreserving_swap (μ := η) (ν := μ)).prod (MeasurePreserving.id κ)
    exact (measurePreserving_prodAssoc μ η κ).comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
  have hEq : (H : Torus b.side × s.OpenRootVertexData root → Torus b.side ×
      (s.JointArray × s.OpenRootExposedArray root)) = Prod.map id R := by
    funext p
    rcases p with ⟨x, z⟩
    have hv := s.vertexRecords_openRootInsert root z x
    change (((s.splitRootExposed root (s.vertexRecords (e.symm (x, z))).2).1,
      ((s.vertexRecords (e.symm (x, z))).1, (s.splitRootExposed root (s.vertexRecords (e.symm (x, z))).2).2))) = _
    rw [hv, MeasurableEquiv.apply_symm_apply]
    rfl
  refine ⟨s.measurable_openRootVertexRecords root, ?_⟩
  have hMap := hH.map_eq
  rw [hEq, ← Measure.map_prod_map _ _ measurable_id (s.measurable_openRootVertexRecords root), Measure.map_id] at hMap
  ext A hA
  have hMass := congrArg (fun ρ : Measure (Torus b.side × (s.JointArray × s.OpenRootExposedArray root)) ↦
    ρ (univ ×ˢ A)) hMap
  simp only [Measure.prod_prod] at hMass
  have hInv : (μ univ)⁻¹ * μ univ = 1 :=
    ENNReal.inv_mul_cancel (isOpen_univ.measure_ne_zero (μ := μ) ⟨0, mem_univ _⟩) (measure_ne_top μ univ)
  have hCancel := congrArg (fun a : ℝ≥0∞ ↦ (μ univ)⁻¹ * a) hMass
  simpa only [← mul_assoc, hInv, one_mul] using hCancel

end
end BoseEinstein.OpenArmWholePeriodStitch
