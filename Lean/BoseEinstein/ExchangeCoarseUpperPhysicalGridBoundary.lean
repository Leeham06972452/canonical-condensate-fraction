import BoseEinstein.ExchangeCoarseUpperPlateauGeometry
import BoseEinstein.ExchangeCoarsePhysicalMesh

/-! The physical mesh cell and the native upper chart agree away from grid boundaries. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal

open private meshCoordinate meshCoordinate_projects measurePreserving_meshCoordinate torusMeshInterval
  from BoseEinstein.TorusUniformMesh
open private localExchangeLift_mem_iff_positionLift_sub_mem from BoseEinstein.ExchangeCoarseUpperPlateauGeometry

noncomputable section

private theorem meshCoordinate_ae_eq_liftedCoordinate (L : SideLength) :
    meshCoordinate L =ᵐ[(volume : Measure (AddCircle L.val))] liftedCoordinate L := by
  let h := measurePreserving_meshCoordinate L
  have ha : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioc 0 L.val), y ∈ Ico 0 L.val := by
    rw [← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ico
  filter_upwards [h.quasiMeasurePreserving.ae ha] with x hx
  exact ((congrArg (liftedCoordinate L) (meshCoordinate_projects L x)).symm.trans
    (liftedCoordinate_project_of_mem_Ico L hx)).symm

/-- The canonical open-left mesh and the Cartesian half-open mesh differ
only on sets of zero torus volume, including the periodic seam. -/
theorem torusMeshCell_ae_eq_localTorusPositionLift_preimage
    (L : SideLength) {m : ℕ} (c : Child m) :
    torusMeshCell L c =ᵐ[(volume : Measure (Torus L))]
      localTorusPositionLift L ⁻¹' localHalfOpenCube
        (fun j ↦ torusMeshWidth L m * ((c j).val : ℝ)) (torusMeshWidth L m) := by
  let d := torusMeshWidth L m
  have hLift : ∀ᵐ x : Torus L ∂volume, ∀ j, meshCoordinate L (x j) = liftedCoordinate L (x j) := by
    apply ae_all_iff.mpr
    intro j
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val))) j).ae
      (meshCoordinate_ae_eq_liftedCoordinate L)
  have hCells : ∀ᵐ x : Torus L ∂volume, ∀ j,
      (meshCoordinate L (x j) ∈ Ioc (d * ((c j).val : ℝ)) (d * ((c j).val + 1 : ℕ))) =
        (meshCoordinate L (x j) ∈ Ico (d * ((c j).val : ℝ)) (d * ((c j).val + 1 : ℕ))) := by
    apply ae_all_iff.mpr
    intro j
    let h := measurePreserving_meshCoordinate L
    have hInterval : Ioc (d * ((c j).val : ℝ)) (d * ((c j).val + 1 : ℕ)) =ᵐ[(volume : Measure ℝ)]
        Ico (d * ((c j).val : ℝ)) (d * ((c j).val + 1 : ℕ)) := Ico_ae_eq_Ioc.symm
    have hRestrict := hInterval.filter_mono (ae_restrict_le (s := Ioc 0 L.val))
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val))) j).ae
      (h.quasiMeasurePreserving.ae hRestrict)
  filter_upwards [hLift, hCells] with x hx hCells
  apply propext
  simp only [torusMeshCell, torusMeshInterval, localHalfOpenCube, mem_univ_pi, mem_preimage,
    localTorusPositionLift]
  constructor
  · intro h j
    have hj := Eq.mp (hCells j) (h j)
    rw [hx j, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hj
    exact hj
  · intro h j
    apply Eq.mpr (hCells j)
    rw [hx j, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact h j

end
end BoseEinstein
