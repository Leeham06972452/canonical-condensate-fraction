import BoseEinstein.IdealAnnulusPeriodicCell
import BoseEinstein.LocalCellCubes
import BoseEinstein.LocalPotentialOctant

/-!
# The physical one-position torus chart for the local cell estimates
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set

noncomputable section

/-- Lift a torus position into the half-open fundamental cube. -/
def localTorusPositionLift (L : SideLength) (x : Torus L) : Fin 3 → ℝ :=
  fun j ↦ liftedCoordinate L (x j)

/-- Project a Cartesian position onto the torus. -/
def localTorusPositionProject (L : SideLength) (x : Fin 3 → ℝ) : Torus L :=
  fun j ↦ (x j : AddCircle L.val)

theorem localTorusPositionProject_add (L : SideLength) (x y : Fin 3 → ℝ) :
    localTorusPositionProject L (x + y) =
      localTorusPositionProject L x + localTorusPositionProject L y := by
  funext j
  exact AddCircle.coe_add L.val (x j) (y j)

theorem localTorusPositionProject_sub (L : SideLength) (x y : Fin 3 → ℝ) :
    localTorusPositionProject L (x - y) =
      localTorusPositionProject L x - localTorusPositionProject L y := by
  funext j
  exact AddCircle.coe_sub L.val (x j) (y j)

@[simp] theorem localTorusPositionProject_lift (L : SideLength) (x : Torus L) :
    localTorusPositionProject L (localTorusPositionLift L x) = x := by
  funext j
  exact project_liftedCoordinate L (x j)

theorem localTorusPositionLift_project_of_mem (L : SideLength) (x : Fin 3 → ℝ)
    (hx : x ∈ localHalfOpenCube 0 L.val) :
    localTorusPositionLift L (localTorusPositionProject L x) = x := by
  funext j
  exact liftedCoordinate_project_of_mem_Ico L (by simpa only [Pi.zero_apply, zero_add] using hx j (mem_univ j))

theorem continuous_localTorusPositionProject (L : SideLength) : Continuous (localTorusPositionProject L) := by
  exact continuous_pi (fun j ↦ AddCircle.continuous_mk' L.val |>.comp (continuous_apply j))

/-- The position lift pushes torus volume onto Cartesian volume restricted
to the half-open fundamental cube. -/
theorem measurePreserving_localTorusPositionLift (L : SideLength) :
    MeasurePreserving (localTorusPositionLift L) (volume : Measure (Torus L))
      ((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 L.val)) := by
  change MeasurePreserving (localTorusPositionLift L)
    (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val))))
    ((Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ))).restrict (localHalfOpenCube 0 L.val))
  rw [localHalfOpenCube, Measure.restrict_pi_pi]
  simp only [Pi.zero_apply, zero_add]
  exact measurePreserving_pi _ _ (fun _ ↦ measurePreserving_liftedCoordinate L)

/-- Integrals over any measurable cell in the fundamental box agree
with integrals over its torus preimage. -/
theorem setIntegral_localTorusPositionLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : SideLength) {Q : Set (Fin 3 → ℝ)} (hQ : MeasurableSet Q)
    (hSub : Q ⊆ localHalfOpenCube 0 L.val) (f : (Fin 3 → ℝ) → F)
    (hf : AEStronglyMeasurable f (volume.restrict Q)) :
    (∫ x in localTorusPositionLift L ⁻¹' Q, f (localTorusPositionLift L x)) = ∫ x in Q, f x := by
  have h := (measurePreserving_localTorusPositionLift L).restrict_preimage hQ
  rw [Measure.restrict_restrict_of_subset hSub] at h
  have hMeas : AEStronglyMeasurable f
      (Measure.map (localTorusPositionLift L) ((volume : Measure (Torus L)).restrict
        (localTorusPositionLift L ⁻¹' Q))) := h.map_eq.symm ▸ hf
  rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hMeas).symm

/-- Pulling a measurable torus observable back by projection gives its
cell integral in Cartesian coordinates. -/
theorem setIntegral_localTorusPositionProject {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : SideLength) {Q : Set (Fin 3 → ℝ)} (hQ : MeasurableSet Q)
    (hSub : Q ⊆ localHalfOpenCube 0 L.val) (f : Torus L → F)
    (hf : AEStronglyMeasurable (f ∘ localTorusPositionProject L) (volume.restrict Q)) :
    (∫ x in Q, f (localTorusPositionProject L x)) = ∫ x in localTorusPositionLift L ⁻¹' Q, f x := by
  have h := setIntegral_localTorusPositionLift L hQ hSub (f ∘ localTorusPositionProject L) hf
  simpa only [Function.comp_apply, localTorusPositionProject_lift] using h.symm

/-- Projection can only shorten the distance used for the hard-core
constraint. -/
theorem torusDistance_localTorusPositionProject_le (L : SideLength) (x y : Fin 3 → ℝ) :
    torusDistance L (localTorusPositionProject L x) (localTorusPositionProject L y) ≤
      positionDisplacementNorm (x - y) := by
  unfold torusDistance positionDisplacementNorm
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum (fun j _ ↦ ?_)
  change dist (x j : AddCircle L.val) (y j : AddCircle L.val) ^ 2 ≤ (x j - y j) ^ 2
  rw [← sq_abs (x j - y j)]
  exact pow_le_pow_left₀ dist_nonneg (circleDist_project_le L (x j) (y j)) 2

end
end BoseEinstein
