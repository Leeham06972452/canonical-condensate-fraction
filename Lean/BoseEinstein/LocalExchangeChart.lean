import BoseEinstein.LocalTorusPositionChart

/-!
# Common coordinate cells for local particle exchange

The same half-open Cartesian cube is placed into each torus by translation
and projection. The induced transport preserves the restricted measures.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

/-- Coordinates relative to the corner of a local exchange cell. -/
def localExchangeLift (L : SideLength) (a : Torus L) (x : Torus L) : Fin 3 → ℝ :=
  localTorusPositionLift L (x - a)

/-- Placement of common coordinates into a torus at the chosen corner. -/
def localExchangeProject (L : SideLength) (a : Torus L) (x : Fin 3 → ℝ) : Torus L :=
  localTorusPositionProject L x + a

/-- The part of the torus covered by the common exchange cell. -/
def localExchangeCell (L : SideLength) (a : Torus L) (s : ℝ) : Set (Torus L) :=
  localExchangeLift L a ⁻¹' localHalfOpenCube 0 s

/-- The transport from the physical cell to the auxiliary cell. -/
def localExchangeTransport (L M : SideLength) (a : Torus L) (b : Torus M) :
    Torus L → Torus M :=
  localExchangeProject M b ∘ localExchangeLift L a

theorem localExchange_cube_subset {s t : ℝ} (h : s ≤ t) :
    localHalfOpenCube 0 s ⊆ localHalfOpenCube 0 t := by
  intro x hx j hj
  exact ⟨(hx j hj).1, (hx j hj).2.trans_le (by simpa only [Pi.zero_apply, zero_add] using h)⟩

@[simp] theorem localExchangeProject_lift (L : SideLength) (a x : Torus L) :
    localExchangeProject L a (localExchangeLift L a x) = x := by
  simp [localExchangeProject, localExchangeLift]

theorem localExchangeLift_project (L : SideLength) (a : Torus L) (x : Fin 3 → ℝ)
    (hx : x ∈ localHalfOpenCube 0 L.val) :
    localExchangeLift L a (localExchangeProject L a x) = x := by
  simpa [localExchangeLift, localExchangeProject] using localTorusPositionLift_project_of_mem L x hx

theorem continuous_localExchangeProject (L : SideLength) (a : Torus L) :
    Continuous (localExchangeProject L a) :=
  (continuous_localTorusPositionProject L).add continuous_const

/-- The translated position lift has the same volume law as the lift at zero. -/
theorem measurePreserving_localExchangeLift (L : SideLength) (a : Torus L) :
    MeasurePreserving (localExchangeLift L a) (volume : Measure (Torus L))
      ((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 L.val)) := by
  unfold localExchangeLift
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_localTorusPositionLift L).comp
      (measurePreserving_add_right (volume : Measure (Torus L)) (-a))

theorem measurableSet_localExchangeCell (L : SideLength) (a : Torus L) (s : ℝ) :
    MeasurableSet (localExchangeCell L a s) :=
  (measurePreserving_localExchangeLift L a).measurable (measurableSet_localHalfOpenCube _ _)

theorem measurePreserving_localExchangeLift_restrict
    (L : SideLength) (a : Torus L) {s : ℝ} (hs : s ≤ L.val) :
    MeasurePreserving (localExchangeLift L a)
      ((volume : Measure (Torus L)).restrict (localExchangeCell L a s))
      ((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 s)) := by
  have h := (measurePreserving_localExchangeLift L a).restrict_preimage
    (measurableSet_localHalfOpenCube (0 : Fin 3 → ℝ) s)
  rwa [Measure.restrict_restrict_of_subset (localExchange_cube_subset hs)] at h

theorem measurePreserving_localExchangeProject_restrict
    (L : SideLength) (a : Torus L) {s : ℝ} (hs : s ≤ L.val) :
    MeasurePreserving (localExchangeProject L a)
      ((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 s))
      ((volume : Measure (Torus L)).restrict (localExchangeCell L a s)) := by
  let μ := (volume : Measure (Torus L)).restrict (localExchangeCell L a s)
  have hLift := measurePreserving_localExchangeLift_restrict L a hs
  have hProj := (continuous_localExchangeProject L a).measurable
  refine ⟨hProj, ?_⟩
  change (((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 s)).map
    (localExchangeProject L a)) = μ
  rw [← hLift.map_eq, Measure.map_map hProj hLift.measurable]
  have hComp : localExchangeProject L a ∘ localExchangeLift L a = id :=
    funext (localExchangeProject_lift L a)
  rw [hComp, Measure.map_id]

theorem measurable_localExchangeTransport (L M : SideLength) (a : Torus L) (b : Torus M) :
    Measurable (localExchangeTransport L M a b) :=
  (continuous_localExchangeProject M b).measurable.comp
    (measurePreserving_localExchangeLift L a).measurable

/-- In common Euclidean coordinates the transport leaves the coordinates unchanged. -/
theorem localExchangeTransport_project (L M : SideLength) (a : Torus L) (b : Torus M)
    {x : Fin 3 → ℝ} (hx : x ∈ localHalfOpenCube 0 L.val) :
    localExchangeTransport L M a b (localExchangeProject L a x) = localExchangeProject M b x := by
  exact congrArg (localExchangeProject M b) (localExchangeLift_project L a x hx)

/-- The common lift is unchanged by transport between the two tori. -/
theorem localExchangeLift_transport (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} (hM : s ≤ M.val) {x : Torus L} (hx : x ∈ localExchangeCell L a s) :
    localExchangeLift M b (localExchangeTransport L M a b x) = localExchangeLift L a x :=
  localExchangeLift_project M b _ (localExchange_cube_subset hM hx)

theorem localExchangeTransport_mem (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} (hM : s ≤ M.val) {x : Torus L} (hx : x ∈ localExchangeCell L a s) :
    localExchangeTransport L M a b x ∈ localExchangeCell M b s := by
  change localExchangeLift M b (localExchangeTransport L M a b x) ∈ localHalfOpenCube 0 s
  rwa [localExchangeLift_transport L M a b hM hx]

theorem localExchangeTransport_inverse (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} (hM : s ≤ M.val) {x : Torus L} (hx : x ∈ localExchangeCell L a s) :
    localExchangeTransport M L b a (localExchangeTransport L M a b x) = x := by
  change localExchangeProject L a
    (localExchangeLift M b (localExchangeTransport L M a b x)) = x
  rw [localExchangeLift_transport L M a b hM hx, localExchangeProject_lift]

/-- Transferring a position across the common cell preserves volume. -/
theorem measurePreserving_localExchangeTransport (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} (hL : s ≤ L.val) (hM : s ≤ M.val) :
    MeasurePreserving (localExchangeTransport L M a b)
      ((volume : Measure (Torus L)).restrict (localExchangeCell L a s))
      ((volume : Measure (Torus M)).restrict (localExchangeCell M b s)) :=
  (measurePreserving_localExchangeProject_restrict M b hM).comp
    (measurePreserving_localExchangeLift_restrict L a hL)

/-- Pointwise transport on every label preserves product cell volume. -/
theorem measurePreserving_localExchangeConfigurationTransport {ι : Type*} [Fintype ι]
    (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} (hL : s ≤ L.val) (hM : s ≤ M.val) :
    MeasurePreserving (fun X : ι → Torus L ↦ fun i ↦ localExchangeTransport L M a b (X i))
      ((volume : Measure (ι → Torus L)).restrict (univ.pi fun _ ↦ localExchangeCell L a s))
      ((volume : Measure (ι → Torus M)).restrict (univ.pi fun _ ↦ localExchangeCell M b s)) := by
  classical
  simp only [volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ ↦ measurePreserving_localExchangeTransport L M a b hL hM)

end
end BoseEinstein
