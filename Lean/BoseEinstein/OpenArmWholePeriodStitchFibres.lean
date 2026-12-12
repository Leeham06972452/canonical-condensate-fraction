import BoseEinstein.OpenArmWholePeriodStitchTransport

/-! # Physical pinning of the whole-period stitched fibres -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory MarkedSegment OAI.HardSphere

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev ExposedArray := s.Exposed → Torus b.side

private def armOffset (a : s.Arm) : ℕ := if a.2 then 0 else halfPieces k

private def armVertex (a : s.Arm) (i : ℕ) : Bool × Fin b.particles :=
  wholePeriodPieceSlot s.closure k a.1.val (s.armOffset a + i)

private def armStart (a : s.Arm) : s.Exposed :=
  ⟨s.armVertex a 0, wholePeriodBoundary_not_mem_armJointRange s.eligible a.1 (by
    rcases a with ⟨a, c⟩
    cases c <;> simp [armOffset])⟩

private def armEnd (a : s.Arm) : s.Exposed :=
  ⟨s.armVertex a (halfPieces k), wholePeriodBoundary_not_mem_armJointRange s.eligible a.1 (by
    rcases a with ⟨a, c⟩
    cases c <;> simp [armOffset, two_mul])⟩

/-- Outer pinning of a chronological arm, determined entirely by the
exposed coordinates. -/
def armEndpoints (z : s.ExposedArray) (a : s.Arm) : LabelledEndpoints ⟨1, b.side⟩ :=
  (fun _ ↦ z (s.armStart a), fun _ ↦ z (s.armEnd a))

theorem measurable_armEndpoints (a : s.Arm) : Measurable (fun z ↦ s.armEndpoints z a) :=
  (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply (s.armStart a)).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply (s.armEnd a))

private def exteriorStart (q : s.Exterior) : s.Exposed :=
  ⟨(originalWholePeriodEdge s.closure q.val).1,
    (wholePeriodExteriorEdge_exposedVertices s.closure k s.Active q).1⟩

private def exteriorEnd (q : s.Exterior) : s.Exposed :=
  ⟨(originalWholePeriodEdge s.closure q.val).2,
    (wholePeriodExteriorEdge_exposedVertices s.closure k s.Active q).2⟩

/-- The original exterior elementary path is pinned at two exposed
vertices. -/
def exteriorEndpoints (z : s.ExposedArray) (q : s.Exterior) : LabelledEndpoints ⟨1, b.side⟩ :=
  (fun _ ↦ z (s.exteriorStart q), fun _ ↦ z (s.exteriorEnd q))

theorem measurable_exteriorEndpoints (q : s.Exterior) : Measurable (fun z ↦ s.exteriorEndpoints z q) :=
  (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply (s.exteriorStart q)).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply (s.exteriorEnd q))

private theorem armJointAddress (a : s.Arm) (i : Fin s.lengths.length) :
    wholePeriodArmJointAddress s.closure k s.Active (s.jointIndex (a, i)) = s.armVertex a (i.val + 1) := by
  rcases a with ⟨a, c⟩
  cases c <;> simp [wholePeriodArmJointAddress, jointIndex, armVertex, armOffset, Nat.add_assoc]

private theorem flatVertex_eq (y : s.JointArray) (z : s.ExposedArray) (a : s.Arm)
    (i : Fin (s.lengths.length + 2)) :
    openArmFlatVertex ⟨1, b.side⟩ (s.armEndpoints z a) (y a) i 0 =
      wholePeriodVertexPosition b s.first (s.vertexRecords.symm (y, z)) (s.armVertex a i.val) := by
  let e := s.vertexRecords.symm (y, z)
  have h : s.vertexRecords e = (y, z) := s.vertexRecords.apply_symm_apply _
  unfold openArmFlatVertex
  by_cases h₀ : i.val = 0
  · rw [dite_eq_left h₀, h₀]
    have hs := s.vertexRecords_exposed e (s.armStart a)
    rw [h] at hs
    exact hs
  · rw [dite_eq_right h₀]
    by_cases hi : i.val < s.lengths.length + 1
    · rw [dite_eq_left hi]
      let j : Fin s.lengths.length := ⟨i.val - 1, by omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      have hs := s.vertexRecords_joint e a j
      rw [h, s.armJointAddress, hj] at hs
      exact hs
    · have hLast : i.val = halfPieces k := by have := i.isLt; rw [← s.pieceCount]; omega
      rw [dite_eq_right hi, hLast]
      have hs := s.vertexRecords_exposed e (s.armEnd a)
      rw [h] at hs
      exact hs

theorem slotEndpoints_arm (y : s.JointArray) (z : s.ExposedArray) (a : s.Arm)
    (i : Fin (s.lengths.length + 1)) :
    wholePeriodSlotEndpoints b s.first s.second (s.vertexRecords.symm (y, z)) (s.edgeIndex (.inl (a, i))) =
      (openArmFlatVertex ⟨1, b.side⟩ (s.armEndpoints z a) (y a) i.castSucc,
        openArmFlatVertex ⟨1, b.side⟩ (s.armEndpoints z a) (y a) i.succ) := by
  have hSlot : s.edgeIndex (.inl (a, i)) = s.armVertex a i.val := by
    rw [s.edgeIndex_arm]
    rcases a with ⟨a, c⟩
    cases c <;> simp [wholePeriodChronologicalArmSlot, armVertex, armOffset]
  rw [hSlot]
  unfold wholePeriodSlotEndpoints armVertex
  rw [originalWholePeriodEdge_wholePeriodPieceSlot]
  apply Prod.ext <;> funext j <;> rw [Subsingleton.elim j 0]
  · exact (s.flatVertex_eq y z a i.castSucc).symm
  · exact (s.flatVertex_eq y z a i.succ).symm

theorem slotEndpoints_exterior (y : s.JointArray) (z : s.ExposedArray) (q : s.Exterior) :
    wholePeriodSlotEndpoints b s.first s.second (s.vertexRecords.symm (y, z)) (s.edgeIndex (.inr q)) =
      s.exteriorEndpoints z q := by
  let e := s.vertexRecords.symm (y, z)
  have h : s.vertexRecords e = (y, z) := s.vertexRecords.apply_symm_apply _
  rw [s.edgeIndex_exterior]
  apply Prod.ext <;> funext j
  · have hs := s.vertexRecords_exposed e (s.exteriorStart q)
    rw [h] at hs
    exact hs.symm
  · have hs := s.vertexRecords_exposed e (s.exteriorEnd q)
    rw [h] at hs
    exact hs.symm

def armPieceKernel (z : s.ExposedArray) (a : s.Arm) :
    Kernel (OpenArmFinJoints ⟨1, b.side⟩ s.lengths.length) (OpenArmFinPieces ⟨1, b.side⟩ s.lengths.length) :=
  openArmFinPieceKernel ⟨1, b.side⟩ s.halfTime s.lengths (s.armEndpoints z a)

instance (z : s.ExposedArray) (a : s.Arm) : IsFiniteKernel (s.armPieceKernel z a) :=
  inferInstanceAs (IsFiniteKernel (openArmFinPieceKernel ⟨1, b.side⟩ s.halfTime s.lengths (s.armEndpoints z a)))

def exteriorMeasure [Fintype s.Exterior] (z : s.ExposedArray) : Measure s.ExteriorArray :=
  Measure.pi (fun q ↦ wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ s.halfTime (s.exteriorEndpoints z q))

instance [Fintype s.Exterior] (z : s.ExposedArray) : IsFiniteMeasure (s.exteriorMeasure z) := by
  have (q : s.Exterior) : IsFiniteMeasure (wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ s.halfTime
      (s.exteriorEndpoints z q)) := wholePeriodElementaryPinnedMeasure_isFinite _ _ _
  unfold exteriorMeasure
  infer_instance

def slotMeasure (e : LabelledEndpoints b) (q : Bool × Fin b.particles) : Measure (ConfigurationPath 1 b.side) :=
  wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ s.halfTime (wholePeriodSlotEndpoints b s.first s.second e q)

instance (e : LabelledEndpoints b) (q : Bool × Fin b.particles) : IsFiniteMeasure (s.slotMeasure e q) := by
  unfold slotMeasure
  exact wholePeriodElementaryPinnedMeasure_isFinite _ _ _

theorem map_slotMeasure_pathRecords [Fintype s.Exterior] (y : s.JointArray) (z : s.ExposedArray) :
    (Measure.pi (s.slotMeasure (s.vertexRecords.symm (y, z)))).map s.pathRecords =
      (Measure.pi (fun a ↦ s.armPieceKernel z a (y a))).prod (s.exteriorMeasure z) := by
  rw [(s.measurePreserving_pathRecords (s.slotMeasure (s.vertexRecords.symm (y, z)))).map_eq]
  congr 1
  · apply congrArg Measure.pi
    funext a
    rw [armPieceKernel, openArmFinPieceKernel_apply]
    apply congrArg Measure.pi
    funext i
    have hDuration : openArmPieceDuration s.halfTime s.lengths i = s.halfTime :=
      openArmPieceDuration_replicate s.halfTime (halfPieces k - 1) i
    rw [openArmFlatPieceMeasureAt_eq_vertices, (openArmJointCoordinates ⟨1, b.side⟩ s.lengths.length).apply_symm_apply,
      hDuration]
    unfold slotMeasure
    rw [s.slotEndpoints_arm]
  · unfold exteriorMeasure
    apply congrArg Measure.pi
    funext q
    unfold slotMeasure
    exact congrArg (wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ s.halfTime) (s.slotEndpoints_exterior y z q)

end
end BoseEinstein.OpenArmWholePeriodStitch
