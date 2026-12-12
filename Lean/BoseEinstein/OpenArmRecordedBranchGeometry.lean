import BoseEinstein.OpenArmSampledFreezeSections

/-! # Reading physical freezing geometry from a recorded branch -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere.Bridge (leg)
open OAI.HardSphere.Wiener (Time)
open scoped Classical

noncomputable section

/-- Geometry observed on a proposed branch consists of the exterior data
and the two recorded arms of each frozen label. -/
abbrev OpenArmRecordedBranch (I B Ω : Type*) (F : Finset I) := Ω × (FrozenArm F → OpenArmPhysicalArm B)

variable {Ω I B P V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]

/-- Each element of the physical bath or cut-vertex list has one source.
An exterior source reads from the exposed configuration. An arm source
reads only its own recorded arm. The source index may depend measurably
on the branch, for example through its recorded assignment. -/
structure OpenArmRecordedBranchGeometry (F : Finset I) (L : SideLength) where
  layout : OpenArmPhysicalFreezeLayout I B P V L
  pieceSource : P → OpenArmRecordedBranch I B Ω F → Option (FrozenArm F)
  vertexSource : V → OpenArmRecordedBranch I B Ω F → Option (FrozenArm F)
  measurable_pieceSource : ∀ p j, MeasurableSet {z | pieceSource p z = j}
  measurable_vertexSource : ∀ v j, MeasurableSet {z | vertexSource v z = j}
  exteriorPath : Ω → P → C(Time, Fin 3 → ℝ)
  exteriorVertex : Ω → V → Torus L
  measurable_exteriorPath_eval : ∀ p s, Measurable (fun ω ↦ exteriorPath ω p s)
  measurable_exteriorVertex : ∀ v, Measurable (fun ω ↦ exteriorVertex ω v)
  pieceCut : P → C(Time, Time)
  pieceClock : P → ℝ → Time
  vertexTime : V → Time

namespace OpenArmRecordedBranchGeometry

variable {F : Finset I} {L : SideLength} (G : OpenArmRecordedBranchGeometry (Ω := Ω) (B := B) (P := P) (V := V) F L)

private def recordedLeg (a : OpenArmPhysicalArm B) : C(Time, Fin 3 → ℝ) :=
  leg G.layout.duration a.2.1 a.2.2.1 a.2.2.2

private theorem measurable_recordedLeg_eval (s : Time) : Measurable (fun a ↦ G.recordedLeg a s) :=
  (continuous_openArmPinnedEval G.layout.duration (fun _ ↦ s) 0).measurable.comp measurable_snd

/-- Read an actual elementary lifted trajectory by composing the sampled
arm with its cut parameter. Exterior paths already use the piece clock. -/
def path (z : OpenArmRecordedBranch I B Ω F) (p : P) : C(Time, Fin 3 → ℝ) :=
  match G.pieceSource p z with
  | none => G.exteriorPath z.1 p
  | some j => (G.recordedLeg (z.2 j)).comp (G.pieceCut p)

/-- Read an original physical vertex from the exterior or from the
recorded arm at its prescribed cut time. The index is shared across all
pieces incident to that vertex. -/
def vertex (z : OpenArmRecordedBranch I B Ω F) (v : V) : Torus L :=
  match G.vertexSource v z with
  | none => G.exteriorVertex z.1 v
  | some j => localTorusPositionProject L (G.recordedLeg (z.2 j) (G.vertexTime v))

theorem path_apply_of_source (z : OpenArmRecordedBranch I B Ω F) (p : P) (j : FrozenArm F)
    (h : G.pieceSource p z = some j) (s : Time) :
    G.path z p s = leg G.layout.duration (z.2 j).2.1 (z.2 j).2.2.1 (z.2 j).2.2.2 (G.pieceCut p s) := by
  simp [path, h, recordedLeg]

theorem vertex_eq_of_source (z : OpenArmRecordedBranch I B Ω F) (v : V) (j : FrozenArm F)
    (h : G.vertexSource v z = some j) :
    G.vertex z v = localTorusPositionProject L
      (leg G.layout.duration (z.2 j).2.1 (z.2 j).2.2.1 (z.2 j).2.2.2 (G.vertexTime v)) := by
  simp [vertex, h, recordedLeg]

private theorem measurable_read {Z J T : Type*} [MeasurableSpace Z] [MeasurableSpace T] [Countable J]
    (select : Z → J) (read : J → Z → T) (hSelect : ∀ j, MeasurableSet {z | select z = j})
    (hRead : ∀ j, Measurable (read j)) : Measurable (fun z ↦ read (select z) z) := by
  intro U hU
  have hEq : (fun z ↦ read (select z) z) ⁻¹' U =
      ⋃ j, {z | select z = j} ∩ (read j) ⁻¹' U := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨select z, rfl, hz⟩
    · intro hz
      obtain ⟨j, hj, hz⟩ := mem_iUnion.mp hz
      change select z = j at hj
      simpa only [mem_preimage, hj] using hz
  rw [hEq]
  exact MeasurableSet.iUnion fun j ↦ (hSelect j).inter (hRead j hU)

theorem measurable_path_eval [Fintype I] (p : P) (s : Time) : Measurable (fun z ↦ G.path z p s) := by
  let read (j : Option (FrozenArm F)) (z : OpenArmRecordedBranch I B Ω F) := match j with
    | none => G.exteriorPath z.1 p s
    | some j => G.recordedLeg (z.2 j) (G.pieceCut p s)
  have hRead (j : Option (FrozenArm F)) : Measurable (read j) := by
    cases j with
    | none => exact (G.measurable_exteriorPath_eval p s).comp measurable_fst
    | some j => exact (G.measurable_recordedLeg_eval (G.pieceCut p s)).comp ((measurable_pi_apply j).comp measurable_snd)
  convert measurable_read (G.pieceSource p) read (G.measurable_pieceSource p) hRead using 1
  funext z
  cases h : G.pieceSource p z <;> simp [path, read, h]

theorem measurable_vertex [Fintype I] (v : V) : Measurable (fun z ↦ G.vertex z v) := by
  let read (j : Option (FrozenArm F)) (z : OpenArmRecordedBranch I B Ω F) := match j with
    | none => G.exteriorVertex z.1 v
    | some j => localTorusPositionProject L (G.recordedLeg (z.2 j) (G.vertexTime v))
  have hRead (j : Option (FrozenArm F)) : Measurable (read j) := by
    cases j with
    | none => exact (G.measurable_exteriorVertex v).comp measurable_fst
    | some j =>
        change Measurable (localTorusPositionProject L ∘ (fun z : OpenArmRecordedBranch I B Ω F ↦
          G.recordedLeg (z.2 j) (G.vertexTime v)))
        exact (continuous_localTorusPositionProject L).measurable.comp
          ((G.measurable_recordedLeg_eval (G.vertexTime v)).comp ((measurable_pi_apply j).comp measurable_snd))
  exact measurable_read (G.vertexSource v) read (G.measurable_vertexSource v) hRead

/-- The measurable physical layout induced by the branch records, with
the fixed piece clocks from the cut construction. -/
def sampledLayout [Fintype I] : OpenArmSampledFreezeLayout (OpenArmRecordedBranch I B Ω F) I B P V L where
  layout := G.layout
  vertex := G.vertex
  path := G.path
  pieceClock := G.pieceClock
  measurable_vertex := G.measurable_vertex
  measurable_path_eval := G.measurable_path_eval

end OpenArmRecordedBranchGeometry
end
end BoseEinstein
