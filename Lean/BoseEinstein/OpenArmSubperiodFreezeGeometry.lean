import BoseEinstein.OpenArmDynamicFreezeRules

/-! # Physical freezing for the two arms at a subperiod cut -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge (leg)
open scoped Classical

noncomputable section

/-- A candidate anchor is labelled at its own phase, and a mark vertex at
the middle phase. The two ends of a closed mark may share an ID. -/
abbrev OpenArmSubperiodVertex (I J : Type*) := (J × Fin 2) ⊕ (I × Fin 2)

/-- Observed positions at the three cuts, with one actual elementary
piece per arm from the corresponding anchor to the middle mark. -/
structure OpenArmSubperiodFreezeData (Ω I J : Type*) [MeasurableSpace Ω] (L : SideLength) where
  duration : ℝ
  r : ℝ
  u : ℝ
  clearance : ℝ
  anchorCap : ℕ
  visitorCap : ℕ
  anchorPosition : Ω → (J × Fin 2) → Torus L
  markPosition : Ω → I → Fin 2 → Torus L
  markVertexSide : I → Fin 2 → Fin 2
  markPosition_eq_vertex : ∀ ω i s, markPosition ω i (markVertexSide i s) = markPosition ω i s
  measurable_anchorPosition : ∀ a, Measurable (fun ω ↦ anchorPosition ω a)
  measurable_markPosition : ∀ i s, Measurable (fun ω ↦ markPosition ω i s)

namespace OpenArmSubperiodFreezeData

variable {Ω I J : Type*} [MeasurableSpace Ω] {L : SideLength} (D : OpenArmSubperiodFreezeData Ω I J L)

theorem measurable_markPositions : Measurable D.markPosition :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun s ↦ D.measurable_markPosition i s

private def vertexPosition (ω : Ω) : OpenArmSubperiodVertex I J → Torus L
  | .inl a => D.anchorPosition ω a
  | .inr p => D.markPosition ω p.1 p.2

private theorem measurable_vertexPosition (v : OpenArmSubperiodVertex I J) :
    Measurable (fun ω ↦ D.vertexPosition ω v) := by
  cases v with
  | inl a => exact D.measurable_anchorPosition a
  | inr p => exact D.measurable_markPosition p.1 p.2

variable [Fintype J] [DecidableEq I] [DecidableEq J]

/-- In the subperiod window every tested piece is an arm. The complementary
time interval is exterior to the window of the arm visitor test. -/
def layout : OpenArmPhysicalFreezeLayout I (J × Fin 2) (I × Fin 2) (OpenArmSubperiodVertex I J) L where
  duration := D.duration
  r := D.r
  u := D.u
  clearance := D.clearance
  clock := openArmElapsedClock D.duration
  elementaryIntervals _ := {Icc 0 D.duration}
  anchorId := Sum.inl
  vertexPosition := fun _ ↦ 0
  vertexPhase v := match v with
    | .inl a => if a.2 = 0 then 0 else 2
    | .inr _ => 1
  markId i s := .inr (i, D.markVertexSide i s)
  markPhase := 1
  originalAnchors := (Finset.univ : Finset (J × Fin 2)).map Function.Embedding.inl
  exteriorPieces := ∅
  exteriorVertices := (Finset.univ : Finset (J × Fin 2)).map Function.Embedding.inl
  armPieces i s _ := {(i, s)}
  armVertices i s a := {.inl a, .inr (i, D.markVertexSide i s)}
  piecePath _ _ := 0
  pieceInterval _ := Icc 0 D.duration
  anchorCap := D.anchorCap
  visitorCap := D.visitorCap

variable [MeasurableSpace J]

/-- The path of a frozen subperiod arm is its actual unwrapped bridge,
oriented from the indicated anchor to the middle cut. -/
def sampledLayout : OpenArmSampledFreezeLayout (Ω × OpenArmPhysicalFreezeRecord I (J × Fin 2) L)
    I (J × Fin 2) (I × Fin 2) (OpenArmSubperiodVertex I J) L where
  layout := D.layout
  vertex p := D.vertexPosition p.1
  path p j := let a := (p.2 j.1 j.2).1.2
    leg D.duration a.1 a.2.1 a.2.2
  pieceClock _ := openArmElapsedClock D.duration
  measurable_vertex v := (D.measurable_vertexPosition v).comp measurable_fst
  measurable_path_eval j s :=
    (continuous_openArmPinnedEval D.duration (fun _ ↦ s) 0).measurable.comp
      (measurable_snd.comp (measurable_fst.comp
        ((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp measurable_snd))))

omit [MeasurableSpace J] in
theorem mem_frozenPieceIds_iff (F : Finset I) (d : OpenArmPhysicalFreezeRecord I (J × Fin 2) L)
    (p : I × Fin 2) : p ∈ openArmFrozenPieceIds D.layout F d ↔ p.1 ∈ F := by
  simp only [openArmFrozenPieceIds, layout, Finset.empty_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, s, rfl⟩
    exact hi
  · intro hp
    exact ⟨p.1, hp, p.2, rfl⟩

/-- The observed arm trajectories are local to their owners. The protocol
uses only trajectories of arms whose labels have already frozen. -/
def dynamicGeometry (baseline : OpenArmPhysicalFreezeRecord I (J × Fin 2) L) :
    OpenArmDynamicFreezeGeometry Ω I (J × Fin 2) (I × Fin 2) (OpenArmSubperiodVertex I J) L where
  sampled := D.sampledLayout
  baseline := baseline
  vertex_eq _ _ _ _ := rfl
  path_eq := by
    intro ω F d e h p hp
    have hpF := (D.mem_frozenPieceIds_iff F d p).mp hp
    simp only [sampledLayout, h p.1 hpF]

end OpenArmSubperiodFreezeData
end
end BoseEinstein
