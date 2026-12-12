import BoseEinstein.OpenArmPhysicalFreezeTests
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Joint freezing tests with sampled bath paths and cut positions -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Wiener (Time)
open scoped Classical

noncomputable section

/-- The combinatorial data and time intervals are fixed. The observed
cut vertices and the normalized continuous lifts of the pieces may vary. -/
structure OpenArmSampledFreezeLayout (Ω I B P V : Type*) [MeasurableSpace Ω] (L : SideLength) where
  layout : OpenArmPhysicalFreezeLayout I B P V L
  vertex : Ω → V → Torus L
  path : Ω → P → C(Time, Fin 3 → ℝ)
  pieceClock : P → ℝ → Time
  measurable_vertex : ∀ v, Measurable (fun ω ↦ vertex ω v)
  measurable_path_eval : ∀ p s, Measurable (fun ω ↦ path ω p s)

namespace OpenArmSampledFreezeLayout

variable {Ω I B P V : Type*} [MeasurableSpace Ω] {L : SideLength}
  (H : OpenArmSampledFreezeLayout Ω I B P V L)

/-- Insert the currently observed positions and lifts into the same rules. -/
def context (ω : Ω) : OpenArmFreezeContext I (OpenArmPhysicalArm B) (Torus L) P V :=
  { H.layout with
    vertexPosition := H.vertex ω
    piecePath := fun p s ↦ H.path ω p (H.pieceClock p s) }.context

private theorem measurable_path (p : P) : Measurable (fun ω ↦ H.path ω p) :=
  ContinuousMap.measurable_iff_eval.mpr (H.measurable_path_eval p)

variable {Ξ : Type*} [MeasurableSpace Ξ]

private theorem measurable_torusDistance_of (x y : Ξ → Torus L) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ξ ↦ torusDistance L (x ξ) (y ξ)) :=
  show Measurable ((fun p : Torus L × Torus L ↦ torusDistance L p.1 p.2) ∘
    (fun ξ ↦ (x ξ, y ξ))) from (continuous_torusDistance L).measurable.comp (hx.prodMk hy)

theorem measurableSet_markClose_of (obs : Ξ → Ω) (x y : Ξ → Torus L)
    (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {ξ | (H.context (obs ξ)).markClose (x ξ) (y ξ)} :=
  measurableSet_le (measurable_torusDistance_of x y hx hy) measurable_const

private theorem measurableSet_pieceIrregular_of (obs : Ξ → Ω) (hObs : Measurable obs) (p : P) :
    MeasurableSet {ξ | (H.context (obs ξ)).pieceIrregular p} := by
  have hRegular : IsClosed {γ : C(Time, Fin 3 → ℝ) | MarkedSegment.RegularPiece H.layout.u
      (fun s ↦ (WithLp.toLp 2 (γ (H.pieceClock p s)) : Position)) (H.layout.pieceInterval p)} :=
    isClosed_openArmRegularPiece _ (fun s ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_eval_const (H.pieceClock p s))) _ _
  exact hRegular.measurableSet.compl.preimage ((H.measurable_path p).comp hObs)

variable [MeasurableSpace B]

private theorem measurable_physicalAnchor : Measurable (openArmPhysicalAnchor (B := B) L) :=
  (continuous_localTorusPositionProject L).measurable.comp (measurable_fst.comp measurable_snd)

private theorem measurableSet_visits_of (obs : Ξ → Ω) (hObs : Measurable obs)
    (a : Ξ → OpenArmPhysicalArm B) (ha : Measurable a) (p : P) :
    MeasurableSet {ξ | (H.context (obs ξ)).visits (a ξ) p} := by
  let V : Set (Torus L × C(Time, Fin 3 → ℝ)) := {z | ∃ s ∈ H.layout.pieceInterval p,
    torusDistance L z.1 (localTorusPositionProject L (z.2 (H.pieceClock p s))) < 12 * H.layout.r}
  have hPath (s : ℝ) : Continuous (fun z : Torus L × C(Time, Fin 3 → ℝ) ↦
      localTorusPositionProject L (z.2 (H.pieceClock p s))) :=
    (continuous_localTorusPositionProject L).comp
      ((continuous_eval_const (H.pieceClock p s)).comp continuous_snd)
  have hV : IsOpen V := isOpen_openArmPieceVisits L
    (fun z : Torus L × C(Time, Fin 3 → ℝ) ↦ z.1)
    (fun z s ↦ localTorusPositionProject L (z.2 (H.pieceClock p s)))
    (H.layout.pieceInterval p) (12 * H.layout.r) continuous_fst hPath
  let sample (ξ : Ξ) : Torus L × C(Time, Fin 3 → ℝ) :=
    (openArmPhysicalAnchor L (a ξ), H.path (obs ξ) p)
  have hs : Measurable sample := (measurable_physicalAnchor.comp ha).prodMk ((H.measurable_path p).comp hObs)
  exact hs hV.measurableSet

variable [DiscreteMeasurableSpace B]

private theorem measurableSet_anchorNeighbor_of (obs : Ξ → Ω) (hObs : Measurable obs)
    (a : Ξ → OpenArmPhysicalArm B) (ha : Measurable a) (v : V) :
    MeasurableSet {ξ | (H.context (obs ξ)).anchorNeighbor (a ξ) v} :=
  measurableSet_openArmVertexConflict L (fun ξ ↦ openArmPhysicalAnchor L (a ξ)) (fun ξ ↦ H.vertex (obs ξ) v)
    (measurable_physicalAnchor.comp ha)
    ((H.measurable_vertex v).comp hObs)
    ((fun ξ ↦ (a ξ).1) ⁻¹' {b | H.layout.vertexPhase (H.layout.anchorId b) = H.layout.vertexPhase v})
    (MeasurableSet.of_discrete.preimage (measurable_fst.comp ha)) (50 * H.layout.r)

private theorem measurableSet_anchorTooClose_of (obs : Ξ → Ω) (hObs : Measurable obs)
    (a : Ξ → OpenArmPhysicalArm B) (ha : Measurable a) (v : V) :
    MeasurableSet {ξ | (H.context (obs ξ)).anchorTooClose (a ξ) v} :=
  measurableSet_openArmVertexConflict L (fun ξ ↦ openArmPhysicalAnchor L (a ξ)) (fun ξ ↦ H.vertex (obs ξ) v)
    (measurable_physicalAnchor.comp ha)
    ((H.measurable_vertex v).comp hObs)
    ((fun ξ ↦ (a ξ).1) ⁻¹' {b | H.layout.anchorId b ≠ v ∧
      H.layout.vertexPhase (H.layout.anchorId b) = H.layout.vertexPhase v})
    (MeasurableSet.of_discrete.preimage (measurable_fst.comp ha)) H.layout.clearance

private theorem measurableSet_frozenVertexTooClose_of (obs : Ξ → Ω) (hObs : Measurable obs)
    (q : Ξ → OpenArmPhysicalArm B × Torus L) (hq : Measurable q) (i : I) (s : Fin 2) (v : V) :
    MeasurableSet {ξ | (H.context (obs ξ)).frozenVertexTooClose i s (q ξ) v} :=
  (H.measurableSet_anchorTooClose_of obs hObs _ (measurable_fst.comp hq) v).union
    (measurableSet_openArmVertexConflict L _ _ (measurable_snd.comp hq) ((H.measurable_vertex v).comp hObs)
      {_ξ : Ξ | H.layout.markId i s ≠ v ∧ H.layout.markPhase = H.layout.vertexPhase v}
      (MeasurableSet.const _) _)

variable [DecidableEq P] [DecidableEq V]

/-- Joint measurability of a sampled arm's quality and original-anchor tests. -/
theorem measurableSet_initialArmBad_of [Fintype B] (obs : Ξ → Ω) (hObs : Measurable obs)
    (q : Ξ → OpenArmPhysicalArm B × Torus L) (hq : Measurable q) (i : I) :
    MeasurableSet {ξ | (H.context (obs ξ)).initialArmBad (q ξ)} := by
  let base := { H.layout with originalAnchors := ∅ }
  have hSt : Measurable (fun ξ : Ξ ↦ (fun _ : Fin 2 ↦ q ξ)) := measurable_pi_iff.mpr fun _ ↦ hq
  have hQuality : MeasurableSet {ξ | base.context.initialArmBad (q ξ)} := by
    convert (base.measurableSet_initialBad i).preimage hSt using 1
    ext ξ
    simp [OpenArmFreezeContext.rules]
  have hCount : MeasurableSet {ξ | H.layout.anchorCap <
      (H.layout.originalAnchors.filter (fun v ↦ (H.context (obs ξ)).anchorNeighbor (q ξ).1 v)).card} :=
    measurableSet_lt measurable_const (measurable_openArmVisitorCount H.layout.originalAnchors _
      (fun v _ ↦ H.measurableSet_anchorNeighbor_of obs hObs _ (measurable_fst.comp hq) v))
  have hTooClose : MeasurableSet {ξ | ∃ v ∈ H.layout.originalAnchors,
      (H.context (obs ξ)).anchorTooClose (q ξ).1 v} := by
    rw [show {ξ | ∃ v ∈ H.layout.originalAnchors, (H.context (obs ξ)).anchorTooClose (q ξ).1 v} =
      ⋃ v ∈ (H.layout.originalAnchors : Set V), {ξ | (H.context (obs ξ)).anchorTooClose (q ξ).1 v} by
        ext ξ; simp]
    exact MeasurableSet.biUnion H.layout.originalAnchors.finite_toSet.countable
      (fun v _ ↦ H.measurableSet_anchorTooClose_of obs hObs _ (measurable_fst.comp hq) v)
  convert hQuality.union (hCount.union hTooClose) using 1
  ext ξ
  simp [OpenArmFreezeContext.initialArmBad, base, context, OpenArmPhysicalFreezeLayout.context, or_assoc]

private theorem measurableSet_collection_mem_of {Y : Type*} [DecidableEq Y]
    (d : Ξ → I → OpenArmFreezeRecord (OpenArmPhysicalArm B) (Torus L)) (hd : Measurable d)
    (exterior : Finset Y) (collect : I → Fin 2 → B → Finset Y) (F : Finset I) (y : Y) :
    MeasurableSet {ξ | y ∈ exterior ∪ F.biUnion
      (fun i ↦ Finset.univ.biUnion (fun s ↦ collect i s (d ξ i s).1.1))} := by
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine (MeasurableSet.const _).union ?_
  change MeasurableSet {ξ | ∃ i ∈ F, ∃ s : Fin 2, y ∈ collect i s (d ξ i s).1.1}
  rw [show {ξ | ∃ i ∈ F, ∃ s : Fin 2, y ∈ collect i s (d ξ i s).1.1} =
    ⋃ i ∈ (F : Set I), {ξ | ∃ s : Fin 2, y ∈ collect i s (d ξ i s).1.1} by ext ξ; simp]
  refine MeasurableSet.biUnion F.finite_toSet.countable (fun i _ ↦ ?_)
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun s ↦ (MeasurableSet.of_discrete (s := {b | y ∈ collect i s b})).preimage
    (measurable_fst.comp (measurable_fst.comp ((measurable_pi_apply s).comp ((measurable_pi_apply i).comp hd))))

variable [Fintype P] [Fintype V]

private abbrev ArmRecord (B : Type*) (L : SideLength) := OpenArmFreezeRecord (OpenArmPhysicalArm B) (Torus L)

private def frozenData {Y : Type*} [DecidableEq Y] (exterior : Finset Y)
    (collect : I → Fin 2 → B → Finset Y) (F : Finset I) (d : I → ArmRecord B L) : Finset Y :=
  exterior ∪ F.biUnion (fun i ↦ Finset.univ.biUnion (fun s ↦ collect i s (d i s).1.1))

private theorem measurableSet_laterArmBad_of (obs : Ξ → Ω) (hObs : Measurable obs)
    (d : Ξ → I → ArmRecord B L) (hd : Measurable d)
    (q : Ξ → OpenArmPhysicalArm B × Torus L) (hq : Measurable q) (F : Finset I) (i : I) (s : Fin 2) :
    MeasurableSet {ξ | (H.context (obs ξ)).laterArmBad
      (frozenData H.layout.exteriorPieces H.layout.armPieces F (d ξ))
      (frozenData H.layout.exteriorVertices H.layout.armVertices F (d ξ)) i s (q ξ)} :=
  measurableSet_openArmFrozenConflicts _ _
    (fun ξ p ↦ (H.context (obs ξ)).visits (q ξ).1 p)
    (fun ξ p ↦ (H.context (obs ξ)).pieceIrregular p)
    (fun ξ v ↦ (H.context (obs ξ)).frozenVertexTooClose i s (q ξ) v) H.layout.visitorCap
    (measurableSet_collection_mem_of d hd H.layout.exteriorPieces H.layout.armPieces F)
    (measurableSet_collection_mem_of d hd H.layout.exteriorVertices H.layout.armVertices F)
    (H.measurableSet_visits_of obs hObs _ (measurable_fst.comp hq))
    (H.measurableSet_pieceIrregular_of obs hObs)
    (H.measurableSet_frozenVertexTooClose_of obs hObs q hq i s)

/-- The one-arm accepted event with both surviving and frozen paths sampled. -/
theorem measurableSet_armPass_of [Fintype B] (obs : Ξ → Ω) (hObs : Measurable obs)
    (d : Ξ → I → ArmRecord B L) (hd : Measurable d)
    (q : Ξ → OpenArmPhysicalArm B × Torus L) (hq : Measurable q) (F : Finset I) (i : I) (s : Fin 2) :
    MeasurableSet {ξ | (H.context (obs ξ)).ArmPass F (d ξ) i s (q ξ)} :=
  (H.measurableSet_initialArmBad_of obs hObs q hq i).compl.inter
    (H.measurableSet_laterArmBad_of obs hObs d hd q hq F i s).compl

omit [Fintype P] [Fintype V] in
theorem measurableSet_initialBad_of [Fintype B] (obs : Ξ → Ω) (hObs : Measurable obs)
    (d : Ξ → ArmRecord B L) (hd : Measurable d) (i : I) :
    MeasurableSet {ξ | (H.context (obs ξ)).rules.initialBad i (d ξ)} := by
  simp only [OpenArmFreezeContext.rules, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun s ↦ H.measurableSet_initialArmBad_of obs hObs _
    ((measurable_pi_apply s).comp hd) i

omit [Fintype P] [Fintype V] [DiscreteMeasurableSpace B] in
theorem measurableSet_close_of (obs : Ξ → Ω) (d e : Ξ → ArmRecord B L)
    (hd : Measurable d) (he : Measurable e) (i j : I) :
    MeasurableSet {ξ | (H.context (obs ξ)).rules.close i (d ξ) j (e ξ)} := by
  simp only [OpenArmFreezeContext.rules, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun t ↦ H.measurableSet_markClose_of obs _ _
    (measurable_snd.comp ((measurable_pi_apply s).comp hd))
    (measurable_snd.comp ((measurable_pi_apply t).comp he))

theorem measurableSet_laterBad_of (obs : Ξ → Ω) (hObs : Measurable obs)
    (d : Ξ → I → ArmRecord B L) (hd : Measurable d) (q : Ξ → ArmRecord B L) (hq : Measurable q)
    (F : Finset I) (i : I) :
    MeasurableSet {ξ | (H.context (obs ξ)).rules.laterBad (d ξ) F i (q ξ)} := by
  simp only [OpenArmFreezeContext.rules, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun s ↦ H.measurableSet_laterArmBad_of obs hObs d hd _
    ((measurable_pi_apply s).comp hq) F i s

end OpenArmSampledFreezeLayout

end
end BoseEinstein
