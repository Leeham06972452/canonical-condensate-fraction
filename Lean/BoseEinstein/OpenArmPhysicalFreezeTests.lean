import BoseEinstein.DeletionTransportArmConfinement
import BoseEinstein.LocalTorusPositionChart
import BoseEinstein.MarkedSegmentCutBuffersGeometry
import BoseEinstein.OpenArmFreezeRecordLaw
import BoseEinstein.OpenArmIterativeFreezeTests

/-!
# Measurable physical tests for arm freezing

Elementary pieces are tested in their physical clock. The open visitor test
uses the projected path, while confinement and irregularity use the lift.
Fixed piece and vertex identifiers are retained through all freezing rounds.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge (Noise leg mean)
open OAI.HardSphere.Wiener (Time)
open scoped Classical

noncomputable section

/-- A pinned lift given by its two pins and its centered noise. -/
abbrev OpenArmPinnedSample := (Fin 3 → ℝ) × (Fin 3 → ℝ) × Noise

/-- Elapsed physical time of an arm is divided by its duration. The clock
is clamped off its physical support `[0,t]`. -/
def openArmElapsedClock (t : ℝ) (s : ℝ) : Time := projIcc 0 1 zero_le_one (s / t)

theorem openArmElapsedClock_val {t s : ℝ} (ht : 0 < t) (hs : s ∈ Icc (0 : ℝ) t) :
    (openArmElapsedClock t s : ℝ) = s / t :=
  congrArg Subtype.val (projIcc_of_mem _ ⟨div_nonneg hs.1 ht.le, (div_le_one₀ ht).mpr hs.2⟩)

/-- The actual pinned path at an elapsed physical time. The fixed clock
selects a normalized parameter of the whole arm. -/
def openArmPinnedEval (t : ℝ) (clock : ℝ → Time) (p : OpenArmPinnedSample) (s : ℝ) : Fin 3 → ℝ :=
  leg t p.1 p.2.1 p.2.2 (clock s)

theorem continuous_openArmPinnedEval (t : ℝ) (clock : ℝ → Time) (s : ℝ) :
    Continuous (fun p : OpenArmPinnedSample ↦ openArmPinnedEval t clock p s) := by
  change Continuous (fun p : OpenArmPinnedSample ↦ fun j ↦
    mean p.1 p.2.1 (clock s) j + Real.sqrt (2 * t) * p.2.2 j (clock s))
  unfold mean
  fun_prop

/-- The exact oscillation test on any specified piece is closed in the path
data. Each pair of admissible elapsed times imposes a closed constraint. -/
theorem isClosed_openArmPieceOscillation {Ω E : Type*} [TopologicalSpace Ω] [PseudoMetricSpace E]
    (path : Ω → ℝ → E) (hPath : ∀ s, Continuous (fun ω ↦ path ω s)) (piece : Set ℝ)
    (duration displacement : ℝ) :
    IsClosed {ω | MarkedSegment.PieceOscillation (path ω) piece duration displacement} := by
  simp only [MarkedSegment.PieceOscillation, Set.ofPred_forall]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun q ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le ((hPath s).dist (hPath q)) continuous_const

theorem isClosed_openArmRegularPiece {Ω E : Type*} [TopologicalSpace Ω] [PseudoMetricSpace E]
    (path : Ω → ℝ → E) (hPath : ∀ s, Continuous (fun ω ↦ path ω s)) (piece : Set ℝ) (u : ℝ) :
    IsClosed {ω | MarkedSegment.RegularPiece u (path ω) piece} :=
  (isClosed_openArmPieceOscillation path hPath piece _ _).inter
    (isClosed_openArmPieceOscillation path hPath piece _ _)

/-- This is the exact physical lifted regularity test for a pinned arm,
including elementary intervals that are proper subsets of the whole arm. -/
theorem measurableSet_openArmPinnedRegular (t u : ℝ) (clock : ℝ → Time) (piece : Set ℝ) :
    MeasurableSet {p : OpenArmPinnedSample | MarkedSegment.RegularPiece u
      (fun s ↦ (WithLp.toLp 2 (openArmPinnedEval t clock p s) : Position)) piece} :=
  (isClosed_openArmRegularPiece _ (fun s ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_openArmPinnedEval t clock s)) piece u).measurableSet

/-- A visit to an open ball is open in the parameters, including a moving
center and moving piece. The time set can be any specified interval. -/
theorem isOpen_openArmPieceVisits {Ω : Type*} [TopologicalSpace Ω] (L : SideLength)
    (center : Ω → Torus L) (path : Ω → ℝ → Torus L) (piece : Set ℝ) (radius : ℝ)
    (hCenter : Continuous center) (hPath : ∀ s, Continuous (fun ω ↦ path ω s)) :
    IsOpen {ω | ∃ s ∈ piece, torusDistance L (center ω) (path ω s) < radius} := by
  rw [show {ω | ∃ s ∈ piece, torusDistance L (center ω) (path ω s) < radius} =
    ⋃ (s : ℝ) (_ : s ∈ piece), {ω | torusDistance L (center ω) (path ω s) < radius} by
      ext ω
      simp]
  have hDist (s : ℝ) : Continuous (fun ω ↦ torusDistance L (center ω) (path ω s)) :=
    show Continuous ((fun p : Torus L × Torus L ↦ torusDistance L p.1 p.2) ∘
      (fun ω ↦ (center ω, path ω s))) from (continuous_torusDistance L).comp (hCenter.prodMk (hPath s))
  exact isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ isOpen_lt (hDist s) continuous_const

/-- A jointly measurable visit test with actual pinned bridge parameters
and the ball center as inputs. -/
theorem measurableSet_openArmPinnedVisits (L : SideLength) (t : ℝ) (clock : ℝ → Time)
    (piece : Set ℝ) (radius : ℝ) :
    MeasurableSet {p : Torus L × OpenArmPinnedSample | ∃ s ∈ piece,
      torusDistance L p.1 (localTorusPositionProject L (openArmPinnedEval t clock p.2 s)) < radius} :=
  (isOpen_openArmPieceVisits L Prod.fst _ piece radius continuous_fst (fun s ↦
    (continuous_localTorusPositionProject L).comp
      ((continuous_openArmPinnedEval t clock s).comp continuous_snd))).measurableSet

/-- Distances at a phase cut are measurable with both positions varying.
The eligibility test supplies the same-phase and distinct-vertex flags. -/
theorem measurableSet_openArmVertexConflict {Ω : Type*} [MeasurableSpace Ω] (L : SideLength)
    (first second : Ω → Torus L) (hFirst : Measurable first) (hSecond : Measurable second)
    (valid : Set Ω) (hValid : MeasurableSet valid) (radius : ℝ) :
    MeasurableSet {ω | ω ∈ valid ∧ torusDistance L (first ω) (second ω) ≤ radius} :=
  hValid.inter (measurableSet_le ((continuous_torusDistance L).measurable.comp
    (hFirst.prodMk hSecond)) measurable_const)

private theorem measurable_openArmPhysicalDist {Ω : Type*} [MeasurableSpace Ω] (L : SideLength)
    (x y : Ω → Torus L) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω ↦ torusDistance L (x ω) (y ω)) :=
  show Measurable ((fun p : Torus L × Torus L ↦ torusDistance L p.1 p.2) ∘
    (fun ω ↦ (x ω, y ω))) from (continuous_torusDistance L).measurable.comp (hx.prodMk hy)

/-- A finite visitor count is measurable, including when inclusion in
the frozen list is part of the measurable visitor predicate. -/
theorem measurable_openArmVisitorCount {Ω P : Type*} [MeasurableSpace Ω]
    (pieces : Finset P) (visits : Ω → P → Prop)
    (hVisits : ∀ p ∈ pieces, MeasurableSet {ω | visits ω p}) :
    Measurable (fun ω ↦ (pieces.filter (visits ω)).card) := by
  simp only [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun p hp ↦
    Measurable.ite (hVisits p hp) measurable_const measurable_const

private theorem measurableSet_finsetExists {Ω J : Type*} [MeasurableSpace Ω]
    (F : Finset J) (p : Ω → J → Prop) (hP : ∀ j ∈ F, MeasurableSet {ω | p ω j}) :
    MeasurableSet {ω | ∃ j ∈ F, p ω j} := by
  rw [show {ω | ∃ j ∈ F, p ω j} = ⋃ j ∈ (F : Set J), {ω | p ω j} by
    ext ω; simp]
  exact MeasurableSet.biUnion F.finite_toSet.countable hP

private theorem measurable_card_filtered_dynamic {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    (list : Ω → Finset Y) (p : Ω → Y → Prop)
    (hList : ∀ y, MeasurableSet {ω | y ∈ list ω}) (hPred : ∀ y, MeasurableSet {ω | p ω y}) :
    Measurable (fun ω ↦ ((list ω).filter (p ω)).card) := by
  convert measurable_openArmVisitorCount Finset.univ (fun ω y ↦ y ∈ list ω ∧ p ω y)
    (fun y _ ↦ (hList y).inter (hPred y)) using 1
  funext ω
  congr 1
  ext y
  simp

/-- The Rule 3 disjunction for finite indexed data, allowing the observed
pieces, vertices, and their physical tests all to vary measurably. -/
theorem measurableSet_openArmFrozenConflicts {Ω P V : Type*} [MeasurableSpace Ω]
    [Fintype P] [Fintype V] (pieces : Ω → Finset P) (vertices : Ω → Finset V)
    (visits irregular : Ω → P → Prop) (tooClose : Ω → V → Prop) (cap : ℕ)
    (hPieces : ∀ p, MeasurableSet {ω | p ∈ pieces ω})
    (hVertices : ∀ v, MeasurableSet {ω | v ∈ vertices ω})
    (hVisits : ∀ p, MeasurableSet {ω | visits ω p})
    (hIrregular : ∀ p, MeasurableSet {ω | irregular ω p})
    (hClose : ∀ v, MeasurableSet {ω | tooClose ω v}) :
    MeasurableSet {ω | cap < ((pieces ω).filter (visits ω)).card ∨
      (∃ p ∈ pieces ω, visits ω p ∧ irregular ω p) ∨ ∃ v ∈ vertices ω, tooClose ω v} := by
  have hCount : MeasurableSet {ω | cap < ((pieces ω).filter (visits ω)).card} :=
    measurableSet_lt measurable_const (measurable_card_filtered_dynamic pieces visits hPieces hVisits)
  have hIrregularVisitor : MeasurableSet {ω | ∃ p ∈ pieces ω, visits ω p ∧ irregular ω p} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun p ↦ (hPieces p).inter ((hVisits p).inter (hIrregular p))
  have hVertex : MeasurableSet {ω | ∃ v ∈ vertices ω, tooClose ω v} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun v ↦ (hVertices v).inter (hClose v)
  exact hCount.union (hIrregularVisitor.union hVertex)

/-- Each mark-arm record keeps its assignment, lifted pins, and noise. -/
abbrev OpenArmPhysicalArm (B : Type*) := B × OpenArmPinnedSample

/-- The anchor in the physical torus is the projection of the stored pin. -/
def openArmPhysicalAnchor {B : Type*} (L : SideLength) (a : OpenArmPhysicalArm B) : Torus L :=
  localTorusPositionProject L a.2.1

/-- Recording a pinned arm also records its terminal cut position. -/
def openArmPhysicalRecord {B : Type*} (L : SideLength) (arms : Fin 2 → OpenArmPhysicalArm B) :
    OpenArmFreezeRecord (OpenArmPhysicalArm B) (Torus L) :=
  fun side ↦ (arms side, localTorusPositionProject L (arms side).2.2.1)

theorem measurable_openArmPhysicalRecord {B : Type*} [MeasurableSpace B] (L : SideLength) :
    Measurable (openArmPhysicalRecord (B := B) L) := by
  refine measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply s).prodMk ?_
  exact (continuous_localTorusPositionProject L).measurable.comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply s))))

/-- Structural data and the exposed trajectories and cut vertices in a
physical freeze context. Labels identify shared exterior endpoints and
assign elementary pieces on each arm. -/
structure OpenArmPhysicalFreezeLayout (I B P V : Type*) (L : SideLength) where
  duration : ℝ
  r : ℝ
  u : ℝ
  clearance : ℝ
  clock : ℝ → Time
  elementaryIntervals : B → Finset (Set ℝ)
  anchorId : B → V
  vertexPosition : V → Torus L
  vertexPhase : V → Fin 3
  markId : I → Fin 2 → V
  markPhase : Fin 3
  originalAnchors : Finset V
  exteriorPieces : Finset P
  exteriorVertices : Finset V
  armPieces : I → Fin 2 → B → Finset P
  armVertices : I → Fin 2 → B → Finset V
  piecePath : P → ℝ → Fin 3 → ℝ
  pieceInterval : P → Set ℝ
  anchorCap : ℕ
  visitorCap : ℕ

namespace OpenArmPhysicalFreezeLayout

variable {I B P V : Type*} {L : SideLength} (G : OpenArmPhysicalFreezeLayout I B P V L)

/-- Geometric realization of the three freezing rules. Both a phase match
and distinct vertex IDs are required for a same-phase exclusion. -/
def context : OpenArmFreezeContext I (OpenArmPhysicalArm B) (Torus L) P V where
  armIrregular a := ¬ ∀ J ∈ G.elementaryIntervals a.1, MarkedSegment.RegularPiece G.u
    (fun s ↦ (WithLp.toLp 2 (openArmPinnedEval G.duration G.clock a.2 s) : Position)) J
  armUnconfined a := a.2.2.2 ∉ openArmConfined G.duration a.2.1 a.2.2.1 (10 * G.r)
  endpointFar a x := 6 * G.r < torusDistance L (openArmPhysicalAnchor L a) x
  originalAnchors := G.originalAnchors
  anchorNeighbor a v := G.vertexPhase (G.anchorId a.1) = G.vertexPhase v ∧
    torusDistance L (openArmPhysicalAnchor L a) (G.vertexPosition v) ≤ 50 * G.r
  anchorTooClose a v := (G.anchorId a.1 ≠ v ∧ G.vertexPhase (G.anchorId a.1) = G.vertexPhase v) ∧
    torusDistance L (openArmPhysicalAnchor L a) (G.vertexPosition v) ≤ G.clearance
  anchorCap := G.anchorCap
  markClose x y := torusDistance L x y ≤ G.clearance
  markClose_symm := by intro x y h; rwa [torusDistance_comm L y x]
  exteriorPieces := G.exteriorPieces
  exteriorVertices := G.exteriorVertices
  armPieces i side a := G.armPieces i side a.1.1
  armVertices i side a := G.armVertices i side a.1.1
  visits a p := ∃ s ∈ G.pieceInterval p, torusDistance L (openArmPhysicalAnchor L a)
    (localTorusPositionProject L (G.piecePath p s)) < 12 * G.r
  pieceIrregular p := ¬ MarkedSegment.RegularPiece G.u
    (fun s ↦ (WithLp.toLp 2 (G.piecePath p s) : Position)) (G.pieceInterval p)
  frozenVertexTooClose i side q v :=
    ((G.anchorId q.1.1 ≠ v ∧ G.vertexPhase (G.anchorId q.1.1) = G.vertexPhase v) ∧
      torusDistance L (openArmPhysicalAnchor L q.1) (G.vertexPosition v) ≤ G.clearance) ∨
    ((G.markId i side ≠ v ∧ G.markPhase = G.vertexPhase v) ∧
      torusDistance L q.2 (G.vertexPosition v) ≤ G.clearance)
  visitorCap := G.visitorCap

variable [MeasurableSpace B] [DiscreteMeasurableSpace B]

private abbrev ArmMark (B : Type*) (L : SideLength) := OpenArmPhysicalArm B × Torus L
private abbrev Record (B : Type*) (L : SideLength) := OpenArmFreezeRecord (OpenArmPhysicalArm B) (Torus L)

omit [DiscreteMeasurableSpace B] in
private theorem measurable_anchor : Measurable (openArmPhysicalAnchor (B := B) L) :=
  (continuous_localTorusPositionProject L).measurable.comp (measurable_fst.comp measurable_snd)

private theorem measurableSet_armIrregular [Fintype B] :
    MeasurableSet {a : OpenArmPhysicalArm B | G.context.armIrregular a} := by
  let Q (b : B) : Set OpenArmPinnedSample := ⋂ J ∈ (G.elementaryIntervals b : Set (Set ℝ)),
    {p | MarkedSegment.RegularPiece G.u
      (fun s ↦ (WithLp.toLp 2 (openArmPinnedEval G.duration G.clock p s) : Position)) J}
  have hQ (b : B) : MeasurableSet (Q b) := MeasurableSet.biInter
    (G.elementaryIntervals b).finite_toSet.countable
    (fun J _ ↦ measurableSet_openArmPinnedRegular G.duration G.u G.clock J)
  rw [show {a : OpenArmPhysicalArm B | G.context.armIrregular a} =
    ⋃ b : B, (Prod.fst ⁻¹' {b}) ∩ (Prod.snd ⁻¹' (Q b)ᶜ) by
      ext a
      simp [context, Q]]
  exact MeasurableSet.iUnion fun b ↦ (MeasurableSet.of_discrete.preimage measurable_fst).inter
    ((hQ b).compl.preimage measurable_snd)

private theorem measurableSet_anchorNeighbor (v : V) :
    MeasurableSet {a : OpenArmPhysicalArm B | G.context.anchorNeighbor a v} :=
  measurableSet_openArmVertexConflict L _ _ measurable_anchor measurable_const
    (Prod.fst ⁻¹' {b | G.vertexPhase (G.anchorId b) = G.vertexPhase v})
    (MeasurableSet.of_discrete.preimage measurable_fst) _

private theorem measurableSet_anchorTooClose (v : V) :
    MeasurableSet {a : OpenArmPhysicalArm B | G.context.anchorTooClose a v} :=
  measurableSet_openArmVertexConflict L _ _ measurable_anchor measurable_const
    (Prod.fst ⁻¹' {b | G.anchorId b ≠ v ∧ G.vertexPhase (G.anchorId b) = G.vertexPhase v})
    (MeasurableSet.of_discrete.preimage measurable_fst) _

private theorem measurableSet_initialArmBad [Fintype B] :
    MeasurableSet {q : ArmMark B L | G.context.initialArmBad q} := by
  have h₁ : MeasurableSet {q : ArmMark B L | G.context.armIrregular q.1} :=
    G.measurableSet_armIrregular.preimage measurable_fst
  have h₂ : MeasurableSet {q : ArmMark B L | G.context.armUnconfined q.1} :=
    ((measurableSet_openArmConfined_endpoints G.duration (10 * G.r)).compl.preimage
      measurable_snd).preimage measurable_fst
  have h₃ : MeasurableSet {q : ArmMark B L | G.context.endpointFar q.1 q.2} :=
    measurableSet_lt measurable_const (measurable_openArmPhysicalDist L
      (fun q : ArmMark B L ↦ openArmPhysicalAnchor L q.1) Prod.snd
      (measurable_anchor.comp measurable_fst) measurable_snd)
  have h₄ : MeasurableSet {q : ArmMark B L |
      G.anchorCap < (G.originalAnchors.filter (G.context.anchorNeighbor q.1)).card} :=
    (measurableSet_lt measurable_const (measurable_openArmVisitorCount G.originalAnchors
      G.context.anchorNeighbor (fun v _ ↦ G.measurableSet_anchorNeighbor v))).preimage measurable_fst
  have h₅ : MeasurableSet {q : ArmMark B L |
      ∃ v ∈ G.originalAnchors, G.context.anchorTooClose q.1 v} :=
    (measurableSet_finsetExists G.originalAnchors G.context.anchorTooClose
      (fun v _ ↦ G.measurableSet_anchorTooClose v)).preimage measurable_fst
  exact h₁.union (h₂.union (h₃.union (h₄.union h₅)))

variable [DecidableEq P] [DecidableEq V]

theorem measurableSet_initialBad [Fintype B] (i : I) :
    MeasurableSet {q : Record B L | G.context.rules.initialBad i q} := by
  change MeasurableSet {q : Record B L | ∃ s : Fin 2, G.context.initialArmBad (q s)}
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun s ↦ G.measurableSet_initialArmBad.preimage (measurable_pi_apply s)

omit [DiscreteMeasurableSpace B] in
theorem measurableSet_close (i j : I) :
    MeasurableSet {q : Record B L × Record B L | G.context.rules.close i q.1 j q.2} := by
  change MeasurableSet {q : Record B L × Record B L | ∃ s t : Fin 2,
    torusDistance L (q.1 s).2 (q.2 t).2 ≤ G.clearance}
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun t ↦ ?_
  let x (q : Record B L × Record B L) := (q.1 s).2
  let y (q : Record B L × Record B L) := (q.2 t).2
  have hx : Measurable x := measurable_snd.comp ((measurable_pi_apply s).comp measurable_fst)
  have hy : Measurable y := measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd)
  exact measurableSet_le (measurable_openArmPhysicalDist L x y hx hy) measurable_const

omit [DecidableEq P] [DecidableEq V] [DiscreteMeasurableSpace B] in
private theorem measurableSet_visits (p : P) :
    MeasurableSet {a : OpenArmPhysicalArm B | G.context.visits a p} := by
  have h : IsOpen {z : Torus L | ∃ s ∈ G.pieceInterval p, torusDistance L z
      (localTorusPositionProject L (G.piecePath p s)) < 12 * G.r} :=
    isOpen_openArmPieceVisits L id _ _ _ continuous_id (fun _ ↦ continuous_const)
  exact h.measurableSet.preimage measurable_anchor

omit [DecidableEq P] [DecidableEq V] in
private theorem measurableSet_frozenVertexTooClose (i : I) (s : Fin 2) (v : V) :
    MeasurableSet {q : ArmMark B L | G.context.frozenVertexTooClose i s q v} := by
  refine (G.measurableSet_anchorTooClose v |>.preimage measurable_fst).union ?_
  exact measurableSet_openArmVertexConflict L _ _ measurable_snd measurable_const
    {q : ArmMark B L | G.markId i s ≠ v ∧ G.markPhase = G.vertexPhase v}
    (MeasurableSet.const _) _

private theorem measurableSet_frozenCollection_mem {Y : Type*} [DecidableEq Y]
    (exterior : Finset Y) (collect : I → Fin 2 → B → Finset Y) (F : Finset I) (y : Y) :
    MeasurableSet {d : I → Record B L | y ∈ exterior ∪ F.biUnion
      (fun i ↦ Finset.univ.biUnion (fun s ↦ collect i s (d i s).1.1))} := by
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine (MeasurableSet.const _).union (measurableSet_finsetExists F _ fun i _ ↦ ?_)
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun s ↦ (MeasurableSet.of_discrete (s := {b | y ∈ collect i s b})).preimage
    (measurable_fst.comp (measurable_fst.comp ((measurable_pi_apply s).comp (measurable_pi_apply i))))

omit [DecidableEq P] [DecidableEq V] in
private theorem measurableSet_laterArmBad_of_lists {Ω : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype V]
    (pieces : Ω → Finset P) (vertices : Ω → Finset V) (q : Ω → ArmMark B L) (hq : Measurable q)
    (hPieces : ∀ p, MeasurableSet {ω | p ∈ pieces ω})
    (hVertices : ∀ v, MeasurableSet {ω | v ∈ vertices ω}) (i : I) (s : Fin 2) :
    MeasurableSet {ω | G.context.laterArmBad (pieces ω) (vertices ω) i s (q ω)} :=
  measurableSet_openArmFrozenConflicts pieces vertices (fun ω p ↦ G.context.visits (q ω).1 p)
    (fun _ p ↦ G.context.pieceIrregular p) (fun ω v ↦ G.context.frozenVertexTooClose i s (q ω) v)
    G.visitorCap hPieces hVertices (fun p ↦ (G.measurableSet_visits p).preimage (measurable_fst.comp hq))
    (fun _ ↦ MeasurableSet.const _) (fun v ↦ (G.measurableSet_frozenVertexTooClose i s v).preimage hq)

/-- The later test is measurable on the full record and a proposed arm
record, with a fixed list of frozen labels. -/
theorem measurableSet_laterBad [Fintype P] [Fintype V] (F : Finset I) (i : I) :
    MeasurableSet {z : (I → Record B L) × Record B L | G.context.rules.laterBad z.1 F i z.2} := by
  let pieces (d : I → Record B L) := G.exteriorPieces ∪ F.biUnion
    (fun j ↦ Finset.univ.biUnion (fun s ↦ G.armPieces j s (d j s).1.1))
  let vertices (d : I → Record B L) := G.exteriorVertices ∪ F.biUnion
    (fun j ↦ Finset.univ.biUnion (fun s ↦ G.armVertices j s (d j s).1.1))
  change MeasurableSet {z : (I → Record B L) × Record B L | ∃ s,
    G.context.laterArmBad (pieces z.1) (vertices z.1) i s (z.2 s)}
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun s ↦ G.measurableSet_laterArmBad_of_lists _ _ _
    ((measurable_pi_apply s).comp measurable_snd) (fun p ↦ ?_) (fun v ↦ ?_) i s
  · exact (measurableSet_frozenCollection_mem (L := L) G.exteriorPieces G.armPieces F p).preimage measurable_fst
  · exact (measurableSet_frozenCollection_mem (L := L) G.exteriorVertices G.armVertices F v).preimage measurable_fst

/-- Measurability of the three physical tests used to run and record the
freezing protocol. -/
theorem measurableTests [Fintype B] [Fintype P] [Fintype V] :
    G.context.rules.MeasurableTests where
  initial := G.measurableSet_initialBad
  close := G.measurableSet_close
  later := G.measurableSet_laterBad

end OpenArmPhysicalFreezeLayout

end
end BoseEinstein
