import BoseEinstein.CanonicalSubperiodTerminalNativeBalancedTail

/-! # The actual measurable tests for a subperiod route site -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped ENNReal Classical

open private measurableSet_pieceRegular measurable_vertexDist from BoseEinstein.OpenArmSubperiodFreezeLoss
open private measurableSet_mem_shortMarks from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

noncomputable section

variable (b : Box) (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "sample" => canonicalSubperiodFreezeSample b
local notation "center" => torusMeshCenter b.side
local notation "Vertex" => OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles)

/-- The closed sample has one active mark ID per original particle. -/
theorem canonicalSubperiodActiveMark_iff (i : Fin b.particles) (s : Fin 2) :
    (D).ActiveVertex (.inr (i, s)) ↔ s = 0 := by
  change (∃ _ : Fin 2, (0 : Fin 2) = s) ↔ s = 0
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

theorem canonicalSubperiodAnchorVertex_phase (i : Fin b.particles) (s : Fin 2) :
    (D).layout.vertexPhase (.inl (i, s)) = (if s = 0 then 0 else 2) := rfl

theorem canonicalSubperiodMarkVertex_phase (i : Fin b.particles) (s : Fin 2) :
    (D).layout.vertexPhase (.inr (i, s)) = 1 := rfl

/-- The formal second mark side never enters the phase-one test. -/
theorem canonicalSubperiodActiveMiddleVertex_iff (v : Vertex) :
    (D).ActiveVertex v ∧ (D).layout.vertexPhase v = 1 ↔
      ∃ i : Fin b.particles, v = .inr (i, 0) := by
  rcases v with ⟨i, s⟩ | ⟨i, s⟩
  · fin_cases s <;> simp [canonicalSubperiodAnchorVertex_phase]
  · rw [canonicalSubperiodActiveMark_iff, canonicalSubperiodMarkVertex_phase]
    simp
/-- Lift a fine-cell test to natural witness coordinates. Invalid
coordinates do not give an event. -/
def subperiodFineSiteTest {Ω : Type*} {m : ℕ} (test : Child m → Ω → Prop)
    (p : Ω) (w : GoodSiteWitness.Position) : Prop := ∃ hw : ∀ k, w k < m, test (fun k ↦ ⟨w k, hw k⟩) p

theorem measurableSet_subperiodFineSiteTest {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (test : Child m → Ω → Prop) (hTest : ∀ site, MeasurableSet {p | test site p})
    (w : GoodSiteWitness.Position) : MeasurableSet {p | subperiodFineSiteTest test p w} := by
  by_cases hw : ∀ k, w k < m
  · have h : {p | subperiodFineSiteTest test p w} = {p | test (fun k ↦ ⟨w k, hw k⟩) p} := by
      ext p
      exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hw, hp⟩⟩
    rw [h]
    exact hTest _
  · simp [subperiodFineSiteTest, hw]

theorem subperiodFineSiteTest_of_site {Ω : Type*} {m : ℕ} (test : Child m → Ω → Prop)
    (p : Ω) (site : Child m) : subperiodFineSiteTest test p (fun k ↦ (site k).val) ↔ test site p :=
  ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨fun k ↦ (site k).isLt, hp⟩⟩

/-- Too many of the actual lifted elementary pieces visit the site test ball. -/
def canonicalSubperiodSiteVisitorFailure {m : ℕ} (site : Child m) (p : Lift) : Prop :=
  min anchorCap visitorCap < ((D).siteVisitors (sample p) (center site)).card

/-- An actual visitor fails the physical regularity test. -/
def canonicalSubperiodSiteIrregularFailure {m : ℕ} (site : Child m) (p : Lift) : Prop :=
  ∃ j ∈ (D).siteVisitors (sample p) (center site), ((D).sampledLayout.context (sample p)).pieceIrregular j

/-- Distinct cut vertices at one of the three physical cut phases are too
close in the site test ball. -/
def canonicalSubperiodSiteCloseFailure {m : ℕ} (phase : Fin 3) (site : Child m) (p : Lift) : Prop :=
  let z := center site
  let position := (D).sampledLayout.vertex (sample p)
  ∃ i j : Vertex, (D).ActiveVertex i ∧ (D).ActiveVertex j ∧ i ≠ j ∧
    (D).layout.vertexPhase i = phase ∧ (D).layout.vertexPhase j = phase ∧
    torusDistance b.side z (position i) < 200 * radius ∧ torusDistance b.side z (position j) < 200 * radius ∧
    torusDistance b.side (position i) (position j) ≤ clearance

/-- The shortage test counts the original short paths in the trimmed cell. -/
def canonicalSubperiodSiteShortageFailure {m : ℕ} (quota : ℝ) (site : Child m) (p : Lift) : Prop :=
  ((canonicalSubperiodShortTerminalMarks b D (torusTrimmedMeshCell b.side site (1 / 4)) p).card : ℝ) < quota

local notation "visitor" => canonicalSubperiodSiteVisitorFailure b r radius regularity clearance anchorCap visitorCap
local notation "irregular" => canonicalSubperiodSiteIrregularFailure b r radius regularity clearance anchorCap visitorCap
local notation "close" => canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap
local notation "shortage" => canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap

theorem measurableSet_canonicalSubperiodSiteVisitorFailure {m : ℕ} (site : Child m) :
    MeasurableSet {p | visitor site p} := by
  have hCount := measurable_openArmVisitorCount Finset.univ (fun p j ↦ (D).pieceVisitsSite p (center site) j)
    (fun j _ ↦ (D).measurableSet_pieceVisitsSite (center site) j)
  exact (measurable_canonicalSubperiodFreezeSample b) (measurableSet_lt measurable_const hCount)

theorem measurableSet_canonicalSubperiodSiteIrregularFailure {m : ℕ} (site : Child m) :
    MeasurableSet {p | irregular site p} := by
  simp only [canonicalSubperiodSiteIrregularFailure, Set.ofPred_exists, Set.ofPred_and, (D).mem_siteVisitors]
  refine MeasurableSet.iUnion fun j ↦ ((measurable_canonicalSubperiodFreezeSample b)
    ((D).measurableSet_pieceVisitsSite (center site) j)).inter ?_
  convert (measurable_canonicalSubperiodFreezeSample b) (measurableSet_pieceRegular D j).compl using 1
  ext p
  simp

private theorem measurableSet_subperiodActivePhaseClose
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {L : SideLength} (d : OpenArmSubperiodFreezeData Ω I I L)
    (z : Torus L) (phase : Fin 3) :
    MeasurableSet {p : FreezeSample Ω I L | ∃ i j : OpenArmSubperiodVertex I I,
      d.ActiveVertex i ∧ d.ActiveVertex j ∧ i ≠ j ∧ d.layout.vertexPhase i = phase ∧
      d.layout.vertexPhase j = phase ∧
      torusDistance L z (d.sampledLayout.vertex p i) < 200 * d.r ∧
      torusDistance L z (d.sampledLayout.vertex p j) < 200 * d.r ∧
      torusDistance L (d.sampledLayout.vertex p i) (d.sampledLayout.vertex p j) ≤ d.clearance} := by
  let x (i : OpenArmSubperiodVertex I I) (p : FreezeSample Ω I L) := d.sampledLayout.vertex p i
  have hNear (i : OpenArmSubperiodVertex I I) :
      MeasurableSet {p | torusDistance L z (x i p) < 200 * d.r} :=
    measurableSet_lt (measurable_vertexDist _ _ measurable_const (d.sampledLayout.measurable_vertex i))
      measurable_const
  have hGap (i j : OpenArmSubperiodVertex I I) :
      MeasurableSet {p | torusDistance L (x i p) (x j p) ≤ d.clearance} :=
    measurableSet_le (measurable_vertexDist _ _ (d.sampledLayout.measurable_vertex i)
      (d.sampledLayout.measurable_vertex j)) measurable_const
  simp only [Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
  iterate 5 refine (MeasurableSet.const _).inter ?_
  exact (hNear i).inter ((hNear j).inter (hGap i j))

theorem measurableSet_canonicalSubperiodSiteCloseFailure {m : ℕ} (phase : Fin 3) (site : Child m) :
    MeasurableSet {p | close phase site p} :=
  (measurable_canonicalSubperiodFreezeSample b)
    (measurableSet_subperiodActivePhaseClose D (center site) phase)

theorem measurableSet_canonicalSubperiodSiteShortageFailure {m : ℕ} (quota : ℝ) (site : Child m) :
    MeasurableSet {p | shortage quota site p} := by
  have hCount := measurable_openArmFinsetCount
    (canonicalSubperiodShortTerminalMarks b D (torusTrimmedMeshCell b.side site (1 / 4)))
    (measurableSet_mem_shortMarks b r radius regularity clearance anchorCap visitorCap
      (measurableSet_torusTrimmedMeshCell b.side site _))
  exact measurableSet_lt ((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp hCount) measurable_const

/-- Passing the four physical tests implies exactly the freezer's site
conditions and the recorded-short candidate quota used in the route law. -/
theorem canonicalSubperiodSitePass_of_neighborhoodPass {m : ℕ} (quota : ℝ)
    (site : Child m) (p : Lift)
    (h : goodSiteNeighborhoodPass (subperiodFineSiteTest (m := m) visitor) (subperiodFineSiteTest (m := m) irregular)
      (fun phase ↦ subperiodFineSiteTest (m := m) (close phase)) (subperiodFineSiteTest (m := m) (shortage quota))
      p (fun k ↦ (site k).val)) :
    (D).SitePass (sample p) (center site) ∧ quota ≤
      ((canonicalSubperiodShortTerminalMarks b D (torusTrimmedMeshCell b.side site (1 / 4)) p).card : ℝ) := by
  obtain ⟨hVisitor, hIrregular, hClose, hShortage⟩ := h
  have hCap : ((D).siteVisitors (sample p) (center site)).card ≤ min anchorCap visitorCap :=
    le_of_not_gt (fun hp ↦ hVisitor ((subperiodFineSiteTest_of_site visitor p site).2 hp))
  refine ⟨⟨hCap.trans (min_le_right _ _), hCap.trans (min_le_left _ _), ?_, ?_⟩, ?_⟩
  · intro j hj hBad
    exact hIrregular ((subperiodFineSiteTest_of_site irregular p site).2 ⟨j, hj, hBad⟩)
  · intro i j hActiveI hActiveJ hij hPhase hi hj
    refine lt_of_not_ge fun hGap ↦ hClose ((D).layout.vertexPhase i) ?_
    exact (subperiodFineSiteTest_of_site (close ((D).layout.vertexPhase i)) p site).2
      ⟨i, j, hActiveI, hActiveJ, hij, rfl, hPhase.symm, hi, hj, hGap⟩
  · exact le_of_not_gt (fun hp ↦ hShortage ((subperiodFineSiteTest_of_site (shortage quota) p site).2 hp))

end
end BoseEinstein




