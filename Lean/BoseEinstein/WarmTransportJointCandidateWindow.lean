import BoseEinstein.WarmTransportCanonicalQuotaLoss
import BoseEinstein.WarmTransportCandidateMassLower

/-! Joint candidate shortages transferred to the original chronological paths. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private warmTransportObservedTerminalCount_eq_card warmTransportTerminalCandidates
  from BoseEinstein.WarmTransportJointPhysicalSelectionLoss

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]

local notation "X" => Torus b.side
local notation "Y" => s.LiftedFreezeSample
local notation "Z" => LabelledEndpoints b × WholePeriodPathArray b
local notation "Tags" => Finset.powerset (Finset.univ : Finset s.Active)
local notation "Outcome" => FreezeOutcome s.LiftedExterior s.FreezeArm (Finset.univ : Finset s.Active)

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "μ" => s.fullyLiftedFreezeMeasure v
local notation "ν" => fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second
local notation "rec" => s.reconstructPhysicalFreeze
local notation "read" => fixedTwoCutChronologicalPaths b s.halfTime s.first s.second
local notation "branch" => fun (F : Tags) ↦ s.physicalFreezeBranchLaw v r reg clearance cap visitors F.val fill
local notation "observe" => s.observePhysicalFreeze r reg clearance cap visitors fill

/-- On the original fully lifted paths, record the compact pairs left
available by physical freezing at their original home cells. -/
def warmTransportLiftedCandidateHomeCount (home : Set X) (p : Y) : ℝ≥0∞ :=
  let o := observe p
  s.warmTransportObservedTerminalCount o.1.val r (fun _ ↦ false) home univ o.2.1

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
private theorem measurable_warmTransportFreezeOutcomeCandidateHomeCount (home : Set X) (hHome : MeasurableSet home) :
    Measurable (fun o : Outcome ↦ s.warmTransportObservedTerminalCount o.1.val r (fun _ ↦ false) home univ o.2.1) :=
  measurable_deletionSigmaFamily fun F ↦ (s.measurable_warmTransportObservedTerminalCount F.val r (fun _ ↦ false)
    hHome MeasurableSet.univ).comp measurable_fst

set_option maxHeartbeats 1550000 in
/-- Joint events of preselection compact counts are the same events on
the original lifted paths after summing the measured freeze tags. -/
theorem sum_warmTransportFrozenCandidateHomeShortage_eq_lifted {J : Type*} [Fintype J]
    (home : J → Set X) (hHome : ∀ j, MeasurableSet (home j)) (quota : ℕ) :
    (∑ F : Tags, (branch F).map Prod.fst {z | ∀ j,
      s.warmTransportObservedTerminalCount F.val r (fun _ ↦ false) (home j) univ z < (quota : ℝ≥0∞)}) =
    μ {p | ∀ j, s.warmTransportLiftedCandidateHomeCount r reg clearance cap visitors fill (home j) p <
      (quota : ℝ≥0∞)} := by
  let E : Set Outcome := {o | ∀ j,
    s.warmTransportObservedTerminalCount o.1.val r (fun _ ↦ false) (home j) univ o.2.1 < (quota : ℝ≥0∞)}
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt
      (s.measurable_warmTransportFreezeOutcomeCandidateHomeCount r (home j) (hHome j)) measurable_const
  have hObs : Measurable observe := (s.physicalFreezeGeometry r reg clearance cap visitors fill).measurable_observe
    Finset.univ s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  change _ = μ (observe ⁻¹' E)
  rw [← Measure.map_apply hObs hE, s.map_observePhysicalFreeze_eq_sum v r reg clearance cap visitors fill,
    Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro F _
  have hF : Measurable (tagFreezeOutcome (Ω := s.LiftedExterior) (A := s.FreezeArm) Finset.univ F) :=
    (measurableEmbedding_deletionSigmaMk F).measurable
  have hSet : MeasurableSet {z : s.PhysicalFreezeBranchRecord F.val | ∀ j,
      s.warmTransportObservedTerminalCount F.val r (fun _ ↦ false) (home j) univ z < (quota : ℝ≥0∞)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt
      (s.measurable_warmTransportObservedTerminalCount F.val r (fun _ ↦ false) (hHome j)
        MeasurableSet.univ) measurable_const
  rw [Measure.map_apply measurable_fst hSet, Measure.map_apply hF hE]
  rfl

set_option maxHeartbeats 2000000 in
/-- Every original marked short window certified by the actual site
tests contributes a distinct candidate before the auxiliary selection.
This transfers a joint shortage event on any finite set of home cells. -/
theorem measure_warmTransportLiftedCandidateHomeShortage_le_twoCut
    {J : Type*} [Fintype J] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (site : J → Fin 3 → Fin m) (cell : J → Fin 3 → Fin n)
    (hRadius : r = torusMeshWidth b.side m) {w R : ℝ} (hw : w ≤ 1 / 2)
    (hR₀ : 0 ≤ R) (hSide : R < b.side.val / 2) (hR : R < w * r) (hRr : R ≤ r)
    (hPair : 2 * R ≤ r) (hClear : clearance ≤ r)
    (E : J → s.Active → Set Z) (hE : ∀ j i, MeasurableSet (E j i)) (quota : ℕ)
    (hCertified : ∀ p : Y, ∀ j i, rec p ∈ E j i →
      s.WarmTransportPhysicalSitePass r reg clearance cap visitors p (torusMeshCenter b.side (site j)) ∧
      s.physicalFreezeEnds p.1 i 0 ∈ torusTerminalCube b.side (site j) w (cell j) ∧
      torusDistance b.side (torusMeshCenter b.side (site j)) (s.physicalFreezeEnds p.1 i 0) ≤ r ∧
      ∀ (a d : Fin (2 * halfPieces k)) (q u : Time),
        torusDistance b.side ((rec p).2 (wholePeriodPieceSlot s.closure k i.val a.val) q 0)
          ((rec p).2 (wholePeriodPieceSlot s.closure k i.val d.val) u 0) ≤ R) :
    μ {p | ∀ j, s.warmTransportLiftedCandidateHomeCount r reg clearance cap visitors fill
      (torusMeshCell b.side (site j)) p < (quota : ℝ≥0∞)} ≤
      ν {p | ∀ j, (∑ i : s.Active, (E j i).indicator (1 : Z → ℝ≥0∞) (read p)) < (quota : ℝ≥0∞)} := by
  let Test : Set Z := {z | ∀ j, (∑ i : s.Active, (E j i).indicator (1 : Z → ℝ≥0∞) z) < (quota : ℝ≥0∞)}
  have hTest : MeasurableSet Test := by
    simp only [Test, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt (Finset.measurable_fun_sum _ fun i _ ↦
      measurable_const.indicator (hE j i)) measurable_const
  have hMap : Measure.map rec μ = Measure.map read ν := (s.map_fixedTwoCutLoopMeasure_eq_fullyLiftedFreeze v).symm
  change _ ≤ ν (read ⁻¹' Test)
  rw [← Measure.map_apply (measurable_fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) hTest,
    ← hMap, Measure.map_apply s.measurable_reconstructPhysicalFreeze hTest]
  apply measure_mono_ae
  have hHit (j : J) := s.ae_mem_warmTransportLiftedUnfrozenTerminalHit_of_reconstructed_window
    v hm hn (site j) (cell j) reg clearance cap visitors fill hw hR₀ hSide (hRadius ▸ hR)
    (hRadius ▸ hRr) (hRadius ▸ hPair) (hRadius ▸ hClear) (torusMeshCenter b.side (site j))
  filter_upwards [ae_all_iff.2 hHit] with p hp hShort
  intro j
  let C := Finset.univ.filter (fun i : s.Active ↦ rec p ∈ E j i)
  let F := s.physicalFreezeTerminal r reg clearance cap visitors fill p
  let z := (exposeFrozenArmArray F p : s.PhysicalFreezeBranchSample F).1
  let home := torusMeshCell b.side (site j)
  have hHit (i : C) : p ∈ s.warmTransportLiftedUnfrozenTerminalHit r reg clearance cap visitors fill
      home (torusTerminalCube b.side (site j) w (cell j)) i.val := by
    obtain ⟨hPass, hPos, hLocal, hWindow⟩ := hCertified p j i.val (Finset.mem_filter.mp i.property).2
    have h := hp j i.val (hRadius ▸ hPass) hPos (hRadius ▸ hLocal) hWindow
    rw [← hRadius] at h
    exact h
  let emb : C ↪ {i : s.Active // i ∉ F} := ⟨fun i ↦ ⟨i.val, (hHit i).2⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun i : {i : s.Active // i ∉ F} ↦ i.val) h)⟩
  have hCount : (C.card : ℝ≥0∞) ≤ s.warmTransportLiftedCandidateHomeCount r reg clearance cap visitors fill home p := by
    change (C.card : ℝ≥0∞) ≤ s.warmTransportObservedTerminalCount F r (fun _ ↦ false) home univ z
    rw [warmTransportObservedTerminalCount_eq_card s F r]
    simp only [and_self, Finset.filter_true]
    have hSub : (Finset.univ : Finset C).map emb ⊆ warmTransportTerminalCandidates s F r home z := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := (hHit i).1
      change p ∈ s.warmTransportLiftedTerminalHit r home (torusTerminalCube b.side (site j) w (cell j)) i.val at h
      exact ⟨mem_univ _, h.2⟩
    have h := Finset.card_le_card hSub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe] at h
    exact_mod_cast h
  have hSum : (∑ i : s.Active, (E j i).indicator (1 : Z → ℝ≥0∞) (rec p)) = C.card := by
    simp only [C, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : rec p ∈ E j i
    · simp [hi]
    · simp [hi]
  rw [hSum]
  exact hCount.trans_lt (hShort j)

end
end BoseEinstein.OpenArmWholePeriodStitch
