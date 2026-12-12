import BoseEinstein.CanonicalSubperiodTerminalNativeRejection
import BoseEinstein.CanonicalSubperiodPathSelectionHits
import BoseEinstein.GoodSiteJointFailure

/-! # Native retained-count tests on the joint physical path law -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box)

local notation "Paths" => CanonicalSubperiodPathSelectionSample b

/-- The measured native count reads the physical free-pair home count
from the original path sample. -/
theorem canonicalSubperiodTerminalSiteCount_pathSelectionCells
    {m : ℕ} (hm : 0 < m) (site : Child m) (p : Paths) :
    canonicalSubperiodTerminalSiteCount b hm site (canonicalSubperiodPathSelectionCells b hm p) =
      (canonicalSubperiodPathHitLabels b hm site univ p).card := by
  rw [← canonicalSubperiodPathCellHitCount_eq_card b hm site univ p]
  unfold canonicalSubperiodPathCellHitCount canonicalSubperiodPairCellHitCount canonicalSubperiodPathSelectionCells
    canonicalSubperiodPairedCells canonicalSubperiodTerminalSiteCount
  dsimp only [Function.comp_apply]
  simp only [mem_univ, and_true, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp_all <;> assumption

/-- Native badness on valid witness coordinates is exactly shortage of
the original free compact labels whose incoming anchors are at that
site. Coordinates outside the fine grid give no witness. -/
theorem canonicalSubperiodTerminalFineBad_pathSelectionCells
    {m : ℕ} (hm : 0 < m) (a radius : ℝ) (w : GoodSiteWitness.Position) (p : Paths) :
    canonicalSubperiodTerminalFineBad b hm a radius (canonicalSubperiodPathSelectionCells b hm p) w ↔
      ∃ hw : ∀ k, w k < m,
        ((canonicalSubperiodPathHitLabels b hm (fun k ↦ ⟨w k, hw k⟩) univ p).card : ℝ) <
          a * radius ^ 3 / 2 := by
  unfold canonicalSubperiodTerminalFineBad
  simp_rw [canonicalSubperiodTerminalSiteCount_pathSelectionCells]

variable (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "selected[" cutoff "]" => canonicalSubperiodSelectedLaw b v T l hr radius regularity clearance
  anchorCap visitorCap baseline fill cutoff
local notation "lifted" => canonicalSubperiodLiftedMeasure b v T l hr
local notation "native[" cutoff "," hm "]" => canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill T cutoff hm

/-- The original marked trajectory test probabilities and the retained
selection loss give the joint shortage bound on the actual measured
native environment. -/
theorem measure_canonicalSubperiodTerminalFineBad_le_of_pathTests
    (hl : 0 < l) (cutoff : ℝ) {m n L : ℕ} (hm : 0 < m) {R ζ : ℝ}
    (P : Measure Paths) [IsProbabilityMeasure P]
    (hPath : MeasurePreserving (canonicalSubperiodPathSelectionPath b) P lifted)
    (hSelected : MeasurePreserving (canonicalSubperiodPathSelectionSelected b) P selected[cutoff])
    (a : ℝ) (S : Finset GoodSiteWitness.Position) (hS : BalancedPeriodicSites n L R ζ S)
    {Φ : Type} [Fintype Φ]
    (visitor irregular : CanonicalSubperiodArmArray b → GoodSiteWitness.Position → Prop)
    (close : Φ → CanonicalSubperiodArmArray b → GoodSiteWitness.Position → Prop)
    (shortage : CanonicalSubperiodArmArray b → GoodSiteWitness.Position → Prop)
    (hVisitorMeas : ∀ w, MeasurableSet {x | visitor x w})
    (hIrregularMeas : ∀ w, MeasurableSet {x | irregular x w})
    (hCloseMeas : ∀ phase w, MeasurableSet {x | close phase x w})
    (hShortageMeas : ∀ w, MeasurableSet {x | shortage x w})
    {pTest pSelection : ℝ≥0∞} (hTestBase : pTest ≤ 1) (hSelectionBase : pSelection ≤ 1)
    (hVisitor : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      lifted {x | ∀ w ∈ V, visitor x w} ≤ pTest ^ V.card)
    (hIrregular : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      lifted {x | ∀ w ∈ V, irregular x w} ≤ pTest ^ V.card)
    (hClose : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V → ∀ phase,
      lifted {x | ∀ w ∈ V, close phase x w} ≤ pTest ^ V.card)
    (hShortage : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      lifted {x | ∀ w ∈ V, shortage x w} ≤ pTest ^ V.card)
    (hSelection : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      P {p | ∀ w ∈ V, goodSiteNeighborhoodPass visitor irregular close shortage
        (canonicalSubperiodPathSelectionPath b p) w ∧
        ∃ hw : ∀ k, w k < m,
          ((canonicalSubperiodPathHitLabels b hm (fun k ↦ ⟨w k, hw k⟩) univ p).card : ℝ) <
            a * radius ^ 3 / 2} ≤ pSelection ^ V.card) :
    native[cutoff,hm] {p | ∀ w ∈ S, canonicalSubperiodTerminalFineBad b hm a radius p w} ≤
      goodSiteJointFailureBase (4 + Fintype.card Φ) (max pTest pSelection) ^ S.card := by
  let read := canonicalSubperiodPathSelectionCells b hm
  let bad p w := canonicalSubperiodTerminalFineBad b hm a radius (read p) w
  have hRead : MeasurePreserving read P native[cutoff,hm] := measurePreserving_canonicalSubperiodPathSelectionCells
    b v T l hr radius regularity clearance anchorCap visitorCap baseline fill hl cutoff hm P hSelected
  have hE : MeasurableSet {p | ∀ w ∈ S, canonicalSubperiodTerminalFineBad b hm a radius p w} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_canonicalSubperiodTerminalFineBad b hm a radius w
  rw [← hRead.measure_preimage hE.nullMeasurableSet]
  exact measure_all_bad_le_of_four_tests_and_selection P lifted hPath S hS visitor irregular close shortage bad
    hVisitorMeas hIrregularMeas hCloseMeas hShortageMeas hTestBase hSelectionBase hVisitor hIrregular hClose hShortage
    (fun V hV ↦ by simpa only [bad, read, canonicalSubperiodTerminalFineBad_pathSelectionCells] using hSelection V hV)

end
end BoseEinstein



