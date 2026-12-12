import BoseEinstein.WarmTransportCandidateMassUpper
import BoseEinstein.WarmTransportSegmentDiameterReadout

/-! Certified short terminal events of the original two-cut paths lower-bound the actual candidate count. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]

local notation "X" => Torus b.side
local notation "Z" => LabelledEndpoints b × WholePeriodPathArray b
local notation "Y" => s.LiftedFreezeSample
local notation "Tags" => Finset.powerset (Finset.univ : Finset s.Active)
local notation "rec" => s.reconstructPhysicalFreeze

set_option maxHeartbeats 1650000 in
/-- The original fixed two-cut probability of every short marked event
certified at the terminal site contributes to the total observed closed
candidate population. -/
theorem sum_twoCut_certifiedTerminalEvent_le_warmTransportClosedCandidateTerminalMass
    (v : Interaction) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n)
    (reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm) {w R : ℝ}
    (hw : w ≤ 1 / 2) (hR₀ : 0 ≤ R) (hSide : R < b.side.val / 2)
    (hR : R < w * torusMeshWidth b.side m) (hRr : R ≤ torusMeshWidth b.side m) (hPair : 2 * R ≤ torusMeshWidth b.side m)
    (hClear : clearance ≤ torusMeshWidth b.side m) (x : X)
    (E : s.Active → Set Z) (hE : ∀ i, MeasurableSet (E i)) :
    let r := torusMeshWidth b.side m
    let home := torusMeshCell b.side site
    let U := torusTerminalCube b.side site w cell
    (∀ p : Y, ∀ i : s.Active, rec p ∈ E i →
      s.WarmTransportPhysicalSitePass r reg clearance cap visitors p x ∧
      s.physicalFreezeEnds p.1 i 0 ∈ U ∧ torusDistance b.side x (s.physicalFreezeEnds p.1 i 0) ≤ r ∧
      ∀ (j l : Fin (2 * halfPieces k)) (q u : Time),
        torusDistance b.side ((rec p).2 (wholePeriodPieceSlot s.closure k i.val j.val) q 0)
          ((rec p).2 (wholePeriodPieceSlot s.closure k i.val l.val) u 0) ≤ R) →
    (∑ i : s.Active,
      fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second
        (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second ⁻¹' E i)) ≤
      ∑ F : Tags, s.warmTransportClosedCandidateTerminalMass F.val v r reg clearance cap visitors fill home U := by
  intro r home U hCertified
  let μ := s.fullyLiftedFreezeMeasure v
  let ν := fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second
  let read := fixedTwoCutChronologicalPaths b s.halfTime s.first s.second
  have hRead : Measurable read := measurable_fixedTwoCutChronologicalPaths b s.halfTime s.first s.second
  have hMap : μ.map rec = ν.map read := (s.map_fixedTwoCutLoopMeasure_eq_fullyLiftedFreeze v).symm
  have hHome : MeasurableSet home := measurableSet_torusMeshCell b.side site
  have hU : MeasurableSet U := measurableSet_torusTerminalCube b.side site w cell
  rw [s.sum_warmTransportClosedCandidateTerminalMass_eq_lifted v r reg clearance cap visitors fill home U hHome hU]
  apply Finset.sum_le_sum
  intro i _
  change ν (read ⁻¹' E i) ≤ _
  rw [← Measure.map_apply hRead (hE i), ← hMap, Measure.map_apply s.measurable_reconstructPhysicalFreeze (hE i)]
  apply measure_mono_ae
  filter_upwards [s.ae_mem_warmTransportLiftedUnfrozenTerminalHit_of_reconstructed_window v hm hn site cell
    reg clearance cap visitors fill hw hR₀ hSide hR hRr hPair hClear x] with p hp hi
  obtain ⟨hPass, hHit, hLocal, hWindow⟩ := hCertified p i hi
  exact hp i hPass hHit hLocal hWindow

end
end BoseEinstein.OpenArmWholePeriodStitch
