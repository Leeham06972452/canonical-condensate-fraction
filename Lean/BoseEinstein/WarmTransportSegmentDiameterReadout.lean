import BoseEinstein.WarmTransportArmRegularFromSite
import BoseEinstein.ShortProbeCycleOccupationPieces

/-! Shortness on the original chronological whole-period window implies shortness of each sampled physical arm. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped Classical

open private exists_meshTime_oscillationIndex oscillationMeshIndex from BoseEinstein.CanonicalMarkedIrregularLift

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "Y" => s.LiftedFreezeSample
local notation "X" => Torus b.side
local notation "t" => s.armDuration.val
local notation "N" => s.lengths.length

private theorem warmTransport_exists_freezePieceClock (a : s.Arm) (q : Time) :
    ∃ (j : Fin (N + 1)) (u : Time), s.freezePieceClock (a, j) u = q := by
  let v := if a.2 then q else reverseTime q
  have hN : 0 < N + 1 := Nat.succ_pos _
  obtain ⟨u, hu⟩ := exists_meshTime_oscillationIndex hN v
  let j := oscillationMeshIndex hN v
  refine ⟨j, u, ?_⟩
  have hMesh : openArmChainPieceTime s.halfTime s.lengths j u = v :=
    (openArmChainPieceTime_replicate_eq_meshTime s.halfTime (halfPieces k - 1) j u).trans hu
  by_cases ha : a.2 = true
  · simpa only [freezePieceClock, ha, ite_true, ContinuousMap.coe_mk, v] using hMesh
  · simp only [freezePieceClock, ite_eq_right ha, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hMesh, v]
    apply Subtype.ext
    change 1 - (1 - (q : ℝ)) = (q : ℝ)
    ring

set_option maxHeartbeats 1100000 in
/-- Every pair of points in a physical sampled arm can be read on the
corresponding original chronological slots of the same eligible mark. -/
theorem projectedArmDiameter_le_of_reconstructed_window
    (p : Y) (i : s.Active) (e : Fin 2) {R : ℝ} (hR : 0 ≤ R)
    (hWindow : ∀ (j l : Fin (2 * halfPieces k)) (q u : Time),
      torusDistance b.side ((s.reconstructPhysicalFreeze p).2 (wholePeriodPieceSlot s.closure k i.val j.val) q 0)
        ((s.reconstructPhysicalFreeze p).2 (wholePeriodPieceSlot s.closure k i.val l.val) u 0) ≤ R) :
    intervalDiameter 0 1 (openArmPinnedSamplePath b.side t (p.2 (i, e)).2) ≤ R := by
  let a := s.freezeArmIndex (i, e)
  let arm := openArmPinnedSamplePath b.side t (p.2 (i, e)).2
  have hSlot (j : Fin (N + 1)) : ∃ l : Fin (2 * halfPieces k),
      s.edgeIndex (.inl (a, j)) = wholePeriodPieceSlot s.closure k i.val l.val := by
    have hj : j.val < halfPieces k := s.pieceCount ▸ j.isLt
    let l : Fin (2 * halfPieces k) := ⟨if a.2 then j.val else halfPieces k + j.val, by split <;> omega⟩
    exact ⟨l, s.edgeIndex_arm a j⟩
  have hRead (j : Fin (N + 1)) (u : Time) : arm (s.freezePieceClock (a, j) u) 0 =
      (s.reconstructPhysicalFreeze p).2 (s.edgeIndex (.inl (a, j))) u 0 := by
    let z := s.freezeArmIndex.symm a
    have hz : z = (i, e) := s.freezeArmIndex.symm_apply_apply (i, e)
    have h := (s.physicalFreezePath_eq_reconstruct p (.inl (a, j)) u).symm
    rw [openArmPinnedSamplePath_apply]
    rw [h]
    change _ = localTorusPositionProject b.side
      (OAI.HardSphere.Bridge.leg t (p.2 z).2.1 (p.2 z).2.2.1 (p.2 z).2.2.2 (s.freezePieceClock (a, j) u))
    rw [hz]
  refine intervalDiameter_le 0 1 arm hR fun q u ↦ ?_
  obtain ⟨j, q', hq⟩ := s.warmTransport_exists_freezePieceClock a (intervalTime 0 1 q)
  obtain ⟨l, u', hu⟩ := s.warmTransport_exists_freezePieceClock a (intervalTime 0 1 u)
  obtain ⟨j', hj⟩ := hSlot j
  obtain ⟨l', hl⟩ := hSlot l
  rw [← hq, ← hu, hRead, hRead, hj, hl]
  exact hWindow j' l' q' u'

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]

set_option maxHeartbeats 1200000 in
/-- Shortness of the actual chronological marked window, together with the
local site tests, suffices for each observed candidate terminal hit. -/
theorem ae_mem_warmTransportLiftedUnfrozenTerminalHit_of_reconstructed_window
    (v : Interaction) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n)
    (reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm) {w R : ℝ}
    (hw : w ≤ 1 / 2) (hR₀ : 0 ≤ R) (hSide : R < b.side.val / 2) (hR : R < w * torusMeshWidth b.side m)
    (hRr : R ≤ torusMeshWidth b.side m) (hPair : 2 * R ≤ torusMeshWidth b.side m)
    (hClear : clearance ≤ torusMeshWidth b.side m) (x : X) :
    let r := torusMeshWidth b.side m
    let U := torusTerminalCube b.side site w cell
    ∀ᵐ p ∂s.fullyLiftedFreezeMeasure v, ∀ i : s.Active,
      s.WarmTransportPhysicalSitePass r reg clearance cap visitors p x →
      s.physicalFreezeEnds p.1 i 0 ∈ U → torusDistance b.side x (s.physicalFreezeEnds p.1 i 0) ≤ r →
      (∀ (j l : Fin (2 * halfPieces k)) (q u : Time),
        torusDistance b.side ((s.reconstructPhysicalFreeze p).2 (wholePeriodPieceSlot s.closure k i.val j.val) q 0)
          ((s.reconstructPhysicalFreeze p).2 (wholePeriodPieceSlot s.closure k i.val l.val) u 0) ≤ R) →
      p ∈ s.warmTransportLiftedUnfrozenTerminalHit r reg clearance cap visitors fill (torusMeshCell b.side site) U i := by
  intro r U
  filter_upwards [s.ae_mem_warmTransportLiftedUnfrozenTerminalHit_of_projectedDiameter_at_passing_site v hm hn
    site cell reg clearance cap visitors fill hw hSide hR hRr hPair hClear x] with p hp
  intro i hPass hHit hLocal hWindow
  exact hp i hPass hHit hLocal (fun e ↦ s.projectedArmDiameter_le_of_reconstructed_window p i e hR₀ hWindow)

end
end BoseEinstein.OpenArmWholePeriodStitch
