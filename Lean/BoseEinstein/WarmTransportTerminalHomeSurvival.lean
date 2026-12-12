import BoseEinstein.WarmTransportPhysicalSiteSurvival
import BoseEinstein.DeletionTransportTerminalCubeLifts

/-! Passing-site marks reach the actual closed candidate terminal count. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Fintype s.Exterior]
variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n)
variable (reg clearance : ℝ) (cap visitors : ℕ)

local notation "r" => torusMeshWidth b.side m
local notation "H" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "C" => fun p ↦ OpenArmSampledFreezeLayout.context H (Prod.fst p, s.physicalFreezeRecord p)
local notation "pin" => fun (p : s.LiftedFreezeSample) (i : s.Active) (d : Fin 2) ↦
  openArmPhysicalAnchor b.side (Prod.snd p (i, d))
local notation "anchor" => fun (p : s.LiftedFreezeSample) (i : s.Active) (d : Fin 2) ↦
  Prod.fst (s.freezePins (s.freezeArmIndex (i, d)) (Prod.fst (Prod.fst p))) 0

open private physicalFreezeAnchorPosition_eq_pin from BoseEinstein.OpenArmWholePeriodPhysicalFreezeReadout

include hm hn

set_option maxHeartbeats 1300000 in
/-- Every short eligible mark inside the terminal cube at a passing site
survives all freezing rounds and contributes its actual retained-home hit. -/
theorem mem_warmTransportLiftedUnfrozenTerminalHit_of_short_at_passing_site
    (p : s.LiftedFreezeSample) (x : Torus b.side) (i : s.Active) (fill : s.FreezeArm)
    {w R : ℝ} (hw : w ≤ 1 / 2) (hR : R < w * r) (hRr : R ≤ r) (hPair : 2 * R ≤ r)
    (hClear : clearance ≤ r)
    (hFits : ∀ d : Fin 2, s.PhysicalFreezeArmFits (i, d) (p.1, p.2 (i, d)))
    (hPass : s.WarmTransportPhysicalSitePass r reg clearance cap visitors p x)
    (hTerminal : s.physicalFreezeEnds p.1 i 0 ∈ torusTerminalCube b.side site w cell)
    (hLocal : torusDistance b.side x (s.physicalFreezeEnds p.1 i 0) ≤ r)
    (hShort : ∀ d : Fin 2, torusDistance b.side (pin p i d) (s.physicalFreezeEnds p.1 i d) ≤ R)
    (hOwnRegular : ∀ d : Fin 2, ¬ (C p).armIrregular (p.2 (i, d)))
    (hOwnConfined : ∀ d : Fin 2, ¬ (C p).armUnconfined (p.2 (i, d))) :
    p ∈ s.warmTransportLiftedUnfrozenTerminalHit r reg clearance cap visitors fill (torusMeshCell b.side site)
      (torusTerminalCube b.side site w cell) i := by
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hTrim : s.physicalFreezeEnds p.1 i 0 ∈ torusTrimmedMeshCell b.side site w := by
    rw [← iUnion_torusTerminalCube_eq_trimmed b.side hn site hw]
    exact Set.mem_iUnion.mpr ⟨cell, hTerminal⟩
  have hEnd (d : Fin 2) : s.physicalFreezeEnds p.1 i d = s.physicalFreezeEnds p.1 i 0 := by
    fin_cases d
    · rfl
    · exact (s.physicalFreezeEnds_shared p.1 i).symm
  have hAnchor (d : Fin 2) : pin p i d = anchor p i d :=
    (hFits d).2.1.trans (physicalFreezeAnchorPosition_eq_pin s p.1 (s.freezeArmIndex (i, d)))
  have hNear (d : Fin 2) : torusDistance b.side (anchor p i d) (s.physicalFreezeEnds p.1 i 0) ≤ R := by
    rw [← hAnchor, ← hEnd d]
    exact hShort d
  have hHome : anchor p i 0 ∈ torusMeshCell b.side site := by
    apply mem_torusMeshCell_of_mem_trimmed_of_distance_lt b.side hm site hTrim
    rw [torusDistance_comm]
    exact (hNear 0).trans_lt hR
  have hA : torusDistance b.side (anchor p i 0) (anchor p i 1) ≤ r := by
    have hTriangle := torusDistance_triangle b.side (anchor p i 0) (s.physicalFreezeEnds p.1 i 0) (anchor p i 1)
    rw [torusDistance_comm b.side (s.physicalFreezeEnds p.1 i 0)] at hTriangle
    linarith only [hTriangle, hNear 0, hNear 1, hPair]
  have hUnfrozen := s.not_mem_physicalFreezeTerminal_of_warmTransportPhysicalSitePass r reg clearance cap visitors
    fill p x i hr hClear hFits hPass (fun d ↦ by rw [hEnd]; exact hLocal) (fun d ↦ (hShort d).trans hRr)
    hOwnRegular hOwnConfined
  exact ⟨⟨hTerminal, hHome, hA⟩, hUnfrozen⟩

end
end BoseEinstein.OpenArmWholePeriodStitch
