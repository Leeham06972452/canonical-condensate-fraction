import BoseEinstein.WarmTransportClosedMeasuredSelection
import BoseEinstein.WarmTransportGraphEditClearance

/-! Joint measurability of the physical diagonal heat and tested masses
with a variable auxiliary phase-zero position. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal

open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private warm_openRootTestedArmKernel_diag from BoseEinstein.WarmTransportClosedSelection
open private measurable_physicalFreezeTestedArmMass from BoseEinstein.WarmTransportClosedMeasuredSelection

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "X" => Torus b.side
local notation "split" => s.splitRootFreezeRecord F t.root

theorem measurable_warmTransportDiagonalPosition_joint (i : s.Active) :
    Measurable (fun p : Z × X ↦ s.warmTransportDiagonalPosition t p.2 p.1 i) := by
  let a (p : Z × X) := (split).symm p
  have h (p : Z × X) : s.warmTransportDiagonalPosition t p.2 p.1 i = s.physicalFreezeEnds (a p).1 i 0 :=
    congrArg (fun u ↦ u i 0) (s.openRootPhysicalFreezeEnds_diag t p.2 p.1.1)
  rw [show (fun p : Z × X ↦ s.warmTransportDiagonalPosition t p.2 p.1 i) = _ from funext h]
  exact (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp
    (s.measurable_physicalFreezeEnds.comp (split).symm.measurable.fst))

theorem measurable_warmTransportDiagonalOneArmHeat (j : s.Active × Fin 2) :
    Measurable (fun p : Z × X ↦ s.openRootOneArmHeat t p.2 p.2 p.1 j) := by
  unfold openRootOneArmHeat openRootArmPins
  simp only [ite_self]
  exact (measurable_bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val measurable_const).comp
    ((s.measurable_armEndpoints (s.freezeArmIndex j)).comp
      ((s.splitRootExposed t.root).symm.measurable.comp (measurable_snd.prodMk measurable_fst.fst.fst)))

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

theorem measurable_warmTransportDiagonalTestedArmMass (j : RemainingArm F) :
    Measurable (fun p : Z × X ↦
      s.openRootTestedArmKernel t.root v p.2 p.2 r reg clearance cap visitors F fill j p.1 univ) := by
  have h (p : Z × X) :
      s.openRootTestedArmKernel t.root v p.2 p.2 r reg clearance cap visitors F fill j p.1 univ =
        s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill ((split).symm p) j univ :=
    congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
      (warm_openRootTestedArmKernel_diag s v r reg clearance cap visitors fill t p.2 p.1 j)
  rw [show (fun p : Z × X ↦ s.openRootTestedArmKernel t.root v p.2 p.2 r reg clearance cap visitors F fill j p.1 univ) =
    _ from funext h]
  exact (measurable_physicalFreezeTestedArmMass s F v r reg clearance cap visitors fill j).comp
    (split).symm.measurable

end
end BoseEinstein.OpenArmWholePeriodStitch
