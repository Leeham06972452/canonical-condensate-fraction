import BoseEinstein.WarmTransportRetainedClosedStratum
import BoseEinstein.WarmTransportAcceptedMeasure
import BoseEinstein.WarmTransportDiagonalMeasuredArms

/-! The actual held site labels and their normalized physical unary
masses are measurable jointly in the common environment. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportOrderedIndex from BoseEinstein.WarmTransportOrderedClosedRoute

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1750000
attribute [local irreducible] openRootTestedArmKernel openRootOneArmHeat warmTransportEditRemainder
  warmTransportDiagonalPosition splitRootFreezeRecord moveIndependentMiddle

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (G : Finset s.Active) (hFrozen : Disjoint G t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "closed" => s.PhysicalFreezeBranchRecord F

theorem measurable_warmTransportMovingUnary_joint (i : G) :
    Measurable (fun p : X × (Z × X) ↦
      s.warmTransportMovingUnary t G hFrozen v r reg clearance cap visitors fill p.1 p.2.1 i p.2.2) := by
  let E := X × (Z × X)
  let edit (p : E) := s.warmTransportEditRemainder t G (fun _ ↦ p.2.2) p.2.1
  have hEdit : Measurable edit := (s.measurable_warmTransportEditRemainder t G).comp
    ((Measurable.of_eval fun _ ↦ measurable_snd.snd).prodMk measurable_snd.fst)
  have hBase : Measurable (fun p : E ↦ (p.2.1, p.1)) := measurable_snd.fst.prodMk measurable_fst
  have hPos (j : s.Active) : Measurable (fun p : E ↦ s.warmTransportDiagonalPosition t p.1 p.2.1 j) :=
    (s.measurable_warmTransportDiagonalPosition_joint t j).comp hBase
  let Allowed := {p : E | ∀ j ∉ G, clearance < torusDistance b.side p.2.2
    (s.warmTransportDiagonalPosition t p.1 p.2.1 j)}
  have hAllowed : MeasurableSet Allowed := by
    change MeasurableSet {p : E | ∀ j ∉ G, clearance <
      torusDistance b.side p.2.2 (s.warmTransportDiagonalPosition t p.1 p.2.1 j)}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ∈ G
    · simp [hj]
    · simpa [hj] using measurableSet_lt (measurable_const (a := clearance))
        ((continuous_torusDistance b.side).measurable.comp (measurable_snd.snd.prodMk (hPos j)))
  have hPair : Measurable (fun p : E ↦ (edit p, p.1)) := hEdit.prodMk measurable_fst
  have hHeat (d : Fin 2) : Measurable (fun p : E ↦ s.openRootOneArmHeat t p.1 p.1 (edit p) (i.val, d)) :=
    (s.measurable_warmTransportDiagonalOneArmHeat t (i.val, d)).comp hPair
  let j (d : Fin 2) : R := ⟨(i.val, d), fun h ↦ Finset.disjoint_left.mp hFrozen i.property h⟩
  have hTest (d : Fin 2) : Measurable (fun p : E ↦
      s.openRootTestedArmKernel t.root v p.1 p.1 r reg clearance cap visitors F fill (j d) (edit p) univ) :=
    (s.measurable_warmTransportDiagonalTestedArmMass t v r reg clearance cap visitors fill (j d)).comp hPair
  let f (p : E) := (∏ d : Fin 2, s.openRootOneArmHeat t p.1 p.1 (edit p) (i.val, d)) *
    ∏ d : Fin 2, s.openRootTestedArmKernel t.root v p.1 p.1 r reg clearance cap visitors F fill (j d) (edit p) univ
  have hf : Measurable f := (Finset.measurable_prod _ fun d _ ↦ hHeat d).mul
    (Finset.measurable_prod _ fun d _ ↦ hTest d)
  unfold warmTransportMovingUnary
  exact Measurable.ite hAllowed hf measurable_const

variable {m : ℕ} (mark : Fin (m + 1) ↪ s.Active)
  (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hRouteFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)

local notation "H" => deletionOrderedRouteSupport mark
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "I" => warmTransportOrderedIndex s t mark hRoot
local notation "M" => s.warmTransportSplitFreezeRecord t H hRoot
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hRouteFrozen

include hRouteFrozen in
theorem measurable_warmTransportOrderedClosedRouteUnary (i : Fin (m + 1)) :
    Measurable (fun p : Held × X ↦ raw p.1 i p.2) := by
  let z (a : Held) : Z := (M).symm (a.1, fun _ ↦ 0)
  have hz : Measurable z := (M).symm.measurable.comp (measurable_fst.prodMk measurable_const)
  exact ((s.measurable_warmTransportMovingUnary_joint t H hRouteFrozen v r reg clearance cap visitors fill
    ((s.warmTransportMovingExposedEquiv t H hRoot).symm (I i))).comp
      (measurable_fst.snd.prodMk ((hz.comp measurable_fst).prodMk measurable_snd))).ennreal_toReal

/-- The fixed-site unary probability density used by the endpoint label
sampler and by the physical route changes. -/
def warmTransportOrderedNormalizedUnary (i : Fin (m + 1)) (p : Held × X) : ℝ :=
  deletionNormalizedDensity volume (raw p.1 i) p.2

theorem measurable_warmTransportOrderedNormalizedUnary (i : Fin (m + 1)) :
    Measurable (s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hRouteFrozen i) := by
  have hf := s.measurable_warmTransportOrderedClosedRouteUnary t v r reg clearance cap visitors fill mark hRoot hRouteFrozen i
  have hMass : Measurable (fun a : Held ↦ ∫ x, raw a i x) := hf.stronglyMeasurable.integral_prod_right'.measurable
  exact hf.div (hMass.comp measurable_fst)

end
end BoseEinstein.OpenArmWholePeriodStitch

