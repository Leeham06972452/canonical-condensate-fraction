import BoseEinstein.WarmTransportRetainedClosedStratum

/-! The exact warm route unary mass supplies the measured terminal
intensity and the endpoint label draw on the held environment. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private warmTransportOrderedIndex from BoseEinstein.WarmTransportOrderedClosedRoute

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1500000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "M" => s.warmTransportSplitFreezeRecord t G hRoot
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "S" => s.splitRootFreezeRecord F t.root
local notation "arm[" i "]" => (⟨(mark i, (0 : Fin 2)),
  fun h ↦ Finset.disjoint_left.mp hFrozen (deletionOrderedRouteLabels mark i).property h⟩ : RemainingArm F)

/-- The incoming anchor determining the actual label's home, read from
the held environment. -/
def warmTransportOrderedIncomingAnchor (a : Held) (i : Fin (m + 1)) : X :=
  s.observedFreezeAnchor F ((s.splitRootExposed t.root).symm (a.2, ((M).symm (a.1, fun _ ↦ 0)).1.1)) arm[i]

theorem measurable_warmTransportOrderedIncomingAnchor (i : Fin (m + 1)) :
    Measurable (fun a ↦ s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen a i) :=
  (s.measurable_observedFreezeAnchor F arm[i]).comp ((s.splitRootExposed t.root).symm.measurable.comp
    (measurable_snd.prodMk ((M).symm.measurable.comp (measurable_fst.prodMk measurable_const)).fst.fst))

/-- The held anchor agrees with the original physical anchor for every
moving configuration when the actual closed record is reconstructed. -/
theorem warmTransportOrderedIncomingAnchor_eq_physical (a : Held) (u : Fin (m + 1) → X) (i : Fin (m + 1)) :
    s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen a i =
      s.observedFreezeAnchor F ((E).symm (a, u)).1.1 arm[i] := by
  let v := u ∘ (warmTransportOrderedIndex s t mark hRoot).symm
  let p := (E).symm (a, u)
  have h := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a u
  have hP : (s.splitRootExposed t.root).symm ((S p).2, (S p).1.1.1) = p.1.1 :=
    (s.splitRootExposed t.root).symm_apply_apply p.1.1
  rw [h] at hP
  change s.observedFreezeAnchor F ((s.splitRootExposed t.root).symm
    (a.2, ((M).symm (a.1, fun _ ↦ 0)).1.1)) arm[i] = s.observedFreezeAnchor F p.1.1 arm[i]
  rw [← hP, s.warmTransportSplitFreezeRecord_symm_eq_edit t G hRoot a.1 v,
    s.insertRootExposed_warmTransportEditRemainder t G _ hRoot]
  simp only [observedFreezeAnchor, s.freezePins_anchor_warmSeamEditExposed]

/-- The terminal site uses precisely the physical labels whose held
incoming anchor lies in its home. -/
def warmTransportOrderedHomeLabels (home : Set X) (a : Held) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun i ↦ s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen a i ∈ home

theorem measurableSet_mem_warmTransportOrderedHomeLabels (home : Set X) (hHome : MeasurableSet home)
    (i : Fin (m + 1)) :
    MeasurableSet {a | i ∈ s.warmTransportOrderedHomeLabels t mark hRoot hFrozen home a} := by
  simp only [warmTransportOrderedHomeLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (s.measurable_warmTransportOrderedIncomingAnchor t mark hRoot hFrozen i) hHome

end
end BoseEinstein.OpenArmWholePeriodStitch

