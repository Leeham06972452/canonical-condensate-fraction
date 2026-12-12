import BoseEinstein.WarmTransportHeldObservedCount
import BoseEinstein.WarmTransportOrderedHomeCount

/-! The compact count is unchanged by moving the physical terminal positions. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1700000

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "obs" => s.warmTransportObservedTerminalCount F
local notation "retain" => s.warmTransportRetainedMovingSet t

/-- With the terminal test equal to the whole torus, every summand reads
only the two observed anchors and the fixed selection tag. -/
theorem warmTransportObservedTerminalCount_univ_eq_of_anchors (r : ℝ) (home : Set X)
    {z z' : C}
    (hAnchor : ∀ j : RemainingArm F,
      s.observedFreezeAnchor F z.1.1 j = s.observedFreezeAnchor F z'.1.1 j) :
    obs r t.selection home univ z = obs r t.selection home univ z' := by
  unfold warmTransportObservedTerminalCount
  apply Finset.sum_congr rfl
  intro i _
  simp only [warmTransportClosedTerminalEvent, indicator_apply, mem_ofPred_eq, mem_univ,
    true_and, Pi.one_apply, hAnchor]

variable {m : ℕ} (mark : Fin (m + 1) ↪ s.Active)
  (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "G" => deletionOrderedRouteSupport mark
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "M" => s.warmTransportSplitFreezeRecord t G hRoot
local notation "S" => s.splitRootFreezeRecord F t.root

open private warmTransportOrderedIndex from BoseEinstein.WarmTransportOrderedClosedRoute

/-- Every original anchor, including the auxiliary root's anchors, reads
the same value throughout an ordered moving section. -/
theorem warmTransportOrderedClosedRoute_observedFreezeAnchor (a : Held) (u : Fin (m + 1) → X)
    (j : RemainingArm F) :
    s.observedFreezeAnchor F ((E).symm (a, u)).1.1 j =
      s.observedFreezeAnchor F ((E).symm (a, fun _ ↦ 0)).1.1 j := by
  let v := u ∘ (warmTransportOrderedIndex s t mark hRoot).symm
  have hExposed (w : Fin (m + 1) → X) :
      ((E).symm (a, w)).1.1 = (s.splitRootExposed t.root).symm
        (a.2, ((M).symm (a.1, w ∘ (warmTransportOrderedIndex s t mark hRoot).symm)).1.1) := by
    have h := (s.splitRootExposed t.root).symm_apply_apply ((E).symm (a, w)).1.1
    change (s.splitRootExposed t.root).symm
      ((S ((E).symm (a, w))).2, (S ((E).symm (a, w))).1.1.1) = _ at h
    rw [s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm] at h
    exact h.symm
  rw [hExposed u, hExposed (fun _ ↦ 0)]
  change s.observedFreezeAnchor F ((s.splitRootExposed t.root).symm
    (a.2, ((M).symm (a.1, v)).1.1)) j =
      s.observedFreezeAnchor F ((s.splitRootExposed t.root).symm
        (a.2, ((M).symm (a.1, fun _ ↦ 0)).1.1)) j
  rw [s.warmTransportSplitFreezeRecord_symm_eq_edit t G hRoot a.1 v,
    s.insertRootExposed_warmTransportEditRemainder t G _ hRoot]
  simp only [observedFreezeAnchor, s.freezePins_anchor_warmSeamEditExposed]

/-- The full compact quota count on the held section includes the
auxiliary root whenever it satisfies the original home and radius tests. -/
def warmTransportHeldCompactCount (r : ℝ) (home : Set X) (a : Held) : ℝ≥0∞ :=
  obs r t.selection home univ ((E).symm (a, fun _ ↦ 0))

theorem measurable_warmTransportHeldCompactCount (r : ℝ) {home : Set X}
    (hHome : MeasurableSet home) :
    Measurable (s.warmTransportHeldCompactCount t mark hRoot r home) :=
  (s.measurable_warmTransportObservedTerminalCount F r t.selection hHome MeasurableSet.univ).comp
    ((E).symm.measurable.comp (measurable_id.prodMk measurable_const))

theorem warmTransportObservedTerminalCount_univ_eq_heldCompactCount (r : ℝ) (home : Set X)
    (a : Held) (u : Fin (m + 1) → X) :
    obs r t.selection home univ ((E).symm (a, u)) =
      s.warmTransportHeldCompactCount t mark hRoot r home a :=
  s.warmTransportObservedTerminalCount_univ_eq_of_anchors t r home
    (s.warmTransportOrderedClosedRoute_observedFreezeAnchor t mark hRoot a u)

local notation "heldEvent" => s.warmTransportClosedRetainedHeldEvent t mark hRoot

/-- On the exact retained-set stratum, the actual count lies between
the number of held home labels and that number plus the reserved root. -/
theorem warmTransportHeldCompactCount_homeLabel_bounds (hFrozen : Disjoint G F)
    (r : ℝ) (home sites : Set X)
    (hSubset : home ⊆ sites) {a : Held} (ha : a ∈ heldEvent r sites) :
    let n : ℝ≥0∞ := (s.warmTransportOrderedHomeLabels t mark hRoot hFrozen home a).card
    n ≤ s.warmTransportHeldCompactCount t mark hRoot r home a ∧
      s.warmTransportHeldCompactCount t mark hRoot r home a ≤ n + 1 := by
  intro n
  let u : Fin (m + 1) → X := fun _ ↦ 0
  let z : C := (E).symm (a, u)
  have hz : (E z) = (a, u) := (E).apply_symm_apply _
  have hStratum : retain r sites z.1.1 = G := by
    change z ∈ {z : C | retain r sites z.1.1 = G}
    rw [s.preimage_warmTransportClosedRetainedHeldEvent t mark hRoot r sites]
    simpa only [mem_preimage, hz] using ha
  have hCount : s.warmTransportMovingObservedTerminalCount t r home univ z = n := by
    unfold warmTransportMovingObservedTerminalCount
    have he := s.sum_warmTransportRetainedMovingSet_eq_orderedHomeLabels t mark hRoot hFrozen r
      home sites hSubset z hStratum (univ.indicator (1 : X → ℝ≥0∞))
    rw [he, hz]
    simp [n, nsmul_eq_mul]
  have h := s.warmTransportObservedTerminalCount_moving_bounds t r home univ z
  rw [hCount] at h
  exact h

/-- A quota above one guarantees an actual eligible moving label in the
home, even when the reserved root contributes to the original count. -/
theorem warmTransportOrderedHomeLabels_nonempty_of_heldCompactCount (hFrozen : Disjoint G F)
    (r : ℝ) (home sites : Set X)
    (hSubset : home ⊆ sites) {a : Held} (ha : a ∈ heldEvent r sites)
    {quota : ℕ} (hQuota : 1 < quota)
    (hCount : (quota : ℝ≥0∞) ≤ s.warmTransportHeldCompactCount t mark hRoot r home a) :
    (s.warmTransportOrderedHomeLabels t mark hRoot hFrozen home a).Nonempty := by
  have hBound := (s.warmTransportHeldCompactCount_homeLabel_bounds t mark hRoot hFrozen r home sites
    hSubset ha).2
  by_contra hEmpty
  have he : s.warmTransportOrderedHomeLabels t mark hRoot hFrozen home a = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hEmpty
  have hOne : (quota : ℝ≥0∞) ≤ 1 := hCount.trans (by simpa only [he, Finset.card_empty, Nat.cast_zero,
    zero_add] using hBound)
  have hGt : (1 : ℝ≥0∞) < (quota : ℝ≥0∞) := by exact_mod_cast hQuota
  exact hGt.not_ge hOne

end
end BoseEinstein.OpenArmWholePeriodStitch
