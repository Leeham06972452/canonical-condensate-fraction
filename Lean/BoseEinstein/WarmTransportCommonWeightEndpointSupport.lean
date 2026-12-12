import BoseEinstein.WarmTransportOrderedTerminalIntensity
import BoseEinstein.WarmTransportCrossedHeldProbability
import BoseEinstein.CanonicalDeletionEndpointAffinity

/-! The common deletion weight supports both physical terminal label draws. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000

/-- Positive common weight requires positive intensity at each endpoint. -/
theorem endpoint_intensities_pos_of_commonDeletionWeight_ne_zero {e δ a b : ℝ}
    (h : ENNReal.ofReal (commonDeletionWeight e δ a b) ≠ 0) : 0 < a ∧ 0 < b := by
  have hPos := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)
  unfold commonDeletionWeight at hPos
  split at hPos
  · have hMin := hPos.trans_le (min_le_right e (min a b))
    exact ⟨hMin.trans_le (min_le_left a b), hMin.trans_le (min_le_right a b)⟩
  · exact (lt_irrefl _ hPos).elim

variable {b : Box} {T : Temperature} {k base depth : ℕ}
  (x y : ℕ → Child base) (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  (α : ℝ) (region : Child (base ^ depth) → Set (Torus b.side))

local notation "Active" => WarmTransportCrossedHeldActiveIndex b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "B[" z "]" => (rep z.1).warmTransportCrossedOrbitRepresentative z.2.1
local notation "st[" z "]" => (rep z.1).crossedStitch (B[z]).1 (B[z]).2
local notation "res[" z "]" => (rep z.1).warmTransportCrossedReservedAnchor
local notation "ord[" z "]" => (rep z.1).warmTransportCrossedHeldOrder z.2.2
local notation "mark[" z "]" => (ord[z]).trans ((rep z.1).warmTransportCrossedFreeMark (B[z]).1 (B[z]).2)
local notation "tag[" z "]" => (rep z.1).warmTransportCrossedAuxiliaryTag (B[z]).1 (B[z]).2 res[z]
local notation "hRoot[" z "]" => (rep z.1).warmTransportCrossedAuxiliaryTag_notMem (B[z]).1 (B[z]).2 ord[z] res[z]
  ((rep z.1).warmTransportCrossedHeldOrder_noReserve z.2.2)
local notation "hFrozen[" z "]" => ((rep z.1).warmTransportCrossedRouteSupport (B[z]).1 (B[z]).2 ord[z]).1
local notation "fill[" z "]" => (rep z.1).stitch.canonicalFreezeFill (rep z.1).tag.root
local notation "term[" z "]" => (st[z]).warmTransportOrderedEndpointLabelWeight tag[z] mark[z] hRoot[z] hFrozen[z]
  v r reg clearance cap visitors fill[z] α

/-- On each active crossed fibre the original common unary weight
guarantees positive terminal label sums on both sides. -/
theorem warmTransportCrossedCommonWeight_terminalLabelWeight_pos
    (z : Active) (a : WarmTransportCrossedHeldActiveFibre z) {e δ c₀ c₁ : ℝ}
    (hc₀ : c₀ = deletionLabelWeight
      (term[z] (torusMeshCell b.side (ancestor x depth)) (region (ancestor x depth))) a)
    (hc₁ : c₁ = deletionLabelWeight
      (term[z] (torusMeshCell b.side (ancestor y depth)) (region (ancestor y depth))) a)
    (h : ENNReal.ofReal (commonDeletionWeight e δ c₀ c₁) ≠ 0)
    (i : Child (base ^ depth)) (hi : i = ancestor x depth ∨ i = ancestor y depth) :
    0 < deletionLabelWeight (term[z] (torusMeshCell b.side i) (region i)) a := by
  obtain ⟨hStart, hFinish⟩ := endpoint_intensities_pos_of_commonDeletionWeight_ne_zero h
  rcases hi with rfl | rfl
  · exact hc₀ ▸ hStart
  · exact hc₁ ▸ hFinish

end
end BoseEinstein

