import BoseEinstein.WarmTransportCrossedHeldFiniteWeights
import BoseEinstein.WarmTransportCommonWeightEndpointSupport
import BoseEinstein.WarmTransportCrossedHeldMiddleWeightedSupport
import BoseEinstein.WarmTransportHeldRouteLowerScales

/-! The original common intensity supplies the exact middle route comparison. -/

namespace BoseEinstein

open Filter GoodSiteRouting MarkedSegment MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 220000

variable {b : Box} {T : Temperature} {k base depth : ℕ}

local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k
local notation "Fibre" => WarmTransportCrossedHeldSourceFibre (b := b) (T := T) (k := k)
local notation "Active" => WarmTransportCrossedHeldActiveIndex b T k
local notation "Y" => WholePeriodCanonicalRemainder b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "X" => Torus b.side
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

variable (hb : 4 ≤ base) (x y : ℕ → Child base) (quota : ℕ)
  (v : Interaction) (r u : ℝ) (cap : ℕ) (α : ℝ)
  (region : Child (base ^ depth) → Set (Torus b.side)) (hα : 0 ≤ α)
  {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
  (fallback : Measure (WholePeriodCanonicalRemainder b T k)) [IsProbabilityMeasure fallback]

local notation "clearance" => u ^ (1 / 16 : ℝ)
local notation "R[" z "]" => warmTransportCrossedHeldSourceLabelledRoute (depth := depth) hb x y quota
  v r u clearance cap cap α region hα z
local notation "A[" z "]" => warmTransportCrossedHeldSourceLabelledAcceptance (b := b) (T := T) (k := k)
  (depth := depth) x y z
local notation "hA[" z "]" => measurableSet_warmTransportCrossedHeldSourceLabelledAcceptance
  (b := b) (T := T) (k := k) (depth := depth) x y z
local notation "ν[" z "]" => warmTransportCrossedHeldSourceFibreMeasure v r u clearance cap cap q (univ : Set X) z
local notation "L[" low "," second "," z "]" => warmTransportCrossedHeldSourceLabelledReadout (depth := depth)
  x y v r u clearance cap cap hq hq₁ (sites := (univ : Set X)) MeasurableSet.univ low fallback second z
local notation "term[" z "]" => (st[z]).warmTransportOrderedEndpointLabelWeight tag[z] mark[z] hRoot[z] hFrozen[z]
  v r u clearance cap cap fill[z] α
local notation "norm[" z "]" => (st[z]).warmTransportOrderedNormalizedUnary tag[z] v r u clearance cap cap fill[z]
  mark[z] hRoot[z] hFrozen[z]
variable {upper lower : ℝ}
local notation "M" => max upper 2 / r ^ 3
local notation "ε" => M * (cap : ℝ) * (4 * Real.pi * clearance ^ 3)
local notation "low" => lower / r ^ 3
local notation "first" => fun s : Bool ↦ if s then ancestor y depth else ancestor x depth

/-- Both physical readouts satisfy the middle TV bound with the common
intensity weight and its exact a.e. endpoint support. -/
theorem warmTransportCrossedHeldSourceLabelledReadout_commonWeight_totalVariation_le
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (hLower : 0 < lower)
    (hWidth : r = torusMeshWidth b.side (base ^ depth))
    (hs : 0 ≤ clearance) (hsSmall : clearance < r / 4)
    (hCountSmall : ((2 * (4 * cap + cap) : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) < (r / 2) ^ 3)
    (hQuota : 1 < quota)
    (hPermitted : WarmTransportHeldRouteLowerBound b T k v r u cap cap (base ^ depth) lower)
    (hUpper : ∀ z : Active, ∀ᵐ a ∂ν[.inr z], ∀ i x, norm[z] i (a, x) ≤ upper / r ^ 3)
    (c : Bool → ∀ z : Index, Fibre z → ℝ)
    (hcEq : ∀ s (z : Active) a, c s (.inr z) a =
      deletionLabelWeight (term[z] (torusMeshCell b.side (first s)) (region (first s))) a)
    (hε : ε < 1) (z : Index) :
    let g (z : Index) := fun a ↦ ENNReal.ofReal (commonDeletionWeight e δ (c false z a) (c true z a))
    (∀ z, Measurable (g z)) →
    let _ : IsMarkovKernel R[z] := isMarkovKernel_warmTransportCrossedHeldSourceLabelledRoute
      hb x y quota v r u clearance cap cap α region hα z
    let _ (side : Bool) : IsMarkovKernel L[low,side,z] :=
      isMarkovKernel_warmTransportCrossedHeldSourceLabelledReadout x y
        v r u clearance cap cap hq hq₁ (sites := (univ : Set X)) MeasurableSet.univ low fallback side z
    let P := (((ν[z]).withDensity (g z)) ⊗ₘ R[z]).restrict A[z]
    ∀ [IsFiniteMeasure P],
      ((L[low,false,z] ∘ₘ P).toSignedMeasure - (L[low,true,z] ∘ₘ P).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) * P univ := by
  intro g hg hR hL P hP
  have hN : 0 < base ^ depth := pow_pos (by omega : 0 < base) _
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hN)
  have hgFinite (z : Index) : IsFiniteMeasure ((ν[z]).withDensity (g z)) := by
    let _ : IsFiniteMeasure ν[z] := isFiniteMeasure_warmTransportCrossedHeldSourceFibreMeasure
      (b := b) (T := T) (k := k) v r u clearance cap cap hq hq₁ univ z
    let _ : IsFiniteMeasure (ENNReal.ofReal e • ν[z]) := Measure.smul_finite ν[z] ENNReal.ofReal_ne_top
    apply isFiniteMeasure_of_le (ENNReal.ofReal e • ν[z])
    rw [← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall fun a ↦ ENNReal.ofReal_le_ofReal
      (commonDeletionWeight_mem_Icc hδ₀ hδ (c false z a) (c true z a)).2
  apply warmTransportCrossedHeldSourceLabelledReadout_weightedSupport_totalVariation_le
    hb x y quota v r u clearance cap cap α region hα hq hq₁ (sites := (univ : Set X)) MeasurableSet.univ
    low fallback g hgFinite _ _ z
  intro a
  have hHalf : (st[a]).halfTime.val = (wholePeriodCanonicalHalfTime T).val := rfl
  have hClock : (st[a]).armDuration.val = wholePeriodSegmentDuration T k / 2 := by
    rw [(st[a]).armDuration_val, hHalf]
    change (halfPieces k : ℝ) * (T.val⁻¹ / 2) = wholePeriodSegmentDuration T k / 2
    rw [wholePeriodSegmentDuration, mul_div_assoc]
  have hNear : clearance < (1 / 4 : ℝ) * torusMeshWidth b.side (base ^ depth) := by
    rw [← hWidth]
    linarith only [hsSmall]
  refine (rep a.1).warmTransportCrossedLabelledFineTVAtWeighted_of_geometry
    a.2.1 v r u clearance cap cap a.2.2 hb x y quota α region hα hq hq₁
    (sites := (univ : Set X)) MeasurableSet.univ low (div_pos hLower (by positivity))
    hWidth hs (by linarith only [hsSmall, hr]) hNear hCountSmall
    (hPermitted (st[a]) hClock hHalf fill[a] mark[a]) (fun _ ↦ subset_univ _) hQuota
    (g (.inr a)) (hg (.inr a)) hA[.inr a] ?_ ?_ hε (le_refl _)
  · exact (hUpper a).mono fun _ ha i x ↦
      (ha i x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact Filter.Eventually.of_forall fun s hs i hi ↦
      warmTransportCrossedCommonWeight_terminalLabelWeight_pos x y v r u clearance cap cap α region a s
        (hcEq false a s) (hcEq true a s) hs i hi

end
end BoseEinstein

