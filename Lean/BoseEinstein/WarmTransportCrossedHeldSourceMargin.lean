import BoseEinstein.WarmTransportCrossedHeldLabelledReadout
import BoseEinstein.WarmTransportCrossedHeldHitKernel
import BoseEinstein.WarmTransportCrossedHeldGibbsVersion
import BoseEinstein.WarmTransportCrossedLabelledEndpointMargin

/-! The actual endpoint margin in the original tagged canonical remainder. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k base depth : ℕ}

local notation "X" => Torus b.side
local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k
local notation "Fibre" => WarmTransportCrossedHeldSourceFibre (b := b) (T := T) (k := k)
local notation "Active" => WarmTransportCrossedHeldActiveIndex b T k
local notation "Y" => WholePeriodCanonicalRemainder b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "Y[" z "]" => WholePeriodCanonicalRemainderFibre b T k (z).1
local notation "embed[" z "]" => (Sigma.mk (z).1 : Y[z] → Y)
local notation "B[" z "]" => (rep (z).1).warmTransportCrossedOrbitRepresentative (z).2.1
local notation "st[" z "]" => (rep (z).1).crossedStitch (B[z]).1 (B[z]).2
local notation "res[" z "]" => (rep (z).1).warmTransportCrossedReservedAnchor
local notation "ord[" z "]" => (rep (z).1).warmTransportCrossedHeldOrder (z).2.2
local notation "hOrd[" z "]" => (rep (z).1).warmTransportCrossedHeldOrder_noReserve (z).2.2
local notation "hFrozen[" z "]" => ((rep (z).1).warmTransportCrossedRouteSupport (B[z]).1 (B[z]).2 ord[z]).1
local notation "fill[" z "]" => (rep (z).1).stitch.canonicalFreezeFill (rep (z).1).tag.root
local notation "Held[" z "]" => Fibre (.inr z)

local notation "tag[" z "]" => (rep (z).1).warmTransportCrossedAuxiliaryTag (B[z]).1 (B[z]).2 res[z]
local notation "mark[" z "]" => (ord[z]).trans ((rep (z).1).warmTransportCrossedFreeMark (B[z]).1 (B[z]).2)
local notation "root[" z "]" => (rep (z).1).warmTransportCrossedAuxiliaryTag_notMem (B[z]).1 (B[z]).2
  ord[z] res[z] hOrd[z]

variable (x y : ℕ → Child base)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set (Torus b.side)} (hSites : MeasurableSet sites)

local notation "κ[" z "]" => (rep (z).1).warmTransportCrossedHeldGibbsKernel (z).2.1 v r reg clearance cap visitors
  hq hq₁ hSites (z).2.2
local notation "A[" z "]" => warmTransportCrossedHeldSourceLabelledAcceptance
  (b := b) (T := T) (k := k) (depth := depth) x y (z : Index)
local notation "hA[" z "]" => measurableSet_warmTransportCrossedHeldSourceLabelledAcceptance
  (b := b) (T := T) (k := k) (depth := depth) x y (z : Index)
local notation "Draw[" z "]" => WarmRouteOutput base depth x y × (Child (base ^ depth) → Fin (warmTransportCrossedHeldLabelCount z))
local notation "labels[" z "]" => (st[z]).warmTransportOrderedHomeLabels tag[z] mark[z] root[z] hFrozen[z]

include v r reg clearance cap visitors q hq hq₁ sites hSites in
/-- Comparing the local signed weighted kernels also compares the exact
finite full-source kernels. The tagged map is the same on both laws. -/
theorem warmTransportCrossedHeldSourceLabelledMargin_of_signed
    (low : ℝ) (fallback : Measure Y) [IsProbabilityMeasure fallback] (second : Bool) (z : Active)
    (R : Kernel (Held[z]) (Draw[.inr z])) [IsMarkovKernel R] (a : Held[z])
    {home U : Set X} (hHome : MeasurableSet home) (hU : MeasurableSet U)
    {d : ℝ} (hd : 0 < d) (c : Held[z] → ℝ) (hc : Measurable c) (_hc₀ : 0 ≤ c a)
    {bound : ℝ} (hcBound : ∀ a, c a ≤ bound) (_ha : R a (Prod.mk a ⁻¹' A[.inr z]) ≠ 0)
    (ε : ℝ≥0∞) :
    let L₀ : Kernel (Held[z] × Draw[.inr z]) Y[z] := warmTransportCrossedHeldLocalLabelledReadout
      (b := b) (T := T) (k := k) (base := base) (depth := depth) x y v r reg clearance cap visitors
      (q := q) hq hq₁ (sites := sites) hSites low second z
    let _ : IsMarkovKernel L₀ := isMarkovKernel_warmTransportCrossedHeldLocalLabelledReadout
      (b := b) (T := T) (k := k) (depth := depth) x y v r reg clearance cap visitors hq hq₁ hSites low second z
    let C₀ := warmTransportAcceptedReadout R A[.inr z] L₀
    let _ : IsMarkovKernel C₀ := isMarkovKernel_warmTransportAcceptedReadout R A[.inr z] hA[.inr z] L₀
    let _ : IsMarkovKernel κ[z] := (rep z.1).isMarkovKernel_warmTransportCrossedHeldGibbsKernel z.2.1
      v r reg clearance cap visitors hq hq₁ hSites z.2.2
    let P₀ := (rep z.1).warmTransportCrossedHeldEndpointSampler z.2.1 ord[z] res[z] hOrd[z]
      κ[z] home U hHome hU d
    let _ : IsMarkovKernel P₀ := (rep z.1).isMarkovKernel_warmTransportCrossedHeldEndpointSampler
      z.2.1 ord[z] res[z] hOrd[z] κ[z] home U hHome hU hd.le
    let hit := (∑ i ∈ labels[z] home a, (κ[z] a).real {u | u i ∈ U}) / d
    (hit • (P₀ a).toSignedMeasure - c a • (C₀ a).toSignedMeasure).totalVariation univ ≤ ε →
    let H := @warmTransportCrossedHeldSourceHitKernel b T k
      v r reg clearance cap visitors q hq hq₁ home sites U hHome hSites hU d (.inr z)
    let _ : IsFiniteKernel H := isFiniteKernel_warmTransportCrossedHeldSourceHitKernel
      v r reg clearance cap visitors hq hq₁ hHome hSites hU hd (.inr z)
    let L : Kernel (Held[z] × Draw[.inr z]) Y := warmTransportCrossedHeldSourceLabelledReadout
      (b := b) (T := T) (k := k) (base := base) (depth := depth) x y v r reg clearance cap visitors
      (q := q) hq hq₁ (sites := sites) hSites low fallback second (.inr z)
    let _ : IsMarkovKernel L := isMarkovKernel_warmTransportCrossedHeldSourceLabelledReadout
      (b := b) (T := T) (k := k) (depth := depth) x y v r reg clearance cap visitors hq hq₁ hSites low fallback second (.inr z)
    let C := warmTransportAcceptedReadout R A[.inr z] L
    let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout R A[.inr z] hA[.inr z] L
    let _ : IsFiniteKernel (warmTransportIntensityKernel C hc) := isFiniteKernel_warmTransportIntensityKernel
      C hc hcBound
    ((H a).toSignedMeasure - (warmTransportIntensityKernel C hc a).toSignedMeasure).totalVariation univ ≤ ε := by
  intro L₀ hL₀ C₀ hC₀ hκ P₀ hP₀ hit hLocal H hH L hL C hC hFinite
  let H₀ := (rep z.1).warmTransportCrossedHeldHitKernel z.2.1 z.2.2 v r reg clearance cap visitors
    hq hq₁ hHome hSites hU d
  let _ : IsFiniteKernel H₀ := (rep z.1).isFiniteKernel_warmTransportCrossedHeldHitKernel z.2.1 z.2.2
    v r reg clearance cap visitors hq hq₁ hHome hSites hU hd
  let Q₀ := warmTransportIntensityKernel C₀ hc
  let _ : IsFiniteKernel Q₀ := isFiniteKernel_warmTransportIntensityKernel C₀ hc hcBound
  have hEmbed : Measurable embed[z] := (measurableEmbedding_deletionSigmaMk z.1).measurable
  have hMapH : H a = (H₀ a).map embed[z] := Kernel.map_apply H₀ hEmbed a
  have hMapC : C a = (C₀ a).map embed[z] :=
    warmTransportCrossedHeldSourceLabelledReadout_acceptedReadout_apply (b := b) (T := T) (k := k)
      x y v r reg clearance cap visitors
      hq hq₁ hSites low fallback second z R a _ha
  have hMapQ : warmTransportIntensityKernel C hc a = (Q₀ a).map embed[z] := calc
    _ = ENNReal.ofReal (c a) • (C₀ a).map embed[z] :=
      congrArg (ENNReal.ofReal (c a) • ·) hMapC
    _ = _ := (Measure.map_smul _ hEmbed.aemeasurable).symm
  have hCount := (rep z.1).warmTransportCrossedHeldHitCount_eq z.2.1 z.2.2
    v r reg clearance cap visitors hq hq₁ hSites (home := home) (U := U) a
  have hH₀ : H₀ a = ENNReal.ofReal hit • P₀ a :=
    ((rep z.1).warmTransportCrossedHeldHitKernel_apply z.2.1 z.2.2
      v r reg clearance cap visitors hq hq₁ hHome hSites hU d a).trans
      (congrArg (fun n : ℝ ↦ ENNReal.ofReal (n / d) • P₀ a) hCount)
  have hHit : 0 ≤ hit := div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hd.le
  have hHS := WholePeriodCanonicalRawBranch.warmTransportNamedIntensity_toSignedMeasure (H₀ a) (P₀ a) hHit hH₀
  have hQS := WholePeriodCanonicalRawBranch.warmTransportNamedIntensity_toSignedMeasure (Q₀ a) (C₀ a) _hc₀ rfl
  have hNative : ((H₀ a).toSignedMeasure - (Q₀ a).toSignedMeasure).totalVariation univ ≤ ε := by
    rw [hHS, hQS]
    exact hLocal
  rw [Measure.toSignedMeasure_congr hMapH, Measure.toSignedMeasure_congr hMapQ]
  exact (warmTransportCanonicalRemainderMap_totalVariation_le z.1 (H₀ a) (Q₀ a)).trans hNative

end
end BoseEinstein
