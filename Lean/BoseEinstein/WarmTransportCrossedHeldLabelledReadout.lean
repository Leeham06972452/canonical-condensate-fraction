import BoseEinstein.WarmTransportCrossedHeldLabelledSource
import BoseEinstein.WarmTransportCrossedLabelledReadout
import BoseEinstein.WarmTransportCanonicalRemainderTV

/-! The labelled crossed route reads into the common canonical remainder. -/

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
local notation "Pos[" z "]" => Fin (warmTransportCrossedHeldLabelCount (.inr z : Index)) → X

/-- The off-support local readout uses uniform compatible original names
at the first retained physical label, with the moving positions filled at zero. -/
def warmTransportCrossedHeldLocalFallback (z : Active) : Kernel (Held[z]) Y[z] :=
  ((rep z.1).warmTransportCrossedHeldEndpointReadout z.2.1 ord[z] res[z] hOrd[z] 0).comap
    (fun a : Held[z] ↦ (a, (fun _ ↦ 0 : Pos[z]))) (measurable_id.prodMk measurable_const)

instance isMarkovKernel_warmTransportCrossedHeldLocalFallback (z : Active) :
    IsMarkovKernel (warmTransportCrossedHeldLocalFallback z) := by
  unfold warmTransportCrossedHeldLocalFallback
  exact Kernel.IsMarkovKernel.comap _ (measurable_id.prodMk measurable_const)

variable (x y : ℕ → Child base)

local notation "Path" => WarmRouteOutput base depth x y
local notation "Draw[" z "]" => Path × (Child (base ^ depth) → Fin (warmTransportCrossedHeldLabelCount z))
local notation "Acc[" z "]" =>
  warmTransportCrossedHeldSourceLabelledAcceptance (b := b) (T := T) (k := k) (depth := depth) x y z
local notation "hAcc[" z "]" =>
  measurableSet_warmTransportCrossedHeldSourceLabelledAcceptance (b := b) (T := T) (k := k) (depth := depth) x y z

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set (Torus b.side)} (hSites : MeasurableSet sites) (low : ℝ)

local notation "κ[" z "]" => (rep (z).1).warmTransportCrossedHeldGibbsKernel (z).2.1 v r reg clearance cap visitors
  hq hq₁ hSites (z).2.2

/-- On a nonempty crossed stratum, dispatch to the original path-specific
physical readout and keep its original-name remainder law. -/
def warmTransportCrossedHeldLocalLabelledReadout (second : Bool) (z : Active) :
    Kernel (Held[z] × Draw[.inr z]) Y[z] :=
  (rep z.1).warmTransportCrossedLabelledReadout (base := base) (level := depth) (x := x) (y := y)
    z.2.1 ord[z] res[z] hOrd[z] hFrozen[z] v r reg clearance cap visitors fill[z]
    κ[z] (warmTransportCrossedHeldLocalFallback z) low second

local notation "localRead[" second "," z "]" =>
  warmTransportCrossedHeldLocalLabelledReadout (depth := depth) x y v r reg clearance cap visitors hq hq₁ hSites low second z

instance isMarkovKernel_warmTransportCrossedHeldLocalLabelledReadout (second : Bool) (z : Active) :
    IsMarkovKernel localRead[second,z] := by
  let _ : IsMarkovKernel κ[z] := (rep z.1).isMarkovKernel_warmTransportCrossedHeldGibbsKernel z.2.1
    v r reg clearance cap visitors hq hq₁ hSites z.2.2
  exact (rep z.1).isMarkovKernel_warmTransportCrossedLabelledReadout
    (base := base) (level := depth) (x := x) (y := y)
    z.2.1 ord[z] res[z] hOrd[z] hFrozen[z] v r reg clearance cap visitors fill[z]
    κ[z] (warmTransportCrossedHeldLocalFallback z) low second

variable (fallback : Measure (WholePeriodCanonicalRemainder b T k))

/-- Read each accepted physical draw into its original tagged remainder.
Rejected and inactive draws share the same fallback law at both ends. -/
def warmTransportCrossedHeldSourceLabelledReadout (second : Bool) : ∀ z : Index, Kernel (Fibre z × Draw[z]) Y
  | .inl _ => Kernel.const _ fallback
  | .inr z => Kernel.piecewise hAcc[.inr z] ((localRead[second,z]).map embed[z]) (Kernel.const _ fallback)

local notation "read[" second "," z "]" =>
  warmTransportCrossedHeldSourceLabelledReadout (depth := depth) x y v r reg clearance cap visitors hq hq₁ hSites low
    fallback second z

instance isMarkovKernel_warmTransportCrossedHeldSourceLabelledReadout [IsProbabilityMeasure fallback]
    (second : Bool) (z : Index) : IsMarkovKernel read[second,z] := by
  cases z with
  | inl z => exact inferInstanceAs (IsMarkovKernel (Kernel.const (Fibre (.inl z) × Draw[.inl z]) fallback))
  | inr z =>
    have hEmbed : Measurable embed[z] := (measurableEmbedding_deletionSigmaMk z.1).measurable
    let _ := Kernel.IsMarkovKernel.map (localRead[second,z]) hEmbed
    change IsMarkovKernel (Kernel.piecewise hAcc[.inr z] ((localRead[second,z]).map embed[z]) (Kernel.const _ fallback))
    infer_instance

/-- The joint labelled readout over the full dependent crossed source. -/
def warmTransportCrossedHeldLabelledReadout (second : Bool) :
    Kernel (Σ z : Index, Fibre z × Draw[z]) Y := deletionSigmaKernel fun z ↦ read[second,z]

instance isMarkovKernel_warmTransportCrossedHeldLabelledReadout [IsProbabilityMeasure fallback] (second : Bool) :
    IsMarkovKernel (warmTransportCrossedHeldLabelledReadout (depth := depth) x y v r reg clearance cap visitors
      hq hq₁ hSites low fallback second) := by
  unfold warmTransportCrossedHeldLabelledReadout
  infer_instance

theorem warmTransportCrossedHeldSourceLabelledReadout_apply_accepted (second : Bool) (z : Active)
    (a : Held[z] × Draw[.inr z]) (ha : a ∈ Acc[.inr z]) :
    read[second,.inr z] a = (localRead[second,z] a).map embed[z] := by
  have hEmbed : Measurable embed[z] := (measurableEmbedding_deletionSigmaMk z.1).measurable
  unfold warmTransportCrossedHeldSourceLabelledReadout
  rw [Kernel.piecewise_apply, ite_eq_left ha, Kernel.map_apply _ hEmbed]

theorem warmTransportCrossedHeldSourceLabelledReadout_apply_rejected (second : Bool) (z : Index)
    (a : Fibre z × Draw[z]) (ha : a.2.1 = WarmRouteOutput.rejected) : read[second,z] a = fallback := by
  cases z with
  | inl _ => rfl
  | inr z =>
    have h : a ∉ Acc[.inr z] := fun hm ↦ hm ha
    unfold warmTransportCrossedHeldSourceLabelledReadout
    rw [Kernel.piecewise_apply, ite_eq_right h, Kernel.const_apply]

/-- Restricting the original joint draw to acceptance keeps exactly the
tagged pushforward of the active stratum's local readout. -/
theorem warmTransportCrossedHeldSourceLabelledReadout_comp_restrict (second : Bool) (z : Active)
    (P : Measure (Held[z] × Draw[.inr z])) :
    read[second,.inr z] ∘ₘ P.restrict Acc[.inr z] =
      (localRead[second,z] ∘ₘ P.restrict Acc[.inr z]).map embed[z] := by
  have hEmbed : Measurable embed[z] := (measurableEmbedding_deletionSigmaMk z.1).measurable
  rw [Measure.map_comp _ _ hEmbed]
  ext U hU
  rw [Measure.bind_apply hU (Kernel.aemeasurable _), Measure.bind_apply hU (Kernel.aemeasurable _)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hAcc[.inr z]] with a ha
  rw [warmTransportCrossedHeldSourceLabelledReadout_apply_accepted x y v r reg clearance cap visitors
    hq hq₁ hSites low fallback second z a ha, Kernel.map_apply _ hEmbed]

/-- The positive conditional draw gives the identical endpoint readout in
the full canonical target after embedding the original record tag. -/
theorem warmTransportCrossedHeldSourceLabelledReadout_acceptedReadout_apply
    [IsProbabilityMeasure fallback] (second : Bool) (z : Active)
    (R : Kernel (Held[z]) (Draw[.inr z])) [IsMarkovKernel R] (a : Held[z])
    (ha : R a (Prod.mk a ⁻¹' Acc[.inr z]) ≠ 0) :
    warmTransportAcceptedReadout R Acc[.inr z] read[second,.inr z] a =
      (warmTransportAcceptedReadout R Acc[.inr z] localRead[second,z] a).map embed[z] := by
  have hEmbed : Measurable embed[z] := (measurableEmbedding_deletionSigmaMk z.1).measurable
  let _ : IsMarkovKernel read[second,.inr z] := isMarkovKernel_warmTransportCrossedHeldSourceLabelledReadout
    x y v r reg clearance cap visitors hq hq₁ hSites low fallback second (.inr z)
  let _ : IsMarkovKernel localRead[second,z] := isMarkovKernel_warmTransportCrossedHeldLocalLabelledReadout
    x y v r reg clearance cap visitors hq hq₁ hSites low second z
  have hAlong : ∀ᵐ d ∂warmTransportAcceptedDrawKernel R Acc[.inr z] a, (a, d) ∈ Acc[.inr z] := by
    rw [warmTransportAcceptedDrawKernel_apply R _ hAcc[.inr z], ite_eq_right ha]
    exact Measure.ae_smul_measure (ae_restrict_mem (measurable_prodMk_left hAcc[.inr z])) _
  ext U hU
  rw [Measure.map_apply hEmbed hU, warmTransportAcceptedReadout_apply R _ hAcc[.inr z] _ a hU,
    warmTransportAcceptedReadout_apply R _ hAcc[.inr z] _ a (hEmbed hU)]
  apply lintegral_congr_ae
  filter_upwards [hAlong] with d hd
  rw [warmTransportCrossedHeldSourceLabelledReadout_apply_accepted x y v r reg clearance cap visitors
    hq hq₁ hSites low fallback second z (a, d) hd, Measure.map_apply hEmbed hU]

end
end BoseEinstein
