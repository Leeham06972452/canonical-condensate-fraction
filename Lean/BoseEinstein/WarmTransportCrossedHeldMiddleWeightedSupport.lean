import BoseEinstein.WarmTransportCrossedHeldLabelledReadout
import BoseEinstein.WarmTransportCrossedLabelledFineGeometry

/-! The original crossed source satisfies the middle per-stratum route-TV bound. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 210000

variable {b : Box} {T : Temperature} {k base depth : ℕ}

local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k
local notation "Fibre" => WarmTransportCrossedHeldSourceFibre (b := b) (T := T) (k := k)
local notation "Active" => WarmTransportCrossedHeldActiveIndex b T k
local notation "Y" => WholePeriodCanonicalRemainder b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k

variable (hb : 4 ≤ base) (x y : ℕ → Child base) (quota : ℕ)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (α : ℝ)
  (region : Child (base ^ depth) → Set (Torus b.side)) (hα : 0 ≤ α)
  {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set (Torus b.side)} (hSites : MeasurableSet sites)
  (low : ℝ) (fallback : Measure (WholePeriodCanonicalRemainder b T k)) [IsProbabilityMeasure fallback]

local notation "Draw[" z "]" =>
  WarmRouteOutput base depth x y × (Child (base ^ depth) → Fin (warmTransportCrossedHeldLabelCount z))
local notation "R[" z "]" => warmTransportCrossedHeldSourceLabelledRoute (depth := depth) hb x y quota
  v r reg clearance cap visitors α region hα z
local notation "A[" z "]" => warmTransportCrossedHeldSourceLabelledAcceptance (b := b) (T := T) (k := k)
  (depth := depth) x y z
local notation "hA[" z "]" => measurableSet_warmTransportCrossedHeldSourceLabelledAcceptance (b := b) (T := T) (k := k)
  (depth := depth) x y z
local notation "ν[" z "]" => warmTransportCrossedHeldSourceFibreMeasure v r reg clearance cap visitors q sites z
local notation "L[" second "," z "]" => warmTransportCrossedHeldSourceLabelledReadout (depth := depth)
  x y v r reg clearance cap visitors hq hq₁ hSites low fallback second z
local notation "S[" second "," z "]" => warmTransportCrossedHeldLocalLabelledReadout (depth := depth)
  x y v r reg clearance cap visitors hq hq₁ hSites low second z

/-- Each active crossed source stratum has the accepted route variation
bound with the original weighted mass. The inactive stratum has zero
variation because the two endpoint readouts agree there. -/
theorem warmTransportCrossedHeldSourceLabelledReadout_weightedSupport_totalVariation_le
    (g : ∀ z : Index, Fibre z → ℝ≥0∞)
    (hgFinite : ∀ z, IsFiniteMeasure ((ν[z]).withDensity (g z))) (ε : ℝ≥0∞)
    (hLocal : ∀ z : Active, (rep z.1).warmTransportCrossedLabelledFineTVAtWeighted z.2.1 v r reg clearance cap visitors z.2.2
      hb x y quota α region hα hq hq₁ hSites low ε A[.inr z] (g (.inr z)))
    (z : Index) :
    let _ : IsFiniteMeasure ((ν[z]).withDensity (g z)) := hgFinite z
    let _ : IsMarkovKernel R[z] := isMarkovKernel_warmTransportCrossedHeldSourceLabelledRoute
      hb x y quota v r reg clearance cap visitors α region hα z
    let P := (((ν[z]).withDensity (g z)) ⊗ₘ R[z]).restrict A[z]
    let _ : IsFiniteMeasure P := inferInstanceAs
      (IsFiniteMeasure ((((ν[z]).withDensity (g z)) ⊗ₘ R[z]).restrict A[z]))
    let _ (second : Bool) : IsMarkovKernel L[second,z] :=
      isMarkovKernel_warmTransportCrossedHeldSourceLabelledReadout
        x y v r reg clearance cap visitors hq hq₁ hSites low fallback second z
    ((L[false,z] ∘ₘ P).toSignedMeasure - (L[true,z] ∘ₘ P).toSignedMeasure).totalVariation univ ≤ ε * P univ := by
  cases z with
  | inl z =>
    intro hFinite hR P hP hL
    have hRead : L[false,.inl z] = L[true,.inl z] := rfl
    have hSigned : (L[false,.inl z] ∘ₘ P).toSignedMeasure = (L[true,.inl z] ∘ₘ P).toSignedMeasure := by
      ext U hU
      simp only [Measure.toSignedMeasure_apply_measurable hU]
      exact congrArg (fun K : Kernel (Fibre (.inl z) × Draw[.inl z]) Y ↦ (K ∘ₘ P).real U) hRead
    rw [hSigned, sub_self, SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_zero]
    exact bot_le
  | inr z =>
    intro hFinite hR P hP hL
    let Q : Measure (Fibre (.inr z) × Draw[.inr z]) := ((ν[.inr z]).withDensity (g (.inr z))) ⊗ₘ R[.inr z]
    let P' := Q.restrict A[.inr z]
    let _ : IsFiniteMeasure P' := inferInstanceAs (IsFiniteMeasure P)
    let p := rep z.1
    let cross := z.2.1
    let j := z.2.2
    let ac := p.warmTransportCrossedOrbitRepresentative cross
    let st := p.crossedStitch ac.1 ac.2
    let all := p.warmTransportCrossedHeldOrder j
    let reserved := p.warmTransportCrossedReservedAnchor
    let hj := p.warmTransportCrossedHeldOrder_noReserve j
    let hFrozen := (p.warmTransportCrossedRouteSupport ac.1 ac.2 all).1
    let fill := p.stitch.canonicalFreezeFill p.tag.root
    let κ := p.warmTransportCrossedHeldGibbsKernel cross v r reg clearance cap visitors hq hq₁ hSites j
    let _ : IsMarkovKernel κ := p.isMarkovKernel_warmTransportCrossedHeldGibbsKernel
      cross v r reg clearance cap visitors hq hq₁ hSites j
    have hFine := p.warmTransportCrossedLabelledAccepted_totalVariation_of_fine
      cross all reserved hj hFrozen v r reg clearance cap visitors fill hb x y quota α region hα
      ((ν[.inr z]).withDensity (g (.inr z))) κ (warmTransportCrossedHeldLocalFallback z)
      low ε hA[.inr z] (hLocal z)
    have hBelow :
        ((S[false,z] ∘ₘ P').toSignedMeasure - (S[true,z] ∘ₘ P').toSignedMeasure).totalVariation univ ≤
          ε * P' univ := hFine
    have hMap (second : Bool) :
        (L[second,.inr z] ∘ₘ P).toSignedMeasure =
          ((S[second,z] ∘ₘ P').map (Sigma.mk z.1 : WholePeriodCanonicalRemainderFibre b T k z.1 → Y)).toSignedMeasure := by
      ext U hU
      simp only [Measure.toSignedMeasure_apply_measurable hU]
      exact congrArg (fun M : Measure Y ↦ M.real U)
        (warmTransportCrossedHeldSourceLabelledReadout_comp_restrict x y v r reg clearance cap visitors
          hq hq₁ hSites low fallback second z Q)
    rw [hMap false, hMap true]
    exact (warmTransportCanonicalRemainderMap_totalVariation_le z.1
      (S[false,z] ∘ₘ P') (S[true,z] ∘ₘ P')).trans hBelow

end
end BoseEinstein


