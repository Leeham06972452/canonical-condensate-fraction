import BoseEinstein.WarmTransportRoundedHeldMargin
import BoseEinstein.WarmTransportHeldRouteLowerScales

/-! Physical overlap inputs for the rounded warm held-margin estimate. -/

namespace BoseEinstein

open Filter GoodSiteRouting MarkedSegment MeasureTheory Set OpenArmFreezeContext
open scoped Classical ENNReal

open private warmTransportHeldEvent_selection from BoseEinstein.WarmTransportHeldUnaryComparison

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1700000

/-- Almost every retained held fibre has the exact Gibbs reference and
its positive partition, a global unary envelope, a half-cell common
target for every ordered neighboring pair, and the local home count cap. -/
def WarmTransportHeldMarginOverlapAt (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
    (r u : ℝ) (cap N : ℕ) (upper lower : ℝ) : Prop :=
  ∀ (hN : 0 < N) (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
    [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm],
    s.armDuration.val = wholePeriodSegmentDuration T k / 2 → s.halfTime.val = (wholePeriodCanonicalHalfTime T).val →
    ∀ (fill : s.FreezeArm) (q : ℝ) {sites : Set (Torus b.side)}, MeasurableSet sites →
    ∀ {m : ℕ} (all : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport all)
      (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen),
      let X := Torus b.side
      let clearance := u ^ (1 / 16 : ℝ)
      let ρ := Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
      let ν := s.warmTransportOrderedHeldMeasure t all hRoot
      let w := s.warmTransportOrderedClosedRouteWeight t all hRoot v r u clearance cap cap fill q
      let μ := (deletionExteriorMeasure ν ρ w).restrict (s.warmTransportClosedRetainedHeldEvent t all hRoot r sites)
      let raw := s.warmTransportOrderedClosedRouteUnary t all hRoot v r u clearance cap cap fill hFrozen
      let norm := s.warmTransportOrderedNormalizedUnary t v r u clearance cap cap fill all hRoot hFrozen
      let anchor := s.warmTransportOrderedIncomingAnchor t all hRoot hFrozen
      let labels := s.warmTransportOrderedHomeLabels t all hRoot hFrozen
      let allowed := s.warmTransportCommonEdgeAllowed t all hRoot hFrozen v r u clearance cap cap fill
      let bad := fun x y ↦ torusDistance b.side x y ≤ clearance
      ∀ᵐ a ∂μ,
        deletionExteriorConditional ρ w a = ρ.withDensity (fun p ↦ ENNReal.ofReal
          (deletionNormalizedDensity ρ (deletionCompleteGibbsWeight bad (raw a)) p)) ∧
        (0 < ∫ p, deletionCompleteGibbsWeight bad (raw a) p ∂ρ) ∧
        (∀ i z, norm i (a, z) ≤ upper / r ^ 3) ∧
        (∀ i j, let home i := torusRouteHome b.side hN (anchor a i)
          (periodicGrid N).Adj (home i) (home j) →
          r ^ 3 / 2 ≤ (volume : Measure X).real (allowed (home i) i j (lower / r ^ 3) a)) ∧
        ∀ j : Child N, (labels (torusMeshCell b.side j) a).card ≤ cap

/-- The physical upper and lower envelopes supply all held overlap inputs
at once on the same retained stratum. -/
theorem warmTransportHeldMarginOverlapAt_of_envelopes
    {b : Box} {T : Temperature} {k : ℕ} {v : Interaction} {r u : ℝ} {cap N : ℕ} {upper lower ε : ℝ}
    (hWidth : r = torusMeshWidth b.side N) (hu : 0 ≤ u)
    (hUpper : WarmTransportHeldSiteEnvelopeBound b T k v r u cap cap N upper ε)
    (hLower : WarmTransportHeldRouteLowerBound b T k v r u cap cap N lower)
    (hSmall : ((2 * (4 * cap + cap) : ℕ) : ℝ) * (4 * Real.pi * (u ^ (1 / 16 : ℝ)) ^ 3) ≤ r ^ 3 / 2) :
    WarmTransportHeldMarginOverlapAt b T k v r u cap N upper lower := by
  intro hN s t hExp hExt hArm hClock hHalf fill q sites hSites m all hRoot hFrozen
    X clearance ρ ν w μ raw norm anchor labels allowed bad
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hN)
  let S := s.warmTransportClosedRetainedHeldEvent t all hRoot r sites
  by_cases hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true →
      j.val.1 ∉ deletionOrderedRouteSupport all
  · have hVolume := s.ae_warmTransportCommonHeldOverlapInputs t all hRoot hFrozen v r u clearance cap cap fill
      hSelected q hSites hN hWidth (Real.rpow_nonneg hu _) hUpper.2.1 (hLower s hClock hHalf fill all)
      hSmall (deletionExteriorConditional ρ w) (Filter.EventuallyEq.rfl)
      (fun j ↦ hUpper.2.2 s t hClock hHalf fill q j hSites all hRoot hFrozen)
    have hCap : ∀ᵐ a ∂μ, ∀ j : Child N, (labels (torusMeshCell b.side j) a).card ≤ cap := by
      rw [ae_all_iff]
      intro j
      apply s.ae_card_warmTransportHeldHomeLabels_le t all hRoot hFrozen v r u clearance cap cap fill
        q (torusMeshCell b.side j) sites
      intro x hx y hy
      have h := torusDistance_le_of_mem_torusMeshCell b.side hN j hx hy
      linarith only [hWidth, h, hr]
    filter_upwards [hVolume, hCap] with a hA hC
    exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hC⟩
  · have hEmpty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun a ha ↦ hSelected (warmTransportHeldEvent_selection s t all hRoot r sites ha)
    change ∀ᵐ a ∂(deletionExteriorMeasure ν ρ w).restrict S, _
    simp [hEmpty]

end
end BoseEinstein
