import BoseEinstein.WarmTransportHeldUnaryReroot
import BoseEinstein.WarmTransportHeldUnaryComparison
import BoseEinstein.WarmTransportPhysicalSiteUnaryEnvelope

/-! The actual held stratum supplies fitted positive rerooted records. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private warmTransportHeldEvent_selection from BoseEinstein.WarmTransportHeldUnaryComparison

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "Pos" => Fin (m + 1) → X
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "heldPrior" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hFrozen
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hFrozen
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "event" => s.warmTransportClosedRetainedHeldEvent t mark hRoot r
local notation "heldMarginal[" q "," sites "]" => (deletionExteriorMeasure heldPrior ρ (w q)).restrict (event sites)
local notation "route" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "label" => deletionOrderedRouteLabels mark
local notation "prior" => s.liftedExteriorMeasure ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val)

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
private theorem warmTransportReroot_anchor_eq (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (p : C) (i : Fin (m + 1)) (d : Fin 2) :
    let t' := s.warmTransportHeldFreeRoot t mark hFrozen hSelected i
    let z := (s.splitRootFreezeRecord F (mark i) p).1
    s.rootRecordAnchor t' d z = s.observedFreezeAnchor F p.1.1 ⟨(mark i, d), t'.root_unfrozen⟩ := by
  intro t' z
  let e := s.splitRootFreezeRecord F (mark i)
  have he : ((s.splitRootExposed (mark i)).symm ((e p).2, z.1.1)) = p.1.1 :=
    congrArg (fun a : C ↦ a.1.1) (e.symm_apply_apply p)
  unfold rootRecordAnchor observedFreezeAnchor
  rw [← he, s.freezePins_insertRootExposed, s.freezePins_insertRootExposed]

/-- The physical reference fits all frozen pins after reopening any moving
label. Positive sections therefore contain a fitting representative, even
though the comparison is formulated entirely on held data. -/
theorem ae_warmTransportHeld_exists_fitted_positive_reroot
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G) (q : ℝ) (sites : Set X) :
    ∀ᵐ a ∂heldMarginal[q, sites], ∃ u : Pos,
      w q (a, u) ≠ 0 ∧ ∀ i : Fin (m + 1),
        let t' := s.warmTransportHeldFreeRoot t mark hFrozen hSelected i
        let z := (s.splitRootFreezeRecord F (mark i) ((route).symm (a, u))).1
        s.OpenRootFrozenPiecePinsFit t' 0 0 r reg clearance cap visitors fill z := by
  have hFit : ∀ᵐ p : C ∂prior, ∀ i : Fin (m + 1),
      let t' := s.warmTransportHeldFreeRoot t mark hFrozen hSelected i
      let z := (s.splitRootFreezeRecord F (mark i) p).1
      s.OpenRootFrozenPiecePinsFit t' 0 0 r reg clearance cap visitors fill z := by
    rw [ae_all_iff]
    intro i
    let t' := s.warmTransportHeldFreeRoot t mark hFrozen hSelected i
    let ν' := s.rootRemovedFreezeRecordMeasure F (mark i)
    have hPrior := s.rootRemovedFreezeRecordMeasure_frozenPiecePins_fit_ae t' 0 0 r reg clearance cap visitors fill
    have hProd := (Measure.quasiMeasurePreserving_fst (μ := ν') (ν := (volume : Measure X))).ae hPrior
    exact (s.measurePreserving_splitRootFreezeRecord F (mark i) t'.root_unfrozen).quasiMeasurePreserving.ae hProd
  have hRoute := (s.measurePreserving_warmTransportOrderedClosedRoute t mark hRoot hFrozen).symm route
  have hFit' := Measure.ae_ae_of_ae_prod (hRoute.quasiMeasurePreserving.ae hFit)
  let ν₀ := deletionExteriorMeasure heldPrior ρ (w q)
  have hAC : ν₀ ≪ heldPrior := withDensity_absolutelyContinuous _ _
  have hW := s.measurable_warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill q
  have hW₀ := s.warmTransportOrderedClosedRouteWeight_nonneg t mark hRoot v r reg clearance cap visitors fill q
  have hPos : ∀ᵐ a ∂heldMarginal[q, sites], 0 < ∫ u, w q (a, u) ∂ρ :=
    ae_restrict_of_ae (deletionExteriorMeasure_ae_partition_pos heldPrior ρ hW hW₀)
  filter_upwards [ae_restrict_of_ae (hAC.ae_le hFit'), hPos] with a ha hPos
  by_contra h
  apply hPos.ne'
  have hZero : (fun u ↦ w q (a, u)) =ᵐ[ρ] 0 := by
    filter_upwards [ha] with u hu
    exact not_ne_iff.mp (fun hNZ ↦ h ⟨u, hNZ, hu⟩)
  simpa using integral_congr_ae hZero

/-- The same fitted representative has a positive diagonal weight and
retained anchor geometry at every home label after reopening that label. -/
theorem ae_warmTransportHeld_exists_fitted_home_reroots
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (q : ℝ) (home sites : Set X) (hSites : MeasurableSet sites) :
    ∀ᵐ a ∂heldMarginal[q, sites], ∃ u : Pos,
      ∀ i ∈ labels home a,
        let t' := s.warmTransportHeldFreeRoot t mark hFrozen hSelected i
        let z := s.splitRootFreezeRecord F (mark i) ((route).symm (a, u))
        s.rootRecordAnchor t' 0 z.1 ∈ home ∧
        torusDistance b.side (s.rootRecordAnchor t' 0 z.1) (s.rootRecordAnchor t' 1 z.1) ≤ r ∧
        s.OpenRootFrozenPiecePinsFit t' 0 0 r reg clearance cap visitors fill z.1 ∧
        (s.openRootPositiveBranchWeight t' v z.2 z.2 r reg clearance cap visitors fill q t'.selection z.1).toReal ≠ 0 := by
  have hFit := s.ae_warmTransportHeld_exists_fitted_positive_reroot t mark hRoot hFrozen v r reg clearance cap visitors
    fill hSelected q sites
  have hEvent := s.measurableSet_warmTransportClosedRetainedHeldEvent t mark hRoot r sites hSites
  filter_upwards [hFit, ae_restrict_mem hEvent] with a ha hA
  obtain ⟨u, hW, hu⟩ := ha
  let p := (route).symm (a, u)
  have hRet : s.warmTransportRetainedMovingSet t r sites p.1.1 = G := by
    have h := s.preimage_warmTransportClosedRetainedHeldEvent t mark hRoot r sites
    exact show p ∈ {z : C | s.warmTransportRetainedMovingSet t r sites z.1.1 = G} from by
      rw [h]
      change ((route) p).1 ∈ event sites
      rwa [(route).apply_symm_apply]
  have hClosed : (s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q t.selection p).toReal ≠ 0 := by
    have he := s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill t p q
    rw [← he]
    have hSplit := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a u
    change (s.splitRootFreezeRecord F t.root p) = _ at hSplit
    rw [hSplit]
    exact hW
  refine ⟨u, ?_⟩
  intro i hi t' z
  let arm (d : Fin 2) : RemainingArm F := ⟨(mark i, d), t'.root_unfrozen⟩
  have hAnchor (d : Fin 2) : s.rootRecordAnchor t' d z.1 = s.observedFreezeAnchor F p.1.1 (arm d) :=
    warmTransportReroot_anchor_eq s t mark hFrozen hSelected p i d
  have hHome : s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen a i ∈ home := (Finset.mem_filter.mp hi).2
  have hi' : mark i ∈ s.warmTransportRetainedMovingSet t r sites p.1.1 := hRet.symm ▸ (label i).property
  obtain ⟨_, _, _, _, hClose⟩ := (Finset.mem_filter.mp hi').2
  refine ⟨?_, ?_, hu i, ?_⟩
  · rwa [hAnchor 0, ← s.warmTransportOrderedIncomingAnchor_eq_physical t mark hRoot hFrozen a u i]
  · rw [hAnchor 0, hAnchor 1]
    exact hClose
  · rw [s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill t' p q]
    exact hClosed

end
end BoseEinstein.OpenArmWholePeriodStitch
