import BoseEinstein.WarmTransportOrderedHomeLabels
import BoseEinstein.OpenArmWholePeriodOpenUnaryQuality
import BoseEinstein.DeletionTransportTorusGraph

/-! Chord support and physical local anchor counts for the held unaries. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private warmTransportOrderedIndex from BoseEinstein.WarmTransportOrderedClosedRoute
open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootPhysicalFreezeEnds_nonroot_read from BoseEinstein.OpenArmWholePeriodCanonicalFibreClearance
open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1300000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "G" => deletionOrderedRouteSupport mark
local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "split" => s.warmTransportSplitFreezeRecord t G hRoot
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hFrozen
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen
local notation "tested" => fun x ↦ s.openRootTestedArmKernel t.root v x x r reg clearance cap visitors F fill
local notation "label" => deletionOrderedRouteLabels mark
local notation "armAt" => fun i : Fin (m + 1) ↦
  (⟨(mark i, (0 : Fin 2)), fun h ↦ Finset.disjoint_left.mp hFrozen (label i).property h⟩ : RemainingArm F)
local notation "base" => fun a : Held ↦ (split).symm (a.1, fun _ ↦ 0)
local notation "edit" => fun (a : Held) (x : X) ↦ s.warmTransportEditRemainder t G (fun _ ↦ x) (base a)

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
private theorem warmTransportHeldUnary_tested_ne_zero (a : Held) (i : Fin (m + 1)) (x : X)
    (hx : raw a i x ≠ 0) : tested a.2 (armAt i) (edit a x) univ ≠ 0 := by
  intro hTest
  apply hx
  unfold warmTransportOrderedClosedRouteUnary warmTransportMovingGibbsUnary
  rw [show (s.warmTransportMovingExposedEquiv t G hRoot).symm (warmTransportOrderedIndex s t mark hRoot i) =
    label i from (s.warmTransportMovingExposedEquiv t G hRoot).symm_apply_apply (label i)]
  unfold warmTransportMovingUnary
  split_ifs
  · have hProduct : (∏ d : Fin 2, tested a.2 (⟨((label i).val, d),
        fun h ↦ Finset.disjoint_left.mp hFrozen (label i).property h⟩ : RemainingArm F) (edit a x) univ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) hTest
    dsimp only
    rw [hProduct, mul_zero, ENNReal.toReal_zero]
  · exact ENNReal.toReal_zero

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
private theorem warmTransportHeldUnary_anchor_edit (a : Held) (x : X) (i : Fin (m + 1)) :
    s.observedFreezeAnchor F (attachFreezeRecord s t.root a.2 F (edit a x)).1.1 (armAt i) = anchor a i := by
  change s.observedFreezeAnchor F ((s.splitRootExposed t.root).symm (a.2, (edit a x).1.1)) (armAt i) = _
  rw [s.insertRootExposed_warmTransportEditRemainder t G _ hRoot]
  simp only [warmTransportOrderedIncomingAnchor, observedFreezeAnchor, s.freezePins_anchor_warmSeamEditExposed]

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
/-- A nonzero ordered held unary is supported within the tested incoming chord. -/
theorem torusDistance_le_of_warmTransportOrderedClosedRouteUnary_ne_zero
    (a : Held) (i : Fin (m + 1)) (x : X) (hx : raw a i x ≠ 0) :
    torusDistance b.side (anchor a i) x ≤ 6 * r := by
  have h := s.openRootAcceptedPins_dist_le_of_tested_ne_zero t v a.2 a.2 r reg clearance cap visitors fill
    (edit a x) (armAt i) (warmTransportHeldUnary_tested_ne_zero s t mark hRoot hFrozen v r reg clearance cap visitors fill a i x hx)
  have hi : mark i ≠ t.root := fun he ↦ hRoot (he ▸ (label i).property)
  simp only [s.openRootAcceptedPins_anchor, s.openRootAcceptedPins_mark,
    warmTransportHeldUnary_anchor_edit s t mark hRoot hFrozen] at h
  change torusDistance b.side (anchor a i) (s.openRootPhysicalFreezeEnds t.root a.2 a.2
    (edit a x).1 (mark i) 0) ≤ 6 * r at h
  have hMark : s.openRootPhysicalFreezeEnds t.root a.2 a.2 (edit a x).1 (mark i) 0 = x := by
    let j : s.RootRemovedExposed t.root := ⟨s.rootExposedVertex (mark i),
      fun he ↦ hi (rootExposedVertex_injective s he)⟩
    rw [openRootPhysicalFreezeEnds_nonroot_read s t a.2 a.2 (edit a x) (mark i) hi 0,
      ← s.insertRootExposed_other t.root a.2 (edit a x).1.1 j,
      s.insertRootExposed_warmTransportEditRemainder t G _ hRoot]
    exact s.warmSeamEditExposed_at_mark G (fun _ ↦ x) _ (label i)
  rwa [hMark] at h

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
/-- A label with positive unary mass inherits the original tested anchor cap. -/
theorem card_warmTransportHeldAnchorNeighbors_le (a : Held) (i : Fin (m + 1)) (x : X)
    (hx : raw a i x ≠ 0) :
    (deletionTorusAnchorNeighbors b.side (anchor a) (50 * r) i).card ≤ cap := by
  let record := attachFreezeRecord s t.root a.2 F (edit a x)
  let name (j : Fin (m + 1)) := s.freezeArmIndex (mark j, 0)
  obtain ⟨p, hp, _, hAnchor⟩ := s.exists_openRootAllowed_fitted t v a.2 a.2 r reg clearance cap visitors fill
    (edit a x) (armAt i) (warmTransportHeldUnary_tested_ne_zero s t mark hRoot hFrozen v r reg clearance cap visitors fill a i x hx)
  rw [s.openRootAcceptedPins_anchor] at hAnchor
  have hCap := (s.confinement_and_cap_of_openRootAllowed t.root a.2 a.2 r reg clearance cap visitors F fill
    (edit a x) (armAt i) p hAnchor hp).2
  refine (Finset.card_le_card_of_injOn name (t := s.freezeAnchorNeighbors F r record.1.1 (armAt i)) ?_ ?_).trans hCap
  · intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change torusDistance b.side (s.observedFreezeAnchor F record.1.1 (armAt i))
      (s.observedFreezeAnchor F record.1.1 (armAt j)) ≤ 50 * r
    simpa only [record, warmTransportHeldUnary_anchor_edit s t mark hRoot hFrozen a x] using
      (mem_deletionTorusAnchorNeighbors b.side (anchor a) (50 * r) i j).mp hj
  · intro j _ l _ h
    exact mark.injective (congrArg Prod.fst (s.freezeArmIndex.injective h))

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
/-- At fixed box and clock there is one pointwise bound for every raw held unary. -/
theorem exists_warmTransportHeldUnary_bound :
    ∃ B : ℝ, ∀ (a : Held) (i : Fin (m + 1)) (x : X), raw a i x ≤ B := by
  obtain ⟨B, hB, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side s.armDuration.property
  refine ⟨(∏ _ : Fin 2, B).toReal, ?_⟩
  intro a i x
  have hOne (z : Z) (j : s.Active × Fin 2) : s.openRootOneArmHeat t a.2 a.2 z j ≤ B := by
    unfold openRootOneArmHeat
    rw [bridgeEndpointKernel_const_one_eq_prod]
    simpa using hHeat ((s.openRootArmPins t.root a.2 a.2 z.1.1 (s.freezeArmIndex j)).1 0)
      ((s.openRootArmPins t.root a.2 a.2 z.1.1 (s.freezeArmIndex j)).2 0)
  have hMass (z : Z) (j : RemainingArm F) : tested a.2 j z univ ≤ 1 := by
    simpa only [measure_univ] using Measure.le_iff'.mp
      (s.openRootTestedArmKernel_le t v a.2 a.2 r reg clearance cap visitors fill z j) univ
  apply ENNReal.toReal_mono (ENNReal.prod_ne_top fun _ _ ↦ hB)
  unfold warmTransportMovingUnary
  split_ifs
  · exact (mul_le_mul' (Finset.prod_le_prod fun d _ ↦ hOne _ _) (Finset.prod_le_one fun d _ ↦ hMass _ _)).trans_eq
      (mul_one _)
  · exact bot_le

end
end BoseEinstein.OpenArmWholePeriodStitch
