import BoseEinstein.CanonicalSubperiodTerminalNativePathTests

/-! # Joint recording loss of the actual short endpoint candidates -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))

local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "anchor" => canonicalSubperiodRouteArmAnchor b τ σ F

/-- Unfrozen marks in the trimmed site whose two actual anchors are
within one eighth of the fine width. -/
def canonicalSubperiodEndpointShortCandidates {m : ℕ} (site : Child m) (p : Obs × U) : Finset Live :=
  Finset.univ.filter fun i ↦ p.2 i ∈ torusTrimmedMeshCell b.side site (1 / 4) ∧
    torusDistance b.side (p.2 i) (anchor p.1 i 0) ≤ torusMeshWidth b.side m / 8 ∧
    torusDistance b.side (p.2 i) (anchor p.1 i 1) ≤ torusMeshWidth b.side m / 8

theorem measurable_canonicalSubperiodEndpointShortCandidateCount {m : ℕ} (site : Child m) :
    Measurable (fun p : Obs × U ↦ ((canonicalSubperiodEndpointShortCandidates b τ σ F site p).card : ℝ)) := by
  let C (i : Live) := {p : Obs × U | p.2 i ∈ torusTrimmedMeshCell b.side site (1 / 4) ∧
    torusDistance b.side (p.2 i) (anchor p.1 i 0) ≤ torusMeshWidth b.side m / 8 ∧
    torusDistance b.side (p.2 i) (anchor p.1 i 1) ≤ torusMeshWidth b.side m / 8}
  have hC (i : Live) : MeasurableSet (C i) := by
    have hPos := (measurable_pi_apply i : Measurable (fun u : U ↦ u i)).comp
      (measurable_snd : Measurable (Prod.snd : Obs × U → U))
    have hDist (d : Fin 2) := (continuous_torusDistance b.side).measurable.comp
      (hPos.prodMk ((measurable_canonicalSubperiodRouteArmAnchor b τ σ F i d).comp measurable_fst))
    exact (hPos (measurableSet_torusTrimmedMeshCell b.side site _)).inter
      ((measurableSet_le (hDist 0) measurable_const).inter (measurableSet_le (hDist 1) measurable_const))
  have hEq (p : Obs × U) : canonicalSubperiodEndpointShortCandidates b τ σ F site p = failedSites C p := by
    ext i
    simp [canonicalSubperiodEndpointShortCandidates, C, mem_failedSites_iff]
  simp only [hEq]
  exact measurable_card_failedSites C hC

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "model" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "base" => canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "ref" => Measure.prod (canonicalSubperiodFrozenMarkPrior b l hr τ σ F) (volume : Measure U)
local notation "branch" => Measure.restrict (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ)
  (Set.ofPred (fun p ↦ OpenArmDynamicFreezeGeometry.terminalSet (OpenArmSubperiodFreezeData.dynamicGeometry D baseline)
    Finset.univ (OpenArmSubperiodFreezeData.markPosition D) p = F))

set_option maxHeartbeats 2050000 in
/-- Simultaneous postselection shortages at sites with a preselection
quota cost an exponential factor times the actual full-path mass. -/
theorem canonicalSubperiod_augmentedEndpointShortage_le
    (hl : 0 < l) (hRadius : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ p ∂ref, CanonicalSubperiodClosedDeficitAt b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill ε p)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) (quota : ℝ) :
    let passes (p : Obs × U) (site : Child m) := quota ≤ (canonicalSubperiodEndpointShortCandidates b τ σ F site p).card
    let bad (z : Obs) (s : RemainingArm F → Bool) (site : Child m) :=
      ((deletionRetainedSiteLabels b.side site ((model z).freePairs s) (Equiv.refl Live)
        (anchor z · 0) (anchor z · 1) (torusMeshWidth b.side m)).card : ℝ) < quota
    (OpenArmEndpointModel.augmentedExteriorMeasure model ref q base)
      {p | ∀ site ∈ S, passes (p.1, p.2.2) site ∧ bad p.1 p.2.1 site} ≤
      ENNReal.ofReal ((3 * (⌈quota⌉₊ : ℕ) * 2 * q) ^ S.card) * branch univ := by
  intro passes bad
  let Good := {p : Obs × U | CanonicalSubperiodClosedDeficitAt b v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill ε p}
  let W := Good.indicator base
  have hBase := measurable_canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity
    clearance anchorCap visitorCap baseline fill
  have hGood : MeasurableSet Good := measurableSet_canonicalSubperiodClosedDeficitAt b v l hr τ σ F radius
    regularity clearance anchorCap visitorCap baseline fill ε
  have hW := hBase.indicator hGood
  have hAug : OpenArmEndpointModel.augmentedExteriorMeasure model ref q W =
      OpenArmEndpointModel.augmentedExteriorMeasure model ref q base := by
    unfold OpenArmEndpointModel.augmentedExteriorMeasure
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    apply withDensity_congr_ae
    filter_upwards [hMean] with p hp
    rw [show W p = base p from indicator_of_mem (show p ∈ Good from hp) _]
  have hPoint (z : Obs) (u : U) (hp : W (z, u) ≠ 0) :
      ∀ e ∈ (model z).edges, (∫ a, (model z).deficit e (fun j ↦ a j.val) ∂(model z).sample u) ≤ ε := by
    have hIn : (z, u) ∈ Good := by
      by_contra hn
      exact hp (indicator_of_notMem hn _)
    exact hIn (by simpa only [W, indicator_of_mem hIn] using hp)
  let pair := canonicalSubperiodRemainingPair b F
  let encode : RemainingArm F ↪ Live × Fin 2 := ⟨fun j ↦ (pair j, j.val.2), fun j k h ↦
    Subtype.ext (Prod.ext (congrArg (fun p : Live × Fin 2 ↦ p.1.val) h) (congrArg (fun p : Live × Fin 2 ↦ p.2) h))⟩
  have hSel := measurable_canonicalSubperiodCutoffSelectionWeight b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill q
  have hDegree := canonicalSubperiodCutoffEndpointModel_degree_le b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hRadius
  have hEnd (z : Obs) (e : CanonicalSubperiodPair.Edge τ σ F) (_ : e ∈ (model z).edges) :
      ((model z).ends e).card = 2 := CanonicalSubperiodPair.ends_card τ σ F e
  have hBound := deletionAugmentedPassingLoss_le_of_mark_quota b.side hm model ref W hW anchorCap
    hEnd hDegree hε hq hq₁ hScale hqSmall hSel hPoint pair (fun _ ↦ rfl) encode (fun _ ↦ rfl)
    (fun _ ↦ Equiv.refl Live) (fun z i ↦ anchor z i 0) (fun z i ↦ anchor z i 1)
    (fun i ↦ measurable_canonicalSubperiodRouteArmAnchor b τ σ F i 0)
    (fun i ↦ measurable_canonicalSubperiodRouteArmAnchor b τ σ F i 1) S
    (fun p j ↦ passes p j.val)
    (fun j ↦ measurableSet_le measurable_const (measurable_canonicalSubperiodEndpointShortCandidateCount b τ σ F j.val))
    (fun p j ↦ canonicalSubperiodEndpointShortCandidates b τ σ F j.val p) quota
    (fun p _ j hj ↦ ⟨hj, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩)
  have hMap := OpenArmEndpointModel.augmentedExteriorMeasure_map_forget model ref W hW anchorCap
    hEnd hDegree hε hq hq₁ hScale hqSmall hSel hPoint
  have hClosed := map_forget_canonicalSubperiodCutoffPositiveRecord_ae b v l hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill hl hRadius hRange hε hq hq₁ hScale hqSmall hMean
  have hRead : Measurable (splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘ exposeFrozenArmArray F) :=
    (splitCanonicalSubperiodFrozenMarks b F).measurable.comp (measurable_fst.comp (exposeFrozenArmArray F).measurable)
  have hMass : (Measure.withDensity ref fun p ↦ W p * ENNReal.ofReal ((model p.1).interactionWeight p.2)) univ =
      branch univ := by
    rw [← hMap, hAug, hClosed, Measure.map_apply hRead MeasurableSet.univ, preimage_univ]
  simpa only [hAug, hMass, Subtype.forall, Nat.cast_ofNat] using hBound

end
end BoseEinstein


