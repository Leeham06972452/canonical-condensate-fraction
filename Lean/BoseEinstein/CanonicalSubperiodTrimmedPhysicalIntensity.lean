import BoseEinstein.CanonicalSubperiodTrimmedHitLoss

/-! # Physical terminal intensity on a variably trimmed cell -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "Label" => Fin b.particles
local notation "Cells[" m "]" => CanonicalSubperiodTerminalCellIndex b m
local notation "closed" => canonicalSubperiodLiftedMeasure b v T l hr
local notation "weight" => canonicalSubperiodPairFibreWeight b v T

set_option maxHeartbeats 1800000 in
/-- Calibrate the physical terminal intensity at a variable trim using
the exact tighter diameter loss and the literal retained home population
for the native per-label replacement cost. -/
theorem integral_abs_canonicalSubperiodTerminalIntensity_sub_le_of_trimmedPhysicalLosses
    (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hSide : r ≤ b.side.val ^ 2)
    {m : ℕ} (hm : 0 < m) (site : Child m)
    (hClearance : clearance ≤ torusMeshWidth b.side m) (hRange : confinementRange v ≤ torusMeshWidth b.side m)
    {w : ℝ} (hw : 0 < w) {Q : Set Pos} (hQ : MeasurableSet Q)
    (hCore : Q ⊆ torusTrimmedMeshCell b.side site w)
    (hVol : 0 < (volume : Measure Pos).real Q)
    (target : ℝ) {δEdge q ε : ℝ} (hEdge : 0 < δEdge) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : δEdge ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3) :
    let radius := torusMeshWidth b.side m
    let a := subperiodTerminalTrimDiameter radius w
    let V := (volume : Measure Pos).real Q
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let B := {p | ¬D.SitePass (canonicalSubperiodFreezeSample b p) (torusMeshCenter b.side site)}
    let δ := ∫ p, |canonicalTerminalCount b Q (fun _ ↦ univ) p / V - target| ∂canonicalLoopMeasure b v T
    let ν := canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill T q hm
    let R (k : Cells[m]) := (weight k.1) • canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
      anchorCap visitorCap baseline fill q hm k
    let Γ (k : Cells[m]) := canonicalSubperiodTerminalGibbsKernel b k.1 v l hr radius regularity
      clearance anchorCap visitorCap baseline fill hl hSide q hm k.2
    let raw (k : Cells[m]) := canonicalSubperiodPairCellEndpointUnary b k.1 v hr radius regularity
      clearance anchorCap visitorCap baseline fill k.2
    (∀ (τ σ : Equiv.Perm Label) (F : Finset Label) (root : Label) (hRoot : root ∉ F) (x : Pos),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill δEdge x x) →
    (∀ k, ∀ᵐ e ∂(R k), ∀ a : k.2.1,
      torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b k.1 e.1 a.val 0) = site →
      |(∫ x in Q, deletionNormalizedDensity volume (raw k e a) x) - (Γ k e).real {u | u a ∈ Q}| ≤ ε) →
    (∫ e, |canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm site V Q e - target| ∂ν) ≤
      2 * δ + canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        (canonicalSubperiodTerminalDiameterLossAt b r a Q p : ℝ) / V) +
      target * (closed).real B + (6 * q) * (target + δ) +
      (ε / V) * ∑ k, ∫ e, ∑ a : k.2.1,
        if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b k.1 e.1 a.val 0) = site
          then (1 : ℝ) else 0 ∂(R k) := by
  intro radius a V D B δ ν R Γ raw hSplit hReplace
  have hRadius : 0 ≤ radius := (confinementRange_pos v).le.trans hRange
  obtain ⟨P, hP, hPath, hSelected, hLoss, hBranch⟩ :=
    exists_canonicalSubperiodPathSelectionLaw_supported b v T l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hElapsed hZ hRadius hRange hEdge hq hq₁ hScale hqSmall hSplit
  let _ := hP
  have hCell := measurePreserving_canonicalSubperiodPathSelectionCells b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl q hm P hSelected
  let _ : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill T q hm)
    rw [← hCell.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hCell.measurable.aemeasurable).mpr hP
  have h := integral_abs_canonicalSubperiodTerminalIntensity_sub_le b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl hSide q hm site hQ hVol target hReplace
  have hHits := sum_integral_abs_canonicalSubperiodPairCellHitCount_eq_path b v T l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl q hm site hQ hVol target P hSelected
  rw [hHits] at h
  have hErr := integral_abs_canonicalSubperiodTrimmedPathCellHitCount_sub_le b v T l hr regularity clearance
    anchorCap visitorCap baseline fill hl hElapsed hq.le hm site hClearance hw hQ hCore hVol target
    P hPath hLoss hBranch
  exact h.trans (add_le_add hErr le_rfl)

end
end BoseEinstein
