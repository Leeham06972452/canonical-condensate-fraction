import BoseEinstein.DeletionTransportSupportedSplitPinSeparation
import BoseEinstein.DeletionTransportSubperiodLocalBathWeight

/-! # Supported Brownian edge estimates for the positive split expansion -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "base" => subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "geom" => fun x y ↦ subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
local notation "tested" => fun x y ↦ subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity
  clearance anchorCap visitorCap baseline Finset.univ fill
local notation "cut" => subperiodSplitObservedCutoff b root (r := r) τ σ F radius regularity clearance anchorCap visitorCap
local notation "model" => subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance anchorCap
  visitorCap baseline fill

set_option maxHeartbeats 1000000 in
/-- On the measurable positive split base, the supported pair mean follows
from the half-free individual masses on the two incident arms. The real
mesh and pin clearance are supplied by the observed subperiod record. -/
theorem subperiodSplitSupportedPairMean_le_dilute (hRoot : root ∉ F)
    (x y : X) (z : Z) (hBase : base hRoot x y z ≠ 0)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2) (hu : 0 < regularity) (hu₁ : regularity ≤ 1)
    (hBuffer : 2 * regularity ^ (1 / 4 : ℝ) < r)
    (hRange : confinementRange v ≤ regularity ^ (4 / 5 : ℝ))
    (hSep : confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < clearance)
    (e : Edge τ σ F) (he : e ∈ cut z)
    (hHalf : ∀ i : ends τ σ F e, (2 : ℝ≥0∞)⁻¹ ≤ (tested x y) z i univ) :
    (∫ a, (model z).deficit e (fun i ↦ a i.val)
      ∂(model z).sample (subperiodSplitObservedEndpoints b root F x y z)) ≤
      (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) := by
  have hCut := subperiodSplitObservedCutoff_eq b root (r := r) τ σ F radius regularity clearance
    anchorCap visitorCap z x y
  have he' : e ∈ cutoffEdges ((geom) x y) τ σ F z.1 := by rwa [hCut]
  have hPins := subperiodSplitPositiveBranchBase_pin_separated b root v l hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill hRoot x y z hBase e
  have h := integral_subperiodSplitCutoffEndpointModel_deficit_le_of_separatedPins b v hr τ σ F radius
    regularity clearance anchorCap visitorCap baseline fill root x y z hRoot e he' hSide hu hu₁ hBuffer
    hRange hSep hHalf (fun a ↦ (hPins a).le)
  exact h

set_option maxHeartbeats 1200000 in
/-- A measured local bath certificate for each incident arm supplies the
half-free premise and proves the supported bound required by the positive
split selection law. -/
theorem subperiodSplitSupportedPairMean_le_of_localBath (hRoot : root ∉ F)
    (x y : X) (z : Z) (hBase : base hRoot x y z ≠ 0)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2) (hu : 0 < regularity) (hu₁ : regularity ≤ 1)
    (hBuffer : 2 * regularity ^ (1 / 4 : ℝ) < r)
    (hRange : confinementRange v ≤ regularity ^ (4 / 5 : ℝ))
    (hRangeChart : confinementRange v ≤ radius)
    (hSep : confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < clearance)
    (e : Edge τ σ F) (he : e ∈ cut z)
    {ε : ℝ} (hSmall : (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) ≤ ε)
    {I : RemainingArm F → Type*} [∀ i, Fintype (I i)] :
    let D := (geom) x y
    let pin (i : RemainingArm F) := subperiodSplitArmPins b root τ σ x y i.val z.1
    let H (i : RemainingArm F) := subperiodLocalFrozenBath F r z.2 i ((pin i).1 0) radius
    (∀ i : ends τ σ F e,
      ∃ (G : DeletionArmBathGeometry (H i) (I i)) (T period C gap frozenBound : ℝ)
        (allowed : Set X) (qualityLoss fraction : ℝ≥0∞),
      SubperiodLocalArmBathCertificate D v τ σ F baseline fill z i (pin i) G T period C gap frozenBound
        allowed qualityLoss ∧
      (pin i).2 0 ∈ allowed ∧ torusDistance b.side ((pin i).1 0) ((pin i).2 0) ≤ 4 * radius ∧
      fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity) ∧
      ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction) →
    (∫ a, (model z).deficit e (fun i ↦ a i.val)
      ∂(model z).sample (subperiodSplitObservedEndpoints b root F x y z)) ≤ ε := by
  intro D pin H hBath
  have hSide' : 4 * radius ≤ b.side.val / 4 := by
    have hRad : 0 ≤ radius := (confinementRange_pos v).le.trans hRangeChart
    linarith only [hSide, hRad]
  have hHalf (i : ends τ σ F e) : (2 : ℝ≥0∞)⁻¹ ≤ (tested x y) z i univ := by
    obtain ⟨G, _, _, _, _, _, _, _, _, hCert, hx, hDist, hBudget, hWinding⟩ := hBath i
    exact subperiodSplitTestedArmMeasure_half_le_of_localCertificate b v hr τ σ F radius regularity
      clearance anchorCap visitorCap baseline fill root x y z i G hCert hx hDist hRangeChart hSide' hBudget hWinding
  exact (subperiodSplitSupportedPairMean_le_dilute b root v l hr τ σ F radius regularity clearance anchorCap
    visitorCap baseline fill hRoot x y z hBase hSide hu hu₁ hBuffer hRange hSep e he hHalf).trans hSmall

end
end BoseEinstein
