import BoseEinstein.CanonicalSubperiodTerminalCellRectangle
import BoseEinstein.CanonicalSubperiodTerminalUnaryReplacement

/-! # The local arm and exclusion estimates supply the endpoint controls -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "κ" => canonicalSubperiodRemainderReference b l hr v T
local notation "retain" => subperiodTerminalSiteRetention
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw" => subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1100000 in
/-- The local exclusion volume gives the endpoint replacement cost on the
actual canonical remainder. The supplied mass bound concerns one home site. -/
theorem canonicalSubperiodTerminalEndpointBounds_of_nearbyExclusions
    {m : ℕ} (site : Child m) (Q : Set Pos) (q : ℝ) {α D : ℝ} (hα : 0 < α)
    (hQ : 0 < (volume : Measure Pos).real Q) (hClear₀ : 0 ≤ clearance) (hClear : clearance ≤ radius)
    {neighbours : ℕ} {M mass : ℝ} (hM₀ : 0 ≤ M)
    (hP : ∀ᵐ p : Ω ∂κ, ∀ x ∈ Q, retained (retain site) q p x ≤
      D * ∫ y, retained (retain site) q p y ∂terminalEndpointMeasure volume Q) :
    let R := torusMeshWidth b.side m
    let ε := M * ((neighbours : ℝ) * (4 * Real.pi * clearance ^ 3))
    ε < 1 →
    (∀ᵐ p : Ω ∂κ, ∀ a ∈ retain site p.1 p.2,
      (∀ x, raw p.1 p.2 a R x ≠ 0 → torusDistance b.side (subperiodTerminalPairAnchor p.1 p.2 a 0) x ≤ 6 * radius) ∧
      (∀ᵐ x ∂(volume : Measure Pos), unary p.1 p.2 a R x ≤ M) ∧
      (subperiodTerminalNearbyRetained radius p.1 p.2 a R).card ≤ neighbours) →
    (∫ p, (∫ x, retained (retain site) q p x) ∂κ) ≤ mass →
    CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap visitorCap
      baseline fill site Q q α D ε (ε / (α * (volume : Measure Pos).real Q) * mass) := by
  intro R ε hSmall hNear hMass
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hMass₀ : 0 ≤ mass := (integral_nonneg fun p ↦ integral_nonneg fun x ↦
    canonicalSubperiodTerminalRetainedDensity_nonneg v l hr radius regularity clearance anchorCap visitorCap
      baseline fill (retain site) q p x).trans hMass
  have hRatio : 0 ≤ ε / (α * (volume : Measure Pos).real Q) := div_nonneg hε (mul_pos hα hQ).le
  refine ⟨hP, ?_, mul_nonneg hRatio hMass₀, mul_le_mul_of_nonneg_left hMass hRatio⟩
  filter_upwards [hNear] with p hp
  intro a ha hSection
  obtain ⟨hSupport, hM, hCap⟩ := hp a ha
  exact subperiodTerminalActualCellProbability_sub_unary_le v l hr radius regularity clearance anchorCap visitorCap
    baseline fill p.1 p.2 a q R Q hClear₀ hClear hSupport
    (integrable_subperiodTerminalRetainedUnaryRaw b v hr radius regularity clearance anchorCap visitorCap
      baseline fill p.1 a p.2 R) hSection hM₀ hM hCap hSmall

end
end BoseEinstein
