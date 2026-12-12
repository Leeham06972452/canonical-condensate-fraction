import BoseEinstein.CanonicalSubperiodTerminalHomeMass
import BoseEinstein.CanonicalSubperiodTerminalCellRectangle

/-! # A box-uniform cost for replacing the retained terminal profile -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "P" => Equiv.Perm (Fin b.particles)
local notation "Ω" => SubperiodRemainder b
local notation "κ" => canonicalSubperiodRemainderReference b l hr v T
local notation "keep" => subperiodTerminalSiteRetention
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "weight" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "prob" => subperiodTerminalActualCellProbability v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1150000 in
/-- A uniform density cap and reach cap give the replacement-cost field
of the actual cell rectangle. The other two physical profile hypotheses
can be supplied from the local endpoint comparison. -/
theorem canonicalSubperiodTerminalEndpointBounds_of_homeMass
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRange : confinementRange v ≤ radius) (hRadius : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    {m : ℕ} (hm : 0 < m) (site : Fin 3 → Fin m)
    (hMean : ∀ (τ σ : P) (F : Finset (Fin b.particles)) (i : Fin b.particles) (hF : i ∉ F)
      (x : X), SubperiodSplitDeficitBoundAE b i v l hr τ σ F hF radius regularity clearance
        anchorCap visitorCap baseline fill ε x x)
    (Q : Set X) {α profileCost cellError densityCap reachCap : ℝ}
    (hα : 0 < α) (hQ : 0 < (volume : Measure X).real Q) (hErr : 0 ≤ cellError)
    (hDensity : (b.particles : ℝ) / b.side.val ^ 3 ≤ densityCap)
    (hReach : 6 * radius + torusMeshWidth b.side m ≤ reachCap)
    (hProfile : ∀ᵐ p : Ω ∂κ, ∀ x ∈ Q, retained (keep site) q p x ≤
      profileCost * ∫ y, retained (keep site) q p y ∂terminalEndpointMeasure volume Q)
    (hReplacement : ∀ᵐ p : Ω ∂κ, ∀ a ∈ keep site p.1 p.2,
      (0 < ∫ x, (weight p.1 p.2 a q x).toReal) →
      |prob p.1 p.2 a q Q - ∫ x in Q, unary p.1 p.2 a (torusMeshWidth b.side m) x| ≤ cellError) :
    CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill site Q q α profileCost cellError
        (cellError / (α * (volume : Measure X).real Q) * (densityCap * (4 * Real.pi * reachCap ^ 3))) := by
  let R := 6 * radius + torusMeshWidth b.side m
  let ρ := (b.particles : ℝ) / b.side.val ^ 3
  have hR₀ : 0 ≤ R := add_nonneg (mul_nonneg (by norm_num) hRadius)
    (div_nonneg b.side.property.le (Nat.cast_nonneg _))
  have hρ₀ : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg b.side.property.le _)
  have hRHS : 0 ≤ densityCap * (4 * Real.pi * reachCap ^ 3) := mul_nonneg (hρ₀.trans hDensity)
    (mul_nonneg (by positivity : 0 ≤ 4 * Real.pi) (pow_nonneg (hR₀.trans hReach) _))
  have hScale₀ : 0 ≤ cellError / (α * (volume : Measure X).real Q) :=
    div_nonneg hErr (mul_nonneg hα.le hQ.le)
  have hMass := canonicalSubperiodTerminalRetainedHomeMass_le b v T l hr radius regularity clearance anchorCap
    visitorCap baseline fill hl ht hZ hRange hRadius hε hq hq₁ hScale hqSmall hm site hMean
  have hUniform : ρ * (4 * Real.pi * R ^ 3) ≤ densityCap * (4 * Real.pi * reachCap ^ 3) :=
    mul_le_mul hDensity (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hReach 3) (by positivity))
      (mul_nonneg (by positivity) (pow_nonneg hR₀ _)) (hρ₀.trans hDensity)
  exact ⟨hProfile, hReplacement, mul_nonneg hScale₀ hRHS,
    mul_le_mul_of_nonneg_left (hMass.trans hUniform) hScale₀⟩

end
end BoseEinstein
