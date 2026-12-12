import BoseEinstein.CanonicalSubperiodTerminalCellKernel
import BoseEinstein.CanonicalSubperiodTerminalUnaryIntegrability

/-! # The unary replacement estimate for the recombined cell kernel -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "E[" k "]" => CanonicalSubperiodPairCellFibre b (Sigma.fst k) (Sigma.snd k)
local notation "κ" => canonicalSubperiodRemainderReference b l hr v T
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "weight" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "prob" => subperiodTerminalActualCellProbability v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "ν[" q "," hm "]" => canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill T q hm
local notation "intensity" => canonicalSubperiodTerminalIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill

omit T l in
/-- The cell comparison uses the actual finite terminal-box intensity. -/
theorem isFiniteMeasure_canonicalSubperiodTerminalIntensity_comp {m : ℕ} (hm : 0 < m)
    (site : Child m) {denom : ℝ} (hD : 0 < denom) (Q : Set Pos)
    (ν : Measure (CanonicalSubperiodTerminalExterior b m)) [IsFiniteMeasure ν]
    (K : Kernel (CanonicalSubperiodTerminalExterior b m) (SubperiodRemainder b)) [IsMarkovKernel K] :
    IsFiniteMeasure (K ∘ₘ ν.withDensity (fun e ↦ ENNReal.ofReal
      (canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap visitorCap baseline
        fill hm site denom Q e))) := by
  have hf := integrable_canonicalSubperiodTerminalIntensity v hr radius regularity clearance
    anchorCap visitorCap baseline fill hm site hD Q ν
  have h₀ : ∀ᵐ e ∂ν, 0 ≤ intensity hm site denom Q e :=
    Filter.Eventually.of_forall fun e ↦ (canonicalSubperiodTerminalIntensity_mem_Icc v hr
      radius regularity clearance anchorCap visitorCap baseline fill hm site hD Q e).1
  let _ := isFiniteMeasure_deletionIntensity ν hf h₀
  infer_instance

set_option maxHeartbeats 1200000 in
/-- Replacing the exact endpoint probability by the unary probability
costs the same total variation after the actual cell kernels are joined. -/
theorem canonicalSubperiodTerminalCellKernel_totalVariation_le
    (hl : 0 < l) (hZ : 0 < interactionPartitionFunction b v T)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {m : ℕ} (hm : 0 < m) (site : Child m) {α : ℝ} (hα : 0 < α)
    (Q : Set Pos) (hQ : 0 < (volume : Measure Pos).real Q)
    (hν : IsFiniteMeasure ν[q,hm])
    (K : ∀ k : CanonicalSubperiodTerminalCellIndex b m, Kernel E[k] Ω) [∀ k, IsMarkovKernel (K k)]
    (hK : CanonicalSubperiodTerminalCellKernelMatches b v l hr radius regularity clearance anchorCap
      visitorCap baseline fill hm q site (α * (volume : Measure Pos).real Q) Q K)
    {ε : ℝ}
    (hErr : ∀ᵐ p : Ω ∂κ, ∀ a ∈ subperiodTerminalSiteRetention site p.1 p.2,
      (0 < ∫ x, (weight p.1 p.2 a q x).toReal) →
      |prob p.1 p.2 a q Q - ∫ x in Q, unary p.1 p.2 a (torusMeshWidth b.side m) x| ≤ ε) :
    let denom := α * (volume : Measure Pos).real Q
    let P := deletionSigmaKernel K ∘ₘ ν[q,hm].withDensity (fun e ↦ ENNReal.ofReal (intensity hm site denom Q e))
    let _ := isFiniteMeasure_canonicalSubperiodTerminalIntensity_comp b v hr radius regularity clearance
      anchorCap visitorCap baseline fill hm site (mul_pos hα hQ) Q ν[q,hm] (deletionSigmaKernel K)
    let g (p : Ω) := retained (subperiodTerminalSiteRetention site) q p
    SignedMeasure.totalVariation ((κ).withDensityᵥ (fun p ↦ (∫ x, g p x ∂terminalEndpointMeasure volume Q) / α) -
      P.toSignedMeasure) univ ≤ ENNReal.ofReal (ε / denom * ∫ p, (∫ x, g p x) ∂κ) := by
  intro denom P hFinite g
  have h := canonicalSubperiodTerminalUnaryRemainderMeasure_totalVariation_le_of_finiteBox b v l hr
    radius regularity clearance anchorCap visitorCap baseline fill hl T hZ (subperiodTerminalSiteRetention site)
    (measurableSet_mem_subperiodTerminalSiteRetention site) hq hq₁ (torusMeshWidth b.side m) hα Q hQ hErr
  dsimp only at h
  rw [canonicalSubperiodTerminalUnaryRemainderMeasure_eq_cellKernel b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl T hq hq₁ hm site hα Q hQ K hK] at h
  exact h.choose_spec

end
end BoseEinstein
