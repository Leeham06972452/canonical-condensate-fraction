import BoseEinstein.CanonicalSubperiodTerminalIntegrability
import BoseEinstein.CanonicalSubperiodTerminalUnaryAggregate

/-! # The physical unary approximation has finite mass -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal

open private subperiodAssignmentBounds from BoseEinstein.CanonicalSubperiodTerminalIntegrability
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "W" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap visitorCap baseline fill
local notation "raw" => subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance anchorCap visitorCap baseline fill
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance anchorCap visitorCap baseline fill
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

theorem integrable_subperiodTerminalAssignmentWeight (hl : 0 < l) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t)
    (p : SubperiodRemainderFibre b t) :
    Integrable (fun x ↦ (W t p a q x).toReal) volume := by
  obtain ⟨B, hB, hAssign⟩ := subperiodAssignmentBounds b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl hq hq₁
  have hMeas := (measurable_subperiodTerminalAssignmentWeight_joint v l hr radius regularity clearance
    anchorCap visitorCap baseline fill t a q).ennreal_toReal.comp (measurable_prodMk_left (x := p))
  apply (integrable_const (B t a).toReal).mono' hMeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm ▸
    ENNReal.toReal_mono (hB t a) (hAssign t p a x)

theorem integrable_subperiodTerminalRetainedUnaryRaw
    (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t)
    (p : SubperiodRemainderFibre b t) (width : ℝ) :
    Integrable (raw t p a width) volume := by
  obtain ⟨R, hR, hBound⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hr
  let K := subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill t p a
  have hK (d : Fin 2) (x : X) : (K d x).toReal ≤ R.toReal := ENNReal.toReal_mono hR
    ((subperiodTerminalPairKernel_le_free v hr radius regularity clearance anchorCap visitorCap baseline fill
      t p a d x).trans (hBound _ _))
  have hMeas := (measurable_subperiodTerminalRetainedUnaryRaw_joint t a v hr radius regularity clearance
    anchorCap visitorCap baseline fill width).comp (measurable_prodMk_left (x := p))
  apply (integrable_const (R.toReal * R.toReal)).mono' hMeas.aestronglyMeasurable
  filter_upwards with x
  let allowed := deletionRetainedFixedAllowed b.side
    (Finset.univ \ subperiodTerminalOtherRetained t p a width) (subperiodTerminalBathCenter t p) clearance
  change ‖allowed.indicator (fun z ↦ ∏ d : Fin 2, (K d z).toReal) x‖ ≤ _
  by_cases hx : x ∈ allowed
  · rw [indicator_of_mem hx, Fin.prod_univ_two, Real.norm_of_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact mul_le_mul (hK 0 x) (hK 1 x) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · rw [indicator_of_notMem hx, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- In a physical finite box the unary replacement error requires only
the local probability comparison. The three finiteness conditions follow
from the actual heat and selection bounds. -/
theorem canonicalSubperiodTerminalUnaryRemainderMeasure_totalVariation_le_of_finiteBox
    (hl : 0 < l) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (width : ℝ) {α : ℝ} (hα : 0 < α)
    (Q : Set X) (hVol : 0 < (volume : Measure X).real Q) {ε : ℝ}
    (hErr : ∀ᵐ p : Ω ∂canonicalSubperiodRemainderReference b l hr v T, ∀ a ∈ keep p.1 p.2,
      (0 < ∫ x, (W p.1 p.2 a q x).toReal) →
      |subperiodTerminalActualCellProbability v l hr radius regularity clearance anchorCap visitorCap
        baseline fill p.1 p.2 a q Q - ∫ x in Q, unary p.1 p.2 a width x| ≤ ε) :
    let κ := canonicalSubperiodRemainderReference b l hr v T
    let P := canonicalSubperiodTerminalUnaryRemainderMeasure v l hr radius regularity clearance
      anchorCap visitorCap baseline fill T keep q width α Q
    ∃ hP : IsFiniteMeasure P,
      SignedMeasure.totalVariation (Measure.withDensityᵥ κ
        (fun p ↦ (∫ x, retained keep q p x ∂terminalEndpointMeasure volume Q) / α) -
        @Measure.toSignedMeasure Ω _ P hP) univ ≤
        ENNReal.ofReal (ε / (α * (volume : Measure X).real Q) * (∫ p, (∫ x, retained keep q p x) ∂κ)) := by
  exact canonicalSubperiodTerminalUnaryRemainderMeasure_totalVariation_le v l hr radius regularity
    clearance anchorCap visitorCap baseline fill T keep hKeep q width hα Q hVol
    (fun p a _ ↦ integrable_subperiodTerminalAssignmentWeight b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hq hq₁ p.1 a p.2)
    (fun p a _ ↦ integrable_subperiodTerminalRetainedUnaryRaw b v hr radius regularity clearance
      anchorCap visitorCap baseline fill p.1 a p.2 width)
    (canonicalSubperiodTerminalRetainedDensity_integrable_measure b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl T hZ hq hq₁ keep hKeep volume).2 hErr

end
end BoseEinstein
