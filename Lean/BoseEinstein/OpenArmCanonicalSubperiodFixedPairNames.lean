import BoseEinstein.OpenArmCanonicalSubperiodFixedPairMeasure

/-! # Uniform original names at a fixed physical pairing -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles))
variable (τ σ : Equiv.Perm (Fin b.particles))
variable (s : RemainingArm F → Bool)

local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "Left" => CanonicalAvailableAnchors D τ
local notation "Right" => CanonicalAvailableAnchors D σ
local notation "Names" => (CanonicalFreeMarks D ≃ Left)
local notation "PairedRecords" => SubperiodFrozenMarkExterior b F ×
  ((CanonicalSubperiodRecordedLiveMark b F s → Torus b.side) × (Left → Torus b.side))

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

/-- With recorded anchors and the physical pairing fixed, this is the
selected physical endpoint law in pair coordinates for one name bijection. -/
def canonicalSubperiodFixedPairEndpointLaw (q : ℝ) (p : Left ≃ Right) (n : Names) :
    Measure PairedRecords :=
  let ac := (canonicalFreeAssignmentPairNames D τ σ).symm (p, n)
  (canonicalSubperiodClosedSelectionSummand b v l hr ac.1.val ac.2.val F
    radius regularity clearance anchorCap visitorCap baseline fill q s).map
    (canonicalSubperiodPairedPositionReadout b F τ s ac.1)

local notation "endpointLaw" => canonicalSubperiodFixedPairEndpointLaw b F τ σ s v l hr
  radius regularity clearance anchorCap visitorCap baseline fill

set_option maxHeartbeats 1200000 in
/-- At fixed recorded anchors and pairing, the physical joint measure
factors as uniform original names times one common selected endpoint law. -/
theorem canonicalSubperiodFixedPairEndpointLaw_prod_uniformNames
    [MeasurableSpace Names] [MeasurableSingletonClass Names]
    (hl : 0 < l) (q : ℝ) (p : Left ≃ Right) (n₀ : Names) :
    let w := (Fintype.card Names : ℝ≥0∞)⁻¹
    w • (∑ n : Names, (endpointLaw q p n).map (Prod.mk n)) =
      (w • (Measure.count : Measure Names)).prod (endpointLaw q p n₀) := by
  intro w
  let e := canonicalFreeAssignmentPairNames D τ σ
  let ac (n : Names) := e.symm (p, n)
  let ν := endpointLaw q p n₀
  have hPair (n : Names) : (e (ac n)).1 = (e (ac n₀)).1 := by
    rw [e.apply_symm_apply, e.apply_symm_apply]
  have hLaw (n : Names) : endpointLaw q p n = ν :=
    map_canonicalSubperiodClosedSelectionSummand_eq_of_fixedPairing b F τ σ s v l hr radius
      regularity clearance anchorCap visitorCap baseline fill hl q
      (ac n).1 (ac n₀).1 (ac n).2 (ac n₀).2 (hPair n)
  let μ := canonicalSubperiodFrozenMarkPrior b l hr (ac n₀).1.val (ac n₀).2.val F
  have hPrior := subperiodMarkExteriorPrior_isFinite b hl
  have : IsFiniteMeasure μ := by dsimp [μ, canonicalSubperiodFrozenMarkPrior]; infer_instance
  have : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let μ' := μ.prod (volume : Measure (UnfrozenMarkPositions b F))
  have : IsFiniteMeasure μ' := by dsimp [μ']; infer_instance
  have : SigmaFinite μ' := IsFiniteMeasure.toSigmaFinite μ'
  let f (z : SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F) :=
    canonicalSubperiodPhysicalEndpointBase b v l hr (ac n₀).1.val (ac n₀).2.val Finset.univ F
      radius regularity clearance anchorCap visitorCap baseline fill z *
      ENNReal.ofReal ((canonicalSubperiodCutoffEndpointModel b v hr (ac n₀).1.val (ac n₀).2.val F
        radius regularity clearance anchorCap visitorCap baseline fill z.1).selectionWeight q s z.2)
  let a := canonicalSubperiodPairedPositionReadout b F τ s (ac n₀).1
  have : SFinite (μ'.withDensity f) := Measure.withDensity.instSFinite
  have : SFinite ν := inferInstanceAs (SFinite ((μ'.withDensity f).map a))
  change w • (∑ n : Names, (endpointLaw q p n).map (Prod.mk n)) =
    (w • (Measure.count : Measure Names)).prod ν
  rw [Measure.prod_smul_left, Measure.count, Measure.prod_sum_left, Measure.sum_fintype]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ (congrArg (Measure.map (Prod.mk n)) (hLaw n)).trans
    (Measure.dirac_prod n).symm

end
end BoseEinstein
