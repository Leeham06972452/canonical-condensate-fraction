import BoseEinstein.OpenArmCanonicalSubperiodDeletionProjection
import BoseEinstein.OpenArmSubperiodRelinkTested

/-! # Physical closed endpoint densities follow the original anchors -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
variable (F : Finset (Fin b.particles))
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "E" => SubperiodFrozenMarkExterior b F
local notation "D" => canonicalSubperiodRecordedArmDensity b v hr
local notation "B" => SubperiodSplitFrozenArray b
local notation "T" => subperiodSplitTestedArmMeasure b

private theorem canonicalSubperiodRecordedArmDensity_eq_split_tested
    (root : Fin b.particles) (hRoot : root ∉ F)
    (τ σ : Equiv.Perm (Fin b.particles)) (x : X) (z : B root F) (j : RemainingArm F) :
    let c := splitCanonicalSubperiodFrozenMarks b F (subperiodDiagonalClosedRecord b root x z.1, z.2)
    let t := c.2 (canonicalSubperiodRemainingPair b F j)
    D τ σ Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill j (c.1, t) =
      canonicalSubperiodArmHeat b r τ σ c.1.1.1 j.val t *
        T root v τ σ F hr x x radius regularity clearance anchorCap visitorCap
          baseline Finset.univ fill z j univ := by
  intro c t
  have hMass := congrArg (fun μ : Measure (CanonicalSubperiodLift b) ↦ μ univ)
    (canonicalSubperiodRecordedArmDensity_smul b v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j (c.1, t))
  have hTest := canonicalSubperiodRecordedArmKernel_withDensity_eq_actual b v hr τ σ Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill j c.1 c.2
  dsimp only at hTest
  rw [show (splitCanonicalSubperiodFrozenMarks b F).symm (c.1, c.2) =
      (subperiodDiagonalClosedRecord b root x z.1, z.2) from
    (splitCanonicalSubperiodFrozenMarks b F).symm_apply_apply _,
    ← subperiodSplitTestedArmMeasure_diagonal_eq b root v hr τ σ Finset.univ F radius regularity
      clearance anchorCap visitorCap baseline fill z x hRoot j] at hTest
  change ((canonicalSubperiodRecordedArmKernel b hr τ σ F j) (c.1, t)).withDensity
      (fun a ↦ canonicalSubperiodRecordedArmWeight b v (r := r) τ σ Finset.univ F radius regularity
        clearance anchorCap visitorCap baseline fill j ((c.1, t), a)) = _ at hTest
  rw [hTest] at hMass
  simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using hMass

/-- An actual closed unary endpoint density depends on the fixed frozen
record, the original physical anchor and half, and the mark's position. -/
theorem canonicalSubperiodRecordedArmDensity_relink
    (τ σ τ' σ' : Equiv.Perm (Fin b.particles))
    (hFrozen : ∀ d i, i ∈ F →
      (subperiodCanonicalAssignment τ σ d).symm i =
        (subperiodCanonicalAssignment τ' σ' d).symm i)
    (e : E) (x : X) (j : RemainingArm F) :
    let k := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen j
    D τ σ Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill j (e, x) =
      D τ' σ' Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill k (e, x) := by
  intro k
  let root := j.val.1
  let hRoot : root ∉ F := j.property
  let bath := splitSubperiodSplitFrozenMarks b root F hRoot
  let z := bath.symm (e, fun _ ↦ x)
  let split := splitCanonicalSubperiodRootBath b root F hRoot
  let c := splitCanonicalSubperiodFrozenMarks b F (subperiodDiagonalClosedRecord b root x z.1, z.2)
  have hc : c = (e, fun _ ↦ x) := by
    apply split.injective
    change split c = split (e, fun _ ↦ x)
    rw [show split c = (bath z, x) from splitCanonicalSubperiodRootBath_diagonal b root F hRoot x z,
      show bath z = (e, fun _ ↦ x) from bath.apply_symm_apply _]
    rfl
  have hEnd (a : RemainingArm F) : subperiodSplitMarkPosition b root x x z.1 a.val.1 a.val.2 = x := by
    let splitFrozen := splitCanonicalSubperiodFrozenMarks b F
    have hs : (subperiodDiagonalClosedRecord b root x z.1, z.2) =
        splitFrozen.symm (e, fun _ ↦ x) := by
      rw [← hc]
      exact (splitFrozen.symm_apply_apply _).symm
    have hMark := congrFun (congrFun (canonicalSubperiodDiagonalMarkPositions_eq b root x r radius
      regularity clearance anchorCap visitorCap z.1) a.val.1) a.val.2
    change (subperiodDiagonalClosedRecord b root x z.1).1.2 a.val.1 =
      subperiodSplitMarkPosition b root x x z.1 a.val.1 a.val.2 at hMark
    rw [← hMark, show (subperiodDiagonalClosedRecord b root x z.1).1.2 =
      (splitFrozen.symm (e, fun _ ↦ x)).1.1.2 from
        congrArg (fun p : SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b) ↦ p.1.1.2) hs]
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ X)
      (fun i ↦ i ∈ F)).symm (e.1.2, fun _ ↦ x) a.val.1 = x
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, a.property]
  have hT := subperiodSplitTestedArmMeasure_relink b root x x r radius regularity clearance
    anchorCap visitorCap x x F hRoot baseline fill τ σ τ' σ' hFrozen v hr z j ((hEnd j).trans (hEnd k).symm)
  have hA := canonicalSubperiodRecordedArmDensity_eq_split_tested b v hr F radius regularity clearance
    anchorCap visitorCap baseline fill root hRoot τ σ x z j
  have hB := canonicalSubperiodRecordedArmDensity_eq_split_tested b v hr F radius regularity clearance
    anchorCap visitorCap baseline fill root hRoot τ' σ' x z k
  change D τ σ Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill j
      (c.1, c.2 (canonicalSubperiodRemainingPair b F j)) =
      canonicalSubperiodArmHeat b r τ σ c.1.1.1 j.val (c.2 (canonicalSubperiodRemainingPair b F j)) *
        T root v τ σ F hr x x radius regularity clearance anchorCap visitorCap
          baseline Finset.univ fill z j univ at hA
  change D τ' σ' Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill k
      (c.1, c.2 (canonicalSubperiodRemainingPair b F k)) =
      canonicalSubperiodArmHeat b r τ' σ' c.1.1.1 k.val (c.2 (canonicalSubperiodRemainingPair b F k)) *
        T root v τ' σ' F hr x x radius regularity clearance anchorCap visitorCap
          baseline Finset.univ fill z k univ at hB
  rw [hc] at hA hB
  dsimp only at hT
  rw [hA, hB, hT]
  have hTag : subperiodCanonicalAnchorTag τ' σ' k.val = subperiodCanonicalAnchorTag τ σ j.val :=
    subperiodCanonicalAnchorTag_relink τ σ τ' σ' j.val
  have hAnchor := congrArg Prod.fst hTag
  change (subperiodCanonicalAssignment τ' σ' j.val.2).symm k.val.1 =
    (subperiodCanonicalAssignment τ σ j.val.2).symm j.val.1 at hAnchor
  simp only [canonicalSubperiodArmHeat, show k.val.2 = j.val.2 from rfl, hAnchor]
  rfl

end
end BoseEinstein
