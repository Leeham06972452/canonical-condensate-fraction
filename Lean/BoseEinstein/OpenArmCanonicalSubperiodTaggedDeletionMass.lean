import BoseEinstein.OpenArmCanonicalSubperiodTaggedDeletion
import BoseEinstein.CanonicalSubperiodTerminalRetention

/-! # The total mass of the physical tagged deletion law -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext Set
open scoped ENNReal Classical

open private measurableEmbedding_remainderTag from BoseEinstein.CanonicalSubperiodTerminalRetention
open private measurable_subperiodTaggedDeletionBranch taggedDiagonalBranch grouped_eq_sum_diagonalBranch
  from BoseEinstein.OpenArmCanonicalSubperiodTaggedDeletion

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "grouped" => canonicalSubperiodGroupedDensity b l hr v radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "branch" => taggedDiagonalBranch b v l hr radius regularity clearance anchorCap visitorCap
  baseline fill
local notation "leftFibre" t => CanonicalAssignmentFibre (SubperiodRemainderTag.recorded t)
  (SubperiodRemainderTag.leftAssignment t)
local notation "rightFibre" t => CanonicalAssignmentFibre (SubperiodRemainderTag.recorded t)
  (SubperiodRemainderTag.rightAssignment t)

set_option maxHeartbeats 1100000 in
/-- The grouped diagonal density is jointly measurable in the full
tagged remainder and the root endpoint. -/
theorem measurable_canonicalSubperiodGroupedDensity_diagonal_joint (q : ℝ) :
    Measurable (fun p : Ω × Pos ↦ grouped q p.2 p.2 p.1) := by
  let Y := Ω × Pos
  let d (p : Y) := grouped q p.2 p.2 p.1
  let g (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t × Pos) :=
    grouped q p.2 p.2 ⟨t, p.1⟩
  have hg (t : SubperiodRemainderTag b) : Measurable (g t) := by
    have h (a : leftFibre t) (c : rightFibre t) : Measurable (branch t q a c) :=
      measurable_subperiodTaggedDeletionBranch b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill t a c q
    rw [show g t = _ from funext (grouped_eq_sum_diagonalBranch b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill t q)]
    exact Finset.measurable_sum (Finset.univ : Finset (leftFibre t)) (fun a _ ↦
      Finset.measurable_sum (Finset.univ : Finset (rightFibre t)) (fun c _ ↦ h a c))
  let lift (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t × Pos) : Y :=
    (Sigma.mk t p.1, p.2)
  have hLift (t : SubperiodRemainderTag b) : MeasurableEmbedding (lift t) :=
    (measurableEmbedding_remainderTag t).prodMap MeasurableEmbedding.id
  let h (t : SubperiodRemainderTag b) := Function.extend (lift t) (g t) (0 : Y → ℝ≥0∞)
  have hh (t : SubperiodRemainderTag b) : Measurable (h t) :=
    (hLift t).measurable_extend (hg t) measurable_const
  have hSum : d = fun p ↦ ∑ t, h t p := by
    funext p
    rcases p with ⟨⟨t, u⟩, x⟩
    rw [Finset.sum_eq_single t]
    · exact ((hLift t).injective.extend_apply (g t) 0 (u, x)).symm
    · intro s _ hst
      exact Function.extend_apply' (f := lift s) (g s) (fun _ : Y ↦ 0) (Sigma.mk t u, x)
        fun ⟨_, hp⟩ ↦ hst (congrArg (fun p : Y ↦ p.1.1) hp)
    · simp
  change Measurable d
  rw [hSum]
  exact Finset.measurable_sum _ fun t _ ↦ hh t

variable (T : Temperature)

local notation "κ" => canonicalSubperiodRemainderReference b l hr v T
local notation "affinity" => canonicalSubperiodRecordedAffinity b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill T
local notation "deleted" => canonicalSubperiodTaggedDeletionMeasure b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill T

theorem lintegral_canonicalSubperiodGrouped_diagonal_eq (hl : 0 < l) (q : ℝ) (x : Pos) :
    (∫⁻ p, grouped q x x p ∂κ) = affinity q x x := by
  rw [← lintegral_canonicalSubperiodGrouped_affinity_eq b l hr v T radius regularity clearance
    anchorCap visitorCap baseline fill hl q x x]
  apply lintegral_congr
  intro p
  rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem sFinite_canonicalSubperiodRemainderReference (hl : 0 < l) : SFinite κ := by
  have hPrior := subperiodMarkExteriorPrior_isFinite b hl
  have hFinite (t : SubperiodRemainderTag b) : IsFiniteMeasure (subperiodRemainderFibreReference b l hr t) := by
    unfold subperiodRemainderFibreReference canonicalSubperiodFrozenMarkPrior
    infer_instance
  let η (t : SubperiodRemainderTag b) : Measure Ω :=
    (subperiodRemainderFibreReference b l hr t).map (Sigma.mk t)
  have (t : SubperiodRemainderTag b) : SFinite (η t) := by
    have : IsFiniteMeasure (subperiodRemainderFibreReference b l hr t) := hFinite t
    have : IsFiniteMeasure (η t) := Measure.isFiniteMeasure_map (subperiodRemainderFibreReference b l hr t) _
    have : SigmaFinite (η t) := IsFiniteMeasure.toSigmaFinite (η t)
    exact instSFiniteOfSigmaFinite (μ := η t)
  change SFinite (_ • ∑ t, η t)
  rw [← Measure.sum_fintype]
  infer_instance

set_option maxHeartbeats 1000000 in
/-- The actual tagged deletion law counts the physical recorded
diagonal affinity integrated over the root endpoint set. -/
theorem canonicalSubperiodTaggedDeletionMeasure_univ (hl : 0 < l) (q : ℝ)
    (Q : Set Pos) (hQ : MeasurableSet Q) :
    (deleted q Q) univ = ∫⁻ x in Q, affinity q x x := by
  have : SFinite κ := sFinite_canonicalSubperiodRemainderReference b v l hr T hl
  have hd := measurable_canonicalSubperiodGroupedDensity_diagonal_joint b v l hr radius regularity
    clearance anchorCap visitorCap baseline fill q
  rw [canonicalSubperiodTaggedDeletionMeasure_eq_withDensity b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl T q Q hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ = ∫⁻ x in Q, ∫⁻ p, grouped q x x p ∂κ := lintegral_lintegral_swap hd.aemeasurable
    _ = _ := lintegral_congr (lintegral_canonicalSubperiodGrouped_diagonal_eq b v l hr radius
      regularity clearance anchorCap visitorCap baseline fill T hl q)

/-- Divide by the endpoint volume and the prescribed density scale to
state the same identity against the conditional endpoint measure. -/
theorem canonicalSubperiodTaggedDeletionMeasure_normalized_univ (hl : 0 < l) (q : ℝ)
    (Q : Set Pos) (hQ : MeasurableSet Q) (ρ : ℝ≥0∞) :
    ((ρ⁻¹ * ((volume : Measure Pos) Q)⁻¹) • deleted q Q) univ =
      ρ⁻¹ * ∫⁻ x, affinity q x x ∂terminalEndpointMeasure volume Q := by
  rw [Measure.smul_apply, smul_eq_mul, canonicalSubperiodTaggedDeletionMeasure_univ b v l hr
    radius regularity clearance anchorCap visitorCap baseline fill T hl q Q hQ,
    terminalEndpointMeasure, lintegral_smul_measure, smul_eq_mul, mul_assoc]

end
end BoseEinstein
