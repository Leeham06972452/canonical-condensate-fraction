import BoseEinstein.OpenArmSplitSubperiodTestLocality

/-! # The recorded branch density separates the two root endpoints -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (root : Fin b.particles)
variable (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable {S F : Finset (Fin b.particles)} (fill : SubperiodSplitArm b)

/-- Extend the observed bath array by a dummy value at the root index.
The separation tests on the bath exclude that index. -/
def subperiodSplitBathPosition (z : SubperiodSplitRecord b root) (i : Fin b.particles) : Torus b.side :=
  if h : i ≠ root then z.1.2 ⟨i, h⟩ else 0

def subperiodSplitRootClearance (S : Finset (Fin b.particles)) (clearance : ℝ)
    (z : SubperiodSplitRecord b root) (x : Torus b.side) : Prop :=
  ∀ j ∈ S.erase root, clearance < torusDistance b.side x (subperiodSplitBathPosition b root z j)

/-- The recorded history replay and bath separation tests that are common
to every choice of split endpoints. -/
def subperiodSplitCommonValid (S F : Finset (Fin b.particles))
    (z : SubperiodSplitRecord b root × (FrozenArm F → SubperiodSplitArm b)) : Prop :=
  let D := subperiodSplitFreezeData b root 0 0 r radius regularity clearance anchorCap visitorCap
  let G := D.dynamicGeometry baseline
  let ends := D.markPosition z.1
  let d := splitArmRecord F ends z.2 (fun _ ↦ fill)
  let C := G.recordedContext z.1 F ends fill z.2
  C.rules.final F d = F ∧
    (∀ i ∈ S.erase root, i ∉ F → ∀ j ∈ S.erase root, j ≠ i →
      clearance < torusDistance b.side (subperiodSplitBathPosition b root z.1 i)
        (subperiodSplitBathPosition b root z.1 j))

/-- When the distinguished mark stays live, validity is the common replay
condition with one independent exclusion test at each root endpoint. -/
theorem subperiodSplit_validRecords_iff_common (x y : Torus b.side) (hS : root ∈ S) (hF : root ∉ F)
    (z : SubperiodSplitRecord b root × (FrozenArm F → SubperiodSplitArm b)) :
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    z ∈ G.validRecords S F D.markPosition fill ↔
      subperiodSplitCommonValid b root r radius regularity clearance anchorCap visitorCap baseline fill S F z ∧
        subperiodSplitRootClearance b root S clearance z.1 x ∧ subperiodSplitRootClearance b root S clearance z.1 y := by
  intro D G
  let ends := D.markPosition z.1
  let d := splitArmRecord F ends z.2 (fun _ ↦ fill)
  let C := G.recordedContext z.1 F ends fill z.2
  have hFinal := subperiodSplitRecordedFinalOnFrozen_eq b root x y 0 0 r radius regularity clearance anchorCap visitorCap
    z.1 fill baseline hF z.2
  have hSep := subperiodSplitEndsSeparated_iff b root x y r radius regularity clearance anchorCap visitorCap hS hF
    z.1 fill z.2
  change (C.rules.final F d = F ∧ C.EndsSeparated S F d ends) ↔ _
  change C.rules.final F d = _ at hFinal
  change C.EndsSeparated S F d ends ↔ _ at hSep
  rw [hFinal, hSep]
  unfold subperiodSplitCommonValid subperiodSplitRootClearance
  exact and_assoc.symm

/-- The exterior and frozen paths contribute an interaction factor which
does not read either endpoint of the surviving distinguished mark. -/
def subperiodSplitFrozenInteraction (τ σ : Equiv.Perm (Fin b.particles)) (v : Interaction) (l : ℝ)
    (z : SubperiodSplitRecord b root × (FrozenArm F → SubperiodSplitArm b)) : ℝ≥0∞ :=
  let assign := subperiodCanonicalAssignment τ σ
  let read := subperiodSplitTrajectory b root r
  let factor (d : Fin 2) := (subperiodArmPieces F d (assign d) read
    (measurable_subperiodSplitTrajectory b root r)).factor subperiodArmInterval v r
  (interactionPathWeight b v l (subperiodOpenRootExterior b root z.1 0) *
    interactionPathWeight b v l (subperiodOpenRootExterior b root z.1 1)) *
    (factor 0 (.inl ()) z (fun _ ↦ fill) * factor 1 (.inl ()) z (fun _ ↦ fill))

/-- Each end contributes its own free heat and clearance factor. -/
def subperiodSplitRootHeat (τ σ : Equiv.Perm (Fin b.particles)) (S : Finset (Fin b.particles))
    (r clearance : ℝ) (d : Fin 2) (z : SubperiodSplitRecord b root) (x : Torus b.side) : ℝ≥0∞ :=
  if subperiodSplitRootClearance b root S clearance z x then
    freeTorusHeatKernel b.side r ((subperiodHalfAt z.2 d).1 ((subperiodCanonicalAssignment τ σ d).symm root)) x
  else 0

/-- Both endpoint factors can be removed from the valid frozen-record
density, leaving one common density on the identical reference space. -/
theorem subperiodSplit_indicatorFrozenDensity_eq (τ σ : Equiv.Perm (Fin b.particles)) (v : Interaction) (l : ℝ)
    (x y : Torus b.side) (hS : root ∈ S) (hF : root ∉ F)
    (z : SubperiodSplitRecord b root × (FrozenArm F → SubperiodSplitArm b)) :
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    (G.validRecords S F D.markPosition fill).indicator
        (fun q ↦ subperiodSplitHeat b root τ σ x y l r q.1 * subperiodSplitFrozenInteraction b root r fill τ σ v l q) z =
      (if subperiodSplitCommonValid b root r radius regularity clearance anchorCap visitorCap baseline fill S F z then
        subperiodSplitCommonHeat b root τ σ l r z.1 * subperiodSplitFrozenInteraction b root r fill τ σ v l z
      else 0) *
        (subperiodSplitRootHeat b root τ σ S r clearance 0 z.1 x *
          subperiodSplitRootHeat b root τ σ S r clearance 1 z.1 y) := by
  classical
  intro D G
  let V := G.validRecords S F D.markPosition fill
  have hv : z ∈ V ↔
      subperiodSplitCommonValid b root r radius regularity clearance anchorCap visitorCap baseline fill S F z ∧
        subperiodSplitRootClearance b root S clearance z.1 x ∧ subperiodSplitRootClearance b root S clearance z.1 y :=
    subperiodSplit_validRecords_iff_common b root r radius regularity clearance anchorCap visitorCap baseline fill x y hS hF z
  have hL : subperiodHalfAt z.1.2 0 = z.1.2.1 := rfl
  have hR : subperiodHalfAt z.1.2 1 = z.1.2.2 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
    rfl
  have hA : subperiodCanonicalAssignment τ σ 0 = τ := rfl
  have hB : subperiodCanonicalAssignment τ σ 1 = σ := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
    rfl
  change V.indicator
    (fun q ↦ subperiodSplitHeat b root τ σ x y l r q.1 * subperiodSplitFrozenInteraction b root r fill τ σ v l q) z = _
  unfold subperiodSplitRootHeat
  by_cases hc : subperiodSplitCommonValid b root r radius regularity clearance anchorCap visitorCap baseline fill S F z <;>
    by_cases hx : subperiodSplitRootClearance b root S clearance z.1 x <;>
    by_cases hy : subperiodSplitRootClearance b root S clearance z.1 y
  all_goals simp only [hc, hx, hy, and_true, and_false, ite_true, ite_false] at hv ⊢
  · rw [indicator_of_mem (hv.mpr trivial), subperiodSplitHeat_eq_common_mul, hL, hR, hA, hB]
    exact mul_right_comm _ _ _
  all_goals
    simp only [zero_mul, mul_zero]
    exact indicator_of_notMem (fun h ↦ hv.mp h) _

end
end BoseEinstein
