import BoseEinstein.DeletionTransportSigmaEnvironment
import BoseEinstein.OpenArmCanonicalSubperiodClosedNormalization

/-! # Normalizing the measured refinements of the closed subperiod law -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box)

/-- The two original permutations, the terminal frozen labels, and the selection. -/
abbrev CanonicalSubperiodSelectedStratum :=
  (Equiv.Perm (Fin b.particles) × Equiv.Perm (Fin b.particles)) ×
    (Σ F : Finset.powerset (Finset.univ : Finset (Fin b.particles)), RemainingArm F.val → Bool)

/-- The physical positions and frozen exterior in the selected closed slice. -/
abbrev CanonicalSubperiodSelectedFibre (j : CanonicalSubperiodSelectedStratum b) :=
  SubperiodFrozenMarkExterior b j.2.1.val × UnfrozenMarkPositions b j.2.1.val

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

/-- The unnormalized measure on one selected stratum of the actual closed law. -/
def canonicalSubperiodSelectedFibreMeasure (q : ℝ) (j : CanonicalSubperiodSelectedStratum b) :
    Measure (CanonicalSubperiodSelectedFibre b j) :=
  canonicalSubperiodClosedSelectionSummand b v l hr j.1.1 j.1.2 j.2.1.val radius regularity
    clearance anchorCap visitorCap baseline fill q j.2.2

local notation "P[" q "]" => canonicalSubperiodSelectedFibreMeasure b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill q
local notation "G" => (canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap)
local notation "terminal" F => Set.ofPred (fun p ↦
  OpenArmDynamicFreezeGeometry.terminalSet (OpenArmSubperiodFreezeData.dynamicGeometry G baseline)
    Finset.univ (OpenArmSubperiodFreezeData.markPosition G) p = F)

/-- A finite measured refinement with the exact selected slice masses has
unit total mass. The refined environment can expose different coordinates in
different strata, since only the measured marginals' masses enter this step. -/
theorem isProbabilityMeasure_canonicalSubperiodRefinedEnvironment
    (T : Temperature) (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (q : ℝ)
    (hSlice : ∀ (τ σ : Equiv.Perm (Fin b.particles))
      (F : Finset.powerset (Finset.univ : Finset (Fin b.particles))),
      (∑ s : RemainingArm F.val → Bool, P[q] ((τ, σ), ⟨F, s⟩) univ) =
        canonicalSubperiodLiftedBranchMeasure b v l hr τ σ (terminal F.val))
    {A : CanonicalSubperiodSelectedStratum b → Type*} [∀ j, Fintype (A j)]
    {E : (Σ j, A j) → Type*} [∀ k, MeasurableSpace (E k)]
    (ν : ∀ k, Measure (E k)) (hMass : ∀ j, (∑ a : A j, ν ⟨j, a⟩ univ) = P[q] j univ) :
    IsProbabilityMeasure
      (deletionSigmaEnvironment (fun _ ↦ canonicalSubperiodLiftedNormalization b v T) ν) := by
  apply isProbabilityMeasure_deletionSigmaEnvironment
  rw [← Finset.mul_sum, Fintype.sum_sigma]
  simp_rw [hMass]
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
  exact canonicalSubperiodClosedSelectionMass_eq_one_of_sliceMass b v l hr radius regularity
    clearance anchorCap visitorCap baseline fill T hl hElapsed hZ q hSlice

/-- A measurable cell partition and a measurable readout give a normalized
environment for the selected closed law. -/
theorem isProbabilityMeasure_canonicalSubperiodMeasuredEnvironment
    (T : Temperature) (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (q : ℝ)
    (hSlice : ∀ (τ σ : Equiv.Perm (Fin b.particles))
      (F : Finset.powerset (Finset.univ : Finset (Fin b.particles))),
      (∑ s : RemainingArm F.val → Bool, P[q] ((τ, σ), ⟨F, s⟩) univ) =
        canonicalSubperiodLiftedBranchMeasure b v l hr τ σ (terminal F.val))
    {A : CanonicalSubperiodSelectedStratum b → Type*} [∀ j, Fintype (A j)]
    {E : (Σ j, A j) → Type*} [∀ k, MeasurableSpace (E k)]
    (cell : ∀ j, CanonicalSubperiodSelectedFibre b j → A j)
    (read : ∀ k, CanonicalSubperiodSelectedFibre b k.1 → E k)
    (hCell : ∀ j a, MeasurableSet {x | cell j x = a}) (hRead : ∀ k, Measurable (read k)) :
    IsProbabilityMeasure (deletionSigmaEnvironment (fun _ ↦ canonicalSubperiodLiftedNormalization b v T)
      (fun k : Σ j, A j ↦ deletionRefinedFibreMeasure (P[q] k.1) (cell k.1)
        (fun a ↦ read ⟨k.1, a⟩) k.2)) := by
  apply isProbabilityMeasure_canonicalSubperiodRefinedEnvironment b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T hl hElapsed hZ q hSlice
  intro j
  exact sum_deletionRefinedFibreMeasure_univ (P[q] j) (cell j) (fun a ↦ read ⟨j, a⟩)
    (hCell j) (fun a ↦ hRead ⟨j, a⟩)

end
end BoseEinstein
