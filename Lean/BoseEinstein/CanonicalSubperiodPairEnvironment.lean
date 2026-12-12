import BoseEinstein.CanonicalSubperiodClosedEnvironment
import BoseEinstein.OpenArmCanonicalSubperiodClosedObservedNormalization
import BoseEinstein.OpenArmCanonicalSubperiodFixedPairNames

/-! # The canonical environment indexed by physical pairings -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "I" => Fin b.particles
local notation "Key[" D "]" => CanonicalRecordedAnchors D
local notation "rep[" D "," k "]" => canonicalRecordedAnchorRepresentative D k
local notation "Anchors[" D "," k "]" => CanonicalAvailableAnchors D (rep[D,k])
local notation "initialNames[" D "," k "]" => canonicalFreeAssignmentAnchorNames D (rep[D,k])
  (Subtype.mk (rep[D,k]) (fun _ _ ↦ rfl))

set_option maxHeartbeats 800000 in
/-- Each physical pairing has one copy of the selected measure per free-name
bijection. The multiplicity remains when the original names are forgotten. -/
theorem sum_canonicalSubperiodClosedSelectionMass_eq_pairingMass
    (hl : 0 < l) (q : ℝ) (F : Finset I) (s : RemainingArm F → Bool) :
    let D := subperiodSplitRecordedMarkSet b F s
    (∑ τ : Equiv.Perm I, ∑ σ : Equiv.Perm I, canonicalSubperiodClosedSelectionSummand b v l hr τ σ F
      radius regularity clearance anchorCap visitorCap baseline fill q s univ) =
      ∑ k : Key[D], ∑ k' : Key[D], ∑ π : Anchors[D,k] ≃ Anchors[D,k'],
        (Fintype.card (CanonicalFreeMarks D ≃ Anchors[D,k]) : ℝ≥0∞) *
          canonicalSubperiodFixedPairEndpointLaw b F (rep[D,k]) (rep[D,k']) s v l hr radius regularity
            clearance anchorCap visitorCap baseline fill q π (initialNames[D,k]) univ := by
  intro D
  let P (τ σ : Equiv.Perm I) := canonicalSubperiodClosedSelectionSummand b v l hr τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill q s
  change (∑ τ, ∑ σ, P τ σ univ) = _
  rw [sum_canonicalAssignments_by_recorded_free D (fun τ σ ↦ P τ σ univ)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  let τ := rep[D,k]
  let σ := rep[D,k']
  let C := canonicalFreeAssignmentPairNames D τ σ
  let e := (Equiv.prodCongr (canonicalFreeAssignmentEquiv D τ) (canonicalFreeAssignmentEquiv D σ)).trans C
  let B := canonicalSubperiodFixedPairEndpointLaw b F τ σ s v l hr radius regularity clearance
    anchorCap visitorCap baseline fill q
  let n₀ := initialNames[D,k]
  calc
    _ = ∑ x : Equiv.Perm (CanonicalFreeMarks D) × Equiv.Perm (CanonicalFreeMarks D),
        P (relinkCanonicalAssignment D τ x.1).val (relinkCanonicalAssignment D σ x.2).val univ :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ y : (Anchors[D,k] ≃ Anchors[D,k']) × (CanonicalFreeMarks D ≃ Anchors[D,k]),
        let ac := C.symm y
        P ac.1.val ac.2.val univ := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      have hMass (n : CanonicalFreeMarks D ≃ Anchors[D,k]) :
          P (C.symm (π, n)).1.val (C.symm (π, n)).2.val univ = B π n₀ univ := by
        let ac := C.symm (π, n)
        let ac₀ := C.symm (π, n₀)
        have he : (C ac).1 = (C ac₀).1 := by simp [ac, ac₀]
        have hLaw := map_canonicalSubperiodClosedSelectionSummand_eq_of_fixedPairing b F τ σ s v l hr
          radius regularity clearance anchorCap visitorCap baseline fill hl q ac.1 ac₀.1 ac.2 ac₀.2 he
        have h := congrArg (fun μ : Measure _ ↦ μ univ) hLaw
        change ((P ac.1.val ac.2.val).map (canonicalSubperiodPairedPositionReadout b F τ s ac.1)) univ =
          B π n₀ univ at h
        rwa [Measure.map_apply (measurable_canonicalSubperiodPairedPositionReadout b F τ s ac.1)
          MeasurableSet.univ, preimage_univ] at h
      simp only [hMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl

/-- The terminal frozen set and the selected arms. -/
abbrev CanonicalSubperiodSelection :=
  Σ F : (Finset.univ : Finset I).powerset, RemainingArm F.val → Bool

local notation "D[" h "]" => subperiodSplitRecordedMarkSet b (Subtype.val (Sigma.fst h)) (Sigma.snd h)

/-- A closed stratum after forgetting the independent free-name assignment. -/
abbrev CanonicalSubperiodPairStratum :=
  Σ h : CanonicalSubperiodSelection b,
    Σ k : Key[D[h]], Σ k' : Key[D[h]], Anchors[D[h],k] ≃ Anchors[D[h],k']

/-- The recorded live positions and the unnamed free positions indexed by
their actual incoming anchors. -/
abbrev CanonicalSubperiodPairFibre (j : CanonicalSubperiodPairStratum b) :=
  let h := j.1
  SubperiodFrozenMarkExterior b h.1.val ×
    ((CanonicalSubperiodRecordedLiveMark b h.1.val h.2 → Torus b.side) ×
      (Anchors[D[h],j.2.1] → Torus b.side))

/-- One copy of the selected law in physical coordinates. -/
def canonicalSubperiodPairFibreMeasure (q : ℝ) (j : CanonicalSubperiodPairStratum b) :
    Measure (CanonicalSubperiodPairFibre b j) :=
  let h := j.1
  let D := D[h]
  canonicalSubperiodFixedPairEndpointLaw b h.1.val (rep[D,j.2.1]) (rep[D,j.2.2.1]) h.2
    v l hr radius regularity clearance anchorCap visitorCap baseline fill q j.2.2.2 (initialNames[D,j.2.1])

/-- The original canonical normalization times the number of free-name
assignments represented by one physical stratum. -/
def canonicalSubperiodPairFibreWeight (T : Temperature) (j : CanonicalSubperiodPairStratum b) : ℝ≥0∞ :=
  canonicalSubperiodLiftedNormalization b v T *
    (Fintype.card (CanonicalFreeMarks D[j.1] ≃ Anchors[D[j.1],j.2.1]) : ℝ≥0∞)

local notation "P[" q "]" => canonicalSubperiodPairFibreMeasure b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill q
local notation "weight[" T "]" => canonicalSubperiodPairFibreWeight b v T

set_option maxHeartbeats 900000 in
/-- The complete physical pairing sum has the mass of the original
selected closed law, including its multiplicities and normalization. -/
theorem canonicalSubperiodPairEnvironment_mass_eq_closedSelectionMass (hl : 0 < l)
    (T : Temperature) (q : ℝ) :
    (∑ j : CanonicalSubperiodPairStratum b, weight[T] j * P[q] j univ) =
      canonicalSubperiodLiftedNormalization b v T *
        ∑ τ : Equiv.Perm I, ∑ σ : Equiv.Perm I,
          ∑ F : (Finset.univ : Finset I).powerset, ∑ s : RemainingArm F.val → Bool,
            canonicalSubperiodClosedSelectionSummand b v l hr τ σ F.val radius regularity clearance
              anchorCap visitorCap baseline fill q s univ := by
  let c := canonicalSubperiodLiftedNormalization b v T
  let A (τ σ : Equiv.Perm I) (h : CanonicalSubperiodSelection b) :=
    canonicalSubperiodClosedSelectionSummand b v l hr τ σ h.1.val radius regularity clearance
      anchorCap visitorCap baseline fill q h.2 univ
  calc
    _ = c * ∑ h : CanonicalSubperiodSelection b, ∑ τ : Equiv.Perm I, ∑ σ : Equiv.Perm I, A τ σ h := by
      simp only [canonicalSubperiodPairFibreWeight, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp only [Fintype.sum_sigma]
      exact (sum_canonicalSubperiodClosedSelectionMass_eq_pairingMass b v l hr radius regularity clearance
        anchorCap visitorCap baseline fill hl q h.1.val h.2).symm
    _ = c * ∑ τ : Equiv.Perm I, ∑ σ : Equiv.Perm I, ∑ h : CanonicalSubperiodSelection b, A τ σ h := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_sigma, A, c]

variable {A : CanonicalSubperiodPairStratum b → Type*} [∀ j, Fintype (A j)]
  {E : (Σ j, A j) → Type*} [∀ k, MeasurableSpace (E k)]

/-- First choose the physical pairing and cell stratum, then retain the recorded exterior. -/
def canonicalSubperiodPairMeasuredEnvironment (T : Temperature) (q : ℝ)
    (cell : ∀ j, CanonicalSubperiodPairFibre b j → A j)
    (read : ∀ k, CanonicalSubperiodPairFibre b k.1 → E k) : Measure (Σ k, E k) :=
  deletionSigmaEnvironment (fun k : Σ j, A j ↦ weight[T] k.1)
    (fun k : Σ j, A j ↦ deletionRefinedFibreMeasure (P[q] k.1) (cell k.1)
      (fun a ↦ read ⟨k.1, a⟩) k.2)

local notation "environment[" T "," q "]" => canonicalSubperiodPairMeasuredEnvironment b v l hr
  radius regularity clearance anchorCap visitorCap baseline fill T q

/-- A cell partition and a measurable readout preserve the full mass of the physical pairing law. -/
theorem canonicalSubperiodPairMeasuredEnvironment_univ (T : Temperature) (q : ℝ)
    (cell : ∀ j, CanonicalSubperiodPairFibre b j → A j)
    (read : ∀ k, CanonicalSubperiodPairFibre b k.1 → E k)
    (hCell : ∀ j a, MeasurableSet {x | cell j x = a}) (hRead : ∀ k, Measurable (read k)) :
    environment[T,q] cell read univ = ∑ j : CanonicalSubperiodPairStratum b, weight[T] j * P[q] j univ := by
  rw [canonicalSubperiodPairMeasuredEnvironment, deletionSigmaEnvironment_univ, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [← Finset.mul_sum]
  exact congrArg (weight[T] j * ·) (sum_deletionRefinedFibreMeasure_univ
    (P[q] j) (cell j) (fun a ↦ read ⟨j, a⟩) (hCell j) (fun a ↦ hRead ⟨j, a⟩))

set_option maxHeartbeats 1000000 in
/-- The observed diagonal deficit estimate makes the physical pairing
environment a probability measure, after any measurable cell refinement. -/
theorem isProbabilityMeasure_canonicalSubperiodPairMeasuredEnvironment
    (T : Temperature) (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hSplit : ∀ (τ σ : Equiv.Perm I) (F : Finset I) (root : I) (hRoot : root ∉ F) (x : Torus b.side),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x x)
    (cell : ∀ j, CanonicalSubperiodPairFibre b j → A j)
    (read : ∀ k, CanonicalSubperiodPairFibre b k.1 → E k)
    (hCell : ∀ j a, MeasurableSet {x | cell j x = a}) (hRead : ∀ k, Measurable (read k)) :
    IsProbabilityMeasure (environment[T,q] cell read) := by
  refine ⟨?_⟩
  rw [canonicalSubperiodPairMeasuredEnvironment_univ b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T q cell read hCell hRead,
    canonicalSubperiodPairEnvironment_mass_eq_closedSelectionMass b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl T q]
  exact canonicalSubperiodClosedSelectionMass_eq_one_of_splitDeficit b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T hl hElapsed hZ hRange hRad hε hq hq₁ hScale hqSmall hSplit

end
end BoseEinstein
