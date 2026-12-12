import BoseEinstein.WarmTransportGraphEditProduct
import BoseEinstein.WarmTransportDeletionDensity

/-! The physical edited clearance splits into fixed, one-position and pair tests. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen

/-- Read the common phase-zero position of a mark, including the proposed
diagonal position of the distinguished mark. -/
def warmTransportDiagonalPosition (ξ : Torus b.side) (z : Z) (i : s.Active) : Torus b.side :=
  s.openRootPhysicalFreezeEnds t.root ξ ξ z.1 i 0

theorem warmTransportDiagonalPosition_edit (G : Finset s.Active) (hRoot : t.root ∉ G)
    (x : G → Torus b.side) (ξ : Torus b.side) (z : Z) (i : s.Active) :
    s.warmTransportDiagonalPosition t ξ (s.warmTransportEditRemainder t G x z) i =
      if hi : i ∈ G then x ⟨i, hi⟩ else s.warmTransportDiagonalPosition t ξ z i := by
  unfold warmTransportDiagonalPosition
  by_cases hi : i ∈ G
  · have hn : i ≠ t.root := fun h ↦ hRoot (h ▸ hi)
    rw [dite_eq_left hi, openRootPhysicalFreezeEnds, ite_eq_right hn]
    let a := s.freezeArmIndex (i, (0 : Fin 2))
    let p := (s.splitRootExposed t.root).symm (ξ, z.1.1)
    change (s.freezePins a ((s.splitRootExposed t.root).symm
      (ξ, (s.warmTransportEditRemainder t G x z).1.1))).2 0 = _
    rw [s.insertRootExposed_warmTransportEditRemainder t G x hRoot, s.freezePins_eq_exposed]
    change s.warmSeamEditExposed G x p _ = x ⟨i, hi⟩
    exact s.warmSeamEditExposed_at_mark G x p ⟨i, hi⟩
  · rw [dite_eq_right hi]
    exact s.openRootPhysicalFreezeEnds_warmTransportEditRemainder_of_notMem t G x hRoot ξ ξ z i hi 0

theorem openRootDiagonalSeparation_iff (clearance : ℝ) (ξ : Torus b.side) (z : Z) :
    (s.openRootBathSeparated t clearance z ∧ s.openRootEndpointClearance t clearance z ξ) ↔
      ∀ i ∉ t.frozen, ∀ j ≠ i, clearance < torusDistance b.side
        (s.warmTransportDiagonalPosition t ξ z i) (s.warmTransportDiagonalPosition t ξ z j) := by
  let pos := s.warmTransportDiagonalPosition t ξ z
  have hRoot : pos t.root = ξ := by simp [pos, warmTransportDiagonalPosition, openRootPhysicalFreezeEnds]
  have hOff (i : s.Active) (hi : i ≠ t.root) (d : Fin 2) :
      s.openRootPhysicalFreezeEnds t.root 0 0 z.1 i d = pos i := by
    rw [s.openRootPhysicalFreezeEnds_congr_nonroot t 0 0 ξ ξ z i hi d,
      s.openRootPhysicalFreezeEnds_diagonal_shared t ξ z i d]
    rfl
  constructor
  · rintro ⟨hBath, hEndpoint⟩ i hi j hji
    by_cases hir : i = t.root
    · subst i
      change clearance < torusDistance b.side (pos t.root) (pos j)
      rw [hRoot, ← hOff j hji 0]
      exact hEndpoint j hji 0
    by_cases hjr : j = t.root
    · subst j
      change clearance < torusDistance b.side (pos i) (pos t.root)
      rw [hRoot, torusDistance_comm, ← hOff i hir 0]
      exact hEndpoint i hir 0
    simpa only [hOff i hir 0, hOff j hjr 0] using hBath i hir hi j hjr hji 0 0
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hir hi j hjr hji c d
      rw [hOff i hir c, hOff j hjr d]
      exact h i hi j hji
    · intro j hj d
      rw [hOff j hj d, ← hRoot]
      exact h t.root t.root_unfrozen j hj

set_option maxHeartbeats 700000 in
/-- Every physical distance constraint in the edited diagonal is either
fixed by the observed record, an exclusion of one proposed position by a
fixed mark, or a mutual exclusion between two proposed positions. -/
theorem openRootDiagonalSeparation_edit_iff (G : Finset s.Active) (hRoot : t.root ∉ G)
    (hFrozen : Disjoint G t.frozen) (x : G → Torus b.side) (ξ : Torus b.side) (z : Z) (clearance : ℝ) :
    let edited := s.warmTransportEditRemainder t G x z
    let pos := s.warmTransportDiagonalPosition t ξ z
    (s.openRootBathSeparated t clearance edited ∧ s.openRootEndpointClearance t clearance edited ξ) ↔
      (∀ i ∉ G, i ∉ t.frozen → ∀ j ∉ G, j ≠ i → clearance < torusDistance b.side (pos i) (pos j)) ∧
      (∀ i : G, ∀ j ∉ G, clearance < torusDistance b.side (x i) (pos j)) ∧
      (∀ i j : G, i ≠ j → clearance < torusDistance b.side (x i) (x j)) := by
  intro edited pos
  let p := s.warmTransportDiagonalPosition t ξ edited
  have hIn (i : G) : p i.val = x i := by
    change s.warmTransportDiagonalPosition t ξ (s.warmTransportEditRemainder t G x z) i.val = _
    rw [s.warmTransportDiagonalPosition_edit t G hRoot x ξ z i.val, dite_eq_left i.property]
  have hOut (i : s.Active) (hi : i ∉ G) : p i = pos i := by
    change s.warmTransportDiagonalPosition t ξ (s.warmTransportEditRemainder t G x z) i = _
    rw [s.warmTransportDiagonalPosition_edit t G hRoot x ξ z i, dite_eq_right hi]
  rw [s.openRootDiagonalSeparation_iff t clearance ξ edited]
  change (∀ i ∉ t.frozen, ∀ j ≠ i, clearance < torusDistance b.side (p i) (p j)) ↔ _
  have hThaw (i : G) : i.val ∉ t.frozen := fun hi ↦ Finset.disjoint_left.mp hFrozen i.property hi
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hiF j hj hji
      simpa only [hOut i hi, hOut j hj] using h i hiF j hji
    · intro i j hj
      have hji : j ≠ i.val := fun he ↦ hj (he.symm ▸ i.property)
      simpa only [hIn i, hOut j hj] using h i.val (hThaw i) j hji
    · intro i j hne
      have hji : j.val ≠ i.val := fun he ↦ hne (Subtype.ext he.symm)
      simpa only [hIn i, hIn j] using h i.val (hThaw i) j.val hji
  · rintro ⟨hFixed, hUnary, hPair⟩ i hiF j hji
    by_cases hi : i ∈ G <;> by_cases hj : j ∈ G
    · rw [hIn ⟨i, hi⟩, hIn ⟨j, hj⟩]
      exact hPair ⟨i, hi⟩ ⟨j, hj⟩ (fun he ↦ hji (congrArg Subtype.val he.symm))
    · rw [hIn ⟨i, hi⟩, hOut j hj]
      exact hUnary ⟨i, hi⟩ j hj
    · rw [hOut i hi, hIn ⟨j, hj⟩, torusDistance_comm]
      exact hUnary ⟨j, hj⟩ i hi
    · rw [hOut i hi, hOut j hj]
      exact hFixed i hi hiF j hj hji

end
end BoseEinstein.OpenArmWholePeriodStitch
