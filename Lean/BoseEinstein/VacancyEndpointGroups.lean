import BoseEinstein.FreePinnedGroupLaw
import BoseEinstein.VacancyPathRegularity

/-!
# Endpoint partitions into separated vacancy groups
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

/-- A label belongs to the unique group whose ball contains its
midpoint position, or to the exterior if no such ball contains it. -/
def vacancyEndpointAssignmentRegion (b : Box) {I : Type*} (z : I → Torus b.side)
    (R : ℝ) (g : Fin b.particles → Option I) : Set (Configuration b) :=
  {X | ∀ j i, torusDistance b.side (z i) (X j) ≤ 2 * R ↔ g j = some i}

set_option maxHeartbeats 850000 in
theorem measurableSet_vacancyEndpointAssignmentRegion (b : Box) {I : Type*} [Fintype I]
    (z : I → Torus b.side) (R : ℝ) (g : Fin b.particles → Option I) :
    MeasurableSet (vacancyEndpointAssignmentRegion b z R g) := by
  let A (j : Fin b.particles) (i : I) := {X : Configuration b | torusDistance b.side (z i) (X j) ≤ 2 * R}
  have hA (j : Fin b.particles) (i : I) : MeasurableSet (A j i) :=
    measurableSet_le ((measurable_torusDistance_at b.side (z i)).comp (measurable_pi_apply j)) measurable_const
  classical
  have hEq : vacancyEndpointAssignmentRegion b z R g =
      ⋂ j, ⋂ i, if g j = some i then A j i else (A j i)ᶜ := by
    ext X
    change (∀ j i, torusDistance b.side (z i) (X j) ≤ 2 * R ↔ g j = some i) ↔ _
    simp only [mem_iInter]
    refine forall_congr' (fun j ↦ forall_congr' (fun i ↦ ?_))
    by_cases h : g j = some i <;> simp [A, h]
  rw [hEq]
  refine MeasurableSet.iInter (fun j ↦ MeasurableSet.iInter (fun i ↦ ?_))
  by_cases h : g j = some i
  · rw [ite_eq_left h]
    exact hA j i
  · rw [ite_eq_right h]
    exact (hA j i).compl

set_option maxHeartbeats 1000000 in
theorem existsUnique_vacancyEndpointAssignment (b : Box) {I : Type*}
    (z : I → Torus b.side) (R : ℝ)
    (hSep : ∀ i j, i ≠ j → 4 * R < torusDistance b.side (z i) (z j))
    (X : Configuration b) :
    ∃! g, X ∈ vacancyEndpointAssignmentRegion b z R g := by
  classical
  let near (j : Fin b.particles) (i : I) := torusDistance b.side (z i) (X j) ≤ 2 * R
  have hUnique (j : Fin b.particles) {i k : I} (hi : near j i) (hk : near j k) : i = k := by
    by_contra h
    have hTri := torusDistance_triangle b.side (z i) (X j) (z k)
    rw [torusDistance_comm b.side (X j) (z k)] at hTri
    change torusDistance b.side (z i) (X j) ≤ 2 * R at hi
    change torusDistance b.side (z k) (X j) ≤ 2 * R at hk
    linarith [hSep i k h]
  let g (j : Fin b.particles) :=
    if h : ∃ i, near j i then some (Classical.choose h) else none
  have hg : X ∈ vacancyEndpointAssignmentRegion b z R g := by
    intro j i
    change near j i ↔ g j = some i
    by_cases h : ∃ l, near j l
    · have hgEq : g j = some (Classical.choose h) := by simp [g, h]
      rw [hgEq, Option.some.injEq]
      exact ⟨fun hi ↦ hUnique j (Classical.choose_spec h) hi,
        fun hi ↦ hi ▸ Classical.choose_spec h⟩
    · have hNone : g j = none := by simp [g, h]
      rw [hNone]
      exact ⟨fun hi ↦ (h ⟨i, hi⟩).elim, fun he ↦ by cases he⟩
  refine ⟨g, hg, fun f hf ↦ ?_⟩
  funext j
  cases hfj : f j with
  | none =>
    cases hgj : g j with
    | none => rfl
    | some i =>
      have h : (none : Option I) = some i := hfj.symm.trans ((hf j i).mp ((hg j i).mpr hgj))
      cases h
  | some i => exact ((hg j i).mp ((hf j i).mpr hfj)).symm

/-- Enumerate the labels in one group of an endpoint assignment. -/
def vacancyGroupLabelCount {N : ℕ} {I : Type*} (g : Fin N → Option I) (i : Option I) : ℕ := by
  classical
  exact Fintype.card {j : Fin N // g j = i}

/-- The disjoint union of enumerated groups is the original label set. -/
def vacancyGroupLabelEquiv {N : ℕ} {I : Type*} (g : Fin N → Option I) :
    (Σ i, Fin (vacancyGroupLabelCount g i)) ≃ Fin N := by
  classical
  exact (Equiv.sigmaCongrRight (fun i ↦ (Fintype.equivFin {j : Fin N // g j = i}).symm)).trans
    (Equiv.sigmaFiberEquiv g)

theorem vacancyGroupLabelEquiv_assignment {N : ℕ} {I : Type*} (g : Fin N → Option I)
    (i : Option I) (j : Fin (vacancyGroupLabelCount g i)) :
    g (vacancyGroupLabelEquiv g ⟨i, j⟩) = i := by
  classical
  exact ((Fintype.equivFin {j : Fin N // g j = i}).symm j).property

end
end BoseEinstein
