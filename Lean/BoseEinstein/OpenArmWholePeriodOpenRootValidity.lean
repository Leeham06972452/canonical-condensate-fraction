import BoseEinstein.OpenArmWholePeriodOpenSelectionLocality

/-! The common frozen history and separate endpoint clearances in the reopened branch. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private openRootRecordedSample openRootInitialArmBad_congr openRootLaterArmBad_congr
  from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (x y : Torus b.side)
variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
variable [Fintype s.Exterior]

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "D" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "G" => fun ξ ↦ s.openRootPhysicalFreezeGeometry t.root ξ r reg clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root
local notation "record" => fun ξ η z ↦ openRootRecordedSample s t ξ η fill z

set_option maxHeartbeats 1000000 in
private theorem openRootFrozenHistory_congr (z : Z) (n : ℕ) :
    ((D).context (record x y z)).rules.frozenAt F (record x y z).2 n =
      ((D).context (record 0 0 z)).rules.frozenAt F (record 0 0 z).2 n := by
  let p := record x y z
  let p' := record 0 0 z
  let C := (D).context p
  let C' := (D).context p'
  have hRec (i : s.Active) (hi : i ∈ F) : p.2 i = p'.2 i := by
    have hNe : i ≠ t.root := fun h ↦ t.root_unfrozen (h ▸ hi)
    funext d
    simp only [p, p', openRootRecordedSample, splitArmRecord, dite_eq_left hi,
      s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z i hNe d]
  change C.rules.frozenAt F p.2 n = C'.rules.frozenAt F p'.2 n
  induction n with
  | zero =>
    ext i
    change i ∈ C.rules.initial F p.2 ↔ i ∈ C'.rules.initial F p'.2
    rw [OpenArmFreezeRules.mem_initial, OpenArmFreezeRules.mem_initial]
    apply and_congr_right
    intro hi
    apply or_congr
    · change (∃ d, C.initialArmBad (p.2 i d)) ↔ (∃ d, C'.initialArmBad (p'.2 i d))
      rw [hRec i hi]
      exact exists_congr fun d ↦ openRootInitialArmBad_congr s t x y 0 0 r reg clearance cap visitors fill z (p'.2 i d)
    · apply exists_congr
      intro j
      apply and_congr_right
      intro hj
      rw [hRec i hi, hRec j hj]
      rfl
  | succ n ih =>
    let H := C.rules.frozenAt F p.2 n
    have hH : H ⊆ F := C.rules.frozenAt_subset F p.2 n
    ext i
    change i ∈ C.rules.step F p.2 H ↔ i ∈ C'.rules.step F p'.2 (C'.rules.frozenAt F p'.2 n)
    rw [← ih, OpenArmFreezeRules.mem_step, OpenArmFreezeRules.mem_step]
    apply or_congr Iff.rfl
    apply and_congr_right
    intro hi
    change (∃ d, C.laterArmBad (openArmFrozenPieceIds (D).layout H p.2)
      (openArmFrozenVertexIds (D).layout H p.2) i d (p.2 i d)) ↔
      (∃ d, C'.laterArmBad (openArmFrozenPieceIds (D).layout H p'.2)
        (openArmFrozenVertexIds (D).layout H p'.2) i d (p'.2 i d))
    rw [hRec i hi]
    exact exists_congr fun d ↦ openRootLaterArmBad_congr s t x y 0 0 r reg clearance cap visitors fill z H hH i d (p'.2 i d)

/-- The original freeze history replayed on the frozen names, with the
unobserved root pins fixed at arbitrary placeholders. -/
def openRootFrozenHistoryValid (z : Z) : Prop :=
  ((D).context (record 0 0 z)).rules.final F (record 0 0 z).2 = F

omit [Fintype s.Exterior] in
/-- Separation of all surviving bath marks from the other recorded and
surviving bath marks. -/
def openRootBathSeparated (z : Z) : Prop :=
  ∀ i : s.Active, i ≠ t.root → i ∉ F → ∀ j : s.Active, j ≠ t.root → j ≠ i → ∀ c d : Fin 2,
    clearance < torusDistance b.side (ends 0 0 z.1 i c) (ends 0 0 z.1 j d)

omit [Fintype s.Exterior] in
/-- The physical phase-zero exclusion at one proposed root position. -/
def openRootEndpointClearance (z : Z) (ξ : Torus b.side) : Prop :=
  ∀ j : s.Active, j ≠ t.root → ∀ d : Fin 2, clearance < torusDistance b.side ξ (ends 0 0 z.1 j d)

set_option maxHeartbeats 1200000 in
theorem openRootEndsSeparated_iff (z : Z) :
    ((D).context (record x y z)).EndsSeparated Finset.univ F (record x y z).2 (ends x y z.1) ↔
      s.openRootBathSeparated t clearance z ∧
      s.openRootEndpointClearance t clearance z x ∧ s.openRootEndpointClearance t clearance z y := by
  have hTerm (i j : s.Active) (c d : Fin 2) :
      ¬ ((D).context (record x y z)).markClose (ends x y z.1 i c)
        (if j ∈ F then ((record x y z).2 j d).2 else ends x y z.1 j d) ↔
      clearance < torusDistance b.side (ends x y z.1 i c) (ends x y z.1 j d) := by
    have hz : ((record x y z).2 j d).2 = ends x y z.1 j d := rfl
    rw [hz, ite_self]
    exact not_le
  simp only [OpenArmFreezeContext.EndsSeparated, hTerm, Finset.mem_univ, true_implies]
  have hRoot (d : Fin 2) : ends x y z.1 t.root d = if d = 0 then y else x := ite_eq_left rfl
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hF j hj hji c d
      simpa only [s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z i hi c,
        s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z j hj d] using h i hF j hji c d
    · intro j hj d
      have hp := h t.root t.root_unfrozen j hj 1 d
      rw [hRoot 1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z j hj d] at hp
      exact hp
    · intro j hj d
      have hp := h t.root t.root_unfrozen j hj 0 d
      rw [hRoot 0, ite_eq_left rfl, s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z j hj d] at hp
      exact hp
  · rintro ⟨hb, hx, hy⟩ i hF j hji c d
    by_cases hi : i = t.root
    · subst i
      rw [s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z j hji d, hRoot c]
      split
      · exact hy j hji d
      · exact hx j hji d
    by_cases hj : j = t.root
    · subst j
      rw [s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z i hi c, hRoot d, torusDistance_comm]
      split
      · exact hy i hi c
      · exact hx i hi c
    rw [s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z i hi c,
      s.openRootPhysicalFreezeEnds_congr_nonroot t x y 0 0 z j hj d]
    exact hb i hi hF j hj hji c d

/-- The physical record passes exactly the common bath and history
tests and the two separate phase-zero clearances. -/
theorem openRootValidRecords_iff (z : Z) :
    z ∈ (G x).validRecords Finset.univ F (ends x y) fill ↔
      (s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z ∧ s.openRootBathSeparated t clearance z) ∧
      s.openRootEndpointClearance t clearance z x ∧ s.openRootEndpointClearance t clearance z y := by
  change (((D).context (record x y z)).rules.final F (record x y z).2 = F ∧
    ((D).context (record x y z)).EndsSeparated Finset.univ F (record x y z).2 (ends x y z.1)) ↔ _
  unfold OpenArmFreezeRules.final openRootFrozenHistoryValid
  rw [openRootFrozenHistory_congr s t x y r reg clearance cap visitors fill z,
    s.openRootEndsSeparated_iff t x y r reg clearance cap visitors fill z, and_assoc]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
