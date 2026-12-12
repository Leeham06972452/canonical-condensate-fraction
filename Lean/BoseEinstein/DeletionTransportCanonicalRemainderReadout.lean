import BoseEinstein.DeletionTransportRetainedRemainderLaw
import BoseEinstein.OpenArmCanonicalSubperiodFixedPairMeasure
import BoseEinstein.OpenArmCanonicalSubperiodTaggedDeletion
import BoseEinstein.OpenArmDeletedFreeName

/-! # Canonical tagged readout after deletion in paired coordinates -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open private rootMarkIndex remainingBathIndex from BoseEinstein.OpenArmCanonicalSubperiodDeletionProjection
open private measurable_subperiodRemainder_mk from BoseEinstein.OpenArmCanonicalSubperiodRemainderMeasure

noncomputable section

variable (b : Box) (t : SubperiodRemainderTag b)

local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b t.frozen
local notation "U" => UnfrozenMarkPositions b t.frozen
local notation "D" => subperiodSplitRecordedMarkSet b t.frozen t.selection
local notation "Free" => CanonicalFreeMarks D
local notation "Left" => CanonicalAvailableAnchors D t.leftAssignment
local notation "Fixed" => CanonicalSubperiodRecordedLiveMark b t.frozen t.selection
local notation "Bath" => UnfrozenBathPositions b (Sigma.fst t) t.frozen
local notation "Paired" => Obs × ((Fixed → Pos) × (Left → Pos))

/-- The root has a free name on the exact canonical remainder tag. -/
def canonicalSubperiodFreeRoot : Free :=
  ⟨t.1, (Finset.mem_filter.mp t.2.2.1.property).2⟩

local notation "root" => canonicalSubperiodFreeRoot b t

/-- After deleting the distinguished pair, assign its surviving positions
their remaining names and keep the recorded positions and their tag. -/
def canonicalSubperiodReadoutDeletedPair (i : Left)
    (n : {m : Free // m ≠ root} ≃ {a : Left // a ≠ i})
    (p : Obs × ((Fixed → Pos) × ({a : Left // a ≠ i} → Pos))) : SubperiodRemainder b :=
  ⟨t, p.1, fun j : {j : Fin b.particles // j ∉ t.frozen ∧ j ≠ t.1} ↦
    if h : j.val ∈ D then
      p.2.1 ⟨⟨j, j.property.1⟩, h⟩
    else
      p.2.2 (n ⟨⟨j, h⟩, fun he ↦ j.property.2 (congrArg Subtype.val he)⟩)⟩

theorem measurable_canonicalSubperiodReadoutDeletedPair (i : Left)
    (n : {m : Free // m ≠ root} ≃ {a : Left // a ≠ i}) :
    Measurable (canonicalSubperiodReadoutDeletedPair b t i n) := by
  apply (measurable_subperiodRemainder_mk b t).comp
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro j
  by_cases hj : j.val ∈ D
  · simp only [dite_eq_left hj]
    exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · simp only [dite_eq_right hj]
    exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

/-- Changing the indexing of the surviving physical pairs leaves the
canonical tagged remainder unchanged when the same names follow the pairs. -/
theorem canonicalSubperiodReadoutDeletedPair_reindex (i i' : Left)
    (e : {a : Left // a ≠ i} ≃ {a : Left // a ≠ i'})
    (n : {m : Free // m ≠ root} ≃ {a : Left // a ≠ i})
    (z : Obs) (f : Fixed → Pos) (u : {a : Left // a ≠ i} → Pos)
    (u' : {a : Left // a ≠ i'} → Pos) (h : ∀ a, u' (e a) = u a) :
    canonicalSubperiodReadoutDeletedPair b t i n (z, f, u) =
      canonicalSubperiodReadoutDeletedPair b t i' (n.trans e) (z, f, u') := by
  apply congrArg (Sigma.mk t)
  refine Prod.ext rfl ?_
  funext j
  by_cases hj : j.val ∈ D
  · simp only [dite_eq_left hj]
  · simp only [dite_eq_right hj, Equiv.trans_apply, h]

/-- A bijection of the surviving physical pair labels preserves the sum
over all possible remaining name assignments on the exact common tags. -/
theorem sum_canonicalSubperiodReadoutDeletedPair_reindex (i i' : Left)
    (e : {a : Left // a ≠ i} ≃ {a : Left // a ≠ i'})
    (z : Obs) (f : Fixed → Pos) (u : {a : Left // a ≠ i} → Pos)
    (u' : {a : Left // a ≠ i'} → Pos) (h : ∀ a, u' (e a) = u a)
    (test : SubperiodRemainder b → ℝ) :
    (∑ n : {m : Free // m ≠ root} ≃ {a : Left // a ≠ i},
      test (canonicalSubperiodReadoutDeletedPair b t i n (z, f, u))) =
      ∑ n : {m : Free // m ≠ root} ≃ {a : Left // a ≠ i'},
        test (canonicalSubperiodReadoutDeletedPair b t i' n (z, f, u')) := by
  let rename := Equiv.equivCongr (Equiv.refl {m : Free // m ≠ root}) e
  rw [← rename.sum_comp (fun n ↦ test (canonicalSubperiodReadoutDeletedPair b t i' n (z, f, u')))]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg test
    (canonicalSubperiodReadoutDeletedPair_reindex b t i i' e n z f u u' h)

local notation "names[" a "]" => canonicalFreeAssignmentAnchorNames D t.leftAssignment a
local notation "initial[" a "]" => names[a] root
local notation "namedSplit" =>
  splitCanonicalSubperiodRootBath b (Sigma.fst t) t.frozen t.root_not_mem_frozen
local notation "pairReadout[" a "]" => canonicalSubperiodPairedPositionReadout b t.frozen t.leftAssignment t.selection a

/-- The terminal test for the canonical named root is the test for its
physical pair in the paired readout. -/
theorem canonicalSubperiodPairedPositionReadout_root (a : CanonicalAssignmentFibre D t.leftAssignment)
    (p : Obs × U) :
    (pairReadout[a] p).2.2 initial[a] = p.2 ⟨t.1, t.root_not_mem_frozen⟩ := by
  dsimp only [canonicalSubperiodPairedPositionReadout]
  exact congrArg p.2 (Subtype.ext
    (congrArg (fun m : Free ↦ m.val) (Equiv.symm_apply_apply names[a] root)))

/-- Deleting the canonical named root commutes with converting to physical
pair coordinates, deleting that pair, and assigning the remaining names. -/
theorem canonicalSubperiodReadoutDeletedPair_eq (a : CanonicalAssignmentFibre D t.leftAssignment)
    (p : Obs × U) :
    let n := openArmNameComplement root initial[a] ⟨names[a], Equiv.symm_apply_apply names[a] root⟩
    let u := pairReadout[a] p
    canonicalSubperiodReadoutDeletedPair b t initial[a] n
      (u.1, u.2.1, deletionRetainedRemainder initial[a] u.2.2) =
      ⟨t, (namedSplit p).1⟩ := by
  intro n u
  apply congrArg (Sigma.mk t)
  refine Prod.ext rfl ?_
  funext j
  have hNamed : (namedSplit p).1.2 j = p.2 ⟨j, j.property.1⟩ := rfl
  change (canonicalSubperiodReadoutDeletedPair b t initial[a] n
    (u.1, u.2.1, deletionRetainedRemainder initial[a] u.2.2)).2.2 j = _
  rw [hNamed]
  by_cases hj : j.val ∈ D
  · simp only [canonicalSubperiodReadoutDeletedPair, dite_eq_left hj]
    rfl
  · simp only [canonicalSubperiodReadoutDeletedPair, dite_eq_right hj, deletionRetainedRemainder,
      u, canonicalSubperiodPairedPositionReadout]
    have hName (i : {m : Free // m ≠ root}) : (n i).val = names[a] i.val := rfl
    simp only [hName]
    exact congrArg p.2 (Subtype.ext
      (congrArg (fun m : Free ↦ m.val) (Equiv.symm_apply_apply names[a] (⟨j, hj⟩ : Free))))

/-- A measurable terminal restriction and the actual tagged root-deletion
pushforward can both be carried out in the retained physical pair array. -/
theorem map_canonicalSubperiodPairedPositionReadout_deleteRoot
    (a : CanonicalAssignmentFibre D t.leftAssignment)
    (P : Measure (Obs × U)) (Q : Set Pos) (hQ : MeasurableSet Q) :
    let n := openArmNameComplement root initial[a] ⟨names[a], Equiv.symm_apply_apply names[a] root⟩
    let e := fun u : Paired ↦ canonicalSubperiodReadoutDeletedPair b t initial[a] n
      (u.1, u.2.1, deletionRetainedRemainder initial[a] u.2.2)
    ((P.map pairReadout[a]).restrict {u | u.2.2 initial[a] ∈ Q}).map e =
      (P.restrict {p | p.2 ⟨t.1, t.root_not_mem_frozen⟩ ∈ Q}).map
        (fun p ↦ (⟨t, (namedSplit p).1⟩ : SubperiodRemainder b)) := by
  intro n e
  have hRead : Measurable pairReadout[a] :=
    measurable_canonicalSubperiodPairedPositionReadout b t.frozen t.leftAssignment t.selection a
  have hMark : MeasurableSet {u : Paired | u.2.2 initial[a] ∈ Q} :=
    ((measurable_pi_apply initial[a]).comp (measurable_snd.comp measurable_snd)) hQ
  have hE : Measurable e :=
    (measurable_canonicalSubperiodReadoutDeletedPair b t initial[a] n).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_deletionRetainedRemainder initial[a]).comp (measurable_snd.comp measurable_snd))))
  rw [Measure.restrict_map hRead hMark, Measure.map_map hE hRead]
  have hEvent : pairReadout[a] ⁻¹' {u : Paired | u.2.2 initial[a] ∈ Q} =
      {p | p.2 ⟨t.1, t.root_not_mem_frozen⟩ ∈ Q} := by
    ext p
    exact Iff.of_eq (congrArg (fun x ↦ x ∈ Q) (canonicalSubperiodPairedPositionReadout_root b t a p))
  have hReadout : e ∘ pairReadout[a] = fun p ↦ (⟨t, (namedSplit p).1⟩ : SubperiodRemainder b) :=
    funext (canonicalSubperiodReadoutDeletedPair_eq b t a)
  rw [hEvent, hReadout]

end
end BoseEinstein
