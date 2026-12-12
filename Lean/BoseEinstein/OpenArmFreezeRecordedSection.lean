import BoseEinstein.OpenArmFreezeRecordLaw
import BoseEinstein.OpenArmIterativeFreezeTests

/-! # Sections of the terminal freezing event -/

namespace BoseEinstein.OpenArmFreezeContext

open Classical Set

noncomputable section

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]

/-- The two arms at each label in the proposed frozen set. -/
abbrev FrozenArm (F : Finset I) := {j : I × Fin 2 // j.1 ∈ F}

/-- The two arms at each label outside the proposed frozen set. -/
abbrev RemainingArm (F : Finset I) := {j : I × Fin 2 // j.1 ∉ F}

/-- Insert the frozen and remaining path coordinates at the known endpoints. -/
def splitArmRecord (F : Finset I) (ends : I → Fin 2 → X)
    (z : FrozenArm F → A) (y : RemainingArm F → A) (i : I) (s : Fin 2) : A × X :=
  ((if hi : i ∈ F then z ⟨(i, s), hi⟩ else y ⟨(i, s), hi⟩), ends i s)

theorem splitArmRecord_agrees_frozen (F : Finset I) (ends : I → Fin 2 → X)
    (z : FrozenArm F → A) (y y' : RemainingArm F → A) (i : I) (hi : i ∈ F) :
    splitArmRecord F ends z y i = splitArmRecord F ends z y' i := by
  funext s
  simp [splitArmRecord, hi]

variable (C : OpenArmFreezeContext I A X P V)

/-- The frozen paths must reconstruct their terminal set, and the fixed
endpoints must satisfy the separation tests against the recorded data. -/
def recordedSectionValid (S F : Finset I) (ends : I → Fin 2 → X) (fill : A) : Set (FrozenArm F → A) :=
  {z | let d := splitArmRecord F ends z (fun _ ↦ fill)
       C.rules.final F d = F ∧ C.EndsSeparated S F d ends}

/-- The tests of one surviving arm use only its own path, its endpoint,
and the frozen data. A coordinate outside the eligible list is unrestricted. -/
def recordedSectionArmAllowed (S F : Finset I) (ends : I → Fin 2 → X) (fill : A)
    (z : FrozenArm F → A) (j : RemainingArm F) : Set A :=
  {a | j.val.1 ∈ S → C.ArmPass F (splitArmRecord F ends z (fun _ ↦ fill)) j.val.1 j.val.2
    (a, ends j.val.1 j.val.2)}

/-- The slice of the actual freezing event over a proposed record is exactly
the product of the permitted surviving path sets when the record is valid. -/
theorem final_splitArmRecord_iff {S F : Finset I} (hFS : F ⊆ S) (ends : I → Fin 2 → X) (fill : A)
    (z : FrozenArm F → A) (y : RemainingArm F → A) :
    C.rules.final S (splitArmRecord F ends z y) = F ↔
      z ∈ C.recordedSectionValid S F ends fill ∧ y ∈ univ.pi (C.recordedSectionArmAllowed S F ends fill z) := by
  let d := splitArmRecord F ends z y
  let d₀ := splitArmRecord F ends z (fun _ ↦ fill)
  have hSame (i : I) (hi : i ∈ F) : d i = d₀ i := splitArmRecord_agrees_frozen F ends z _ _ i hi
  have hFinal : C.rules.final F d = C.rules.final F d₀ := C.rules.frozenAt_congr_records hSame F.card
  have hSep : C.EndsSeparated S F d₀ ends ↔ ∀ i ∈ S, i ∉ F → ∀ j ∈ S, j ≠ i →
      ¬ C.rules.close i (d i) j (d j) := by
    have hEnd (i : I) (s : Fin 2) : (d i s).2 = ends i s := rfl
    have hEnd₀ (i : I) (s : Fin 2) : (d₀ i s).2 = ends i s := rfl
    simp only [EndsSeparated, rules, not_exists, hEnd, hEnd₀, ite_self]
  have hLocal (i : I) : (∀ s, C.ArmPass F d₀ i s (d i s)) ↔
      ¬ C.rules.initialBad i (d i) ∧ ¬ C.rules.laterBad d F i (d i) := by
    rw [C.rules.laterBad_congr hSame]
    simp only [ArmPass, rules, not_exists, forall_and]
  have hAllowed (j : RemainingArm F) : y j ∈ C.recordedSectionArmAllowed S F ends fill z j ↔
      j.val.1 ∈ S → C.ArmPass F d₀ j.val.1 j.val.2 (d j.val.1 j.val.2) := by
    simp only [recordedSectionArmAllowed, mem_ofPred_eq, d, d₀, splitArmRecord, dite_eq_right j.property]
  change C.rules.final S d = F ↔ _
  rw [C.rules.final_eq_iff_final_on_frozen hFS, hFinal]
  change C.rules.final F d₀ = F ∧ C.rules.SurvivorsPass S F d ↔
      (C.rules.final F d₀ = F ∧ C.EndsSeparated S F d₀ ends) ∧
        y ∈ univ.pi (C.recordedSectionArmAllowed S F ends fill z)
  rw [hSep, mem_univ_pi]
  simp only [hAllowed]
  constructor
  · rintro ⟨hF, hPass⟩
    refine ⟨⟨hF, fun i hi hNF ↦ (hPass i hi hNF).2.1⟩, fun j hj ↦ ?_⟩
    obtain ⟨hInitial, _, hLater⟩ := hPass j.val.1 hj j.property
    exact ((hLocal j.val.1).mpr ⟨hInitial, hLater⟩) j.val.2
  · rintro ⟨⟨hF, hDistance⟩, hTest⟩
    refine ⟨hF, fun i hi hNF ↦ ?_⟩
    obtain ⟨hInitial, hLater⟩ := (hLocal i).mp fun s ↦ hTest ⟨(i, s), hNF⟩ hi
    exact ⟨hInitial, hDistance i hi hNF, hLater⟩

end
end BoseEinstein.OpenArmFreezeContext
