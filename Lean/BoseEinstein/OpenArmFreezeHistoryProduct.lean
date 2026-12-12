import BoseEinstein.OpenArmIterativeFreezeTests
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Restricting the surviving arm paths to a fixed freezing history -/

namespace BoseEinstein.OpenArmFreezeContext

open Classical MeasureTheory Set

noncomputable section

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]
  (C : OpenArmFreezeContext I A X P V) (S : Finset I) (d : I → OpenArmFreezeRecord A X)

/-- Each surviving mark supplies two path coordinates. -/
abbrev SurvivingArm := {i // i ∈ S \ C.rules.final S d} × Fin 2

/-- Complete the arm list for the history test with values at the frozen and
ineligible labels taken from the fixed record. -/
def fillSurvivingArms (a : C.SurvivingArm S d → A) (i : I) (s : Fin 2) : A :=
  if hi : i ∈ S \ C.rules.final S d then a (⟨i, hi⟩, s) else (d i s).1

/-- At fixed endpoints a surviving arm can be varied independently inside
its individual tests against the recorded exterior and frozen paths. -/
def survivingArmAllowed (ends : I → Fin 2 → X) (j : C.SurvivingArm S d) : Set A :=
  {a | C.ArmPass (C.rules.final S d) d j.1.val j.2 (a, ends j.1.val j.2)}

/-- The history fiber at a fixed endpoint list is a rectangle whenever the
endpoints pass their mutual separation test. Otherwise the fiber is empty. -/
theorem sameHistory_fillSurvivingArms_iff (ends : I → Fin 2 → X) (a : C.SurvivingArm S d → A) :
    C.rules.SameHistory S d
      (complete (C.rules.final S d) d (C.fillSurvivingArms S d a) ends) ↔
    C.EndsSeparated S (C.rules.final S d) d ends ∧
      a ∈ univ.pi (C.survivingArmAllowed S d ends) := by
  have hHistory := C.sameHistory_complete_iff S d (C.fillSurvivingArms S d a) ends
  dsimp only at hHistory
  rw [hHistory, mem_univ_pi]
  constructor
  · rintro ⟨hEnds, hPass⟩
    refine ⟨hEnds, fun j ↦ ?_⟩
    obtain ⟨hi, hNot⟩ := Finset.mem_sdiff.mp j.1.property
    simpa only [survivingArmAllowed, Set.mem_ofPred_eq, fillSurvivingArms, dite_eq_left j.1.property] using
      hPass j.2 j.1.val hi hNot
  · rintro ⟨hEnds, hPass⟩
    refine ⟨hEnds, fun s i hi hNot ↦ ?_⟩
    have hMem := Finset.mem_sdiff.mpr ⟨hi, hNot⟩
    simpa only [survivingArmAllowed, Set.mem_ofPred_eq, fillSurvivingArms, dite_eq_left hMem] using
      hPass (⟨i, hMem⟩, s)

theorem measurableSet_sameHistory_fillSurvivingArms [MeasurableSpace A] (ends : I → Fin 2 → X)
    (hAllowed : ∀ j, MeasurableSet (C.survivingArmAllowed S d ends j)) :
    MeasurableSet {a | C.rules.SameHistory S d
      (complete (C.rules.final S d) d (C.fillSurvivingArms S d a) ends)} := by
  have hSet : {a | C.rules.SameHistory S d
      (complete (C.rules.final S d) d (C.fillSurvivingArms S d a) ends)} =
      {a | C.EndsSeparated S (C.rules.final S d) d ends} ∩
        univ.pi (C.survivingArmAllowed S d ends) := by
    ext a
    exact C.sameHistory_fillSurvivingArms_iff S d ends a
  rw [hSet]
  exact (MeasurableSet.const _).inter (MeasurableSet.univ_pi hAllowed)

/-- Restricting a product of path measures to this history restricts each
individual path measure to its own allowed set. -/
theorem restrict_survivingArmProduct_sameHistory [MeasurableSpace A]
    (ends : I → Fin 2 → X) (μ : C.SurvivingArm S d → Measure A) [∀ j, SigmaFinite (μ j)] :
    (Measure.pi μ).restrict {a | C.rules.SameHistory S d
      (complete (C.rules.final S d) d (C.fillSurvivingArms S d a) ends)} =
      if C.EndsSeparated S (C.rules.final S d) d ends then
        Measure.pi (fun j ↦ (μ j).restrict (C.survivingArmAllowed S d ends j)) else 0 := by
  classical
  by_cases hSep : C.EndsSeparated S (C.rules.final S d) d ends
  · rw [ite_eq_left hSep, ← Measure.restrict_pi_pi]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq, C.sameHistory_fillSurvivingArms_iff S d ends a, hSep, true_and]
  · rw [ite_eq_right hSep]
    have hEmpty : {a | C.rules.SameHistory S d
        (complete (C.rules.final S d) d (C.fillSurvivingArms S d a) ends)} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, C.sameHistory_fillSurvivingArms_iff S d ends a, hSep, false_and,
        mem_empty_iff_false]
    rw [hEmpty, Measure.restrict_empty]

end
end BoseEinstein.OpenArmFreezeContext
