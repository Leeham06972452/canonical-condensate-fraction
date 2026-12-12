import BoseEinstein.OpenArmPinnedFlatFin

/-! # Consecutive endpoint addresses in a flattened arm -/

namespace BoseEinstein

open OAI.HardSphere

noncomputable section

@[simp] theorem openArmJointCoordinates_cons_zero (b : Box) {n : ℕ} (x : Configuration b)
    (z : OpenArmJointArray b n) : openArmJointCoordinates b (n + 1) (x, z) 0 = x := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Configuration b) 0
  exact congrArg Prod.fst (E.apply_symm_apply (x, openArmJointCoordinates b n z))

@[simp] theorem openArmJointCoordinates_cons_succ (b : Box) {n : ℕ} (x : Configuration b)
    (z : OpenArmJointArray b n) (i : Fin n) :
    openArmJointCoordinates b (n + 1) (x, z) i.succ = openArmJointCoordinates b n z i := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Configuration b) 0
  have h := congrArg (fun p ↦ p.2 i) (E.apply_symm_apply (x, openArmJointCoordinates b n z))
  change openArmJointCoordinates b (n + 1) (x, z) ((0 : Fin (n + 1)).succAbove i) = _ at h
  simpa only [Fin.succAbove_zero] using h

/-- The chronological vertices consist of the two supplied endpoints
and the flat array of strict internal joints. -/
def openArmFlatVertex (b : Box) {n : ℕ} (e : LabelledEndpoints b)
    (y : Fin n → Configuration b) (i : Fin (n + 2)) : Configuration b :=
  if h₀ : i.val = 0 then e.1
  else if hi : i.val < n + 1 then y ⟨i.val - 1, by omega⟩ else e.2

private theorem openArmFlatVertex_cons_succ (b : Box) {n : ℕ} (e : LabelledEndpoints b)
    (x : Configuration b) (z : OpenArmJointArray b n) (i : Fin (n + 2)) :
    openArmFlatVertex b e (openArmJointCoordinates b (n + 1) (x, z)) i.succ =
      openArmFlatVertex b (x, e.2) (openArmJointCoordinates b n z) i := by
  unfold openArmFlatVertex
  simp only [Fin.val_succ, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, Nat.succ_lt_succ_iff]
  by_cases h : i.val = 0
  · rw [dite_eq_left h, dite_eq_left (by omega : i.val < n + 1)]
    have hh : (⟨i.val, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simpa using h)
    rw [hh, openArmJointCoordinates_cons_zero]
  · rw [dite_eq_right h]
    by_cases hj : i.val < n + 1
    · rw [dite_eq_left hj, dite_eq_left hj]
      have hh : (⟨i.val, by omega⟩ : Fin (n + 1)) =
          (⟨i.val - 1, by omega⟩ : Fin n).succ := Fin.ext (by change i.val = i.val - 1 + 1; omega)
      rw [hh, openArmJointCoordinates_cons_succ]
    · rw [dite_eq_right hj, dite_eq_right hj]

/-- Duration of the piece at one chronological slot. -/
def openArmPieceDuration (last : {t : ℝ // 0 < t}) :
    (lengths : List {t : ℝ // 0 < t}) → Fin (lengths.length + 1) → {t : ℝ // 0 < t}
  | [], _ => last
  | first :: tail, i => Fin.cases first (openArmPieceDuration last tail) i

theorem openArmPieceDuration_replicate (d : {t : ℝ // 0 < t}) (n : ℕ)
    (i : Fin ((List.replicate n d).length + 1)) :
    openArmPieceDuration d (List.replicate n d) i = d := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, List.length_cons] at i ⊢
      exact Fin.cases rfl ih i

/-- The pinned factor at a numbered path piece has precisely the two
adjacent vertex positions, including at the two outer endpoints. -/
theorem openArmFlatPieceMeasureAt_eq_vertices (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) (z : OpenArmJointArray b lengths.length)
    (i : Fin (lengths.length + 1)) :
    let y := openArmJointCoordinates b lengths.length z
    openArmFlatPieceMeasureAt b last lengths e z i =
      wholePeriodElementaryPinnedMeasure b (openArmPieceDuration last lengths i)
        (openArmFlatVertex b e y i.castSucc, openArmFlatVertex b e y i.succ) := by
  induction lengths generalizing e with
  | nil =>
      have hLt : i.val < 1 := i.isLt
      have hi : i = (0 : Fin 1) := Fin.ext (by change i.val = 0; omega)
      subst i
      rfl
  | cons first tail ih =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change wholePeriodElementaryPinnedMeasure b first (e.1, z.1) =
          wholePeriodElementaryPinnedMeasure b first
            (openArmFlatVertex b e (openArmJointCoordinates b (tail.length + 1) (z.1, z.2)) (0 : Fin (_ + 2)),
              openArmFlatVertex b e (openArmJointCoordinates b (tail.length + 1) (z.1, z.2)) (0 : Fin (_ + 1)).succ)
        rw [openArmFlatVertex_cons_succ]
        rfl
      · change openArmFlatPieceMeasureAt b last tail (z.1, e.2) z.2 j =
          wholePeriodElementaryPinnedMeasure b (openArmPieceDuration last tail j)
            (openArmFlatVertex b e (openArmJointCoordinates b (tail.length + 1) (z.1, z.2)) j.castSucc.succ,
              openArmFlatVertex b e (openArmJointCoordinates b (tail.length + 1) (z.1, z.2)) j.succ.succ)
        rw [openArmFlatVertex_cons_succ, openArmFlatVertex_cons_succ]
        exact ih (z.1, e.2) z.2 j

end
end BoseEinstein
