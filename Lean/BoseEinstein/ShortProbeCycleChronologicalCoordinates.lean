import BoseEinstein.ShortProbeCycleOccupationPieces
import BoseEinstein.OpenArmWholePeriodJointVolume

/-! Chronological coordinates of a cycle, with phase zero of leg zero as the root. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

/-- Read a numbered half-period as its phase tag and leg label. -/
def shortProbeCycleSlotIndex {k n : ℕ} (hn : n + 1 = 2 * k) : Bool × Fin k ≃ Fin (n + 1) where
  toFun s := ⟨2 * s.2.val + if s.1 then 0 else 1, by have h := s.2.isLt; split <;> omega⟩
  invFun j := (j.val % 2 == 0, ⟨j.val / 2, by have h := j.isLt; omega⟩)
  left_inv s := by
    rcases s with ⟨c, i⟩
    cases c
    · refine Prod.ext ?_ (Fin.ext ?_)
      · change ((2 * i.val + 1) % 2 == 0) = false
        simp
      · change (2 * i.val + 1) / 2 = i.val
        omega
    · refine Prod.ext ?_ (Fin.ext ?_)
      · change ((2 * i.val + 0) % 2 == 0) = true
        simp
      · change (2 * i.val + 0) / 2 = i.val
        omega
  right_inv j := by
    apply Fin.ext
    change 2 * (j.val / 2) + (if j.val % 2 == 0 then 0 else 1) = j.val
    by_cases h : j.val % 2 = 0 <;> simp only [h, beq_iff_eq, ite_true, ite_false] <;> omega

/-- The original two endpoint configurations, numbered along a single cycle. -/
def shortProbeCycleVertexArray (b : Box) {n : ℕ} (hn : n + 1 = 2 * b.particles) :
    LabelledEndpoints b ≃ᵐ (Fin (n + 1) → Torus b.side) :=
  (wholePeriodVertexEquiv b 1).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ Torus b.side) (shortProbeCycleSlotIndex hn))

theorem shortProbeCycleVertexArray_apply (b : Box) {n : ℕ} (hn : n + 1 = 2 * b.particles)
    (e : LabelledEndpoints b) (s : Bool × Fin b.particles) :
    shortProbeCycleVertexArray b hn e (shortProbeCycleSlotIndex hn s) = wholePeriodVertexPosition b 1 e s := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ Torus b.side) (shortProbeCycleSlotIndex hn)
      (wholePeriodVertexEquiv b 1 e) (shortProbeCycleSlotIndex hn s) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply, wholePeriodVertexEquiv_apply]

theorem measurePreserving_shortProbeCycleVertexArray (b : Box) {n : ℕ} (hn : n + 1 = 2 * b.particles) :
    MeasurePreserving (shortProbeCycleVertexArray b hn) (EndpointVolume b)
      (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure (Torus b.side))) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ (volume : Measure (Torus b.side)))
    (shortProbeCycleSlotIndex hn)).comp (measurePreserving_wholePeriodVertexEquiv b 1)

/-- Separate the first torus vertex from the strict internal joints. -/
def shortProbeCycleRootJointEquiv (b : Box) {n : ℕ} (hn : n + 1 = 2 * b.particles) :
    LabelledEndpoints b ≃ᵐ (Torus b.side × (Fin n → Torus b.side)) :=
  (shortProbeCycleVertexArray b hn).trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Torus b.side) 0)

theorem measurePreserving_shortProbeCycleRootJointEquiv (b : Box) {n : ℕ} (hn : n + 1 = 2 * b.particles) :
    MeasurePreserving (shortProbeCycleRootJointEquiv b hn) (EndpointVolume b)
      ((volume : Measure (Torus b.side)).prod (Measure.pi fun _ : Fin n ↦ volume)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure (Torus b.side))) 0).comp
    (measurePreserving_shortProbeCycleVertexArray b hn)

theorem shortProbeCycleRootJointEquiv_apply_zero (b : Box) {n : ℕ} (hn : n + 1 = 2 * b.particles)
    (e : LabelledEndpoints b) : (shortProbeCycleRootJointEquiv b hn e).1 = shortProbeCycleVertexArray b hn e 0 := rfl

theorem shortProbeCycleRootJointEquiv_apply_succ (b : Box) {n : ℕ} (hn : n + 1 = 2 * b.particles)
    (e : LabelledEndpoints b) (j : Fin n) :
    (shortProbeCycleRootJointEquiv b hn e).2 j = shortProbeCycleVertexArray b hn e j.succ := by
  change shortProbeCycleVertexArray b hn e ((0 : Fin (n + 1)).succAbove j) = _
  rw [Fin.succAbove_zero]

/-- Number the vertex reached after one physical half-period, wrapping once at the root. -/
theorem shortProbeCycleSlotIndex_halfStep {k n : ℕ} (hn : n + 1 = 2 * k)
    (s : Bool × Fin k) :
    (shortProbeCycleSlotIndex hn (MarkedSegment.wholePeriodHalfStep (finRotate k) 1 1 s)).val =
      if (shortProbeCycleSlotIndex hn s).val + 1 < n + 1 then (shortProbeCycleSlotIndex hn s).val + 1 else 0 := by
  rcases s with ⟨c, i⟩
  have hi := i.isLt
  cases c with
  | false =>
    change 2 * (finRotate k i).val + 0 = if 2 * i.val + 1 + 1 < n + 1 then 2 * i.val + 1 + 1 else 0
    by_cases h : i.val + 1 < k
    · rw [ite_eq_left (by omega), finRotate_val_of_lt i h]
      omega
    · rw [ite_eq_right (by omega), finRotate_eq_zero_of_last (by omega) i (by omega)]
      rfl
  | true =>
    change 2 * i.val + 1 = if 2 * i.val + 0 + 1 < n + 1 then 2 * i.val + 0 + 1 else 0
    rw [ite_eq_left (by omega)]

/-- Adjacent chronological vertices give precisely the canonical half-period endpoints. -/
theorem shortProbeCycleSlotEndpoints_eq_flat (b : Box) {n : ℕ} (hn : n + 1 = 2 * b.particles)
    (e : LabelledEndpoints b) (s : Bool × Fin b.particles) :
    let q := shortProbeCycleRootJointEquiv b hn e
    let x := shortProbeDiagonalEndpoints b.side q.1
    let y : Fin n → Configuration (⟨1, b.side⟩ : Box) := fun j _ ↦ q.2 j
    let j := shortProbeCycleSlotIndex hn s
    wholePeriodSlotEndpoints b 1 (finRotate b.particles) e s =
      (openArmFlatVertex ⟨1, b.side⟩ x y j.castSucc, openArmFlatVertex ⟨1, b.side⟩ x y j.succ) := by
  intro q x y j
  let V := shortProbeCycleVertexArray b hn e
  let H := MarkedSegment.wholePeriodHalfStep (finRotate b.particles) 1 1
  have q₀ : q.1 = V 0 := shortProbeCycleRootJointEquiv_apply_zero b hn e
  have q₁ (a : Fin n) : q.2 a = V a.succ := shortProbeCycleRootJointEquiv_apply_succ b hn e a
  have hj := j.isLt
  have hStep := shortProbeCycleSlotIndex_halfStep hn s
  change (fun _ : Fin 1 ↦ wholePeriodVertexPosition b 1 e s,
      fun _ : Fin 1 ↦ wholePeriodVertexPosition b 1 e (H s)) = _
  rw [← shortProbeCycleVertexArray_apply b hn e s, ← shortProbeCycleVertexArray_apply b hn e (H s)]
  change (fun _ : Fin 1 ↦ V j, fun _ : Fin 1 ↦ V (shortProbeCycleSlotIndex hn (H s))) = _
  apply Prod.ext <;> funext z
  · unfold openArmFlatVertex
    by_cases h : j.val = 0
    · have hzero : j = 0 := Fin.ext h
      simp only [Fin.val_castSucc, x, shortProbeDiagonalEndpoints, q₀, hzero, Fin.val_zero, dite_true]
    · simp only [Fin.val_castSucc, dite_eq_right h, dite_eq_left hj, y, q₁]
      exact congrArg V (Fin.ext (by change j.val = j.val - 1 + 1; omega))
  · unfold openArmFlatVertex
    simp only [Fin.val_succ, Nat.succ_ne_zero, dite_false]
    by_cases h : j.val + 1 < n + 1
    · simp only [dite_eq_left h, y, q₁]
      apply congrArg V
      apply Fin.ext
      exact hStep.trans (ite_eq_left h)
    · simp only [dite_eq_right h, x, shortProbeDiagonalEndpoints, q₀]
      exact congrArg V (Fin.ext (hStep.trans (ite_eq_right h)))

end
end BoseEinstein
