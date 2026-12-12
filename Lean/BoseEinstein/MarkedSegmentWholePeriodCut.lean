import BoseEinstein.MarkedSegmentCutBuffers

/-!
# Whole-period arm pieces on the original permutation legs

Index each half-period outward from its anchor and identify it with its
unique segment slot. The original leg and its local time recover the slot,
the eligible mark, and the time within that slot.
-/

namespace BoseEinstein.MarkedSegment

open Set

variable {ι : Type*}

/-- The segment slot of an elementary piece counted from its arm's anchor.
The first Boolean value `true` denotes the incoming arm. -/
def wholeArmPieceIndex (k : ℕ) (a : Bool × Fin (halfPieces k)) : Fin (2 * halfPieces k) :=
  ⟨if a.1 then a.2.val else 2 * halfPieces k - 1 - a.2.val, by
    have ha := a.2.isLt
    split <;> omega⟩

theorem wholeArmPieceIndex_bijective (k : ℕ) : Function.Bijective (wholeArmPieceIndex k) := by
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    have hIndex := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    cases a <;> cases b
    · change 2 * halfPieces k - 1 - i.val = 2 * halfPieces k - 1 - j.val at hIndex
      have hij : i.val = j.val := by omega
      exact Prod.ext rfl (Fin.ext hij)
    · change 2 * halfPieces k - 1 - i.val = j.val at hIndex
      omega
    · change i.val = 2 * halfPieces k - 1 - j.val at hIndex
      omega
    · exact Prod.ext rfl (Fin.ext hIndex)
  · intro n
    have hn := n.isLt
    by_cases h : n.val < halfPieces k
    · exact ⟨(true, ⟨n.val, h⟩), Fin.ext rfl⟩
    · refine ⟨(false, ⟨2 * halfPieces k - 1 - n.val, by omega⟩), Fin.ext ?_⟩
      simp [wholeArmPieceIndex]
      omega

/-- Original permutation leg and time on that leg for a point of a segment piece. -/
noncomputable def wholePieceLegTimeAddress (β : ℝ) (σ : Equiv.Perm ι) (k : ℕ) (x : ι)
    (n : ℕ) (u : ℝ) : ι × ℝ :=
  let q := wholeCut σ k x n
  (q.2, (if q.1 = 0 then β / 2 else 0) + u)

theorem wholePiecePath_eq_legTimeAddress {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) (u : ℝ) :
    wholePiecePath γ β σ k x n u =
      γ (wholePieceLegTimeAddress β σ k x n u).1 (wholePieceLegTimeAddress β σ k x n u).2 := rfl

theorem wholePieceLegTimeAddress_phase_mem {β : ℝ} (hβ : 0 < β) (σ : Equiv.Perm ι)
    (k : ℕ) (x : ι) (n : ℕ) {u : ℝ} (hu : u ∈ Ico 0 (β / 2)) :
    (wholePieceLegTimeAddress β σ k x n u).2 ∈ Ico 0 β := by
  by_cases h : n % 2 = 0
  · simp only [wholePieceLegTimeAddress, wholeCut, h, ite_true, mem_Ico]
    exact ⟨by linarith only [hu.1, hβ], by linarith only [hu.2]⟩
  · simp only [wholePieceLegTimeAddress, wholeCut, h, ite_false, zero_add, mem_Ico]
    exact ⟨hu.1, by linarith only [hu.2, hβ]⟩

private theorem wholePieceLegTimeAddress_secondHalf {β : ℝ} (σ : Equiv.Perm ι) (k : ℕ)
    (x : ι) (n : ℕ) {u : ℝ} (hu : u ∈ Ico 0 (β / 2)) :
    β / 2 ≤ (wholePieceLegTimeAddress β σ k x n u).2 ↔ n % 2 = 0 := by
  by_cases h : n % 2 = 0
  · simp only [wholePieceLegTimeAddress, wholeCut, h, ite_true, iff_true]
    linarith only [hu.1]
  · simp only [wholePieceLegTimeAddress, wholeCut, h, ite_false, zero_add, iff_false, not_le]
    exact hu.2

theorem wholePieceLegTimeAddress_equalPhase (β : ℝ) (σ : Equiv.Perm ι) (k : ℕ)
    (x : ι) (n : ℕ) (u : ℝ) :
    EqualPhase β (wholeCutTime β k n + u) (wholePieceLegTimeAddress β σ k x n u).2 := by
  obtain ⟨j, hj⟩ := wholeCutTime_equalPhase β k n
  refine ⟨j, ?_⟩
  change wholeCutTime β k n + u - ((if n % 2 = 0 then β / 2 else 0) + u) = _
  linarith only [hj]

/-- No original leg-time address in an elementary half-open piece is shared
with another slot of the same segment or with a different eligible segment. -/
theorem eq_of_wholePieceLegTimeAddress_eq {β : ℝ} {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {x y : ι} {n m : ℕ} {u v : ℝ} (hx : Eligible σ (halfPieces k) mark x)
    (hy : Eligible σ (halfPieces k) mark y) (hn : n < 2 * halfPieces k) (hm : m < 2 * halfPieces k)
    (hu : u ∈ Ico 0 (β / 2)) (hv : v ∈ Ico 0 (β / 2))
    (he : wholePieceLegTimeAddress β σ k x n u = wholePieceLegTimeAddress β σ k y m v) :
    x = y ∧ n = m ∧ u = v := by
  have ht := congrArg Prod.snd he
  have hZero : n % 2 = 0 ↔ m % 2 = 0 := by
    rw [← wholePieceLegTimeAddress_secondHalf σ k x n hu,
      ← wholePieceLegTimeAddress_secondHalf σ k y m hv, ht]
  have hTag : n % 2 = m % 2 := by omega
  have hCut : wholeCut σ k x n = wholeCut σ k y m := Prod.ext hTag (congrArg Prod.fst he)
  obtain ⟨rfl, rfl⟩ := eq_of_wholeCut_eq hx hy hn.le hm.le hCut
  exact ⟨rfl, rfl, add_left_cancel ht⟩

/-- Synchronizing physical phases on the same leg cannot identify two distinct
points of eligible segments. Points on different legs may share a phase. -/
theorem eq_of_wholePiece_leg_eq_of_equalPhase {β : ℝ} (hβ : 0 < β)
    {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {x y : ι} {n m : ℕ} {u v : ℝ}
    (hx : Eligible σ (halfPieces k) mark x) (hy : Eligible σ (halfPieces k) mark y)
    (hn : n < 2 * halfPieces k) (hm : m < 2 * halfPieces k)
    (hu : u ∈ Ico 0 (β / 2)) (hv : v ∈ Ico 0 (β / 2))
    (hLeg : (wholePieceLegTimeAddress β σ k x n u).1 = (wholePieceLegTimeAddress β σ k y m v).1)
    (hPhase : EqualPhase β (wholeCutTime β k n + u) (wholeCutTime β k m + v)) :
    x = y ∧ n = m ∧ u = v := by
  apply eq_of_wholePieceLegTimeAddress_eq hx hy hn hm hu hv
  refine Prod.ext hLeg (eq_of_equalPhase_of_abs_sub_lt hβ ?_ ?_)
  · obtain ⟨a, ha⟩ := wholePieceLegTimeAddress_equalPhase β σ k x n u
    obtain ⟨b, hb⟩ := wholePieceLegTimeAddress_equalPhase β σ k y m v
    obtain ⟨j, hj⟩ := hPhase
    refine ⟨j - a + b, ?_⟩
    push_cast
    nlinarith only [ha, hb, hj]
  · have hu' := wholePieceLegTimeAddress_phase_mem hβ σ k x n hu
    have hv' := wholePieceLegTimeAddress_phase_mem hβ σ k y m hv
    exact abs_lt.mpr ⟨by linarith only [hu'.1, hv'.2], by linarith only [hu'.2, hv'.1]⟩

/-- The two arm lists, indexed outward from their anchors, have disjoint
leg-time addresses except when the arm, piece, and local time all agree. -/
theorem eq_of_wholeArmPiece_address_eq {β : ℝ} {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {x y : ι} {a b : Bool × Fin (halfPieces k)} {u v : ℝ}
    (hx : Eligible σ (halfPieces k) mark x) (hy : Eligible σ (halfPieces k) mark y)
    (hu : u ∈ Ico 0 (β / 2)) (hv : v ∈ Ico 0 (β / 2))
    (he : wholePieceLegTimeAddress β σ k x (wholeArmPieceIndex k a) u =
      wholePieceLegTimeAddress β σ k y (wholeArmPieceIndex k b) v) : x = y ∧ a = b ∧ u = v := by
  obtain ⟨hxy, hIndex, huv⟩ := eq_of_wholePieceLegTimeAddress_eq hx hy
    (wholeArmPieceIndex k a).isLt (wholeArmPieceIndex k b).isLt hu hv he
  exact ⟨hxy, (wholeArmPieceIndex_bijective k).1 (Fin.ext hIndex), huv⟩

end BoseEinstein.MarkedSegment
