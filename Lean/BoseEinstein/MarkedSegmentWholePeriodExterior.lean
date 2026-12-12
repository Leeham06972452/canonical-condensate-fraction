import BoseEinstein.MarkedSegmentCutBuffers

/-! # Exterior gap between whole-period cuts -/

namespace BoseEinstein.MarkedSegment

variable {ι : Type*}

private theorem iterate_nextHalfCut_wholeCut (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n q : ℕ) :
    (nextHalfCut σ)^[q] (wholeCut σ k x n) = wholeCut σ k x (n + q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih, nextHalfCut_wholeCut, Nat.add_assoc]

/-- A positive forward separation between an eligible vertex and a marked vertex leaves
an integer number of periods between the outgoing and incoming anchors. This includes
a cycle that returns to its sole marked vertex. -/
theorem wholePeriod_exterior_anchor_gap {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {x y : ι} {legs : ℕ} (hx : Eligible σ (halfPieces k) mark x) (hy : mark y = true)
    (hlegs : 0 < legs) (hNext : (σ ^ legs) x = y) (β : ℝ) :
    let gap := legs - halfPieces k
    0 < gap ∧
      (nextHalfCut σ)^[2 * gap] (wholeCut σ k x (2 * halfPieces k)) = wholeCut σ k y 0 ∧
      ((legs : ℝ) * β + wholeCutTime β k 0) - wholeCutTime β k (2 * halfPieces k) =
        (gap : ℝ) * β := by
  intro gap
  have hLong : halfPieces k < legs := by
    apply lt_of_not_ge
    intro hShort
    have hBlocked := (hx.2 legs hlegs hShort).1
    rw [hNext, hy] at hBlocked
    contradiction
  have hGap : legs = halfPieces k + gap := by dsimp [gap]; omega
  refine ⟨by dsimp [gap]; omega, ?_, ?_⟩
  · rw [iterate_nextHalfCut_wholeCut]
    have hPhase : (2 * halfPieces k + 2 * gap) % 2 = 0 := by omega
    have hOrbit : (2 * halfPieces k + 2 * gap + 1) / 2 = legs := by omega
    simp [wholeCut, hPhase, hOrbit, hNext]
  · obtain ⟨hIn, _, hOut⟩ := wholeCutTime_anchors β k
    rw [hIn, hOut, hGap]
    push_cast
    ring

end BoseEinstein.MarkedSegment
