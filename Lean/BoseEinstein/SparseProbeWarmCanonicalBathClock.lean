import BoseEinstein.SparseProbeWarmCanonicalBinFamily

/-! All old permutations use the same chronological bath-bin clock. -/

namespace BoseEinstein

open MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere.Wiener

open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect

noncomputable section

/-- The normalized anchor clock on a canonical physical half-piece. -/
def sparseProbeWarmCanonicalAnchorTime {k : ℕ} (p : SparseProbeWarmCanonicalPiece k) (q : Time) : Time :=
  let t : ℝ := ((p.2.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ)
  have hK : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  have ht : t ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) q.property.1) hK.le, (div_le_one hK).mpr ?_⟩
    have hP : (p.2.val : ℝ) + 1 ≤ halfPieces k := by exact_mod_cast p.2.isLt
    linarith only [hP, q.property.2]
  if p.1 = 0 then ⟨t, ht⟩ else reverseTime ⟨t, ht⟩

/-- The old bath phase reverses the ordinal bin index when its
chronological direction reverses the physical slot. -/
def sparseProbeWarmCanonicalBathBinIndex {k m : ℕ} (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) : Fin m :=
  if !(sparseProbeWarmCanonicalBathBranch p) then j.rev else j

def sparseProbeWarmCanonicalBathBinStart {k m : ℕ} (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) : Time :=
  let j' := sparseProbeWarmCanonicalBathBinIndex p j
  sparseProbeWarmCanonicalAnchorTime p (sparseProbePhaseMeshTime m (if p.1 = 0 then j'.castSucc else j'.succ))

def sparseProbeWarmCanonicalBathBinEnd {k m : ℕ} (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) : Time :=
  let j' := sparseProbeWarmCanonicalBathBinIndex p j
  sparseProbeWarmCanonicalAnchorTime p (sparseProbePhaseMeshTime m (if p.1 = 0 then j'.succ else j'.castSucc))

/-- Independently of the old permutation or either reading direction,
every canonical bin has the same normalized width. -/
theorem sparseProbeWarmCanonicalBathBin_width {k m : ℕ} (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) :
    (sparseProbeWarmCanonicalBathBinEnd p j : ℝ) - (sparseProbeWarmCanonicalBathBinStart p j : ℝ) =
      1 / ((m : ℝ) * (halfPieces k : ℝ)) := by
  let j' := sparseProbeWarmCanonicalBathBinIndex p j
  have hm : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)).ne'
  have hk : (halfPieces k : ℝ) ≠ 0 := by unfold halfPieces; positivity
  unfold sparseProbeWarmCanonicalBathBinEnd sparseProbeWarmCanonicalBathBinStart sparseProbeWarmCanonicalAnchorTime
  by_cases h : p.1 = 0 <;> simp only [h, ite_true, ite_false]
  · change (((p.2.val : ℝ) + ((j'.val + 1 : ℕ) : ℝ) / (m : ℝ)) / (halfPieces k : ℝ)) -
      (((p.2.val : ℝ) + j'.val / (m : ℝ)) / (halfPieces k : ℝ)) = _
    push_cast
    field_simp
    ring
  · change (1 - ((p.2.val : ℝ) + j'.val / (m : ℝ)) / (halfPieces k : ℝ)) -
      (1 - ((p.2.val : ℝ) + ((j'.val + 1 : ℕ) : ℝ) / (m : ℝ)) / (halfPieces k : ℝ)) = _
    push_cast
    field_simp
    ring

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

theorem sparseWholePeriod_warmCanonicalBathBranch_eq [Subsingleton s.Active] (root : s.Active)
    (p : SparseProbeWarmCanonicalPiece k) :
    (!(sparseWarmPieceSlot s root (p.1, p.2.cast s.pieceCount.symm)).1) = sparseProbeWarmCanonicalBathBranch p := by
  rw [s.sparseWholePeriod_warmPieceSlot_phase root]
  rfl

theorem sparseWholePeriod_warmCanonicalAnchorTime_eq [Subsingleton s.Active] (root : s.Active)
    (p : SparseProbeWarmCanonicalPiece k) (q : Time) :
    s.sparseWholePeriodAnchorPieceTime (sparseRootArmIndex s root p.1) (p.2.cast s.pieceCount.symm) q =
      sparseProbeWarmCanonicalAnchorTime p q := by
  have hSide : (sparseRootArmIndex s root p.1).2 = decide (p.1 = 0) := by
    rcases p with ⟨d, i⟩
    fin_cases d <;> rfl
  apply Subtype.ext
  rw [s.sparseWholePeriodAnchorPieceTime_val, hSide]
  by_cases h : p.1 = 0 <;> simp only [h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
    sparseProbeWarmCanonicalAnchorTime, Fin.val_cast]
  rfl

theorem sparseWholePeriod_warmCanonicalBathBinStart_eq [Subsingleton s.Active] (root : s.Active)
    (p : SparseProbeWarmCanonicalPiece k) {m : ℕ} (j : Fin m) :
    s.sparseWholePeriodAnchorBinStart (sparseRootArmIndex s root p.1) (p.2.cast s.pieceCount.symm)
      (if (sparseWarmPieceSlot s root (p.1, p.2.cast s.pieceCount.symm)).1 then j.rev else j) =
      sparseProbeWarmCanonicalBathBinStart p j := by
  have hPhase := congrArg Bool.not (s.sparseWholePeriod_warmCanonicalBathBranch_eq root p)
  rw [Bool.not_not] at hPhase
  have hSide : (sparseRootArmIndex s root p.1).2 = decide (p.1 = 0) := by
    rcases p with ⟨d, i⟩
    fin_cases d <;> rfl
  unfold sparseWholePeriodAnchorBinStart sparseProbeWarmCanonicalBathBinStart sparseProbeWarmCanonicalBathBinIndex
  rw [hPhase, hSide, s.sparseWholePeriod_warmCanonicalAnchorTime_eq root p]
  simp only [decide_eq_true_eq]

theorem sparseWholePeriod_warmCanonicalBathBinEnd_eq [Subsingleton s.Active] (root : s.Active)
    (p : SparseProbeWarmCanonicalPiece k) {m : ℕ} (j : Fin m) :
    s.sparseWholePeriodAnchorBinEnd (sparseRootArmIndex s root p.1) (p.2.cast s.pieceCount.symm)
      (if (sparseWarmPieceSlot s root (p.1, p.2.cast s.pieceCount.symm)).1 then j.rev else j) =
      sparseProbeWarmCanonicalBathBinEnd p j := by
  have hPhase := congrArg Bool.not (s.sparseWholePeriod_warmCanonicalBathBranch_eq root p)
  rw [Bool.not_not] at hPhase
  have hSide : (sparseRootArmIndex s root p.1).2 = decide (p.1 = 0) := by
    rcases p with ⟨d, i⟩
    fin_cases d <;> rfl
  unfold sparseWholePeriodAnchorBinEnd sparseProbeWarmCanonicalBathBinEnd sparseProbeWarmCanonicalBathBinIndex
  rw [hPhase, hSide, s.sparseWholePeriod_warmCanonicalAnchorTime_eq root p]
  simp only [decide_eq_true_eq]

end OpenArmWholePeriodStitch
end
end BoseEinstein
