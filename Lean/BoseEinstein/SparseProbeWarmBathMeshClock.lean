import BoseEinstein.SparseProbeDirectBridgeReversal
import BoseEinstein.SparseProbeWarmBathPhaseAlignment

/-! Clock matching and midpoint placement for the physical warm bath mesh. -/

namespace BoseEinstein

open MarkedSegment OAI.HardSphere.Wiener

noncomputable section

theorem sparseProbeBathBinDuration_uniformPhase (T : Temperature) {m : ℕ} (j : Fin m) :
    sparseProbeBathBinDuration T (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshBathSuffix j) =
      (T.val⁻¹ / 2) / (m : ℝ) := by
  have hm : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)).ne'
  have h := congrArg Subtype.val (sparseProbePhaseMeshBathSuffix_apply j 1)
  change (j.val : ℝ) / m + (1 - (j.val : ℝ) / m) * ((sparseProbePhaseMeshBathSuffix j : ℝ) * 1) =
    (1 - (1 : ℝ)) * ((j.val : ℝ) / m) + 1 * (((j.val + 1 : ℕ) : ℝ) / m) at h
  have h' : (1 - (j.val : ℝ) / m) * (sparseProbePhaseMeshBathSuffix j : ℝ) = 1 / (m : ℝ) := by
    push_cast at h
    field_simp at h ⊢
    linarith only [h]
  unfold sparseProbeBathBinDuration
  change (T.val⁻¹ / 2) * (1 - (j.val : ℝ) / m) * (sparseProbePhaseMeshBathSuffix j : ℝ) = _
  rw [mul_assoc, h']
  ring

theorem sparseProbePhaseMesh_reflect {m : ℕ} (j : Fin m) (q : Time) :
    reverseTime (sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc)
      (sparseProbePhaseMeshTime m j.succ) (sparseProbePhaseMeshTime_le j) q) =
    sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.rev.castSucc)
      (sparseProbePhaseMeshTime m j.rev.succ) (sparseProbePhaseMeshTime_le j.rev) (reverseTime q) := by
  apply Subtype.ext
  change 1 - ((1 - (q : ℝ)) * ((j.val : ℝ) / m) + (q : ℝ) * (((j.val + 1 : ℕ) : ℝ) / m)) =
    (1 - (1 - (q : ℝ))) * ((j.rev.val : ℝ) / m) +
      (1 - (q : ℝ)) * (((j.rev.val + 1 : ℕ) : ℝ) / m)
  have hRev : (j.rev.val : ℝ) = (m : ℝ) - ((j.val : ℝ) + 1) := by
    change ((m - (j.val + 1) : ℕ) : ℝ) = _
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hm : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)).ne'
  push_cast
  rw [hRev]
  field_simp
  ring

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- In canonical bath time the live bin may be reflected, and its
anchor-directed clock is reversed exactly when the arm and bath tags
match. -/
theorem sparseWholePeriodAnchorBin_alignedBathTime (a : s.Arm)
    (i : Fin (s.lengths.length + 1)) (phase : Bool) {m : ℕ} (j : Fin m) (q : Time) :
    let j' := if phase then j.rev else j
    s.sparseWholePeriodAnchorPieceTime a i (sparseProbeWarmBathChronologicalTime phase
      (sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
        (sparseProbePhaseMeshTime_le j) q)) =
      sparseProbeBridgeBinTime (s.sparseWholePeriodAnchorBinStart a i j')
        (s.sparseWholePeriodAnchorBinEnd a i j') (s.sparseWholePeriodAnchorBin_le a i j')
        (if a.2 = phase then reverseTime q else q) := by
  intro j'
  cases phase
  · unfold j' sparseProbeWarmBathChronologicalTime
    simp only [Bool.false_eq_true, ite_false]
    rw [s.sparseWholePeriodAnchorBin_read]
    cases a.2 <;> rfl
  · unfold j' sparseProbeWarmBathChronologicalTime
    simp only [ite_true]
    rw [sparseProbePhaseMesh_reflect, s.sparseWholePeriodAnchorBin_read]
    cases a.2
    · simp only [Bool.false_eq_true, ite_false, reverseTime_reverse]
    · rfl

/-- Choosing an even phase mesh means no anchor-oriented live bin
crosses the midpoint of its whole replacement arm. -/
theorem sparseWholePeriodAnchorBin_oneHalf (a : s.Arm) (i : Fin (s.lengths.length + 1))
    {m : ℕ} (j : Fin m) (hm : Even m) :
    (s.sparseWholePeriodAnchorBinEnd a i j : ℝ) ≤ 1 / 2 ∨
      1 / 2 ≤ (s.sparseWholePeriodAnchorBinStart a i j : ℝ) := by
  let h := halfPieces k
  let n := m * h
  let J := m * i.val + j.val
  have hN : 0 < n := Nat.mul_pos (Nat.zero_lt_of_lt j.isLt) (by unfold h halfPieces; omega)
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hh : 0 < (h : ℝ) := by unfold h halfPieces; positivity
  have hEven : Even n := hm.mul_right h
  obtain ⟨l, hl⟩ := hEven
  have hRaw : ((J + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 2 ∨ (1 : ℝ) / 2 ≤ (J : ℝ) / (n : ℝ) := by
    have hnc : 0 < (n : ℝ) := Nat.cast_pos.mpr hN
    have hr : (n : ℝ) = 2 * (l : ℝ) := by exact_mod_cast (by omega : n = 2 * l)
    by_cases hJ : J < l
    · left
      refine (div_le_iff₀ hnc).mpr ?_
      have h : ((J + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast (by omega : J + 1 ≤ l)
      linarith only [hr, h]
    · right
      refine (le_div_iff₀ hnc).mpr ?_
      have h : (l : ℝ) ≤ J := by exact_mod_cast (by omega : l ≤ J)
      linarith only [hr, h]
  have hLow : ((i.val : ℝ) + (sparseProbePhaseMeshTime m j.castSucc : ℝ)) / (h : ℝ) =
      (J : ℝ) / (n : ℝ) := by
    change ((i.val : ℝ) + (j.val : ℝ) / m) / (h : ℝ) = _
    unfold J n
    push_cast
    field_simp
  have hHigh : ((i.val : ℝ) + (sparseProbePhaseMeshTime m j.succ : ℝ)) / (h : ℝ) =
      ((J + 1 : ℕ) : ℝ) / (n : ℝ) := by
    change ((i.val : ℝ) + (((j.val + 1 : ℕ) : ℝ) / m)) / (h : ℝ) = _
    unfold J n
    push_cast
    field_simp
    ring
  unfold sparseWholePeriodAnchorBinEnd sparseWholePeriodAnchorBinStart
  rw [s.sparseWholePeriodAnchorPieceTime_val, s.sparseWholePeriodAnchorPieceTime_val]
  cases a.2
  · simp only [Bool.false_eq_true, ite_false]
    change 1 - (((i.val : ℝ) + (sparseProbePhaseMeshTime m j.castSucc : ℝ)) / (h : ℝ)) ≤ 1 / 2 ∨
      (1 : ℝ) / 2 ≤ 1 - (((i.val : ℝ) + (sparseProbePhaseMeshTime m j.succ : ℝ)) / (h : ℝ))
    rw [hLow, hHigh]
    rcases hRaw with h₁ | h₂
    · exact Or.inr (by linarith only [h₁])
    · exact Or.inl (by linarith only [h₂])
  · simp only [ite_true]
    change ((i.val : ℝ) + (sparseProbePhaseMeshTime m j.succ : ℝ)) / (h : ℝ) ≤ 1 / 2 ∨
      (1 : ℝ) / 2 ≤ ((i.val : ℝ) + (sparseProbePhaseMeshTime m j.castSucc : ℝ)) / (h : ℝ)
    rw [hLow, hHigh]
    exact hRaw

end OpenArmWholePeriodStitch
end
end BoseEinstein
