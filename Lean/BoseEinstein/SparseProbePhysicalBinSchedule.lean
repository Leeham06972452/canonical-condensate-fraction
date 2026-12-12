import BoseEinstein.SparseProbePhysicalCrossArmContact
import BoseEinstein.SparseProbeWholePeriodSelfSum

/-! A common finite mesh of the two physical half periods, transported
to the anchor-directed clocks of the exact warm replacement arms. -/

namespace BoseEinstein

open MarkedSegment OAI.HardSphere.Wiener

noncomputable section

/-- The endpoints of a uniform mesh of normalized physical half time. -/
def sparseProbePhaseMeshTime (m : ℕ) (i : Fin (m + 1)) : Time :=
  ⟨(i.val : ℝ) / m,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      by_cases hm : m = 0
      · simp [hm]
      · apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).2
        exact_mod_cast (show i.val ≤ m by omega)⟩

theorem sparseProbePhaseMeshTime_le {m : ℕ} (i : Fin m) :
    sparseProbePhaseMeshTime m i.castSucc ≤ sparseProbePhaseMeshTime m i.succ := by
  change (i.val : ℝ) / m ≤ ((i.val + 1 : ℕ) : ℝ) / m
  exact div_le_div_of_nonneg_right (by simp) (Nat.cast_nonneg _)

/-- Every continuous phase, including both mesh endpoints, lies on an
actual bin of the finite mesh. -/
theorem exists_sparseProbePhaseMeshTime_bin {m : ℕ} (hm : 0 < m) (q : Time) :
    ∃ i : Fin m, ∃ z : Time, sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m i.castSucc)
      (sparseProbePhaseMeshTime m i.succ) (sparseProbePhaseMeshTime_le i) z = q := by
  let x := (m : ℝ) * (q : ℝ)
  let j := min ⌊x⌋₊ (m - 1)
  have hX : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) q.property.1
  have hXm : x ≤ (m : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) q.property.2
  have hJ : j < m := (min_le_right _ _).trans_lt (by omega)
  have hj₀ : (j : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hX)
  have hj₁ : x ≤ (j : ℝ) + 1 := by
    by_cases h : ⌊x⌋₊ ≤ m - 1
    · exact (Nat.lt_floor_add_one x).le.trans_eq (by dsimp only [j]; rw [min_eq_left h])
    · have h' : (m - 1 : ℕ) + 1 = m := by omega
      rw [show j = m - 1 from min_eq_right (by omega), ← Nat.cast_one (R := ℝ), ← Nat.cast_add, h']
      exact hXm
  let i : Fin m := ⟨j, hJ⟩
  let z : Time := ⟨x - j, sub_nonneg.mpr hj₀, by linarith only [hj₁]⟩
  refine ⟨i, z, Subtype.ext ?_⟩
  change (1 - (x - (j : ℝ))) * ((j : ℝ) / m) + (x - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) / m) = (q : ℝ)
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  dsimp only [x]
  push_cast
  field_simp
  ring

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Endpoints of a physical half-period bin in increasing anchor-time
order. The outgoing arm reverses both endpoints. -/
def sparseWholePeriodAnchorBinStart (a : s.Arm) (i : Fin (s.lengths.length + 1))
    {m : ℕ} (j : Fin m) : Time :=
  s.sparseWholePeriodAnchorPieceTime a i
    (sparseProbePhaseMeshTime m (if a.2 then j.castSucc else j.succ))

def sparseWholePeriodAnchorBinEnd (a : s.Arm) (i : Fin (s.lengths.length + 1))
    {m : ℕ} (j : Fin m) : Time :=
  s.sparseWholePeriodAnchorPieceTime a i
    (sparseProbePhaseMeshTime m (if a.2 then j.succ else j.castSucc))

theorem sparseWholePeriodAnchorBin_width (a : s.Arm) (i : Fin (s.lengths.length + 1))
    {m : ℕ} (j : Fin m) :
    (s.sparseWholePeriodAnchorBinEnd a i j : ℝ) - (s.sparseWholePeriodAnchorBinStart a i j : ℝ) =
      1 / ((m : ℝ) * (halfPieces k : ℝ)) := by
  have hm : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)).ne'
  have hk : (halfPieces k : ℝ) ≠ 0 := by unfold halfPieces; positivity
  unfold sparseWholePeriodAnchorBinEnd sparseWholePeriodAnchorBinStart
  rw [s.sparseWholePeriodAnchorPieceTime_val, s.sparseWholePeriodAnchorPieceTime_val]
  cases a.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · change (1 - ((i.val : ℝ) + j.val / (m : ℝ)) / (halfPieces k : ℝ)) -
      (1 - ((i.val : ℝ) + ((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) / (halfPieces k : ℝ)) = _
    push_cast
    field_simp
    ring
  · change (((i.val : ℝ) + ((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) / (halfPieces k : ℝ)) -
      (((i.val : ℝ) + j.val / (m : ℝ)) / (halfPieces k : ℝ)) = _
    push_cast
    field_simp
    ring

theorem sparseWholePeriodAnchorBin_le (a : s.Arm) (i : Fin (s.lengths.length + 1))
    {m : ℕ} (j : Fin m) : s.sparseWholePeriodAnchorBinStart a i j ≤ s.sparseWholePeriodAnchorBinEnd a i j := by
  change (s.sparseWholePeriodAnchorBinStart a i j : ℝ) ≤ (s.sparseWholePeriodAnchorBinEnd a i j : ℝ)
  apply sub_nonneg.mp
  rw [s.sparseWholePeriodAnchorBin_width]
  positivity

/-- Precisely the physical phase parameter if the arm is incoming,
and its reflection if the arm is outgoing. -/
theorem sparseWholePeriodAnchorBin_read (a : s.Arm) (i : Fin (s.lengths.length + 1))
    {m : ℕ} (j : Fin m) (q : Time) :
    s.sparseWholePeriodAnchorPieceTime a i (sparseProbeBridgeBinTime
      (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
      (sparseProbePhaseMeshTime_le j) q) =
    sparseProbeBridgeBinTime (s.sparseWholePeriodAnchorBinStart a i j)
      (s.sparseWholePeriodAnchorBinEnd a i j) (s.sparseWholePeriodAnchorBin_le a i j)
      (if a.2 then q else reverseTime q) := by
  apply Subtype.ext
  unfold sparseWholePeriodAnchorBinStart sparseWholePeriodAnchorBinEnd
  rw [s.sparseWholePeriodAnchorPieceTime_val]
  let p₀ := sparseProbePhaseMeshTime m j.castSucc
  let p₁ := sparseProbePhaseMeshTime m j.succ
  rcases a with ⟨root, tag⟩
  cases tag
  · simp only [Bool.false_eq_true, ite_false]
    change 1 - ((i.val : ℝ) + ((1 - (q : ℝ)) * (p₀ : ℝ) + (q : ℝ) * (p₁ : ℝ))) / (halfPieces k : ℝ) =
      (1 - (1 - (q : ℝ))) * (s.sparseWholePeriodAnchorPieceTime (root, false) i p₁ : ℝ) +
        (1 - (q : ℝ)) * (s.sparseWholePeriodAnchorPieceTime (root, false) i p₀ : ℝ)
    simp only [s.sparseWholePeriodAnchorPieceTime_val, Bool.false_eq_true, ite_false]
    ring
  · simp only [ite_true]
    change ((i.val : ℝ) + ((1 - (q : ℝ)) * (p₀ : ℝ) + (q : ℝ) * (p₁ : ℝ))) / (halfPieces k : ℝ) =
      (1 - (q : ℝ)) * (s.sparseWholePeriodAnchorPieceTime (root, true) i p₀ : ℝ) +
        (q : ℝ) * (s.sparseWholePeriodAnchorPieceTime (root, true) i p₁ : ℝ)
    simp only [s.sparseWholePeriodAnchorPieceTime_val, ite_true]
    ring

end OpenArmWholePeriodStitch
end
end BoseEinstein
