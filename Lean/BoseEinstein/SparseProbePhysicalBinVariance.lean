import BoseEinstein.SparseProbePhysicalBinSchedule

/-! Uniform residual variance floors on the exact physical phase mesh. -/

namespace BoseEinstein

open MarkedSegment OAI.HardSphere.Wiener

noncomputable section

/-- A same-arm gap of a whole periods has a variance floor after
conditioning on its two bin increments. -/
theorem sparseProbe_sameArmPhysicalBin_varianceFloor (k a m : ℕ) (ha : 1 ≤ a) (hak : a ≤ k)
    (hm : 4 ≤ m) :
    sparseWholePeriodDifferenceHeat k a / (halfPieces k : ℝ) ≤
      (2 * (a : ℝ) / (halfPieces k : ℝ)) * (1 - 2 * (a : ℝ) / (halfPieces k : ℝ)) -
        1 / ((m : ℝ) * (halfPieces k : ℝ)) := by
  let h := (halfPieces k : ℝ)
  let v := sparseWholePeriodDifferenceHeat k a
  have hh : 0 < h := by dsimp only [h, halfPieces]; positivity
  have hMin : 1 ≤ (min a (k + 1 - a) : ℕ) := le_min ha (by omega)
  have hHeat : 1 / 4 ≤ v := by
    have h : ((min a (k + 1 - a) : ℕ) : ℝ) / 4 ≤ v :=
      sparseWholePeriodDifferenceHeat_ge k a ha hak
    have hm' : 1 ≤ ((min a (k + 1 - a) : ℕ) : ℝ) := by
      simpa only [Nat.cast_one] using (Nat.cast_le.mpr hMin : ((1 : ℕ) : ℝ) ≤ _)
    linarith only [h, hm']
  have hM : 1 / (m : ℝ) ≤ v := by
    refine (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : 0 < (4 : ℝ))
      (by exact_mod_cast hm)).trans hHeat
  have hHalf : h = 2 * ((k : ℝ) + 1 / 2) := by
    simp only [h, halfPieces, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hEq : (2 * (a : ℝ) / h) * (1 - 2 * (a : ℝ) / h) = (2 * v) / h := by
    have hT : ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
    unfold v sparseWholePeriodDifferenceHeat
    rw [hHalf]
    field_simp
  change v / h ≤ (2 * (a : ℝ) / h) * (1 - 2 * (a : ℝ) / h) - 1 / ((m : ℝ) * h)
  rw [hEq, ← div_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [hM]) hh.le

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The normalized Brownian times at the ends of a physical bin have
distances from their two pins at least the chronological piece depth. -/
theorem sparseWholePeriodAnchorBin_pinDepth_le (a : s.Arm) (i : Fin (s.lengths.length + 1))
    {m : ℕ} (j : Fin m) :
    let d := (sparseWholePeriodPinDepth (i.cast s.pieceCount) : ℝ) / (halfPieces k : ℝ)
    d ≤ (s.sparseWholePeriodAnchorBinStart a i j : ℝ) ∧
      d ≤ 1 - (s.sparseWholePeriodAnchorBinEnd a i j : ℝ) := by
  intro d
  let h := (halfPieces k : ℝ)
  have hh : 0 < h := by dsimp only [h, halfPieces]; positivity
  have hi := i.isLt.trans_le (le_of_eq s.pieceCount)
  have hi' : 1 + i.val ≤ halfPieces k := by omega
  have hDepth₀ := min_le_left i.val (halfPieces k - 1 - i.val)
  have hDepth₁ := min_le_right i.val (halfPieces k - 1 - i.val)
  have hd₀ : d ≤ (i.val : ℝ) / h := by
    apply div_le_div_of_nonneg_right _ hh.le
    exact_mod_cast hDepth₀
  have hd₁ : d ≤ (h - 1 - (i.val : ℝ)) / h := by
    apply div_le_div_of_nonneg_right _ hh.le
    have hSub : ((halfPieces k - 1 - i.val : ℕ) : ℝ) = h - 1 - (i.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hSub]
    exact_mod_cast hDepth₁
  let p₀ := sparseProbePhaseMeshTime m j.castSucc
  let p₁ := sparseProbePhaseMeshTime m j.succ
  have hLeft (p : Time) : d ≤ ((i.val : ℝ) + (p : ℝ)) / h :=
    hd₀.trans (div_le_div_of_nonneg_right (by linarith only [p.property.1]) hh.le)
  have hRight (p : Time) : d ≤ 1 - ((i.val : ℝ) + (p : ℝ)) / h := by
    rw [show 1 - ((i.val : ℝ) + (p : ℝ)) / h = (h - ((i.val : ℝ) + (p : ℝ))) / h by field_simp]
    exact hd₁.trans (div_le_div_of_nonneg_right (by linarith only [p.property.2]) hh.le)
  unfold sparseWholePeriodAnchorBinStart sparseWholePeriodAnchorBinEnd
  rw [s.sparseWholePeriodAnchorPieceTime_val, s.sparseWholePeriodAnchorPieceTime_val]
  cases a.2
  · simp only [Bool.false_eq_true, ite_false, sub_sub_cancel]
    exact ⟨hRight p₁, hLeft p₀⟩
  · simp only [ite_true]
    exact ⟨hLeft p₀, hRight p₁⟩

private theorem sparseProbe_harmonicPinVariance_le {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x + y) (he₁ : e ≤ x) (he₂ : e ≤ y) :
    e / 2 ≤ x * y / (x + y) := by
  apply (le_div_iff₀ h).mpr
  have h₁ := mul_le_mul_of_nonneg_right he₁ hy
  have h₂ := mul_le_mul_of_nonneg_right he₂ hx
  nlinarith only [h₁, h₂]

/-- One tested bin leaves a variance of at least half its normalized
depth after conditioning on the entire bin increment path. -/
theorem sparseWholePeriodAnchorBin_residualFloor (a : s.Arm) (i : Fin (s.lengths.length + 1))
    {m : ℕ} (j : Fin m) (hSmall : 1 < m * halfPieces k) :
    let s₀ := (s.sparseWholePeriodAnchorBinStart a i j : ℝ)
    let t₀ := (s.sparseWholePeriodAnchorBinEnd a i j : ℝ)
    ((sparseWholePeriodPinDepth (i.cast s.pieceCount) : ℝ) / (halfPieces k : ℝ)) / 2 ≤
      s₀ * (1 - t₀) / (1 - (t₀ - s₀)) := by
  intro s₀ t₀
  have hd := s.sparseWholePeriodAnchorBin_pinDepth_le a i j
  have hWidth := s.sparseWholePeriodAnchorBin_width a i j
  have hMul : 1 < (m : ℝ) * (halfPieces k : ℝ) := by exact_mod_cast hSmall
  have hOne : (1 : ℝ) / ((m : ℝ) * (halfPieces k : ℝ)) < 1 :=
    (div_lt_one (by linarith only [hMul])).mpr hMul
  have hNeg : 0 ≤ 1 - t₀ := sub_nonneg.mpr (s.sparseWholePeriodAnchorBinEnd a i j).property.2
  have hPos : 0 < s₀ + (1 - t₀) := by
    change t₀ - s₀ = _ at hWidth
    linarith only [hWidth, hOne]
  rw [show 1 - (t₀ - s₀) = s₀ + (1 - t₀) by ring]
  exact sparseProbe_harmonicPinVariance_le (s.sparseWholePeriodAnchorBinStart a i j).property.1
    hNeg hPos hd.1 hd.2

end OpenArmWholePeriodStitch
end
end BoseEinstein
