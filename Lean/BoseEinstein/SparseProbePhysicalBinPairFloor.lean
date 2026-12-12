import BoseEinstein.SparseProbePhysicalBinVariance

/-! The nondegenerate Gaussian parameters of each equal-phase physical pair. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MarkedSegment OAI.HardSphere.Wiener

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Start-time gap for two bins read in the actual orientation of one
arm, with the pieces listed in anchor order. -/
theorem sparseWholePeriodAnchorBin_start_gap (a : s.Arm) (i j : Fin (s.lengths.length + 1))
    {m : ℕ} (p : Fin m) :
    (s.sparseWholePeriodAnchorBinStart a j p : ℝ) - (s.sparseWholePeriodAnchorBinStart a i p : ℝ) =
      (if a.2 then (j.val : ℝ) - i.val else (i.val : ℝ) - j.val) / (halfPieces k : ℝ) := by
  unfold sparseWholePeriodAnchorBinStart
  rw [s.sparseWholePeriodAnchorPieceTime_val, s.sparseWholePeriodAnchorPieceTime_val]
  cases a.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- An actual same-arm same-phase pair has disjoint bins, separated by
a positive whole number of periods in the arm's orientation. -/
theorem sparseWholePeriod_sameArmBin_floor (a : s.Arm) (i j : Fin (s.lengths.length + 1))
    (hOrder : if a.2 then i.val < j.val else j.val < i.val)
    (hPhase : (s.edgeIndex (.inl (a, i))).1 = (s.edgeIndex (.inl (a, j))).1)
    {m : ℕ} (p : Fin m) (hm : 4 ≤ m) :
    let s₀ := s.sparseWholePeriodAnchorBinStart a i p
    let s₁ := s.sparseWholePeriodAnchorBinEnd a i p
    let t₀ := s.sparseWholePeriodAnchorBinStart a j p
    ∃ g : ℕ, 1 ≤ g ∧ g ≤ k ∧ s₁ ≤ t₀ ∧
      (t₀ : ℝ) - (s₀ : ℝ) = 2 * (g : ℝ) / (halfPieces k : ℝ) ∧
      0 < sparseWholePeriodDifferenceHeat k g / (halfPieces k : ℝ) ∧
      sparseWholePeriodDifferenceHeat k g / (halfPieces k : ℝ) ≤
        (((t₀ : ℝ) - (s₀ : ℝ)) * (1 - ((t₀ : ℝ) - (s₀ : ℝ)))) - ((s₁ : ℝ) - (s₀ : ℝ)) := by
  intro s₀ s₁ t₀
  have hi := i.isLt.trans_le (le_of_eq s.pieceCount)
  have hj := j.isLt.trans_le (le_of_eq s.pieceCount)
  let d := if a.2 then j.val - i.val else i.val - j.val
  have hParity := s.sparseWholePeriod_sameArm_phase_parity a i j hPhase
  have hd : 0 < d ∧ d ≤ 2 * k ∧ d % 2 = 0 := by
    unfold halfPieces at hi hj
    cases hA : a.2
    · simp only [hA, Bool.false_eq_true, ite_false] at hOrder
      simp only [d, hA, Bool.false_eq_true, ite_false]
      omega
    · simp only [hA, ite_true] at hOrder
      simp only [d, hA, ite_true]
      omega
  let g := d / 2
  have hg : 1 ≤ g ∧ g ≤ k := by dsimp only [g]; omega
  have hgd : d = 2 * g := by dsimp only [g]; omega
  have hGap : (t₀ : ℝ) - (s₀ : ℝ) = 2 * (g : ℝ) / (halfPieces k : ℝ) := by
    change (s.sparseWholePeriodAnchorBinStart a j p : ℝ) - (s.sparseWholePeriodAnchorBinStart a i p : ℝ) = _
    rw [s.sparseWholePeriodAnchorBin_start_gap a i j p]
    have hDiff : (if a.2 then (j.val : ℝ) - i.val else (i.val : ℝ) - j.val) = (d : ℝ) := by
      cases hA : a.2
      · simp only [hA, Bool.false_eq_true, ite_false] at hOrder
        simp only [d, hA, Bool.false_eq_true, ite_false, Nat.cast_sub hOrder.le]
      · simp only [hA, ite_true] at hOrder
        simp only [d, hA, ite_true, Nat.cast_sub hOrder.le]
    rw [hDiff, hgd, Nat.cast_mul, Nat.cast_ofNat]
  have hWidth : (s₁ : ℝ) - (s₀ : ℝ) = 1 / ((m : ℝ) * (halfPieces k : ℝ)) :=
    s.sparseWholePeriodAnchorBin_width a i p
  have hh : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPre : 1 / (m : ℝ) ≤ 2 * (g : ℝ) := by
    have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hg₁ : 1 ≤ (g : ℝ) := by exact_mod_cast hg.1
    have hOne := (div_le_one hm₀).mpr hm₁
    linarith only [hOne, hg₁]
  have hDisj : s₁ ≤ t₀ := by
    change (s₁ : ℝ) ≤ (t₀ : ℝ)
    apply le_of_sub_nonneg
    have h := div_le_div_of_nonneg_right hPre hh.le
    rw [div_div, ← hWidth, ← hGap] at h
    linarith only [h]
  have hPos : 0 < sparseWholePeriodDifferenceHeat k g := by
    have hMin : 0 < (min g (k + 1 - g) : ℕ) := lt_min (by omega) (by omega)
    exact (div_pos (Nat.cast_pos.mpr hMin) (by norm_num : 0 < (4 : ℝ))).trans_le
      (sparseWholePeriodDifferenceHeat_ge k g hg.1 hg.2)
  refine ⟨g, hg.1, hg.2, hDisj, hGap, div_pos hPos hh, ?_⟩
  rw [hGap, hWidth]
  exact sparseProbe_sameArmPhysicalBin_varianceFloor k g m hg.1 hg.2 hm

/-- For a simultaneous cross-arm pair the two piece depths have
positive sum. Choosing the deeper bin gives a lower variance bound
at a quarter of that normalized sum. -/
theorem sparseWholePeriod_crossArmBin_floor (a c : s.Arm) (hac : a.2 ≠ c.2)
    (i j : Fin (s.lengths.length + 1))
    (hPhase : (s.edgeIndex (.inl (a, i))).1 = (s.edgeIndex (.inl (c, j))).1)
    {m : ℕ} (p : Fin m) (hm : 1 < m * halfPieces k) :
    let d := (sparseWholePeriodPinDepth (i.cast s.pieceCount) : ℝ) +
      (sparseWholePeriodPinDepth (j.cast s.pieceCount) : ℝ)
    let floor := d / (4 * (halfPieces k : ℝ))
    let V (a : s.Arm) (i : Fin (s.lengths.length + 1)) :=
      let x := (s.sparseWholePeriodAnchorBinStart a i p : ℝ)
      let y := (s.sparseWholePeriodAnchorBinEnd a i p : ℝ)
      x * (1 - y) / (1 - (y - x))
    0 < floor ∧ (floor ≤ V a i ∨ floor ≤ V c j) := by
  intro d floor V
  have hI := s.sparseWholePeriod_crossArm_interior a c hac i j hPhase
  have hPos (q : Fin (s.lengths.length + 1)) (hq : 0 < q.val ∧ q.val + 1 < halfPieces k) :
      0 < (sparseWholePeriodPinDepth (q.cast s.pieceCount) : ℝ) := by
    apply Nat.cast_pos.mpr
    change 0 < min q.val (halfPieces k - 1 - q.val)
    have h' := hq.2
    exact lt_min hq.1 (by omega)
  have hd : 0 < d := by
    dsimp only [d]
    rcases hI with hi | hj
    · exact add_pos_of_pos_of_nonneg (hPos i hi) (Nat.cast_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (hPos j hj)
  have hh : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  refine ⟨div_pos hd (by positivity), ?_⟩
  have factor (x : ℝ) (hx : d ≤ 2 * x) : floor ≤ x / (halfPieces k : ℝ) / 2 := by
    unfold floor
    rw [div_div, div_le_div_iff₀ (by positivity : 0 < 4 * (halfPieces k : ℝ))
      (by positivity : 0 < (halfPieces k : ℝ) * 2)]
    nlinarith only [mul_le_mul_of_nonneg_right hx hh.le]
  by_cases h : (sparseWholePeriodPinDepth (i.cast s.pieceCount) : ℝ) ≤
      (sparseWholePeriodPinDepth (j.cast s.pieceCount) : ℝ)
  · exact Or.inr ((factor _ (by unfold d; linarith only [h])).trans (s.sparseWholePeriodAnchorBin_residualFloor c j p hm))
  · exact Or.inl ((factor _ (by unfold d; linarith only [lt_of_not_ge h])).trans
      (s.sparseWholePeriodAnchorBin_residualFloor a i p hm))

end
end BoseEinstein.OpenArmWholePeriodStitch
