import BoseEinstein.SparseProbeInitialBathCellGeometry

/-! Localize the initial retained-anchor contact losses without taking
an expectation conditional on the anchors. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private sparseProbeBathMoves sparseProbeBathVisits from BoseEinstein.SparseProbeInitialBathCellGeometry

noncomputable section

private theorem sparseProbe_initialContact_moves_and_visits (L : SideLength)
    (center anchor : Torus L) (new old : ConfigurationPath 1 L)
    {R rStay rClear rVisit : ℝ}
    (hNear : torusDistance L center anchor + rStay + R ≤ rVisit)
    (hGap : R + rStay + rClear < torusDistance L anchor (old 0 0))
    (hStay : ∀ t : Time, torusDistance L anchor (new t 0) ≤ rStay)
    (hContact : (new, old) ∈ sparseProbeBinContact L R) :
    old ∈ sparseProbeBathMoves L rClear ∧ old ∈ sparseProbeBathVisits L center rVisit := by
  refine ⟨sparseProbe_initialContact_forcesBathDisplacement L anchor new old hGap hStay hContact, ?_⟩
  obtain ⟨q, hq⟩ := hContact
  refine ⟨q, ?_⟩
  have h₁ := torusDistance_triangle L center anchor (old q 0)
  have h₂ := torusDistance_triangle L anchor (new q 0) (old q 0)
  change torusDistance L (new q 0) (old q 0) ≤ R at hq
  linarith only [h₁, h₂, hq, hStay q, hNear]

/-- Initial contact with the unchanged bath is paid either by the
single new-proposal escape event or by a nearby old bath path that
crosses the clearance radius. The latter is counted at most M times
per cell, even for anchors and paths chosen from the old sample. -/
theorem sparseProbe_initialRetainedContact_le {I J K : Type*} [Fintype I] [Fintype K]
    (L : SideLength) (center : I → Torus L) (anchor : J → Torus L)
    (active : I → Finset J) (M : ℕ) (hM : ∀ i, (active i).card ≤ M)
    (path : J → ConfigurationPath 1 L) (bath : K → ConfigurationPath 1 L)
    (eligible : J → K → Prop) {R rStay rClear rVisit : ℝ}
    (hNear : ∀ i j, j ∈ active i → torusDistance L (center i) (anchor j) + rStay + R ≤ rVisit)
    (hGap : ∀ i j, j ∈ active i → ∀ h, eligible j h →
      R + rStay + rClear < torusDistance L (anchor j) (bath h 0 0)) :
    (∑ i, ∑ j ∈ active i, (if ∃ h : K, eligible j h ∧ (path j, bath h) ∈ sparseProbeBinContact L R
      then 1 else 0 : ℝ≥0∞)) ≤
      (∑ i, ∑ j ∈ active i, (if ∃ t : Time, rStay < torusDistance L (anchor j) (path j t 0) then 1 else 0 : ℝ≥0∞)) +
      (M : ℝ≥0∞) * ∑ h : K, sparseProbeInitialBathCellCount L center rClear rVisit (bath h) := by
  classical
  let F (i : I) (h : K) := (sparseProbeBathMoves L rClear).indicator
    (fun γ ↦ (sparseProbeBathVisits L (center i) rVisit).indicator (fun _ ↦ (1 : ℝ≥0∞)) γ) (bath h)
  let C (j : J) : ℝ≥0∞ :=
    if ∃ h : K, eligible j h ∧ (path j, bath h) ∈ sparseProbeBinContact L R then 1 else 0
  let E (j : J) : ℝ≥0∞ :=
    if ∃ t : Time, rStay < torusDistance L (anchor j) (path j t 0) then 1 else 0
  have hOne (i : I) (j : J) (hj : j ∈ active i) : C j ≤ E j + ∑ h, F i h := by
    by_cases hEscape : ∃ t : Time, rStay < torusDistance L (anchor j) (path j t 0)
    · unfold E
      rw [ite_eq_left hEscape]
      have hC : C j ≤ 1 := by unfold C; split <;> simp
      exact hC.trans (le_add_of_nonneg_right bot_le)
    · by_cases hContact : ∃ h : K, eligible j h ∧ (path j, bath h) ∈ sparseProbeBinContact L R
      · unfold C E
        rw [ite_eq_left hContact, ite_eq_right hEscape, zero_add]
        obtain ⟨h, he, hc⟩ := hContact
        have hStay (t : Time) : torusDistance L (anchor j) (path j t 0) ≤ rStay :=
          le_of_not_gt fun ht ↦ hEscape ⟨t, ht⟩
        have hBoth := sparseProbe_initialContact_moves_and_visits L (center i) (anchor j) (path j) (bath h)
          (hNear i j hj) (hGap i j hj h he) hStay hc
        have hTerm : F i h = 1 := by
          unfold F
          rw [indicator_of_mem hBoth.1 _, indicator_of_mem hBoth.2 _]
        rw [← hTerm]
        exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ h)
      · unfold C
        rw [ite_eq_right hContact]
        exact bot_le
  have hCell (i : I) : (∑ j ∈ active i, C j) ≤
      (∑ j ∈ active i, E j) + (M : ℝ≥0∞) * ∑ h, F i h := by
    refine (Finset.sum_le_sum fun j hj ↦ hOne i j hj).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul' (by exact_mod_cast hM i) le_rfl)
  have hRewrite (h : K) : (∑ i, F i h) = sparseProbeInitialBathCellCount L center rClear rVisit (bath h) := by
    by_cases hm : bath h ∈ sparseProbeBathMoves L rClear
    · simp only [F, sparseProbeInitialBathCellCount, indicator_of_mem hm]
    · simp only [F, sparseProbeInitialBathCellCount, indicator_of_notMem hm, Finset.sum_const_zero]
  change (∑ i, ∑ j ∈ active i, C j) ≤ _
  refine (Finset.sum_le_sum fun i _ ↦ hCell i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (f := F)]
  simp_rw [hRewrite]
  rfl

end
end BoseEinstein
