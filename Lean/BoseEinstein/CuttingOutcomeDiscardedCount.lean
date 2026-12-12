import BoseEinstein.CuttingOutcomeMeasurement

/-!
# Particle numbers in the cut measurement

The expected discarded count is the integrated sum of the one-particle
discard probabilities. Only particles in the seam collar contribute.
-/

namespace BoseEinstein

open MeasureTheory Set
noncomputable section

theorem cuttingDiscardedCount_eq_sum {N : ℕ} (s : Fin N → Bool) :
    (cuttingDiscardedCount s : ℝ) = ∑ i, if s i then (0 : ℝ) else 1 := by
  classical
  let S := Finset.univ.filter (fun i ↦ s i = false)
  have h : cuttingDiscardedCount s = S.card := by
    unfold cuttingDiscardedCount
    apply Fintype.card_of_subtype S
    intro i
    change i ∈ S ↔ ¬ s i = true
    cases hi : s i <;> simp [S, hi]
  rw [h, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> simp

private theorem cuttingLabelProbability_mean_discarded {N : ℕ} (p : Fin N → ℝ) :
    (∑ s, cuttingLabelProbability p s * (cuttingDiscardedCount s : ℝ)) = ∑ i, (1 - p i) := by
  simp_rw [cuttingDiscardedCount_eq_sum, Finset.mul_sum, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h :
      (∑ s, if s i then cuttingLabelProbability p s else 0) +
        (∑ s, if s i then 0 else cuttingLabelProbability p s) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_cuttingLabelProbability p]
    exact Finset.sum_congr rfl (fun s _ ↦ by cases s i <;> simp)
  rw [sum_cuttingLabelProbability_fixed] at h
  linarith

/-- The mean discarded count at a single configuration. -/
theorem sum_cuttingAssignedWave_discardedCount (b : Box) (θ : Torus b.side → ℝ)
    (ψ : Configuration b → ℂ) (X : Configuration b) :
    (∑ s, (cuttingDiscardedCount s : ℝ) * ‖cuttingAssignedWave b θ s ψ X‖ ^ 2) =
      (∑ i, Real.cos (θ (X i)) ^ 2) * ‖ψ X‖ ^ 2 := by
  let p (i : Fin b.particles) := Real.sin (θ (X i)) ^ 2
  calc
    _ = (∑ s, cuttingLabelProbability p s * (cuttingDiscardedCount s : ℝ)) * ‖ψ X‖ ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [cuttingAssignedWave_norm_sq]
      change (cuttingDiscardedCount s : ℝ) * (cuttingLabelProbability p s * ‖ψ X‖ ^ 2) =
        (cuttingLabelProbability p s * (cuttingDiscardedCount s : ℝ)) * ‖ψ X‖ ^ 2
      ring
    _ = _ := by
      rw [cuttingLabelProbability_mean_discarded]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have h := Real.sin_sq_add_cos_sq (θ (X i))
      dsimp only [p]
      linarith

set_option maxHeartbeats 850000 in
/-- The discarded count measured over both spectral factors has the
mean calculated from the one-particle discard probabilities. -/
theorem cuttingOutcomeDiscardedCount_hasSum (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X) :
    HasSum (fun a : CuttingOutcome b v w ↦ (cuttingDiscardedCount a.1 : ℝ) * cuttingOutcomeWeight b v hw f a)
      (∫ X, (∑ i, Real.cos (cuttingSeamAngle b.side w (X i)) ^ 2) * ‖f.toFun X‖ ^ 2) := by
  let U (a : CuttingOutcome b v w) := (cuttingDiscardedCount a.1 : ℝ) * cuttingOutcomeWeight b v hw f a
  let F (s : Fin b.particles → Bool) := (cuttingDiscardedCount s : ℝ) * ‖(cuttingSmoothTest b v hw f s).jet.1‖ ^ 2
  have hFiber (s : Fin b.particles → Bool) : HasSum (fun a ↦ U ⟨s, a⟩) (F s) := by
    have h := cuttingProductCoefficient_norm_hasSum b v (cuttingLabelSplit s) hw f hf
      (configurationFourierBasis ⟨cuttingDiscardedCount s, b.side⟩)
    rw [cuttingAssignment_cuttingLabelSplit] at h
    exact h.mul_left (cuttingDiscardedCount s : ℝ)
  have hTot : HasSum F (∑ s, F s) := hasSum_fintype F
  have hRows : (fun s ↦ ∑' a, U ⟨s, a⟩) = F := funext fun s ↦ (hFiber s).tsum_eq
  have hU : Summable U := (summable_sigma_of_nonneg (fun a ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).2
    ⟨fun s ↦ (hFiber s).summable, by
      change Summable (fun s ↦ ∑' a, U ⟨s, a⟩)
      rw [hRows]
      exact hTot.summable⟩
  have hMean : (∑ s, F s) = ∫ X, (∑ i, Real.cos (cuttingSeamAngle b.side w (X i)) ^ 2) * ‖f.toFun X‖ ^ 2 := by
    have hI (s : Fin b.particles → Bool) :
        Integrable (fun X ↦ (cuttingDiscardedCount s : ℝ) * ‖(cuttingSmoothTest b v hw f s).toFun X‖ ^ 2) :=
      (((cuttingSmoothTest b v hw f s).memLp).integrable_norm_pow (by norm_num)).const_mul _
    simp only [F, SmoothTest.jet, norm_toLp_complex_sq, ← integral_const_mul]
    rw [← integral_finsetSum _ (fun s _ ↦ hI s)]
    simp_rw [cuttingSmoothTest_toFun, sum_cuttingAssignedWave_discardedCount]
  exact hMean ▸ hTot.sigma_of_hasSum hFiber hU

/-- At any configuration only labels in the seam collar contribute to
the conditional expected discarded count. -/
theorem sum_cuttingSeam_discardProbability_le (b : Box) {w : ℝ} (hw : 0 < w) (X : Configuration b) :
    (∑ i, Real.cos (cuttingSeamAngle b.side w (X i)) ^ 2) ≤
      ∑ i, (cuttingSeamCollar b.side w).indicator (fun _ ↦ (1 : ℝ)) (X i) := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : X i ∈ cuttingSeamCollar b.side w
  · rw [indicator_of_mem hi]
    linarith [Real.sin_sq_add_cos_sq (cuttingSeamAngle b.side w (X i)),
      sq_nonneg (Real.sin (cuttingSeamAngle b.side w (X i)))]
  · rw [indicator_of_notMem hi, cuttingSeamAngle_cos_eq_zero_off_collar b.side hw _ hi, zero_pow (by norm_num)]

end
end BoseEinstein
