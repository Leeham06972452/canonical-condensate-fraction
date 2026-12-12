import BoseEinstein.ExchangeFillingScreeningCountsWave

/-! The number-entropy moment is controlled by the labels in the mixing region. -/

namespace BoseEinstein

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem abs_localExchangePhysicalCount_sub_le_active (r s : ι → Bool) (active : Finset ι)
    (hOutside : ∀ i ∉ active, r i = s i) :
    |(localExchangePhysicalCount r : ℝ) - (localExchangePhysicalCount s : ℝ)| ≤ (active.card : ℝ) := by
  have hTerm (i : ι) : |(if r i then 0 else (1 : ℝ)) - (if s i then 0 else 1)| ≤
      if i ∈ active then 1 else 0 := by
    by_cases hi : i ∈ active
    · cases r i <;> cases s i <;> norm_num [hi]
    · rw [hOutside i hi]
      simp [hi]
  have hCast (q : ι → Bool) : (localExchangePhysicalCount q : ℝ) =
      ∑ i, if q i then (0 : ℝ) else 1 := by
    rw [localExchangePhysicalCount, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by cases q i <;> simp)
  have hCard : (∑ i : ι, if i ∈ active then (1 : ℝ) else 0) = (active.card : ℝ) := by
    simp only [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hCast r, hCast s, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hTerm i).trans_eq hCard)

private theorem exists_exchangeFilling_inputAssignment_of_output_nonzero
    (φ : ι → ℝ) (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (discard out : ι → Bool)
    (hOut : localExchangeScreenedRotation φ θ ψ discard out ≠ 0) :
    ∃ s, localExchangeTensor (fun i ↦ if discard i then 0 else φ i) out s ≠ 0 ∧
      localExchangeScreenedWave θ ψ discard s ≠ 0 := by
  by_contra! hc
  apply hOut
  unfold localExchangeScreenedRotation localExchangeAmplitude
  apply Finset.sum_eq_zero
  intro s _
  by_cases hT : localExchangeTensor (fun i ↦ if discard i then 0 else φ i) out s = 0
  · rw [hT, zero_mul]
  · rw [hc s hT, mul_zero]

/-- A nonzero screened output cannot assign a discarded label to the
physical species. This uses that physical inputs are never screened. -/
theorem exchangeFilling_discardedLabel_is_auxiliary
    (φ : ι → ℝ) (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (discard out : ι → Bool) (hθ : ∀ s i, s i = false → θ s i = 0)
    (hOut : localExchangeScreenedRotation φ θ ψ discard out ≠ 0)
    (i : ι) (hi : discard i = true) : out i = true := by
  obtain ⟨s, hT, hF⟩ := exists_exchangeFilling_inputAssignment_of_output_nonzero φ θ ψ discard out hOut
  have hFixed : out i = s i := by
    by_contra hNe
    exact hT (localExchangeTensor_eq_zero_of_fixed _ out s i (by simp [hi]) hNe)
  cases hsi : s i with
  | true => exact hFixed.trans hsi
  | false =>
    have hA : exchangeScreenAssignmentAmplitude (θ s) discard = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hθ s i hsi])
    exact (hF (by simp [localExchangeScreenedWave, hA])).elim

/-- The expected absolute deviation of the physical number is at most
the number of labels that meet the mixing region, times the input mass. -/
theorem sum_exchangeFilling_physicalNumberDeviation_le_active
    (φ : ι → ℝ) (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (active : Finset ι) (j : ℕ) (hφ : ∀ i ∉ active, φ i = 0)
    (hInput : ∀ s, ψ s ≠ 0 → localExchangePhysicalCount s = j) :
    (∑ d : ι → Bool, ∑ out : ι → Bool,
      |(localExchangePhysicalCount out : ℝ) - (j : ℝ)| *
        ‖localExchangeScreenedRotation φ θ ψ d out‖ ^ 2) ≤
      (active.card : ℝ) * ∑ s : ι → Bool, ‖ψ s‖ ^ 2 := by
  calc
    _ ≤ ∑ d : ι → Bool, ∑ out : ι → Bool, (active.card : ℝ) *
        ‖localExchangeScreenedRotation φ θ ψ d out‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro out _
      by_cases hOut : localExchangeScreenedRotation φ θ ψ d out = 0
      · simp [hOut]
      · obtain ⟨s, hT, hF⟩ :=
          exists_exchangeFilling_inputAssignment_of_output_nonzero φ θ ψ d out hOut
        have hψ : ψ s ≠ 0 := fun hz ↦ hF (by simp [localExchangeScreenedWave, hz])
        have hFix (i : ι) (hi : i ∉ active) : out i = s i := by
          by_contra hNe
          exact hT (localExchangeTensor_eq_zero_of_fixed _ out s i (by simp [hφ i hi]) hNe)
        have h := abs_localExchangePhysicalCount_sub_le_active out s active hFix
        rw [hInput s hψ] at h
        exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by simp only [← Finset.mul_sum, sum_localExchangeScreenedRotation_norm_sq]

end
end BoseEinstein
