import BoseEinstein.ExchangeFillingMixedPlateauColumns
import BoseEinstein.ExchangeFillingIdealInputNumber

/-! Finite kinetic and quadratic number moments control bounded auxiliary form energy. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical BigOperators ENNReal

noncomputable section

/-- The periodized pair expectation of an auxiliary wave is bounded by the
square particle count times its mass, with a single constant for all sectors. -/
theorem exists_exchangeFillingBoundedColumnEnergy_le (L : SideLength) (v : BoundedRepulsion) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (u : hilbertFormDomain ⟨n, L⟩ (.bounded v)),
      quadraticEnergy ⟨n, L⟩ (.bounded v) (hilbertJetEquiv ⟨n, L⟩ u.val) ≤
        (∑ d : Direction ⟨n, L⟩, ‖(hilbertJetEquiv ⟨n, L⟩ u.val).2 d‖ ^ 2) +
          C * (n : ℝ) ^ 2 * ‖formEmbedding ⟨n, L⟩ (.bounded v) u‖ ^ 2 := by
  obtain ⟨C, hC, hPotential⟩ := v.periodize_bounded L
  refine ⟨C, hC, ?_⟩
  intro n u
  let b : Box := ⟨n, L⟩
  let ψ := (hilbertJetEquiv b u.val).1
  have hPair (X : Configuration b) : (Interaction.bounded v).pairEnergy b X ≤ C * (n : ℝ) ^ 2 := by
    unfold Interaction.pairEnergy
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, C := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), C :=
            Finset.sum_le_sum (fun j _ ↦ hPotential (X i - X j))
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ hC)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  change _ ≤ (∑ d : Direction b, ‖(hilbertJetEquiv b u.val).2 d‖ ^ 2) +
    C * (n : ℝ) ^ 2 * ‖ψ‖ ^ 2
  unfold quadraticEnergy
  apply add_le_add_right
  have hInt := integrable_weighted_norm_sq _ ((Interaction.bounded v).measurable_pairEnergy b)
    ((Interaction.bounded v).pairEnergy_nonneg b) hPair ψ
  have hInt' := integrable_weighted_norm_sq (fun _ : Configuration b ↦ C * (n : ℝ) ^ 2)
    measurable_const (fun _ ↦ by positivity) (fun _ ↦ le_rfl) ψ
  have hL := integral_mono hInt hInt' (fun X ↦ mul_le_mul_of_nonneg_right (hPair X) (sq_nonneg _))
  have hNorm := norm_toLp_complex_sq (Lp.memLp ψ)
  rw [Lp.toLp_coeFn] at hNorm
  exact hL.trans_eq (by rw [integral_const_mul, hNorm])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- In a true mixed auxiliary output, a finite total kinetic moment and
the quadratic number moment suffice for total bounded-form energy summability. -/
theorem exchangeFillingFockOfColumns_weightedSectorEnergy_summable_of_kinetic_numberSq
    {L : SideLength} {C : ℕ → Type} (v : BoundedRepulsion)
    (u : ∀ n, C n → hilbertFormDomain ⟨n, L⟩ (.bounded v))
    (hu : ∀ n, Summable (fun j ↦ ‖u n j‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (u n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ)))
    (hNumberSq : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ) ^ 2))
    (hK : Summable (fun n ↦ ∑' j,
      ∑ d : Direction ⟨n, L⟩, ‖(hilbertJetEquiv ⟨n, L⟩ (u n j).val).2 d‖ ^ 2)) :
    Summable (exchangeFillingFockOfColumns (L := L) (v := .bounded v) (C := C) u hu hMass hNumber).weightedSectorEnergy := by
  let U := exchangeFillingFockOfColumns (L := L) (v := .bounded v) (C := C) u hu hMass hNumber
  obtain ⟨B, hB, hBound⟩ := exists_exchangeFillingBoundedColumnEnergy_le L v
  let K (n : ℕ) (j : C n) := ∑ d : Direction ⟨n, L⟩, ‖(hilbertJetEquiv ⟨n, L⟩ (u n j).val).2 d‖ ^ 2
  let Q (n : ℕ) (j : C n) := ‖formEmbedding ⟨n, L⟩ (.bounded v) (u n j)‖ ^ 2
  let E (n : ℕ) (j : C n) :=
    quadraticEnergy ⟨n, L⟩ (.bounded v) (hilbertJetEquiv ⟨n, L⟩ (u n j).val)
  have hK₀ (n : ℕ) (j : C n) : 0 ≤ K n j := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hKS (n : ℕ) : Summable (K n) := (hu n).of_nonneg_of_le (hK₀ n) (fun j ↦ by
    change K n j ≤ ‖(u n j).val‖ ^ 2
    rw [hilbertJet_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _))
  have hQS (n : ℕ) : Summable (Q n) :=
    scatteringTrial_summable_map_normSq (u n) (hu n) _
  have hES (n : ℕ) : Summable (E n) :=
    ((hKS n).add ((hQS n).mul_left (B * (n : ℝ) ^ 2))).of_nonneg_of_le
      (fun _ ↦ quadraticEnergy_nonneg _ _ _) (fun j ↦ hBound n (u n j))
  have hTot : Summable (fun n ↦ (∑' j, K n j) + B * (scatteringTrialSectorMass (u n) * (n : ℝ) ^ 2)) :=
    hK.add (hNumberSq.mul_left B)
  apply hTot.of_nonneg_of_le
  · intro n
    change 0 ≤ U.weightedSectorEnergy n
    rw [exchangeFillingFockOfColumns_weightedSectorEnergy]
    exact tsum_nonneg (fun _ ↦ quadraticEnergy_nonneg _ _ _)
  · intro n
    change U.weightedSectorEnergy n ≤ _
    rw [exchangeFillingFockOfColumns_weightedSectorEnergy]
    have h := (hES n).tsum_le_tsum (fun j ↦ hBound n (u n j))
      ((hKS n).add ((hQS n).mul_left (B * (n : ℝ) ^ 2)))
    refine h.trans_eq ?_
    rw [Summable.tsum_add (hKS n) ((hQS n).mul_left (B * (n : ℝ) ^ 2)), tsum_mul_left]
    change _ + (B * (n : ℝ) ^ 2) * scatteringTrialSectorMass (u n) =
      _ + B * (scatteringTrialSectorMass (u n) * (n : ℝ) ^ 2)
    ring

end
end BoseEinstein
