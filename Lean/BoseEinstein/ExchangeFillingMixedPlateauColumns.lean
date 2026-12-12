import BoseEinstein.ExchangeFillingOutputComparisonSupport

/-! Local exclusion survives taking any spectator partial-trace column. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

/-- A support condition depending on the retained coordinates is inherited by
each spectator column of the full wave. -/
theorem ae_localExchangeOutputColumn_support (b : Box) (P : Configuration b → Prop)
    (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν)) (q : Lp ℂ 2 ν)
    (hF : ∀ᵐ z ∂((volume : Measure (Configuration b)).prod ν), f z = 0 ∨ P z.1) :
    ∀ᵐ X ∂(volume : Measure (Configuration b)), localExchangeOutputColumn f q X = 0 ∨ P X := by
  have hZero : ∀ᵐ z ∂((volume : Measure (Configuration b)).prod ν), ¬ P z.1 → f z = 0 :=
    hF.mono fun _ hz hn ↦ hz.resolve_right hn
  filter_upwards [localExchangeOutputColumn_ae f q, Measure.ae_ae_of_ae_prod hZero] with X hX hSlice
  by_cases h : P X
  · exact Or.inr h
  left
  rw [hX]
  refine (integral_congr_ae ?_).trans (integral_zero Y ℂ)
  filter_upwards [hSlice] with y hy
  simp only [hy h, mul_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- If the actual columns exclude near pairs on the selected plateau, the
spectral trial has zero interaction energy on the plateau after any mixture. -/
theorem exchangeFillingFockOfColumns_localGridPairEnergyMean_eq_zero_of_columns
    {L : SideLength} {C : ℕ → Type} (v : BoundedRepulsion)
    (u : ∀ n, C n → hilbertFormDomain ⟨n, L⟩ (.bounded v))
    (hu : ∀ n, Summable (fun i ↦ ‖u n i‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (u n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ)))
    (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ))
    (hCore : ∀ n k, ∀ᵐ X ∂(volume : Measure (Configuration ⟨n, L⟩)),
      (formEmbedding ⟨n, L⟩ (.bounded v) (u n k)).val X = 0 ∨
        ∀ i j : Fin n, i ≠ j → X ∈ localTorusGridPairSupport ⟨n, L⟩ base l cells i j →
          v.range < torusDistance L (X i) (X j)) :
    (exchangeFillingFockOfColumns (L := L) (v := .bounded v) (C := C) u hu hMass hNumber).localGridPairEnergyMean
      base l cells = 0 := by
  let U := exchangeFillingFockOfColumns (L := L) (v := .bounded v) (C := C) u hu hMass hNumber
  change (∑' n, U.weightedSectorObservable (fun _ t ↦ t.localGridPairEnergyMean base l cells) n) = _
  have h (n : ℕ) : U.weightedSectorObservable (fun _ t ↦ t.localGridPairEnergyMean base l cells) n = 0 := by
    let b : Box := ⟨n, L⟩
    let G := localTorusGridPairEnergy b base l cells (.bounded v)
    obtain ⟨D, _, hD⟩ := (Interaction.bounded v).pairEnergy_bounded b
    have hg := measurable_localTorusGridPairEnergy b base l cells (.bounded v)
    have hg₀ := localTorusGridPairEnergy_nonneg b base l cells (.bounded v)
    have hgD (X : Configuration b) : G X ≤ D :=
      (localTorusGridPairEnergy_le_pairEnergy b base l cells (.bounded v) X).trans (hD X)
    have hTrace := exchangeFillingFockOfColumns_weightedPositionTest u hu hMass hNumber n G hg hg₀ hgD
      (fun σ X ↦ localTorusGridPairEnergy_relabelConfiguration b base l cells (.bounded v) σ X)
    trans (∑' j, ∫ X, G X * ‖(formEmbedding b (.bounded v) (u n j)).val X‖ ^ 2)
    · exact hTrace
    · have hz (j : C n) : (∫ X, G X * ‖(formEmbedding b (.bounded v) (u n j)).val X‖ ^ 2) = 0 := by
        trans (∫ _ : Configuration b, (0 : ℝ))
        swap
        · exact integral_zero _ _
        apply integral_congr_ae
        filter_upwards [hCore n j] with X hX
        rcases hX with hX | hX
        · rw [hX, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        · change localTorusGridPairEnergy b base l cells (.bounded v) X *
            ‖(formEmbedding b (.bounded v) (u n j)).val X‖ ^ 2 = 0
          rw [localTorusGridPairEnergy_bounded_eq_zero_of_local_exclusion b base l cells v X hX, zero_mul]
      simp only [hz, tsum_zero]
  simp only [h, tsum_zero]

end
end BoseEinstein
