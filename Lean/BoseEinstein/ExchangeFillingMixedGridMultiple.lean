import BoseEinstein.ExchangeFillingMixedPositionTest

/-! The actual mixed auxiliary spectral count in the centered grid. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns
open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

/-- The grid multiple-count function is measurable, bounded and symmetric. -/
theorem exchangeGridMultipleCountTest_properties
    (b : Box) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    let g := exchangeGridMultipleCountTest b base l cells
    Measurable g ∧ (∀ X, 0 ≤ g X) ∧ (∀ X, g X ≤ (cells.card : ℝ) * b.particles) ∧
      ∀ σ : Equiv.Perm (Fin b.particles), ∀ X, g (relabelConfiguration b σ X) = g X := by
  intro g
  let Q (k : Fin 3 → ℤ) := localTorusPositionLift b.side ⁻¹' localHalfOpenCube (localGridOrigin base l k) l
  let N (k : Fin 3 → ℤ) (X : Configuration b) := (localMultipleCount (Q k) X : ℝ)
  have hQ (k : Fin 3 → ℤ) : MeasurableSet (Q k) := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube _ _)
  have hN (k : Fin 3 → ℤ) : Measurable (N k) := measurable_localMultipleCount_real (hQ k)
  have hN₀ (k : Fin 3 → ℤ) (X : Configuration b) : 0 ≤ N k X := Nat.cast_nonneg _
  have hNB (k : Fin 3 → ℤ) (X : Configuration b) : N k X ≤ b.particles := by
    change (localMultipleCount (Q k) X : ℝ) ≤ (b.particles : ℝ)
    exact_mod_cast (localMultipleCount_le_labels (Q k) X).trans_eq (Fintype.card_fin b.particles)
  refine ⟨Finset.measurable_fun_sum _ (fun k _ ↦ hN k), fun X ↦ Finset.sum_nonneg (fun k _ ↦ hN₀ k X), ?_, ?_⟩
  · intro X
    calc
      _ ≤ ∑ k ∈ cells, (b.particles : ℝ) := Finset.sum_le_sum (fun k _ ↦ hNB k X)
      _ = _ := by simp
  · intro σ X
    apply Finset.sum_congr rfl
    intro k _
    change ((if 2 ≤ localNumber (Q k) (relabelConfiguration b σ X) then
      localNumber (Q k) (relabelConfiguration b σ X) else 0 : ℕ) : ℝ) =
      ((if 2 ≤ localNumber (Q k) X then localNumber (Q k) X else 0 : ℕ) : ℝ)
    exact congrArg (fun q : ℕ ↦ ((if 2 ≤ q then q else 0 : ℕ) : ℝ))
      (localNumber_relabelConfiguration b (Q k) σ X)

theorem localTorusGridMultipleCountMean_eq_integral_test
    (b : Box) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) (ψ : ConfigurationL2 b) :
    localTorusGridMultipleCountMean b base l cells ψ =
      ∫ X, exchangeGridMultipleCountTest b base l cells X * ‖ψ X‖ ^ 2 := by
  let Q (k : Fin 3 → ℤ) := localTorusPositionLift b.side ⁻¹' localHalfOpenCube (localGridOrigin base l k) l
  let N (k : Fin 3 → ℤ) (X : Configuration b) := (localMultipleCount (Q k) X : ℝ)
  have hQ (k : Fin 3 → ℤ) : MeasurableSet (Q k) := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube _ _)
  have hInt (k : Fin 3 → ℤ) := integrable_weighted_norm_sq (N k) (measurable_localMultipleCount_real (hQ k))
    (fun _ ↦ Nat.cast_nonneg _) (M := (b.particles : ℝ)) (fun X ↦ by
      change (localMultipleCount (Q k) X : ℝ) ≤ (b.particles : ℝ)
      exact_mod_cast (localMultipleCount_le_labels (Q k) X).trans_eq (Fintype.card_fin b.particles)) ψ
  unfold localTorusGridMultipleCountMean
  change (∑ k ∈ cells, ∫ X, N k X * ‖ψ X‖ ^ 2) = _
  rw [← integral_finsetSum _ (fun k _ ↦ hInt k)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun X ↦ (Finset.sum_mul _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The multiple count of the mixed physical spectral marginal equals the
weighted readout of its actual occupation-sector columns. -/
theorem exchangeFillingFockOfMixedColumns_localGridMultipleCountMean
    {L : SideLength} {v : Interaction} {I : ℕ → Type} {J : ∀ n, I n → Type}
    (w : ∀ n, I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (f : ∀ n i, J n i → hilbertFormDomain ⟨n, L⟩ v)
    (hf : ∀ n i, Summable (fun j ↦ ‖f n i j‖ ^ 2))
    (hForm : ∀ n, Summable fun z : Σ i, J n i ↦ ‖exchangeFillingMixedArmColumn w f n z‖ ^ 2)
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn w f n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn w f n) * (n : ℝ)))
    (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    (exchangeFillingFockOfColumns (exchangeFillingMixedArmColumn w f) hForm hMass hNumber).localGridMultipleCountMean
      base l cells =
      ∑' n, ∑' i, w n i * ∑' j, ∫ x, exchangeGridMultipleCountTest ⟨n, L⟩ base l cells x *
        ‖(formEmbedding ⟨n, L⟩ v (f n i j)).val x‖ ^ 2 := by
  unfold FockSpectralTrial.localGridMultipleCountMean
  apply tsum_congr
  intro n
  let U := exchangeFillingFockOfColumns (exchangeFillingMixedArmColumn w f) hForm hMass hNumber
  let b : Box := ⟨n, L⟩
  let G := exchangeGridMultipleCountTest b base l cells
  obtain ⟨hG, h₀, hD, hSym⟩ := exchangeGridMultipleCountTest_properties b base l cells
  have h := exchangeFillingFockOfMixedColumns_weightedPositionTest w hw f hf hForm hMass hNumber n
    G hG h₀ (by positivity : 0 ≤ (cells.card : ℝ) * n) hD hSym
  change U.weightedSectorObservable (fun _ t ↦ t.localGridMultipleCountMean base l cells) n = _
  dsimp only at h
  unfold FockSpectralTrial.weightedSectorObservable
  by_cases hn : 0 < U.numberWeight n
  · rw [dite_eq_left hn]
    dsimp only [U] at hn
    rw [dite_eq_left hn] at h
    refine Eq.trans (congrArg (fun z ↦ U.numberWeight n * z) (tsum_congr (fun i ↦ ?_))) h
    exact congrArg (fun z ↦ (U.sector n hn).weight i * z) (localTorusGridMultipleCountMean_eq_integral_test b base l cells _)
  · rw [dite_eq_right hn]
    dsimp only [U] at hn
    rwa [dite_eq_right hn] at h

end
end BoseEinstein
