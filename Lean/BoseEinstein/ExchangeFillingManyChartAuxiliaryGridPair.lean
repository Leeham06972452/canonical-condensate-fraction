import BoseEinstein.ExchangeFillingManyChartAuxiliaryMeasuredPosition

/-! Both local grid tests of one actual bounded auxiliary output. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (outputSpeciesSide L M s)))

theorem exists_localTorusGridPairEnergy_le_numberSq (M : SideLength) (v : BoundedRepulsion) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) base l cells (x : Configuration ⟨n, M⟩),
      localTorusGridPairEnergy ⟨n, M⟩ base l cells (.bounded v) x ≤ D * (n : ℝ) ^ 2 := by
  obtain ⟨D, hD, hV⟩ := v.periodize_bounded M
  refine ⟨D, hD, fun n base l cells x ↦ (localTorusGridPairEnergy_le_pairEnergy _ _ _ _ _ _).trans ?_⟩
  unfold Interaction.pairEnergy
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, D := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), D :=
          Finset.sum_le_sum (fun j _ ↦ hV (x i - x j))
        _ ≤ ∑ _j : Fin n, D :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ hD)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The exact same measured bounded auxiliary output has the retagged grid
count, grid pair energy, and full rank-one probes. -/
theorem exists_auxiliaryMixedGridPairTrial_with_physicalProbes
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (p : I → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (hN : Summable (fun i ↦ p i * (N i : ℝ))) (hN₂ : Summable (fun i ↦ p i * (N i : ℝ) ^ 2))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : BoundedRepulsion) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    let s : S := some (c, d)
    let Z := Σ i : I, ExchangeOccupations S (Fintype.card (Fin (N i)))
    let Dg (z : Z) := auxiliaryArmKineticDiagonal c d z.2.val (W z.1 z.2).val
    (∀ z, Summable (Dg z)) → Summable (fun z : Z ↦ p z.1 * ∑' a, Dg z a) →
    ∃ out : FockSpectralTrial M (.bounded v),
      Summable out.weightedSectorEnergy ∧
      out.localGridMultipleCountMean base l cells = ∑' i, p i * ∑' k : ExchangeOccupations S (Fintype.card (Fin (N i))),
        ∫ x : ExchangeSectorPositions (outputTorus L M) k.val,
          exchangeGridMultipleCountTest ⟨k.val s, M⟩ base l cells (x s) * ‖(W i k).val x‖ ^ 2
          ∂exchangeSectorMeasure μ k.val ∧
      out.localGridPairEnergyMean base l cells = ∑' i, p i * ∑' k : ExchangeOccupations S (Fintype.card (Fin (N i))),
        ∫ x : ExchangeSectorPositions (outputTorus L M) k.val,
          localTorusGridPairEnergy ⟨k.val s, M⟩ base l cells (.bounded v) (x s) * ‖(W i k).val x‖ ^ 2
          ∂exchangeSectorMeasure μ k.val ∧
      ∀ n (u : ConfigurationL2 ⟨n, M⟩), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
        ∑' i, p i * ∑' e, exchangeFillingGradedArmProbe η s (auxiliaryPhysicalOccupationWave (N i) (W i)) n u e := by
  intro s Z Dg hFinite hDiag
  obtain ⟨out, hE, hPos, hProbe⟩ := exists_auxiliaryMixedPositionTrial_with_physicalProbes c d N p hp₀ hp hN hN₂ W hW v hFinite hDiag
  refine ⟨out, hE, ?_, ?_, hProbe⟩
  · let G n := exchangeGridMultipleCountTest ⟨n, M⟩ base l cells
    let R (n : ℕ) := (cells.card : ℝ) * (n : ℝ)
    have hG (n : ℕ) := exchangeGridMultipleCountTest_properties ⟨n, M⟩ base l cells
    have hR : Monotone R := fun _ _ h ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
    have hRN : Summable (fun i ↦ p i * R (N i)) :=
      (hN.mul_left (cells.card : ℝ)).congr (fun i ↦ by dsimp only [R]; ring)
    have h := hPos G (fun n ↦ (hG n).1) (fun n ↦ (hG n).2.1) R (fun _ ↦ by dsimp [R]; positivity)
      hR (fun n ↦ (hG n).2.2.1) (fun n ↦ (hG n).2.2.2) hRN
    rw [FockSpectralTrial.localGridMultipleCountMean]
    refine Eq.trans (tsum_congr (fun n ↦ ?_)) h
    apply congrArg (fun Q ↦ out.weightedSectorObservable Q n)
    funext m q
    unfold SectorSpectralTrial.localGridMultipleCountMean SectorSpectralTrial.positionMean
    simp_rw [G, localTorusGridMultipleCountMean_eq_integral_test]
  · obtain ⟨D, hD, hBound⟩ := exists_localTorusGridPairEnergy_le_numberSq M v
    let R (n : ℕ) := D * (n : ℝ) ^ 2
    have hR : Monotone R := fun a b h ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr h) 2) hD
    have hRN : Summable (fun i ↦ p i * R (N i)) :=
      (hN₂.mul_left D).congr (fun i ↦ by dsimp only [R]; ring)
    exact hPos (fun n ↦ localTorusGridPairEnergy ⟨n, M⟩ base l cells (.bounded v))
      (fun n ↦ measurable_localTorusGridPairEnergy _ _ _ _ _) (fun n ↦ localTorusGridPairEnergy_nonneg _ _ _ _ _)
      R (fun n ↦ mul_nonneg hD (sq_nonneg _)) hR (fun n ↦ hBound n base l cells)
      (fun n σ x ↦ localTorusGridPairEnergy_relabelConfiguration ⟨n, M⟩ base l cells (.bounded v) σ x) hRN

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
