import BoseEinstein.ExchangeFillingManyChartAuxiliaryDiagonal

/-! The exact pure grouped kinetic diagonals in a countable Gibbs mixture. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Filter Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

local instance auxiliaryWeightedKineticOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

theorem auxiliaryArmKineticDiagonal_nonneg (c : C) (d : Bool) (k : S → ℕ) (W : ExchangeSectorL2 μ k)
    (a : Occupation (k (some (c, d)))) : 0 ≤ auxiliaryArmKineticDiagonal c d k W a := by
  unfold auxiliaryArmKineticDiagonal
  apply mul_nonneg (occupationKineticEnergy_nonneg M a)
  rw [localExchangeOutputMarginal_rankOne (finiteMeasureL2HilbertBasis
    (volume : Measure (Configuration ⟨k (some (c, d)), M⟩)))]
  exact tsum_nonneg (fun _ ↦ sq_nonneg _)

set_option maxHeartbeats 1750000 in
/-- A finite positive envelope for the sum of pure occupation charges gives
the genuine kinetic moment of the selected output arm in the full mixture. -/
theorem summable_auxiliaryArmKineticDiagonal_weighted
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (E : I → ℝ) :
    let Occ (i : I) := ExchangeOccupations S (Fintype.card (Fin (N i)))
    let K (z : Σ i, Occ i) := ∑' a, auxiliaryArmKineticDiagonal c d z.2.val (W z.1 z.2).val a
    (∀ i, ∑ z : Occ i, K ⟨i, z⟩ ≤ E i) →
    Summable (fun i ↦ p i * E i) →
    Summable (fun z : Σ i, Occ i ↦ p z.1 * K z) ∧
      (∑' z : Σ i, Occ i, p z.1 * K z) = ∑' i, p i * ∑ z : Occ i, K ⟨i, z⟩ ∧
      (∑' z : Σ i, Occ i, p z.1 * K z) ≤ ∑' i, p i * E i := by
  intro Occ K hBound hSum
  have hK₀ (z : Σ i, Occ i) : 0 ≤ K z := tsum_nonneg (auxiliaryArmKineticDiagonal_nonneg c d z.2.val (W z.1 z.2).val)
  have hRows : Summable (fun i ↦ p i * ∑ z : Occ i, K ⟨i, z⟩) :=
    hSum.of_nonneg_of_le (fun i ↦ mul_nonneg (hp i) (Finset.sum_nonneg (fun z _ ↦ hK₀ ⟨i, z⟩)))
      (fun i ↦ mul_le_mul_of_nonneg_left (hBound i) (hp i))
  have hEq (i : I) : (∑' z : Occ i, p i * K ⟨i, z⟩) = p i * ∑ z : Occ i, K ⟨i, z⟩ := by
    rw [tsum_fintype, Finset.mul_sum]
  have hS : Summable (fun z : Σ i, Occ i ↦ p z.1 * K z) :=
    (summable_sigma_of_nonneg (fun z ↦ mul_nonneg (hp z.1) (hK₀ z))).2
      ⟨fun i ↦ (hasSum_fintype (fun z : Occ i ↦ p i * K ⟨i, z⟩)).summable, hRows.congr (fun i ↦ (hEq i).symm)⟩
  have hTotal : (∑' z : Σ i, Occ i, p z.1 * K z) = ∑' i, p i * ∑ z : Occ i, K ⟨i, z⟩ :=
    (hS.tsum_sigma' (fun i ↦ (hasSum_fintype (fun z : Occ i ↦ p i * K ⟨i, z⟩)).summable)).trans (tsum_congr hEq)
  exact ⟨hS, hTotal, hTotal.trans_le (hRows.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left (hBound i) (hp i)) hSum)⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
