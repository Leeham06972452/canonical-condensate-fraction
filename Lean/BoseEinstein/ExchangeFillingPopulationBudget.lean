import BoseEinstein.ExchangeFillingCoarseRegion

/-! The actual input population bound in the centered exchange comparison. -/
namespace BoseEinstein

open MeasureTheory Set

noncomputable section

/-- The physical population in the coarse cells and the complete auxiliary
population are of order hH³ when the excess fits in the healing surface
budget. The count constant does not depend on the number of cells. -/
theorem exchangeFilling_actualLocalInputCount_le
    {I : Type*} {B : Box} {v w : Interaction} (U : SectorSpectralTrial B v)
    (tori : Finset I) (base : Fin 3 → ℝ) (corner : I → Torus B.side) (H : SideLength)
    (aux : FockSpectralTrial H w) {K D C E u : ℝ}
    (hK : 0 < K) (hKH : K ≤ H.val) (hKL : K ≤ B.side.val) (hD : 0 ≤ D)
    (hu : 0 < u) (hScale : u * K ^ 2 = 1)
    (hExcess : E ≤ (tori.card : ℝ) * K)
    (hAux : aux.meanParticles / H.val ^ 3 ≤ C)
    (hCoarse : ∀ G : Finset (Fin 3 → ℤ),
      (∫ X, (localNumber (⋃ k ∈ G,
        localExchangeCell B.side (localTorusPositionProject B.side (localGridOrigin base K k)) K) X : ℝ)
        ∂U.exchangePositionMeasure) ≤ D * ((G.card : ℝ) * K ^ 3 + E / u)) :
    (∫ X, (localNumber (exchangeFillingCoarseRegion tori B.side corner H.val) X : ℝ)
      ∂U.exchangePositionMeasure) + (tori.card : ℝ) * aux.meanParticles ≤
      (28 * D + C) * ((tori.card : ℝ) * H.val ^ 3) := by
  have hPhys := exchangeFilling_physicalCoarseMean_le U tori base corner hK hKH hKL hD hCoarse
  have hCard : 0 ≤ (tori.card : ℝ) := Nat.cast_nonneg _
  have hPower := pow_le_pow_left₀ hK.le hKH 3
  have hId : K / u = K ^ 3 := by
    apply (div_eq_iff hu.ne').mpr
    calc
      K = K * (u * K ^ 2) := by rw [hScale, mul_one]
      _ = K ^ 3 * u := by ring
  have hEnergy : E / u ≤ (tori.card : ℝ) * H.val ^ 3 := calc
    _ ≤ ((tori.card : ℝ) * K) / u := div_le_div_of_nonneg_right hExcess hu.le
    _ = (tori.card : ℝ) * K ^ 3 := by rw [mul_div_assoc, hId]
    _ ≤ _ := mul_le_mul_of_nonneg_left hPower hCard
  have hE := mul_le_mul_of_nonneg_left hEnergy hD
  have hA := mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos H.property 3)).mp hAux) hCard
  nlinarith only [hE, hA, hPhys]

end
end BoseEinstein
