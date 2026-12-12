import BoseEinstein.ExchangeFillingManyChartLowerWeightedNumberDeviation

/-! Fixed-sector lower physical count in the exact centered input coordinates. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (a : SideLength)
variable {j : ℕ} (physical : SectorSpectralTrial ⟨j, L⟩ (.hardSphere a)) (trial : FockSpectralTrial M (.hardSphere a))

local notation "v" => (fun _ : Option C ↦ Interaction.hardSphere a)
local notation "input" => nativeGibbsLowerCanonicalFactors (C := C) a physical trial
local notation "Ω" => GibbsProductIndex L M v input

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Every original physical spectral component is in the fixed incident sector. -/
theorem nativeGibbsLowerCanonicalFactors_fixedPhysicalNumber (x : Ω) : (x none).1.val = j := by
  have hx : 0 < physical.asFockTrial.numberWeight (x none).1.val := (x none).1.property
  rw [physical.asFockTrial_numberWeight] at hx
  by_contra h
  rw [ite_eq_right h] at hx
  exact (lt_irrefl _ hx).elim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The raw number expectation required by the centered lower comparison
has the explicit canonical chart-union and incident-auxiliary bound. -/
theorem nativeGibbsLowerCanonical_localCount_le {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (ha : a.val < min (K / 2) (2 * r)) (w₀ : BoundedRepulsion) (w : C → BoundedRepulsion)
    (hNumberSq : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      (nativeGibbsTotalCount L M v input x : ℝ) ^ 2))
    (hKinetic : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      F.nativeGibbsLowerKineticEnvelope v input H K r x)) :
    (∑' n, F.nativeGibbsLowerArmNumberMass v input H K r none n * |(n : ℝ) - (j : ℝ)|) ≤
      (∫⁻ z, localExchangePositionCount F.physicalChartUnion z ∂physical.asFockTrial.exchangePositionMeasure).toReal +
        (Fintype.card C : ℝ) * trial.meanParticles := by
  obtain ⟨out, _, hNumber, _⟩ := F.exists_nativeGibbsLower_outputFamily a input hK hF hr hrL ha w₀ w hNumberSq hKinetic
  have h := F.tsum_nativeGibbsLower_physicalNumberDeviation_le v input H K r j
    (nativeGibbsLowerCanonicalFactors_fixedPhysicalNumber a physical trial) (out none) (hNumber none)
  have hAux : (∑ c, (input (some c)).meanParticles) = (Fintype.card C : ℝ) * trial.meanParticles := by
    change (∑ _ : C, trial.meanParticles) = _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ = ∑' n : ℕ, (out none).numberWeight n * |(n : ℝ) - (j : ℝ)| :=
      tsum_congr (fun n ↦ congrArg (· * |(n : ℝ) - (j : ℝ)|) (hNumber none n).symm)
    _ ≤ _ := h.trans_eq (congrArg (_ + ·) hAux)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
