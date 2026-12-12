import BoseEinstein.ExchangeFillingNativeManyChartUpperGradientBound
import BoseEinstein.ExchangeFillingNativeManyChartCharge

/-! Universal constants for the original screen and rotation derivatives. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

private def singleChart {C : Type*} {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (c : C) :
    ExchangeFillingNativeChartFamily Unit L M where
  H := fun _ ↦ F.H c
  margin := fun _ ↦ F.margin c
  physicalOrigin := fun _ ↦ F.physicalOrigin c
  auxiliaryOrigin := fun _ ↦ F.auxiliaryOrigin c
  angle := fun _ ↦ F.angle c
  physicalFits := fun _ ↦ F.physicalFits c
  auxiliaryFits := fun _ ↦ F.auxiliaryFits c
  margin_pos := fun _ ↦ F.margin_pos c
  smooth_angle := fun _ ↦ F.smooth_angle c
  support_angle := fun _ ↦ F.support_angle c
  physicalDisjoint := fun a b h ↦ (h (Subsingleton.elim a b)).elim

/-- The single-chart gradient estimate has the same constant across all
families, because its observable depends only on the selected two origins. -/
theorem exists_uniform_upperFullGradient_le_upperScreenCollision :
    ∃ D > (0 : ℝ), ∀ {C : Type*} {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
      (c : C) {K r : ℝ}, 0 < K → 5 * K ≤ L.val → 5 * K ≤ M.val → 0 < r →
      6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 16 →
      ∀ z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M),
      ENNReal.ofReal (exchangeFillingNativeFullScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)) z.1 z.2) ≤
      ENNReal.ofReal (D / r ^ 2) * F.upperScreenCollision K r c z := by
  obtain ⟨D, hD, h⟩ := exists_upperFullGradient_le_upperScreenCollision (C := Unit)
  exact ⟨D, hD, fun {C L M} F c {K r} hK hL hM hr hrL hrM hSmall z ↦ h _ _ (singleChart F c) () hK hL hM hr hrL hrM hSmall z⟩

/-- One canonical rotation derivative constant applies to every geometric family. -/
theorem exists_uniform_angularWeight_canonical_le_collarIndicator :
    ∃ D > (0 : ℝ), ∀ {C : Type*} [DecidableEq C] {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
      (c : C) (j : Fin 3) {α β : ℝ}, α < β →
      F.angle c = canonicalExchangeRotationAngle (F.H c) α β → ∀ x : ExchangeFillingManyChartPoint C L M,
      F.angularWeight c j x ≤ ENNReal.ofReal ((D / (β - α)) ^ 2) * F.collarIndicator c α β x := by
  obtain ⟨D, hD, hBound⟩ := exists_canonicalExchangeRotationAngle_fderiv_bound
  refine ⟨D, hD, fun {C} _ {L M} F c j {α β} hα hφ x ↦ ?_⟩
  have h (S : SideLength) (o : Torus S) (x : Torus S) :
      (localExchangeCell S o (F.H c)).indicator (fun y ↦
        ENNReal.ofReal (fderiv ℝ (F.angle c) (localExchangeLift S o y) (Pi.single j 1) ^ 2)) x ≤
        ENNReal.ofReal ((D / (β - α)) ^ 2) *
          (localExchangeLift S o ⁻¹' canonicalExchangeCollar (F.H c) α β).indicator (fun _ ↦ 1) x := by
    by_cases hChart : x ∈ localExchangeCell S o (F.H c)
    · rw [indicator_of_mem hChart, hφ]
      by_cases hCollar : x ∈ localExchangeLift S o ⁻¹' canonicalExchangeCollar (F.H c) α β
      · rw [indicator_of_mem hCollar, mul_one]
        apply ENNReal.ofReal_le_ofReal
        have hDir := (fderiv ℝ (canonicalExchangeRotationAngle (F.H c) α β)
          (localExchangeLift S o x)).le_opNorm (Pi.single j (1 : ℝ))
        rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at hDir
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (hDir.trans (hBound (F.H c) α β hα (localExchangeLift S o x))) 2
      · rw [fderiv_canonicalExchangeRotationAngle_eq_zero_off_collar hα hCollar]
        simp
    · rw [indicator_of_notMem hChart]
      exact zero_le
  rcases x with x | ⟨d, b, y⟩
  · exact h L (F.physicalOrigin c) x
  · by_cases hy : d = c ∧ b = false
    · simpa [angularWeight, collarIndicator, livingFeature, hy, exchangeFillingInputAngularWeight,
        exchangeFillingNativeRotationCollarIndicator] using h M (F.auxiliaryOrigin c) y
    · simp [angularWeight, collarIndicator, livingFeature, hy]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein


