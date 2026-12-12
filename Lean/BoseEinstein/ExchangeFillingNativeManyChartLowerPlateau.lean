import BoseEinstein.ExchangeFillingNativeManyChartPlateauCount
import BoseEinstein.ExchangeFillingNativeManyChartLowerMeasurable

/-! The complete lower exchange carries every interior physical plateau to its actual auxiliary torus. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private coefficient destination sineCoefficient partner physicalAngle auxiliaryAngle
  from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private physicalStayCoeff_on_cell from BoseEinstein.ExchangeFillingNativeManyChartUpperPairs
open private auxiliaryStayCoeff from BoseEinstein.ExchangeFillingNativeManyChartLowerScreen
open private measurable_upperInputPlateauFeature from BoseEinstein.ExchangeFillingNativeManyChartPlateauLaw

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation:max "P" H:arg K:arg => (localExchangeInset H (3 * K))

omit [Fintype C] [DecidableEq C] in
private theorem canonicalLower_plateau_cos_eq_zero {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (c : C) {z : Fin 3 → ℝ} (hz : z ∈ P H K) : Real.cos (F.angle c z) = 0 := by
  rw [hF.2 c, canonicalExchangeRotationAngle_eq_pi_div_two_of_mem (by linarith only [hK]) hz, Real.cos_pi_div_two]

set_option maxHeartbeats 1400000 in
private theorem lowerPlateauFeature_transition {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (c : C) (y : Point) (j : Option C) (hj : coefficient F j y ≠ 0) :
    F.upperInputPlateauFeature c (P H K) (forgetRoute (destination F j y)) = F.upperOutputPlateauFeature c (P H K) y := by
  rcases y with x | ⟨d, b, x⟩
  · cases j with
    | none =>
      have hNot : localExchangeLift L (F.physicalOrigin c) x ∉ P H K := by
        intro h
        apply hj
        have hCell : x ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
          rw [hF.1 c]
          exact localExchangeInset_subset (by positivity) h
        rw [physicalStayCoeff_on_cell F c x hCell]
        change (Real.cos (F.angle c (localExchangeLift L (F.physicalOrigin c) x)) : ℂ) = 0
        rw [F.canonicalLower_plateau_cos_eq_zero hK hF c h, Complex.ofReal_zero]
      simp [destination, forgetRoute, upperInputPlateauFeature, upperOutputPlateauFeature, hNot]
    | some e => rfl
  · cases b
    · cases j with
      | none =>
        have hNot : ¬(d = c ∧ True ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∈ P H K) := by
          rintro ⟨hdc, _, hx⟩
          subst d
          apply hj
          rw [auxiliaryStayCoeff F c x]
          change (Real.cos (F.angle c (localExchangeLift M (F.auxiliaryOrigin c) x)) : ℂ) = 0
          rw [F.canonicalLower_plateau_cos_eq_zero hK hF c hx, Complex.ofReal_zero]
        simp only [destination, id_eq, forgetRoute, upperInputPlateauFeature, upperOutputPlateauFeature, hNot, ite_false]
      | some e =>
        have hde : d = e := by
          by_contra h
          apply hj
          simp [coefficient, sineCoefficient, h]
        subst e
        have hA : auxiliaryAngle F d x ≠ 0 := by
          intro h
          apply hj
          simp [coefficient, sineCoefficient, h]
        have hCell : x ∈ localExchangeCell M (F.auxiliaryOrigin d) (F.H d) :=
          localExchangeInset_subset (F.margin_pos d) (F.support_angle d hA)
        let t := localExchangeTransport M L (F.auxiliaryOrigin d) (F.physicalOrigin d) x
        change (if localExchangeLift L (F.physicalOrigin c) t ∈ P H K then 1 else 0) =
          if d = c ∧ false = false ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∈ P H K then 1 else 0
        by_cases hdc : d = c
        · subst d
          rw [localExchangeLift_transport M L _ _ (F.physicalFits c) hCell]
          simp
        · have hT := localExchangeTransport_mem M L (F.auxiliaryOrigin d) (F.physicalOrigin d) (F.physicalFits d) hCell
          have hNot : localExchangeLift L (F.physicalOrigin c) t ∉ P H K := by
            intro h
            have hC : t ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
              rw [hF.1 c]
              exact localExchangeInset_subset (by positivity) h
            exact Set.disjoint_left.mp (F.physicalDisjoint hdc) hT hC
          simp [hNot, hdc]
    · cases j with
      | none => simp [destination, forgetRoute, upperInputPlateauFeature, upperOutputPlateauFeature]
      | some e => exact (hj (by simp [coefficient, sineCoefficient])).elim

variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable {m : ℕ}

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)

/-- Every chart's actual lower auxiliary plateau has exactly the original
physical plateau count, even with all other charts and screening present. -/
theorem lintegral_canonicalLower_joint_plateauNumber {H K : ℝ} (hK : 0 < K)
    (hF : F.IsCanonicalLower H K) (r : ℝ) (c : C)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue (F.lowerScreenAngle H K r) U z‖ ^ 2) *
      ENNReal.ofReal ((∑ a, F.upperOutputPlateauFeature c (P H K) (z a) : ℕ) : ℝ) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) *
        ENNReal.ofReal ((∑ a, F.upperInputPlateauFeature c (P H K) (z a) : ℕ) : ℝ) ∂ν := by
  let G (x : Fin (m + 1) → ℕ) : ℝ := (∑ a, x a : ℕ)
  have hm : MeasurableSet (P H K) := measurableSet_localExchangeInset H (3 * K)
  exact F.lintegral_jointValue_feature (F.upperInputPlateauFeature c (P H K))
    (F.upperOutputPlateauFeature c (P H K)) (measurable_upperInputPlateauFeature F c hm)
    (F.lowerPlateauFeature_transition hK hF c) (F.lowerScreenAngle H K r)
    (F.measurable_lowerScreenAngle H K r) (fun x a t h ↦ by simp only [lowerScreenAngle, h])
    U hU G (measurable_of_countable _) (fun _ ↦ Nat.cast_nonneg _)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
