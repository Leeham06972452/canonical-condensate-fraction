import BoseEinstein.ExchangeFillingNativeManyChartPlateauFeatures
import BoseEinstein.ExchangeFillingNativeManyChartUpperPairs

/-! The canonical upper exchange exactly transports all plateau occupancy tests at once. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private coefficient destination cosineChange sineCoefficient auxiliaryAngle partner
  from BoseEinstein.ExchangeFillingNativeManyChartLabelled

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M

/-- One label occupies the indicated physical plateau at input. -/
def upperInputPlateauFeature (c : C) (P : Set (Fin 3 → ℝ)) : InputPoint → ℕ
  | .inl x => if localExchangeLift L (F.physicalOrigin c) x ∈ P then 1 else 0
  | .inr _ => 0

/-- One retained output label occupies the corresponding auxiliary plateau. -/
def upperOutputPlateauFeature (c : C) (P : Set (Fin 3 → ℝ)) : Point → ℕ
  | .inl _ => 0
  | .inr (d, b, x) =>
      if d = c ∧ b = false ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∈ P then 1 else 0

private theorem auxiliaryStayCoeff (c : C) (x : Torus M) :
    coefficient F none (.inr (c, false, x) : Point) = (Real.cos (auxiliaryAngle F c x) : ℂ) := by
  change 1 + (∑ e, cosineChange F e (.inr (c, false, x) : Point)) = _
  rw [Finset.sum_eq_single c]
  · simp [cosineChange]
  · intro e _ he
    simp [cosineChange, Ne.symm he]
  · simp

set_option maxHeartbeats 1500000 in
/-- Every nonzero amplitude in the canonical upper rotation transports
membership in a plateau to the matching chart on its own retained auxiliary torus. -/
theorem upperPlateauFeature_transition {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (c : C) {P : Set (Fin 3 → ℝ)} (hP : P ⊆ localExchangeInset (5 * K) (3 * K / 2))
    (y : Point) (k : Option C) (hk : coefficient F k y ≠ 0) :
    F.upperInputPlateauFeature c P (forgetRoute (destination F k y)) = F.upperOutputPlateauFeature c P y := by
  rcases y with x | ⟨d, b, x⟩
  · cases k with
    | none =>
      have hNot : localExchangeLift L (F.physicalOrigin c) x ∉ P := fun h ↦
        hk (F.canonicalUpper_physicalStayCoeff_eq_zero hK hF c (hP h))
      simp [destination, forgetRoute, upperInputPlateauFeature, upperOutputPlateauFeature, hNot]
    | some e => rfl
  · cases b
    · cases k with
      | none =>
        have hNot : ¬(d = c ∧ True ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∈ P) := by
          rintro ⟨hdc, _, hx⟩
          subst d
          apply hk
          rw [F.auxiliaryStayCoeff c x]
          change (Real.cos (F.angle c (localExchangeLift M (F.auxiliaryOrigin c) x)) : ℂ) = 0
          rw [hF.2 c, canonicalExchangeRotationAngle_eq_pi_div_two_of_mem (by linarith : K / 2 < 3 * K / 2)
            (hP hx), Real.cos_pi_div_two, Complex.ofReal_zero]
        simp only [destination, id_eq, forgetRoute, upperInputPlateauFeature, upperOutputPlateauFeature,
          hNot, ite_false]
      | some e =>
        have hde : d = e := by
          by_contra h
          apply hk
          simp [coefficient, sineCoefficient, h]
        subst e
        have hA : auxiliaryAngle F d x ≠ 0 := by
          intro h
          apply hk
          simp [coefficient, sineCoefficient, h]
        have hCell : x ∈ localExchangeCell M (F.auxiliaryOrigin d) (F.H d) :=
          localExchangeInset_subset (F.margin_pos d) (F.support_angle d hA)
        let t := localExchangeTransport M L (F.auxiliaryOrigin d) (F.physicalOrigin d) x
        change (if localExchangeLift L (F.physicalOrigin c) t ∈ P then 1 else 0) =
          if d = c ∧ false = false ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∈ P then 1 else 0
        by_cases hdc : d = c
        · subst d
          rw [localExchangeLift_transport M L _ _ (F.physicalFits c) hCell]
          simp
        · have hT := localExchangeTransport_mem M L (F.auxiliaryOrigin d) (F.physicalOrigin d) (F.physicalFits d) hCell
          have hNot : localExchangeLift L (F.physicalOrigin c) t ∉ P := by
            intro h
            have hC : t ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
              rw [hF.1 c]
              exact localExchangeInset_subset (by positivity) (hP h)
            exact Set.disjoint_left.mp (F.physicalDisjoint hdc) hT hC
          simp [hNot, hdc]
    · cases k with
      | none => simp [destination, forgetRoute, upperInputPlateauFeature, upperOutputPlateauFeature]
      | some e => exact (hk (by simp [coefficient, sineCoefficient])).elim

section Measured

variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable {m : ℕ} {J : Type*}

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_upperInputPlateauFeature (c : C) {P : Set (Fin 3 → ℝ)} (hP : MeasurableSet P) :
    Measurable (F.upperInputPlateauFeature c P) :=
  Measurable.sumElim (Measurable.ite ((measurePreserving_localExchangeLift L (F.physicalOrigin c)).measurable hP)
    measurable_const measurable_const) measurable_const

/-- For the complete simultaneous upper exchange, all selected plateau
occupancies in all charts have their exact joint original physical law. -/
theorem lintegral_canonicalUpper_joint_plateauFeatures {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (chart : J → C) (P : J → Set (Fin 3 → ℝ))
    (hP : ∀ j, P j ⊆ localExchangeInset (5 * K) (3 * K / 2)) (hPm : ∀ j, MeasurableSet (P j))
    (θ : Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (G : (Fin (m + 1) → J → ℕ) → ℝ) (hG : Measurable G) (hG₀ : ∀ z, 0 ≤ G z) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) *
      ENNReal.ofReal (G (fun a j ↦ F.upperOutputPlateauFeature (chart j) (P j) (z a))) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) *
        ENNReal.ofReal (G (fun a j ↦ F.upperInputPlateauFeature (chart j) (P j) (z a))) ∂ν := by
  exact F.lintegral_jointValue_feature
    (fun x j ↦ F.upperInputPlateauFeature (chart j) (P j) x)
    (fun x j ↦ F.upperOutputPlateauFeature (chart j) (P j) x)
    (Measurable.of_eval (fun j ↦ F.measurable_upperInputPlateauFeature (chart j) (hPm j)))
    (fun y k hk ↦ funext fun j ↦ F.upperPlateauFeature_transition hK hF (chart j) (hP j) y k hk)
    θ hθ hPhysical U hU G hG hG₀

end Measured
end
end ExchangeFillingNativeChartFamily
end BoseEinstein
