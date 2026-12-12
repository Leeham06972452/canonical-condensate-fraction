import BoseEinstein.ExchangeFillingNativeManyChartPlateauLaw

/-! The simultaneous canonical upper exchange preserves the full physical plateau positions. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private coefficient destination from BoseEinstein.ExchangeFillingNativeManyChartLabelled

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Coord" => Fin 3 → ℝ

/-- The Euclidean plateau coordinate of a physical input label, when it lies in the region. -/
def upperInputPlateauPosition (c : C) (A : Set Coord) : InputPoint → Unit ⊕ Coord
  | .inl x => if localExchangeLift L (F.physicalOrigin c) x ∈ A then
      .inr (localExchangeLift L (F.physicalOrigin c) x) else .inl ()
  | .inr _ => .inl ()

/-- The same plateau coordinate of a live auxiliary output label on the indicated torus. -/
def upperOutputPlateauPosition (c : C) (A : Set Coord) : Point → Unit ⊕ Coord
  | .inl _ => .inl ()
  | .inr (d, b, x) => if d = c ∧ b = false ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∈ A then
      .inr (localExchangeLift M (F.auxiliaryOrigin c) x) else .inl ()

omit [Fintype C] [DecidableEq C] in
private theorem upperInputPlateauPosition_eq_inr_iff (c : C) (A : Set Coord) (x : InputPoint) (z : Coord) :
    F.upperInputPlateauPosition c A x = .inr z ↔ F.upperInputPlateauFeature c (A ∩ {z}) x = 1 := by
  rcases x with y | ⟨d, y⟩
  · by_cases hy : localExchangeLift L (F.physicalOrigin c) y ∈ A <;>
      simp [upperInputPlateauPosition, upperInputPlateauFeature, hy]
  · simp [upperInputPlateauPosition, upperInputPlateauFeature]

omit [Fintype C] in
private theorem upperOutputPlateauPosition_eq_inr_iff (c : C) (A : Set Coord) (x : Point) (z : Coord) :
    F.upperOutputPlateauPosition c A x = .inr z ↔ F.upperOutputPlateauFeature c (A ∩ {z}) x = 1 := by
  rcases x with y | ⟨d, b, y⟩
  · simp [upperOutputPlateauPosition, upperOutputPlateauFeature]
  · by_cases hdc : d = c <;> cases b <;>
      by_cases hy : localExchangeLift M (F.auxiliaryOrigin c) y ∈ A <;>
        simp [upperOutputPlateauPosition, upperOutputPlateauFeature, hdc, hy]

private theorem eq_of_plateauPosition_inr {D : Type*} {u v : Unit ⊕ D}
    (h : ∀ z, u = Sum.inr z ↔ v = Sum.inr z) : u = v := by
  rcases u with a | a
  · rcases v with b | b
    · cases a; cases b; rfl
    · exact (h b |>.mpr rfl)
  · exact (h a |>.mp rfl).symm

/-- The actual rotation transports positions, not just occupancies, on
every retained plateau for which the cosine stay amplitude vanishes. -/
theorem upperPlateauPosition_transition {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (c : C) {A : Set Coord} (hA : A ⊆ localExchangeInset (5 * K) (3 * K / 2))
    (y : Point) (k : Option C) (hk : coefficient F k y ≠ 0) :
    F.upperInputPlateauPosition c A (forgetRoute (destination F k y)) = F.upperOutputPlateauPosition c A y := by
  apply eq_of_plateauPosition_inr
  intro z
  rw [F.upperInputPlateauPosition_eq_inr_iff, F.upperOutputPlateauPosition_eq_inr_iff,
    F.upperPlateauFeature_transition hK hF c (fun w hw ↦ hA hw.1) y k hk]

variable [MeasurableSpace C] [MeasurableSingletonClass C] {m : ℕ}

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)

omit [Fintype C] [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurable_upperInputPlateauPosition (c : C) {A : Set Coord} (hA : MeasurableSet A) :
    Measurable (F.upperInputPlateauPosition c A) := by
  let h := (measurePreserving_localExchangeLift L (F.physicalOrigin c)).measurable
  exact Measurable.sumElim (Measurable.ite (h hA) (measurable_inr.comp h) measurable_const) measurable_const

/-- Every nonnegative measured joint position test on an auxiliary plateau
has exactly its original physical expectation under the complete upper wave. -/
theorem lintegral_canonicalUpper_joint_plateauPositions {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (c : C) {A : Set Coord} (hA : A ⊆ localExchangeInset (5 * K) (3 * K / 2)) (hAm : MeasurableSet A)
    (θ : Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (G : (Fin (m + 1) → Unit ⊕ Coord) → ℝ) (hG : Measurable G) (hG₀ : ∀ z, 0 ≤ G z) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) *
      ENNReal.ofReal (G (fun a ↦ F.upperOutputPlateauPosition c A (z a))) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) *
        ENNReal.ofReal (G (fun a ↦ F.upperInputPlateauPosition c A (z a))) ∂ν :=
  F.lintegral_jointValue_feature (F.upperInputPlateauPosition c A) (F.upperOutputPlateauPosition c A)
    (F.measurable_upperInputPlateauPosition c hAm) (F.upperPlateauPosition_transition hK hF c hA)
    θ hθ hPhysical U hU G hG hG₀

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
