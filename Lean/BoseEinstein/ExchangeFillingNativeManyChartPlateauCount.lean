import BoseEinstein.ExchangeFillingNativeManyChartPlateauLaw
import BoseEinstein.ExchangeCoarseUpperPhysicalGridMeasure

/-! The true simultaneous upper rotation preserves the sum of plateau multiple counts. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*}
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M

/-- The input points in the physical plateau, as a subset of the native tagged position. -/
def upperInputPlateauSet (c : C) (P : Set (Fin 3 → ℝ)) : Set InputPoint :=
  {q | F.upperInputPlateauFeature c P q = 1}

/-- The matching live auxiliary points in the plateau of the indicated chart. -/
def upperOutputPlateauSet [DecidableEq C] (c : C) (P : Set (Fin 3 → ℝ)) : Set Point :=
  {q | F.upperOutputPlateauFeature c P q = 1}

@[simp] theorem mem_upperInputPlateauSet_physical (c : C) (P : Set (Fin 3 → ℝ)) (x : Torus L) :
    (Sum.inl x : InputPoint) ∈ F.upperInputPlateauSet c P ↔
      localExchangeLift L (F.physicalOrigin c) x ∈ P := by
  by_cases h : localExchangeLift L (F.physicalOrigin c) x ∈ P <;>
    simp [upperInputPlateauSet, upperInputPlateauFeature, h]

@[simp] theorem notMem_upperInputPlateauSet_auxiliary (c : C) (P : Set (Fin 3 → ℝ)) (e : C) (x : Torus M) :
    (Sum.inr (e, x) : InputPoint) ∉ F.upperInputPlateauSet c P := by
  simp [upperInputPlateauSet, upperInputPlateauFeature]

@[simp] theorem notMem_upperOutputPlateauSet_physical [DecidableEq C] (c : C) (P : Set (Fin 3 → ℝ)) (x : Torus L) :
    (Sum.inl x : Point) ∉ F.upperOutputPlateauSet c P := by
  simp [upperOutputPlateauSet, upperOutputPlateauFeature]

@[simp] theorem mem_upperOutputPlateauSet_auxiliary [DecidableEq C] (c : C) (P : Set (Fin 3 → ℝ))
    (e : C) (b : Bool) (x : Torus M) :
    (Sum.inr (e, b, x) : Point) ∈ F.upperOutputPlateauSet c P ↔
      e = c ∧ b = false ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∈ P := by
  by_cases h : e = c ∧ b = false ∧ localExchangeLift M (F.auxiliaryOrigin c) x ∈ P <;>
    simp [upperOutputPlateauSet, upperOutputPlateauFeature, h]

private theorem upperInputPlateauFeature_eq_indicator (c : C) (P : Set (Fin 3 → ℝ)) (q : InputPoint) :
    F.upperInputPlateauFeature c P q = if q ∈ F.upperInputPlateauSet c P then 1 else 0 := by
  rcases q with x | ⟨e, x⟩ <;> simp [upperInputPlateauFeature]

private theorem upperOutputPlateauFeature_eq_indicator [DecidableEq C] (c : C) (P : Set (Fin 3 → ℝ)) (q : Point) :
    F.upperOutputPlateauFeature c P q = if q ∈ F.upperOutputPlateauSet c P then 1 else 0 := by
  rcases q with x | ⟨e, b, x⟩ <;> simp [upperOutputPlateauFeature]

private theorem sum_indicator_eq_card_localCellLabels
    {X ι : Type*} [Fintype ι] (Q : Set X) (z : ι → X) :
    (∑ a, if z a ∈ Q then (1 : ℕ) else 0) = (localCellLabels Q z).card := by
  rw [localCellLabels, ← Finset.sum_filter]
  simp

section Measured

variable [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {m : ℕ} {J : Type*} [Fintype J]

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)

/-- The measured simultaneous labelled wave preserves the original
physical sum of multiple counts on all selected chart subcells. -/
theorem lintegral_canonicalUpper_joint_plateauMultipleCount {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (chart : J → C) (P : J → Set (Fin 3 → ℝ))
    (hP : ∀ j, P j ⊆ localExchangeInset (5 * K) (3 * K / 2)) (hPm : ∀ j, MeasurableSet (P j))
    (θ : Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) *
      ENNReal.ofReal (∑ j, (localMultipleCount (F.upperOutputPlateauSet (chart j) (P j)) z : ℝ)) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) *
        ENNReal.ofReal (∑ j, (localMultipleCount (F.upperInputPlateauSet (chart j) (P j)) z : ℝ)) ∂ν := by
  let G (e : Fin (m + 1) → J → ℕ) := ∑ j : J,
    (if 2 ≤ ∑ a, e a j then ((∑ a, e a j : ℕ) : ℝ) else 0)
  have hG : Measurable G := measurable_of_countable G
  have hG₀ (z : Fin (m + 1) → J → ℕ) : 0 ≤ G z := Finset.sum_nonneg fun _ _ ↦
    ite_nonneg (Nat.cast_nonneg _) le_rfl
  have h := F.lintegral_canonicalUpper_joint_plateauFeatures hK hF chart P hP hPm θ hθ hPhysical U hU G hG hG₀
  simpa only [G, upperInputPlateauFeature_eq_indicator, upperOutputPlateauFeature_eq_indicator,
    sum_indicator_eq_card_localCellLabels, localMultipleCount, Nat.cast_ite, Nat.cast_zero] using h

end Measured
end
end ExchangeFillingNativeChartFamily
end BoseEinstein
