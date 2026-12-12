import BoseEinstein.ExchangeFillingNativeManyChartDiscardTotal
import BoseEinstein.ExchangeFillingNativeManyChartOccupationPosition
import BoseEinstein.ExchangeCoarseUpperNativePlateauReadout

/-! The actual discarded occupation number equals the original joint screening probability. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators

open private exchangeFibresFin exchangeFibresFin_species exchangeJoinSector_apply_equiv
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private measurable_discardedChartFeature from BoseEinstein.ExchangeFillingNativeManyChartDiscardCount
open private ofReal_integral_exchange_count from BoseEinstein.ExchangeCoarseUpperNativePlateauReadout

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Label" => Fin (m + 1)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "S" => Option (C × Bool)
local notation "Ω" => (Σ s, outputTorus L M (C := C) s)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "K" => ExchangeOccupations S (Fintype.card Label)

local instance manyChartOccupationDiscardFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem discardedChartFeature_join_sum (c : C) (a : Label → S) (k : K) (h : exchangeOccupation a = k)
    (x : ExchangeSectorPositions (outputTorus L M) k.val) :
    (∑ i : Label, (discardedChartFeature c
      (outputPointOfSpecies L M (exchangeAssignmentInjection a (exchangeJoinSector a k h x) i)) : ℝ)) = k.val (some (c, true)) := by
  let e := exchangeFibresFin a k h
  let f (i : Label) : ℝ := discardedChartFeature c
    (outputPointOfSpecies L M (exchangeAssignmentInjection a (exchangeJoinSector a k h x) i))
  have hTag (j : Σ s, Fin (k.val s)) :
      exchangeAssignmentInjection a (exchangeJoinSector a k h x) (e j) = (⟨j.1, x j.1 j.2⟩ : Ω) := by
    have hCast (s t : S) (h : s = t) (y : outputTorus L M s) : (⟨t, h ▸ y⟩ : Ω) = ⟨s, y⟩ := by
      subst t
      rfl
    unfold exchangeAssignmentInjection
    rw [exchangeJoinSector_apply_equiv]
    exact hCast _ _ (exchangeFibresFin_species a k h j).symm (x j.1 j.2)
  change (∑ i, f i) = _
  rw [← e.sum_comp f, Fintype.sum_sigma, Finset.sum_eq_single (some (c, true))]
  · simp [f, hTag, outputPointOfSpecies, auxiliaryPoint, discardedChartFeature]
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro i _
    simp only [f, hTag]
    rcases s with _ | ⟨e, b⟩
    · simp [outputPointOfSpecies, discardedChartFeature]
    · have hNot : ¬ (e = c ∧ b = true) := by
        rintro ⟨rfl, rfl⟩
        exact hs rfl
      simp [outputPointOfSpecies, auxiliaryPoint, discardedChartFeature, hNot]
  · simp

set_option maxHeartbeats 1900000 in
/-- The actual simultaneous occupation output's discarded number expectation
is exactly the original joint input sine-square screening charge. -/
theorem sum_jointOccupations_discardedNumber_eq
    (θ : Label → (Label → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm Label) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u : Lp ℂ 2 ν) (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Label) x, U (x ∘ σ) = U x) :
    let W := F.jointOccupations θ hθ hPhysical hEqv u U hU hRep hSym
    (∑ k : K, (∑ c : C, (k.val (some (c, true)) : ℝ)) * ‖W k‖ ^ 2) =
      ∫ x, (∑ a : Label, Real.sin (θ a x) ^ 2) * ‖U x‖ ^ 2 ∂ν := by
  intro W
  let G (z : Label → Point) : ℝ := ∑ c : C, ∑ a : Label, (discardedChartFeature c (z a) : ℝ)
  let D (x : Label → InputPoint) := ∑ a : Label, Real.sin (θ a x) ^ 2
  let V := F.jointValue θ U
  have hG : Measurable G := Finset.measurable_fun_sum _ (fun c _ ↦ Finset.measurable_fun_sum _ (fun a _ ↦
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp ((measurable_discardedChartFeature c).comp (measurable_pi_apply a))))
  have hG₀ (z : Label → Point) : 0 ≤ G z := Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _))
  have hD : Measurable D := Finset.measurable_fun_sum _ (fun a _ ↦ (Real.continuous_sin.measurable.comp (hθ a)).pow_const 2)
  have hD₀ (x : Label → InputPoint) : 0 ≤ D x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hDB (x : Label → InputPoint) : D x ≤ (Fintype.card Label : ℝ) := by
    calc
      _ ≤ ∑ _ : Label, (1 : ℝ) := Finset.sum_le_sum (fun a _ ↦ by nlinarith only [Real.sin_sq_le_one (θ a x)])
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hGB (z : Label → Point) : G z ≤ (Fintype.card C : ℝ) * Fintype.card Label := by
    calc
      _ ≤ ∑ _ : C, ∑ _ : Label, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro c _
        apply Finset.sum_le_sum
        intro a _
        rcases z a with x | ⟨d, b, x⟩
        · simp [discardedChartFeature]
        · simp [discardedChartFeature]
          split <;> norm_num
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hV := F.jointIsometry_ae θ hθ hPhysical u U hU hRep
  have hTrace := F.integral_jointOccupations_positionTest θ hθ hPhysical hEqv u U hU hRep hSym G hG hG₀ hGB
    (fun σ z ↦ Finset.sum_congr rfl fun c _ ↦ Equiv.sum_comp σ (fun a ↦ (discardedChartFeature c (z a) : ℝ)))
    (fun k _ ↦ ∑ c : C, (k.val (some (c, true)) : ℝ))
    (fun a k h x ↦ Finset.sum_congr rfl fun c _ ↦ discardedChartFeature_join_sum c a k h x)
  trans ∫ z, G z * ‖V z‖ ^ 2 ∂μ
  · refine Eq.trans ?_ hTrace
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_lp_norm_sq]
    rfl
  · apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun z ↦ mul_nonneg (hG₀ z) (sq_nonneg _)))
      (integral_nonneg (fun z ↦ mul_nonneg (hD₀ z) (sq_nonneg _)))).mp
    rw [ofReal_integral_exchange_count _ hV G hG hG₀ hGB, ofReal_integral_exchange_count u hRep D hD hD₀ hDB]
    simpa only [V, G, D, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
      F.lintegral_jointValue_discardedTotalNumber θ hθ hPhysical U hU

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
