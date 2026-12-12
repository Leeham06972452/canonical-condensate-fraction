import BoseEinstein.ExchangeFillingNativePlateauPairLaw
import BoseEinstein.PositionWeightedMass

/-! Hard-core support on a plateau passes to the actual native output wave. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

open private exchangeNativePlateauPairInputTest_measurable exchangeNativePlateauPairOutputTest_measurable
  exchangePlateauPairIndicator_bounds from BoseEinstein.ExchangeFillingNativePlateauPairLaw

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength}

local notation "Z" => Fin 3 → ℝ
local notation "InputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "OutputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

set_option maxHeartbeats 2000000 in
/-- If a measurable pair collision is excluded by the physical input on the
plateau, it is also excluded on the auxiliary plateau of the native output. -/
theorem exchangeFillingNativeJointRotation_ae_plateauPairSupport
    (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x i y, x i = Sum.inl y → θ i x = 0)
    (φ : Z → ℝ) (hφ : Measurable φ) (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (P : Set Z) (hP : MeasurableSet P) (hPlateau : ∀ z ∈ P, φ z = Real.pi / 2)
    (B : Z → Z → Prop) (hB : MeasurableSet {z : Z × Z | B z.1 z.2})
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (u : Lp ℂ 2 InputVolume)
    (hInput : ∀ᵐ x ∂InputVolume, u x = 0 ∨
      exchangeNativePlateauInputTest o (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) x = 0) :
    let R := exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order
    ∀ᵐ x ∂OutputVolume, R u x = 0 ∨
      exchangeNativePlateauOutputTest p (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) x = 0 := by
  intro R
  let Q := exchangePlateauSingleton P
  let t := exchangePlateauPairIndicator B
  let G := exchangeNativePlateauOutputTest (ι := ι) (L := L) p Q t
  have hLaw := exchangeFillingNativeJointRotation_plateauPairLaw o p hL hM θ hθ hPhysical
    φ hφ hSupport P hP hPlateau B hB order hOrder hAll u
  have hZero : (∫ x, G x * ‖R u x‖ ^ 2 ∂OutputVolume) = 0 := by
    refine hLaw.trans ?_
    calc
      _ = ∫ _ : ι → Torus L ⊕ Torus M, (0 : ℝ) ∂InputVolume := by
        apply integral_congr_ae
        filter_upwards [hInput] with x hx
        rcases hx with hz | hz
        · simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        · simp only [hz, zero_mul]
      _ = _ := integral_zero _ _
  have hG : Measurable G := exchangeNativePlateauPairOutputTest_measurable p P hP B hB
  have hG₀ (x : ι → ExchangeFillingChartPoint L M M) : 0 ≤ G x :=
    (exchangePlateauPairIndicator_bounds B _).1
  have hG₁ (x : ι → ExchangeFillingChartPoint L M M) : G x ≤ 1 :=
    (exchangePlateauPairIndicator_bounds B _).2
  have hI := integrable_weighted_norm_sq G hG hG₀ hG₁ (R u)
  have hAE := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ mul_nonneg (hG₀ x) (sq_nonneg _)) hI).mp hZero
  filter_upwards [hAE] with x hx
  change G x * ‖R u x‖ ^ 2 = 0 at hx
  rcases mul_eq_zero.mp hx with hx | hx
  · exact Or.inr hx
  · exact Or.inl (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

end
end BoseEinstein
