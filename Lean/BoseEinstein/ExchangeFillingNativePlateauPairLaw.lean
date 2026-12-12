import BoseEinstein.ExchangeFillingPlateauPairTests

/-! The native rotation identifies the collision test on the two plateaus. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι]
variable {L M : SideLength}

local notation "Z" => Fin 3 → ℝ

/-- Singleton fibers read the entire discrete position configuration on the plateau. -/
def exchangePlateauSingleton (P : Set Z) (z : Z) : Set Z := {x | x ∈ P ∧ x = z}

/-- Indicator that two different labels on the plateau have positions in the relation. -/
def exchangePlateauPairIndicator (R : Z → Z → Prop) (N : Z → ℕ) : ℝ :=
  if exchangePlateauPairPresent R N then 1 else 0

private theorem exchangePlateauPairIndicator_bounds (R : Z → Z → Prop) (N : Z → ℕ) :
    0 ≤ exchangePlateauPairIndicator R N ∧ exchangePlateauPairIndicator R N ≤ 1 := by
  unfold exchangePlateauPairIndicator
  split <;> norm_num

private theorem exchangeNativePlateauPairInputTest_measurable (o : Torus L)
    (P : Set Z) (hP : MeasurableSet P) (R : Z → Z → Prop)
    (hR : MeasurableSet {z : Z × Z | R z.1 z.2}) :
    Measurable (exchangeNativePlateauInputTest (ι := ι) (M := M) o
      (exchangePlateauSingleton P) (exchangePlateauPairIndicator R)) := by
  let f := localExchangeLift L o
  let F : Torus L ⊕ Torus M → Z := Sum.elim f (fun _ ↦ 0)
  let A : Set (Torus L ⊕ Torus M) := {x | Sum.elim (fun y ↦ f y ∈ P) (fun _ ↦ False) x}
  have hm : Measurable f := (measurePreserving_localExchangeLift L o).measurable
  have hF : Measurable F := hm.sumElim measurable_const
  have hA : MeasurableSet A := measurableSet_sum_iff.mpr ⟨hm hP, MeasurableSet.empty⟩
  convert measurable_exchangePlateauPairPresent (ι := ι) F hF hA hR using 1
  funext x
  unfold exchangeNativePlateauInputTest exchangePlateauPairIndicator
  congr 2
  funext z
  apply Finset.sum_congr rfl
  intro i _
  rcases h : x i with y | y
  · by_cases hy : f y ∈ P
    · simp [h, hy, F, A, f, exchangePlateauSingleton, exchangeNativePlateauPhysicalFeature] at *
    · simp [h, hy, F, A, f, exchangePlateauSingleton, exchangeNativePlateauPhysicalFeature] at *
  · simp [A, exchangeNativePlateauPhysicalFeature]

private theorem exchangeNativePlateauPairOutputTest_measurable (p : Torus M)
    (P : Set Z) (hP : MeasurableSet P) (R : Z → Z → Prop)
    (hR : MeasurableSet {z : Z × Z | R z.1 z.2}) :
    Measurable (exchangeNativePlateauOutputTest (ι := ι) (L := L) p
      (exchangePlateauSingleton P) (exchangePlateauPairIndicator R)) := by
  let f := localExchangeLift M p
  let F : ExchangeFillingChartPoint L M M → Z := Sum.elim (Sum.elim (fun _ ↦ 0) f) (fun _ ↦ 0)
  let A : Set (ExchangeFillingChartPoint L M M) :=
    {x | Sum.elim (Sum.elim (fun _ ↦ False) (fun y ↦ f y ∈ P)) (fun _ ↦ False) x}
  have hm : Measurable f := (measurePreserving_localExchangeLift M p).measurable
  have hF : Measurable F := (measurable_const.sumElim hm).sumElim measurable_const
  have hA : MeasurableSet A := measurableSet_sum_iff.mpr
    ⟨measurableSet_sum_iff.mpr ⟨MeasurableSet.empty, hm hP⟩, MeasurableSet.empty⟩
  convert measurable_exchangePlateauPairPresent (ι := ι) F hF hA hR using 1
  funext x
  unfold exchangeNativePlateauOutputTest exchangePlateauPairIndicator
  congr 2
  funext z
  apply Finset.sum_congr rfl
  intro i _
  rcases h : x i with (y | y) | y
  · simp [A, exchangeNativePlateauAuxiliaryFeature]
  · by_cases hy : f y ∈ P
    · simp [h, hy, F, A, f, exchangePlateauSingleton, exchangeNativePlateauAuxiliaryFeature] at *
    · simp [h, hy, F, A, f, exchangePlateauSingleton, exchangeNativePlateauAuxiliaryFeature] at *
  · simp [A, exchangeNativePlateauAuxiliaryFeature]

variable [DecidableEq ι]

local notation "InputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "OutputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

set_option maxHeartbeats 2500000 in
/-- Every measurable collision test in the original physical plateau has exactly
the same probability in the retained auxiliary plateau. -/
theorem exchangeFillingNativeJointRotation_plateauPairLaw
    (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x i y, x i = Sum.inl y → θ i x = 0)
    (φ : Z → ℝ) (hφ : Measurable φ) (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (P : Set Z) (hP : MeasurableSet P) (hPlateau : ∀ z ∈ P, φ z = Real.pi / 2)
    (B : Z → Z → Prop) (hB : MeasurableSet {z : Z × Z | B z.1 z.2})
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (u : Lp ℂ 2 InputVolume) :
    let Q := exchangePlateauSingleton P
    let test := exchangePlateauPairIndicator B
    let R := exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order
    (∫ x, exchangeNativePlateauOutputTest p Q test x * ‖R u x‖ ^ 2 ∂OutputVolume) =
      ∫ x, exchangeNativePlateauInputTest o Q test x * ‖u x‖ ^ 2 ∂InputVolume := by
  intro Q test R
  have hIn : MemLp (fun (x : ι → Torus L ⊕ Torus M) ↦
      (exchangeNativePlateauInputTest o Q test x : ℂ)) ∞ InputVolume := by
    have hMeas := exchangeNativePlateauPairInputTest_measurable (ι := ι) (M := M) o P hP B hB
    apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hMeas).aestronglyMeasurable 1
    exact Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, exchangeNativePlateauInputTest, Complex.norm_real]
      rw [Real.norm_of_nonneg (exchangePlateauPairIndicator_bounds B _).1]
      exact (exchangePlateauPairIndicator_bounds B _).2
  have hOut : MemLp (fun (x : ι → ExchangeFillingChartPoint L M M) ↦
      (exchangeNativePlateauOutputTest p Q test x : ℂ)) ∞ OutputVolume := by
    have hMeas := exchangeNativePlateauPairOutputTest_measurable (ι := ι) (L := L) p P hP B hB
    apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hMeas).aestronglyMeasurable 1
    exact Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, exchangeNativePlateauOutputTest, Complex.norm_real]
      rw [Real.norm_of_nonneg (exchangePlateauPairIndicator_bounds B _).1]
      exact (exchangePlateauPairIndicator_bounds B _).2
  exact exchangeFillingNativeJointRotation_plateau_expectation o p hL hM θ hθ hPhysical φ hφ hSupport
    Q (fun _ z hz ↦ hPlateau z hz.1) test order hOrder hAll hIn hOut u

end
end BoseEinstein
