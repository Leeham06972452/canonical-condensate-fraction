import BoseEinstein.ExchangeFillingNativeManyChartLabelled
import BoseEinstein.ExchangeFillingNativeRotationCost

/-! Local position observables for the kinetic charges of the native independently tagged charts. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open private exteriorIntegral lintegral_eq_chart_add_exterior exteriorIntegral_congr
  from BoseEinstein.ExchangeFillingNativeManyChartIntegral
open private insertAt lintegral_split_label update_insertNth measurable_updatePoint
  from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private measurable_exchangeFillingInputAngularWeight measurable_exchangeFillingNativeRotationCollarIndicator
  from BoseEinstein.ExchangeFillingNativeRotationCost

variable {C ι : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable [DecidableEq ι] {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Coord" => Fin 3 → ℝ

/-- Read a chart observable on the physical torus and on its own retained auxiliary torus. -/
def livingFeature (c : C) (f : Torus L ⊕ Torus M → ℝ≥0∞) : Point → ℝ≥0∞ :=
  Sum.elim (fun t ↦ f (.inl t)) (fun y ↦ if y.1 = c ∧ y.2.1 = false then f (.inr y.2.2) else 0)

omit [Fintype C] in
theorem measurable_livingFeature (c : C) {f : Torus L ⊕ Torus M → ℝ≥0∞} (hf : Measurable f) :
    Measurable (livingFeature c f) :=
  Measurable.sumElim (hf.comp measurable_inl)
    (Measurable.ite ((measurable_fst (measurableSet_singleton c)).inter
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton false)))
      (hf.comp (measurable_inr.comp (measurable_snd.comp measurable_snd))) measurable_const)

/-- Each angular kinetic weight lives only on one physical chart and its retained auxiliary copy. -/
def angularWeight (c : C) (j : Fin 3) : Point → ℝ≥0∞ :=
  livingFeature c (exchangeFillingInputAngularWeight (F.physicalOrigin c) (F.auxiliaryOrigin c)
    (F.H c) (F.angle c) j)

omit [Fintype C] in
theorem measurable_angularWeight (c : C) (j : Fin 3) : Measurable (F.angularWeight c j) :=
  measurable_livingFeature c (measurable_exchangeFillingInputAngularWeight (F.physicalOrigin c)
    (F.auxiliaryOrigin c) (F.H c) ((F.smooth_angle c).of_le (by simp)) j)

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem angularWeight_eq_physical_exterior (c : C) (j : Fin 3) (t : Torus L)
    (ht : t ∉ localExchangeCell L (F.physicalOrigin c) (F.H c)) :
    F.angularWeight c j (.inl t) = 0 := by
  simp [angularWeight, livingFeature, exchangeFillingInputAngularWeight, ht]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem angularWeight_eq_auxiliary_exterior (c : C) (j : Fin 3) (t : Torus M)
    (ht : t ∉ localExchangeCell M (F.auxiliaryOrigin c) (F.H c)) :
    F.angularWeight c j (auxiliaryPoint c false t) = 0 := by
  simp [angularWeight, livingFeature, auxiliaryPoint, exchangeFillingInputAngularWeight, ht]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem angularWeight_chartPoint (c : C) (j : Fin 3) (b : Bool) {z : Coord}
    (hz : z ∈ localHalfOpenCube 0 (F.H c)) :
    F.angularWeight c j (F.chartPoint c b z) =
      ENNReal.ofReal (fderiv ℝ (F.angle c) z (Pi.single j 1) ^ 2) := by
  have hL := localExchangeLift_project L (F.physicalOrigin c) z (localExchange_cube_subset (F.physicalFits c) hz)
  have hM := localExchangeLift_project M (F.auxiliaryOrigin c) z (localExchange_cube_subset (F.auxiliaryFits c) hz)
  have hA : localExchangeProject L (F.physicalOrigin c) z ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
    change localExchangeLift L (F.physicalOrigin c) (localExchangeProject L (F.physicalOrigin c) z) ∈
      localHalfOpenCube 0 (F.H c)
    rwa [hL]
  have hB : localExchangeProject M (F.auxiliaryOrigin c) z ∈ localExchangeCell M (F.auxiliaryOrigin c) (F.H c) := by
    change localExchangeLift M (F.auxiliaryOrigin c) (localExchangeProject M (F.auxiliaryOrigin c) z) ∈
      localHalfOpenCube 0 (F.H c)
    rwa [hM]
  cases b <;> simp [chartPoint, angularWeight, livingFeature, exchangeFillingInputAngularWeight, hA, hB, hL, hM]

set_option maxHeartbeats 1200000 in
/-- The exact one-chart kinetic charge is the integral of the chart's angular
weight against the pre-rotation mass on the full native one-label volume. -/
theorem lintegral_angularDensity_eq_angularWeight (c : C) (a : ι) (j : Fin 3)
    (U : (ι → Point) → ℂ) (hU : Measurable U) (x : ι → Point) :
    (∫⁻ z, F.angularDensity c a j U x z ∂chartVolume (F.H c)) =
      ∫⁻ t, F.angularWeight c j t * ENNReal.ofReal (‖U (Function.update x a t)‖ ^ 2) ∂pointVolume C L M := by
  let f t := F.angularWeight c j t * ENNReal.ofReal (‖U (Function.update x a t)‖ ^ 2)
  have hUpd : Measurable (fun t : Point ↦ Function.update x a t) :=
    (measurable_updatePoint a).comp (measurable_const.prodMk measurable_id)
  have hf : Measurable f := (F.measurable_angularWeight c j).mul
    (ENNReal.measurable_ofReal.comp ((hU.comp hUpd).norm.pow_const 2))
  change _ = ∫⁻ t, f t ∂pointVolume C L M
  rw [lintegral_eq_chart_add_exterior F f hf]
  have he : exteriorIntegral F f = 0 := by
    have hEq : exteriorIntegral F f = exteriorIntegral F (fun _ ↦ 0) := by
      apply exteriorIntegral_congr F
      · intro t ht
        simp only [f, F.angularWeight_eq_physical_exterior c j t (ht c), zero_mul]
      · intro d t ht
        by_cases hd : d = c
        · subst d
          simp only [f, F.angularWeight_eq_auxiliary_exterior c j t ht, zero_mul]
        · simp [f, angularWeight, livingFeature, auxiliaryPoint, hd]
      · intro d t
        simp [f, angularWeight, livingFeature, auxiliaryPoint]
    rw [hEq]
    simp [exteriorIntegral]
  rw [he, add_zero, Finset.sum_eq_single c]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_localHalfOpenCube 0 (F.H c))] with z hz
    rw [show f (F.chartPoint c false z) = _ from congrArg (· * _) (F.angularWeight_chartPoint c j false hz),
      show f (F.chartPoint c true z) = _ from congrArg (· * _) (F.angularWeight_chartPoint c j true hz)]
    unfold angularDensity
    rw [← mul_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
  · intro d _ hdc
    rw [← lintegral_zero (μ := chartVolume (F.H d))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_localHalfOpenCube 0 (F.H d))] with z hz
    have hZ : localExchangeProject L (F.physicalOrigin d) z ∈ localExchangeCell L (F.physicalOrigin d) (F.H d) := by
      change localExchangeLift L (F.physicalOrigin d) (localExchangeProject L (F.physicalOrigin d) z) ∈
        localHalfOpenCube 0 (F.H d)
      rwa [localExchangeLift_project L _ z (localExchange_cube_subset (F.physicalFits d) hz)]
    have hOut := Set.disjoint_left.mp (F.physicalDisjoint hdc) hZ
    have h0 := F.angularWeight_eq_physical_exterior c j _ hOut
    have hL : f (F.chartPoint d false z) = 0 := by
      simp only [f, chartPoint, Bool.false_eq_true, ite_false, h0, zero_mul]
    rw [hL, zero_add]
    simp [f, chartPoint, angularWeight, livingFeature, hdc]
  · simp

section ProductVolume

variable {m : ℕ}
local notation "μ₁" => pointVolume C L M
local notation "μN" => Measure.pi (fun _ : Fin (m + 1) ↦ μ₁)
local notation "μrest" => Measure.pi (fun _ : Fin m ↦ μ₁)

/-- The angular charge of one chart on the whole labelled volume is a genuine
position-weighted expectation of the pre-rotation wave. -/
theorem lintegral_product_angularDensity_eq_angularWeight (c : C) (a : Fin (m + 1)) (j : Fin 3)
    (U : (Fin (m + 1) → Point) → ℂ) (hU : Measurable U) :
    (∫⁻ y, ∫⁻ z, F.angularDensity c a j U (insertAt a (.inl 0) y) z ∂chartVolume (F.H c) ∂μrest) =
      ∫⁻ x, F.angularWeight c j (x a) * ENNReal.ofReal (‖U x‖ ^ 2) ∂μN := by
  let f (x : Fin (m + 1) → Point) := F.angularWeight c j (x a) * ENNReal.ofReal (‖U x‖ ^ 2)
  have hf : Measurable f := ((F.measurable_angularWeight c j).comp (measurable_pi_apply a)).mul
    (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))
  change _ = ∫⁻ x, f x ∂μN
  rw [lintegral_split_label a f hf]
  apply lintegral_congr
  intro y
  rw [F.lintegral_angularDensity_eq_angularWeight c a j U hU]
  apply lintegral_congr
  intro t
  simp only [f, update_insertNth, insertAt, Fin.insertNth_apply_same]

/-- The exact directional accounting written entirely in terms of the pre-rotation labelled wave. -/
theorem lintegral_directionalKinetic_rotate_eq_angularWeight
    (a : Fin (m + 1)) (j : Fin 3) (U : (Fin (m + 1) → Point) → ℂ)
    (hU : Measurable U) (hDiff : DirectionallyDifferentiable a j U)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (physicalTag ∘ x) ≠ n → U x = 0)
    (order : List (Fin (m + 1))) (hOrder : order.Nodup) (ha : a ∈ order) :
    (∫⁻ x, ENNReal.ofReal (‖directionalDerivative a j (F.rotate order U) x‖ ^ 2) ∂μN) =
      (∫⁻ x, ENNReal.ofReal (‖directionalDerivative a j U x‖ ^ 2) ∂μN) +
        ∑ c, ∫⁻ x, F.angularWeight c j (x a) * ENNReal.ofReal (‖U x‖ ^ 2) ∂μN := by
  rw [F.lintegral_directionalKinetic_rotate a j U hU hDiff n hNum order hOrder ha]
  simp_rw [F.lintegral_product_angularDensity_eq_angularWeight _ a j U hU]

/-- The full kinetic energy of the rotated labelled product is the original kinetic
energy plus the sum of the exact chart charges over every label and direction. -/
theorem lintegral_totalKinetic_rotate_eq_angularWeight
    (U : (Fin (m + 1) → Point) → ℂ)
    (hU : Measurable U) (hDiff : ∀ a j, DirectionallyDifferentiable a j U)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (physicalTag ∘ x) ≠ n → U x = 0)
    (order : List (Fin (m + 1))) (hOrder : order.Nodup) (hAll : ∀ a, a ∈ order) :
    (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x,
      ENNReal.ofReal (‖directionalDerivative q.1 q.2 (F.rotate order U) x‖ ^ 2) ∂μN) =
      (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x,
        ENNReal.ofReal (‖directionalDerivative q.1 q.2 U x‖ ^ 2) ∂μN) +
        ∑ c, ∑ q : Fin (m + 1) × Fin 3, ∫⁻ x,
          F.angularWeight c q.2 (x q.1) * ENNReal.ofReal (‖U x‖ ^ 2) ∂μN := by
  simp_rw [F.lintegral_directionalKinetic_rotate_eq_angularWeight _ _ U hU (hDiff _ _) n hNum order hOrder (hAll _),
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]

end ProductVolume

/-- The retained rotation collar keeps its own chart tag, and the physical collar is on
the original physical torus. -/
def collarIndicator (c : C) (α β : ℝ) : Point → ℝ≥0∞ :=
  livingFeature c (exchangeFillingNativeRotationCollarIndicator (F.physicalOrigin c)
    (F.auxiliaryOrigin c) (F.H c) α β)

omit [Fintype C] in
theorem measurable_collarIndicator (c : C) (α β : ℝ) : Measurable (F.collarIndicator c α β) :=
  measurable_livingFeature c (measurable_exchangeFillingNativeRotationCollarIndicator (F.physicalOrigin c)
    (F.auxiliaryOrigin c) (F.H c) α β)

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The canonical angle pays the inverse square of its own collar width, with
the absolute constant of the original Euclidean chart. -/
theorem exists_angularWeight_canonical_le_collarIndicator :
    ∃ D > (0 : ℝ), ∀ (c : C) (j : Fin 3) {α β : ℝ}, α < β →
      F.angle c = canonicalExchangeRotationAngle (F.H c) α β → ∀ x : Point,
      F.angularWeight c j x ≤ ENNReal.ofReal ((D / (β - α)) ^ 2) * F.collarIndicator c α β x := by
  obtain ⟨D, hD, hBound⟩ := exists_canonicalExchangeRotationAngle_fderiv_bound
  refine ⟨D, hD, fun c j {α β} hα hφ x ↦ ?_⟩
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
        exchangeFillingNativeRotationCollarIndicator] using
        h M (F.auxiliaryOrigin c) y
    · simp [angularWeight, collarIndicator, livingFeature, hy]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
