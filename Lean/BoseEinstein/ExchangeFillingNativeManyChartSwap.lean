import BoseEinstein.ExchangeFillingNativeManyChartIntegral

/-! Measured exchange of the two positions in one chart of a native family. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private lintegral_eq_chart_add_exterior exteriorIntegral_congr from BoseEinstein.ExchangeFillingNativeManyChartIntegral

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M

/-- An exchange of the two native points of one chart, with every other
position and species unchanged. -/
def chartSwap (c : C) : Point → Point := by
  classical
  exact Sum.elim
    (fun x ↦ if x ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) then
      .inr (c, false, localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x) else .inl x)
    (fun y ↦ if y.1 = c ∧ y.2.1 = false ∧ y.2.2 ∈ localExchangeCell M (F.auxiliaryOrigin c) (F.H c) then
      .inl (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) y.2.2) else .inr y)

omit [Fintype C] in
/-- The one-chart swap is measurable on the true native position sum. -/
theorem measurable_chartSwap (c : C) : Measurable (F.chartSwap c) := by
  unfold chartSwap
  apply Measurable.sumElim
  · exact Measurable.ite (measurableSet_localExchangeCell L _ _)
      ((measurable_auxiliaryPoint c false).comp (measurable_localExchangeTransport L M _ _)) measurable_inl
  · have hC : MeasurableSet {y : C × Bool × Torus M | y.1 = c} := measurable_fst (measurableSet_singleton c)
    have h : MeasurableSet {y : C × Bool × Torus M | y.1 = c ∧ y.2.1 = false ∧
        y.2.2 ∈ localExchangeCell M (F.auxiliaryOrigin c) (F.H c)} :=
      hC.inter
        (((measurable_fst.comp measurable_snd) (measurableSet_singleton false)).inter
          ((measurable_snd.comp measurable_snd) (measurableSet_localExchangeCell M _ _)))
    exact Measurable.ite h (measurable_inl.comp ((measurable_localExchangeTransport M L _ _).comp
      (measurable_snd.comp measurable_snd))) measurable_inr

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem chartPoint_chart_mem (c : C) (b : Bool) {z : Fin 3 → ℝ} (hz : z ∈ localHalfOpenCube 0 (F.H c)) :
    if b then localExchangeProject M (F.auxiliaryOrigin c) z ∈ localExchangeCell M (F.auxiliaryOrigin c) (F.H c)
    else localExchangeProject L (F.physicalOrigin c) z ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    change localExchangeLift L (F.physicalOrigin c) (localExchangeProject L (F.physicalOrigin c) z) ∈ localHalfOpenCube 0 (F.H c)
    rwa [localExchangeLift_project L _ _ (localExchange_cube_subset (F.physicalFits c) hz)]
  · simp only [ite_true]
    change localExchangeLift M (F.auxiliaryOrigin c) (localExchangeProject M (F.auxiliaryOrigin c) z) ∈ localHalfOpenCube 0 (F.H c)
    rwa [localExchangeLift_project M _ _ (localExchange_cube_subset (F.auxiliaryFits c) hz)]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- In the common chart, the swap sends a point to the other retained species. -/
theorem chartSwap_chartPoint (c : C) (b : Bool) {z : Fin 3 → ℝ} (hz : z ∈ localHalfOpenCube 0 (F.H c)) :
    F.chartSwap c (F.chartPoint c b z) = F.chartPoint c (!b) z := by
  have h := F.chartPoint_chart_mem c b hz
  cases b
  · have hMem : localExchangeProject L (F.physicalOrigin c) z ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
      simpa only [Bool.false_eq_true, ite_false] using h
    simp [chartPoint, chartSwap, hMem, localExchangeTransport_project L M (F.physicalOrigin c)
      (F.auxiliaryOrigin c) (localExchange_cube_subset (F.physicalFits c) hz)]
  · have hMem : localExchangeProject M (F.auxiliaryOrigin c) z ∈ localExchangeCell M (F.auxiliaryOrigin c) (F.H c) := by
      simpa only [ite_true] using h
    simp [chartPoint, chartSwap, hMem, localExchangeTransport_project M L (F.auxiliaryOrigin c)
      (F.physicalOrigin c) (localExchange_cube_subset (F.auxiliaryFits c) hz)]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Outside a chart, its swap fixes every point of each other chart. -/
theorem chartSwap_other_chartPoint {c e : C} (hce : c ≠ e) (b : Bool) {z : Fin 3 → ℝ}
    (hz : z ∈ localHalfOpenCube 0 (F.H e)) : F.chartSwap c (F.chartPoint e b z) = F.chartPoint e b z := by
  have h := F.chartPoint_chart_mem e b hz
  cases b
  · have hOut := Set.disjoint_left.mp (F.physicalDisjoint hce.symm) h
    simp [chartSwap, chartPoint, hOut]
  · simp [chartSwap, chartPoint, hce.symm]

set_option maxHeartbeats 1500000 in
/-- Swapping one disjoint chart preserves the physical volume and all
independently tagged auxiliary and discarded native volumes together. -/
theorem measurePreserving_chartSwap (c : C) :
    MeasurePreserving (F.chartSwap c) (pointVolume C L M) (pointVolume C L M) := by
  refine ⟨F.measurable_chartSwap c, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  rw [lintegral_map hg (F.measurable_chartSwap c)]
  let f := g ∘ F.chartSwap c
  have hf : Measurable f := hg.comp (F.measurable_chartSwap c)
  change (∫⁻ y, f y ∂pointVolume C L M) = ∫⁻ y, g y ∂pointVolume C L M
  rw [lintegral_eq_chart_add_exterior F f hf, lintegral_eq_chart_add_exterior F g hg]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro e _
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_localHalfOpenCube (0 : Fin 3 → ℝ) (F.H e))] with z hz
    change g (F.chartSwap c (F.chartPoint e false z)) + g (F.chartSwap c (F.chartPoint e true z)) = _
    by_cases h : c = e
    · subst e
      rw [F.chartSwap_chartPoint c false hz, F.chartSwap_chartPoint c true hz]
      exact add_comm _ _
    · rw [F.chartSwap_other_chartPoint h false hz, F.chartSwap_other_chartPoint h true hz]
  · apply exteriorIntegral_congr F
    · intro y hy
      simp [f, chartSwap, hy c]
    · intro e y hy
      by_cases h : e = c
      · subst e
        simp [f, chartSwap, auxiliaryPoint, hy]
      · simp [f, chartSwap, auxiliaryPoint, h]
    · intro e y
      simp [f, chartSwap, auxiliaryPoint]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
