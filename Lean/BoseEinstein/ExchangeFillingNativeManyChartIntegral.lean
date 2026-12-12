import BoseEinstein.ExchangeFillingNativeManyChartWave

/-! Integration of the native multichart kinetic correction on the actual torus volumes. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private rotateLabel_apply_physical_chart rotateLabel_apply_auxiliary_chart
  rotateLabel_apply_physical_exterior rotateLabel_apply_auxiliary_exterior rotateLabel_apply_discarded
  from BoseEinstein.ExchangeFillingNativeManyChartWave
open private exchangeFillingZone_notMem_of_outside from BoseEinstein.ExchangeFillingNativeOneLabelExterior

variable {C ι : Type*} [finiteCharts : Fintype C] [DecidableEq C] [MeasurableSpace C] [DecidableEq ι]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Coord" => Fin 3 → ℝ

/-- Inclusion of an auxiliary torus with a specified routing tag. -/
def auxiliaryPoint (c : C) (d : Bool) (y : Torus M) : Point := .inr (c, d, y)

omit [Fintype C] [DecidableEq C] in
theorem measurable_auxiliaryPoint (c : C) (d : Bool) :
    Measurable (auxiliaryPoint (L := L) (M := M) c d) :=
  measurable_inr.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- The physical volume and one copy of the volume for every retained and discarded species. -/
def pointVolume (C : Type*) [Fintype C] [MeasurableSpace C] (L M : SideLength) :
    Measure (ExchangeFillingManyChartPoint C L M) :=
  (volume : Measure (Torus L)).map Sum.inl +
    ∑ c : C, ((volume : Measure (Torus M)).map (auxiliaryPoint c false) +
      (volume : Measure (Torus M)).map (auxiliaryPoint c true))

instance : IsFiniteMeasure (pointVolume C L M) := by
  unfold pointVolume
  infer_instance

def chartVolume (H : ℝ) : Measure Coord :=
  (volume : Measure Coord).restrict (localHalfOpenCube 0 H)

instance (H : ℝ) : SigmaFinite (chartVolume H) := by
  unfold chartVolume
  infer_instance

omit [Fintype C] [DecidableEq C] in
theorem measurable_chartPoint (c : C) (b : Bool) : Measurable (F.chartPoint c b) := by
  cases b
  · exact measurable_inl.comp (continuous_localExchangeProject L _).measurable
  · exact (measurable_auxiliaryPoint c false).comp (continuous_localExchangeProject M _).measurable

include finiteCharts in
/-- The physical complement and the identities on each auxiliary outside the rotated charts. -/
private def exteriorIntegral (f : Point → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y, f (.inl y) ∂(volume.restrict (⋃ c, localExchangeCell L (F.physicalOrigin c) (F.H c))ᶜ)) +
    ∑ c, ((∫⁻ y, f (auxiliaryPoint c false y) ∂
      (volume.restrict (localExchangeCell M (F.auxiliaryOrigin c) (F.H c))ᶜ)) +
      ∫⁻ y, f (auxiliaryPoint c true y) ∂volume)

set_option maxHeartbeats 1400000 in
omit [DecidableEq C] in
private theorem lintegral_eq_chart_add_exterior (f : Point → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂pointVolume C L M) =
      (∑ c, ∫⁻ z, (f (F.chartPoint c false z) + f (F.chartPoint c true z)) ∂chartVolume (F.H c)) +
        F.exteriorIntegral f := by
  classical
  let A c := localExchangeCell L (F.physicalOrigin c) (F.H c)
  let B c := localExchangeCell M (F.auxiliaryOrigin c) (F.H c)
  have hA c : MeasurableSet (A c) := measurableSet_localExchangeCell L _ _
  have hB c : MeasurableSet (B c) := measurableSet_localExchangeCell M _ _
  have hFull : MeasurableSet (⋃ c, A c) := MeasurableSet.iUnion hA
  have hPhysVol : (volume : Measure (Torus L)) =
      (∑ c, (volume : Measure (Torus L)).restrict (A c)) + volume.restrict (⋃ c, A c)ᶜ := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion F.physicalDisjoint hA,
      Measure.restrict_add_restrict_compl hFull]
  have hPhys : (∫⁻ y, f (.inl y) ∂volume) =
      (∑ c, ∫⁻ z, f (F.chartPoint c false z) ∂chartVolume (F.H c)) +
        ∫⁻ y, f (.inl y) ∂(volume.restrict (⋃ c, A c)ᶜ) := by
    conv_lhs => rw [hPhysVol, lintegral_add_measure, lintegral_finsetSum_measure]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    have hfL : Measurable (fun y : Torus L ↦ f (.inl y)) := hf.comp measurable_inl
    rw [← (measurePreserving_localExchangeProject_restrict L (F.physicalOrigin c) (F.physicalFits c)).map_eq,
      lintegral_map hfL (continuous_localExchangeProject L _).measurable]
    rfl
  have hAux (c : C) : (∫⁻ y, f (auxiliaryPoint c false y) ∂volume) =
      (∫⁻ z, f (F.chartPoint c true z) ∂chartVolume (F.H c)) +
        ∫⁻ y, f (auxiliaryPoint c false y) ∂(volume.restrict (B c)ᶜ) := by
    have he := lintegral_add_measure (fun y ↦ f (auxiliaryPoint c false y))
      ((volume : Measure (Torus M)).restrict (B c)) (volume.restrict (B c)ᶜ)
    have hfM : Measurable (fun y : Torus M ↦ f (auxiliaryPoint c false y)) :=
      hf.comp (measurable_auxiliaryPoint c false)
    rw [Measure.restrict_add_restrict_compl (hB c)] at he
    rw [he, ← (measurePreserving_localExchangeProject_restrict M (F.auxiliaryOrigin c)
        (F.auxiliaryFits c)).map_eq,
      lintegral_map hfM (continuous_localExchangeProject M _).measurable]
    rfl
  unfold pointVolume
  rw [lintegral_add_measure, lintegral_map hf measurable_inl, lintegral_finsetSum_measure, hPhys]
  have hAuxBoth (c : C) :
      (∫⁻ y, f y ∂((volume : Measure (Torus M)).map (auxiliaryPoint c false) +
        (volume : Measure (Torus M)).map (auxiliaryPoint c true))) =
        (∫⁻ z, f (F.chartPoint c true z) ∂chartVolume (F.H c)) +
        ((∫⁻ y, f (auxiliaryPoint c false y) ∂(volume.restrict (B c)ᶜ)) +
          ∫⁻ y, f (auxiliaryPoint c true y) ∂volume) := by
    rw [lintegral_add_measure, lintegral_map hf (measurable_auxiliaryPoint c false),
      lintegral_map hf (measurable_auxiliaryPoint c true), hAux c, add_assoc]
  have hChart (c : C) :
      (∫⁻ z, f (F.chartPoint c false z) + f (F.chartPoint c true z) ∂chartVolume (F.H c)) =
        (∫⁻ z, f (F.chartPoint c false z) ∂chartVolume (F.H c)) +
          ∫⁻ z, f (F.chartPoint c true z) ∂chartVolume (F.H c) :=
    lintegral_add_left (hf.comp (F.measurable_chartPoint c false)) _
  simp_rw [hAuxBoth, hChart, Finset.sum_add_distrib]
  unfold exteriorIntegral A B
  rw [Finset.sum_add_distrib]
  abel

omit [DecidableEq C] [MeasurableSpace C] in
private theorem exteriorIntegral_congr {f g : Point → ℝ≥0∞}
    (hPhysical : ∀ y, (∀ c, y ∉ localExchangeCell L (F.physicalOrigin c) (F.H c)) →
      f (.inl y) = g (.inl y))
    (hAuxiliary : ∀ c y, y ∉ localExchangeCell M (F.auxiliaryOrigin c) (F.H c) →
      f (auxiliaryPoint c false y) = g (auxiliaryPoint c false y))
    (hDiscarded : ∀ c y, f (auxiliaryPoint c true y) = g (auxiliaryPoint c true y)) :
    F.exteriorIntegral f = F.exteriorIntegral g := by
  unfold exteriorIntegral
  apply congrArg₂ (· + ·)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.iUnion (fun c ↦
      measurableSet_localExchangeCell L (F.physicalOrigin c) (F.H c))).compl] with y hy
    exact hPhysical y fun c hc ↦ hy (mem_iUnion_of_mem c hc)
  · apply Finset.sum_congr rfl
    intro c _
    apply congrArg₂ (· + ·)
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_localExchangeCell M (F.auxiliaryOrigin c) (F.H c)).compl]
        with y hy
      exact hAuxiliary c y hy
    · exact lintegral_congr (hDiscarded c)

/-- The angular kinetic charge on one chart, including its retained auxiliary amplitude. -/
def angularDensity (c : C) (a : ι) (j : Fin 3) (U : (ι → Point) → ℂ) (x : ι → Point) (z : Coord) :
    ℝ≥0∞ :=
  ENNReal.ofReal (fderiv ℝ (F.angle c) z (Pi.single j 1) ^ 2 *
    (‖U (Function.update x a (F.chartPoint c false z))‖ ^ 2 +
      ‖U (Function.update x a (F.chartPoint c true z))‖ ^ 2))

set_option maxHeartbeats 1400000 in
/-- For each frozen spectator configuration, the native direction kinetic energy gains
exactly the sum of the distinct chart charges. The discarded tori contribute unchanged. -/
theorem lintegral_directionalKinetic_rotateLabel [Fintype ι]
    (a : ι) (j : Fin 3) (U : (ι → Point) → ℂ)
    (hU : ∀ x, DifferentiableAt ℝ (fun t ↦ U (Function.update x a (shiftPoint j t (x a)))) 0)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (physicalTag ∘ x) ≠ n → U x = 0)
    (x : ι → Point)
    (hIn : Measurable (fun y ↦ directionalDerivative a j U (Function.update x a y)))
    (hOut : Measurable (fun y ↦ directionalDerivative a j (F.rotateLabel a U) (Function.update x a y))) :
    (∫⁻ y, ENNReal.ofReal (‖directionalDerivative a j (F.rotateLabel a U) (Function.update x a y)‖ ^ 2)
      ∂pointVolume C L M) =
      (∫⁻ y, ENNReal.ofReal (‖directionalDerivative a j U (Function.update x a y)‖ ^ 2) ∂pointVolume C L M) +
        ∑ c, ∫⁻ z, F.angularDensity c a j U x z ∂chartVolume (F.H c) := by
  let f y := ENNReal.ofReal (‖directionalDerivative a j (F.rotateLabel a U) (Function.update x a y)‖ ^ 2)
  let g y := ENNReal.ofReal (‖directionalDerivative a j U (Function.update x a y)‖ ^ 2)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (hOut.norm.pow_const 2)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (hIn.norm.pow_const 2)
  have hExt : F.exteriorIntegral f = F.exteriorIntegral g := by
    apply F.exteriorIntegral_congr
    · intro y hy
      simp only [f, g, F.directionalDerivative_eq_physical_exterior a j U x hy]
    · intro c y hy
      simp only [f, g, auxiliaryPoint, F.directionalDerivative_eq_auxiliary_exterior c a j U x hy]
    · intro c y
      simp only [f, g, auxiliaryPoint, F.directionalDerivative_eq_discarded c a j U x y]
  have hChart (c : C) :
      (∫⁻ z, (f (F.chartPoint c false z) + f (F.chartPoint c true z)) ∂chartVolume (F.H c)) =
        (∫⁻ z, (g (F.chartPoint c false z) + g (F.chartPoint c true z)) ∂chartVolume (F.H c)) +
          ∫⁻ z, F.angularDensity c a j U x z ∂chartVolume (F.H c) := by
    have hMeas : Measurable (fun z ↦ g (F.chartPoint c false z) + g (F.chartPoint c true z)) :=
      (hg.comp (F.measurable_chartPoint c false)).add (hg.comp (F.measurable_chartPoint c true))
    rw [← lintegral_add_left hMeas]
    apply lintegral_congr_ae
    filter_upwards [ae_exchangeFillingChartInterior (F.H c)] with z hz
    dsimp only [f, g, angularDensity]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (F.directionalKinetic_on_chart c a j U hU n hNum x z hz)
  change (∫⁻ y, f y ∂pointVolume C L M) = (∫⁻ y, g y ∂pointVolume C L M) + _
  rw [F.lintegral_eq_chart_add_exterior f hf, F.lintegral_eq_chart_add_exterior g hg, hExt]
  simp_rw [hChart, Finset.sum_add_distrib]
  abel

private theorem norm_sq_rotation (φ : ℝ) (A B : ℂ) :
    ‖(Real.cos φ : ℂ) * A + (Real.sin φ : ℂ) * B‖ ^ 2 +
        ‖-(Real.sin φ : ℂ) * A + (Real.cos φ : ℂ) * B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
  linear_combination (A.re ^ 2 + A.im ^ 2 + B.re ^ 2 + B.im ^ 2) *
    Real.sin_sq_add_cos_sq φ

/-- The actual one-label rotation preserves the full mass in its frozen spectator fiber. -/
theorem lintegral_norm_sq_rotateLabel (a : ι) (U : (ι → Point) → ℂ) (x : ι → Point)
    (hIn : Measurable (fun y ↦ U (Function.update x a y)))
    (hOut : Measurable (fun y ↦ F.rotateLabel a U (Function.update x a y))) :
    (∫⁻ y, ENNReal.ofReal (‖F.rotateLabel a U (Function.update x a y)‖ ^ 2) ∂pointVolume C L M) =
      ∫⁻ y, ENNReal.ofReal (‖U (Function.update x a y)‖ ^ 2) ∂pointVolume C L M := by
  let f y := ENNReal.ofReal (‖F.rotateLabel a U (Function.update x a y)‖ ^ 2)
  let g y := ENNReal.ofReal (‖U (Function.update x a y)‖ ^ 2)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (hOut.norm.pow_const 2)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (hIn.norm.pow_const 2)
  change (∫⁻ y, f y ∂pointVolume C L M) = ∫⁻ y, g y ∂pointVolume C L M
  rw [F.lintegral_eq_chart_add_exterior f hf, F.lintegral_eq_chart_add_exterior g hg]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro c _
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_localHalfOpenCube 0 (F.H c))] with z hz
    dsimp only [f, g]
    rw [rotateLabel_apply_physical_chart F c a U x hz, rotateLabel_apply_auxiliary_chart F c a U x hz,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      norm_sq_rotation]
  · apply F.exteriorIntegral_congr
    · intro y hy
      have h := rotateLabel_apply_physical_exterior F a U (Function.update x a (.inl y))
        (Function.update_self _ _ _) (fun c ↦ exchangeFillingZone_notMem_of_outside L
          (F.physicalOrigin c) (F.physicalFits c) (F.margin_pos c) (hy c))
      simp only [f, g, h]
    · intro c y hy
      have h := rotateLabel_apply_auxiliary_exterior F c a U (Function.update x a (.inr (c, false, y)))
        (Function.update_self _ _ _) (exchangeFillingZone_notMem_of_outside M
          (F.auxiliaryOrigin c) (F.auxiliaryFits c) (F.margin_pos c) hy)
      simp only [f, g, auxiliaryPoint, h]
    · intro c y
      have h := rotateLabel_apply_discarded F c a U (Function.update x a (.inr (c, true, y)))
        (Function.update_self _ _ _)
      simp only [f, g, auxiliaryPoint, h]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
