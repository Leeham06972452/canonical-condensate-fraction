import BoseEinstein.LocalStateTranslationCovariance
import BoseEinstein.LocalTorusPositionChart
import BoseEinstein.SharpScatteringTorusObservable

/-!
# Localization of the sharp scattering observable

The squared shell amplitudes determine a measure of the selected partner.
Stationarity makes this measure proportional to torus volume. Restricting
the selected partner to a unit cube therefore gives the global form per
unit volume.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

noncomputable section

section Localization

open scoped Classical

variable {X ι I : Type*} [MeasurableSpace X] [Fintype ι]

theorem isolatedShellPairOperator_norm_sq_eq_setIntegral
    (μ : Measure X) [IsFiniteMeasure μ]
    {K : X × X → ℂ} {Q : Set X} {D : Set (X × X)}
    (hK : Measurable K) (hQ : MeasurableSet Q) (hD : MeasurableSet D)
    (C : ℝ≥0) (hC : ∀ y, (∫⁻ x, ‖K (x, y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2)
    (i : ι) (j : {k : ι // k ≠ i}) (f : Lp ℂ 2 (shellConfigurationMeasure μ ι)) :
    ‖isolatedShellPairOperator μ K Q D hK hQ hD C hC i j f‖ ^ 2 =
      ∫ Y in (fun Y : {k : ι // k ≠ i} → X ↦ Y j) ⁻¹' Q,
        ‖isolatedShellPairOperator μ K univ D hK MeasurableSet.univ hD C hC i j f Y‖ ^ 2
          ∂shellConfigurationMeasure μ {k : ι // k ≠ i} := by
  rw [← integral_lp_norm_sq, ← integral_indicator (hQ.preimage (measurable_pi_apply j))]
  apply integral_congr_ae
  filter_upwards [isolatedShellPairOperator_ae μ K Q D hK hQ hD C hC j f,
    isolatedShellPairOperator_ae μ K univ D hK MeasurableSet.univ hD C hC j f]
    with Y hLocal hGlobal
  rw [hLocal]
  by_cases hY : Y j ∈ Q
  · rw [indicator_of_mem (show Y ∈ (fun Z ↦ Z j) ⁻¹' Q from hY), hGlobal]
    simp only [shellFibreAmplitude, isolatedShellRow, isolatedShellConfigurations,
      mem_ofPred_eq, hY, true_and, mem_univ]
  · rw [indicator_of_notMem (show Y ∉ (fun Z ↦ Z j) ⁻¹' Q from hY)]
    simp [shellFibreAmplitude, isolatedShellRow, isolatedShellConfigurations, hY]

variable (L : SideLength)
  {K : Torus L × Torus L → ℂ} {D : Set (Torus L × Torus L)}
  (hK : Measurable K) (hD : MeasurableSet D)
  (C : ℝ≥0) (hC : ∀ y, (∫⁻ x, ‖K (x, y)‖ₑ ^ 2) ≤ (C : ℝ≥0∞) ^ 2)
  (w : I → ℝ) (f : I → Lp ℂ 2 (shellConfigurationMeasure (volume : Measure (Torus L)) ι))

/-- The expectation of the shell operator in a spectral mixture, with the
selected partner restricted to the specified center window. -/
def torusIsolatedShellExpectation {Q : Set (Torus L)} (hQ : MeasurableSet Q) : ℝ :=
  ∑' a, w a * (⟪f a, isolatedShellSectorOperator volume K Q D hK hQ hD C hC (f a)⟫_ℂ).re

/-- The squared global shell amplitudes in the coordinates left over after
integrating the distinguished particle. -/
def torusIsolatedShellPartnerWaves (i : ι) (j : {k : ι // k ≠ i}) :
    I → Lp ℂ 2 (shellConfigurationMeasure (volume : Measure (Torus L)) {k : ι // k ≠ i}) :=
  fun a ↦ isolatedShellPairOperator volume K univ D hK MeasurableSet.univ hD C hC i j (f a)

/-- The law of the selected partner weighted by the squared shell amplitude. -/
def torusIsolatedShellPartnerMeasure (i : ι) (j : {k : ι // k ≠ i}) : Measure (Torus L) :=
  (spectralSpatialMeasure w (torusIsolatedShellPartnerWaves L hK hD C hC f i j)).map
    (fun Y ↦ Y j)

private theorem summable_torusIsolatedShellPairNorm {Q : Set (Torus L)} (hQ : MeasurableSet Q)
    (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2))
    (i : ι) (j : {k : ι // k ≠ i}) :
    Summable (fun a ↦ w a *
      ‖isolatedShellPairOperator volume K Q D hK hQ hD C hC i j (f a)‖ ^ 2) := by
  let T := isolatedShellPairOperator volume K Q D hK hQ hD C hC i j
  refine (hs.mul_left ((C : ℝ) ^ 2)).of_nonneg_of_le
    (fun a ↦ mul_nonneg (hw a) (sq_nonneg _)) (fun a ↦ ?_)
  have hNorm : ‖T (f a)‖ ≤ (C : ℝ) * ‖f a‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (norm_isolatedShellPairOperator_le volume K Q D hK hQ hD C hC i j) (norm_nonneg _))
  have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (hw a)
  simpa only [mul_pow, mul_left_comm (w a)] using hSq

private theorem isFiniteMeasure_torusIsolatedShellPartnerMeasure
    (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2))
    (i : ι) (j : {k : ι // k ≠ i}) :
    IsFiniteMeasure (torusIsolatedShellPartnerMeasure L hK hD C hC w f i j) := by
  let ψ := torusIsolatedShellPartnerWaves L hK hD C hC f i j
  have hψ : Summable (fun a ↦ w a * ‖ψ a‖ ^ 2) :=
    summable_torusIsolatedShellPairNorm L hK hD C hC w f MeasurableSet.univ hw hs i j
  constructor
  change ((spectralSpatialMeasure w ψ).map (fun Y ↦ Y j)) univ < ∞
  rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, preimage_univ,
    spectralSpatialMeasure_apply w ψ hw hψ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem torusIsolatedShellPartnerMeasure_real_apply {Q : Set (Torus L)} (hQ : MeasurableSet Q)
    (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2))
    (i : ι) (j : {k : ι // k ≠ i}) :
    (torusIsolatedShellPartnerMeasure L hK hD C hC w f i j).real Q =
      ∑' a, w a * ‖isolatedShellPairOperator volume K Q D hK hQ hD C hC i j (f a)‖ ^ 2 := by
  let ψ := torusIsolatedShellPartnerWaves L hK hD C hC f i j
  have hψ : Summable (fun a ↦ w a * ‖ψ a‖ ^ 2) :=
    summable_torusIsolatedShellPairNorm L hK hD C hC w f MeasurableSet.univ hw hs i j
  rw [measureReal_def, torusIsolatedShellPartnerMeasure, Measure.map_apply (measurable_pi_apply j) hQ,
    spectralSpatialMeasure_apply w ψ hw hψ (hQ.preimage (measurable_pi_apply j))]
  rw [ENNReal.toReal_ofReal (tsum_nonneg (fun a ↦
    mul_nonneg (hw a) (integral_nonneg (fun _ ↦ sq_nonneg _))))]
  apply tsum_congr
  intro a
  rw [isolatedShellPairOperator_norm_sq_eq_setIntegral volume hK hQ hD C hC i j]
  rfl

theorem torusIsolatedShellExpectation_eq_partnerMeasures {Q : Set (Torus L)}
    (hQ : MeasurableSet Q) (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2)) :
    torusIsolatedShellExpectation L hK hD C hC w f hQ =
      ∑ i : ι, ∑ j : {k : ι // k ≠ i}, (torusIsolatedShellPartnerMeasure L hK hD C hC w f i j).real Q := by
  rw [torusIsolatedShellExpectation]
  simp_rw [isolatedShellSectorOperator_quadratic, Finset.mul_sum,
    torusIsolatedShellPartnerMeasure_real_apply L hK hD C hC w f hQ hw hs]
  have hSum (i : ι) (j : {k : ι // k ≠ i}) :=
    summable_torusIsolatedShellPairNorm L hK hD C hC w f hQ hw hs i j
  rw [Summable.tsum_finsetSum (fun i _ ↦ summable_sum (fun j _ ↦ hSum i j))]
  exact Finset.sum_congr rfl (fun i _ ↦ Summable.tsum_finsetSum (fun j _ ↦ hSum i j))

/-- The total intensity of isolated partners, with both labels counted in order. -/
def torusIsolatedShellPartnerIntensity : Measure (Torus L) :=
  ∑ i : ι, ∑ j : {k : ι // k ≠ i}, torusIsolatedShellPartnerMeasure L hK hD C hC w f i j

private theorem isFiniteMeasure_torusIsolatedShellPartnerIntensity
    (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2)) :
    IsFiniteMeasure (torusIsolatedShellPartnerIntensity L hK hD C hC w f) := by
  unfold torusIsolatedShellPartnerIntensity
  let _ (i : ι) (j : {k : ι // k ≠ i}) :=
    isFiniteMeasure_torusIsolatedShellPartnerMeasure L hK hD C hC w f hw hs i j
  infer_instance

theorem torusIsolatedShellPartnerIntensity_real_apply {Q : Set (Torus L)}
    (hQ : MeasurableSet Q) (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2)) :
    (torusIsolatedShellPartnerIntensity L hK hD C hC w f).real Q =
      torusIsolatedShellExpectation L hK hD C hC w f hQ := by
  let _ (i : ι) (j : {k : ι // k ≠ i}) :=
    isFiniteMeasure_torusIsolatedShellPartnerMeasure L hK hD C hC w f hw hs i j
  rw [torusIsolatedShellExpectation_eq_partnerMeasures L hK hD C hC w f hQ hw hs,
    torusIsolatedShellPartnerIntensity, measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  exact Finset.sum_congr rfl (fun i _ ↦ by
    rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl)

/-- Stationarity of the total partner intensity is sufficient for localization. -/
theorem torusIsolatedShellExpectation_eq_volume_mul_of_intensity {Q : Set (Torus L)}
    (hQ : MeasurableSet Q) (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2))
    (hStationary : (torusIsolatedShellPartnerIntensity L hK hD C hC w f).IsAddLeftInvariant) :
    torusIsolatedShellExpectation L hK hD C hC w f hQ =
      ((volume : Measure (Torus L)).real Q / L.val ^ 3) *
        torusIsolatedShellExpectation L hK hD C hC w f MeasurableSet.univ := by
  let ν := torusIsolatedShellPartnerIntensity L hK hD C hC w f
  let η : Measure (Torus L) := volume
  let : IsFiniteMeasure ν := isFiniteMeasure_torusIsolatedShellPartnerIntensity L hK hD C hC w f hw hs
  let : ν.IsAddLeftInvariant := hStationary
  let : η.IsAddHaarMeasure := localState_torusVolume_isAddHaarMeasure L
  have hη : 0 < η.real univ := by
    rw [show η.real univ = L.val ^ 3 from localState_torusVolumeReal L]
    exact pow_pos L.property _
  rw [← torusIsolatedShellPartnerIntensity_real_apply L hK hD C hC w f hQ hw hs,
    ← torusIsolatedShellPartnerIntensity_real_apply L hK hD C hC w f MeasurableSet.univ hw hs]
  simpa only [η, localState_torusVolumeReal] using stationary_measure_real_apply ν η hη Q

/-- A translation-invariant partner law localizes the shell expectation by the
ratio of the center-window volume to the torus volume. -/
theorem torusIsolatedShellExpectation_eq_volume_mul {Q : Set (Torus L)}
    (hQ : MeasurableSet Q) (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2))
    (hStationary : ∀ (i : ι) (j : {k : ι // k ≠ i}),
      (torusIsolatedShellPartnerMeasure L hK hD C hC w f i j).IsAddLeftInvariant) :
    torusIsolatedShellExpectation L hK hD C hC w f hQ =
      ((volume : Measure (Torus L)).real Q / L.val ^ 3) *
        torusIsolatedShellExpectation L hK hD C hC w f MeasurableSet.univ := by
  let η : Measure (Torus L) := volume
  let : η.IsAddHaarMeasure := localState_torusVolume_isAddHaarMeasure L
  have hη : 0 < η.real univ := by
    rw [show η.real univ = L.val ^ 3 from localState_torusVolumeReal L]
    exact pow_pos L.property _
  rw [torusIsolatedShellExpectation_eq_partnerMeasures L hK hD C hC w f hQ hw hs,
    torusIsolatedShellExpectation_eq_partnerMeasures L hK hD C hC w f MeasurableSet.univ hw hs,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let ν := torusIsolatedShellPartnerMeasure L hK hD C hC w f i j
  let : IsFiniteMeasure ν := isFiniteMeasure_torusIsolatedShellPartnerMeasure L hK hD C hC w f hw hs i j
  let : ν.IsAddLeftInvariant := hStationary i j
  simpa only [η, localState_torusVolumeReal] using stationary_measure_real_apply ν η hη Q

/-- The image of the Cartesian half-open unit cube in the fundamental chart. -/
def torusShellUnitCube : Set (Torus L) :=
  localTorusPositionLift L ⁻¹' localHalfOpenCube 0 1

theorem measurableSet_torusShellUnitCube : MeasurableSet (torusShellUnitCube L) :=
  (measurePreserving_localTorusPositionLift L).measurable (measurableSet_localHalfOpenCube 0 1)

theorem volumeReal_torusShellUnitCube (hL : 1 ≤ L.val) :
    (volume : Measure (Torus L)).real (torusShellUnitCube L) = 1 := by
  have hSub : localHalfOpenCube 0 1 ⊆ localHalfOpenCube 0 L.val := by
    intro x hx j hj
    exact ⟨(hx j hj).1, (hx j hj).2.trans_le (add_le_add_right hL _)⟩
  have h := (measurePreserving_localTorusPositionLift L).restrict_preimage
    (measurableSet_localHalfOpenCube 0 1)
  rw [Measure.restrict_restrict_of_subset hSub] at h
  have he := congrArg (fun μ : Measure (Fin 3 → ℝ) ↦ μ univ) h.map_eq
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    restrict_localHalfOpenCube_eq, Measure.restrict_apply_univ, volume_localClosedCube 0 zero_le_one] at he
  rw [measureReal_def, torusShellUnitCube, he]
  simp

/-- In a stationary mixture the unit-cube expectation is the global
expectation per unit volume. -/
theorem torusIsolatedShellExpectation_unitCube_eq {hL : 1 ≤ L.val}
    (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2))
    (hStationary : ∀ (i : ι) (j : {k : ι // k ≠ i}),
      (torusIsolatedShellPartnerMeasure L hK hD C hC w f i j).IsAddLeftInvariant) :
    torusIsolatedShellExpectation L hK hD C hC w f (measurableSet_torusShellUnitCube L) =
      torusIsolatedShellExpectation L hK hD C hC w f MeasurableSet.univ / L.val ^ 3 := by
  rw [torusIsolatedShellExpectation_eq_volume_mul L hK hD C hC w f _ hw hs hStationary,
    volumeReal_torusShellUnitCube L hL, one_div, div_eq_mul_inv, mul_comm]

theorem torusIsolatedShellExpectation_unitCube_eq_of_intensity {hL : 1 ≤ L.val}
    (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2))
    (hStationary : (torusIsolatedShellPartnerIntensity L hK hD C hC w f).IsAddLeftInvariant) :
    torusIsolatedShellExpectation L hK hD C hC w f (measurableSet_torusShellUnitCube L) =
      torusIsolatedShellExpectation L hK hD C hC w f MeasurableSet.univ / L.val ^ 3 := by
  rw [torusIsolatedShellExpectation_eq_volume_mul_of_intensity L hK hD C hC w f _ hw hs hStationary,
    volumeReal_torusShellUnitCube L hL, one_div, div_eq_mul_inv, mul_comm]

/-- The periodic image of the Euclidean cube with coordinate bounds
`-2 * l` and `1 + 2 * l`. -/
def torusShellEnlargedUnitCube (l : ℝ) : Set (Torus L) :=
  localTorusPositionProject L '' localClosedCube (fun _ ↦ -2 * l) (1 + 4 * l)

theorem measurableSet_torusShellEnlargedUnitCube (l : ℝ) :
    MeasurableSet (torusShellEnlargedUnitCube L l) :=
  ((isCompact_localClosedCube _ _).image (continuous_localTorusPositionProject L)).isClosed.measurableSet

theorem mem_torusShellEnlargedUnitCube_of_distance_le {l : ℝ} {y z : Torus L}
    (hy : y ∈ torusShellUnitCube L) (hz : torusDistance L y z ≤ 2 * l) :
    z ∈ torusShellEnlargedUnitCube L l := by
  let p := torusLocalPosition L y z
  refine ⟨fun d ↦ localTorusPositionLift L y d + p d, ?_, ?_⟩
  · intro d hd
    have hy' : localTorusPositionLift L y d ∈ Ico 0 1 := by
      simpa only [Pi.zero_apply, zero_add] using hy d hd
    have hp : |p d| ≤ 2 * l := (abs_position_apply_le_norm p d).trans
      ((norm_torusLocalPosition L y z).trans_le hz)
    have hpd := abs_le.mp hp
    change localTorusPositionLift L y d + p d ∈ Icc (-2 * l) (-2 * l + (1 + 4 * l))
    exact ⟨by linarith [hy'.1, hpd.1], by linarith [hy'.2, hpd.2]⟩
  · funext d
    have hp := congrFun (torusProjectLocalPosition_torusLocalPosition L y z) d
    change ((localTorusPositionLift L y d + p d : ℝ) : AddCircle L.val) = z d
    rw [AddCircle.coe_add, show (↑(localTorusPositionLift L y d) : AddCircle L.val) = y d from
      congrFun (localTorusPositionProject_lift L y) d, add_comm]
    exact hp

theorem torusScatteringShellKernel_zero_outside_unitCube_enlargement
    {h : Position → ℝ≥0} {l : ℝ} (hl : 0 ≤ l) (hSupp : ∀ x, l < ‖x‖ → h x = 0)
    {y : Torus L} (hy : y ∈ torusShellUnitCube L) {x : Torus L}
    (hx : x ∉ torusShellEnlargedUnitCube L l) : torusScatteringShellKernel L h (x, y) = 0 := by
  have hDist : 2 * l < torusDistance L y x := lt_of_not_ge
    (fun hNear ↦ hx (mem_torusShellEnlargedUnitCube_of_distance_le L hy hNear))
  have hzero := hSupp (torusLocalPosition L y x) (by rw [norm_torusLocalPosition]; linarith)
  simp [torusScatteringShellKernel, hzero]

/-- The unit-cube shell operator tests only the partners in the enlarged cube
and integrates the distinguished coordinate only over that cube. -/
theorem torusIsolatedShellPairOperator_ae_enlargedUnitCube {h : Position → ℝ≥0} {l : ℝ}
    (hl : 0 ≤ l) (hSupp : ∀ x, l < ‖x‖ → h x = 0) (hh : Measurable h)
    {B : ℝ≥0} (hB : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2)
    (i : ι) (j : {k : ι // k ≠ i})
    (g : Lp ℂ 2 (shellConfigurationMeasure (volume : Measure (Torus L)) ι)) :
    isolatedShellPairOperator volume (torusScatteringShellKernel L h) (torusShellUnitCube L)
      (torusScatteringExclusion L l) (measurable_torusScatteringShellKernel L hh)
      (measurableSet_torusShellUnitCube L) (measurableSet_torusScatteringExclusion L l)
      B (torusScatteringShellKernel_bound L hh hB) i j g
      =ᵐ[shellConfigurationMeasure (volume : Measure (Torus L)) {k : ι // k ≠ i}]
        fun Y ↦ if Y j ∈ torusShellUnitCube L ∧ ∀ k : {k // k ≠ j},
            Y k ∈ torusShellEnlargedUnitCube L l → 2 * l < torusDistance L (Y j) (Y k) then
          ∫ x in torusShellEnlargedUnitCube L l,
            conj (torusScatteringShellKernel L h (x, Y j)) * g ((splitShellConfiguration i).symm (x, Y))
          else 0 := by
  filter_upwards [isolatedShellPairOperator_ae volume (torusScatteringShellKernel L h)
    (torusShellUnitCube L) (torusScatteringExclusion L l) (measurable_torusScatteringShellKernel L hh)
    (measurableSet_torusShellUnitCube L) (measurableSet_torusScatteringExclusion L l)
    B (torusScatteringShellKernel_bound L hh hB) j g] with Y hY
  rw [hY, shellFibreAmplitude_isolatedShellRow_eq_setIntegral (measurableSet_torusShellEnlargedUnitCube L l)
    (fun _ hy _ hx ↦ torusScatteringShellKernel_zero_outside_unitCube_enlargement L hl hSupp hy hx)]
  have hIso := isolatedShellConfigurations_iff_local (D := torusScatteringExclusion L l)
    (fun y hy z hz ↦ mem_torusShellEnlargedUnitCube_of_distance_le L hy hz) j Y
  by_cases hGood : Y ∈ isolatedShellConfigurations (torusShellUnitCube L) (torusScatteringExclusion L l) j
  · have hLocal := hIso.mp hGood
    simp only [torusScatteringExclusion, mem_ofPred_eq, not_le] at hLocal
    rw [ite_eq_left hLocal]
    simp only [isolatedShellRow, ite_eq_left hGood]
  · have hLocal := mt hIso.mpr hGood
    simp only [torusScatteringExclusion, mem_ofPred_eq, not_le] at hLocal
    rw [ite_eq_right hLocal]
    simp only [isolatedShellRow, ite_eq_right hGood, map_zero, zero_mul, integral_zero]

end Localization

theorem torusScatteringShellKernel_translate (L : SideLength) (h : Position → ℝ≥0)
    (x y z : Torus L) :
    torusScatteringShellKernel L h (x + z, y + z) = torusScatteringShellKernel L h (x, y) := by
  simp [torusScatteringShellKernel, torusLocalPosition]

theorem torusScatteringExclusion_translate (L : SideLength) (l : ℝ) (x y z : Torus L) :
    (x + z, y + z) ∈ torusScatteringExclusion L l ↔ (x, y) ∈ torusScatteringExclusion L l := by
  simp only [torusScatteringExclusion, mem_ofPred_eq, torusDistance, Pi.add_apply, dist_add_right]

private theorem isolatedShellRow_torus_translate {ι : Type*} (L : SideLength) (h : Position → ℝ≥0)
    (l : ℝ) (Q : Set (Torus L)) (z : Torus L) (j : ι) (x : Torus L) (Y : ι → Torus L) :
    isolatedShellRow (torusScatteringShellKernel L h) ((· + z) ⁻¹' Q)
        (torusScatteringExclusion L l) j (x, Y) =
      isolatedShellRow (torusScatteringShellKernel L h) Q (torusScatteringExclusion L l) j
        (x + z, fun k ↦ Y k + z) := by
  have hIso : Y ∈ isolatedShellConfigurations ((· + z) ⁻¹' Q) (torusScatteringExclusion L l) j ↔
      (fun k ↦ Y k + z) ∈ isolatedShellConfigurations Q (torusScatteringExclusion L l) j := by
    simp only [isolatedShellConfigurations, mem_ofPred_eq, mem_preimage,
      torusScatteringExclusion_translate]
  unfold isolatedShellRow
  by_cases hY : Y ∈ isolatedShellConfigurations ((· + z) ⁻¹' Q) (torusScatteringExclusion L l) j
  · rw [ite_eq_left hY, ite_eq_left (hIso.mp hY), torusScatteringShellKernel_translate]
  · rw [ite_eq_right hY, ite_eq_right (mt hIso.mpr hY)]

private theorem mergeShellConfiguration_translate {b : Box} (z : Torus b.side)
    (i : Fin b.particles) (x : Torus b.side) (Y : {k : Fin b.particles // k ≠ i} → Torus b.side) :
    localStateConfigurationShift b z ((splitShellConfiguration i).symm (x, Y)) =
      (splitShellConfiguration i).symm (x + z, fun k ↦ Y k + z) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp only [localStateConfigurationShift, mergeShellConfiguration_root]
  · change (splitShellConfiguration i).symm (x, Y) (⟨k, hk⟩ : {k // k ≠ i}) + z =
      (splitShellConfiguration i).symm (x + z, fun k ↦ Y k + z) (⟨k, hk⟩ : {k // k ≠ i})
    rw [mergeShellConfiguration_bath i x Y ⟨k, hk⟩,
      mergeShellConfiguration_bath i (x + z) (fun k ↦ Y k + z) ⟨k, hk⟩]

open scoped Classical in
private abbrev torusShellBathMeasure {β : Type*} [Fintype β] (L : SideLength) (i : β) :
    Measure ({k : β // k ≠ i} → Torus L) :=
  shellConfigurationMeasure volume {k : β // k ≠ i}

private theorem measurePreserving_torusShellShift (L : SideLength) {β : Type*} [Fintype β] (z : Torus L) :
    MeasurePreserving (fun (Y : β → Torus L) k ↦ Y k + z)
      (shellConfigurationMeasure volume β) (shellConfigurationMeasure volume β) := by
  let _ := localState_torusVolume_isAddHaarMeasure L
  exact measurePreserving_pi _ _ (fun _ ↦ measurePreserving_add_right volume z)

private theorem measurePreserving_torusShellBathShift {b : Box} (i : Fin b.particles) (z : Torus b.side) :
    MeasurePreserving (fun (Y : {k : Fin b.particles // k ≠ i} → Torus b.side) k ↦ Y k + z)
      (torusShellBathMeasure b.side i) (torusShellBathMeasure b.side i) := by
  let F : Fintype {k : Fin b.particles // k ≠ i} :=
    @Subtype.fintype _ _ (fun k ↦ @instDecidableNot (k = i) (Classical.propDecidable _)) _
  exact @measurePreserving_torusShellShift b.side {k : Fin b.particles // k ≠ i} F z

section Translation

variable {b : Box} {h : Position → ℝ≥0} (hh : Measurable h) (l : ℝ)
  {B : ℝ≥0} (hB : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2)
  {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
  (i : Fin b.particles) (j : {k : Fin b.particles // k ≠ i}) (z : Torus b.side)

local notation "S" => torusScatteringShellKernel b.side h
local notation "D" => torusScatteringExclusion b.side l
local notation "T" => fun (A : Set (Torus b.side)) (hA : MeasurableSet A) ↦
  isolatedShellPairOperator volume S A D (measurable_torusScatteringShellKernel b.side hh)
    hA (measurableSet_torusScatteringExclusion b.side l) B
    (torusScatteringShellKernel_bound b.side hh hB) i j

/-- Translating a wave translates its bath amplitude and pulls back the center window. -/
theorem isolatedShellPairOperator_torus_translate_ae (g : ConfigurationL2 b) :
    T ((· + z) ⁻¹' Q) (hQ.preimage (measurable_id.add_const z)) (cuttingTranslationL2 b z g)
      =ᵐ[torusShellBathMeasure b.side i]
        fun Y ↦ T Q hQ g (fun k ↦ Y k + z) := by
  let e := splitShellConfiguration (X := Torus b.side) i
  let R := isolatedShellRow S Q D j
  let Rz := isolatedShellRow S ((· + z) ⁻¹' Q) D j
  let Bath := fun (Y : {k : Fin b.particles // k ≠ i} → Torus b.side) k ↦ Y k + z
  have hSplit := ((measurePreserving_splitShellConfiguration (volume : Measure (Torus b.side)) i).symm
    e).quasiMeasurePreserving
  have hWave := ae_shellFibre (hSplit.ae (cuttingTranslationL2_ae b z g))
  have hLeft := isolatedShellPairOperator_ae volume S ((· + z) ⁻¹' Q) D
    (measurable_torusScatteringShellKernel b.side hh) (hQ.preimage (measurable_id.add_const z))
    (measurableSet_torusScatteringExclusion b.side l) B
    (torusScatteringShellKernel_bound b.side hh hB) j (cuttingTranslationL2 b z g)
  have hRight := isolatedShellPairOperator_ae volume S Q D
    (measurable_torusScatteringShellKernel b.side hh) hQ
    (measurableSet_torusScatteringExclusion b.side l) B (torusScatteringShellKernel_bound b.side hh hB) j g
  filter_upwards [hLeft, (measurePreserving_torusShellBathShift i z).quasiMeasurePreserving.ae hRight,
    hWave] with Y hY hY' hF
  rw [hY, hY']
  change (∫ x, conj (Rz (x, Y)) * cuttingTranslationL2 b z g (e.symm (x, Y))) =
    ∫ x, conj (R (x, Bath Y)) * g (e.symm (x, Bath Y))
  let _ := localState_torusVolume_isAddHaarMeasure b.side
  rw [← integral_add_right_eq_self (fun x ↦ conj (R (x, Bath Y)) * g (e.symm (x, Bath Y))) z]
  apply integral_congr_ae
  filter_upwards [hF] with x hx
  change cuttingTranslationL2 b z g (e.symm (x, Y)) =
    g (localStateConfigurationShift b z (e.symm (x, Y))) at hx
  rw [hx, mergeShellConfiguration_translate z i x Y]
  rw [show Rz (x, Y) = R (x + z, Bath Y) from
    isolatedShellRow_torus_translate b.side h l Q z j x Y]

theorem isolatedShellPairOperator_torus_translate_norm_sq (g : ConfigurationL2 b) :
    ‖T ((· + z) ⁻¹' Q) (hQ.preimage (measurable_id.add_const z)) (cuttingTranslationL2 b z g)‖ ^ 2 =
      ‖T Q hQ g‖ ^ 2 := by
  rw [← integral_lp_norm_sq, ← integral_lp_norm_sq]
  calc
    _ = ∫ Y, ‖T Q hQ g (fun k ↦ Y k + z)‖ ^ 2 ∂torusShellBathMeasure b.side i :=
      integral_congr_ae ((isolatedShellPairOperator_torus_translate_ae hh l hB hQ i j z g).mono
        (fun _ he ↦ congrArg (fun v : ℂ ↦ ‖v‖ ^ (2 : ℕ)) he))
    _ = _ := by
      exact (measurePreserving_torusShellBathShift i z).integral_comp
        (MeasurableEquiv.addRight (fun _ : {k : Fin b.particles // k ≠ i} ↦ z)).measurableEmbedding
        (fun Y ↦ ‖T Q hQ g Y‖ ^ 2)

end Translation

open private weighted_norm_image_eq_of_covariance from BoseEinstein.LocalStateTranslationCovariance

section Stationarity

variable {I : Type*} {b : Box} {h : Position → ℝ≥0} (hh : Measurable h) (l : ℝ)
  {B : ℝ≥0} (hB : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2)
  (w : I → ℝ) (f : I → ConfigurationL2 b)

local notation "S" => measurable_torusScatteringShellKernel b.side hh
local notation "D" => measurableSet_torusScatteringExclusion b.side l
local notation "C" => torusScatteringShellKernel_bound b.side hh hB

/-- Rank-one translation covariance of the wave mixture makes every ordered partner law stationary. -/
theorem torusIsolatedShellPartnerMeasure_isAddLeftInvariant_of_waveCovariance
    (hw : ∀ a, 0 ≤ w a) (hs : Summable (fun a ↦ w a * ‖f a‖ ^ 2))
    (hCov : ∀ (z : Torus b.side) (g : ConfigurationL2 b),
      (∑' a, w a * ‖⟪g, cuttingTranslationL2 b z (f a)⟫_ℂ‖ ^ 2) =
        ∑' a, w a * ‖⟪g, f a⟫_ℂ‖ ^ 2)
    (i : Fin b.particles) (j : {k : Fin b.particles // k ≠ i}) :
    (torusIsolatedShellPartnerMeasure b.side S D B C w f i j).IsAddLeftInvariant := by
  let ν := torusIsolatedShellPartnerMeasure b.side S D B C w f i j
  let : IsFiniteMeasure ν := isFiniteMeasure_torusIsolatedShellPartnerMeasure b.side S D B C w f hw hs i j
  constructor
  intro z
  ext Q hQ
  have hAdd : Measurable (fun x : Torus b.side ↦ z + x) := measurable_id.const_add z
  rw [Measure.map_apply hAdd hQ,
    show (z + ·) ⁻¹' Q = (· + z) ⁻¹' Q from congrArg (fun g ↦ g ⁻¹' Q) (funext (add_comm z))]
  apply (measureReal_eq_measureReal_iff (μ := ν) (ν := ν)).mp
  let Qz := (· + z) ⁻¹' Q
  have hQz : MeasurableSet Qz := hQ.preimage (measurable_id.add_const z)
  change ν.real Qz = ν.real Q
  rw [torusIsolatedShellPartnerMeasure_real_apply b.side S D B C w f hQz hw hs i j,
    torusIsolatedShellPartnerMeasure_real_apply b.side S D B C w f hQ hw hs i j]
  let A := isolatedShellPairOperator volume (torusScatteringShellKernel b.side h) Qz
    (torusScatteringExclusion b.side l) S hQz D B C i j
  obtain ⟨_, E, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (torusShellBathMeasure b.side i))
  have hSz : Summable (fun a ↦ w a * ‖cuttingTranslationL2 b z (f a)‖ ^ 2) := by
    simpa only [LinearIsometry.norm_map] using hs
  refine (weighted_norm_image_eq_of_covariance E A w f _ hw hs hSz (hCov z)).symm.trans ?_
  exact tsum_congr (fun a ↦ congrArg (w a * ·)
    (isolatedShellPairOperator_torus_translate_norm_sq hh l hB hQ i j z (f a)))

theorem SectorSpectralTrial.torusIsolatedShellExpectation_unitCube_eq_of_waveCovariance
    {v : Interaction} (s : SectorSpectralTrial b v) (hCov : s.translationInvariantWaveCovariance)
    (hL : 1 ≤ b.side.val) :
    torusIsolatedShellExpectation b.side S D B C s.weight
        (fun a ↦ (formEmbedding b v (s.state a)).val) (measurableSet_torusShellUnitCube b.side) =
      torusIsolatedShellExpectation b.side S D B C s.weight
        (fun a ↦ (formEmbedding b v (s.state a)).val) MeasurableSet.univ / b.side.val ^ 3 := by
  have hNorm (a : s.Index) : ‖(formEmbedding b v (s.state a)).val‖ = 1 :=
    s.orthonormal_state.norm_eq_one a
  have hs : Summable (fun a ↦ s.weight a * ‖(formEmbedding b v (s.state a)).val‖ ^ 2) := by
    simpa only [hNorm, one_pow, mul_one] using s.weight_sum.summable
  exact torusIsolatedShellExpectation_unitCube_eq b.side S D B C s.weight _ (hL := hL) s.weight_nonneg hs
    (torusIsolatedShellPartnerMeasure_isAddLeftInvariant_of_waveCovariance
      hh l hB s.weight _ s.weight_nonneg hs hCov)

end Stationarity

end
end BoseEinstein
