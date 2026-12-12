import BoseEinstein.HalfPeriodReference
import BoseEinstein.HalfPeriodKernelContraction
import BoseEinstein.PartitionLowerEntropy
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Diagonal comparison under the endpoint marginal

The shorter-time diagonal divided by the original diagonal has mean at
most the ratio of physical partition functions. In the logarithmic
comparison, stationarity of the two endpoints cancels their original
log diagonal terms.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem doubleTemperature_halfPeriod (T : Temperature) :
    (doubleTemperature T).val⁻¹ / 2 = (T.val⁻¹ / 2) / 2 := by
  change (2 * T.val)⁻¹ / 2 = _
  rw [mul_inv]
  ring

private theorem canonicalHalfPositionDensity_lt_top (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (X : Configuration b) :
    canonicalHalfPositionDensity b v T X < ∞ :=
  (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne') ENNReal.ofReal_ne_top).lt_top

private theorem canonicalHalfPositionDensity_toReal (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (X : Configuration b) :
    (canonicalHalfPositionDensity b v T X).toReal =
      heatDiagonalDensity b v (T.val⁻¹ / 2) X / interactionPartitionFunction b v T := by
  rw [canonicalHalfPositionDensity, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZ.le, ENNReal.toReal_ofReal (heatDiagonalDensity_nonneg b v _ _)]
  exact mul_comm _ _

private theorem heatDiagonalDensity_bounded (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ X : Configuration b, heatDiagonalDensity b v t X ≤ C := by
  obtain ⟨C, _, hC⟩ := symmetrizedHeatKernel_bounded b v ht
  refine ⟨C^2 * (volume : Measure (Configuration b)).real univ, fun X ↦ ?_⟩
  rw [← Real.norm_of_nonneg (heatDiagonalDensity_nonneg b v t X), heatDiagonalDensity_eq_integral_sq]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun Y ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (symmetrizedHeatKernel_nonneg b v t (X, Y)) (hC (X, Y)) 2)

theorem integrable_log_heatDiagonalDensity_canonicalHalfPosition (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    Integrable (fun X ↦ Real.log (heatDiagonalDensity b v (T.val⁻¹ / 2) X))
      (canonicalHalfPositionMeasure b v T) := by
  let t := T.val⁻¹ / 2
  let Z := interactionPartitionFunction b v T
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  let D := heatDiagonalDensity b v t
  obtain ⟨C, hC⟩ := heatDiagonalDensity_bounded b v ht
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hD : Measurable D := measurable_heatDiagonalDensity b v t
  have hI : Integrable (fun X ↦ D X * Real.log (D X)) := by
    refine (integrable_const M).mono' (hD.mul hD.log).aestronglyMeasurable (Eventually.of_forall fun X ↦ ?_)
    exact hM (D X) ⟨heatDiagonalDensity_nonneg b v t X, hC X⟩
  unfold canonicalHalfPositionMeasure
  rw [integrable_withDensity_iff_integrable_smul' (measurable_canonicalHalfPositionDensity b v T)
    (Eventually.of_forall (canonicalHalfPositionDensity_lt_top b v T hZ))]
  apply (hI.div_const Z).congr
  refine Eventually.of_forall (fun X ↦ ?_)
  simp only [canonicalHalfPositionDensity_toReal b v T hZ, smul_eq_mul]
  dsimp only [D, t, Z]
  ring

/-- The half-period trace ratio evaluated on the diagonal, with a
positive extension off the support of the initial law. -/
def halfPeriodDiagonalRatio (b : Box) (v : Interaction) (T : Temperature) (X : Configuration b) : ℝ :=
  max 1 (heatDiagonalDensity b v ((T.val⁻¹ / 2) / 2) X / heatDiagonalDensity b v (T.val⁻¹ / 2) X)

theorem measurable_halfPeriodDiagonalRatio (b : Box) (v : Interaction) (T : Temperature) :
    Measurable (halfPeriodDiagonalRatio b v T) :=
  measurable_const.max ((measurable_heatDiagonalDensity b v _).div (measurable_heatDiagonalDensity b v _))

theorem one_le_halfPeriodDiagonalRatio (b : Box) (v : Interaction) (T : Temperature)
    (X : Configuration b) : 1 ≤ halfPeriodDiagonalRatio b v T X := le_max_left _ _

set_option maxHeartbeats 500000 in
theorem halfPeriodDiagonalRatio_integrable_and_integral_le (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    Integrable (halfPeriodDiagonalRatio b v T) (canonicalHalfPositionMeasure b v T) ∧
      (∫ X, halfPeriodDiagonalRatio b v T X ∂canonicalHalfPositionMeasure b v T) ≤
        interactionPartitionFunction b v (doubleTemperature T) / interactionPartitionFunction b v T := by
  let t := T.val⁻¹ / 2
  let h := t/2
  let Z := interactionPartitionFunction b v T
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have hh : 0 < h := half_pos ht
  have htime : h + h = t := by dsimp only [h]; ring
  have hM := heatDiagonalDensity_add_le_ae b v hh hh
  rw [htime] at hM
  let D := heatDiagonalDensity b v t
  let E := heatDiagonalDensity b v h
  let R := halfPeriodDiagonalRatio b v T
  let g (X : Configuration b) := (canonicalHalfPositionDensity b v T X).toReal • R X
  let f (X : Configuration b) := E X / Z
  have hg : Measurable g := (measurable_canonicalHalfPositionDensity b v T).ennreal_toReal.smul
    (measurable_halfPeriodDiagonalRatio b v T)
  have hf : Integrable f := (integrable_heatDiagonalDensity b v hh).div_const Z
  have hg₀ (X : Configuration b) : 0 ≤ g X :=
    mul_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_halfPeriodDiagonalRatio b v T X))
  have hgf : ∀ᵐ X ∂volume, g X ≤ f X := by
    filter_upwards [hM] with X hEX
    change D X ≤ E X at hEX
    change (canonicalHalfPositionDensity b v T X).toReal * R X ≤ E X / Z
    rw [canonicalHalfPositionDensity_toReal b v T hZ]
    change D X / Z * R X ≤ E X / Z
    rcases (heatDiagonalDensity_nonneg b v t X).eq_or_lt with h₀ | hD
    · change 0 = D X at h₀
      rw [← h₀, zero_div, zero_mul]
      exact div_nonneg (heatDiagonalDensity_nonneg b v h X) hZ.le
    · change 0 < D X at hD
      have h₁ : 1 ≤ E X / D X := (le_div_iff₀ hD).mpr (by rw [one_mul]; exact hEX)
      change D X / Z * max 1 (E X / D X) ≤ E X / Z
      rw [max_eq_right h₁]
      have he : D X / Z * (E X / D X) = E X / Z := by
        field_simp [hD.ne', show Z ≠ 0 from hZ.ne']
      exact he.le
  have hIg : Integrable g := hf.mono' hg.aestronglyMeasurable
    (hgf.mono fun X hX ↦ by rw [Real.norm_of_nonneg (hg₀ X)]; exact hX)
  have hne : ∀ᵐ X ∂(volume : Measure (Configuration b)), canonicalHalfPositionDensity b v T X < ∞ :=
    Eventually.of_forall (canonicalHalfPositionDensity_lt_top b v T hZ)
  constructor
  · exact (integrable_withDensity_iff_integrable_smul'
      (measurable_canonicalHalfPositionDensity b v T) hne).mpr hIg
  · unfold canonicalHalfPositionMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_canonicalHalfPositionDensity b v T) hne]
    calc
      (∫ X, g X) ≤ ∫ X, f X := integral_mono_ae hIg hf hgf
      _ = _ := by
        change (∫ X, E X / Z) = interactionPartitionFunction b v (doubleTemperature T) / Z
        rw [integral_div, interactionPartitionFunction_eq_symmetrizedCycleTrace b v (doubleTemperature T),
          doubleTemperature_halfPeriod]
        exact congrArg (· / Z) (integral_heatDiagonalDensity b v hh)

theorem integrable_log_halfPeriodDiagonalRatio (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    Integrable (Real.log ∘ halfPeriodDiagonalRatio b v T) (canonicalHalfPositionMeasure b v T) := by
  let R := halfPeriodDiagonalRatio b v T
  have hR := (halfPeriodDiagonalRatio_integrable_and_integral_le b v T hZ).1
  have hm := (measurable_halfPeriodDiagonalRatio b v T).log
  refine hR.mono' hm.aestronglyMeasurable (Eventually.of_forall fun X ↦ ?_)
  have hx := one_le_halfPeriodDiagonalRatio b v T X
  change ‖Real.log (R X)‖ ≤ R X
  rw [Real.norm_of_nonneg (Real.log_nonneg hx)]
  exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)).trans (by linarith)

theorem integral_log_halfPeriodDiagonalRatio_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    (∫ X, Real.log (halfPeriodDiagonalRatio b v T X) ∂canonicalHalfPositionMeasure b v T) ≤
      Real.log (interactionPartitionFunction b v (doubleTemperature T) / interactionPartitionFunction b v T) := by
  let π := canonicalHalfPositionMeasure b v T
  let _ := isProbabilityMeasure_canonicalHalfPositionMeasure b v T hZ
  let R := halfPeriodDiagonalRatio b v T
  obtain ⟨hI, hMean⟩ := halfPeriodDiagonalRatio_integrable_and_integral_le b v T hZ
  have hIR := integrable_log_halfPeriodDiagonalRatio b v T hZ
  have hC : ConcaveOn ℝ (Ici 1) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset (fun X hx ↦ show 0 < X from zero_lt_one.trans_le hx) (convex_Ici _)
  have hCont : ContinuousOn Real.log (Ici 1) :=
    Real.continuousOn_log.mono (fun _ hx ↦ by simpa using (zero_lt_one.trans_le hx).ne')
  have hG : ∀ᵐ X ∂π, R X ∈ Ici 1 := Eventually.of_forall (one_le_halfPeriodDiagonalRatio b v T)
  have hPos : 0 < ∫ X, R X ∂π := by
    refine zero_lt_one.trans_le ?_
    have hi := integral_mono_ae (μ := π) (integrable_const (1 : ℝ)) hI
      (Eventually.of_forall (one_le_halfPeriodDiagonalRatio b v T))
    simpa only [integral_const, probReal_univ, one_smul] using hi
  exact (hC.le_map_integral hCont isClosed_Ici hG hI hIR).trans (Real.log_le_log hPos hMean)

end
end BoseEinstein
