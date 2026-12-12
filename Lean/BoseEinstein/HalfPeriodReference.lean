import BoseEinstein.HalfPeriodEndpoints

/-!
# The conditional free reference for a canonical half-period

The initial configuration has the actual diagonal marginal. Conditional
on this starting point, the reference uses free displacements and bridge
noise. The likelihood divides the closing kernel by the heat diagonal.
-/

namespace BoseEinstein

open Filter MeasureTheory
open OAI.HardSphere
open scoped ENNReal

noncomputable section

def canonicalHalfReference (b : Box) (v : Interaction) (T : Temperature) : Measure (BridgeSample b) :=
  ((displacementLaw b (T.val⁻¹ / 2)).prod (coordinateBridge b.particles)).prod
    (canonicalHalfPositionMeasure b v T)

theorem isProbabilityMeasure_canonicalHalfReference (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    IsProbabilityMeasure (canonicalHalfReference b v T) := by
  unfold canonicalHalfReference
  let _ := isProbabilityMeasure_canonicalHalfPositionMeasure b v T hZ
  infer_instance

theorem canonicalHalfReference_eq_withDensity (b : Box) (v : Interaction) (T : Temperature) :
    canonicalHalfReference b v T = (bridgeSampleMeasure b (T.val⁻¹ / 2)).withDensity
      (fun p ↦ canonicalHalfPositionDensity b v T p.2) := by
  unfold canonicalHalfReference canonicalHalfPositionMeasure
  exact prod_withDensity_right (measurable_canonicalHalfPositionDensity b v T)

theorem heatDiagonalDensity_pos_ae_canonicalHalfPosition (b : Box) (v : Interaction) (T : Temperature) :
    ∀ᵐ X ∂canonicalHalfPositionMeasure b v T, 0 < heatDiagonalDensity b v (T.val⁻¹ / 2) X := by
  unfold canonicalHalfPositionMeasure
  apply (ae_withDensity_iff (measurable_canonicalHalfPositionDensity b v T)).mpr
  refine Eventually.of_forall (fun X hX ↦ ?_)
  by_contra! h
  exact hX (by simp [canonicalHalfPositionDensity, ENNReal.ofReal_eq_zero.mpr h])

/-- The real likelihood relative to the free branch with the same start
law. Its value off the support of that law is immaterial. -/
def canonicalHalfLikelihood (b : Box) (v : Interaction) (T : Temperature) (p : BridgeSample b) : ℝ :=
  (interactionPathWeight b v (T.val⁻¹ / 2) (bridgeTrajectory b (T.val⁻¹ / 2) p)).toReal *
    symmetrizedHeatKernel b v (T.val⁻¹ / 2) (bridgeSampleEndpoints b p) /
      heatDiagonalDensity b v (T.val⁻¹ / 2) p.2

theorem measurable_canonicalHalfLikelihood (b : Box) (v : Interaction) (T : Temperature) :
    Measurable (canonicalHalfLikelihood b v T) :=
  ((((measurable_interactionPathWeight b v _).comp (continuous_bridgeTrajectory b _).measurable).ennreal_toReal).mul
    ((measurable_symmetrizedHeatKernel b v _).comp (measurable_bridgeSampleEndpoints b))).div
    ((measurable_heatDiagonalDensity b v _).comp measurable_snd)

theorem canonicalHalfLikelihood_nonneg (b : Box) (v : Interaction) (T : Temperature)
    (p : BridgeSample b) : 0 ≤ canonicalHalfLikelihood b v T p :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (symmetrizedHeatKernel_nonneg b v _ _))
    (heatDiagonalDensity_nonneg b v _ _)

set_option maxHeartbeats 450000 in
theorem canonicalHalfMeasure_eq_withDensity_likelihood (b : Box) (v : Interaction) (T : Temperature) :
    canonicalHalfMeasure b v T =
      (canonicalHalfReference b v T).withDensity (fun p ↦ ENNReal.ofReal (canonicalHalfLikelihood b v T p)) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  let μ₀ := bridgeSampleMeasure b t
  let P := canonicalHalfMeasure b v T
  have hPos : ∀ᵐ p ∂P, 0 < heatDiagonalDensity b v t p.2 := by
    apply ae_of_ae_map (p := fun X : Configuration b ↦ 0 < heatDiagonalDensity b v t X) measurable_snd.aemeasurable
    rw [map_canonicalHalfMeasure_start b v T]
    exact heatDiagonalDensity_pos_ae_canonicalHalfPosition b v T
  have hP : P = μ₀.withDensity (canonicalHalfDensity b v T) := canonicalHalfMeasure_eq_withDensity b v T
  rw [hP] at hPos
  have hAE := (ae_withDensity_iff (measurable_canonicalHalfDensity b v T)).mp hPos
  have hd : Measurable (fun p : BridgeSample b ↦ canonicalHalfPositionDensity b v T p.2) :=
    (measurable_canonicalHalfPositionDensity b v T).comp measurable_snd
  rw [canonicalHalfMeasure_eq_withDensity b v T, canonicalHalfReference_eq_withDensity b v T,
    ← withDensity_mul _ hd
      (measurable_canonicalHalfLikelihood b v T).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hAE] with p hp
  let D := heatDiagonalDensity b v t p.2
  by_cases hD : 0 < D
  · let W := interactionPathWeight b v t (bridgeTrajectory b t p)
    let K := symmetrizedHeatKernel b v t (bridgeSampleEndpoints b p)
    let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
    have hW : W ≠ ∞ :=
      ((interactionPathWeight_le_one b v ht.le (bridgeTrajectory b t p)).trans_lt ENNReal.one_lt_top).ne
    change Z⁻¹ * (W * ENNReal.ofReal K) = (Z⁻¹ * ENNReal.ofReal D) * ENNReal.ofReal (W.toReal * K / D)
    have hcancel : D * (W.toReal * K / D) = W.toReal * K := by field_simp
    rw [mul_assoc, ← ENNReal.ofReal_mul hD.le, hcancel, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hW]
  · have h₀ : D = 0 := (not_lt.mp hD).antisymm (heatDiagonalDensity_nonneg b v t p.2)
    have hF : canonicalHalfDensity b v T p = 0 := by by_contra h; exact hD (hp h)
    change canonicalHalfDensity b v T p =
      ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * ENNReal.ofReal D) * _
    rw [hF, h₀, ENNReal.ofReal_zero, mul_zero, zero_mul]

theorem canonicalHalfMeasure_absolutelyContinuous (b : Box) (v : Interaction) (T : Temperature) :
    canonicalHalfMeasure b v T ≪ canonicalHalfReference b v T := by
  rw [canonicalHalfMeasure_eq_withDensity_likelihood]
  exact withDensity_absolutelyContinuous _ _

theorem llr_canonicalHalfMeasure_ae (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    llr (canonicalHalfMeasure b v T) (canonicalHalfReference b v T) =ᵐ[canonicalHalfMeasure b v T]
      fun p ↦ Real.log (canonicalHalfLikelihood b v T p) := by
  let Q := canonicalHalfReference b v T
  let _ := isProbabilityMeasure_canonicalHalfReference b v T hZ
  have h := Measure.rnDeriv_withDensity Q (measurable_canonicalHalfLikelihood b v T).ennreal_ofReal
  rw [← canonicalHalfMeasure_eq_withDensity_likelihood b v T] at h
  have hAc := canonicalHalfMeasure_absolutelyContinuous b v T
  filter_upwards [hAc.ae_le h] with p hp
  rw [llr, hp, ENNReal.toReal_ofReal (canonicalHalfLikelihood_nonneg b v T p)]

theorem canonicalHalfLikelihood_pos_ae (b : Box) (v : Interaction) (T : Temperature) :
    ∀ᵐ p ∂canonicalHalfMeasure b v T, 0 < canonicalHalfLikelihood b v T p := by
  rw [canonicalHalfMeasure_eq_withDensity_likelihood]
  apply (ae_withDensity_iff (measurable_canonicalHalfLikelihood b v T).ennreal_ofReal).mpr
  refine Eventually.of_forall (fun p hp ↦ ?_)
  exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hp)

end
end BoseEinstein
