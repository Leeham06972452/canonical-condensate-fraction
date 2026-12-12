import BoseEinstein.HalfPeriodDiagonalEntropy
import BoseEinstein.HalfPeriodEntropyAux

/-!
# Entropy of a full canonical half-period

Cauchy--Schwarz bounds the squared closing kernel by heat diagonals.
Both endpoints have the same diagonal marginal, so their logarithms
cancel in the entropy comparison.
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 600000 in
theorem klDiv_canonicalHalfMeasure_le_log_partitionRatio (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    klDiv (canonicalHalfMeasure b v T) (canonicalHalfReference b v T) ≤
      ENNReal.ofReal (Real.log (interactionPartitionFunction b v (doubleTemperature T) /
        interactionPartitionFunction b v T)) := by
  let t := T.val⁻¹ / 2
  let h := t/2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have hh : 0 < h := half_pos ht
  have htime : h + h = t := by dsimp only [h]; ring
  let P := canonicalHalfMeasure b v T
  let Q := canonicalHalfReference b v T
  let π := canonicalHalfPositionMeasure b v T
  let _ := isProbabilityMeasure_canonicalHalfMeasure b v T hZ
  let _ := isProbabilityMeasure_canonicalHalfReference b v T hZ
  let D := heatDiagonalDensity b v t
  let C := heatDiagonalDensity b v h
  let R := halfPeriodDiagonalRatio b v T
  let A := Real.log ∘ R
  let B := Real.log ∘ D
  let S : BridgeSample b → Configuration b := Prod.snd
  let E : BridgeSample b → Configuration b := Prod.snd ∘ bridgeSampleEndpoints b
  have hS : P.map S = π := map_canonicalHalfMeasure_start b v T
  have hE : P.map E = π := map_canonicalHalfMeasure_end b v T
  have hSm : Measurable S := measurable_snd
  have hEm : Measurable E := measurable_snd.comp (measurable_bridgeSampleEndpoints b)
  have hDpos : ∀ᵐ X ∂π, 0 < D X := heatDiagonalDensity_pos_ae_canonicalHalfPosition b v T
  have hDs : ∀ᵐ p ∂P, 0 < D (S p) :=
    ae_of_ae_map hSm.aemeasurable (hS.symm ▸ hDpos)
  have hDe : ∀ᵐ p ∂P, 0 < D (E p) :=
    ae_of_ae_map hEm.aemeasurable (hE.symm ▸ hDpos)
  have hCS := symmetrizedHeatKernel_sq_le_diagonal_ae b v hh hh
  rw [htime] at hCS
  have hPabs : P.map (bridgeSampleEndpoints b) ≪ EndpointVolume b := by
    rw [map_canonicalHalfMeasure_endpoints]
    exact withDensity_absolutelyContinuous _ _
  have hCS' : ∀ᵐ p ∂P, symmetrizedHeatKernel b v t (bridgeSampleEndpoints b p) ^ 2 ≤ C (S p) * C (E p) :=
    ae_of_ae_map (measurable_bridgeSampleEndpoints b).aemeasurable (hPabs.ae_le hCS)
  let F (p : BridgeSample b) := ((A (S p) + A (E p)) + (B (E p) - B (S p))) / 2
  have hf : ∀ᵐ p ∂P, llr P Q p ≤ F p := by
    filter_upwards [hDs, hDe, hCS', canonicalHalfLikelihood_pos_ae b v T,
      llr_canonicalHalfMeasure_ae b v T hZ] with p hs he hcs hr hlog
    rw [hlog]
    let W := (interactionPathWeight b v t (bridgeTrajectory b t p)).toReal
    let K := symmetrizedHeatKernel b v t (bridgeSampleEndpoints b p)
    let r := canonicalHalfLikelihood b v T p
    have hW : W ≤ 1 := by
      have hp := ENNReal.toReal_mono ENNReal.one_ne_top
        (interactionPathWeight_le_one b v ht.le (bridgeTrajectory b t p))
      simpa only [ENNReal.toReal_one] using hp
    have hK : 0 ≤ K := symmetrizedHeatKernel_nonneg b v t _
    have hRs : C (S p) ≤ R (S p) * D (S p) := (div_le_iff₀ hs).mp (le_max_right _ _)
    have hRe : C (E p) ≤ R (E p) * D (E p) := (div_le_iff₀ he).mp (le_max_right _ _)
    have h1 (X : Configuration b) : 0 < R X := zero_lt_one.trans_le (one_le_halfPeriodDiagonalRatio b v T X)
    have hrK : r ≤ K / D (S p) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left hK hW) hs.le
    have hrle : r ^ 2 ≤ (R (S p) * R (E p)) * (D (E p) / D (S p)) := by
      calc
        _ ≤ (K / D (S p)) ^ 2 := pow_le_pow_left₀ hr.le hrK 2
        _ = K ^ 2 / D (S p) ^ 2 := div_pow _ _ _
        _ ≤ (C (S p) * C (E p)) / D (S p) ^ 2 := div_le_div_of_nonneg_right hcs (sq_nonneg _)
        _ ≤ ((R (S p) * D (S p)) * (R (E p) * D (E p))) / D (S p) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul hRs hRe (heatDiagonalDensity_nonneg b v h _) (mul_nonneg (h1 _).le hs.le))
            (sq_nonneg _)
        _ = _ := by field_simp
    have hL := Real.log_le_log (pow_pos hr 2) hrle
    rw [Real.log_pow, Real.log_mul (mul_pos (h1 _) (h1 _)).ne' (div_pos he hs).ne',
      Real.log_mul (h1 _).ne' (h1 _).ne', Real.log_div he.ne' hs.ne'] at hL
    change Real.log r ≤ ((Real.log (R (S p)) + Real.log (R (E p))) +
      (Real.log (D (E p)) - Real.log (D (S p)))) / 2
    change 2 * Real.log r ≤ _ at hL
    linarith only [hL]
  have hIA : Integrable A π := integrable_log_halfPeriodDiagonalRatio b v T hZ
  have hIB : Integrable B π := integrable_log_heatDiagonalDensity_canonicalHalfPosition b v T hZ
  have hA₁ : Integrable (fun p ↦ A (S p)) P := Integrable.comp_measurable (f := S) (g := A) (by rwa [hS]) hSm
  have hA₂ : Integrable (fun p ↦ A (E p)) P := Integrable.comp_measurable (f := E) (g := A) (by rwa [hE]) hEm
  have hB₁ : Integrable (fun p ↦ B (S p)) P := Integrable.comp_measurable (f := S) (g := B) (by rwa [hS]) hSm
  have hB₂ : Integrable (fun p ↦ B (E p)) P := Integrable.comp_measurable (f := E) (g := B) (by rwa [hE]) hEm
  have hIF : Integrable F P := ((hA₁.add hA₂).add (hB₂.sub hB₁)).div_const _
  have heq₁ (g : Configuration b → ℝ) (hg : Measurable g) :
      (∫ p, g (S p) ∂P) = ∫ X, g X ∂π := by
    rw [← integral_map hSm.aemeasurable hg.aestronglyMeasurable, hS]
  have heq₂ (g : Configuration b → ℝ) (hg : Measurable g) :
      (∫ p, g (E p) ∂P) = ∫ X, g X ∂π := by
    rw [← integral_map hEm.aemeasurable hg.aestronglyMeasurable, hE]
  have hF : (∫ p, F p ∂P) = ∫ X, A X ∂π := by
    have ha : Integrable (fun p ↦ A (S p) + A (E p)) P := hA₁.add hA₂
    have hb : Integrable (fun p ↦ B (E p) - B (S p)) P := hB₂.sub hB₁
    unfold F
    rw [integral_div, integral_add ha hb,
      integral_add hA₁ hA₂, integral_sub hB₂ hB₁,
      heq₁ A (measurable_halfPeriodDiagonalRatio b v T).log,
      heq₂ A (measurable_halfPeriodDiagonalRatio b v T).log,
      heq₂ B (measurable_heatDiagonalDensity b v t).log,
      heq₁ B (measurable_heatDiagonalDensity b v t).log]
    ring
  have hAc := canonicalHalfMeasure_absolutelyContinuous b v T
  refine (klDiv_le_of_llr_le hAc hIF hf).trans ?_
  rw [hF]
  exact ENNReal.ofReal_le_ofReal (integral_log_halfPeriodDiagonalRatio_le b v T hZ)

end
end BoseEinstein
