import BoseEinstein.HalfPeriodExchangeability
import BoseEinstein.PathRestriction
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The physical half-period law and its factorial marginals
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The actual labelled path on the first half of a canonical loop. -/
def canonicalHalfPathMeasure (b : Box) (v : Interaction) (T : Temperature) :
    Measure (ConfigurationPath b.particles b.side) :=
  (canonicalHalfMeasure b v T).map (bridgeTrajectory b (T.val⁻¹ / 2))

/-- Density of the physical half path relative to Brownian paths with
Lebesgue starting measure. -/
def canonicalHalfPathDensity (b : Box) (v : Interaction) (T : Temperature)
    (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
    (interactionPathWeight b v (T.val⁻¹ / 2) ω *
      ENNReal.ofReal (symmetrizedHeatKernel b v (T.val⁻¹ / 2) (pathEndpoints b ω)))

set_option maxHeartbeats 800000 in
theorem canonicalHalfPathMeasure_eq_withDensity (b : Box) (v : Interaction) (T : Temperature) :
    canonicalHalfPathMeasure b v T =
      (freePathLaw b.particles b.side (T.val⁻¹ / 2)).withDensity (canonicalHalfPathDensity b v T) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  let F := bridgeTrajectory b t
  let d := canonicalHalfPathDensity b v T
  have hd : Measurable d := ((measurable_interactionPathWeight b v t).mul
    ((measurable_symmetrizedHeatKernel b v t).ennreal_ofReal.comp (measurable_pathEndpoints b))).const_mul _
  have hEq : canonicalHalfDensity b v T =ᵐ[bridgeSampleMeasure b t] d ∘ F := by
    filter_upwards [bridgeTrajectory_endpoints_ae b t] with p hp
    have he : pathEndpoints b (F p) = bridgeSampleEndpoints b p := Prod.ext hp.1 hp.2
    simp only [canonicalHalfDensity, d, canonicalHalfPathDensity, Function.comp_apply, F, t] at he ⊢
    rw [he]
  rw [canonicalHalfPathMeasure, canonicalHalfMeasure_eq_withDensity, withDensity_congr_ae hEq]
  exact map_withDensity_comp_of_preserving (bridgeTrajectory_preserving b ht.le) hd

/-- The sum of the path marginals over ordered distinct labels. -/
def canonicalHalfFactorialPathMeasure (b : Box) (v : Interaction) (T : Temperature) (k : ℕ) :
    Measure (ConfigurationPath k b.side) :=
  ∑ e : Fin k ↪ Fin b.particles,
    (canonicalHalfPathMeasure b v T).map (restrictConfigurationPath b e)

theorem canonicalHalfPathMeasure_restrict_eq (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (e f : Fin k ↪ Fin b.particles) :
    (canonicalHalfPathMeasure b v T).map (restrictConfigurationPath b e) =
      (canonicalHalfPathMeasure b v T).map (restrictConfigurationPath b f) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  have hR : (canonicalHalfPathMeasure b v T).map (relabelPath b σ) = canonicalHalfPathMeasure b v T :=
    canonicalHalfTrajectory_relabel_map_eq b v T σ
  have hM := (freePathLaw_relabel_preserving b σ (T.val⁻¹ / 2)).measurable
  have hE := (continuous_restrictConfigurationPath b e).measurable
  have hComp : restrictConfigurationPath b e ∘ relabelPath b σ = restrictConfigurationPath b f := by
    funext ω
    apply ContinuousMap.ext
    intro t
    funext i j
    simp only [Function.comp_apply, restrictConfigurationPath_apply, restrictConfiguration,
      relabelPath_apply, relabelConfiguration_apply, hσ]
  rw [← hComp, ← Measure.map_map hE hM, hR]

/-- By exchangeability, a fixed ordered marginal supplies the entire
factorial measure with the falling-factorial normalization. -/
theorem canonicalHalfFactorialPathMeasure_eq_descFactorial_smul (b : Box)
    (v : Interaction) (T : Temperature) {k : ℕ} (e : Fin k ↪ Fin b.particles) :
    canonicalHalfFactorialPathMeasure b v T k =
      (b.particles.descFactorial k : ℝ≥0∞) •
        (canonicalHalfPathMeasure b v T).map (restrictConfigurationPath b e) := by
  unfold canonicalHalfFactorialPathMeasure
  simp only [canonicalHalfPathMeasure_restrict_eq b v T _ e, Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

end
end BoseEinstein
