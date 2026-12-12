import BoseEinstein.Model
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spherical disintegration in the physical position space

The Haar polar change of variables on the position space has radial
weight (r^2) and surface mass (4pi). These constants turn the ray
scattering flux into the three-dimensional energy coefficient.
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- The surface measure on the unit sphere of the three-dimensional position space. -/
def positionSphereMeasure : Measure (sphere (0 : Position) 1) :=
  (volume : Measure Position).toSphere

instance : IsFiniteMeasure positionSphereMeasure := by
  unfold positionSphereMeasure
  infer_instance

private theorem position_finrank : Module.finrank ℝ Position = 3 := by
  simp [Position]

private theorem volume_real_unitPositionBall :
    (volume : Measure Position).real (ball 0 1) = 4 * Real.pi / 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  ring

theorem positionSphereMeasure_real_univ :
    positionSphereMeasure.real univ = 4 * Real.pi := by
  rw [positionSphereMeasure, Measure.toSphere_real_apply_univ, position_finrank, volume_real_unitPositionBall]
  push_cast
  ring

/-- Radial scalar functions integrate against (4pi r^2,dr) on the
positive radius. This formula also applies to a truncated radial profile. -/
theorem integral_position_radial (f : ℝ → ℝ) :
    (∫ x : Position, f ‖x‖) = (4 * Real.pi) * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have h := integral_fun_norm_addHaar (volume : Measure Position) f
  rw [position_finrank, volume_real_unitPositionBall] at h
  rw [h]
  simp only [show (3 - 1 : ℕ) = 2 by decide, nsmul_eq_mul, smul_eq_mul]
  ring

private theorem integral_radial_axis (g : ℝ → ℝ) :
    (∫ r : Ioi (0 : ℝ), g r ∂Measure.volumeIoiPow 2) = ∫ r in Ioi (0 : ℝ), r ^ 2 * g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun a ↦ Real.toNNReal (a ^ (2 : ℕ)) • g a)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    change (r ^ 2).toNNReal • g r = r ^ 2 * g r
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem position_polar_integral_and_integrable {F : Position → ℝ} (hF : Integrable F) :
    ((∫ x : Position, F x) =
      ∫ s : sphere (0 : Position) 1, (∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (s : Position)))
        ∂positionSphereMeasure) ∧
    Integrable (fun s : sphere (0 : Position) 1 ↦ ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (s : Position)))
      positionSphereMeasure := by
  let X := ({(0 : Position)}ᶜ : Set Position)
  let U := sphere (0 : Position) 1 × Ioi (0 : ℝ)
  let e := homeomorphUnitSphereProd Position
  let G (u : U) := F ((u.2 : ℝ) • (u.1 : Position))
  let μ := (volume : Measure Position).comap (Subtype.val : X → Position)
  let ν := positionSphereMeasure.prod (Measure.volumeIoiPow 2)
  have hp : MeasurePreserving e μ ν := by
    simpa only [e, μ, ν, positionSphereMeasure, position_finrank] using
      (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Position))
  have heq : G ∘ e = F ∘ (Subtype.val : X → Position) := by
    funext x
    have heq : ((e.symm (e x) : X) : Position) = ((e x).2 : ℝ) • ((e x).1 : Position) :=
      homeomorphUnitSphereProd_symm_apply_coe Position (e x)
    change F (((e x).2 : ℝ) • ((e x).1 : Position)) = F (x : Position)
    rw [← heq, e.symm_apply_apply]
  have hX : Integrable (F ∘ (Subtype.val : X → Position)) μ :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hF.integrableOn
  have hG : Integrable G ν := (hp.integrable_comp_emb e.measurableEmbedding).1 (heq.symm ▸ hX)
  have hRays (s : sphere (0 : Position) 1) :
      (∫ r, G (s, r) ∂Measure.volumeIoiPow 2) = ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (s : Position)) :=
    integral_radial_axis (fun r ↦ F (r • (s : Position)))
  have hInt : Integrable (fun s ↦ ∫ r, G (s, r) ∂Measure.volumeIoiPow 2) positionSphereMeasure :=
    hG.integral_prod_left
  refine ⟨?_, hInt.congr (Eventually.of_forall hRays)⟩
  calc
    (∫ x, F x) = ∫ x : X, F x ∂μ := by
      dsimp only [X, μ]
      rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ u, G u ∂ν := by
      rw [← hp.integral_comp e.measurableEmbedding G]
      exact congrArg (fun H : X → ℝ ↦ ∫ x, H x ∂μ) heq.symm
    _ = ∫ s : sphere (0 : Position) 1,
        (∫ r : Ioi (0 : ℝ), F ((r : ℝ) • (s : Position)) ∂Measure.volumeIoiPow 2) ∂positionSphereMeasure :=
      integral_prod G hG
    _ = _ := by
      exact integral_congr_ae (Eventually.of_forall hRays)

/-- Polar disintegration of a general integrable position function into
the unit-sphere directions and the positive ray parameter. -/
theorem integral_position_polar {F : Position → ℝ} (hF : Integrable F) :
    (∫ x : Position, F x) =
      ∫ s : sphere (0 : Position) 1, (∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (s : Position)))
        ∂positionSphereMeasure :=
  (position_polar_integral_and_integrable hF).1

theorem integrable_position_polar {F : Position → ℝ} (hF : Integrable F) :
    Integrable (fun s : sphere (0 : Position) 1 ↦ ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (s : Position)))
      positionSphereMeasure :=
  (position_polar_integral_and_integrable hF).2

end
end BoseEinstein
