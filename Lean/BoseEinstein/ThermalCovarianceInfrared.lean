import BoseEinstein.ThermalCovarianceLimit
import BoseEinstein.RescaledIdealThermalBounds
import BoseEinstein.PositionPolarIntegral

/-!
# The linear infrared bound for the thermal covariance
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

noncomputable section

private def truncatedInverseSquare (S : ℝ) : ℝ → ℝ :=
  (Iio S).indicator (fun t ↦ (t ^ 2)⁻¹)

private theorem radialInverseSquare_mul (S : ℝ) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * truncatedInverseSquare S t = (Iio S).indicator (fun _ ↦ 1) t := by
  by_cases h : t ∈ Iio S
  · rw [truncatedInverseSquare, indicator_of_mem h, indicator_of_mem h]
    exact mul_inv_cancel₀ (pow_ne_zero _ ht.ne')
  · rw [truncatedInverseSquare, indicator_of_notMem h, indicator_of_notMem h, mul_zero]

private theorem integral_truncatedInverseSquare {S : ℝ} (hS : 0 < S) :
    (∫ x : Fin 3 → ℝ, truncatedInverseSquare S (momentumEuclideanNorm x)) = 4 * Real.pi * S := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  simp_rw [momentumEuclideanNorm_eq_norm_toLp]
  have htransport : (∫ x : Fin 3 → ℝ, truncatedInverseSquare S ‖WithLp.toLp 2 x‖) =
      ∫ x : Position, truncatedInverseSquare S ‖x‖ :=
    (PiLp.volume_preserving_toLp (Fin 3)).integral_comp e.measurableEmbedding
      (fun x : Position ↦ truncatedInverseSquare S ‖x‖)
  rw [htransport, integral_position_radial]
  congr 1
  calc
    _ = ∫ t in Ioi (0 : ℝ), (Iio S).indicator (fun _ ↦ (1 : ℝ)) t :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ radialInverseSquare_mul S ht)
    _ = ∫ _t in Ioo (0 : ℝ) S, (1 : ℝ) := by
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    _ = S := by
      simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hS.le]

private theorem integrable_truncatedInverseSquare (S : ℝ) :
    Integrable (fun x : Fin 3 → ℝ ↦ truncatedInverseSquare S (momentumEuclideanNorm x)) volume := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  simp_rw [momentumEuclideanNorm_eq_norm_toLp]
  change Integrable ((fun x : Position ↦ truncatedInverseSquare S ‖x‖) ∘ e) volume
  refine ((PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb e.measurableEmbedding).2 ?_
  have hr : IntegrableOn (fun x : Position ↦ (‖x‖ ^ 2)⁻¹) (ball 0 S) volume := by
    rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure Position)) (f := fun t : ℝ ↦ (t ^ 2)⁻¹)]
    refine (integrableOn_const (C := (1 : ℝ)) (measure_Ioo_lt_top.ne)).congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp only [Position, finrank_euclideanSpace_fin, show (3 - 1 : ℕ) = 2 by decide, smul_eq_mul]
    exact (mul_inv_cancel₀ (pow_ne_zero _ ht.1.ne')).symm
  refine hr.integrable_indicator measurableSet_ball |>.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [truncatedInverseSquare, indicator, mem_ball, dist_zero_right, mem_Iio]

/-- Uniform linear bound for the thermal contribution from `r < |p| ≤ R`.
Setting `r = 0` bounds the full punctured infrared ball, including boxes
whose first nonzero momentum already lies above the radius. -/
theorem thermalWeylCovariance_infrared_le (L : SideLength) {β₀ β m r R : ℝ}
    (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 ≤ m) (hr : 0 ≤ r) (hR : 0 < R)
    {q : (Fin 3 → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hq₀ : ∀ x, 0 ≤ q x) (hqC : ∀ x, q x ≤ C) :
    thermalWeylCovariance L β m r R q ≤
      (12 * C / (β₀ * rescaledKineticCoefficient)) * (4 * Real.pi * (4 * R)) / (2 * Real.pi) ^ 3 := by
  let h := thermalMomentumMesh L
  let A := thermalAnnulusModes L r R
  let a (k : Mode) := boseOccupation (idealModeGap L β m k) * q (momentumGridPoint h k)
  let F := momentumGridStep h A a
  let B := 12 * C / (β₀ * rescaledKineticCoefficient)
  let G (x : Fin 3 → ℝ) := B * truncatedInverseSquare (4 * R) (momentumEuclideanNorm x)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) hC)
    (mul_nonneg h₀.le rescaledKineticCoefficient_pos.le)
  have hh : 0 < h := thermalMomentumMesh_pos L
  have hF : Integrable F volume := integrable_momentumGridStep hh A a
  have hG : Integrable G volume := (integrable_truncatedInverseSquare (4 * R)).const_mul B
  have hxAE : ∀ᵐ x : Fin 3 → ℝ ∂volume, x ≠ 0 := by
    change ({0}ᶜ : Set (Fin 3 → ℝ)) ∈ ae volume
    exact compl_mem_ae_iff.mpr (measure_singleton (0 : Fin 3 → ℝ))
  have hle : F ≤ᵐ[volume] G := by
    filter_upwards [hxAE] with x hx
    let k := momentumGridIndex h x
    by_cases hk : k ∈ A
    · obtain ⟨hkr, hkR⟩ := (mem_thermalAnnulusModes _ _ _ _).1 hk
      have hk₀ : k ≠ 0 := by
        intro heq
        rw [heq, momentumNorm_zero] at hkr
        exact (hr.trans_lt hkr).false
      have hnorm := (norm_pos_iff.mpr hx).trans_le (coordinate_supNorm_le_momentumEuclideanNorm x)
      have hs : momentumEuclideanNorm x ^ 2 ≤ 12 * momentumNorm L k ^ 2 :=
        momentumEuclideanNorm_sq_le_grid_sample hh x hk₀
      have hsup : momentumEuclideanNorm x ∈ Iio (4 * R) := by
        have hR₂ : momentumNorm L k ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hkR 2
        have hR₀ : 0 < R ^ 2 := sq_pos_of_pos hR
        change momentumEuclideanNorm x < 4 * R
        by_contra! hn
        have hsq := pow_le_pow_left₀ (show 0 ≤ 4 * R by positivity) hn 2
        nlinarith only [hsq, hs, hR₂, hR₀]
      have hcoef := mul_pos h₀ rescaledKineticCoefficient_pos
      let z := β₀ * rescaledKineticCoefficient * (momentumEuclideanNorm x ^ 2 / 12)
      have hz : 0 < z := by dsimp only [z]; positivity
      have hgap : z ≤ idealModeGap L β m k := by
        calc
          _ ≤ β₀ * (rescaledKineticCoefficient * momentumNorm L k ^ 2) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith only [hs]) hcoef.le
          _ ≤ _ := idealModeGap_lower L h₀.le hβ hm (Real.sqrt_nonneg _) le_rfl
      have heq : z⁻¹ * C = B * (momentumEuclideanNorm x ^ 2)⁻¹ := by
        dsimp only [z, B]
        field_simp [h₀.ne', rescaledKineticCoefficient_pos.ne', hnorm.ne']
      change (if k ∈ A then a k else 0) ≤ G x
      rw [ite_eq_left hk]
      calc
        _ ≤ z⁻¹ * q (momentumGridPoint h k) := mul_le_mul_of_nonneg_right
          ((boseOccupation_le_inv_gap (hz.trans_le hgap)).trans (inv_anti₀ hz hgap)) (hq₀ _)
        _ ≤ z⁻¹ * C := mul_le_mul_of_nonneg_left (hqC _) (inv_nonneg.mpr hz.le)
        _ = G x := by
          change _ = B * truncatedInverseSquare (4 * R) (momentumEuclideanNorm x)
          rw [truncatedInverseSquare, indicator_of_mem hsup, heq]
    · change (if k ∈ A then a k else 0) ≤ G x
      rw [ite_eq_right hk]
      exact mul_nonneg hB (indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)) _)
  have hcomp := integral_mono_ae hF hG hle
  have hform : (∫ x, F x) / (2 * Real.pi) ^ 3 = thermalWeylCovariance L β m r R q := by
    rw [integral_momentumGridStep hh]
    unfold thermalWeylCovariance
    change (h ^ 3 * ∑ k ∈ A, a k) / (2 * Real.pi) ^ 3 = (∑ k ∈ A, a k) / L.val ^ 3
    dsimp only [h, thermalMomentumMesh]
    field_simp [L.property.ne', Real.pi_ne_zero]
  rw [← hform]
  refine div_le_div_of_nonneg_right (hcomp.trans_eq ?_) (by positivity)
  change (∫ x : Fin 3 → ℝ, B * truncatedInverseSquare (4 * R) (momentumEuclideanNorm x)) = _
  rw [integral_const_mul, integral_truncatedInverseSquare (by positivity)]

end
end BoseEinstein
