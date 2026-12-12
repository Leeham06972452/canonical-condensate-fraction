import BoseEinstein.CanonicalSelectedHusimiLowFieldLaw

/-!
# Radial control of the characteristic of a circular low field
-/

namespace BoseEinstein

open MeasureTheory Filter Set TopologicalSpace
open scoped ComplexConjugate ENNReal

noncomputable section

open private norm_exp_imaginary_sub_le integral_norm_le_sqrt_integral_norm_sq
  from BoseEinstein.LocalStateWeylSpatialAverage

/-- The normalized Haar probability measure on the complex unit circle. -/
def husimiPhaseHaar : Measure Circle :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts Circle)

instance : IsProbabilityMeasure husimiPhaseHaar :=
  ⟨Measure.haarMeasure_self⟩

private instance : husimiPhaseHaar.IsHaarMeasure := by
  unfold husimiPhaseHaar
  infer_instance

/-- A Weyl characteristic test on one complex field value. -/
def husimiFieldPhase (a z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (2 * (conj z * a).im : ℝ))

private theorem measurable_husimiFieldPhase (a : ℂ) : Measurable (husimiFieldPhase a) :=
  Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul (Complex.continuous_im.measurable.comp
      (Complex.continuous_conj.measurable.mul_const a)))))

private theorem norm_husimiFieldPhase (a z : ℂ) : ‖husimiFieldPhase a z‖ = 1 := by
  unfold husimiFieldPhase
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem norm_husimiFieldPhase_sub_le (a z w : ℂ) :
    ‖husimiFieldPhase a z - husimiFieldPhase a w‖ ≤ (2 * ‖a‖) * ‖z - w‖ := by
  unfold husimiFieldPhase
  refine (norm_exp_imaginary_sub_le _ _).trans ?_
  rw [← mul_sub, ← Complex.sub_im, ← sub_mul, ← map_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj, mul_comm])

private theorem integral_husimiFieldPhase_rotate_eq_radius (a z : ℂ) :
    (∫ u : Circle, husimiFieldPhase a ((u : ℂ) * z) ∂husimiPhaseHaar) =
      ∫ u : Circle, husimiFieldPhase a ((u : ℂ) * (‖z‖ : ℂ)) ∂husimiPhaseHaar := by
  by_cases hz : z = 0
  · simp [hz]
  · let p : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self]
      exact norm_ne_zero_iff.mpr hz)⟩
    let G (u : Circle) := husimiFieldPhase a ((u : ℂ) * (‖z‖ : ℂ))
    have hG : Measurable G := (measurable_husimiFieldPhase a).comp (Circle.measurable_coe.mul_const _)
    have hp (u : Circle) : G (u * p) = husimiFieldPhase a ((u : ℂ) * z) := by
      change husimiFieldPhase a (((u : ℂ) * (z / (‖z‖ : ℂ))) * (‖z‖ : ℂ)) = _
      rw [mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
    calc
      _ = ∫ u : Circle, G (u * p) ∂husimiPhaseHaar :=
        integral_congr_ae (Eventually.of_forall (fun u ↦ (hp u).symm))
      _ = ∫ u, G u ∂husimiPhaseHaar.map (fun u : Circle ↦ u * p) := by
        have h : Measurable (fun u : Circle ↦ u * p) := measurable_id.mul_const p
        exact (integral_map h.aemeasurable hG.aestronglyMeasurable).symm
      _ = _ := by rw [(measurePreserving_mul_right husimiPhaseHaar p).map_eq]

/-- Circular symmetry gives an exact average over the measured radii and a
fresh uniform direction. The construction includes a possible atom at zero. -/
theorem integral_husimiFieldPhase_eq_radialAverage {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : ∀ u : Circle, μ.map ((u : ℂ) * ·) = μ) (a : ℂ) :
    (∫ z, husimiFieldPhase a z ∂μ) =
      ∫ p : ℂ × Circle, husimiFieldPhase a ((p.2 : ℂ) * (‖p.1‖ : ℂ)) ∂μ.prod husimiPhaseHaar := by
  let F (z : ℂ) (u : Circle) := husimiFieldPhase a ((u : ℂ) * z)
  let R (z : ℂ) (u : Circle) := husimiFieldPhase a ((u : ℂ) * (‖z‖ : ℂ))
  have hF : Integrable (Function.uncurry F) (μ.prod husimiPhaseHaar) :=
    Integrable.of_bound ((measurable_husimiFieldPhase a).comp
        ((Circle.measurable_coe.comp measurable_snd).mul measurable_fst)).aestronglyMeasurable 1
      (Eventually.of_forall (fun _ ↦ (norm_husimiFieldPhase _ _).le))
  have hR : Integrable (Function.uncurry R) (μ.prod husimiPhaseHaar) :=
    Integrable.of_bound ((measurable_husimiFieldPhase a).comp
        ((Circle.measurable_coe.comp measurable_snd).mul
          (Complex.continuous_ofReal.measurable.comp measurable_fst.norm))).aestronglyMeasurable 1
      (Eventually.of_forall (fun _ ↦ (norm_husimiFieldPhase _ _).le))
  have hrot (u : Circle) : (∫ z, F z u ∂μ) = ∫ z, husimiFieldPhase a z ∂μ := by
    change (∫ z, husimiFieldPhase a ((u : ℂ) * z) ∂μ) = _
    have h : Measurable (fun z : ℂ ↦ (u : ℂ) * z) := measurable_const.mul measurable_id
    calc
      _ = ∫ z, husimiFieldPhase a z ∂μ.map (fun z : ℂ ↦ (u : ℂ) * z) :=
        (integral_map h.aemeasurable (measurable_husimiFieldPhase a).aestronglyMeasurable).symm
      _ = _ := by rw [hμ u]
  change _ = ∫ p, Function.uncurry R p ∂μ.prod husimiPhaseHaar
  rw [integral_prod _ hR]
  calc
    _ = ∫ _ : Circle, (∫ z, husimiFieldPhase a z ∂μ) ∂husimiPhaseHaar := by simp
    _ = ∫ u, ∫ z, F z u ∂μ ∂husimiPhaseHaar :=
      integral_congr_ae (Eventually.of_forall (fun u ↦ (hrot u).symm))
    _ = ∫ z, ∫ u, F z u ∂husimiPhaseHaar ∂μ := (integral_integral_swap hF).symm
    _ = _ := integral_congr_ae (Eventually.of_forall (integral_husimiFieldPhase_rotate_eq_radius a))

/-- A circular law with concentrated radius has a characteristic close to
Haar phase at the prescribed radius. -/
theorem norm_integral_husimiFieldPhase_sub_circle_le {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : ∀ u : Circle, μ.map ((u : ℂ) * ·) = μ) (a : ℂ) (t : ℝ)
    (hR : Integrable (fun z : ℂ ↦ |‖z‖ - t|) μ) :
    ‖(∫ z, husimiFieldPhase a z ∂μ) -
      ∫ u : Circle, husimiFieldPhase a ((u : ℂ) * (t : ℂ)) ∂husimiPhaseHaar‖ ≤
      (2 * ‖a‖) * ∫ z, |‖z‖ - t| ∂μ := by
  let ρ := μ.prod husimiPhaseHaar
  let R (p : ℂ × Circle) : ℂ := husimiFieldPhase a ((p.2 : ℂ) * (‖p.1‖ : ℂ))
  let T (p : ℂ × Circle) : ℂ := husimiFieldPhase a ((p.2 : ℂ) * (t : ℂ))
  have hR' : Integrable R ρ := Integrable.of_bound
    ((measurable_husimiFieldPhase a).comp ((Circle.measurable_coe.comp measurable_snd).mul
      (Complex.continuous_ofReal.measurable.comp measurable_fst.norm))).aestronglyMeasurable 1
    (Eventually.of_forall (fun _ ↦ (norm_husimiFieldPhase _ _).le))
  have hT : Integrable T ρ := Integrable.of_bound
    ((measurable_husimiFieldPhase a).comp ((Circle.measurable_coe.comp measurable_snd).mul_const
      _)).aestronglyMeasurable 1 (Eventually.of_forall (fun _ ↦ (norm_husimiFieldPhase _ _).le))
  have hTarget : (∫ u : Circle, husimiFieldPhase a ((u : ℂ) * (t : ℂ)) ∂husimiPhaseHaar) =
      ∫ p, T p ∂ρ := by
    rw [integral_prod _ hT]
    simp [T]
  have hBound : Integrable (fun p : ℂ × Circle ↦ (2 * ‖a‖) * |‖p.1‖ - t|) ρ :=
    (hR.const_mul _).comp_fst husimiPhaseHaar
  rw [integral_husimiFieldPhase_eq_radialAverage hμ a, hTarget, ← integral_sub hR' hT]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hR'.sub hT).norm hBound
    (Eventually.of_forall (fun p ↦ ?_))).trans_eq ?_)
  · apply (norm_husimiFieldPhase_sub_le _ _ _).trans_eq
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · rw [integral_prod _ hBound]
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul]

end
end BoseEinstein

