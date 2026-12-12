import BoseEinstein.CoherentIsolatedPartner
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Complex.Basic

/-!
# Isolation for the spatial intensity of a coherent field

The measure with density equal to the squared amplitude gives the
bath exclusion factor and the intensity of the selected partner.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The intensity measure of the particle positions in a coherent field. -/
def coherentIntensity (μ : Measure Ω) (φ : Ω → ℂ) : Measure Ω :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (‖φ x‖ ^ 2))

theorem coherentIntensity_measureReal (μ : Measure Ω) (φ : Ω → ℂ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ) {s : Set Ω} (hs : MeasurableSet s) :
    (coherentIntensity μ φ).real s = ∫ x in s, ‖φ x‖ ^ 2 ∂μ := by
  rw [Measure.real, coherentIntensity, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hφ₂.integrableOn
        (Eventually.of_forall fun x ↦ sq_nonneg (‖φ x‖)),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ sq_nonneg (‖φ x‖))]

theorem isFiniteMeasure_coherentIntensity (μ : Measure Ω) (φ : Ω → ℂ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ) :
    IsFiniteMeasure (coherentIntensity μ φ) := by
  refine ⟨?_⟩
  rw [coherentIntensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hφ₂ (Eventually.of_forall fun x ↦ sq_nonneg (‖φ x‖))]
  exact ENNReal.ofReal_lt_top

/-- An isolated coherent partner has intensity `|φ(y)|²` times the
squared distinguished-particle amplitude and the Poisson void factor. -/
theorem coherentIsolatedPartner_intensity_tsum (μ : Measure Ω) (φ A : Ω → ℂ)
    (hφ : Measurable φ) (hA : Measurable A) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ)
    {D : Set (Ω × Ω)} (hD : MeasurableSet D) :
    let ν := coherentIntensity μ φ
    (∑' n : ℕ, (↑((n + 2) * (n + 1) : ℕ) : ℝ≥0∞) * coherentConfigurationWeight ν (n + 2) *
        (∫⁻ y, ENNReal.ofReal (‖A y‖ ^ 2) * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n ∂ν)) =
      ∫⁻ y, ENNReal.ofReal (‖φ y‖ ^ 2) * ENNReal.ofReal (‖A y‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-(∫ x in Prod.mk y ⁻¹' D, ‖φ x‖ ^ 2 ∂μ))) ∂μ := by
  let ν := coherentIntensity μ φ
  let : IsFiniteMeasure ν := isFiniteMeasure_coherentIntensity μ φ hφ₂
  have hg : Measurable (fun y ↦ ENNReal.ofReal (‖A y‖ ^ 2)) := (hA.norm.pow_const 2).ennreal_ofReal
  have hVol : Measurable (fun y ↦ ν.real (Prod.mk y ⁻¹' D)) :=
    (measurable_measure_prodMk_left hD).ennreal_toReal
  have hExp : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (-ν.real (Prod.mk y ⁻¹' D)))) :=
    (hVol.neg.exp).ennreal_ofReal
  have hR := coherentIsolatedPartner_tsum ν hD hg
  have hG : Measurable (fun y ↦ ENNReal.ofReal (‖A y‖ ^ 2) *
      ENNReal.ofReal (Real.exp (-ν.real (Prod.mk y ⁻¹' D)))) := hg.mul hExp
  have hChange := lintegral_withDensity_eq_lintegral_mul μ ((hφ.norm.pow_const 2).ennreal_ofReal) hG
  refine hR.trans (hChange.trans (lintegral_congr fun y ↦ ?_))
  simp only [Pi.mul_apply, ← mul_assoc]
  rw [coherentIntensity_measureReal μ φ hφ₂ (measurable_prodMk_left hD)]

end
end BoseEinstein
