import BoseEinstein.CoherentPoissonPositionFactorial
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Position measurements of coherent-state mixtures

A jointly measurable random amplitude gives a measurable family of Born
measures. Averaging the vectors' position measurements gives the mixture
of their Poisson laws, including when the amplitude has a Gaussian law.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

private theorem measurable_coherentSectorAmplitude_joint (μ : Measure Ω) [SigmaFinite μ]
    {φ : A → Ω → ℂ} (hφ : Measurable (fun q : A × Ω ↦ φ q.1 q.2)) (n : ℕ) :
    Measurable (fun q : A × (Fin n → Ω) ↦ coherentSectorAmplitude μ (φ q.1) n q.2) := by
  have hr : Measurable (fun q : A × Ω ↦ ENNReal.ofReal (‖φ q.1 q.2‖ ^ 2)) :=
    (hφ.norm.pow_const 2).ennreal_ofReal
  have hMass : Measurable (fun a ↦ (coherentIntensity μ (φ a)).real univ) := by
    simp only [coherentIntensity, Measure.real, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (hr.lintegral_prod_right' (ν := μ)).ennreal_toReal
  have hC : Measurable (fun a ↦ (↑(Real.exp (-(coherentIntensity μ (φ a)).real univ / 2) /
      Real.sqrt (n.factorial : ℝ)) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((hMass.neg.div_const 2).exp.div_const _)
  exact (hC.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun i _ ↦
    hφ.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem measurable_coherentPosition_born (μ : Measure Ω) [SigmaFinite μ]
    {φ : A → Ω → ℂ} (hφ : Measurable (fun q : A × Ω ↦ φ q.1 q.2)) :
    Measurable (fun a ↦ Measure.sum fun n ↦ Measure.map (Sigma.mk n)
      (coherentSectorPosition μ (φ a) n)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.sum_apply _ hs]
  refine Measurable.tsum fun n ↦ ?_
  have hm := measurable_coherentPosition_mk (Ω := Ω) n
  simp only [Measure.map_apply hm hs, coherentSectorPosition, withDensity_apply _ (hm hs)]
  exact (((measurable_coherentSectorAmplitude_joint μ hφ n).norm.pow_const 2).ennreal_ofReal
    ).lintegral_prod_right'

/-- Average the position measurements of the normalized coherent vectors. -/
def coherentPositionMixture (ρ : Measure A) (μ : Measure Ω) (φ : A → Ω → ℂ) :
    Measure (CoherentPositionConfiguration Ω) :=
  ρ.bind fun a ↦ Measure.sum fun n ↦ Measure.map (Sigma.mk n) (coherentSectorPosition μ (φ a) n)

theorem coherentPositionMixture_eq (ρ : Measure A) (μ : Measure Ω) [SigmaFinite μ]
    {φ : A → Ω → ℂ} (hφ : Measurable (fun q : A × Ω ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) μ) :
    coherentPositionMixture ρ μ φ = ρ.bind (fun a ↦ coherentPoissonPosition (coherentIntensity μ (φ a))) := by
  unfold coherentPositionMixture
  congr 1
  funext a
  exact coherentPosition_born_eq μ (hφ.comp measurable_prodMk_left) (hφ₂ a)

theorem lintegral_coherentPositionMixture (ρ : Measure A) (μ : Measure Ω) [SigmaFinite μ]
    {φ : A → Ω → ℂ} (hφ : Measurable (fun q : A × Ω ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) μ)
    {F : CoherentPositionConfiguration Ω → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂coherentPositionMixture ρ μ φ) =
      ∫⁻ a, ∫⁻ z, F z ∂coherentPoissonPosition (coherentIntensity μ (φ a)) ∂ρ := by
  unfold coherentPositionMixture
  rw [Measure.lintegral_bind (measurable_coherentPosition_born μ hφ).aemeasurable hF.aemeasurable]
  exact lintegral_congr fun a ↦ by
    have ha : Measurable (φ a) := hφ.comp measurable_prodMk_left
    rw [coherentPosition_born_eq μ ha (hφ₂ a)]

theorem isProbabilityMeasure_coherentPositionMixture (ρ : Measure A) [IsProbabilityMeasure ρ]
    (μ : Measure Ω) [SigmaFinite μ] {φ : A → Ω → ℂ}
    (hφ : Measurable (fun q : A × Ω ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) μ) :
    IsProbabilityMeasure (coherentPositionMixture ρ μ φ) := by
  constructor
  have h := lintegral_coherentPositionMixture ρ μ hφ hφ₂ (F := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, one_mul] at h
  rw [h]
  calc
    _ = ∫⁻ _ : A, 1 ∂ρ := by
      refine lintegral_congr fun a ↦ ?_
      let : IsFiniteMeasure (coherentIntensity μ (φ a)) := isFiniteMeasure_coherentIntensity μ (φ a) (hφ₂ a)
      exact measure_univ
    _ = 1 := by simp

/-- The factorial measures in a random coherent mixture are the averaged
products of the field-dependent intensities. -/
theorem coherentPositionMixture_factorial (ρ : Measure A) (μ : Measure Ω) [SigmaFinite μ]
    {φ : A → Ω → ℂ} (hφ : Measurable (fun q : A × Ω ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) μ)
    (k : ℕ) {F : (Fin k → Ω) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, coherentPositionFactorialObservable k F z ∂coherentPositionMixture ρ μ φ) =
      ∫⁻ a, ∫⁻ x, F x ∂Measure.pi (fun _ ↦ coherentIntensity μ (φ a)) ∂ρ := by
  rw [lintegral_coherentPositionMixture ρ μ hφ hφ₂ (measurable_coherentPositionFactorialObservable k hF)]
  refine lintegral_congr fun a ↦ ?_
  let : IsFiniteMeasure (coherentIntensity μ (φ a)) := isFiniteMeasure_coherentIntensity μ (φ a) (hφ₂ a)
  exact coherentPoissonPosition_factorial _ k hF

/-- Relative to the base position measure, the factorial density is the mean
of the product of the squared amplitudes at the test positions. -/
theorem coherentPositionMixture_factorial_density (ρ : Measure A) [SigmaFinite ρ]
    (μ : Measure Ω) [SigmaFinite μ] {φ : A → Ω → ℂ}
    (hφ : Measurable (fun q : A × Ω ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) μ)
    (k : ℕ) {F : (Fin k → Ω) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, coherentPositionFactorialObservable k F z ∂coherentPositionMixture ρ μ φ) =
      ∫⁻ x : Fin k → Ω, (∫⁻ a, ∏ i, ENNReal.ofReal (‖φ a (x i)‖ ^ 2) ∂ρ) * F x
        ∂Measure.pi (fun _ ↦ μ) := by
  let w (q : A × (Fin k → Ω)) := ∏ i, ENNReal.ofReal (‖φ q.1 (q.2 i)‖ ^ 2)
  have hw : Measurable w := Finset.measurable_fun_prod _ fun i _ ↦
    (((hφ.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).norm
      ).pow_const 2).ennreal_ofReal
  rw [coherentPositionMixture_factorial ρ μ hφ hφ₂ k hF]
  have hDensity (a : A) : Measure.pi (fun _ : Fin k ↦ coherentIntensity μ (φ a)) =
      (Measure.pi fun _ : Fin k ↦ μ).withDensity (fun x ↦ w (a, x)) := by
    let : IsFiniteMeasure (coherentIntensity μ (φ a)) := isFiniteMeasure_coherentIntensity μ (φ a) (hφ₂ a)
    exact prodMeasure_withDensity_eq (fun _ : Fin k ↦ μ)
      (fun _ x ↦ ENNReal.ofReal (‖φ a x‖ ^ 2))
      (fun _ ↦ (((hφ.comp measurable_prodMk_left).norm).pow_const 2).ennreal_ofReal)
  have hInner (a : A) : (∫⁻ x, F x ∂Measure.pi (fun _ ↦ coherentIntensity μ (φ a))) =
      ∫⁻ x, w (a, x) * F x ∂Measure.pi (fun _ ↦ μ) := by
    rw [hDensity a]
    exact lintegral_withDensity_eq_lintegral_mul _ (hw.comp measurable_prodMk_left) hF
  simp_rw [hInner]
  have hG : Measurable (fun q : A × (Fin k → Ω) ↦ w q * F q.2) := hw.mul (hF.comp measurable_snd)
  exact (lintegral_lintegral_swap hG.aemeasurable).trans
    (lintegral_congr fun x ↦ lintegral_mul_const _ (hw.comp measurable_prodMk_right))

end
end BoseEinstein
