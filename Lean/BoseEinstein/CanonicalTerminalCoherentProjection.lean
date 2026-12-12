import BoseEinstein.CanonicalTerminalOccupationProjection
import BoseEinstein.CoherentPoissonPosition

/-! # Coherent occupation probabilities on the common Cartesian cut space -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

variable {Q : Set (Fin 3 → ℝ)}

private abbrev cartesianCutVolume (Q : Set (Fin 3 → ℝ)) := (volume : Measure (Fin 3 → ℝ)).restrict Q

private theorem memLp_cartesianCoherentAmplitude
    {φ : (Fin 3 → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) (n : ℕ) :
    MemLp (coherentSectorAmplitude (cartesianCutVolume Q) φ n) 2
      (Measure.pi fun _ : Fin n ↦ cartesianCutVolume Q) := by
  let μ := cartesianCutVolume Q
  let : IsFiniteMeasure (coherentIntensity μ φ) := isFiniteMeasure_coherentIntensity μ φ hφ₂
  have hAmp := measurable_coherentSectorAmplitude μ hφ n
  apply (memLp_two_iff_integrable_sq_norm hAmp.aestronglyMeasurable).mpr
  refine ⟨(hAmp.norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ sq_nonneg ‖coherentSectorAmplitude μ φ n x‖)).mpr ?_⟩
  have hv : coherentSectorPosition μ φ n univ = ∫⁻ x,
      ENNReal.ofReal (‖coherentSectorAmplitude μ φ n x‖ ^ 2) ∂Measure.pi (fun _ ↦ μ) := by
    rw [coherentSectorPosition, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← hv, coherentSectorPosition_eq μ hφ hφ₂, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The coherent wave on the (n)-particle Cartesian sector. -/
def cartesianCoherentSector {φ : (Fin 3 → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) (n : ℕ) :
    CartesianCutSector Q n :=
  (memLp_cartesianCoherentAmplitude hφ hφ₂ n).toLp _

private theorem ofReal_norm_cartesianCoherentSector_sq {φ : (Fin 3 → ℝ) → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) (n : ℕ) :
    ENNReal.ofReal (‖cartesianCoherentSector hφ hφ₂ n‖ ^ 2) =
      coherentSectorPosition (cartesianCutVolume Q) φ n univ := by
  unfold cartesianCoherentSector
  rw [norm_toLp_complex_sq, ofReal_integral_eq_lintegral_ofReal
    ((memLp_cartesianCoherentAmplitude hφ hφ₂ n).integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun _ ↦ sq_nonneg _), coherentSectorPosition,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

private theorem tsum_ofReal_norm_cartesianCoherentSector_sq {φ : (Fin 3 → ℝ) → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) :
    (∑' n, ENNReal.ofReal (‖cartesianCoherentSector hφ hφ₂ n‖ ^ 2)) = 1 := by
  simp_rw [ofReal_norm_cartesianCoherentSector_sq, coherentSectorPosition, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact coherentSectorAmplitude_normalized (cartesianCutVolume Q) hφ hφ₂

/-- A coherent vector in the same direct sum that receives the sharp-cut
canonical states. -/
def cartesianCoherentFockVector {φ : (Fin 3 → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) :
    CartesianCutFock Q := by
  refine ⟨cartesianCoherentSector hφ hφ₂, memℓp_gen ?_⟩
  have h := ENNReal.summable_toReal (f := fun n ↦ ENNReal.ofReal (‖cartesianCoherentSector hφ hφ₂ n‖ ^ 2))
    (by rw [tsum_ofReal_norm_cartesianCoherentSector_sq hφ hφ₂]; exact ENNReal.one_ne_top)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem norm_cartesianCoherentFockVector {φ : (Fin 3 → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) :
    ‖cartesianCoherentFockVector hφ hφ₂‖ = 1 := by
  have hSq := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (cartesianCoherentFockVector hφ hφ₂)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hSq
  change ‖cartesianCoherentFockVector hφ hφ₂‖ ^ 2 = ∑' n, ‖cartesianCoherentSector hφ hφ₂ n‖ ^ 2 at hSq
  have hSum := congrArg ENNReal.toReal (tsum_ofReal_norm_cartesianCoherentSector_sq hφ hφ₂)
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)] at hSum
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_one] at hSum
  nlinarith [norm_nonneg (cartesianCoherentFockVector hφ hφ₂)]

private theorem re_inner_cartesianCutNumberProjection (u : CartesianCutFock Q) (k : ℕ) :
    (⟪u, cartesianCutNumberProjection Q k u⟫_ℂ).re = ‖u k‖ ^ 2 := by
  change RCLike.re ⟪u, lp.single 2 k (u k)⟫_ℂ = _
  rw [lp.inner_single_right, inner_self_eq_norm_sq]

/-- The sector test used by the sharp-cut canonical Gibbs law returns the
Poisson occupation mass in a coherent vector on the same Cartesian cube. -/
theorem cartesianCoherentFockVector_numberProjection {φ : (Fin 3 → ℝ) → ℂ} (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) (cartesianCutVolume Q)) (k : ℕ) :
    let ν := coherentIntensity (cartesianCutVolume Q) φ
    (vectorExpectation (cartesianCoherentFockVector hφ hφ₂) (cartesianCutNumberProjection Q k)).re =
      (coherentConfigurationWeight ν k * ν univ ^ k).toReal := by
  intro ν
  rw [vectorExpectation_apply, re_inner_cartesianCutNumberProjection]
  change ‖cartesianCoherentSector hφ hφ₂ k‖ ^ 2 = _
  let _ : IsFiniteMeasure ν := isFiniteMeasure_coherentIntensity (cartesianCutVolume Q) φ hφ₂
  have h := ofReal_norm_cartesianCoherentSector_sq hφ hφ₂ k
  rw [coherentSectorPosition_eq (cartesianCutVolume Q) hφ hφ₂, Measure.smul_apply, smul_eq_mul,
    Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact (ENNReal.toReal_ofReal (sq_nonneg _)).symm.trans (congrArg ENNReal.toReal h)

section Mixture

variable {A : Type*} [MeasurableSpace A]

private def coherentCountWeight (Q : Set (Fin 3 → ℝ)) (φ : A → (Fin 3 → ℝ) → ℂ)
    (k : ℕ) (u : A) : ℝ≥0∞ :=
  let ν := coherentIntensity (cartesianCutVolume Q) (φ u)
  coherentConfigurationWeight ν k * ν univ ^ k

private theorem measurable_coherentCountWeight [IsFiniteMeasure (cartesianCutVolume Q)]
    {φ : A → (Fin 3 → ℝ) → ℂ} (hφ : Measurable (fun z : A × (Fin 3 → ℝ) ↦ φ z.1 z.2)) (k : ℕ) :
    Measurable (coherentCountWeight Q φ k) := by
  have hν : Measurable (fun u ↦ coherentIntensity (cartesianCutVolume Q) (φ u) univ) := by
    simp only [coherentIntensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ((hφ.norm.pow_const 2).ennreal_ofReal).lintegral_prod_right'
  unfold coherentCountWeight coherentConfigurationWeight
  have hc := (hν.ennreal_toReal.neg.exp.div_const (k.factorial : ℝ)).ennreal_ofReal
  exact hc.mul (hν.pow_const _)

/-- The mixture of the Poisson occupation laws induced by the random
coherent amplitudes on the local Cartesian cut. -/
def cartesianCoherentCountMixture (Q : Set (Fin 3 → ℝ)) (ρ : Measure A)
    (φ : A → (Fin 3 → ℝ) → ℂ) : Measure ℕ :=
  Measure.sum fun k ↦ (∫⁻ u, coherentCountWeight Q φ k u ∂ρ) • Measure.dirac k

theorem cartesianCoherentCountMixture_apply (ρ : Measure A)
    (φ : A → (Fin 3 → ℝ) → ℂ) (k : ℕ) :
    cartesianCoherentCountMixture Q ρ φ {k} = ∫⁻ u, coherentCountWeight Q φ k u ∂ρ := by
  rw [cartesianCoherentCountMixture, Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
  · simp
  · intro j hj
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), hj]

theorem isProbabilityMeasure_cartesianCoherentCountMixture (ρ : Measure A) [IsProbabilityMeasure ρ]
    [IsFiniteMeasure (cartesianCutVolume Q)] {φ : A → (Fin 3 → ℝ) → ℂ}
    (hφ : Measurable (fun z : A × (Fin 3 → ℝ) ↦ φ z.1 z.2))
    (hφ₂ : ∀ u, Integrable (fun x ↦ ‖φ u x‖ ^ 2) (cartesianCutVolume Q)) :
    IsProbabilityMeasure (cartesianCoherentCountMixture Q ρ φ) := by
  constructor
  rw [cartesianCoherentCountMixture, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← lintegral_tsum (fun k ↦ (measurable_coherentCountWeight hφ k).aemeasurable)]
  have hWeight (u : A) : (∑' k, coherentCountWeight Q φ k u) = 1 := by
    let ν := coherentIntensity (cartesianCutVolume Q) (φ u)
    let _ : IsFiniteMeasure ν := isFiniteMeasure_coherentIntensity (cartesianCutVolume Q) (φ u) (hφ₂ u)
    change (∑' k, coherentConfigurationWeight ν k * ν univ ^ k) = 1
    have h := coherentConfigurationWeight_tsum_pow ν (measure_ne_top ν univ)
    simpa only [measureReal_def, sub_self, Real.exp_zero, ENNReal.ofReal_one] using h
  simp only [hWeight, lintegral_const, measure_univ, mul_one]

/-- The number probabilities of a Bochner-averaged coherent state are the
atoms of the mixed Poisson occupation law. -/
theorem cartesianCoherentCountMixture_eq_integral_projection (ρ : Measure A)
    [IsProbabilityMeasure ρ] [IsFiniteMeasure (cartesianCutVolume Q)] {φ : A → (Fin 3 → ℝ) → ℂ}
    (hφ : Measurable (fun z : A × (Fin 3 → ℝ) ↦ φ z.1 z.2))
    (hφ₂ : ∀ u, Integrable (fun x ↦ ‖φ u x‖ ^ 2) (cartesianCutVolume Q))
    (k : ℕ) :
    let s (u : A) := vectorExpectation (cartesianCoherentFockVector (hφ.comp measurable_prodMk_left) (hφ₂ u))
    Integrable s ρ →
      ((∫ u, s u ∂ρ) (cartesianCutNumberProjection Q k)).re = (cartesianCoherentCountMixture Q ρ φ).real {k} := by
  intro s hS
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (cartesianCutNumberProjection Q k)).restrictScalars ℝ)
  change eval (∫ u, s u ∂ρ) = _
  rw [← eval.integral_comp_comm hS, measureReal_def, cartesianCoherentCountMixture_apply]
  have hEval (u : A) : eval (s u) = (coherentCountWeight Q φ k u).toReal :=
    cartesianCoherentFockVector_numberProjection (hφ.comp measurable_prodMk_left) (hφ₂ u) k
  change (∫ u, eval (s u) ∂ρ) = _
  simp_rw [hEval]
  rw [integral_toReal (measurable_coherentCountWeight hφ k).aemeasurable]
  exact Eventually.of_forall fun u ↦ by
    let ν := coherentIntensity (cartesianCutVolume Q) (φ u)
    let _ : IsFiniteMeasure ν := isFiniteMeasure_coherentIntensity (cartesianCutVolume Q) (φ u) (hφ₂ u)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top (measure_lt_top ν univ))

end Mixture

end
end BoseEinstein
