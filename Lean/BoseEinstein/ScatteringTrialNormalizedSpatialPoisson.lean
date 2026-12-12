import BoseEinstein.ScatteringTrialSpatialIntensityGenerating

/-!
# The normalized physical Poisson list law and its rate
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The rate of the physical compound Poisson family of ordered lists. -/
def scatteringSpatialListRate (L : SideLength) (β m D : ℝ) : ℝ≥0 :=
  (scatteringSpatialListIntensity L β m D univ).toNNReal

/-- The common position-list law obtained by dividing physical
intensity by the total list rate. -/
def scatteringSpatialListLaw (L : SideLength) (β m D : ℝ) :
    Measure (ScatteringTrialOrderedList (Torus L)) :=
  (scatteringSpatialListIntensity L β m D univ)⁻¹ • scatteringSpatialListIntensity L β m D

theorem scatteringSpatialListIntensity_mass_pos (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m D : ℝ) : 0 < scatteringSpatialListIntensity L β m D univ := by
  rw [scatteringSpatialListIntensity_mass L hβ m D]
  have h : 0 < ENNReal.ofReal (∑' k, massiveIdealModeWeight L β m k) := ENNReal.ofReal_pos.mpr
    ((Real.exp_pos _ : 0 < massiveIdealModeWeight L β m 0).trans_le
      ((summable_massiveIdealModeWeight L hβ m).le_tsum 0 (fun _ _ ↦ Real.exp_nonneg _)))
  have he := ENNReal.le_tsum (f := fun n : ℕ ↦ (n + 1 : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (∑' k, massiveIdealModeWeight L β m k ^ (n + 1)) +
        ENNReal.ofReal D * (1 - scatteringThermalStepMass β m) ^ 2 *
          scatteringThermalStepMass β m ^ n * (volume : Measure (Torus L)) univ) 0
  have hf : ENNReal.ofReal (∑' k, massiveIdealModeWeight L β m k) ≤
      ENNReal.ofReal (∑' k, massiveIdealModeWeight L β m k) +
        ENNReal.ofReal D * (1 - scatteringThermalStepMass β m) ^ 2 * (volume : Measure (Torus L)) univ :=
    le_add_right le_rfl
  exact h.trans_le (hf.trans
    (by simpa only [Nat.cast_zero, zero_add, inv_one, one_mul, pow_one, pow_zero, mul_one] using he))

theorem isProbabilityMeasure_scatteringSpatialListLaw (L : SideLength)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    IsProbabilityMeasure (scatteringSpatialListLaw L β m D) := by
  let ν := scatteringSpatialListIntensity L β m D
  let : IsFiniteMeasure ν := isFiniteMeasure_scatteringSpatialListIntensity L hβ hm D
  constructor
  change ((ν univ)⁻¹ • ν) univ = 1
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (scatteringSpatialListIntensity_mass_pos L hβ m D).ne'
    (measure_ne_top ν univ)

private theorem spatialPoisson_generator_normalized {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : 0 < ν univ) {G : Ω → ℝ≥0∞} (hG : Measurable G)
    (hG₁ : ∀ x, G x ≤ 1) :
    scatteringTrialPoissonListExpectation ((ν univ)⁻¹ • ν) (ν univ).toNNReal
      (fun _ X ↦ ∏ i, G (X i)) =
      ∫⁻ X, ∏ i, G (X.2 i) ∂coherentPoissonPosition ν := by
  let r : ℝ≥0 := (ν univ).toNNReal
  let a := (ν univ).toReal
  let b := (∫⁻ x, G x ∂ν).toReal
  let μ := (ν univ)⁻¹ • ν
  have hνfin : ν univ ≠ ∞ := measure_ne_top ν univ
  have ha : 0 < a := ENNReal.toReal_pos hν.ne' hνfin
  have hv : (∫⁻ x, G x ∂ν) ≠ ∞ := ne_top_of_le_ne_top hνfin (by
    simpa only [lintegral_const, one_mul] using lintegral_mono (μ := ν) hG₁)
  let : IsProbabilityMeasure μ := ⟨by
    rw [show μ univ = (ν univ)⁻¹ * ν univ from rfl, ENNReal.inv_mul_cancel hν.ne' hνfin]⟩
  have hM : (∫⁻ x, G x ∂μ) = ENNReal.ofReal (b / a) := by
    rw [show μ = (ν univ)⁻¹ • ν from rfl, lintegral_smul_measure, smul_eq_mul,
      ← ENNReal.ofReal_toReal hνfin, ← ENNReal.ofReal_inv_of_pos ha]
    rw [show (∫⁻ x, G x ∂ν) = ENNReal.ofReal b from (ENNReal.ofReal_toReal hv).symm]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), mul_comm, div_eq_mul_inv]
  have hProd (n : ℕ) : (∫⁻ X : Fin n → Ω, ∏ i, G (X i) ∂Measure.pi (fun _ ↦ μ)) =
      (∫⁻ x, G x ∂μ) ^ n := by
    rw [lintegral_fintype_prod_ennreal (fun _ ↦ μ) (fun _ ↦ G) (fun _ ↦ hG),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [coherentPoissonPosition_generating ν hG hv, ← coherentConfigurationWeight_tsum_pow ν hv]
  unfold scatteringTrialPoissonListExpectation
  change (∑' n, scatteringTrialPoissonWeight r n *
    ∫⁻ X : Fin n → Ω, ∏ i, G (X i) ∂Measure.pi (fun _ ↦ μ)) = _
  apply tsum_congr
  intro n
  rw [hProd, hM, scatteringTrialPoissonWeight, poissonMeasure_singleton,
    coherentConfigurationWeight]
  change ENNReal.ofReal (Real.exp (-a) * a ^ n / (n.factorial : ℝ)) *
      ENNReal.ofReal (b / a) ^ n =
        ENNReal.ofReal (Real.exp (-a) / (n.factorial : ℝ)) * (∫⁻ x, G x ∂ν) ^ n
  rw [← ENNReal.ofReal_toReal hv, ← ENNReal.ofReal_pow (div_nonneg ENNReal.toReal_nonneg ha.le),
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow]
  field_simp [pow_ne_zero _ ha.ne']

/-- Equality of the full actual Weyl multiplicative generator and
the normalized Poisson family of physical ordered lists. -/
theorem lintegral_weylDisplacedThermalPosition_eq_spatialPoissonListExpectation (L : SideLength)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ X, ∏ i, g (X.2 i) ∂weylDisplacedThermalPosition L hβ hm D) =
      scatteringTrialPoissonListExpectation (scatteringSpatialListLaw L β m D)
        (scatteringSpatialListRate L β m D) (fun _ Y ↦ ∏ i, scatteringSpatialListTest L g (Y i)) := by
  let ν := scatteringSpatialListIntensity L β m D
  let : IsFiniteMeasure ν := isFiniteMeasure_scatteringSpatialListIntensity L hβ hm D
  rw [lintegral_weylDisplacedThermalPosition_eq_spatialPoissonGenerating L hβ hm hD hg hg₁]
  exact (spatialPoisson_generator_normalized ν (scatteringSpatialListIntensity_mass_pos L hβ m D)
    (measurable_scatteringSpatialListTest L hg) (scatteringSpatialListTest_le_one L hg₁)).symm

end
end BoseEinstein

