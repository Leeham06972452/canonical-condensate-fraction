import BoseEinstein.WarmTransportCommonAcceptedProbability

/-! A full probability in the fine route chart forbids zero tilted partitions. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

/-- The actual fine conditional has unit integrated mass exactly on the
positive-partition exteriors. When the changed full law is a probability,
those exteriors have full measure. -/
theorem deletionExteriorConditional_ae_partition_pos_of_probability
    {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    (ν : Measure E) [IsProbabilityMeasure ν] (μ : Measure X) [IsFiniteMeasure μ]
    {W : E × X → ℝ} (hW : Measurable W) (hW₀ : ∀ z, 0 ≤ W z)
    (hProb : IsProbabilityMeasure (ν ⊗ₘ deletionExteriorConditional μ W)) :
    ∀ᵐ e ∂ν, 0 < ∫ u, W (e, u) ∂μ := by
  let A := {e : E | 0 < ∫ u, W (e, u) ∂μ}
  let K := deletionExteriorConditional μ W
  have hA : MeasurableSet A := measurableSet_lt measurable_const hW.stronglyMeasurable.integral_prod_right'.measurable
  have hMass (e : E) : K e univ = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) e := by
    by_cases h : e ∈ A
    · rw [indicator_of_mem h]
      exact deletionExteriorConditional_apply_univ μ hW hW₀ h
    · rw [indicator_of_notMem h]
      change ¬ 0 < ∫ z, W (e, z) ∂μ at h
      have hZero : ∫ z, W (e, z) ∂μ = 0 :=
        le_antisymm (le_of_not_gt h) (integral_nonneg fun u ↦ hW₀ (e, u))
      change deletionExteriorConditional μ W e univ = 0
      rw [deletionExteriorConditional_apply μ hW, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      simp [deletionNormalizedDensity, hZero]
  have hFull : ν A = 1 := by
    have h := hProb.measure_univ
    change (ν ⊗ₘ K) univ = 1 at h
    rw [Measure.compProd_apply MeasurableSet.univ] at h
    change (∫⁻ e, K e univ ∂ν) = 1 at h
    simp_rw [hMass, lintegral_indicator hA, lintegral_one, Measure.restrict_apply_univ] at h
    exact h
  change ∀ᵐ e ∂ν, e ∈ A
  rw [ae_iff]
  change ν Aᶜ = 0
  rw [measure_compl hA (measure_ne_top _ _), hFull, measure_univ, tsub_self]

end
end BoseEinstein
