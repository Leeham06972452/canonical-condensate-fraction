import BoseEinstein.WarmTransportKernelWeightTV

/-! Exact positive endpoint mixtures and their unary replacements. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

variable {I E Y : Type*} [Fintype I] [MeasurableSpace E] [MeasurableSpace Y]

private theorem warmTransportToSignedMeasure_sum (M : I → Measure Y)
    [∀ i, IsFiniteMeasure (M i)] [IsFiniteMeasure (∑ i, M i)] :
    (∑ i, M i : Measure Y).toSignedMeasure = ∑ i, (M i).toSignedMeasure := by
  ext S hS
  rw [Measure.toSignedMeasure_apply_measurable hS, Measure.real_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun i _ ↦ (measure_lt_top (M i) S).ne)]
  let ev : SignedMeasure Y →+ ℝ :=
    { toFun := fun μ ↦ μ S
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change (∑ i, (M i S).toReal) = ev (∑ i, (M i).toSignedMeasure)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.toSignedMeasure_apply_measurable hS).symm

/-- Turning the exact terminal masses into unary sampling weights changes
only the density of the finite label mixture. The readout at each label
stays the same, including its random assignment of original names. -/
theorem warmTransportEndpointSampler_totalVariation_le_of_labelMixture
    (ν : Measure E) [IsProbabilityMeasure ν] (P : Measure Y) [IsFiniteMeasure P]
    (K : I → Kernel E Y) [∀ i, IsMarkovKernel (K i)]
    (fallback : Kernel E Y) [IsMarkovKernel fallback]
    (labels : E → Finset I) (a u : I → E → ℝ)
    (ha : ∀ i, Measurable (a i)) (hu : ∀ i, Measurable (u i))
    (haI : ∀ i, Integrable (a i) ν) (huI : ∀ i, Integrable (u i) ν)
    (ha₀ : ∀ i, 0 ≤ᵐ[ν] a i) (hu₀ : ∀ i y, 0 ≤ u i y)
    {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hBound : ∀ᵐ y ∂ν, (labels y).card ≤ n ∧ ∀ i, |a i y - u i y| ≤ if i ∈ labels y then ε else 0)
    (hExact : P = ∑ i, K i ∘ₘ ν.withDensity (fun y ↦ ENNReal.ofReal (a i y))) :
    let νu := ν.withDensity (fun y ↦ ENNReal.ofReal (deletionLabelWeight u y))
    let _ : IsFiniteMeasure νu := isFiniteMeasure_deletionIntensity ν
      (integrable_finsetSum _ fun i _ ↦ huI i) (Filter.Eventually.of_forall fun y ↦ Finset.sum_nonneg fun i _ ↦ hu₀ i y)
    let S := deletionEndpointSampler K fallback u hu
    let _ := isMarkovKernel_deletionEndpointSampler K fallback u hu hu₀
    (P.toSignedMeasure - (S ∘ₘ νu).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal ((n : ℝ) * ε) := by
  intro νu hνu S hS
  let νa (i : I) := ν.withDensity (fun y ↦ ENNReal.ofReal (a i y))
  let νb (i : I) := ν.withDensity (fun y ↦ ENNReal.ofReal (u i y))
  let _ (i : I) : IsFiniteMeasure (νa i) := isFiniteMeasure_deletionIntensity ν (haI i) (ha₀ i)
  let _ (i : I) : IsFiniteMeasure (νb i) := isFiniteMeasure_deletionIntensity ν (huI i)
    (Filter.Eventually.of_forall (hu₀ i))
  have hP : P.toSignedMeasure = ∑ i, (K i ∘ₘ νa i).toSignedMeasure := by
    have hFinite : IsFiniteMeasure (∑ i, K i ∘ₘ νa i) := hExact ▸ inferInstanceAs (IsFiniteMeasure P)
    let _ := hFinite
    rw [← warmTransportToSignedMeasure_sum]
    ext B hB
    rw [Measure.toSignedMeasure_apply_measurable hB, Measure.toSignedMeasure_apply_measurable hB, hExact]
  have hApprox : S ∘ₘ νu = ∑ i, K i ∘ₘ νb i :=
    deletionEndpointSampler_comp_withDensity ν K fallback u hu hu₀
  have hApproxSigned : (S ∘ₘ νu).toSignedMeasure = ∑ i, (K i ∘ₘ νb i).toSignedMeasure := by
    have hFinite : IsFiniteMeasure (∑ i, K i ∘ₘ νb i) :=
      hApprox ▸ inferInstanceAs (IsFiniteMeasure (S ∘ₘ νu))
    let _ := hFinite
    rw [← warmTransportToSignedMeasure_sum]
    ext B hB
    rw [Measure.toSignedMeasure_apply_measurable hB, Measure.toSignedMeasure_apply_measurable hB, hApprox]
  rw [hP, hApproxSigned]
  exact warmTransportEndpointKernelMixture_totalVariation_le ν K labels a u ha hu haI huI ha₀
    (fun i ↦ Filter.Eventually.of_forall (hu₀ i)) hε hBound

end
end BoseEinstein
