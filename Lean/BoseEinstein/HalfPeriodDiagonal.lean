import BoseEinstein.HalfPeriodSymmetrizedKernel

/-!
# Diagonal integrals for the half-period comparison

The squared norm of a projected row gives a diagonal heat density. Its
integral is the physical trace, while Cauchy--Schwarz bounds the squared
off-diagonal kernel by the product of two diagonal densities.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- The diagonal density at the full duration given two halves of duration \(t\). -/
def heatDiagonalDensity (b : Box) (v : Interaction) (t : ℝ) (X : Configuration b) : ℝ :=
  symmetrizedKernelProduct b v t t (X, X)

theorem measurable_heatDiagonalDensity (b : Box) (v : Interaction) (t : ℝ) :
    Measurable (heatDiagonalDensity b v t) :=
  (measurable_symmetrizedKernelProduct b v t t).comp (measurable_id.prodMk measurable_id)

theorem heatDiagonalDensity_eq_integral_sq (b : Box) (v : Interaction) (t : ℝ)
    (X : Configuration b) :
    heatDiagonalDensity b v t X = ∫ Y : Configuration b, symmetrizedHeatKernel b v t (X, Y) ^ 2 := by
  simp only [heatDiagonalDensity, symmetrizedKernelProduct, pow_two]

theorem heatDiagonalDensity_nonneg (b : Box) (v : Interaction) (t : ℝ) (X : Configuration b) :
    0 ≤ heatDiagonalDensity b v t X := by
  rw [heatDiagonalDensity_eq_integral_sq]
  exact integral_nonneg (fun _ ↦ sq_nonneg _)

theorem heatDiagonalDensity_eq_norm_sq (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (X : Configuration b) :
    heatDiagonalDensity b v t X = ‖(projectedHeatKernelRow b v ht X).val‖ ^ 2 := by
  have h := congrArg Complex.re (ofReal_symmetrizedKernelProduct_eq_inner b v ht ht X X)
  rw [Complex.ofReal_re] at h
  change heatDiagonalDensity b v t X = RCLike.re ⟪(projectedHeatKernelRow b v ht X).val,
    (projectedHeatKernelRow b v ht X).val⟫_ℂ at h
  exact h.trans (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem symmetrizedHeatKernel_sq_le_diagonal_ae (b : Box) (v : Interaction) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ p ∂EndpointVolume b, symmetrizedHeatKernel b v (s+t) p ^ 2 ≤
      heatDiagonalDensity b v s p.1 * heatDiagonalDensity b v t p.2 := by
  filter_upwards [symmetrizedHeatKernel_add_ae b v hs ht] with p hp
  have h := norm_inner_le_norm (𝕜 := ℂ) (projectedHeatKernelRow b v ht p.2)
    (projectedHeatKernelRow b v hs p.1)
  rw [heatDiagonalDensity_eq_norm_sq b v hs p.1, heatDiagonalDensity_eq_norm_sq b v ht p.2,
    mul_comm]
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← ofReal_symmetrizedKernelProduct_eq_inner b v hs ht, ← hp, Complex.norm_real,
    Real.norm_of_nonneg (symmetrizedHeatKernel_nonneg b v (s+t) p), mul_pow] at h'
  exact h'

/-- The start density of one branch of the closed path law. -/
theorem heatDiagonalDensity_eq_integral_raw_mul_symmetrized (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (X : Configuration b) :
    heatDiagonalDensity b v t X =
      ∫ Y : Configuration b, interactionKernel b v t (X, Y) * symmetrizedHeatKernel b v t (X, Y) := by
  let r := heatKernelRow b v ht X
  let P := (bosonicSubmodule b).starProjection
  let y := P r
  have hy : y ∈ bosonicSubmodule b := (bosonicSubmodule b).starProjection_apply_mem r
  have hor := (bosonicSubmodule b).starProjection_inner_eq_zero r y hy
  rw [inner_sub_left, sub_eq_zero] at hor
  rw [heatDiagonalDensity_eq_norm_sq b v ht X, norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪y, y⟫_ℂ).re = _
  rw [← hor, L2.inner_def]
  change RCLike.re (∫ Z : Configuration b, ⟪r Z, y Z⟫_ℂ) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) r y)]
  apply integral_congr_ae
  filter_upwards [heatKernelRow_ae b v ht X, projectedHeatKernelRow_ae_symmetrizedKernel b v ht X]
    with Y hr hY
  change y Y = _ at hY
  rw [RCLike.inner_apply, hr, hY, Complex.conj_ofReal, ← Complex.ofReal_mul]
  change Complex.re (Complex.ofReal (symmetrizedHeatKernel b v t (X, Y) * interactionKernel b v t (X, Y))) = _
  exact (Complex.ofReal_re _).trans (mul_comm _ _)

theorem integral_heatDiagonalDensity (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    (∫ X : Configuration b, heatDiagonalDensity b v t X) = symmetrizedCycleTrace b v t := by
  let F (p : LabelledEndpoints b) := interactionKernel b v t p * symmetrizedHeatKernel b v t p
  obtain ⟨C, hC, hB⟩ := interactionKernel_bounded b v ht
  obtain ⟨D, hD, hB'⟩ := symmetrizedHeatKernel_bounded b v ht
  have hf : Measurable F := (measurable_interactionKernel b v t).mul (measurable_symmetrizedHeatKernel b v t)
  have hI : Integrable F (EndpointVolume b) := by
    refine (integrable_const (C*D)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (interactionKernel_nonneg b v t p)
      (symmetrizedHeatKernel_nonneg b v t p))]
    exact mul_le_mul (hB p) (hB' p) (symmetrizedHeatKernel_nonneg b v t p) hC
  have heq (p : LabelledEndpoints b) : F p =
      (b.particles.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin b.particles), permutationLoopPair b v t σ p := by
    dsimp only [F, symmetrizedHeatKernel, permutationLoopPair]
    rw [mul_left_comm, Finset.mul_sum]
  simp_rw [heatDiagonalDensity_eq_integral_raw_mul_symmetrized b v ht]
  change (∫ X, ∫ Y, F (X, Y)) = _
  rw [← integral_prod _ hI]
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ ↦ integrable_permutationLoopPair b v ht σ)]
  rfl

end
end BoseEinstein
