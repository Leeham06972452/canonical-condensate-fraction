import BoseEinstein.DeletionTransportAcceptedEndpointLaw
import BoseEinstein.DeletionTransportMaskedCanonicalRouteComparison

/-! # Endpoint samplers for the fixed-mask retained Gibbs densities -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- In the subperiod branch the marking rate is one. The endpoint
samplers use normalized physical arm products after the fixed exclusions.
The common intensity cutoff gives the inverse-side atom bound for both
samplers. -/
theorem deletionTorusFixedMask_endpointPMF {A K : Type*} [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (L : SideLength) (anchor : A → Torus L) (fixed : Finset K) (center : K → Torus L)
    (f : A → Torus L → ℝ) (labels₁ labels₂ : Finset A) (U V : Set (Torus L))
    {r s G e δ accept : ℝ} {dExt : ℕ} (hr : 1 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) (hG : 0 ≤ G)
    (hδ : 0 < δ) (hU : 0 < (volume : Measure (Torus L)).real U) (hV : 0 < (volume : Measure (Torus L)).real V)
    (hf : DeletionGibbsUnaryBounds volume (G / r ^ 3) (fun a (_ : Unit) ↦ f a))
    (hfPoint : ∀ a x, f a x ≤ G / r ^ 3)
    (hSupp : ∀ a x, f a x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r)
    (hCount : ∀ a, (fixed.filter fun k ↦ torusDistance L (anchor a) (center k) ≤ 7 * r).card ≤ dExt) :
    let μ := (volume : Measure (Torus L))
    let D := 1 - (G / r ^ 3) * ((dExt : ℝ) * (4 * Real.pi * s ^ 3))
    let g := fun a ↦ deletionNormalizedDensity μ ((deletionRetainedFixedAllowed L fixed center s).indicator (f a))
    let a := deletionEndpointIntensity (μ := μ) labels₁ U 1 g
    let b := deletionEndpointIntensity (μ := μ) labels₂ V 1 g
    0 < D → 0 < commonDeletionWeight e δ a b * accept →
    ∃ P₁ P₂ : PMF A, P₁.support ⊆ (labels₁ : Set A) ∧ P₂.support ⊆ (labels₂ : Set A) ∧
      (∀ i, P₁.toMeasure.real {i} = deletionEndpointLabelProbability (μ := μ) labels₁ U g i) ∧
      (∀ i, P₂.toMeasure.real {i} = deletionEndpointLabelProbability (μ := μ) labels₂ V g i) ∧
      (∀ i, P₁.toMeasure.real {i} ≤ (2 * (G / D) / δ) / r) ∧
      (∀ i, P₂.toMeasure.real {i} ≤ (2 * (G / D) / δ) / r) := by
  intro μ D g a b hD hAccepted
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨_, hg, _, _, _⟩ := deletionTorusFixedMask_normalized_bounds L anchor fixed center f
    hs hsr (div_nonneg hG (by positivity)) hf hfPoint hSupp hCount hD
  have hBound (i : A) : ∀ᵐ x ∂μ, g i x ≤ (G / D) / r ^ 3 := by
    filter_upwards [hg.upper i ()] with x hx
    exact hx.trans_eq (by
      change (G / r ^ 3) / D = (G / D) / r ^ 3
      simp only [div_eq_mul_inv]
      ring)
  have hScale : (1 : ℝ) * r ≤ (1 : ℝ) * r ^ 3 := by
    simpa only [one_mul] using deletionMarkingScale_subperiod hr
  obtain ⟨P₁, P₂, hS₁, hS₂, hEq₁, hEq₂, hUp₁, hUp₂⟩ :=
    deletionEndpointLabelLaw_of_commonAcceptedWeight μ labels₁ labels₂ U V g g zero_lt_one hr₀ zero_lt_one
      (div_nonneg hG hD.le) hδ hU hV hScale (fun i _ ↦ hg.integrable i ()) (fun i _ ↦ hg.integrable i ())
      (fun i _ ↦ ae_of_all _ (hg.nonneg i ())) (fun i _ ↦ ae_of_all _ (hg.nonneg i ()))
      (fun i _ ↦ hBound i) (fun i _ ↦ hBound i) hAccepted
  exact ⟨P₁, P₂, hS₁, hS₂, hEq₁, hEq₂,
    fun i ↦ by simpa only [mul_one] using hUp₁ i,
    fun i ↦ by simpa only [mul_one] using hUp₂ i⟩

end
end BoseEinstein
