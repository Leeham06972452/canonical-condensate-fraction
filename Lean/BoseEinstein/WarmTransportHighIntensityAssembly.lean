import BoseEinstein.WarmTransportDeletionBudget

/-! # Terminal variation with an explicit common intensity cutoff -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

open private isFiniteMeasure_warmTransportAcceptedStratum
  from BoseEinstein.WarmTransportSigmaDeletionComparison

variable {J Y : Type*} {E D : J → Type*}
  [Fintype J] [MeasurableSpace Y] [∀ j, MeasurableSpace (E j)] [∀ j, MeasurableSpace (D j)]

set_option maxHeartbeats 1800000 in
/-- The common lower cutoff on the unary intensities is enough for the
terminal estimate. The original held probability of missing the cutoff
is controlled by the same two unary deviations used in the comparison. -/
theorem warmTransportTwoEndpoint_totalVariation_le_of_highIntensity
    (P reserve : Bool → Measure Y) [∀ b, IsFiniteMeasure (P b)]
    (w : J → ℝ≥0) (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)]
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)]
    (A : ∀ j, Set (E j × D j)) (hA : ∀ j, MeasurableSet (A j))
    (H : Bool → ∀ j, Kernel (E j) Y) [∀ b j, IsFiniteKernel (H b j)]
    (L : Bool → ∀ j, Kernel (E j × D j) Y) [∀ b j, IsMarkovKernel (L b j)]
    (c : Bool → ∀ j, E j → ℝ) (hc : ∀ b j, Measurable (c b j)) (hc₀ : ∀ b j x, 0 ≤ c b j x)
    {bound : ℝ} (hcBound : ∀ b j x, c b j x ≤ bound)
    {e error clear route change : ℝ}
    (he : 0 < e) (he₁ : e ≤ 1) (hError : 0 < error)
    (hClear₀ : 0 ≤ clear) (hRoute₀ : 0 ≤ route) (hChange₀ : 0 ≤ change) :
    let t := min 1 error / 64
    let w' (j : J) := (w j : ℝ≥0∞)
    let μ := deletionSigmaEnvironment w' ν
    ∀ [IsProbabilityMeasure μ],
    let accept (x : Σ j, E j) := warmTransportRouteAcceptance (R x.1) (A x.1) x.2
    let a (b : Bool) (x : Σ j, E j) := (H b x.1 x.2).real univ
    let c' (b : Bool) (x : Σ j, E j) := c b x.1 x.2
    (∀ b, P b = (deletionSigmaKernel (H b) ∘ₘ μ) + reserve b) →
    (∀ b, reserve b univ ≤ ENNReal.ofReal t) →
    (∀ b, (∫ x, |a b x - e| ∂μ) ≤ t) → (∀ b, (∫ x, |c' b x - e| ∂μ) ≤ t) →
    (∫ x, 1 - accept x ∂μ) ≤ t →
    (∀ j, ∀ᵐ x ∂ν j, accept ⟨j, x⟩ = 0 ∨ accept ⟨j, x⟩ = 1) →
    (∀ b j, ∀ᵐ x ∂ν j, e / 2 ≤ c false j x → e / 2 ≤ c true j x → accept ⟨j, x⟩ = 1 →
      let C := warmTransportAcceptedReadout (R j) (A j) (L b j)
      let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout (R j) (A j) (hA j) (L b j)
      let _ : IsFiniteKernel (warmTransportIntensityKernel C (hc b j)) :=
        isFiniteKernel_warmTransportIntensityKernel C (hc b j) (hcBound b j)
      ((H b j x).toSignedMeasure - (warmTransportIntensityKernel C (hc b j) x).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c b j x)) →
    let G₀ (j : J) := ((((ν j).withDensity fun y ↦ ENNReal.ofReal (commonDeletionWeight e e (c false j y) (c true j y)))
      ⊗ₘ R j).restrict (A j))
    let _ : ∀ j, IsFiniteMeasure (G₀ j) := isFiniteMeasure_warmTransportAcceptedStratum ν R A he.le le_rfl
      (c false) (c true)
    (∀ j, ((L false j ∘ₘ G₀ j).toSignedMeasure - (L true j ∘ₘ G₀ j).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal change * G₀ j univ) →
    clear ≤ t → route ≤ t → change ≤ t →
    ((P false).toSignedMeasure - (P true).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal error := by
  intro t w' μ hμ accept a c' hP hReserve hHit hUnary hReject hBinary hLocal
    G₀ hG₀ hRoutes hClear hRoute hChange
  let G := warmTransportHighIntensity e (c' false) (c' true)
  have hcM (b : Bool) : Measurable (c' b) := measurable_deletionSigmaFamily (hc b)
  have haI (b : Bool) : Integrable (a b) μ := by
    let K := deletionSigmaKernel (H b)
    have hMeas : Measurable (a b) := (K.measurable_coe MeasurableSet.univ).ennreal_toReal
    refine Integrable.of_bound hMeas.aestronglyMeasurable K.bound.toReal (ae_of_all _ fun x ↦ ?_)
    change ‖(K x univ).toReal‖ ≤ K.bound.toReal
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono K.bound_lt_top.ne (K.measure_le_bound x univ)
  have hcI (b : Bool) : Integrable (c' b) μ := by
    refine Integrable.of_bound (hcM b).aestronglyMeasurable bound (ae_of_all _ fun x ↦ ?_)
    change ‖c b x.1 x.2‖ ≤ bound
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hc₀ b x.1 x.2)] using hcBound b x.1 x.2
  have hG : MeasurableSet G := measurableSet_warmTransportHighIntensity e (hcM false) (hcM true)
  have ht : 0 ≤ t := div_nonneg (le_min zero_le_one hError.le) (by norm_num)
  have hBad := warmTransportHighIntensity_badMass_le μ he (hcM false) (hcM true)
    (hcI false) (hcI true) (hUnary false) (hUnary true)
  have h := warmTransportTwoEndpoint_totalVariation_le P reserve w ν R A hA H L hG c hc hc₀ hcBound
    he.le le_rfl ht ht ht ht ENNReal.toReal_nonneg hClear₀ hRoute₀ hChange₀
    hP hReserve haI hcI hHit hUnary hReject le_rfl hBinary (fun b j ↦ by
      filter_upwards [hLocal b j] with x hx hxG hAccept
      exact hx hxG.1 hxG.2 hAccept) hRoutes
  exact h.trans (ENNReal.ofReal_le_ofReal (warmTransportTwoEndpoint_error_le ⟨he.le, he₁⟩ hError
    le_rfl le_rfl le_rfl le_rfl hClear hRoute hChange hBad hRoute₀))

end
end BoseEinstein
