import BoseEinstein.ShortProbePinnedDiagonalRoot

/-! The sparse bound for the root of a weighted free torus cycle. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

theorem lintegral_shortProbeDiagonalPinned_weightedPhase_le_of_exp_bound (L : SideLength)
    {t : ℝ} (ht : 0 < t) (field : ℝ) {D U : Set (Torus L)} (hD : MeasurableSet D)
    (hU : MeasurableSet U) (s : Time) (E : ℝ≥0∞)
    (hE : ∀ x ∈ U, (∫⁻ γ, ENNReal.ofReal (Real.exp
      (field * shortProbePinnedAction L t (D.indicator 1) γ))
        ∂freePinnedPathLaw (⟨1, L⟩ : Box) t (shortProbeDiagonalEndpoints L x)) ≤ E) :
    let H := freeTorusHeatKernel L t 0 0
    (∫⁻ x, H * ∫⁻ γ, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ s 0) *
      ENNReal.ofReal (Real.exp (field * shortProbePinnedAction L t (D.indicator 1) γ))
        ∂freePinnedPathLaw (⟨1, L⟩ : Box) t (shortProbeDiagonalEndpoints L x)) ≤ volume U * H * E := by
  intro H
  rw [lintegral_shortProbeDiagonalPinned_weightedPhase_eq_root L ht field hD hU s]
  calc
    _ ≤ ∫⁻ x, U.indicator (fun _ ↦ (H * E)) x := lintegral_mono fun x ↦ by
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx, one_mul]
        exact mul_le_mul' le_rfl (hE x hx)
      · simp [hx]
    _ = _ := by rw [lintegral_indicator_const hU, mul_comm (H * E), ← mul_assoc]

theorem shortProbePinnedAction_mul_indicator (L : SideLength) (t field : ℝ)
    (D : Set (Torus L)) (γ : ConfigurationPath 1 L) :
    shortProbePinnedAction L t (D.indicator (fun _ ↦ field)) γ =
      field * shortProbePinnedAction L t (D.indicator 1) γ := by
  have hIndicator (x : Torus L) : D.indicator (fun _ ↦ field) x = field * D.indicator 1 x := by
    by_cases hx : x ∈ D <;> simp [hx]
  unfold shortProbePinnedAction
  simp_rw [hIndicator]
  rw [integral_const_mul]
  ring

/-- The sparse geometric bound gives the unshifted thermal root factor
at any phase of the full-duration free diagonal torus path. -/
theorem lintegral_shortProbeDiagonalPinned_weightedPhase_le_of_sparse (L : SideLength)
    {field : ℝ} (hfield : 0 ≤ field) {D U : Set (Torus L)} (hD : MeasurableSet D)
    (hU : MeasurableSet U) (s : Time)
    {r K dim η : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hdim : 2 < dim)
    (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (M : ℝ≥0∞)
    (hMass : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, ENNReal.ofReal (D.indicator (fun _ ↦ field) (katoTorusProjection L z)) ≤
        M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ dim))
    (hSmall : (ENNReal.ofReal field + bridgeKatoGaussianConstant * M) *
      ENNReal.ofReal (4 * r ^ 2 * (1 + (dim / 2 - 1)⁻¹)) ≤ ENNReal.ofReal η)
    {t : ℝ} (ht : 0 < t) (htK : t ≤ 4 * K ^ 2) :
    let H := freeTorusHeatKernel L t 0 0
    (∫⁻ x, H * ∫⁻ γ, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ s 0) *
      ENNReal.ofReal (Real.exp (field * shortProbePinnedAction L t (D.indicator 1) γ))
        ∂freePinnedPathLaw (⟨1, L⟩ : Box) t (shortProbeDiagonalEndpoints L x)) ≤
      volume U * H * ENNReal.ofReal (1 + 2 * η) := by
  intro H
  apply lintegral_shortProbeDiagonalPinned_weightedPhase_le_of_exp_bound L ht field hD hU s
  intro x _
  have hf₀ (z : Torus L) : 0 ≤ D.indicator (fun _ ↦ field) z := by
    by_cases hz : z ∈ D <;> simp [hz, hfield]
  have hfC (z : Torus L) : D.indicator (fun _ ↦ field) z ≤ field := by
    by_cases hz : z ∈ D <;> simp [hz, hfield]
  have bound := lintegral_freePinnedPathLaw_exp_le_of_sparseAction L (measurable_const.indicator hD)
    hf₀ hfC hr hK hdim hη₀ (by linarith : η < 1) M hMass hSmall ht htK (shortProbeDiagonalEndpoints L x)
  simp_rw [shortProbePinnedAction_mul_indicator] at bound
  exact bound.trans (ENNReal.ofReal_le_ofReal (one_div_one_sub_le_one_add_two_mul hη₀ hη))

end
end BoseEinstein
