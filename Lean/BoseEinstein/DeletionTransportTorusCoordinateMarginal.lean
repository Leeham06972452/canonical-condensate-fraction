import BoseEinstein.DeletionTransportRetainedConditional
import BoseEinstein.DeletionTransportGibbsCoordinateMarginal
import BoseEinstein.DeletionTransportNormalizeExterior

/-! # A coordinate marginal of the retained torus Gibbs law -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Classical

open private measurable_deletionRetainedPositionWeight from BoseEinstein.DeletionTransportRetainedConditional

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 650000 in
theorem deletionRetainedTorusCoordinateMarginal_sub_le
    (L : SideLength) (S : Finset I) (anchor : I → Torus L) (r s : ℝ) (hs : 0 ≤ s)
    (f : I → Torus L → ℝ) (y : {i // i ∉ S} → Torus L)
    (hf : ∀ i, Measurable (f i)) (hf₀ : ∀ i x, 0 ≤ f i x)
    (hSupp : ∀ i x, f i x ≠ 0 → torusDistance L (anchor i) x ≤ 6 * r)
    (i : S) {Q : Set (Torus L)} (hQ : MeasurableSet Q) {M : ℝ} {degree : ℕ} (hM : 0 ≤ M)
    (hSmall : M * ((degree : ℝ) * (4 * Real.pi * s ^ 3)) < 1) :
    let μ : Measure (Torus L) := volume
    let ρ := Measure.pi (fun _ : S ↦ μ)
    let bad x z := torusDistance L x z ≤ s
    let E := deletionTorusAnchorEdges L (fun a : S ↦ anchor a.val) r s
    let g := deletionRetainedPositionUnary S bad f y
    let K := deletionExteriorConditional ρ (deletionRetainedPositionWeight S bad f)
    let _ : DecidableRel bad := Classical.decRel _
    IsProbabilityMeasure (K y) →
    (∀ a : S, Integrable (g a) μ ∧ 0 < (∫ x, g a x ∂μ)) →
    (∀ᵐ x ∂μ, deletionNormalizedDensity μ (g i) x ≤ M) →
    (deletionIncidentEdges E i).card ≤ degree →
    |(∫ x in Q, deletionNormalizedDensity μ (g i) x ∂μ) - (K y).real {u | u i ∈ Q}| ≤
      M * ((degree : ℝ) * (4 * Real.pi * s ^ 3)) := by
  intro μ ρ bad E g K _ hK hg hUpper hDegree
  let F (a : S) := deletionNormalizedDensity μ (g a)
  let H x z := if bad x z then (0 : ℝ) else 1
  let W := deletionPositionGibbsWeight E F H
  let c := ∏ a : S, ∫ x, g a x ∂μ
  have hc : c ≠ 0 := (Finset.prod_pos (fun a _ ↦ (hg a).2)).ne'
  have hF₀ (a : S) (x : Torus L) : 0 ≤ F a x :=
    div_nonneg (indicator_nonneg (fun z _ ↦ hf₀ a z) x) (hg a).2.le
  have hFI (a : S) : Integrable (F a) μ := (hg a).1.div_const _
  have hF₁ (a : S) : (∫ x, F a x ∂μ) = 1 := by
    change (∫ x, g a x / (∫ z, g a z ∂μ) ∂μ) = 1
    rw [integral_div, div_self (hg a).2.ne']
  have hBad : MeasurableSet {z : Torus L × Torus L | bad z.1 z.2} :=
    measurableSet_le (continuous_torusDistance L).measurable measurable_const
  have hSym (x z : Torus L) : bad x z ↔ bad z x := by unfold bad; rw [torusDistance_comm]
  have hNoLoop (e : S × S) (he : e ∈ E) : e.1 ≠ e.2 :=
    ((mem_deletionTorusAnchorEdges L (fun a : S ↦ anchor a.val) r s e).mp he).1
  have hWraw (u : S → Torus L) : deletionRetainedPositionWeight S bad f (y, u) = c * W u := by
    rw [deletionRetainedPositionWeight_torusAnchorEdges L S anchor r s f y u hSupp]
    have hProd : (∏ a : S, F a (u a)) = (∏ a : S, g a (u a)) / c :=
      Finset.prod_div_distrib (fun a ↦ g a (u a)) (fun a ↦ ∫ x, g a x ∂μ)
    change ((∏ a : S, g a (u a)) * ∏ e ∈ E, H (u e.1) (u e.2)) = c *
      ((∏ a : S, F a (u a)) * ∏ e ∈ E, H (u e.1) (u e.2))
    rw [hProd, ← mul_assoc c, mul_comm c, div_mul_cancel₀ _ hc]
  have hH₀ (x z : Torus L) : 0 ≤ H x z := by unfold H; split <;> norm_num
  have hH₁ (x z : Torus L) : H x z ≤ 1 := by unfold H; split <;> norm_num
  have hW₀ (u : S → Torus L) : 0 ≤ W u := mul_nonneg (Finset.prod_nonneg fun a _ ↦ hF₀ a _)
    (Finset.prod_nonneg fun a _ ↦ hH₀ _ _)
  have hRaw := measurable_deletionRetainedPositionWeight S bad hBad f hf
  have hWMeas : Measurable W := by
    have h := (hRaw.comp (measurable_const.prodMk measurable_id : Measurable (fun u : S → Torus L ↦ (y, u)))).div_const c
    have hEq : W = fun u ↦ deletionRetainedPositionWeight S bad f (y, u) / c := by
      funext u
      rw [hWraw, mul_comm c, mul_div_cancel_right₀ _ hc]
    exact hEq ▸ h
  have hWI : Integrable W ρ := by
    apply (Integrable.fintype_prod_dep hFI).mono' hWMeas.aestronglyMeasurable
    filter_upwards with u
    rw [Real.norm_of_nonneg (hW₀ u)]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun a _ ↦ hF₀ a _)
      (Finset.prod_le_one₀ (fun a _ ↦ hH₀ _ _) (fun a _ ↦ hH₁ _ _))
  have hLaw : K y = ρ.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ W u)) := by
    unfold K
    rw [deletionExteriorConditional_apply ρ hRaw, funext hWraw]
    congr 1
    funext u
    rw [deletionNormalizedDensity_const_mul ρ W hc]
  have hZ : 0 < ∫ u, W u ∂ρ := by
    have hFull := measure_univ (μ := K y)
    rw [hLaw] at hFull
    refine lt_of_le_of_ne (integral_nonneg hW₀) (Ne.symm fun hz ↦ ?_)
    simp [deletionNormalizedDensity, hz] at hFull
  rw [hLaw, abs_sub_comm]
  exact deletionGibbsCoordinateMarginal_sub_le μ E F bad i hQ hBad hSym hNoLoop (hFI i)
    (ae_of_all _ (hF₀ i)) (hF₁ i) hM hUpper (by positivity)
    (fun z ↦ by
      change (volume : Measure (Torus L)).real {x | torusDistance L x z ≤ s} ≤ _
      simp_rw [torusDistance_comm L _ z]
      exact volume_deletionTorusExclusionBall_le L z hs) hDegree hSmall hW₀ hWI hZ

end
end BoseEinstein
