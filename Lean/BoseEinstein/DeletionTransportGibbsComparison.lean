import BoseEinstein.DeletionTransportGibbsOverlap

/-!
# The three partition comparisons for the deletion-transport overlap

The hard exclusions are unchanged by either tilt. Removing edges increases
the base weight and its section integrals. On the original support, the ratio
of tilted to original pointwise weights is independent of the deleted edges.
-/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

private theorem deletionFraction_le {a a' z z' θ : ℝ} (ha : 0 ≤ a) (haa' : a ≤ a')
    (hz' : 0 < z') (hθ : 0 < θ) (hz : θ * z' ≤ z) :
    a / z ≤ θ⁻¹ * (a' / z') := by
  calc
    _ ≤ a' / z := div_le_div_of_nonneg_right haa' ((mul_pos hθ hz').le.trans hz)
    _ ≤ a' / (θ * z') := div_le_div_of_nonneg_left (ha.trans haa') (mul_pos hθ hz') hz
    _ = _ := by field_simp

variable {J X : Type*} {V : J → Type*} [Fintype J] [∀ j, Fintype (V j)]

/-- Deleting edges increases the unnormalized Gibbs weight. -/
theorem deletionGibbsWeight_le_separated
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (hf : ∀ j a x, 0 ≤ f j a x)
    (hH : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1) (u : (j : J) → V j → X) :
    deletionGibbsWeight E f H u ≤ deletionSeparatedGibbsWeight E f H u := by
  rw [deletionGibbsWeight_eq_separated_mul_removed]
  apply mul_le_of_le_one_right
  · exact mul_nonneg (Finset.prod_nonneg fun a _ ↦ hf a.1 a.2 _) (Finset.prod_nonneg fun _ _ ↦ (hH _ _).1)
  · exact Finset.prod_le_one₀ (fun _ _ ↦ (hH _ _).1) (fun _ _ ↦ (hH _ _).2)

variable [DecidableEq J] [MeasurableSpace X]

omit [Fintype J] [∀ j, Fintype (V j)] in
private theorem deletionSectionPartition_mono
    (μ : (j : J) → Measure (V j → X)) (S : Finset J) (u : (j : J) → V j → X)
    {F F' : ((j : J) → V j → X) → ℝ} (hFF' : ∀ v, F v ≤ F' v)
    (hInt : Integrable (fun v ↦ F (deletionSectionUpdate S u v)) (Measure.pi fun j : S ↦ μ j))
    (hInt' : Integrable (fun v ↦ F' (deletionSectionUpdate S u v)) (Measure.pi fun j : S ↦ μ j)) :
    deletionSectionPartition μ S F u ≤ deletionSectionPartition μ S F' u :=
  integral_mono hInt hInt' fun v ↦ hFF' (deletionSectionUpdate S u v)

omit [Fintype J] [∀ j, Fintype (V j)] in
private theorem deletionSectionLikelihood_le
    (μ : (j : J) → Measure (V j → X)) (S : Finset J) (u : (j : J) → V j → X)
    {F F' G G' : ((j : J) → V j → X) → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hF : 0 ≤ deletionSectionPartition μ S F u)
    (hMono : deletionSectionPartition μ S F u ≤ deletionSectionPartition μ S F' u)
    (hG' : 0 < deletionSectionPartition μ S G' u)
    (hPart : θ * deletionSectionPartition μ S G' u ≤ deletionSectionPartition μ S G u)
    (hRatio : G u / F u = G' u / F' u) (hRat₀ : 0 ≤ G' u / F' u) :
    deletionSectionLikelihood μ S F G u ≤ θ⁻¹ * deletionSectionLikelihood μ S F' G' u := by
  unfold deletionSectionLikelihood
  rw [hRatio, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (deletionFraction_le hF hMono hG' hθ hPart) hRat₀

/-- The overlap of the two conditional updates after retaining the original
edges is bounded by the overlap after deleting the cross-block edges, with
three partition penalties. The section hypotheses apply at configurations
in the support of the original Gibbs weight. -/
theorem deletionGibbsOverlapIntegrand_le
    (μ : (j : J) → Measure (V j → X)) (A B : Finset J)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hf : ∀ j a x, 0 ≤ f j a x) (hg₁ : ∀ j a x, 0 ≤ g₁ j a x) (hg₂ : ∀ j a x, 0 ≤ g₂ j a x)
    (hH : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1) (u : (j : J) → V j → X) :
    let F := deletionGibbsWeight E f H
    let F' := deletionSeparatedGibbsWeight E f H
    let G₁ := deletionGibbsWeight E g₁ H
    let G₁' := deletionSeparatedGibbsWeight E g₁ H
    let G₂ := deletionGibbsWeight E g₂ H
    let G₂' := deletionSeparatedGibbsWeight E g₂ H
    (0 < ∫ x, F' x ∂Measure.pi μ) →
    (θ * (∫ x, F' x ∂Measure.pi μ) ≤ ∫ x, F x ∂Measure.pi μ) →
    (F u ≠ 0 → ∀ S ∈ ({A, B} : Finset (Finset J)),
      Integrable (fun v ↦ F (deletionSectionUpdate S u v)) (Measure.pi fun j : S ↦ μ j) ∧
      Integrable (fun v ↦ F' (deletionSectionUpdate S u v)) (Measure.pi fun j : S ↦ μ j)) →
    (F u ≠ 0 → 0 < deletionSectionPartition μ A G₁' u ∧
      θ * deletionSectionPartition μ A G₁' u ≤ deletionSectionPartition μ A G₁ u) →
    (F u ≠ 0 → 0 < deletionSectionPartition μ B G₂' u ∧
      θ * deletionSectionPartition μ B G₂' u ≤ deletionSectionPartition μ B G₂ u) →
    deletionGibbsOverlapIntegrand μ A B F G₁ G₂ u ≤
      (θ⁻¹) ^ 3 * deletionGibbsOverlapIntegrand μ A B F' G₁' G₂' u := by
  intro F F' G₁ G₁' G₂ G₂' hZ' hZ hInt hZ₁ hZ₂
  have hNonneg (I : Finset ((Σ j, V j) × (Σ j, V j))) (w : (j : J) → V j → X → ℝ)
      (hw : ∀ j a x, 0 ≤ w j a x) (v : (j : J) → V j → X) :
      0 ≤ deletionGibbsWeight I w H v :=
    mul_nonneg (Finset.prod_nonneg fun a _ ↦ hw a.1 a.2 _) (Finset.prod_nonneg fun _ _ ↦ (hH _ _).1)
  have hF₀ : ∀ v, 0 ≤ F v := hNonneg E f hf
  have hF'₀ : ∀ v, 0 ≤ F' v := hNonneg (deletionSeparatedEdges E) f hf
  have hPoint : ∀ v, F v ≤ F' v := deletionGibbsWeight_le_separated E f H hf hH
  have hDens : deletionNormalizedDensity (Measure.pi μ) F u ≤
      θ⁻¹ * deletionNormalizedDensity (Measure.pi μ) F' u :=
    deletionFraction_le (hF₀ u) (hPoint u) hZ' hθ hZ
  have hDens₀ : 0 ≤ deletionNormalizedDensity (Measure.pi μ) F u :=
    div_nonneg (hF₀ u) (integral_nonneg hF₀)
  have hL₀ (S : Finset J) {P Q : ((j : J) → V j → X) → ℝ}
      (hP : ∀ v, 0 ≤ P v) (hQ : ∀ v, 0 ≤ Q v) :
      0 ≤ deletionSectionLikelihood μ S P Q u :=
    mul_nonneg (div_nonneg (integral_nonneg fun _ ↦ hP _) (integral_nonneg fun _ ↦ hQ _))
      (div_nonneg (hQ u) (hP u))
  rw [deletionGibbsOverlapIntegrand, deletionGibbsOverlapIntegrand]
  by_cases hu : F u = 0
  · rw [show deletionNormalizedDensity (Measure.pi μ) F u = 0 by simp [deletionNormalizedDensity, hu],
      zero_mul, zero_mul]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hθ.le) _)
      (mul_nonneg (mul_nonneg (div_nonneg (hF'₀ u) hZ'.le)
        (hL₀ A hF'₀ (hNonneg (deletionSeparatedEdges E) g₁ hg₁)))
      (hL₀ B hF'₀ (hNonneg (deletionSeparatedEdges E) g₂ hg₂)))
  · have hIntA := hInt hu A (by simp)
    have hIntB := hInt hu B (by simp)
    have hLikelihood (S : Finset J) (g : (j : J) → V j → X → ℝ)
        (hg : ∀ j a x, 0 ≤ g j a x)
        (hMono : deletionSectionPartition μ S F u ≤ deletionSectionPartition μ S F' u)
        (hPart : 0 < deletionSectionPartition μ S (deletionSeparatedGibbsWeight E g H) u ∧
          θ * deletionSectionPartition μ S (deletionSeparatedGibbsWeight E g H) u ≤
            deletionSectionPartition μ S (deletionGibbsWeight E g H) u) :
        deletionSectionLikelihood μ S F (deletionGibbsWeight E g H) u ≤
          θ⁻¹ * deletionSectionLikelihood μ S F' (deletionSeparatedGibbsWeight E g H) u :=
      deletionSectionLikelihood_le μ S u hθ (integral_nonneg fun _ ↦ hF₀ _)
        hMono hPart.1 hPart.2 (deletionGibbsWeight_div_eq_separated E f g H u hu)
        (div_nonneg (hNonneg (deletionSeparatedEdges E) g hg u) (hF'₀ u))
    have hL₁ := hLikelihood A g₁ hg₁ (deletionSectionPartition_mono μ A u hPoint hIntA.1 hIntA.2) (hZ₁ hu)
    have hL₂ := hLikelihood B g₂ hg₂ (deletionSectionPartition_mono μ B u hPoint hIntB.1 hIntB.2) (hZ₂ hu)
    have hL₁₀ := hL₀ A hF₀ (hNonneg E g₁ hg₁)
    have hL₂₀ := hL₀ B hF₀ (hNonneg E g₂ hg₂)
    calc
      _ ≤ (θ⁻¹ * deletionNormalizedDensity (Measure.pi μ) F' u) *
          (θ⁻¹ * deletionSectionLikelihood μ A F' G₁' u) *
          (θ⁻¹ * deletionSectionLikelihood μ B F' G₂' u) :=
        mul_le_mul_of_nonneg (mul_le_mul_of_nonneg hDens hL₁ hDens₀ (hL₁₀.trans hL₁)) hL₂
          (mul_nonneg hDens₀ hL₁₀) (hL₂₀.trans hL₂)
      _ = _ := by ring

end
end BoseEinstein
