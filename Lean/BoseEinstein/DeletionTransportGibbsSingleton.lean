import BoseEinstein.DeletionTransportGibbsSecondMoment

/-! # The overlap data for a common singleton block -/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

variable {J X : Type*} {V : J → Type*} [Fintype J] [∀ j, Fintype (V j)] [MeasurableSpace X]

omit [Fintype J] [MeasurableSpace X] in
/-- The common exclusion factors preserve pointwise unary domination. -/
theorem deletionGibbsBlockWeight_le_of_dom
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (hH : ∀ x y, 0 ≤ H x y) (j : J) (u : V j → X)
    (hg₀ : ∀ a x, 0 ≤ g j a x) {G : ℝ} (hDom : ∀ a x, g j a x ≤ G * f j a x) :
    deletionGibbsBlockWeight E g H j u ≤ G ^ Fintype.card (V j) * deletionGibbsBlockWeight E f H j u := by
  unfold deletionGibbsBlockWeight
  calc
    _ ≤ (∏ a, G * f j a (u a)) * ∏ e ∈ deletionBlockEdges E j, H (u e.1) (u e.2) :=
      mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun a _ ↦ hg₀ a _) (fun a _ ↦ hDom a _))
        (Finset.prod_nonneg fun _ _ ↦ hH _ _)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]

omit [Fintype J] [MeasurableSpace X] in
theorem deletionGibbsBlockWeight_eq_unaryProd_of_subsingleton
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (hNoLoop : ∀ e ∈ E, e.1 ≠ e.2) (j : J) [Subsingleton (V j)]
    (u : V j → X) : deletionGibbsBlockWeight E f H j u = ∏ a, f j a (u a) := by
  classical
  have h : deletionBlockEdges E j = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    unfold deletionBlockEdges at ha
    have hEq : (⟨j,a.1⟩ : Σ j, V j) = ⟨j,a.2⟩ := congrArg (Sigma.mk j) (Subsingleton.elim a.1 a.2)
    exact hNoLoop _ (Finset.mem_filter.mp ha).2 hEq
  simp [deletionGibbsBlockWeight, h]

omit [Fintype J] in
/-- A common singleton has no internal exclusion. Normalized individual
densities give its block normalizer one and a uniform tilt bound. -/
theorem deletionGibbsBlockWeight_singleton
    (μ : Measure X) [SigmaFinite μ] (E : Finset ((Σ j, V j) × (Σ j, V j)))
    (f g : (j : J) → V j → X → ℝ) (H : X → X → ℝ) (hNoLoop : ∀ e ∈ E, e.1 ≠ e.2)
    (j : J) [Subsingleton (V j)] (hg : ∀ a, Integrable (g j a) μ)
    (hNorm : ∀ a, (∫ x, g j a x ∂μ) = 1) (hf₀ : ∀ a x, 0 ≤ f j a x)
    (hg₀ : ∀ a x, 0 ≤ g j a x) {G : ℝ} (hG : 1 ≤ G)
    (hDom : ∀ a x, g j a x ≤ G * f j a x) :
    let μj := Measure.pi (fun _ : V j ↦ μ)
    let Q := deletionGibbsBlockWeight E g H j
    let P := deletionGibbsBlockWeight E f H j
    Integrable Q μj ∧ (∫ u, Q u ∂μj) = 1 ∧ ∀ u, Q u ≤ G * P u := by
  intro μj Q P
  have hQ : Q = fun u ↦ ∏ a, g j a (u a) :=
    funext (deletionGibbsBlockWeight_eq_unaryProd_of_subsingleton E g H hNoLoop j)
  have hP : P = fun u ↦ ∏ a, f j a (u a) :=
    funext (deletionGibbsBlockWeight_eq_unaryProd_of_subsingleton E f H hNoLoop j)
  rw [hQ, hP]
  refine ⟨Integrable.fintype_prod_dep hg, ?_, fun u ↦ ?_⟩
  · rw [integral_fintype_prod_eq_prod]
    simp [hNorm]
  · have hCard : Fintype.card (V j) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    calc
      _ ≤ ∏ a, G * f j a (u a) :=
        Finset.prod_le_prod₀ (fun a _ ↦ hg₀ a (u a)) (fun a _ ↦ hDom a (u a))
      _ = G ^ Fintype.card (V j) * ∏ a, f j a (u a) := by rw [Finset.prod_mul_distrib]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [pow_one] using (pow_le_pow_right₀ hG hCard)) (Finset.prod_nonneg fun a _ ↦ hf₀ a _)

/-- The common singleton overlap is integrable because both normalized
likelihoods are bounded by their unary domination constant. -/
theorem integrable_deletionBlockOverlapIntegrand_unit
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) {P Q₁ Q₂ : Y → ℝ} {G : ℝ}
    (hP : Integrable P ν) (hMP : Measurable P) (hM₁ : Measurable Q₁) (hM₂ : Measurable Q₂)
    (hP₀ : ∀ u, 0 ≤ P u) (hQ₁₀ : ∀ u, 0 ≤ Q₁ u) (hQ₂₀ : ∀ u, 0 ≤ Q₂ u) (hG : 0 ≤ G)
    (hZP : (∫ u, P u ∂ν) = 1) (hZ₁ : (∫ u, Q₁ u ∂ν) = 1) (hZ₂ : (∫ u, Q₂ u ∂ν) = 1)
    (hDom₁ : ∀ u, Q₁ u ≤ G * P u) (hDom₂ : ∀ u, Q₂ u ≤ G * P u) :
    Integrable (deletionBlockOverlapIntegrand ν P Q₁ Q₂) ν := by
  have hEq (u : Y) : deletionBlockOverlapIntegrand ν P Q₁ Q₂ u =
      P u * (Q₁ u / P u) * (Q₂ u / P u) := by
    simp [deletionBlockOverlapIntegrand, deletionNormalizedDensity, deletionConditionalLikelihood, hZP, hZ₁, hZ₂]
  have hRatio (Q : Y → ℝ) (hDom : ∀ u, Q u ≤ G * P u) (u : Y) : Q u / P u ≤ G := by
    by_cases hu : P u = 0
    · simpa [hu] using hG
    · exact (div_le_iff₀ (lt_of_le_of_ne (hP₀ u) (Ne.symm hu))).mpr (hDom u)
  have hMeas : Measurable (deletionBlockOverlapIntegrand ν P Q₁ Q₂) := by
    rw [funext hEq]
    exact (hMP.mul (hM₁.div hMP)).mul (hM₂.div hMP)
  refine (hP.const_mul (G ^ 2)).mono' hMeas.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  have hR₁ := div_nonneg (hQ₁₀ u) (hP₀ u)
  have hR₂ := div_nonneg (hQ₂₀ u) (hP₀ u)
  rw [hEq, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hP₀ u) hR₁) hR₂)]
  calc
    _ ≤ P u * G * G := mul_le_mul_of_nonneg
      (mul_le_mul_of_nonneg_left (hRatio Q₁ hDom₁ u) (hP₀ u)) (hRatio Q₂ hDom₂ u)
      (mul_nonneg (hP₀ u) hR₁) hG
    _ = _ := by ring

end
end BoseEinstein
