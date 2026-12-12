import BoseEinstein.DeletionTransportGibbsComparison

/-!
# The Gibbs overlap bound for two resamplings

The exclusive blocks have only one likelihood, with mean one. A shared
block contributes a supremum bound for one likelihood and the mean of the
other. The count of cross-block exclusions and the count of shared blocks
then give the encounter exponent.
-/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

private theorem deletionBlockOverlapIntegrand_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g₁ g₂ : X → ℝ} (hf : ∀ u, 0 ≤ f u) (hg₁ : ∀ u, 0 ≤ g₁ u)
    (hg₂ : ∀ u, 0 ≤ g₂ u) (u : X) :
    0 ≤ deletionBlockOverlapIntegrand μ f g₁ g₂ u := by
  have hL (g : X → ℝ) (hg : ∀ u, 0 ≤ g u) :
      0 ≤ deletionConditionalLikelihood μ f g u :=
    mul_nonneg (div_nonneg (integral_nonneg hf) (integral_nonneg hg)) (div_nonneg (hg u) (hf u))
  exact mul_nonneg (mul_nonneg (div_nonneg (hf u) (integral_nonneg hf)) (hL _ hg₁)) (hL _ hg₂)

private theorem deletionBlockOverlapIntegrand_self_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ} (hf : (∫ u, f u ∂μ) ≠ 0)
    (hg : (∫ u, g u ∂μ) ≠ 0) (hSupport : ∀ᵐ u ∂μ, f u = 0 → g u = 0) :
    (∫ u, deletionBlockOverlapIntegrand μ f g f u ∂μ) = 1 := by
  rw [← integral_deletionConditionalLikelihood_mul_density hf hg hSupport]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : f u = 0
  · simp [deletionBlockOverlapIntegrand, deletionNormalizedDensity, hu]
  · simp [deletionBlockOverlapIntegrand, deletionConditionalLikelihood, hf, hu]

private theorem deletionBlockOverlapIntegrand_self_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ} (hf : (∫ u, f u ∂μ) ≠ 0)
    (hg : (∫ u, g u ∂μ) ≠ 0) (hSupport : ∀ᵐ u ∂μ, f u = 0 → g u = 0) :
    (∫ u, deletionBlockOverlapIntegrand μ f f g u ∂μ) = 1 := by
  rw [← deletionBlockOverlapIntegrand_self_right μ hf hg hSupport]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by unfold deletionBlockOverlapIntegrand; ring)

private theorem deletionBlockOverlapIntegrand_shared_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g₁ g₂ : X → ℝ} {K : ℝ}
    (hf : 0 < ∫ u, f u ∂μ) (hg₁ : 0 < ∫ u, g₁ u ∂μ)
    (hInt₁ : Integrable g₁ μ) (hg₁₀ : ∀ u, 0 ≤ g₁ u) (hSupport₁ : ∀ᵐ u ∂μ, f u = 0 → g₁ u = 0)
    (hInt : Integrable (deletionBlockOverlapIntegrand μ f g₁ g₂) μ)
    (hBound : ∀ᵐ u ∂μ, deletionConditionalLikelihood μ f g₂ u ≤ K) :
    (∫ u, deletionBlockOverlapIntegrand μ f g₁ g₂ u ∂μ) ≤ K := by
  have hInt' : Integrable (fun u ↦ K * deletionNormalizedDensity μ g₁ u) μ :=
    (hInt₁.div_const _).const_mul K
  calc
    _ ≤ ∫ u, K * deletionNormalizedDensity μ g₁ u ∂μ := by
      apply integral_mono_ae hInt hInt'
      filter_upwards [hSupport₁, hBound] with u hu huBound
      unfold deletionBlockOverlapIntegrand
      rw [deletionNormalizedDensity_mul_likelihood hf.ne' hg₁.ne' hu, mul_comm K]
      exact mul_le_mul_of_nonneg_left huBound (div_nonneg (hg₁₀ u) hg₁.le)
    _ = K := by rw [integral_const_mul, deletionNormalizedDensity_integral hg₁.ne', mul_one]

variable {J X : Type*} {V : J → Type*} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (V j)] [MeasurableSpace X]

/-- The overlap pays a cost on the common blocks with two changed weights.
A common initial label with unchanged weight can be left out of this set,
even though both updates include its block. -/
theorem integral_deletionGibbsOverlapIntegrand_separated_le
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)] (A B C : Finset J)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) {K : ℝ}
    (h₁ : ∀ j ∉ A, g₁ j = f j) (h₂ : ∀ j ∉ B, g₂ j = f j)
    (hC : ∀ j ∈ A ∩ B, j ∉ C → g₁ j = f j ∨ g₂ j = f j) :
    let F := deletionGibbsBlockWeight E f H
    let G₁ := deletionGibbsBlockWeight E g₁ H
    let G₂ := deletionGibbsBlockWeight E g₂ H
    (∀ j u, 0 ≤ F j u) → (∀ j u, 0 ≤ G₁ j u) → (∀ j u, 0 ≤ G₂ j u) →
    (∀ j, 0 < ∫ u, F j u ∂μ j) → (∀ j, 0 < ∫ u, G₁ j u ∂μ j) →
    (∀ j, 0 < ∫ u, G₂ j u ∂μ j) →
    (∀ j, ∀ᵐ u ∂μ j, F j u = 0 → G₁ j u = 0 ∧ G₂ j u = 0) →
    (∀ j ∈ C, Integrable (G₁ j) (μ j) ∧
      Integrable (deletionBlockOverlapIntegrand (μ j) (F j) (G₁ j) (G₂ j)) (μ j) ∧
      (∀ᵐ u ∂μ j, deletionConditionalLikelihood (μ j) (F j) (G₂ j) u ≤ K)) →
    (∫ u, deletionGibbsOverlapIntegrand μ A B
        (deletionSeparatedGibbsWeight E f H) (deletionSeparatedGibbsWeight E g₁ H)
        (deletionSeparatedGibbsWeight E g₂ H) u ∂Measure.pi μ) ≤ K ^ C.card := by
  intro F G₁ G₂ hF hG₁ hG₂ hZF hZG₁ hZG₂ hSupp hShared
  rw [integral_deletionGibbsOverlapIntegrand_separated μ A B E f g₁ g₂ H
    (fun j hj a ↦ congrFun (h₁ j hj) a) (fun j hj a ↦ congrFun (h₂ j hj) a) (fun j ↦ (hZF j).ne')]
  change (∏ j, ∫ u, deletionBlockOverlapIntegrand (μ j) (F j) (G₁ j) (G₂ j) u ∂μ j) ≤ _
  calc
    _ ≤ ∏ j, if j ∈ C then K else 1 := by
      apply Finset.prod_le_prod₀
        (fun j _ ↦ integral_nonneg (deletionBlockOverlapIntegrand_nonneg (μ j) (hF j) (hG₁ j) (hG₂ j)))
      intro j _
      have hSupp₁ : ∀ᵐ u ∂μ j, F j u = 0 → G₁ j u = 0 :=
        (hSupp j).mono fun _ hu hz ↦ (hu hz).1
      have hSupp₂ : ∀ᵐ u ∂μ j, F j u = 0 → G₂ j u = 0 :=
        (hSupp j).mono fun _ hu hz ↦ (hu hz).2
      by_cases hj : j ∈ C
      · rw [ite_eq_left hj]
        obtain ⟨hInt₁, hInt, hBound⟩ := hShared j hj
        exact deletionBlockOverlapIntegrand_shared_le (μ j) (hZF j) (hZG₁ j) hInt₁ (hG₁ j) hSupp₁ hInt hBound
      · rw [ite_eq_right hj]
        have hEq (g : (j : J) → V j → X → ℝ) (h : g j = f j) :
            deletionGibbsBlockWeight E g H j = F j := by
          funext u
          dsimp only [F]
          unfold deletionGibbsBlockWeight
          rw [h]
        have hUnchanged : g₁ j = f j ∨ g₂ j = f j := by
          by_cases hjA : j ∈ A
          · by_cases hjB : j ∈ B
            · exact hC j (Finset.mem_inter.mpr ⟨hjA, hjB⟩) hj
            · exact Or.inr (h₂ j hjB)
          · exact Or.inl (h₁ j hjA)
        rcases hUnchanged with h | h
        · have hEq : G₁ j = F j := hEq g₁ h
          rw [hEq, deletionBlockOverlapIntegrand_self_left (μ j) (hZF j).ne' (hZG₂ j).ne' hSupp₂]
        · have hEq : G₂ j = F j := hEq g₂ h
          rw [hEq, deletionBlockOverlapIntegrand_self_right (μ j) (hZF j).ne' (hZG₁ j).ne' hSupp₁]
    _ = K ^ C.card := by
      have hFilter : (Finset.univ.filter fun j ↦ j ∈ C) = C := by ext; simp
      rw [← Finset.prod_filter, hFilter, Finset.prod_const]

/-- Apply the three normalizer comparisons and the independent-block bound
to the original finite Gibbs overlap. The assumptions on section integrals
are needed on the original support, where the conditional ratios are used. -/
theorem integral_deletionGibbsOverlapIntegrand_le
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)] (A B C : Finset J)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) {ε G : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) (hG : 0 ≤ G)
    {I : ℕ} (hD : (deletionCrossBlockEdges E).card ≤ 2 * I) (hk : C.card ≤ I)
    (hf : ∀ j a x, 0 ≤ f j a x) (hg₁ : ∀ j a x, 0 ≤ g₁ j a x) (hg₂ : ∀ j a x, 0 ≤ g₂ j a x)
    (hH : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1)
    (h₁ : ∀ j ∉ A, g₁ j = f j) (h₂ : ∀ j ∉ B, g₂ j = f j)
    (hC : ∀ j ∈ A ∩ B, j ∉ C → g₁ j = f j ∨ g₂ j = f j) :
    let θ := (1 - ε) ^ (deletionCrossBlockEdges E).card
    let F := deletionGibbsWeight E f H
    let F' := deletionSeparatedGibbsWeight E f H
    let G₁ := deletionGibbsWeight E g₁ H
    let G₁' := deletionSeparatedGibbsWeight E g₁ H
    let G₂ := deletionGibbsWeight E g₂ H
    let G₂' := deletionSeparatedGibbsWeight E g₂ H
    let P := deletionGibbsBlockWeight E f H
    let Q₁ := deletionGibbsBlockWeight E g₁ H
    let Q₂ := deletionGibbsBlockWeight E g₂ H
    (θ * (∫ x, F' x ∂Measure.pi μ) ≤ ∫ x, F x ∂Measure.pi μ) →
    (∀ᵐ u ∂Measure.pi μ, F u ≠ 0 →
      (∀ S ∈ ({A, B} : Finset (Finset J)),
        Integrable (fun v ↦ F (deletionSectionUpdate S u v)) (Measure.pi fun j : S ↦ μ j) ∧
        Integrable (fun v ↦ F' (deletionSectionUpdate S u v)) (Measure.pi fun j : S ↦ μ j)) ∧
      (0 < deletionSectionPartition μ A G₁' u ∧
        θ * deletionSectionPartition μ A G₁' u ≤ deletionSectionPartition μ A G₁ u) ∧
      (0 < deletionSectionPartition μ B G₂' u ∧
        θ * deletionSectionPartition μ B G₂' u ≤ deletionSectionPartition μ B G₂ u)) →
    Integrable (deletionGibbsOverlapIntegrand μ A B F G₁ G₂) (Measure.pi μ) →
    Integrable (deletionGibbsOverlapIntegrand μ A B F' G₁' G₂') (Measure.pi μ) →
    (∀ j, 0 < ∫ u, P j u ∂μ j) → (∀ j, 0 < ∫ u, Q₁ j u ∂μ j) →
    (∀ j, 0 < ∫ u, Q₂ j u ∂μ j) →
    (∀ j, ∀ᵐ u ∂μ j, P j u = 0 → Q₁ j u = 0 ∧ Q₂ j u = 0) →
    (∀ j ∈ C, Integrable (Q₁ j) (μ j) ∧
      Integrable (deletionBlockOverlapIntegrand (μ j) (P j) (Q₁ j) (Q₂ j)) (μ j) ∧
      (1 - ε) * (∫ u, P j u ∂μ j) ≤ (∫ u, Q₂ j u ∂μ j) ∧
      (∀ᵐ u ∂μ j, Q₂ j u ≤ G * P j u)) →
    (∫ u, deletionGibbsOverlapIntegrand μ A B F G₁ G₂ u ∂Measure.pi μ) ≤
      Real.exp (14 * ε * (I : ℝ)) * G ^ C.card := by
  intro θ F F' G₁ G₁' G₂ G₂' P Q₁ Q₂ hZ hSections hInt hInt' hZP hZQ₁ hZQ₂ hSupp hShared
  have hθ : 0 < θ := pow_pos (by linarith) _
  have hZ' : 0 < ∫ u, F' u ∂Measure.pi μ := by
    dsimp only [F']
    rw [deletionSeparatedGibbs_partition_eq_prod]
    exact Finset.prod_pos (fun j _ ↦ hZP j)
  have hBlock (w : (j : J) → V j → X → ℝ) (hw : ∀ j a x, 0 ≤ w j a x) (j : J) (u : V j → X) :
      0 ≤ deletionGibbsBlockWeight E w H j u :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hw _ _ _) (Finset.prod_nonneg fun _ _ ↦ (hH _ _).1)
  have hPoint : ∀ᵐ u ∂Measure.pi μ, deletionGibbsOverlapIntegrand μ A B F G₁ G₂ u ≤
      (θ⁻¹) ^ 3 * deletionGibbsOverlapIntegrand μ A B F' G₁' G₂' u := by
    filter_upwards [hSections] with u hu
    exact deletionGibbsOverlapIntegrand_le μ A B E f g₁ g₂ H hθ hf hg₁ hg₂ hH u hZ' hZ
      (fun hz ↦ (hu hz).1) (fun hz ↦ (hu hz).2.1) (fun hz ↦ (hu hz).2.2)
  have hSeparated :
      (∫ u, deletionGibbsOverlapIntegrand μ A B F' G₁' G₂' u ∂Measure.pi μ) ≤
        (G / (1 - ε)) ^ C.card := by
    apply integral_deletionGibbsOverlapIntegrand_separated_le μ A B C E f g₁ g₂ H h₁ h₂ hC
      (hBlock f hf) (hBlock g₁ hg₁) (hBlock g₂ hg₂) hZP hZQ₁ hZQ₂ hSupp
    intro j hj
    obtain ⟨hi₁, hi, hn, hU⟩ := hShared j hj
    refine ⟨hi₁, hi, ?_⟩
    filter_upwards [hU] with u hu
    exact deletionConditionalLikelihood_le hG (by linarith) (hBlock f hf j u) (hZP j).le (hZQ₂ j) hn hu
  calc
    _ ≤ ∫ u, (θ⁻¹) ^ 3 * deletionGibbsOverlapIntegrand μ A B F' G₁' G₂' u ∂Measure.pi μ :=
      integral_mono_ae hInt (hInt'.const_mul _) hPoint
    _ = (θ⁻¹) ^ 3 * ∫ u, deletionGibbsOverlapIntegrand μ A B F' G₁' G₂' u ∂Measure.pi μ :=
      integral_const_mul _ _
    _ ≤ (θ⁻¹) ^ 3 * (G / (1 - ε)) ^ C.card :=
      mul_le_mul_of_nonneg_left hSeparated (pow_nonneg (inv_nonneg.mpr hθ.le) _)
    _ ≤ _ := by
      simpa only [θ, inv_pow, ← pow_mul, Nat.mul_comm (deletionCrossBlockEdges E).card 3] using
        deletionOverlap_penalty_le hε₀ hε₁ hG hD hk

end
end BoseEinstein
