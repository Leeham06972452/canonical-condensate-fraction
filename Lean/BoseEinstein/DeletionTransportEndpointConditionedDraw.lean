import BoseEinstein.DeletionTransportAcceptedRouteWeights

/-! # Conditioning the actual site draw on its distinguished endpoint -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory
open scoped ENNReal Classical

noncomputable section

variable {J A : Type*} [Fintype J] [DecidableEq J]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The endpoint can be fixed before sampling any other sites. -/
def deletionConditionedSitePMF (draw : J → PMF A) (j₀ : J) (i : A) (j : J) : PMF A :=
  if j = j₀ then PMF.pure i else draw j

private theorem deletionConditionedSitePMF_mass (draw : J → PMF A) (j₀ : J) (i : A) (a : J → A) :
    deletionLabelAssignmentMass (fun j ↦ (deletionConditionedSitePMF draw j₀ i j).toMeasure) a =
      (if a j₀ = i then 1 else 0) *
        (∏ j ∈ Finset.univ.erase j₀, (draw j).toMeasure.real {a j}) := by
  simp only [deletionLabelAssignmentMass, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
  congr 1
  · by_cases h : i = a j₀ <;>
      simp [deletionConditionedSitePMF, PMF.toMeasure_pure, eq_comm, h]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [deletionConditionedSitePMF, (Finset.mem_erase.mp hj).1]

variable [Fintype A]

/-- The finite sum for physical label assignments disintegrates exactly
as sampling the endpoint PMF followed by the conditioned site draws. -/
theorem deletionLabelAssignmentMass_conditionedEndpoint {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (draw : J → PMF A) (j₀ : J) (F : (J → A) → V) :
    (∑ a, deletionLabelAssignmentMass (fun j ↦ (draw j).toMeasure) a • F a) =
      ∑ i : A, ((draw j₀).toMeasure.real {i}) •
        (∑ a, deletionLabelAssignmentMass (fun j ↦ (deletionConditionedSitePMF draw j₀ i j).toMeasure) a • F a) := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [deletionConditionedSitePMF_mass]
  rw [Finset.sum_eq_single (a j₀)]
  · have hMass : deletionLabelAssignmentMass (fun j ↦ (draw j).toMeasure) a =
        (draw j₀).toMeasure.real {a j₀} * ∏ j ∈ Finset.univ.erase j₀, (draw j).toMeasure.real {a j} := by
      simp only [deletionLabelAssignmentMass, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      exact (Finset.mul_prod_erase _ (fun j : J ↦ ((draw j).toMeasure {a j}).toReal)
        (Finset.mem_univ j₀)).symm
    rw [hMass]
    simp
  · intro i _ hi
    rw [ite_eq_right hi.symm, zero_mul, mul_zero, zero_smul]
  · exact fun hi ↦ (hi (Finset.mem_univ _)).elim

/-- If the endpoint PMF depends only on the environment, sample its
label before the accepted route. The remaining independent draws have
the same law with this one site's PMF replaced by a point mass. -/
theorem deletionAcceptedRouteDraw_conditionedEndpoint
    {base depth level : ℕ} {Good : (j : ℕ) → Child (base ^ j) → Prop}
    {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ j < depth, ∀ (v : Child (base ^ j)) (u : Child base), Good j v → Safe (O j v) u →
      Good (j + 1) (nextPoint base j (v, u)))
    {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (j₀ : Child (base ^ level)) (endpoint : PMF A)
    (draw : GoodRoutePath Good x y level → Child (base ^ level) → PMF A)
    (hEndpoint : ∀ p, draw p j₀ = endpoint)
    (T : GoodRoutePath Good x y level → (Child (base ^ level) → A) → V) :
    let mass := acceptedRouteMass hb hAccept hChild level
    let w (p : GoodRoutePath Good x y level) (a : Child (base ^ level) → A) :=
      deletionLabelAssignmentMass (fun j ↦ (draw p j).toMeasure) a
    let w₀ (i : A) (p : GoodRoutePath Good x y level) (a : Child (base ^ level) → A) :=
      deletionLabelAssignmentMass (fun j ↦ (deletionConditionedSitePMF (draw p) j₀ i j).toMeasure) a
    (∑ p, ∑ a, (mass p * w p a) • T p a) =
      ∑ i, endpoint.toMeasure.real {i} • (∑ p, ∑ a, (mass p * w₀ i p a) • T p a) := by
  intro mass w w₀
  have hRoute (p : GoodRoutePath Good x y level) : (∑ a, w p a • T p a) =
      ∑ i, endpoint.toMeasure.real {i} • (∑ a, w₀ i p a • T p a) := by
    simpa only [w, w₀, hEndpoint p] using deletionLabelAssignmentMass_conditionedEndpoint (draw p) j₀ (T p)
  calc
    (∑ p, ∑ a, (mass p * w p a) • T p a) = ∑ p, mass p • (∑ a, w p a • T p a) := by
      simp only [Finset.smul_sum, smul_smul]
    _ = ∑ p, mass p • (∑ i, endpoint.toMeasure.real {i} • (∑ a, w₀ i p a • T p a)) :=
      Finset.sum_congr rfl fun p _ ↦ congrArg (fun u : V ↦ mass p • u) (hRoute p)
    _ = _ := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_left_comm (mass p)]

/-- Apply the two centered comparison errors after endpoint conditioning,
then use the common path and site draws for the intermediate laws. -/
theorem deletionAcceptedRouteDraw_endpointTotalVariation_le
    {base depth level : ℕ} {Good : (j : ℕ) → Child (base ^ j) → Prop}
    {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hAccept : Accepted depth Good O x y) (hLevel : level ≤ depth)
    (hChild : ∀ j < depth, ∀ (v : Child (base ^ j)) (u : Child base), Good j v → Safe (O j v) u →
      Good (j + 1) (nextPoint base j (v, u)))
    {X : Type*} [MeasurableSpace X]
    (j₁ j₂ : Child (base ^ level)) (endpoint₁ endpoint₂ : PMF A)
    (draw : GoodRoutePath Good x y level → Child (base ^ level) → PMF A)
    (hEndpoint₁ : ∀ p, draw p j₁ = endpoint₁) (hEndpoint₂ : ∀ p, draw p j₂ = endpoint₂)
    (B₁ B₂ : A → SignedMeasure X)
    (T₁ T₂ : GoodRoutePath Good x y level → (Child (base ^ level) → A) → SignedMeasure X)
    (ε₁ ε₂ δ : ℝ≥0∞) :
    let mass := acceptedRouteMass hb hAccept hChild level
    let w (p : GoodRoutePath Good x y level) (a : Child (base ^ level) → A) :=
      mass p * deletionLabelAssignmentMass (fun j ↦ (draw p j).toMeasure) a
    let w₀ (j₀ : Child (base ^ level)) (i : A) (p : GoodRoutePath Good x y level)
      (a : Child (base ^ level) → A) := mass p *
        deletionLabelAssignmentMass (fun j ↦ (deletionConditionedSitePMF (draw p) j₀ i j).toMeasure) a
    (∀ i, 0 < endpoint₁.toMeasure.real {i} →
      (B₁ i - ∑ p, ∑ a, w₀ j₁ i p a • T₁ p a).totalVariation Set.univ ≤ ε₁) →
    (∀ i, 0 < endpoint₂.toMeasure.real {i} →
      ((∑ p, ∑ a, w₀ j₂ i p a • T₂ p a) - B₂ i).totalVariation Set.univ ≤ ε₂) →
    (∀ p a, 0 < w p a → (T₁ p a - T₂ p a).totalVariation Set.univ ≤ δ) →
    ((∑ i, endpoint₁.toMeasure.real {i} • B₁ i) - ∑ i, endpoint₂.toMeasure.real {i} • B₂ i).totalVariation Set.univ
      ≤ ε₁ + δ + ε₂ := by
  intro mass w w₀ hFirst hLast hRoute
  let W₁ := ∑ p, ∑ a, w p a • T₁ p a
  let W₂ := ∑ p, ∑ a, w p a • T₂ p a
  have hMid : (W₁ - W₂).totalVariation Set.univ ≤ δ :=
    deletionAcceptedRouteDraw_totalVariation_le hb hAccept hLevel hChild draw T₁ T₂ δ hRoute
  have hWeighted (endpoint : PMF A) (S T : A → SignedMeasure X) (ε : ℝ≥0∞)
      (hTV : ∀ i, 0 < endpoint.toMeasure.real {i} → (S i - T i).totalVariation Set.univ ≤ ε) :
      ((∑ i, endpoint.toMeasure.real {i} • S i) - ∑ i, endpoint.toMeasure.real {i} • T i).totalVariation Set.univ
        ≤ ε := by
    let η (i : A) := endpoint.toMeasure.real {i}
    let T' (i : A) := if 0 < η i then T i else S i
    have hNonneg (i : A) : 0 ≤ η i := measureReal_nonneg
    have hSum : ∑ i : A, η i = 1 := by
      have h := integral_fintype (μ := endpoint.toMeasure) (integrable_const (1 : ℝ))
      simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one, η] using h.symm
    have hT : (∑ i, η i • T' i) = ∑ i, η i • T i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 < η i
      · simp [T', h]
      · simp [show η i = 0 from le_antisymm (le_of_not_gt h) (hNonneg i)]
    have hBound := deletionWeightedMixture_totalVariation_le Finset.univ η S T' ε
      (fun i _ ↦ hNonneg i) hSum.le (fun i _ ↦ by
        by_cases h : 0 < η i
        · simpa only [T', ite_eq_left h] using hTV i h
        · simp [T', h, SignedMeasure.totalVariation_zero])
    rw [hT] at hBound
    exact hBound
  have hA : ((∑ i, endpoint₁.toMeasure.real {i} • B₁ i) - W₁).totalVariation Set.univ ≤ ε₁ := by
    rw [show W₁ = ∑ i, endpoint₁.toMeasure.real {i} • (∑ p, ∑ a, w₀ j₁ i p a • T₁ p a) from
      deletionAcceptedRouteDraw_conditionedEndpoint hb hAccept hChild j₁ endpoint₁ draw hEndpoint₁ T₁]
    exact hWeighted _ _ _ ε₁ hFirst
  have hB : (W₂ - ∑ i, endpoint₂.toMeasure.real {i} • B₂ i).totalVariation Set.univ ≤ ε₂ := by
    rw [show W₂ = ∑ i, endpoint₂.toMeasure.real {i} • (∑ p, ∑ a, w₀ j₂ i p a • T₂ p a) from
      deletionAcceptedRouteDraw_conditionedEndpoint hb hAccept hChild j₂ endpoint₂ draw hEndpoint₂ T₂]
    exact hWeighted _ _ _ ε₂ hLast
  exact deletionTransport_totalVariation_le _ _ _ _ hA hB hMid

end
end BoseEinstein
