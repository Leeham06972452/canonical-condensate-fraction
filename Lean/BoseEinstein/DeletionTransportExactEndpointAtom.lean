import BoseEinstein.DeletionTransportAcceptedEndpointLaw

/-!
# Volume-independent endpoint weights for the exact Gibbs sections
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

open private deletionPositionGibbsWeight_update measurable_deletionSiteForbidden
  deletionSiteForbidden_volume_le from BoseEinstein.DeletionTransportGibbsSiteSlice

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The exact single-site Gibbs terminal weight is bounded by the terminal
volume times the unary density cap inflated only by the exclusion loss. -/
theorem deletionEndpointGibbsSiteMass_le_volume_mul [Fintype I] [DecidableEq I]
    (E : Finset (I × I)) (f : I → X → ℝ) (bad : X → X → Prop) [DecidableRel bad]
    (u : I → X) (i : I) (T : Set X)
    (hBad : MeasurableSet {z : X × X | bad z.1 z.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hNoLoop : ∀ e ∈ E, e.1 ≠ e.2)
    (hf : Integrable (f i) μ) (hf₁ : (∫ x, f i x ∂μ) = 1)
    {M v : ℝ} {d : ℕ} (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f i x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : (deletionIncidentEdges E i).card ≤ d) (hSmall : M * ((d : ℝ) * v) < 1)
    (hSection : 0 < ∫ x, deletionPositionGibbsWeight E f
      (fun x y ↦ if bad x y then 0 else 1) (Function.update u i x) ∂μ) :
    deletionEndpointGibbsSiteMass (μ := μ) E f bad u i T ≤
      (μ.real T * M) / (1 - M * ((d : ℝ) * v)) := by
  let W x := deletionPositionGibbsWeight E f
    (fun x y ↦ if bad x y then 0 else 1) (Function.update u i x)
  let s := deletionIncidentEdges E i
  let B := deletionSiteForbidden bad u i
  let D := (⋃ e ∈ s, B e)ᶜ
  let g := D.indicator (f i)
  let C := (∏ b ∈ Finset.univ.erase i, f b (u b)) *
    ∏ e ∈ E.filter (fun e ↦ ¬ (e.1 = i ∨ e.2 = i)), if bad (u e.1) (u e.2) then 0 else 1
  have hFactor (x : X) : W x = C * g x := deletionPositionGibbsWeight_update E f bad u i x
  change 0 < ∫ x, W x ∂μ at hSection
  simp only [hFactor, integral_const_mul] at hSection
  have hC : C ≠ 0 := (mul_ne_zero_iff.mp hSection.ne').1
  have hNormalized (x : X) : deletionNormalizedDensity μ W x = deletionNormalizedDensity μ g x := by
    simp only [deletionNormalizedDensity, hFactor, integral_const_mul, mul_div_mul_left _ _ hC]
  have hB (e : I × I) (_ : e ∈ s) : MeasurableSet (B e) :=
    measurable_deletionSiteForbidden bad hBad u i e
  have hVolB (e : I × I) (he : e ∈ s) : μ.real (B e) ≤ v :=
    deletionSiteForbidden_volume_le μ bad hSym hVol u i e
      (hNoLoop e (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2
  have hCast : (s.card : ℝ) ≤ d := by exact_mod_cast hD
  have hCap := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCast hv) hM₀
  have hZ : 1 - M * ((d : ℝ) * v) ≤ ∫ x, g x ∂μ :=
    (sub_le_sub_left hCap 1).trans (deletionSingleSite_partition_ge s B hf hf₁ hB hVolB hM₀ hM)
  have hNumerator : (∫ x in T, g x ∂μ) ≤ μ.real T * M := by
    have hDSet : MeasurableSet D := (MeasurableSet.biUnion s.countable_toSet hB).compl
    calc
      _ ≤ ∫ _ in T, M ∂μ := by
        apply setIntegral_mono_ae (hf.indicator hDSet).integrableOn (integrable_const _).integrableOn
        filter_upwards [hM] with x hx
        by_cases h : x ∈ D
        · simpa only [g, Set.indicator_of_mem h] using hx
        · simpa only [g, Set.indicator_of_notMem h] using hM₀
      _ = _ := by simp [smul_eq_mul]
  change (∫ x in T, deletionNormalizedDensity μ W x ∂μ) ≤ _
  rw [integral_congr_ae (Eventually.of_forall hNormalized)]
  simp only [deletionNormalizedDensity, integral_div]
  exact (div_le_div_of_nonneg_right hNumerator ((sub_pos.mpr hSmall).le.trans hZ)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) hM₀) (sub_pos.mpr hSmall) hZ)

omit [IsFiniteMeasure μ] in
/-- Uniform volume cancels in the probability of a single exact label. -/
theorem deletionEndpointGibbsSiteMass_probability_le [DecidableEq I]
    (labels : Finset I) (T : Set X) (q : I → ℝ) {α r c G δ ε : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hc : 0 < c) (hG : 0 ≤ G)
    (hδ : 0 < δ) (hε : ε < 1) (hT : 0 < μ.real T)
    (hScale : c * r ≤ α * r ^ 3)
    (hUpper : ∀ j ∈ labels, q j ≤ (μ.real T * (G / r ^ 3)) / (1 - ε))
    (hSupply : δ / 2 * (α * μ.real T) ≤ ∑ j ∈ labels, q j) (i : I) :
    (if i ∈ labels then q i / ∑ j ∈ labels, q j else 0) ≤
      (2 * G / ((1 - ε) * δ * c)) / r := by
  have hε' : 0 < 1 - ε := sub_pos.mpr hε
  have hLower : 0 < δ / 2 * (α * μ.real T) := by positivity
  by_cases hi : i ∈ labels
  · rw [ite_eq_left hi]
    calc
      _ ≤ ((μ.real T * (G / r ^ 3)) / (1 - ε)) / (δ / 2 * (α * μ.real T)) :=
        (div_le_div_of_nonneg_right (hUpper i hi) (hLower.trans_le hSupply).le).trans
          (div_le_div_of_nonneg_left (by positivity) hLower hSupply)
      _ = 2 * G / ((1 - ε) * δ * (α * r ^ 3)) := by
        field_simp [hT.ne', hα.ne', hδ.ne', hr.ne', hε'.ne']
      _ ≤ 2 * G / ((1 - ε) * δ * (c * r)) := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hScale (by positivity))
      _ = _ := by rw [div_div, mul_assoc ((1 - ε) * δ)]
  · rw [ite_eq_right hi]
    positivity

/-- A uniform retained error below half of the unary intensity threshold
leaves enough exact Gibbs terminal mass for a common inverse-width bound. -/
theorem deletionEndpointGibbsLabelProbability_le_of_unarySupply [Fintype I] [DecidableEq I]
    (labels : Finset I) (E : Finset (I × I)) (f : I → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (u : I → X) (T : Set X)
    (hBad : MeasurableSet {z : X × X | bad z.1 z.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hNoLoop : ∀ e ∈ E, e.1 ≠ e.2)
    {α r c G δ v : ℝ} {d : ℕ} (hα : 0 < α) (hr : 0 < r) (hc : 0 < c)
    (hG : 0 ≤ G) (hδ : 0 < δ) (hT : 0 < μ.real T)
    (hScale : c * r ≤ α * r ^ 3) (hv : 0 ≤ v)
    (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hCaps : ∀ j ∈ labels, Integrable (f j) μ ∧ (∀ᵐ x ∂μ, 0 ≤ f j x) ∧
      (∫ x, f j x ∂μ) = 1 ∧ (∀ᵐ x ∂μ, f j x ≤ G / r ^ 3) ∧
      (deletionIncidentEdges E j).card ≤ d ∧
      0 < ∫ x, deletionPositionGibbsWeight E f
        (fun x y ↦ if bad x y then 0 else 1) (Function.update u j x) ∂μ)
    (hUnary : δ ≤ deletionEndpointIntensity (μ := μ) labels T α f) :
    let ε := (G / r ^ 3) * ((d : ℝ) * v)
    ε < 1 → (labels.card : ℝ) * ε ≤ δ / 2 * (α * μ.real T) →
    let q (j : I) := deletionEndpointGibbsSiteMass (μ := μ) E f bad u j T
    ∀ i : I, (if i ∈ labels then q i / ∑ j ∈ labels, q j else 0) ≤
      (2 * G / ((1 - ε) * δ * c)) / r := by
  intro ε hSmall hLoss q i
  have hM : 0 ≤ G / r ^ 3 := div_nonneg hG (pow_nonneg hr.le _)
  have hMass : δ * (α * μ.real T) ≤ ∑ j ∈ labels, ∫ x in T, f j x ∂μ :=
    (le_div_iff₀ (mul_pos hα hT)).mp hUnary
  have hSum : (∑ j ∈ labels, ∫ x in T, f j x ∂μ) ≤ (∑ j ∈ labels, q j) + labels.card * ε := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hf, hf₀, hf₁, hUpper, hD, hSection⟩ := hCaps j hj
    have h := deletionEndpointGibbsSiteMass_sub_le E f bad u j T hBad hSym hNoLoop
      hf hf₀ hf₁ hM hUpper hv hVol hD hSmall hSection
    change |q j - ∫ x in T, f j x ∂μ| ≤ ε at h
    linarith only [(abs_le.mp h).1]
  apply deletionEndpointGibbsSiteMass_probability_le (μ := μ) labels T q
    hα hr hc hG hδ hSmall hT hScale ?_ ?_ i
  · intro j hj
    obtain ⟨hf, _, hf₁, hUpper, hD, hSection⟩ := hCaps j hj
    exact deletionEndpointGibbsSiteMass_le_volume_mul E f bad u j T hBad hSym hNoLoop
      hf hf₁ hM hUpper hv hVol hD hSmall hSection
  · linarith only [hMass, hSum, hLoss]

end
end BoseEinstein


