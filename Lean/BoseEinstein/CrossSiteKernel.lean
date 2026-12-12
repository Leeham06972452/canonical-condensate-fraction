import BoseEinstein.EndpointAffinity

/-!
# Averaging an open kernel across disjoint sites

The positive integrals over distinct sites give a lower bound on the
full kernel mass. This permits the same-site terms to be omitted
while retaining the measure of the distinct-site region.
-/

namespace BoseEinstein

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

/-- An ordered pair of distinct endpoint sites. -/
abbrev CrossSitePair (I : Type*) := {p : I × I // p.1 ≠ p.2}

/-- A lower bound on the kernel of each distinct-site pair can be summed
over the disjoint products of those sites. -/
theorem crossSiteKernel_lintegral_ge {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (Q : I → Set X) (hQ : ∀ i, MeasurableSet (Q i))
    (hDisjoint : Pairwise (Disjoint on Q)) (K : X × X → ℝ≥0∞) (c : ℝ≥0∞)
    (hLower : ∀ i j, i ≠ j → c * (μ (Q i) * μ (Q j)) ≤
      ∫⁻ p in Q i ×ˢ Q j, K p ∂μ.prod μ) :
    c * (∑ s : CrossSitePair I, μ (Q s.val.1) * μ (Q s.val.2)) ≤ ∫⁻ p, K p ∂μ.prod μ := by
  classical
  let C (s : CrossSitePair I) := Q s.val.1 ×ˢ Q s.val.2
  have hC (s : CrossSitePair I) : MeasurableSet (C s) := (hQ s.val.1).prod (hQ s.val.2)
  have hSep : Pairwise (Disjoint on C) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hp' : p.1 ∈ Q i.val.1 ∧ p.2 ∈ Q i.val.2 := hp
    have hq' : p.1 ∈ Q j.val.1 ∧ p.2 ∈ Q j.val.2 := hq
    have hL : i.val.1 = j.val.1 := by
      by_contra h
      exact Set.disjoint_left.mp (hDisjoint h) hp'.1 hq'.1
    have hR : i.val.2 = j.val.2 := by
      by_contra h
      exact Set.disjoint_left.mp (hDisjoint h) hp'.2 hq'.2
    exact hij (Subtype.ext (Prod.ext hL hR))
  calc
    _ = ∑ s : CrossSitePair I, c * (μ (Q s.val.1) * μ (Q s.val.2)) := Finset.mul_sum ..
    _ ≤ ∑ s : CrossSitePair I, ∫⁻ p in C s, K p ∂μ.prod μ :=
      Finset.sum_le_sum (fun s _ ↦ hLower s.val.1 s.val.2 s.property)
    _ = ∫⁻ p in ⋃ s : CrossSitePair I, C s, K p ∂μ.prod μ := by
      rw [lintegral_iUnion hC hSep, tsum_fintype]
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem sum_crossSitePair_eq {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) :
    (∑ s : CrossSitePair I, w s.val.1 * w s.val.2) + ∑ i, (w i) ^ 2 = (∑ i, w i) ^ 2 := by
  let D : I ≃ {p : I × I // ¬p.1 ≠ p.2} :=
    ⟨fun i ↦ ⟨(i, i), fun h ↦ h rfl⟩, fun p ↦ p.val.1, fun _ ↦ rfl,
      fun p ↦ Subtype.ext (Prod.ext rfl (not_ne_iff.mp p.property))⟩
  have hDiag : (∑ p : {p : I × I // ¬p.1 ≠ p.2}, w p.val.1 * w p.val.2) = ∑ i, (w i) ^ 2 := by
    have h := (D.sum_comp (fun p ↦ w p.val.1 * w p.val.2)).symm
    change (∑ p : {p : I × I // ¬p.1 ≠ p.2}, w p.val.1 * w p.val.2) = ∑ i : I, w i * w i at h
    simpa only [pow_two] using h
  have hAll : (∑ p : I × I, w p.1 * w p.2) = (∑ i, w i) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  have h := Fintype.sum_subtype_add_sum_subtype (fun p : I × I ↦ p.1 ≠ p.2) (fun p ↦ w p.1 * w p.2)
  rw [hDiag, hAll] at h
  exact h

/-- The omission of same-site pairs costs at most the largest site mass. -/
theorem sum_crossSitePair_ge_of_siteMass {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {L η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hLower : L ≤ ∑ i, w i) (hTotal : ∑ i, w i ≤ 1) (hMax : ∀ i, w i ≤ η) :
    L ^ 2 - η ≤ ∑ p : CrossSitePair I, w p.val.1 * w p.val.2 := by
  have hDiag : (∑ i, (w i) ^ 2) ≤ η := by
    calc
      _ ≤ ∑ i, η * w i := Finset.sum_le_sum (fun i _ ↦ by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hMax i) (hw i))
      _ = η * ∑ i, w i := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_of_le_one_right hη hTotal
  have hSq := pow_le_pow_left₀ hL hLower 2
  linarith [sum_crossSitePair_eq w]

/-- Lower bounds on the distinct-site kernels extend to the full spatial
average, with an explicit loss from the largest site. -/
theorem crossSiteKernel_lintegral_ge_of_siteMass {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (Q : I → Set X)
    (hQ : ∀ i, MeasurableSet (Q i)) (hDisjoint : Pairwise (Disjoint on Q))
    (K : X × X → ℝ≥0∞) {c L η : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hQLower : L ≤ ∑ i, (μ (Q i)).toReal) (hQTotal : ∑ i, (μ (Q i)).toReal ≤ 1)
    (hQMax : ∀ i, (μ (Q i)).toReal ≤ η)
    (hLower : ∀ i j, i ≠ j → ENNReal.ofReal c * (μ (Q i) * μ (Q j)) ≤
      ∫⁻ p in Q i ×ˢ Q j, K p ∂μ.prod μ) :
    ENNReal.ofReal (c * (L ^ 2 - η)) ≤ ∫⁻ p, K p ∂μ.prod μ := by
  let w (i : I) := (μ (Q i)).toReal
  have hw (i : I) : 0 ≤ w i := ENNReal.toReal_nonneg
  have h := sum_crossSitePair_ge_of_siteMass w hw hL hη hQLower hQTotal hQMax
  calc
    _ ≤ ENNReal.ofReal (c * ∑ p : CrossSitePair I, w p.val.1 * w p.val.2) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hc)
    _ = ENNReal.ofReal c * (∑ p : CrossSitePair I, μ (Q p.val.1) * μ (Q p.val.2)) := by
      rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ mul_nonneg (hw _) (hw _))]
      simp_rw [ENNReal.ofReal_mul (hw _), w, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ ≤ _ := crossSiteKernel_lintegral_ge μ Q hQ hDisjoint K _ hLower

end
end BoseEinstein
