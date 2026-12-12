import BoseEinstein.VacancyDeletionCounts
import BoseEinstein.ConfinedSingletonTranslation

/-!
# Counting marked deletions after a measurable bath test
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Count the isolated singleton deletions whose remaining bath passes
the specified test. -/
def vacancyDeletionCount {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ) (m : ℕ) (z : I → Torus b.side)
    (H : Set (CanonicalLoopSample (b.withParticles m)))
    (p : CanonicalLoopSample (b.withParticles (m + 1))) : ℝ≥0∞ :=
  ∑ c, singletonDeletionSum b m
    (((vacantSiteEvent (b.withParticles m) t (2 * a.val) (z c) ∩ H) ×ˢ
      confinedSingletonEvent b t (a.val / 4) (z c)).indicator 1) p

theorem measurable_vacancyDeletionCount {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ) (m : ℕ) (z : I → Torus b.side)
    {H : Set (CanonicalLoopSample (b.withParticles m))} (hH : MeasurableSet H) :
    Measurable (vacancyDeletionCount b a t m z H) :=
  Finset.measurable_fun_sum _ (fun c _ ↦ measurable_singletonDeletionSum b m
    (measurable_const.indicator (((measurableSet_vacantSiteEvent (b.withParticles m) t (2 * a.val) (z c)).inter hH).prod
      (measurableSet_confinedSingletonEvent b t (a.val / 4) (z c)))))

set_option maxHeartbeats 1500000 in
/-- The marked mass balance sums over grid sites with the same confinement
weight and with an arbitrary measurable test on the smaller sector. -/
theorem hardSphere_vacancyGrid_mass_identity_on {I : Type*} [Fintype I] (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hZ₁ : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZ₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {H : Set (CanonicalLoopSample (b.withParticles m))} (hH : MeasurableSet H) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let t := T.val⁻¹ / 2
    let W := freeSingletonLoopMeasure b t (confinedSingletonEvent b t (a.val / 4) 0)
    ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T) *
      (∫⁻ p, vacancyDeletionCount b a t m z H p ∂canonicalLoopMeasure B (.hardSphere a) T) =
    ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T) *
      (W * ∫⁻ p, H.indicator (vacantSiteCount A t (2 * a.val) z) p ∂canonicalLoopMeasure A (.hardSphere a) T) := by
  classical
  intro A B t W
  let μ := canonicalLoopMeasure A (.hardSphere a) T
  let ν := canonicalLoopMeasure B (.hardSphere a) T
  let Z₁ := ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T)
  let Z₂ := ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)
  let U (c : I) := vacantSiteEvent A t (2 * a.val) (z c)
  let V (c : I) := confinedSingletonEvent b t (a.val / 4) (z c)
  let S (c : I) := U c ∩ H
  let J (c : I) := singletonDeletionSum b m ((S c ×ˢ V c).indicator 1)
  have hS (c : I) : MeasurableSet (S c) := (measurableSet_vacantSiteEvent A t (2 * a.val) (z c)).inter hH
  have hJ (c : I) : Measurable (J c) := measurable_singletonDeletionSum b m
    (measurable_const.indicator ((hS c).prod (measurableSet_confinedSingletonEvent b t (a.val / 4) (z c))))
  have hInd : H.indicator (vacantSiteCount A t (2 * a.val) z) =
      fun p ↦ ∑ c, (S c).indicator 1 p := by
    funext p
    by_cases hp : p ∈ H
    · rw [Set.indicator_of_mem hp]
      change (∑ c, (U c).indicator 1 p) = ∑ c, (S c).indicator 1 p
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : p ∈ U c <;> simp [S, hp, hc]
    · rw [Set.indicator_of_notMem hp]
      exact (Finset.sum_eq_zero (fun c _ ↦ Set.indicator_of_notMem (show p ∉ S c from fun h ↦ hp h.2) _)).symm
  calc
    _ = ∑ c, Z₂ * ∫⁻ p, J c p ∂ν := by
      change Z₂ * (∫⁻ p, ∑ c, J c p ∂ν) = _
      rw [lintegral_finsetSum _ (fun c _ ↦ hJ c), Finset.mul_sum]
    _ = ∑ c, Z₁ * (W * μ (S c)) := by
      apply Finset.sum_congr rfl
      intro c _
      have h := hardSphere_vacantSite_mass_identity_on b a T m (z c) hZ₁ hZ₂ (hS c) inter_subset_left
      dsimp only at h
      rw [freeSingletonLoopMeasure_confined_eq_zero_center b t (a.val / 4) (z c)] at h
      exact h
    _ = _ := by
      change (∑ c, Z₁ * (W * μ (S c))) = Z₁ * (W * ∫⁻ p, H.indicator (vacantSiteCount A t (2 * a.val) z) p ∂μ)
      rw [hInd]
      let f (c : I) := (S c).indicator (1 : CanonicalLoopSample A → ℝ≥0∞)
      have hf (c : I) : Measurable (f c) := measurable_const.indicator (hS c)
      have hInt : (∫⁻ p, ∑ c, f c p ∂μ) = ∑ c, ∫⁻ p, f c p ∂μ :=
        lintegral_finsetSum Finset.univ (fun c _ ↦ hf c)
      change _ = Z₁ * (W * ∫⁻ p, ∑ c, f c p ∂μ)
      rw [hInt, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      change Z₁ * (W * μ (S c)) = Z₁ * (W * ∫⁻ p, (S c).indicator 1 p ∂μ)
      have hi : (∫⁻ p, (S c).indicator 1 p ∂μ) = μ (S c) := lintegral_indicator_one (hS c)
      rw [hi]

set_option maxHeartbeats 1500000 in
/-- A bath test transported by each recognized deletion restricts the
occupied-site count in the larger sector to the transported event. -/
theorem vacancyDeletionCount_eq_indicator {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ) (m : ℕ) (z : I → Torus b.side)
    (H : Set (CanonicalLoopSample (b.withParticles m)))
    (F : Set (CanonicalLoopSample (b.withParticles (m + 1))))
    (hHF : ∀ (c : I) (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (p : CanonicalLoopSample (b.withParticles (m + 1))),
      p.1 = adjoinSingletonPermutation i τ →
      singletonDeletionMark b m i τ p.2 ∈
        vacantSiteEvent (b.withParticles m) t (2 * a.val) (z c) ×ˢ confinedSingletonEvent b t (a.val / 4) (z c) →
      ((singletonDeletionMark b m i τ p.2).1 ∈ H ↔ p ∈ F))
    (p : CanonicalLoopSample (b.withParticles (m + 1))) :
    vacancyDeletionCount b a t m z H p = F.indicator (occupiedVacancyCount b a t m z) p := by
  classical
  let A := b.withParticles m
  let U (c : I) := vacantSiteEvent A t (2 * a.val) (z c)
  let V (c : I) := confinedSingletonEvent b t (a.val / 4) (z c)
  let φ (c : I) := (U c ×ˢ V c).indicator (1 : CanonicalLoopSample A × LoopPathSample (b.withParticles 1) → ℝ≥0∞)
  let ψ (c : I) := ((U c ∩ H) ×ˢ V c).indicator (1 : CanonicalLoopSample A × LoopPathSample (b.withParticles 1) → ℝ≥0∞)
  let mark (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) := singletonDeletionMark b m i τ p.2
  have hMem (c : I) (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (h : p.1 = adjoinSingletonPermutation i τ) :
      mark i τ ∈ (U c ∩ H) ×ˢ V c ↔ mark i τ ∈ U c ×ˢ V c ∧ p ∈ F := by
    constructor
    · rintro ⟨⟨hU, hH⟩, hV⟩
      exact ⟨⟨hU, hV⟩, (hHF c i τ p h ⟨hU, hV⟩).mp hH⟩
    · rintro ⟨⟨hU, hV⟩, hF⟩
      exact ⟨⟨hU, (hHF c i τ p h ⟨hU, hV⟩).mpr hF⟩, hV⟩
  change (∑ c, singletonDeletionSum b m (ψ c) p) = _
  by_cases hF : p ∈ F
  · rw [Set.indicator_of_mem hF]
    change (∑ c, singletonDeletionSum b m (ψ c) p) = ∑ c, singletonDeletionSum b m (φ c) p
    apply Finset.sum_congr rfl
    intro c _
    unfold singletonDeletionSum
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases h : p.1 = adjoinSingletonPermutation i τ
    · rw [ite_eq_left h, ite_eq_left h]
      have hEq := hMem c i τ h
      by_cases hUV : mark i τ ∈ U c ×ˢ V c
      · exact (Set.indicator_of_mem (hEq.mpr ⟨hUV, hF⟩) _).trans (Set.indicator_of_mem hUV _).symm
      · exact (Set.indicator_of_notMem (fun hS ↦ hUV (hEq.mp hS).1) _).trans (Set.indicator_of_notMem hUV _).symm
    · simp only [ite_eq_right h]
  · rw [Set.indicator_of_notMem hF]
    apply Finset.sum_eq_zero
    intro c _
    unfold singletonDeletionSum
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro τ _
    by_cases h : p.1 = adjoinSingletonPermutation i τ
    · rw [ite_eq_left h]
      exact Set.indicator_of_notMem (fun hS ↦ hF ((hMem c i τ h).mp hS).2) _
    · exact ite_eq_right h

end
end BoseEinstein
