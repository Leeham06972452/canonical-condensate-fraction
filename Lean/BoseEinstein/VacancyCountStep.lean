import BoseEinstein.VacancyDeletionMass

/-!
# Exact neighboring-sector balance of vacancy and occupancy counts
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def vacancyCountEvent {I : Type*} [Fintype I] (b : Box) (a t : ℝ) (z : I → Torus b.side)
    (u j : ℕ) : Set (CanonicalLoopSample b) :=
  {p | (vacantSites b t (2 * a) z p).card = u ∧ (occupiedVacancySites b a t z p).card = j}

theorem measurableSet_vacancyCountEvent {I : Type*} [Fintype I] (b : Box) (a : {a : ℝ // 0 < a})
    (t : ℝ) (z : I → Torus b.side) (u j : ℕ) : MeasurableSet (vacancyCountEvent b a.val t z u j) := by
  have hU : Measurable (fun p ↦ ((vacantSites b t (2 * a.val) z p).card : ℝ)) :=
    measurable_card_failedSites _ (fun c ↦ measurableSet_vacantSiteEvent b t (2 * a.val) (z c))
  have hJ : Measurable (fun p ↦ ((occupiedVacancySites b a.val t z p).card : ℝ)) :=
    measurable_card_failedSites _ (fun c ↦ measurableSet_occupiedVacancySite b a t (z c))
  have hEq : vacancyCountEvent b a.val t z u j =
      {p | ((vacantSites b t (2 * a.val) z p).card : ℝ) = u} ∩
        {p | ((occupiedVacancySites b a.val t z p).card : ℝ) = j} := by
    ext p
    simp [vacancyCountEvent]
  rw [hEq]
  exact (measurableSet_eq_fun hU measurable_const).inter (measurableSet_eq_fun hJ measurable_const)

def vacancyCountMass {I : Type*} [Fintype I] (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (z : I → Torus b.side) (u j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T) *
    canonicalLoopMeasure b (.hardSphere a) T (vacancyCountEvent b a.val (T.val⁻¹ / 2) z u j)

set_option maxHeartbeats 1850000 in
/-- The sector with counts (u + 1, j) transfers to (u, j + 1) in the next
particle sector. Both multiplicities are those of actual paths. -/
theorem hardSphere_vacancyCountMass_step {I : Type*} [Fintype I] (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (hZ₁ : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZ₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    (u j : ℕ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let W := freeSingletonLoopMeasure b (T.val⁻¹ / 2) (confinedSingletonEvent b (T.val⁻¹ / 2) (a.val / 4) 0)
    ((j + 1 : ℕ) : ℝ≥0∞) * vacancyCountMass B a T z u (j + 1) =
      W * ((u + 1 : ℕ) : ℝ≥0∞) * vacancyCountMass A a T z (u + 1) j := by
  classical
  intro A B W
  let t := T.val⁻¹ / 2
  let H := vacancyCountEvent A a.val t z (u + 1) j
  let F := vacancyCountEvent B a.val t z u (j + 1)
  let μ := canonicalLoopMeasure A (.hardSphere a) T
  let ν := canonicalLoopMeasure B (.hardSphere a) T
  let Z₁ := ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T)
  let Z₂ := ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)
  have hH : MeasurableSet H := measurableSet_vacancyCountEvent A a t z _ _
  have hF : MeasurableSet F := measurableSet_vacancyCountEvent B a t z _ _
  have hCounts (c : I) (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (p : CanonicalLoopSample B)
      (hP : p.1 = adjoinSingletonPermutation i τ)
      (hMark : singletonDeletionMark b m i τ p.2 ∈ vacantSiteEvent A t (2 * a.val) (z c) ×ˢ
        confinedSingletonEvent b t (a.val / 4) (z c)) :
      (singletonDeletionMark b m i τ p.2).1 ∈ H ↔ p ∈ F := by
    let q := (singletonDeletionMark b m i τ p.2).1
    obtain ⟨hU, hJ⟩ := vacancySiteSets_singletonDeletion b a t m z hSep c i τ p hP hMark
    change (vacantSites A t (2 * a.val) z q).card = u + 1 ∧ (occupiedVacancySites A a.val t z q).card = j ↔
      (vacantSites B t (2 * a.val) z p).card = u ∧ (occupiedVacancySites B a.val t z p).card = j + 1
    constructor
    · rintro ⟨hU₀, hJ₀⟩
      exact ⟨Nat.add_right_cancel (hU.symm.trans hU₀), hJ.trans (congrArg (· + 1) hJ₀)⟩
    · rintro ⟨hU₀, hJ₀⟩
      exact ⟨hU.trans (congrArg (· + 1) hU₀), Nat.add_right_cancel (hJ.symm.trans hJ₀)⟩
  have hA : H.indicator (vacantSiteCount A t (2 * a.val) z) =
      H.indicator (fun _ ↦ ((u + 1 : ℕ) : ℝ≥0∞)) := by
    funext p
    by_cases hp : p ∈ H
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, vacantSiteCount_eq_card_vacantSites]
      exact congrArg (fun k : ℕ ↦ (k : ℝ≥0∞)) hp.1
    · simp only [Set.indicator_of_notMem hp]
  have hB : vacancyDeletionCount b a t m z H =
      F.indicator (fun _ ↦ ((j + 1 : ℕ) : ℝ≥0∞)) := by
    funext p
    rw [vacancyDeletionCount_eq_indicator b a t m z H F hCounts]
    by_cases hp : p ∈ F
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, occupiedVacancyCount_eq_card_occupiedVacancySites]
      exact congrArg (fun k : ℕ ↦ (k : ℝ≥0∞)) hp.2
    · simp only [Set.indicator_of_notMem hp]
  have h := hardSphere_vacancyGrid_mass_identity_on b a T m z hZ₁ hZ₂ hH
  change Z₂ * (∫⁻ p, vacancyDeletionCount b a t m z H p ∂ν) =
    Z₁ * (W * ∫⁻ p, H.indicator (vacantSiteCount A t (2 * a.val) z) p ∂μ) at h
  rw [hA, hB, lintegral_indicator_const hH, lintegral_indicator_const hF] at h
  change ((j + 1 : ℕ) : ℝ≥0∞) * (Z₂ * ν F) = W * ((u + 1 : ℕ) : ℝ≥0∞) * (Z₁ * μ H)
  calc
    _ = Z₂ * (((j + 1 : ℕ) : ℝ≥0∞) * ν F) := by ac_rfl
    _ = Z₁ * (W * (((u + 1 : ℕ) : ℝ≥0∞) * μ H)) := h
    _ = _ := by ac_rfl

end
end BoseEinstein
