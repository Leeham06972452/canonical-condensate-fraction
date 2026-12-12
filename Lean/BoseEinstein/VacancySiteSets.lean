import BoseEinstein.VacancyDeletionPaths
import BoseEinstein.VacancySiteCounting

/-!
# Vacancy and isolated occupied-site sets
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The vacant sites in the closed path sample. -/
def vacantSites (b : Box) (t R : ℝ) {I : Type*} [Fintype I] (z : I → Torus b.side)
    (p : CanonicalLoopSample b) : Finset I :=
  failedSites (fun i ↦ vacantSiteEvent b t R (z i)) p

/-- A site occupied by one confined, isolated singleton. -/
def occupiedVacancySite (b : Box) (a t : ℝ) (z : Torus b.side) : Set (CanonicalLoopSample b) :=
  {p | ∃ i, occupiedVacancyLabel b a t z p i}

/-- Sites occupied by confined, isolated singletons in the closed path sample. -/
def occupiedVacancySites (b : Box) (a t : ℝ) {I : Type*} [Fintype I] (z : I → Torus b.side)
    (p : CanonicalLoopSample b) : Finset I :=
  failedSites (fun i ↦ occupiedVacancySite b a t (z i)) p

theorem mem_vacantSites_iff {I : Type*} [Fintype I] (b : Box) (t R : ℝ) (z : I → Torus b.side)
    (p : CanonicalLoopSample b) (i : I) : i ∈ vacantSites b t R z p ↔ p ∈ vacantSiteEvent b t R (z i) :=
  mem_failedSites_iff (fun c : I ↦ vacantSiteEvent b t R (z c)) p i

theorem mem_occupiedVacancySites_iff {I : Type*} [Fintype I] (b : Box) (a t : ℝ) (z : I → Torus b.side)
    (p : CanonicalLoopSample b) (i : I) : i ∈ occupiedVacancySites b a t z p ↔ p ∈ occupiedVacancySite b a t (z i) :=
  mem_failedSites_iff (fun c : I ↦ occupiedVacancySite b a t (z c)) p i

theorem vacancyLabel_unique (b : Box) {a : ℝ} (ha : 0 < a) (t : ℝ) (z : Torus b.side)
    (p : CanonicalLoopSample b) {i j : Fin b.particles}
    (hi : occupiedVacancyLabel b a t z p i) (hj : occupiedVacancyLabel b a t z p j) : i = j := by
  by_contra hne
  have hConf := (hi.2.1 0).1
  have hAvoid := (hj.2.2 i hne 0).1
  linarith

theorem vacantSiteEvent_disjoint_occupiedVacancySite (b : Box) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (z : Torus b.side) : Disjoint (vacantSiteEvent b t (2 * a) z) (occupiedVacancySite b a t z) := by
  apply Set.disjoint_left.mpr
  rintro p hV ⟨i, hi⟩
  have hConf := (hi.2.1 0).1
  have hAvoid := ((mem_vacantSiteEvent_iff_labels b t (2 * a) z p).mp hV i 0).1
  linarith

set_option maxHeartbeats 1400000 in
/-- The marked deletion sum is the indicator of physical occupancy of
one site. Its only nonzero term uses the unique confined label. -/
theorem singletonDeletionSum_occupiedSiteInsertionTest_eq_indicator (b : Box) (a : {a : ℝ // 0 < a})
    (t : ℝ) (m : ℕ) (z : Torus b.side) (p : CanonicalLoopSample (b.withParticles (m + 1))) :
    singletonDeletionSum b m (occupiedSiteInsertionTest b a t m z) p =
      (occupiedVacancySite (b.withParticles (m + 1)) a.val t z).indicator 1 p := by
  classical
  let B := b.withParticles (m + 1)
  let U := occupiedVacancySite B a.val t z
  let A := vacantSiteEvent (b.withParticles m) t (2 * a.val) z ×ˢ confinedSingletonEvent b t (a.val / 4) z
  let φ := occupiedSiteInsertionTest b a t m z
  let W (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) : ℝ≥0∞ :=
    if p.1 = adjoinSingletonPermutation i τ then φ (singletonDeletionMark b m i τ p.2) else 0
  have hPos (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (hτ : p.1 = adjoinSingletonPermutation i τ) :
      W i τ = if occupiedVacancyLabel B a.val t z p i then 1 else 0 := by
    rw [show W i τ = φ (singletonDeletionMark b m i τ p.2) from ite_eq_left hτ]
    let q := singletonDeletionMark b m i τ p.2
    have hI : occupiedVacancyLabel B a.val t z p i ↔ q ∈ A :=
      occupiedVacancyLabel_iff_deletionMark b a.val t m z i τ p hτ
    change A.indicator 1 q = _
    by_cases h : occupiedVacancyLabel B a.val t z p i
    · rw [Set.indicator_of_mem (hI.mp h), Pi.one_apply, ite_eq_left h]
    · rw [Set.indicator_of_notMem (fun hA ↦ h (hI.mpr hA)), ite_eq_right h]
  have hSum (i : Fin (m + 1)) : (∑ τ, W i τ) = if occupiedVacancyLabel B a.val t z p i then 1 else 0 := by
    by_cases hi : occupiedVacancyLabel B a.val t z p i
    · obtain ⟨τ, hτ⟩ := exists_adjoinSingletonPermutation i p.1 hi.1
      rw [Finset.sum_eq_single τ, hPos i τ hτ.symm]
      · intro υ _ hne
        have hneq : p.1 ≠ adjoinSingletonPermutation i υ :=
          fun h ↦ hne (adjoinSingletonPermutation_injective i (h.symm.trans hτ.symm))
        exact ite_eq_right hneq
      · simp
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro τ _
      by_cases hτ : p.1 = adjoinSingletonPermutation i τ
      · rw [hPos i τ hτ, ite_eq_right hi]
      · exact ite_eq_right hτ
  change (∑ i, ∑ τ, W i τ) = U.indicator 1 p
  simp only [hSum]
  by_cases hU : p ∈ U
  · obtain ⟨i, hi⟩ := hU
    have hpU : p ∈ U := ⟨i, hi⟩
    rw [Finset.sum_eq_single i, ite_eq_left hi, Set.indicator_of_mem hpU, Pi.one_apply]
    · intro j _ hne
      exact ite_eq_right (fun hj ↦ hne (vacancyLabel_unique B a.property t z p hj hi))
    · simp
  · rw [Set.indicator_of_notMem hU]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun hi ↦ hU ⟨i, hi⟩)

theorem measurableSet_occupiedVacancySite (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ)
    (z : Torus b.side) : MeasurableSet (occupiedVacancySite b a.val t z) := by
  classical
  rcases b with ⟨n, L⟩
  cases n with
  | zero =>
    have hE : occupiedVacancySite ⟨0, L⟩ a.val t z = ∅ := by
      ext p
      exact ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i, False.elim⟩
    rw [hE]
    exact MeasurableSet.empty
  | succ m =>
    let b : Box := ⟨m, L⟩
    let B := b.withParticles (m + 1)
    let F := singletonDeletionSum b m (occupiedSiteInsertionTest b a t m z)
    have hF : Measurable F := measurable_singletonDeletionSum b m
      (measurable_const.indicator ((measurableSet_vacantSiteEvent (b.withParticles m) t (2 * a.val) z).prod
        (measurableSet_confinedSingletonEvent b t (a.val / 4) z)))
    have hE : occupiedVacancySite B a.val t z = {p | F p = 1} := by
      ext p
      change p ∈ occupiedVacancySite B a.val t z ↔ F p = 1
      have hFp : F p = (occupiedVacancySite B a.val t z).indicator 1 p :=
        singletonDeletionSum_occupiedSiteInsertionTest_eq_indicator b a t m z p
      rw [hFp]
      by_cases hp : p ∈ occupiedVacancySite B a.val t z
      · rw [Set.indicator_of_mem hp]
        simp [hp]
      · rw [Set.indicator_of_notMem hp]
        simp [hp]
    change MeasurableSet (occupiedVacancySite B a.val t z)
    rw [hE]
    exact measurableSet_eq_fun hF measurable_const

theorem vacantSiteCount_eq_card_vacantSites {I : Type*} [Fintype I]
    (b : Box) (t R : ℝ) (z : I → Torus b.side) (p : CanonicalLoopSample b) :
    vacantSiteCount b t R z p = ((vacantSites b t R z p).card : ℝ≥0∞) :=
  sum_indicator_eq_failedSites_card (fun i ↦ vacantSiteEvent b t R (z i)) p

theorem occupiedVacancyCount_eq_card_occupiedVacancySites {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ) (m : ℕ) (z : I → Torus b.side)
    (p : CanonicalLoopSample (b.withParticles (m + 1))) :
    occupiedVacancyCount b a t m z p =
      ((occupiedVacancySites (b.withParticles (m + 1)) a.val t z p).card : ℝ≥0∞) := by
  unfold occupiedVacancyCount occupiedVacancySites
  rw [← sum_indicator_eq_failedSites_card]
  exact Finset.sum_congr rfl (fun i _ ↦ singletonDeletionSum_occupiedSiteInsertionTest_eq_indicator b a t m (z i) p)

end
end BoseEinstein
