import BoseEinstein.VacancySiteSets

/-!
# Changes to the two site counts under a marked singleton deletion
-/

namespace BoseEinstein

open Set
open OAI.HardSphere.Wiener

noncomputable section

set_option maxHeartbeats 1750000 in
/-- At a separated grid, an isolated singleton deletion changes its
site from occupied to vacant and preserves the tests at the other sites. -/
theorem vacancySiteSets_singletonDeletion {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (c : I) (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (p : CanonicalLoopSample (b.withParticles (m + 1)))
    (hp : p.1 = adjoinSingletonPermutation i τ)
    (hMark : singletonDeletionMark b m i τ p.2 ∈
      vacantSiteEvent (b.withParticles m) t (2 * a.val) (z c) ×ˢ
        confinedSingletonEvent b t (a.val / 4) (z c)) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let q := (singletonDeletionMark b m i τ p.2).1
    (vacantSites A t (2 * a.val) z q).card = (vacantSites B t (2 * a.val) z p).card + 1 ∧
      (occupiedVacancySites B a.val t z p).card = (occupiedVacancySites A a.val t z q).card + 1 := by
  classical
  intro A B q
  let e := singletonLabelSplit i
  let label (j : Fin m) := e (.inl j)
  have hInj : Function.Injective label := fun _ _ h ↦ Sum.inl.inj (e.injective h)
  have hLabelNe (j : Fin m) : label j ≠ i := singletonLabelSplit_inl_ne i j
  have hRange (j : Fin (m + 1)) (hj : j ≠ i) : ∃ k, label k = j := exists_singletonLabelSplit_inl_of_ne i j hj
  have hAdded : occupiedVacancyLabel B a.val t (z c) p i :=
    (occupiedVacancyLabel_iff_deletionMark b a.val t m (z c) i τ p hp).mpr hMark
  have hFixed (j : Fin m) : q.1 j = j ↔ p.1 (label j) = label j := by
    change τ j = j ↔ p.1 (e (.inl j)) = e (.inl j)
    rw [hp, adjoinSingletonPermutation_bath]
    exact (hInj.eq_iff).symm
  let X := singletonBathBranches A t q
  let Y := singletonBathBranches B t p
  obtain ⟨hBath, _⟩ := singletonDeletionMark_branch_positions b t m i τ p hp
  have hX₀ (s : Time) (j : Fin m) : X.1 s j = Y.1 s (label j) := (hBath s j).1
  have hX₁ (s : Time) (j : Fin m) : X.2 s j = Y.2 s (label j) := (hBath s j).2
  have hAvoid (d : I) (j : Fin m) :
      loopLabelAvoidsSite A t (2 * a.val) (z d) q j ↔ loopLabelAvoidsSite B t (2 * a.val) (z d) p (label j) := by
    change (∀ s, 2 * a.val < torusDistance b.side (X.1 s j) (z d) ∧
      2 * a.val < torusDistance b.side (X.2 s j) (z d)) ↔
      (∀ s, 2 * a.val < torusDistance b.side (Y.1 s (label j)) (z d) ∧
        2 * a.val < torusDistance b.side (Y.2 s (label j)) (z d))
    simp only [hX₀, hX₁]
  have hConfined (d : I) (j : Fin m) :
      loopLabelConfinedAtSite A t (a.val / 4) (z d) q j ↔
        loopLabelConfinedAtSite B t (a.val / 4) (z d) p (label j) := by
    change (∀ s, torusDistance b.side (X.1 s j) (z d) < a.val / 4 ∧
      torusDistance b.side (X.2 s j) (z d) < a.val / 4) ↔
      (∀ s, torusDistance b.side (Y.1 s (label j)) (z d) < a.val / 4 ∧
        torusDistance b.side (Y.2 s (label j)) (z d) < a.val / 4)
    simp only [hX₀, hX₁]
  have hAway (d : I) (hd : d ≠ c) : loopLabelAvoidsSite B t (2 * a.val) (z d) p i := by
    have hFar (x : Torus b.side) (hx : torusDistance b.side x (z c) < a.val / 4) :
        2 * a.val < torusDistance b.side x (z d) := by
      have h := torusDistance_triangle b.side (z c) x (z d)
      rw [torusDistance_comm b.side (z c) x] at h
      linarith [hSep c d hd.symm, a.property]
    intro s
    exact ⟨hFar _ (hAdded.2.1 s).1, hFar _ (hAdded.2.1 s).2⟩
  have hVacOther (d : I) (hd : d ≠ c) :
      q ∈ vacantSiteEvent A t (2 * a.val) (z d) ↔ p ∈ vacantSiteEvent B t (2 * a.val) (z d) := by
    rw [mem_vacantSiteEvent_iff_labels, mem_vacantSiteEvent_iff_labels]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j
        exact hAway d hd
      · obtain ⟨k, rfl⟩ := hRange j hj
        exact (hAvoid d k).mp (h k)
    · exact fun h j ↦ (hAvoid d j).mpr (h (label j))
  have hOccOther (d : I) (hd : d ≠ c) :
      q ∈ occupiedVacancySite A a.val t (z d) ↔ p ∈ occupiedVacancySite B a.val t (z d) := by
    constructor
    · rintro ⟨j, hFix, hC, hO⟩
      refine ⟨label j, (hFixed j).mp hFix, (hConfined d j).mp hC, ?_⟩
      intro k hk
      by_cases hki : k = i
      · subst k
        exact hAway d hd
      · obtain ⟨l, rfl⟩ := hRange k hki
        exact (hAvoid d l).mp (hO l (fun h ↦ hk (congrArg label h)))
    · rintro ⟨k, hk⟩
      have hki : k ≠ i := by
        intro h
        subst k
        have hC := (hk.2.1 0).1
        have hO := (hAway d hd 0).1
        linarith [a.property]
      obtain ⟨j, rfl⟩ := hRange k hki
      refine ⟨j, (hFixed j).mpr hk.1, (hConfined d j).mpr hk.2.1, ?_⟩
      exact fun l hl ↦ (hAvoid d l).mpr (hk.2.2 (label l) (fun h ↦ hl (hInj h)))
  let U := vacantSites B t (2 * a.val) z p
  let U' := vacantSites A t (2 * a.val) z q
  let J := occupiedVacancySites B a.val t z p
  let J' := occupiedVacancySites A a.val t z q
  have hUMem (d : I) : d ∈ U ↔ p ∈ vacantSiteEvent B t (2 * a.val) (z d) := mem_vacantSites_iff B t _ z p d
  have hU'Mem (d : I) : d ∈ U' ↔ q ∈ vacantSiteEvent A t (2 * a.val) (z d) := mem_vacantSites_iff A t _ z q d
  have hJMem (d : I) : d ∈ J ↔ p ∈ occupiedVacancySite B a.val t (z d) := mem_occupiedVacancySites_iff B a.val t z p d
  have hJ'Mem (d : I) : d ∈ J' ↔ q ∈ occupiedVacancySite A a.val t (z d) := mem_occupiedVacancySites_iff A a.val t z q d
  have hVc : q ∈ vacantSiteEvent A t (2 * a.val) (z c) := hMark.1
  have hPc : p ∈ occupiedVacancySite B a.val t (z c) := ⟨i, hAdded⟩
  have hcU : c ∉ U := fun h ↦ Set.disjoint_left.mp
    (vacantSiteEvent_disjoint_occupiedVacancySite B a.property t (z c)) ((hUMem c).mp h) hPc
  have hcJ' : c ∉ J' := fun h ↦ Set.disjoint_left.mp
    (vacantSiteEvent_disjoint_occupiedVacancySite A a.property t (z c)) hVc ((hJ'Mem c).mp h)
  have hU : U' = insert c U := by
    ext d
    by_cases hd : d = c
    · subst d
      exact iff_of_true ((hU'Mem c).mpr hVc) (Finset.mem_insert_self _ _)
    · rw [Finset.mem_insert, or_iff_right hd]
      exact (hU'Mem d).trans ((hVacOther d hd).trans (hUMem d).symm)
  have hJ : J = insert c J' := by
    ext d
    by_cases hd : d = c
    · subst d
      exact iff_of_true ((hJMem c).mpr hPc) (Finset.mem_insert_self _ _)
    · rw [Finset.mem_insert, or_iff_right hd]
      exact (hJMem d).trans ((hOccOther d hd).symm.trans (hJ'Mem d).symm)
  change U'.card = U.card + 1 ∧ J.card = J'.card + 1
  rw [hU, hJ, Finset.card_insert_of_notMem hcU, Finset.card_insert_of_notMem hcJ']
  exact ⟨rfl, rfl⟩

end
end BoseEinstein
