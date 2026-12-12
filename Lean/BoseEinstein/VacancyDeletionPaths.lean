import BoseEinstein.VacancyGridCounts

/-!
# Labelled paths and the vacancy tests under singleton deletion
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

theorem singletonLabelSplit_inl_ne {m : ℕ} (i : Fin (m + 1)) (j : Fin m) :
    singletonLabelSplit i (.inl j) ≠ i := by
  intro h
  exact Sum.inl_ne_inr ((singletonLabelSplit i).injective
    (h.trans (singletonLabelSplit_inr i 0).symm))

theorem exists_singletonLabelSplit_inl_of_ne {m : ℕ} (i j : Fin (m + 1)) (hij : j ≠ i) :
    ∃ k : Fin m, singletonLabelSplit i (.inl k) = j := by
  obtain ⟨k, rfl⟩ := (singletonLabelSplit i).surjective j
  rcases k with k | k
  · exact ⟨k, rfl⟩
  · exact (hij (singletonLabelSplit_inr i k)).elim

set_option maxHeartbeats 1450000 in
/-- Deleting a fixed label restricts both oriented bath paths and keeps
the removed label's paths as the singleton branches. -/
theorem singletonDeletionMark_branch_positions (b : Box) (t : ℝ) (m : ℕ) (i : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) (p : CanonicalLoopSample (b.withParticles (m + 1)))
    (hp : p.1 = adjoinSingletonPermutation i τ) :
    let e := singletonLabelSplit i
    let q := singletonDeletionMark b m i τ p.2
    let Z := singletonBathBranches (b.withParticles (m + 1)) t p
    let X := singletonBathBranches (b.withParticles m) t q.1
    let Y := singletonInsertedBranches b t q.2
    (∀ s j, X.1 s j = Z.1 s (e (.inl j)) ∧ X.2 s j = Z.2 s (e (.inl j))) ∧
      ∀ s, Y.1 s 0 = Z.1 s i ∧ Y.2 s 0 = Z.2 s i := by
  intro e q Z X Y
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let C := b.withParticles 1
  let I := fun j : Fin m ↦ e (.inl j)
  let J := fun j : Fin 1 ↦ e (.inr j)
  let P := p.2
  let E₂ : LabelledEndpoints B := (P.1.1, relabelConfiguration B p.1 P.1.2)
  have hAdjoin (j : Fin m) : p.1 (I j) = I (τ j) := by
    rw [hp]
    exact adjoinSingletonPermutation_bath i τ j
  have hE₂I : restrictEndpoints B I E₂ =
      ((splitLoopEndpoints B e P.1).1.1, relabelConfiguration A τ (splitLoopEndpoints B e P.1).1.2) := by
    rw [splitLoopEndpoints_fst]
    exact Prod.ext rfl (restrictConfiguration_relabel B I p.1 τ hAdjoin P.1.2)
  have hFix (j : Fin 1) : p.1 (J j) = J j := by
    change p.1 (e (.inr j)) = e (.inr j)
    rw [hp, show e (.inr j) = i from singletonLabelSplit_inr i j, adjoinSingletonPermutation_fixed]
  have hE₂J : restrictEndpoints B J E₂ = (splitLoopEndpoints B e P.1).2 := by
    rw [splitLoopEndpoints_snd]
    refine Prod.ext rfl ?_
    funext j
    change relabelConfiguration B p.1 P.1.2 (J j) = P.1.2 (J j)
    rw [relabelConfiguration_apply, hFix]
  have hX₀ : X.1 = restrictConfigurationPath B I Z.1 := by
    change loopBranchPath A t (splitLoopEndpoints B e P.1).1 (splitLoopBranch B e P.2.1).1 =
      restrictConfigurationPath B I (loopBranchPath B t P.1 P.2.1)
    rw [splitLoopEndpoints_fst, splitLoopBranch_fst, loopBranchPath_restrict]
  have hX₁ : X.2 = restrictConfigurationPath B I Z.2 := by
    change loopBranchPath A t ((splitLoopEndpoints B e P.1).1.1,
      relabelConfiguration A τ (splitLoopEndpoints B e P.1).1.2) (splitLoopBranch B e P.2.2).1 =
      restrictConfigurationPath B I (loopBranchPath B t E₂ P.2.2)
    rw [splitLoopBranch_fst, loopBranchPath_restrict, hE₂I]
  have hY₀ : Y.1 = restrictConfigurationPath B J Z.1 := by
    change loopBranchPath C t (splitLoopEndpoints B e P.1).2 (splitLoopBranch B e P.2.1).2 =
      restrictConfigurationPath B J (loopBranchPath B t P.1 P.2.1)
    rw [splitLoopEndpoints_snd, splitLoopBranch_snd, loopBranchPath_restrict]
  have hY₁ : Y.2 = restrictConfigurationPath B J Z.2 := by
    change loopBranchPath C t (splitLoopEndpoints B e P.1).2 (splitLoopBranch B e P.2.2).2 =
      restrictConfigurationPath B J (loopBranchPath B t E₂ P.2.2)
    rw [splitLoopBranch_snd, loopBranchPath_restrict, hE₂J]
  have hJ : J 0 = i := singletonLabelSplit_inr i 0
  refine ⟨fun s j ↦ ⟨?_, ?_⟩, fun s ↦ ⟨?_, ?_⟩⟩
  · rw [hX₀]
    rfl
  · rw [hX₁]
    rfl
  · rw [hY₀]
    change Z.1 s (J 0) = Z.1 s i
    rw [hJ]
  · rw [hY₁]
    change Z.2 s (J 0) = Z.2 s i
    rw [hJ]

def loopLabelAvoidsSite (b : Box) (t R : ℝ) (z : Torus b.side) (p : CanonicalLoopSample b)
    (i : Fin b.particles) : Prop :=
  ∀ s : Time, R < torusDistance b.side ((singletonBathBranches b t p).1 s i) z ∧
    R < torusDistance b.side ((singletonBathBranches b t p).2 s i) z

def loopLabelConfinedAtSite (b : Box) (t r : ℝ) (z : Torus b.side) (p : CanonicalLoopSample b)
    (i : Fin b.particles) : Prop :=
  ∀ s : Time, torusDistance b.side ((singletonBathBranches b t p).1 s i) z < r ∧
    torusDistance b.side ((singletonBathBranches b t p).2 s i) z < r

theorem mem_vacantSiteEvent_iff_labels (b : Box) (t R : ℝ) (z : Torus b.side) (p : CanonicalLoopSample b) :
    p ∈ vacantSiteEvent b t R z ↔ ∀ i, loopLabelAvoidsSite b t R z p i := by
  constructor
  · intro h i s
    exact ⟨h.1 (mem_range_self s) i, h.2 (mem_range_self s) i⟩
  · intro h
    constructor
    · rintro _ ⟨s, rfl⟩ i
      exact (h i s).1
    · rintro _ ⟨s, rfl⟩ i
      exact (h i s).2

/-- The label is fixed, stays confined throughout the loop, and is the
only label that can enter the site's excluded ball. -/
def occupiedVacancyLabel (b : Box) (a t : ℝ) (z : Torus b.side) (p : CanonicalLoopSample b)
    (i : Fin b.particles) : Prop :=
  p.1 i = i ∧ loopLabelConfinedAtSite b t (a / 4) z p i ∧
    ∀ j, j ≠ i → loopLabelAvoidsSite b t (2 * a) z p j

set_option maxHeartbeats 1400000 in
theorem occupiedVacancyLabel_iff_deletionMark (b : Box) (a t : ℝ) (m : ℕ) (z : Torus b.side)
    (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (p : CanonicalLoopSample (b.withParticles (m + 1)))
    (hp : p.1 = adjoinSingletonPermutation i τ) :
    occupiedVacancyLabel (b.withParticles (m + 1)) a t z p i ↔
      singletonDeletionMark b m i τ p.2 ∈
        vacantSiteEvent (b.withParticles m) t (2 * a) z ×ˢ confinedSingletonEvent b t (a / 4) z := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let e := singletonLabelSplit i
  let q := singletonDeletionMark b m i τ p.2
  let Y := singletonInsertedBranches b t q.2
  let X := singletonBathBranches A t q.1
  let Z := singletonBathBranches B t p
  obtain ⟨hBath, hSingle⟩ := singletonDeletionMark_branch_positions b t m i τ p hp
  have hf : p.1 i = i := by rw [hp, adjoinSingletonPermutation_fixed]
  have hVac : q.1 ∈ vacantSiteEvent A t (2 * a) z ↔
      ∀ j, j ≠ i → loopLabelAvoidsSite B t (2 * a) z p j := by
    rw [mem_vacantSiteEvent_iff_labels]
    constructor
    · intro h j hj s
      obtain ⟨k, rfl⟩ := exists_singletonLabelSplit_inl_of_ne i j hj
      have hk := h k s
      have hPos := hBath s k
      change 2 * a < torusDistance b.side (X.1 s k) z ∧
        2 * a < torusDistance b.side (X.2 s k) z at hk
      rw [hPos.1, hPos.2] at hk
      exact hk
    · intro h j s
      have hj := h (e (.inl j)) (singletonLabelSplit_inl_ne i j) s
      have hPos := hBath s j
      change 2 * a < torusDistance b.side (X.1 s j) z ∧
        2 * a < torusDistance b.side (X.2 s j) z
      rw [hPos.1, hPos.2]
      exact hj
  have hConf : q.2 ∈ confinedSingletonEvent b t (a / 4) z ↔ loopLabelConfinedAtSite B t (a / 4) z p i := by
    constructor
    · intro h s
      have hY₀ : torusDistance b.side (Y.1 s 0) z < a / 4 := h.1 (mem_range_self s) 0
      have hY₁ : torusDistance b.side (Y.2 s 0) z < a / 4 := h.2 (mem_range_self s) 0
      rw [(hSingle s).1] at hY₀
      rw [(hSingle s).2] at hY₁
      exact ⟨hY₀, hY₁⟩
    · intro h
      constructor
      · rintro _ ⟨s, rfl⟩ j
        change torusDistance b.side (Y.1 s j) z < a / 4
        rw [Subsingleton.elim j 0, (hSingle s).1]
        exact (h s).1
      · rintro _ ⟨s, rfl⟩ j
        change torusDistance b.side (Y.2 s j) z < a / 4
        rw [Subsingleton.elim j 0, (hSingle s).2]
        exact (h s).2
  change (p.1 i = i ∧ loopLabelConfinedAtSite B t (a / 4) z p i ∧
    ∀ j, j ≠ i → loopLabelAvoidsSite B t (2 * a) z p j) ↔
      q.1 ∈ vacantSiteEvent A t (2 * a) z ∧ q.2 ∈ confinedSingletonEvent b t (a / 4) z
  rw [hVac, hConf]
  exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨hf, h.2, h.1⟩⟩

end
end BoseEinstein
