import BoseEinstein.DeletionTransportTorusExclusions
import BoseEinstein.DeletionTransportGibbsLabelGeometry

/-! # The lattice encounter counts for torus exclusions -/

namespace BoseEinstein

open GoodSiteRouting

noncomputable section

/-- Enumerate the mesh sites within a periodic encounter neighborhood. -/
def deletionTorusNearSites {m : ℕ} (q : ℕ) (x : Child m) : Finset (Child m) := by
  classical
  exact Finset.univ.filter (PeriodicNear q x)

@[simp] theorem mem_deletionTorusNearSites {m : ℕ} (q : ℕ) (x y : Child m) :
    y ∈ deletionTorusNearSites q x ↔ PeriodicNear q x y := by
  classical
  simp [deletionTorusNearSites]

theorem subsingleton_of_mem_deletionCommonNoninitialBlocks {A : Type*} [DecidableEq A]
    {S₁ S₂ : Finset A} {initial : A} {b : DeletionLabelBlock S₁ S₂}
    (hb : b ∈ deletionCommonNoninitialBlocks S₁ S₂ initial) :
    Subsingleton (DeletionBlockLabels S₁ S₂ b) := by
  unfold deletionCommonNoninitialBlocks at hb
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hb
  exact ⟨fun x y ↦ (deletionSharedLabelEquiv S₁ S₂ ⟨a, Finset.mem_of_mem_erase a.2⟩).injective
    (Subsingleton.elim _ _)⟩

/-- The exclusion counts for simple routes follow from the physical
distance between the contributing anchors, uniformly over periodic seams. -/
theorem deletionGibbsOverlap_counts_le_of_torus_routes
    {A ι₁ ι₂ : Type*} [DecidableEq A] [Fintype ι₁] [Fintype ι₂]
    (L : SideLength) {m : ℕ} (hm : 0 < m) (route₁ : ι₁ ↪ Child m) (route₂ : ι₂ ↪ Child m)
    (mark₁ : ι₁ ↪ A) (mark₂ : ι₂ ↪ A) (home : A → Child m) (anchor : A → Torus L)
    (hHome₁ : ∀ i, home (mark₁ i) = route₁ i) (hHome₂ : ∀ i, home (mark₂ i) = route₂ i)
    {S₁ S₂ : Finset A} (hSelected₁ : S₁ = Finset.univ.map mark₁)
    (hSelected₂ : S₂ = Finset.univ.map mark₂) (initial : A)
    (E : Finset ((Σ j, DeletionBlockLabels S₁ S₂ j) × (Σ j, DeletionBlockLabels S₁ S₂ j)))
    (hCell : ∀ a, anchor a ∈ torusMeshCell L (home a)) {s : ℝ} (hs : s ≤ torusMeshWidth L m)
    (hEdge : ∀ e ∈ E,
      torusDistance L (anchor (deletionLabelBlockEquiv S₁ S₂ e.1))
        (anchor (deletionLabelBlockEquiv S₁ S₂ e.2)) ≤ 12 * torusMeshWidth L m + s) :
    let I := routeEncounterCount (Finset.univ.map route₁) (Finset.univ.map route₂) (deletionTorusNearSites 30)
    (deletionCrossBlockEdges E).card ≤ 2 * I ∧
      (deletionCommonNoninitialBlocks S₁ S₂ initial).card ≤ I := by
  apply deletionGibbsOverlap_counts_le_of_simple_routes route₁ route₂ mark₁ mark₂ home hHome₁ hHome₂
    hSelected₁ hSelected₂ initial E (deletionTorusNearSites 30)
  · intro x y hx
    exact (mem_deletionTorusNearSites 30 x y).2 ((mem_deletionTorusNearSites 30 y x).1 hx).symm
  · intro x
    exact (mem_deletionTorusNearSites 30 x x).2 fun i ↦ Or.inl (by simp)
  · intro e he
    rw [mem_deletionTorusNearSites]
    apply PeriodicNear.symm
    apply periodicNear_of_torusDistance_lt_meshWidth L hm 30 (hCell _) (hCell _)
    have hr : 0 < torusMeshWidth L m := div_pos L.property (Nat.cast_pos.mpr hm)
    norm_num only [Nat.cast_ofNat]
    linarith only [hEdge e he, hs, hr]

end
end BoseEinstein
