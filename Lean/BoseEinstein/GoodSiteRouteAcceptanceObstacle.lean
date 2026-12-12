import BoseEinstein.GoodSiteRouteAcceptance

/-!
# The enclosing box used by the acceptance rule

Coordinate minima and maxima give the smallest rectangular box containing
the nonempty set of bad children of a good block. Its width is at most two
in every coordinate.
-/

namespace BoseEinstein.GoodSiteRouting

private def badCoords {b : ℕ} (D : Finset (Child b)) (i : Axis) : Finset ℕ :=
  D.image (fun c ↦ (c i).val)

private def enclosingBox {b : ℕ} (D : Finset (Child b)) (hD : D.Nonempty)
    (hNear : ∀ u ∈ D, ∀ v ∈ D, ¬ Separated u v) : Obstacle b where
  lo i := (badCoords D i).min' (hD.image _)
  hi i := (badCoords D i).max' (hD.image _)
  lo_le_hi i := Finset.min'_le _ _ (Finset.max'_mem _ _)
  hi_lt i := by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.max'_mem (badCoords D i) (hD.image _))
    exact hu ▸ (u i).isLt
  width i := by
    obtain ⟨u, hu, hMin⟩ := Finset.mem_image.mp (Finset.min'_mem (badCoords D i) (hD.image _))
    obtain ⟨v, hv, hMax⟩ := Finset.mem_image.mp (Finset.max'_mem (badCoords D i) (hD.image _))
    by_contra hWidth
    apply hNear u hu v hv
    refine ⟨i, ?_⟩
    rw [Nat.dist, hMin, hMax]
    omega

/-- Remove the coordinate bounding box of the bad children of a good parent.
The empty pattern removes nothing. -/
noncomputable def removedBadBox {b : ℕ} (D : Finset (Child b)) : Option (Obstacle b) := by
  classical
  exact if hD : D.Nonempty then
    if hNear : ∀ u ∈ D, ∀ v ∈ D, ¬ Separated u v then some (enclosingBox D hD hNear) else none
  else none

@[simp] theorem removedBadBox_empty {b : ℕ} : removedBadBox (∅ : Finset (Child b)) = none := by
  simp [removedBadBox]

theorem not_safe_removedBadBox {b : ℕ} (D : Finset (Child b))
    (hNear : ∀ u ∈ D, ∀ v ∈ D, ¬ Separated u v) {u : Child b} (hu : u ∈ D) :
    ¬ Safe (removedBadBox D) u := by
  have hD : D.Nonempty := ⟨u, hu⟩
  rw [removedBadBox, dite_eq_left hD, dite_eq_left hNear]
  intro hSafe
  apply hSafe
  intro i
  have hi : (u i).val ∈ badCoords D i := Finset.mem_image_of_mem (fun c ↦ (c i).val) hu
  exact ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩

/-- At each parent, use only the local bad-child pattern to select its
removed box. -/
noncomputable def routeObstacle {b : ℕ} (Good : (l : ℕ) → Child (b ^ l) → Prop)
    (l : ℕ) (p : Child (b ^ l)) : Option (Obstacle b) :=
  removedBadBox (badChildren Good l p)

theorem routeObstacle_empty {b : ℕ} (Good : (l : ℕ) → Child (b ^ l) → Prop)
    (l : ℕ) (p : Child (b ^ l)) (h : ∀ u, Good (l + 1) (nextPoint b l (p, u))) :
    routeObstacle Good l p = none := by
  have he : badChildren Good l p = ∅ := by
    ext u
    simp [h u]
  simp [routeObstacle, he]

theorem routeObstacle_safe_child {b : ℕ} {Good : (l : ℕ) → Child (b ^ l) → Prop}
    (hNear : ∀ l (p : Child (b ^ l)), Good l p → ∀ u v : Child b,
      ¬ Good (l + 1) (nextPoint b l (p, u)) → ¬ Good (l + 1) (nextPoint b l (p, v)) →
      ¬ Separated u v)
    (l : ℕ) (p : Child (b ^ l)) (u : Child b) (hp : Good l p)
    (hu : Safe (routeObstacle Good l p) u) : Good (l + 1) (nextPoint b l (p, u)) := by
  classical
  by_contra hBad
  have hD : ∀ y ∈ badChildren Good l p, ∀ z ∈ badChildren Good l p, ¬ Separated y z :=
    fun y hy z hz ↦ hNear l p hp y z ((mem_badChildren ..).1 hy) ((mem_badChildren ..).1 hz)
  exact not_safe_removedBadBox _ hD ((mem_badChildren ..).2 hBad) hu

end BoseEinstein.GoodSiteRouting
