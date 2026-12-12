import BoseEinstein.RadialSimplePaths
import BoseEinstein.HardSphereVacancyInsertion

/-!
# Locality of the radial vacancy deformation

Positive displacement requires a short, low-clearance path from the
center. The bounds also give zero displacement at a cut whose positions
are all already outside the clearing radius.
-/

namespace BoseEinstein

open Set

noncomputable section

variable {ι : Type*}

/-- Half of the nonnegative gap of a pair, used as an edge cost. -/
def hardSphereRadialCost (L : SideLength) (a : ℝ) (X : ι → Torus L) (i j : ι) : ℝ :=
  max 0 ((torusDistance L (X i) (X j) - a) / 2)

/-- The amount moved outwards along a particle's ray from the vacancy center. -/
def hardSphereRadialIncrease (L : SideLength) (a : ℝ) (z : Torus L) (X : ι → Torus L) (i : ι) : ℝ :=
  radialIncrease (fun j ↦ 3 * a - torusDistance L z (X j)) (hardSphereRadialCost L a X) i

private theorem hardSphereRadialCost_nonneg (L : SideLength) (a : ℝ) (X : ι → Torus L) (i j : ι) :
    0 ≤ hardSphereRadialCost L a X i j := le_max_left _ _

private theorem hardSphereRadialOffer_le (L : SideLength) (a : ℝ) (z : Torus L) (X : ι → Torus L) (i : ι) :
    3 * a - torusDistance L z (X i) ≤ 3 * a := sub_le_self _ (Real.sqrt_nonneg _)

/-- The displacement clears the chosen inner ball. -/
theorem hardSphereRadialIncrease_nonneg_and_clear (L : SideLength) {a : ℝ} (ha : 0 ≤ a)
    (z : Torus L) (X : ι → Torus L) (i : ι) :
    0 ≤ hardSphereRadialIncrease L a z X i ∧ 3 * a ≤ torusDistance L z (X i) + hardSphereRadialIncrease L a z X i := by
  have h := radialIncrease_nonneg_and_ge (fun j ↦ 3 * a - torusDistance L z (X j))
    (hardSphereRadialCost L a X) (R := 3 * a) (by positivity)
    (hardSphereRadialOffer_le L a z X) (hardSphereRadialCost_nonneg L a X) i
  exact ⟨h.1, by unfold hardSphereRadialIncrease; linarith [h.2]⟩

/-- The two displacements differ by at most half their initial clearance. -/
theorem abs_hardSphereRadialIncrease_sub_le (L : SideLength) {a : ℝ} (ha : 0 ≤ a)
    (z : Torus L) (X : ι → Torus L) (i j : ι) (hGap : a ≤ torusDistance L (X i) (X j)) :
    |hardSphereRadialIncrease L a z X i - hardSphereRadialIncrease L a z X j|
      ≤ (torusDistance L (X i) (X j) - a) / 2 := by
  have hSym (i j : ι) : hardSphereRadialCost L a X i j = hardSphereRadialCost L a X j i := by
    unfold hardSphereRadialCost
    rw [torusDistance_comm]
  have h := abs_radialIncrease_sub_le_cost (fun j ↦ 3 * a - torusDistance L z (X j))
    (hardSphereRadialCost L a X) (R := 3 * a) (by positivity)
    (hardSphereRadialOffer_le L a z X) (hardSphereRadialCost_nonneg L a X) hSym i j
  have hCost : hardSphereRadialCost L a X i j = (torusDistance L (X i) (X j) - a) / 2 :=
    max_eq_right (div_nonneg (sub_nonneg.mpr hGap) (by norm_num : (0 : ℝ) ≤ 2))
  rw [hCost] at h
  exact h

/-- A cut configuration with no center within the clearing radius is fixed. -/
theorem hardSphereRadialIncrease_eq_zero_of_cut (L : SideLength) {a : ℝ} (ha : 0 ≤ a)
    (z : Torus L) (X : ι → Torus L) (hCut : ∀ i, 3 * a ≤ torusDistance L z (X i)) (i : ι) :
    hardSphereRadialIncrease L a z X i = 0 := by
  apply le_antisymm _ (hardSphereRadialIncrease_nonneg_and_clear L ha z X i).1
  unfold hardSphereRadialIncrease radialIncrease
  have hZero : (radialIncreaseOffers (fun j ↦ 3 * a - torusDistance L z (X j))
      (hardSphereRadialCost L a X) i).Nonempty := ⟨0, Or.inl rfl⟩
  refine csSup_le hZero (fun v hv ↦ ?_)
  rcases hv with hv | ⟨n, p, _, hv⟩
  · rw [hv]
  · rw [hv]
    have hCost : 0 ≤ clearancePathCost (hardSphereRadialCost L a X) p :=
      Finset.sum_nonneg (fun _ _ ↦ hardSphereRadialCost_nonneg L a X _ _)
    exact (sub_le_self _ hCost).trans (sub_nonpos.mpr (hCut (p 0)))

set_option maxHeartbeats 650000 in
/-- Excluding a close chain of `m` links gives a shorter path attaining
every positive radial increase. -/
theorem exists_short_hardSphereRadialIncrease_witness [Fintype ι]
    (L : SideLength) (a : ℝ) (z : Torus L) (X : ι → Torus L) (m : ℕ)
    (hNo : ∀ p : Fin (m + 1) → ι, Function.Injective p →
      torusDistance L z (X (p 0)) ≤ 3 * a →
      clearancePathCost (hardSphereRadialCost L a X) p ≤ 3 * a → False)
    (i : ι) (hPos : 0 < hardSphereRadialIncrease L a z X i) :
    ∃ (n : ℕ) (p : Fin (n + 1) → ι), n < m ∧ Function.Injective p ∧ p (Fin.last n) = i ∧
      hardSphereRadialIncrease L a z X i =
        3 * a - torusDistance L z (X (p 0)) - clearancePathCost (hardSphereRadialCost L a X) p := by
  let r (j : ι) := torusDistance L z (X j)
  let c := hardSphereRadialCost L a X
  obtain ⟨n, p, hInject, hLast, hValue⟩ := exists_simple_radialIncrease_witness
    (fun j ↦ 3 * a - r j) c (hardSphereRadialCost_nonneg L a X) i hPos
  have hCost₀ : 0 ≤ clearancePathCost c p := Finset.sum_nonneg (fun _ _ ↦ hardSphereRadialCost_nonneg L a X _ _)
  have hr₀ : 0 ≤ r (p 0) := Real.sqrt_nonneg _
  have hShift : 0 < 3 * a - r (p 0) - clearancePathCost c p := hValue ▸ hPos
  have hStart : r (p 0) < 3 * a := by linarith
  have hCost : clearancePathCost c p < 3 * a := by linarith
  have hn : n < m := by
    by_contra! hm
    let q (j : Fin (m + 1)) := p (Fin.castLE (Nat.succ_le_succ hm) j)
    have hq : Function.Injective q := fun _ _ h ↦ Fin.ext (congrArg (fun j : Fin (n + 1) ↦ j.val) (hInject h))
    have hPrefix : clearancePathCost c q ≤ clearancePathCost c p :=
      clearancePathCost_prefix_le c (hardSphereRadialCost_nonneg L a X) hm p
    exact hNo q hq hStart.le (hPrefix.trans hCost.le)
  exact ⟨n, p, hn, hInject, hLast, hValue⟩

set_option maxHeartbeats 650000 in
/-- Excluding a simple close chain of `m` links confines positive radial
displacements to the neighborhood of radius `(m + 9) * a`. -/
theorem hardSphereRadialIncrease_lt_radius_of_no_closeChain [Fintype ι]
    (L : SideLength) {a : ℝ} (ha : 0 < a) (z : Torus L) (X : ι → Torus L) (m : ℕ)
    (hNo : ∀ p : Fin (m + 1) → ι, Function.Injective p →
      torusDistance L z (X (p 0)) ≤ 3 * a →
      clearancePathCost (hardSphereRadialCost L a X) p ≤ 3 * a → False)
    (i : ι) (hPos : 0 < hardSphereRadialIncrease L a z X i) :
    torusDistance L z (X i) < ((m : ℝ) + 9) * a := by
  let r (j : ι) := torusDistance L z (X j)
  let c := hardSphereRadialCost L a X
  obtain ⟨n, p, hn, _, hLast, hValue⟩ := exists_short_hardSphereRadialIncrease_witness L a z X m hNo i hPos
  have hShift : 0 < 3 * a - r (p 0) - clearancePathCost c p := hValue ▸ hPos
  have hStartRadius : r (p 0) + 2 * clearancePathCost c p < 9 * a := by
    have h₀ : 0 ≤ r (p 0) := Real.sqrt_nonneg _
    linarith
  have hEdge (j k : ι) : r k ≤ r j + a + 2 * c j k := by
    have hTri : r k ≤ r j + torusDistance L (X j) (X k) := torusDistance_triangle L z (X j) (X k)
    have hC : (torusDistance L (X j) (X k) - a) / 2 ≤ c j k := le_max_right _ _
    linarith
  have hRadius := radius_le_add_clearancePathCost r c a hEdge p
  rw [hLast] at hRadius
  have hN : (n : ℝ) * a ≤ (m : ℝ) * a :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) ha.le
  change r i < _
  linarith

end
end BoseEinstein
