import BoseEinstein.RadialVacancyLocality

/-!
# Uniform displacement estimate for the radial vacancy map

When close chains are excluded, positive radial adjustments depend on
paths of bounded length. Thus the adjustment inherits a modulus of
continuity from the input trajectories with a factor independent of
the total particle number.
-/

namespace BoseEinstein

open Set

noncomputable section

variable {ι : Type*}

private theorem radialOffer_le_hardSphereRadialIncrease (L : SideLength) (a : ℝ)
    (z : Torus L) (X : ι → Torus L) {n : ℕ} (p : Fin (n + 1) → ι) :
    3 * a - torusDistance L z (X (p 0)) - clearancePathCost (hardSphereRadialCost L a X) p ≤
      hardSphereRadialIncrease L a z X (p (Fin.last n)) := by
  let r (j : ι) := 3 * a - torusDistance L z (X j)
  let c := hardSphereRadialCost L a X
  refine le_csSup ⟨max 0 (3 * a), ?_⟩ (Or.inr ⟨n, p, rfl, rfl⟩)
  rintro v (rfl | ⟨k, q, _, rfl⟩)
  · exact le_max_left _ _
  · have h₁ : 0 ≤ clearancePathCost c q := Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)
    have h₂ : r (q 0) ≤ 3 * a := sub_le_self _ (Real.sqrt_nonneg _)
    exact (sub_le_self _ h₁).trans (h₂.trans (le_max_right _ _))

set_option maxHeartbeats 700000 in
private theorem hardSphereRadialIncrease_le_add_of_no_closeChain [Fintype ι]
    (L : SideLength) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (z : Torus L)
    (X Y : ι → Torus L) (m : ℕ)
    (hNo : ∀ p : Fin (m + 1) → ι, Function.Injective p →
      torusDistance L z (X (p 0)) ≤ 3 * a →
      clearancePathCost (hardSphereRadialCost L a X) p ≤ 3 * a → False)
    (hMove : ∀ i, torusDistance L (X i) (Y i) ≤ δ) (i : ι) :
    hardSphereRadialIncrease L a z X i ≤ hardSphereRadialIncrease L a z Y i + (m : ℝ) * δ := by
  have hY : 0 ≤ hardSphereRadialIncrease L a z Y i := (hardSphereRadialIncrease_nonneg_and_clear L ha z Y i).1
  by_cases hX : 0 < hardSphereRadialIncrease L a z X i
  · obtain ⟨n, p, hn, _, hEnd, hValue⟩ :=
      exists_short_hardSphereRadialIncrease_witness L a z X m hNo i hX
    have hStep (i j : ι) : torusDistance L (Y i) (Y j) ≤ torusDistance L (X i) (X j) + 2 * δ := by
      have h₁ := torusDistance_triangle L (Y i) (X i) (Y j)
      have h₂ := torusDistance_triangle L (X i) (X j) (Y j)
      have h₃ := hMove i
      rw [torusDistance_comm L (X i) (Y i)] at h₃
      linarith [hMove j]
    have hCost (i j : ι) : hardSphereRadialCost L a Y i j ≤ hardSphereRadialCost L a X i j + δ := by
      unfold hardSphereRadialCost
      apply max_le
      · exact add_nonneg (le_max_left _ _) hδ
      · linarith [hStep i j, le_max_right (0 : ℝ) ((torusDistance L (X i) (X j) - a) / 2)]
    have hSum : clearancePathCost (hardSphereRadialCost L a Y) p ≤
        clearancePathCost (hardSphereRadialCost L a X) p + (n : ℝ) * δ := by
      unfold clearancePathCost
      have h := Finset.sum_le_sum (fun j : Fin n ↦ fun (_ : j ∈ Finset.univ) ↦ hCost (p j.castSucc) (p j.succ))
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hR := (torusDistance_triangle L z (X (p 0)) (Y (p 0))).trans
      (add_le_add_right (hMove (p 0)) _)
    have hOffer := radialOffer_le_hardSphereRadialIncrease L a z Y p
    rw [hEnd] at hOffer
    have hm : ((n : ℝ) + 1) * δ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hn) hδ
    linarith
  · exact (le_of_not_gt hX).trans (add_nonneg hY (mul_nonneg (Nat.cast_nonneg _) hδ))

/-- On configurations with no close chain of the specified length, the
radial increases change by at most that length times the maximum
motion of a particle. -/
theorem abs_hardSphereRadialIncrease_sub_le_of_no_closeChain [Fintype ι]
    (L : SideLength) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (z : Torus L)
    (X Y : ι → Torus L) (m : ℕ)
    (hNoX : ∀ p : Fin (m + 1) → ι, Function.Injective p →
      torusDistance L z (X (p 0)) ≤ 3 * a →
      clearancePathCost (hardSphereRadialCost L a X) p ≤ 3 * a → False)
    (hNoY : ∀ p : Fin (m + 1) → ι, Function.Injective p →
      torusDistance L z (Y (p 0)) ≤ 3 * a →
      clearancePathCost (hardSphereRadialCost L a Y) p ≤ 3 * a → False)
    (hMove : ∀ i, torusDistance L (X i) (Y i) ≤ δ) (i : ι) :
    |hardSphereRadialIncrease L a z X i - hardSphereRadialIncrease L a z Y i| ≤ (m : ℝ) * δ := by
  have hMove' (j : ι) : torusDistance L (Y j) (X j) ≤ δ := by rw [torusDistance_comm]; exact hMove j
  have h₁ := hardSphereRadialIncrease_le_add_of_no_closeChain L ha hδ z X Y m hNoX hMove i
  have h₂ := hardSphereRadialIncrease_le_add_of_no_closeChain L ha hδ z Y X m hNoY hMove' i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end BoseEinstein
