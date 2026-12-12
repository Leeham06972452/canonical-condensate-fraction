import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Radial displacements for clearing a hard-sphere vacancy

A path of neighboring particles propagates the required radial increases.
The resulting differences are bounded by the edge costs. This bound
preserves half the clearance in a radial displacement.
-/

namespace BoseEinstein

noncomputable section

open scoped RealInnerProductSpace
open Set

section RadialGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem norm_sub_radial_sq (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖r • u - s • v‖ ^ 2 = (r - s) ^ 2 + 2 * r * s * (1 - ⟪u, v⟫) := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hr, abs_of_nonneg hs, hu, hv, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Moving two points outward by the same distance along their respective
rays cannot reduce their distance. -/
theorem norm_sub_le_norm_sub_equal_radial_increase (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r s m : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    ‖r • u - s • v‖ ≤ ‖(r + m) • u - (s + m) • v‖ := by
  have hInn : 0 ≤ 1 - ⟪u, v⟫ := by simpa only [hu, hv, mul_one, sub_nonneg] using real_inner_le_norm u v
  have hMul : r * s ≤ (r + m) * (s + m) := mul_le_mul (le_add_of_nonneg_right hm)
    (le_add_of_nonneg_right hm) hs (add_nonneg hr hm)
  have hTerm := mul_le_mul_of_nonneg_right hMul hInn
  have hSq : ‖r • u - s • v‖ ^ 2 ≤ ‖(r + m) • u - (s + m) • v‖ ^ 2 := by
    rw [norm_sub_radial_sq u v hu hv hr hs, norm_sub_radial_sq u v hu hv (add_nonneg hr hm) (add_nonneg hs hm)]
    nlinarith only [hTerm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hSq

/-- For unequal outward radial increases, the possible loss of distance
is at most the difference of the increases. -/
theorem norm_sub_radial_increase_ge (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r s p q : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ‖r • u - s • v‖ - |p - q| ≤ ‖(r + p) • u - (s + q) • v‖ := by
  let m := min p q
  let a := (r + m) • u - (s + m) • v
  let b := (r + p) • u - (s + q) • v
  have hm : 0 ≤ m := le_min hp hq
  have hNorm : ‖r • u - s • v‖ ≤ ‖a‖ := norm_sub_le_norm_sub_equal_radial_increase u v hu hv hr hs hm
  have hDisplacement : ‖a - b‖ ≤ |p - q| := by
    have heq : a - b = (m - p) • u - (m - q) • v := by
      dsimp only [a, b]
      module
    rw [heq]
    refine (norm_sub_le _ _).trans_eq ?_
    simp only [norm_smul, Real.norm_eq_abs, hu, hv, mul_one]
    rcases le_total p q with h | h
    · simp only [m, min_eq_left h, sub_self, abs_zero, zero_add]
    · simp only [m, min_eq_right h, sub_self, abs_zero, add_zero, abs_sub_comm q p]
  have hTri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    nth_rw 1 [← sub_add_cancel a b]
    exact norm_add_le _ _
  linarith

/-- An edge cost equal to half the excess clearance preserves at least
half of the excess during the radial displacement. -/
theorem radial_increase_preserves_clearance (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r s p q R : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : |p - q| ≤ (‖r • u - s • v‖ - R) / 2) :
    (‖r • u - s • v‖ + R) / 2 ≤ ‖(r + p) • u - (s + q) • v‖ := by
  linarith [norm_sub_radial_increase_ge u v hu hv hr hs hp hq]

end RadialGeometry

section EdgeCosts

variable {ι : Type*}

/-- Total cost along a list of successive particle labels. -/
def clearancePathCost (c : ι → ι → ℝ) {n : ℕ} (p : Fin (n + 1) → ι) : ℝ :=
  ∑ i : Fin n, c (p i.castSucc) (p i.succ)

/-- The path offers at a particle label, including zero. -/
def radialIncreaseOffers (a : ι → ℝ) (c : ι → ι → ℝ) (j : ι) : Set ℝ :=
  {v | v = 0 ∨ ∃ (n : ℕ) (p : Fin (n + 1) → ι), p (Fin.last n) = j ∧ v = a (p 0) - clearancePathCost c p}

/-- The least nonnegative outward increase satisfying the path offers. -/
def radialIncrease (a : ι → ℝ) (c : ι → ι → ℝ) (j : ι) : ℝ :=
  sSup (radialIncreaseOffers a c j)

private theorem radialIncreaseOffers_bddAbove (a : ι → ℝ) (c : ι → ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ i, a i ≤ R) (hC : ∀ i j, 0 ≤ c i j) (i : ι) :
    BddAbove (radialIncreaseOffers a c i) := by
  refine ⟨R, ?_⟩
  intro v hv
  rcases hv with h | ⟨n, p, _, h⟩
  · rwa [h]
  · have hp : 0 ≤ clearancePathCost c p := Finset.sum_nonneg fun _ _ ↦ hC _ _
    rw [h]
    exact (sub_le_self _ hp).trans (hA _)

theorem radialIncrease_nonneg_and_ge (a : ι → ℝ) (c : ι → ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ i, a i ≤ R) (hC : ∀ i j, 0 ≤ c i j) (i : ι) :
    0 ≤ radialIncrease a c i ∧ a i ≤ radialIncrease a c i := by
  have hb := radialIncreaseOffers_bddAbove a c hR hA hC i
  refine ⟨le_csSup hb (Or.inl rfl), le_csSup hb (Or.inr ⟨0, fun _ ↦ i, rfl, ?_⟩)⟩
  simp [clearancePathCost]

private theorem clearancePathCost_snoc (c : ι → ι → ℝ) {n : ℕ} (p : Fin (n + 1) → ι) (j : ι) :
    clearancePathCost c (Fin.snoc p j) = clearancePathCost c p + c (p (Fin.last n)) j := by
  unfold clearancePathCost
  rw [Fin.sum_univ_castSucc]
  have hTerm (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  simp_rw [hTerm, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

private theorem radialIncrease_sub_le_cost (a : ι → ℝ) (c : ι → ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ i, a i ≤ R) (hC : ∀ i j, 0 ≤ c i j) (i j : ι) :
    radialIncrease a c i - radialIncrease a c j ≤ c i j := by
  apply sub_le_iff_le_add.mpr
  unfold radialIncrease
  have hNonempty : (radialIncreaseOffers a c i).Nonempty := ⟨0, Or.inl rfl⟩
  refine csSup_le hNonempty fun v hv ↦ ?_
  rcases hv with h | ⟨n, p, hp, h⟩
  · rw [h]
    exact add_nonneg (hC i j) (radialIncrease_nonneg_and_ge a c hR hA hC j).1
  · have hNew : v - c i j ∈ radialIncreaseOffers a c j := by
      refine Or.inr ⟨n + 1, Fin.snoc p j, by simp only [Fin.snoc_last], ?_⟩
      have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := Fin.ext rfl
      rw [h0, Fin.snoc_castSucc, clearancePathCost_snoc, hp, h]
      ring
    have hle := sub_le_iff_le_add.mp (le_csSup (radialIncreaseOffers_bddAbove a c hR hA hC j) hNew)
    simpa only [add_comm] using hle

/-- Appending either orientation of one edge bounds the difference of
the assigned radial increases by that edge's cost. -/
theorem abs_radialIncrease_sub_le_cost (a : ι → ℝ) (c : ι → ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ i, a i ≤ R) (hC : ∀ i j, 0 ≤ c i j)
    (hSymm : ∀ i j, c i j = c j i) (i j : ι) :
    |radialIncrease a c i - radialIncrease a c j| ≤ c i j := by
  have h₁ := radialIncrease_sub_le_cost a c hR hA hC i j
  have h₂ := radialIncrease_sub_le_cost a c hR hA hC j i
  rw [hSymm j i] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

end EdgeCosts

end
