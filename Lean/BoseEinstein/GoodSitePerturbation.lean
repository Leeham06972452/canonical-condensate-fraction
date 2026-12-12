import BoseEinstein.DeletionTransportAcceptedTorusMixture
import BoseEinstein.DeletionTransportRetainedGeometry
import BoseEinstein.DeletionTransportRetainedUnary
import BoseEinstein.TorusLocalPosition

/-!
# Stability of the retained cut positions

For the retained phase-zero positions of the conditional Gibbs law, a
local displacement spends its Euclidean length from each incident distance
margin. This controls both the fixed exclusions and the pair exclusions,
including for displacements that cross the periodic seam.
-/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory Set
open scoped ENNReal

noncomputable section

@[simp] theorem torusProjectLocalPosition_zero (L : SideLength) (x : Torus L) :
    torusProjectLocalPosition L x 0 = x := by
  funext j
  change ((0 : ℝ) : AddCircle L.val) + x j = x j
  simp

/-- A displacement in centered coordinates costs at most its Euclidean length. -/
theorem torusDistance_projectLocalPosition_le (L : SideLength) (x : Torus L) (v : Position) :
    torusDistance L (torusProjectLocalPosition L x v) x ≤ ‖v‖ := by
  rw [torusDistance, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change dist ((v j : AddCircle L.val) + x j) (x j) ^ 2 ≤ ‖v j‖ ^ 2
  rw [Real.norm_eq_abs]
  have h : dist ((v j : AddCircle L.val) + x j) (x j) =
      dist (v j : AddCircle L.val) ((0 : ℝ) : AddCircle L.val) := by
    rw [AddCircle.coe_zero, ← dist_add_right (v j : AddCircle L.val) 0 (x j), zero_add]
  rw [h]
  exact pow_le_pow_left₀ dist_nonneg (by simpa only [sub_zero] using circleDist_project_le L (v j) 0) 2

private theorem abs_torusDistance_sub_le (L : SideLength) (x y x' y' : Torus L) :
    |torusDistance L x' y' - torusDistance L x y| ≤
      torusDistance L x' x + torusDistance L y' y := by
  rw [abs_le]
  have hy := torusDistance_comm L y' y
  have hx := torusDistance_comm L x' x
  exact ⟨by linarith only [torusDistance_triangle L x x' y,
      torusDistance_triangle L x' y' y, hx],
    by linarith only [torusDistance_triangle L x' x y',
      torusDistance_triangle L x y y', hy]⟩

/-- The same displacement estimate covers a fixed endpoint by taking its
displacement vector to be zero. -/
theorem abs_torusDistance_projectLocalPosition_sub_le (L : SideLength)
    (x y : Torus L) (v w : Position) :
    |torusDistance L (torusProjectLocalPosition L x v) (torusProjectLocalPosition L y w) -
      torusDistance L x y| ≤ ‖v‖ + ‖w‖ :=
  (abs_torusDistance_sub_le L x y _ _).trans
    (add_le_add (torusDistance_projectLocalPosition_le L x v)
      (torusDistance_projectLocalPosition_le L y w))

/-- An exclusion can change only when the original distance is within the
sum of the two displacements of the cutoff. -/
theorem deletionTorusExclusion_projectLocalPosition_iff_of_margin (L : SideLength)
    (x y : Torus L) (v w : Position) {s : ℝ}
    (hMargin : ‖v‖ + ‖w‖ < |torusDistance L x y - s|) :
    torusProjectLocalPosition L y w ∈
      deletionTorusExclusionBall L (torusProjectLocalPosition L x v) s ↔
      y ∈ deletionTorusExclusionBall L x s := by
  have h := abs_le.mp (abs_torusDistance_projectLocalPosition_sub_le L x y v w)
  change torusDistance L (torusProjectLocalPosition L x v) (torusProjectLocalPosition L y w) ≤ s ↔
    torusDistance L x y ≤ s
  rcases le_or_gt (torusDistance L x y) s with hd | hd
  · rw [abs_of_nonpos (sub_nonpos.mpr hd)] at hMargin
    exact ⟨fun _ ↦ hd, fun _ ↦ by linarith only [h.2, hMargin]⟩
  · rw [abs_of_pos (sub_pos.mpr hd)] at hMargin
    exact ⟨fun hp ↦ False.elim (by linarith only [h.1, hMargin, hp]), fun hp ↦ (hd.not_ge hp).elim⟩

/-- Moving the center changes the closed exclusion ball by a set whose volume
is linear in the displacement at a fixed exclusion radius. -/
theorem volume_deletionTorusExclusion_change_le (L : SideLength) (x : Torus L)
    (v : Position) {s : ℝ} (hs : 0 ≤ s) :
    (volume : Measure (Torus L))
      {y | ¬ (y ∈ deletionTorusExclusionBall L (torusProjectLocalPosition L x v) s ↔
        y ∈ deletionTorusExclusionBall L x s)} ≤
      ENNReal.ofReal (8 * Real.pi * (s + ‖v‖) ^ 2 * ‖v‖) := by
  let a := max 0 (s - ‖v‖)
  have ha : 0 ≤ a := le_max_left _ _
  have hR : a ≤ s + ‖v‖ := by
    exact max_le (add_nonneg hs (norm_nonneg _)) (by linarith only [norm_nonneg v])
  have hWidth : s + ‖v‖ - a ≤ 2 * ‖v‖ := by
    have hMin : s - ‖v‖ ≤ a := le_max_right _ _
    linarith only [hMin]
  calc
    _ ≤ (volume : Measure (Torus L)) {y | a ≤ torusDistance L x y ∧ torusDistance L x y ≤ s + ‖v‖} := by
      apply measure_mono
      intro y hy
      have hd : |torusDistance L x y - s| ≤ ‖v‖ := by
        by_contra! h
        apply hy
        simpa only [torusProjectLocalPosition_zero, norm_zero, add_zero] using
          deletionTorusExclusion_projectLocalPosition_iff_of_margin L x y v 0 (s := s) (by simpa using h)
      have habs := abs_le.mp hd
      exact ⟨max_le (Real.sqrt_nonneg _) (by linarith only [habs.1]), by linarith only [habs.2]⟩
    _ ≤ ENNReal.ofReal (4 * Real.pi * (s + ‖v‖) ^ 2 * (s + ‖v‖ - a)) :=
      volume_torusShell_le L x ha hR
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ 4 * Real.pi * (s + ‖v‖) ^ 2 * (2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left hWidth (by positivity)
        _ = _ := by ring)

/-- The original strict margins suffice for joint admissibility under local
shifts. With all but one or two vectors zero, the budget for every untouched
pair is exactly the original cutoff. -/
theorem retainedCutPositions_projectLocalPosition_allowed {I F : Type*} (L : SideLength)
    (fixed : Finset F) (center : F → Torus L) (x : I → Torus L) (v : I → Position) {s : ℝ}
    (hFixed : ∀ i, x i ∈ deletionRetainedFixedAllowed L fixed center (s + ‖v i‖))
    (hPair : ∀ i j, i ≠ j → s + (‖v i‖ + ‖v j‖) < torusDistance L (x i) (x j)) :
    (∀ i, torusProjectLocalPosition L (x i) (v i) ∈ deletionRetainedFixedAllowed L fixed center s) ∧
      ∀ i j, i ≠ j → s < torusDistance L
        (torusProjectLocalPosition L (x i) (v i)) (torusProjectLocalPosition L (x j) (v j)) := by
  have hLower (a b : Torus L) (p q : Position) :=
    (abs_le.mp (abs_torusDistance_projectLocalPosition_sub_le L a b p q)).1
  constructor
  · simp only [deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion,
      deletionTorusExclusionBall, mem_ofPred_eq] at hFixed ⊢
    rintro i ⟨k, hk, hDist⟩
    refine hFixed i ⟨k, hk, ?_⟩
    have h := hLower (center k) (x i) 0 (v i)
    simp only [torusProjectLocalPosition_zero, norm_zero, zero_add] at h
    linarith only [h, hDist]
  · intro i j hij
    linarith only [hPair i j hij, hLower (x i) (x j) (v i) (v j)]

/-- With a strict margin at each incident exclusion, the shifted retained
configuration has the product of its unary factors in the frozen Gibbs law. -/
theorem deletionFrozenTorusWeight_projectLocalPosition_eq_prod {I F : Type*}
    [Fintype I] [DecidableEq I] (L : SideLength) (fixed : Finset F) (center : F → Torus L)
    (f : I → Torus L → ℝ) (x : I → Torus L) (v : I → Position) {s : ℝ}
    (hFixed : ∀ i, x i ∈ deletionRetainedFixedAllowed L fixed center (s + ‖v i‖))
    (hPair : ∀ i j, i ≠ j → s + (‖v i‖ + ‖v j‖) < torusDistance L (x i) (x j)) :
    deletionFrozenTorusWeight L s fixed center f (fun i ↦ torusProjectLocalPosition L (x i) (v i)) =
      ∏ i, f i (torusProjectLocalPosition L (x i) (v i)) := by
  obtain ⟨hf, hp⟩ := retainedCutPositions_projectLocalPosition_allowed L fixed center x v hFixed hPair
  rw [deletionFrozenTorusWeight, deletionCompleteGibbsWeight_eq_indicator,
    ite_eq_left (fun i j hij ↦ not_le.mpr (hp i j hij))]
  exact Finset.prod_congr rfl (fun i _ ↦ indicator_of_mem (hf i) _)

/-- A position in the home cell or a periodic face neighbor has room for a
displacement of up to two mesh widths inside both `6r` endpoint balls. -/
theorem retainedAnchors_distance_le_of_projectLocalPosition (L : SideLength) {m : ℕ} (hm : 0 < m)
    {i j : Child m} {a b x : Torus L} (ha : a ∈ torusMeshCell L i) (hx : x ∈ torusMeshCell L j)
    (hHome : i = j ∨ (periodicGrid m).Adj i j)
    (hRetained : torusDistance L a b ≤ torusMeshWidth L m) (v : Position)
    (hv : ‖v‖ ≤ 2 * torusMeshWidth L m) :
    torusDistance L a (torusProjectLocalPosition L x v) ≤ 6 * torusMeshWidth L m ∧
      torusDistance L b (torusProjectLocalPosition L x v) ≤ 6 * torusMeshWidth L m := by
  obtain ⟨hIn, hOut⟩ := retainedAnchors_distance_le_of_mem_home_or_face L hm ha hx hHome hRetained
  have hShift := (torusDistance_projectLocalPosition_le L x v).trans hv
  rw [torusDistance_comm] at hShift
  exact ⟨by linarith only [torusDistance_triangle L a x (torusProjectLocalPosition L x v), hIn, hShift],
    by linarith only [torusDistance_triangle L b x (torusProjectLocalPosition L x v), hOut, hShift]⟩

end
end BoseEinstein
