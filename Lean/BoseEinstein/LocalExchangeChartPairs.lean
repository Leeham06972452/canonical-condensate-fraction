import BoseEinstein.LocalExchangeChart
import BoseEinstein.CuttingPotentialTransplant
import BoseEinstein.CuttingTilingGeometry

/-!
# Pair interactions around a local exchange cell

A point in the rotation support is separated from each chart face by
more than the interaction range. Its near neighbors are therefore in
the chart, and their pair tests use the same Cartesian distances in
either torus.
-/

namespace BoseEinstein

open Set

noncomputable section

/-- Common coordinates with at least the specified distance from every face. -/
def localExchangeInset (s δ : ℝ) : Set (Fin 3 → ℝ) :=
  univ.pi (fun _ ↦ Icc δ (s - δ))

theorem measurableSet_localExchangeInset (s δ : ℝ) : MeasurableSet (localExchangeInset s δ) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)

theorem localExchangeInset_subset {s δ : ℝ} (hδ : 0 < δ) :
    localExchangeInset s δ ⊆ localHalfOpenCube 0 s := by
  intro x hx j hj
  have hj' : δ ≤ x j ∧ x j ≤ s - δ := hx j hj
  simpa only [mem_Ico, Pi.zero_apply, zero_add] using
    And.intro (hδ.le.trans hj'.1) (hj'.2.trans_lt (sub_lt_self s hδ))

private theorem localExchange_abs_sub_le_of_inset {s δ : ℝ} {x y : Fin 3 → ℝ}
    (hx : x ∈ localExchangeInset s δ) (hy : y ∈ localHalfOpenCube 0 s) (j : Fin 3) :
    |x j - y j| ≤ s - δ := by
  have hX : δ ≤ x j ∧ x j ≤ s - δ := hx j (mem_univ j)
  have hY : 0 ≤ y j ∧ y j < s := by
    simpa only [mem_Ico, Pi.zero_apply, zero_add] using hy j (mem_univ j)
  exact abs_le.mpr ⟨by linarith [hX.1, hY.2], by linarith [hX.2, hY.1]⟩

theorem localExchangeProject_sub (L : SideLength) (a : Torus L) (x y : Fin 3 → ℝ) :
    localExchangeProject L a x - localExchangeProject L a y =
      localTorusPositionProject L (x - y) := by
  simp only [localExchangeProject, localTorusPositionProject_sub]
  abel

theorem torusDistance_localExchangeProject (L : SideLength) (a : Torus L) (x y : Fin 3 → ℝ) :
    torusDistance L (localExchangeProject L a x) (localExchangeProject L a y) =
      torusDistance L (localTorusPositionProject L x) (localTorusPositionProject L y) := by
  simp [torusDistance, localExchangeProject, Pi.add_apply, dist_add_right]

/-- The periodized potential of a pair with one point in the exchange inset is
its unperiodized value whenever the interaction range fits inside the margin. -/
theorem localExchangeProject_periodize_eq (L : SideLength) (a : Torus L)
    (w : BoundedRepulsion) {s δ : ℝ} (hL : s ≤ L.val) (hδ : w.range < δ)
    {x y : Fin 3 → ℝ} (hx : x ∈ localExchangeInset s δ) (hy : y ∈ localHalfOpenCube 0 s) :
    w.periodize L (localExchangeProject L a x - localExchangeProject L a y) =
      w.value (WithLp.toLp 2 (x - y)) := by
  rw [localExchangeProject_sub]
  exact boundedRepulsion_periodize_coe_eq_of_fits w L (x - y)
    (localExchange_abs_sub_le_of_inset hx hy) (by linarith)

/-- Transporting a pair from the common cell preserves its bounded pair
energy when one point lies in the exchange inset. -/
theorem localExchangeTransport_periodize_eq (L M : SideLength) (a : Torus L) (b : Torus M)
    (w : BoundedRepulsion) {s δ : ℝ} (hL : s ≤ L.val) (hM : s ≤ M.val) (hδ : w.range < δ)
    {x y : Torus L} (hx : localExchangeLift L a x ∈ localExchangeInset s δ)
    (hy : y ∈ localExchangeCell L a s) :
    w.periodize M (localExchangeTransport L M a b x - localExchangeTransport L M a b y) =
      w.periodize L (x - y) := by
  change w.periodize M (localExchangeProject M b (localExchangeLift L a x) -
    localExchangeProject M b (localExchangeLift L a y)) = _
  rw [localExchangeProject_periodize_eq M b w hM hδ hx hy]
  calc
    _ = w.periodize L (localExchangeProject L a (localExchangeLift L a x) -
          localExchangeProject L a (localExchangeLift L a y)) :=
      (localExchangeProject_periodize_eq L a w hL hδ hx hy).symm
    _ = _ := by simp only [localExchangeProject_lift]

private theorem localExchange_abs_sub_le_of_circleDist_le (L : SideLength) {x y r : ℝ}
    (hRoom : |x - y| < L.val - r)
    (hDist : dist (x : AddCircle L.val) (y : AddCircle L.val) ≤ r) :
    |x - y| ≤ r := by
  by_contra! hFar
  let g := min |x - y| (L.val - |x - y|)
  have hg : r < g := lt_min hFar (by linarith)
  have h₁ : g ≤ |x - y| := min_le_left _ _
  have h₂ : g ≤ L.val - |x - y| := min_le_right _ _
  have hGap : g ≤ dist (x : AddCircle L.val) (y : AddCircle L.val) := by
    rcases le_total y x with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁ h₂
      rw [dist_comm]
      exact addCircle_dist_ge_of_gap L h₁ (by linarith)
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₁ h₂
      exact addCircle_dist_ge_of_gap L (by linarith) (by linarith)
  exact (not_lt_of_ge (hGap.trans hDist)) hg

private theorem localExchangeProject_abs_sub_le_of_torusDistance_le
    (L : SideLength) (a : Torus L) {x y : Fin 3 → ℝ} {r : ℝ}
    (hRoom : ∀ j, |x j - y j| < L.val - r)
    (hDist : torusDistance L (localExchangeProject L a x) (localExchangeProject L a y) ≤ r)
    (j : Fin 3) : |x j - y j| ≤ r := by
  rw [torusDistance_localExchangeProject] at hDist
  exact localExchange_abs_sub_le_of_circleDist_le L (hRoom j)
    ((coordinateDist_le_torusDistance L (localTorusPositionProject L x)
      (localTorusPositionProject L y) j).trans hDist)

private theorem localExchangeProject_torusDistance_le_iff_of_room
    (L : SideLength) (a : Torus L) {x y : Fin 3 → ℝ} {r : ℝ}
    (hr : r ≤ L.val / 2) (hRoom : ∀ j, |x j - y j| < L.val - r) :
    torusDistance L (localExchangeProject L a x) (localExchangeProject L a y) ≤ r ↔
      positionDisplacementNorm (x - y) ≤ r := by
  constructor
  · intro hDist
    have hCoord := localExchangeProject_abs_sub_le_of_torusDistance_le L a hRoom hDist
    have hEq (j : Fin 3) :
        dist (x j : AddCircle L.val) (y j : AddCircle L.val) = |x j - y j| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      exact (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').2
        (by simpa only [abs_of_pos L.property] using (hCoord j).trans hr)
    rw [torusDistance_localExchangeProject, torusDistance] at hDist
    simpa only [localTorusPositionProject, hEq, sq_abs, positionDisplacementNorm, Pi.sub_apply] using hDist
  · intro h
    rw [torusDistance_localExchangeProject]
    exact (torusDistance_localTorusPositionProject_le L x y).trans h

theorem localExchangeProject_torusDistance_le_iff (L : SideLength) (a : Torus L)
    {s δ r : ℝ} (hL : s ≤ L.val) (hr : r < δ) {x y : Fin 3 → ℝ}
    (hx : x ∈ localExchangeInset s δ) (hy : y ∈ localHalfOpenCube 0 s) :
    torusDistance L (localExchangeProject L a x) (localExchangeProject L a y) ≤ r ↔
      positionDisplacementNorm (x - y) ≤ r := by
  have hX : δ ≤ x 0 ∧ x 0 ≤ s - δ := hx 0 (mem_univ 0)
  exact localExchangeProject_torusDistance_le_iff_of_room L a (by linarith [hX.1, hX.2])
    (fun j ↦ (localExchange_abs_sub_le_of_inset hx hy j).trans_lt (by linarith))

/-- Near-pair tests, including hard-core exclusion, are equivalent on
the original torus and the receiving torus in the exchange cell. -/
theorem localExchangeTransport_torusDistance_le_iff (L M : SideLength)
    (a : Torus L) (b : Torus M) {s δ r : ℝ} (hL : s ≤ L.val) (hM : s ≤ M.val) (hr : r < δ)
    {x y : Torus L} (hx : localExchangeLift L a x ∈ localExchangeInset s δ)
    (hy : y ∈ localExchangeCell L a s) :
    torusDistance M (localExchangeTransport L M a b x) (localExchangeTransport L M a b y) ≤ r ↔
      torusDistance L x y ≤ r := by
  have h := (localExchangeProject_torusDistance_le_iff M b hM hr hx hy).trans
    (localExchangeProject_torusDistance_le_iff L a hL hr hx hy).symm
  simpa only [localExchangeTransport, Function.comp_apply, localExchangeProject_lift] using h

/-- A mixed-input pair has the same proximity test whichever species
receives it, provided one input is in the rotation inset and the other
input is in the opposite chart. -/
theorem localExchangeTransport_mixed_torusDistance_le_iff (L M : SideLength)
    (a : Torus L) (b : Torus M) {s δ r : ℝ} (hL : s ≤ L.val) (hM : s ≤ M.val) (hr : r < δ)
    {x : Torus L} {y : Torus M} (hx : localExchangeLift L a x ∈ localExchangeInset s δ)
    (hy : y ∈ localExchangeCell M b s) :
    torusDistance M (localExchangeTransport L M a b x) y ≤ r ↔
      torusDistance L x (localExchangeTransport M L b a y) ≤ r := by
  have h := (localExchangeProject_torusDistance_le_iff M b hM hr hx hy).trans
    (localExchangeProject_torusDistance_le_iff L a hL hr hx hy).symm
  simpa only [localExchangeTransport, Function.comp_apply, localExchangeProject_lift] using h

/-- If a point in the inset has a near neighbor, the neighbor also belongs to
the common chart. In particular, exchange creates no near pair across a chart seam. -/
theorem localExchangeCell_mem_of_torusDistance_le (L : SideLength) (a : Torus L)
    {s δ r : ℝ} (hL : s ≤ L.val) (hr : r < δ) {x y : Torus L}
    (hx : localExchangeLift L a x ∈ localExchangeInset s δ)
    (hy : torusDistance L x y ≤ r) :
    y ∈ localExchangeCell L a s := by
  let X := localExchangeLift L a x
  let Y := localExchangeLift L a y
  have hyL (j : Fin 3) : 0 ≤ Y j ∧ Y j < L.val := liftedCoordinate_mem_Ico L ((y - a) j)
  have hX (j : Fin 3) : δ ≤ X j ∧ X j ≤ s - δ := hx j (mem_univ j)
  have hRoom (j : Fin 3) : |X j - Y j| < L.val - r := by
    rw [abs_lt]
    exact ⟨by linarith [(hX j).1, (hyL j).2], by linarith [(hX j).2, (hyL j).1]⟩
  have hDist : torusDistance L (localExchangeProject L a X) (localExchangeProject L a Y) ≤ r := by
    simpa only [X, Y, localExchangeProject_lift] using hy
  change Y ∈ localHalfOpenCube 0 s
  intro j _
  have hCoord := abs_le.mp (localExchangeProject_abs_sub_le_of_torusDistance_le L a hRoom hDist j)
  have hj : Y j < s := by linarith [hCoord.1, (hX j).2]
  simpa only [mem_Ico, Pi.zero_apply, zero_add] using And.intro (hyL j).1 hj

end
end BoseEinstein
