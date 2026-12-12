import BoseEinstein.SparseProbeDirectChart
import BoseEinstein.SparseProbeGeometry

/-! Use relative unit anchor cells in a common Euclidean chart of
each triple coarse cube. -/

namespace BoseEinstein

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.GaussianPacking

open private staticProbeCenteredDisplacement staticProbeCenteredDisplacement_project
  from BoseEinstein.StaticProbeRootCenteredGeometry
open private torusDistance_le_of_coordinateDist_le from BoseEinstein.SparseProbeGeometry

noncomputable section

/-- All triple cubes of side `3*H` use the same set of relative indices. -/
abbrev SparseProbeAnchorOffset (H : ℝ) := Fin 3 → Fin (⌈3 * H⌉₊ + 1)

/-- The Euclidean representative of an anchor relative to its coarse cube. -/
def sparseProbeCoarseLift (L : SideLength) (origin : Point) (x : Torus L) : Point :=
  origin + staticProbeCenteredDisplacement L (localTorusPositionProject L origin) x

theorem sparseProbeCoarseLift_project (L : SideLength) (origin : Point) (x : Torus L) :
    localTorusPositionProject L (sparseProbeCoarseLift L origin x) = x := by
  unfold sparseProbeCoarseLift
  rw [localTorusPositionProject_add]
  funext j
  change _ + ((staticProbeCenteredDisplacement L _ x j : ℝ) : AddCircle L.val) = x j
  rw [staticProbeCenteredDisplacement_project, add_sub_cancel]

private theorem measurable_sparseProbeCenteredDisplacement_coord (L : SideLength) (a : Torus L) (j : Fin 3) :
    Measurable (fun x ↦ staticProbeCenteredDisplacement L a x j) :=
  measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc L.val (-L.val / 2)).measurable.comp
    ((measurable_pi_apply j).sub (measurable_const (a := a j))))

theorem measurable_sparseProbeCoarseLift (L : SideLength) (origin : Point) :
    Measurable (sparseProbeCoarseLift L origin) :=
  measurable_const.add (Measurable.of_eval (measurable_sparseProbeCenteredDisplacement_coord L _))

/-- The midpoint of a relative anchor cell in the coarse chart. -/
def sparseProbeAnchorOffsetCenter (H : ℝ) (origin : Point) (c : SparseProbeAnchorOffset H) : Point :=
  fun j ↦ origin j + ((c j).val : ℝ) - 3 * H / 2 + 1 / 2

/-- Half-open unit cells in each triple cube chart. -/
def sparseProbeRelativeAnchorCell (L : SideLength) (H : ℝ) (origin : Point)
    (c : SparseProbeAnchorOffset H) : Set (Torus L) :=
  {x | ∀ j, staticProbeCenteredDisplacement L (localTorusPositionProject L origin) x j + 3 * H / 2 ∈
    Ico ((c j).val : ℝ) ((c j).val + 1 : ℝ)}

theorem measurableSet_sparseProbeRelativeAnchorCell (L : SideLength) (H : ℝ) (origin : Point)
    (c : SparseProbeAnchorOffset H) : MeasurableSet (sparseProbeRelativeAnchorCell L H origin c) := by
  have hEq : sparseProbeRelativeAnchorCell L H origin c = ⋂ j : Fin 3,
      (fun x ↦ staticProbeCenteredDisplacement L (localTorusPositionProject L origin) x j + 3 * H / 2) ⁻¹'
        Ico ((c j).val : ℝ) ((c j).val + 1 : ℝ) := by
    ext x
    simp only [sparseProbeRelativeAnchorCell, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦ measurableSet_Ico.preimage
    ((measurable_sparseProbeCenteredDisplacement_coord L _ j).add_const _)

/-- Each point in the relative unit cell has a lift within half a
unit of the deterministic center in every coordinate. -/
theorem sparseProbeCoarseLift_dist_anchorOffsetCenter_le (L : SideLength) (H : ℝ) (origin : Point)
    (c : SparseProbeAnchorOffset H) {x : Torus L} (hx : x ∈ sparseProbeRelativeAnchorCell L H origin c) :
    ∀ j, |sparseProbeCoarseLift L origin x j - sparseProbeAnchorOffsetCenter H origin c j| ≤ 1 / 2 := by
  intro j
  have h := hx j
  change |origin j + staticProbeCenteredDisplacement L (localTorusPositionProject L origin) x j -
    (origin j + ((c j).val : ℝ) - 3 * H / 2 + 1 / 2)| ≤ _
  exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The relative cells are disjoint, including across the torus seam. -/
theorem pairwise_disjoint_sparseProbeRelativeAnchorCell (L : SideLength) (H : ℝ) (origin : Point) :
    Pairwise (fun i j ↦ Disjoint (sparseProbeRelativeAnchorCell L H origin i)
      (sparseProbeRelativeAnchorCell L H origin j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  apply hij
  funext d
  apply Fin.ext
  have hi' := hi d
  have hj' := hj d
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hs : ((i d).val : ℝ) + 1 ≤ (j d).val := by exact_mod_cast hlt
    linarith only [hi'.2, hj'.1, hs]
  · have hs : ((j d).val : ℝ) + 1 ≤ (i d).val := by exact_mod_cast hgt
    linarith only [hi'.1, hj'.2, hs]

private theorem sparseProbeCenteredDisplacement_abs_eq_coordinateDist (L : SideLength)
    (a x : Torus L) (j : Fin 3) : |staticProbeCenteredDisplacement L a x j| = dist (a j) (x j) := by
  let z := staticProbeCenteredDisplacement L a x j
  have hz := ((AddCircle.equivIoc L.val (-L.val / 2)) (x j - a j)).property
  change -L.val / 2 < z ∧ z ≤ -L.val / 2 + L.val at hz
  have hAbs : |z| ≤ L.val / 2 := abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  rw [dist_comm, dist_eq_norm, ← staticProbeCenteredDisplacement_project]
  exact ((AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
    (by simpa only [abs_of_pos L.property] using hAbs)).symm

/-- Each point in the physical triple cube has a unique relative cell. -/
theorem sparseProbeRelativeAnchorCell_cover (L : SideLength) {H : ℝ}
    (origin : Point) {x : Torus L}
    (hx : ∀ j, dist (localTorusPositionProject L origin j) (x j) ≤ 3 * H / 2) :
    ∃ c : SparseProbeAnchorOffset H, x ∈ sparseProbeRelativeAnchorCell L H origin c := by
  let t (j : Fin 3) := staticProbeCenteredDisplacement L (localTorusPositionProject L origin) x j + 3 * H / 2
  have ht (j : Fin 3) : 0 ≤ t j ∧ t j ≤ 3 * H := by
    have h := hx j
    rw [← sparseProbeCenteredDisplacement_abs_eq_coordinateDist] at h
    exact ⟨by unfold t; linarith only [(abs_le.mp h).1], by unfold t; linarith only [(abs_le.mp h).2]⟩
  have ht' (j : Fin 3) : t j < ((⌈3 * H⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [(ht j).2, Nat.le_ceil (3 * H)]
  let c (j : Fin 3) : Fin (⌈3 * H⌉₊ + 1) := ⟨⌊t j⌋₊, (Nat.floor_lt (ht j).1).2 (ht' j)⟩
  exact ⟨c, fun j ↦ ⟨Nat.floor_le (ht j).1, Nat.lt_floor_add_one (t j)⟩⟩

/-- The number of relative cells grows cubically in the coarse width. -/
theorem card_sparseProbeAnchorOffset_le {H : ℝ} (hH : 1 ≤ H) :
    (Fintype.card (SparseProbeAnchorOffset H) : ℝ) ≤ (5 * H) ^ 3 := by
  have hN := Nat.ceil_lt_add_one (show 0 ≤ 3 * H by linarith only [hH])
  have hN' : ((⌈3 * H⌉₊ + 1 : ℕ) : ℝ) ≤ 5 * H := by
    push_cast
    linarith only [hN, hH]
  simp only [SparseProbeAnchorOffset, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN' _

/-- In the common chart the distance from the coarse origin is the
coordinatewise torus distance. -/
theorem sparseProbeCoarseLift_sub_abs_eq_coordinateDist (L : SideLength) (origin : Point)
    (x : Torus L) (j : Fin 3) : |sparseProbeCoarseLift L origin x j - origin j| =
      dist (localTorusPositionProject L origin j) (x j) := by
  unfold sparseProbeCoarseLift
  rw [Pi.add_apply, add_sub_cancel_left]
  exact sparseProbeCenteredDisplacement_abs_eq_coordinateDist L _ x j

/-- With both pins in the triple cube and a large torus, their chart
displacement lies in the central period. -/
theorem sparseProbeCoarseLift_pair_sub_abs_lt_halfSide (L : SideLength) (origin : Point)
    {H : ℝ} (hSide : 6 * H < L.val) (x y : Torus L)
    (hx : ∀ j, dist (localTorusPositionProject L origin j) (x j) ≤ 3 * H / 2)
    (hy : ∀ j, dist (localTorusPositionProject L origin j) (y j) ≤ 3 * H / 2) :
    ∀ j, |sparseProbeCoarseLift L origin y j - sparseProbeCoarseLift L origin x j| < L.val / 2 := by
  intro j
  calc
    _ ≤ |sparseProbeCoarseLift L origin y j - origin j| + |sparseProbeCoarseLift L origin x j - origin j| := by
      rw [abs_sub_comm (sparseProbeCoarseLift L origin x j) (origin j)]
      exact abs_sub_le _ _ _
    _ ≤ 3 * H := by
      rw [sparseProbeCoarseLift_sub_abs_eq_coordinateDist, sparseProbeCoarseLift_sub_abs_eq_coordinateDist]
      linarith only [hx j, hy j]
    _ < _ := by linarith only [hSide]

/-- In a common chart whose displacement is within one central period,
the actual Euclidean pin difference is bounded by their torus distance. -/
theorem sparseProbeCoarseLift_pair_sub_abs_le (L : SideLength) (origin : Point) (x y : Torus L)
    (hSmall : ∀ j, |sparseProbeCoarseLift L origin y j - sparseProbeCoarseLift L origin x j| < L.val / 2) :
    ∀ j, |sparseProbeCoarseLift L origin y j - sparseProbeCoarseLift L origin x j| ≤ torusDistance L x y := by
  let u := sparseProbeCoarseLift L origin x
  let v := sparseProbeCoarseLift L origin y
  have hEq := sparseProbe_centeredDisplacement_eq_of_project L u v hSmall
  rw [sparseProbeCoarseLift_project, sparseProbeCoarseLift_project] at hEq
  intro j
  change |(v - u) j| ≤ _
  rw [← hEq, sparseProbeCenteredDisplacement_abs_eq_coordinateDist]
  exact coordinateDist_le_torusDistance L x y j

/-- Both anchor-read and root-read Gaussian starting means belong to
one fixed enlargement of the corresponding coarse cube. -/
theorem sparseProbeAnchorOffset_referenceMean_near (L : SideLength) {H : ℝ} (hH : 1 ≤ H)
    (origin : Point) (c : SparseProbeAnchorOffset H) (x : Torus L)
    (hx : ∀ j, dist (localTorusPositionProject L origin j) (x j) ≤ 3 * H / 2)
    (q : Wiener.Time) (readAnchor : Bool) :
    let v := sparseProbeCoarseLift L origin x
    let center := sparseProbeAnchorOffsetCenter H origin c
    let ref := if readAnchor then Bridge.mean center v q else Bridge.mean v center q
    torusDistance L (localTorusPositionProject L origin) (localTorusPositionProject L ref) ≤ 6 * H := by
  intro v center ref
  have hCenter (j : Fin 3) : |center j - origin j| ≤ 3 * H := by
    have hi : (c j).val ≤ ⌈3 * H⌉₊ := by have := (c j).isLt; omega
    have hi' : ((c j).val : ℝ) ≤ (⌈3 * H⌉₊ : ℝ) := by exact_mod_cast hi
    change |origin j + ((c j).val : ℝ) - 3 * H / 2 + 1 / 2 - origin j| ≤ 3 * H
    have hCeil := Nat.ceil_lt_add_one (show 0 ≤ 3 * H by linarith only [hH])
    exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α := ℝ) (c j).val, hH],
      by linarith only [hi', hCeil, hH]⟩
  have hRoot (j : Fin 3) : |v j - origin j| ≤ 3 * H := by
    rw [sparseProbeCoarseLift_sub_abs_eq_coordinateDist]
    exact (hx j).trans (by linarith only [hH])
  have hMean (a b : Point) (ha : ∀ j, |a j - origin j| ≤ 3 * H) (hb : ∀ j, |b j - origin j| ≤ 3 * H)
      (j : Fin 3) : |Bridge.mean a b q j - origin j| ≤ 3 * H := by
    change |(1 - (q : ℝ)) * a j + (q : ℝ) * b j - origin j| ≤ _
    rw [show (1 - (q : ℝ)) * a j + (q : ℝ) * b j - origin j =
      (1 - (q : ℝ)) * (a j - origin j) + (q : ℝ) * (b j - origin j) by ring]
    have hq := q.property
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq.2), abs_of_nonneg hq.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ha j) (sub_nonneg.mpr hq.2))
      (mul_le_mul_of_nonneg_left (hb j) hq.1)).trans_eq (by ring)
  have hCoord (j : Fin 3) : dist (localTorusPositionProject L origin j) (localTorusPositionProject L ref j) ≤ 3 * H := by
    refine (circleDist_project_le L (origin j) (ref j)).trans ?_
    rw [abs_sub_comm]
    cases readAnchor
    · exact hMean v center hRoot hCenter j
    · exact hMean center v hCenter hRoot j
  refine (torusDistance_le_of_coordinateDist_le L _ _ (by positivity) hCoord).trans ?_
  have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 3 * H by linarith only [hH])]

end
end BoseEinstein
