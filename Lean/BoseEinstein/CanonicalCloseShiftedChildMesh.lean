import BoseEinstein.CanonicalSubperiodPhysicalCloseTail
import BoseEinstein.HardSphereManyVacancies
import OAI.Analysis.HardSphere.Cutoffs.ThreeTorus

/-! # A common shifted child cell for each close physical pair -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.PeriodicCutoff
open scoped ENNReal Classical

open private meshCoordinate meshCoordinate_projects torusMeshInterval torusMeshWidth_mul
  from BoseEinstein.TorusUniformMesh
open private exists_color_card_ge_average from BoseEinstein.HardSphereManyVacancies

noncomputable section

private def halfGridOffset (d : ℝ) (choice : Bool) : ℝ := if choice then d / 2 else 0

/-- Integer grid intervals are open on the left and closed on the right.
A second grid shifted by half a cell covers close pairs that cross an
unshifted cell boundary. -/
private theorem closePair_real_shiftedIntervals {d x y : ℝ} (hd : 0 < d)
    (hxy : |x - y| < d / 2) :
    ∃ s : Bool, ∃ n : ℤ,
      x - halfGridOffset d s ∈ Ioc (d * n) (d * (n + 1 : ℤ)) ∧
      y - halfGridOffset d s ∈ Ioc (d * n) (d * (n + 1 : ℤ)) := by
  wlog hOrder : x ≤ y generalizing x y
  · have hOther : |y - x| < d / 2 := by rwa [abs_sub_comm]
    obtain ⟨s, n, hy, hx⟩ := this hOther (le_of_not_ge hOrder)
    exact ⟨s, n, hx, hy⟩
  let n : ℤ := ⌈x / d⌉ - 1
  have hn : ((n + 1 : ℤ) : ℝ) = (⌈x / d⌉ : ℤ) := by congr 1; dsimp [n]; omega
  have hLower : d * (n : ℝ) < x := by
    have h := Int.ceil_lt_add_one (x / d)
    have h' : (n : ℝ) < x / d := by
      dsimp only [n]
      push_cast
      linarith
    exact mul_comm (d) (n : ℝ) ▸ (lt_div_iff₀ hd).mp h'
  have hUpper : x ≤ d * ((n + 1 : ℤ) : ℝ) := by
    rw [hn, mul_comm]
    exact (div_le_iff₀ hd).mp (Int.le_ceil _)
  by_cases hy : y ≤ d * ((n + 1 : ℤ) : ℝ)
  · refine ⟨false, n, ?_, ?_⟩
    · simpa only [halfGridOffset, Bool.false_eq_true, ite_false, sub_zero] using
        (show x ∈ Ioc (d * (n : ℝ)) (d * ((n + 1 : ℤ) : ℝ)) from ⟨hLower, hUpper⟩)
    · simpa only [halfGridOffset, Bool.false_eq_true, ite_false, sub_zero] using
        (show y ∈ Ioc (d * (n : ℝ)) (d * ((n + 1 : ℤ) : ℝ)) from ⟨hLower.trans_le hOrder, hy⟩)
  · refine ⟨true, n, ?_, ?_⟩
    · change d * (n : ℝ) < x - d / 2 ∧ x - d / 2 ≤ d * ((n + 1 : ℤ) : ℝ)
      push_cast at hUpper hy ⊢
      constructor
      · nlinarith only [lt_of_not_ge hy, (abs_lt.mp hxy).1]
      · linarith only [hUpper, hd]
    · change d * (n : ℝ) < y - d / 2 ∧ y - d / 2 ≤ d * ((n + 1 : ℤ) : ℝ)
      push_cast at hUpper hy ⊢
      constructor
      · nlinarith only [lt_of_not_ge hy, hd]
      · linarith only [hUpper, (abs_lt.mp hxy).1]

private theorem torusMeshInterval_of_lift (L : SideLength) {m : ℕ} (hm : 0 < m)
    {n : ℤ} {x : ℝ}
    (hx : x ∈ Ioc (torusMeshWidth L m * n) (torusMeshWidth L m * (n + 1 : ℤ))) :
    (x : AddCircle L.val) ∈ torusMeshInterval L
      (⟨(n % (m : ℤ)).toNat, by
        have h : 0 ≤ n % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
        exact_mod_cast (show ((n % (m : ℤ)).toNat : ℤ) < m by
          rw [Int.toNat_of_nonneg h]
          exact Int.emod_lt_of_pos _ (by exact_mod_cast hm))⟩ : Fin m) := by
  let d := torusMeshWidth L m
  let i := (n % (m : ℤ)).toNat
  let k := n / (m : ℤ)
  have hi₀ : (i : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))
  have hi : i < m := by
    apply Int.ofNat_lt.mp
    rw [hi₀]
    exact Int.emod_lt_of_pos _ (by exact_mod_cast hm)
  have hN : n = (i : ℤ) + (m : ℤ) * k := by rw [hi₀]; exact (Int.emod_add_mul_ediv n m).symm
  have hNr : (n : ℝ) = (i : ℝ) + (m : ℝ) * (k : ℝ) := by exact_mod_cast hN
  have hd : 0 < d := div_pos L.property (Nat.cast_pos.mpr hm)
  have hL : d * (m : ℝ) = L.val := torusMeshWidth_mul L hm
  let y := x - L.val * (k : ℝ)
  have hy : y ∈ Ioc (d * (i : ℝ)) (d * ((i : ℝ) + 1)) := by
    change d * (i : ℝ) < x - L.val * (k : ℝ) ∧
      x - L.val * (k : ℝ) ≤ d * ((i : ℝ) + 1)
    change d * (n : ℝ) < x ∧ x ≤ d * ((n + 1 : ℤ) : ℝ) at hx
    push_cast at hx
    rw [hNr] at hx
    constructor
    · linear_combination hx.1 - k * hL
    · linear_combination hx.2 + k * hL
  have hyChart : y ∈ Ioc 0 (0 + L.val) := by
    rw [zero_add, ← hL]
    exact ⟨lt_of_le_of_lt (mul_nonneg hd.le (Nat.cast_nonneg _)) hy.1,
      hy.2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hi) hd.le)⟩
  have hProj : (y : AddCircle L.val) = (x : AddCircle L.val) := by
    dsimp only [y]
    rw [AddCircle.coe_sub, mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]
  change meshCoordinate L (x : AddCircle L.val) ∈ Ioc (d * (i : ℝ)) (d * ((i + 1 : ℕ) : ℝ))
  unfold meshCoordinate
  rw [← hProj, AddCircle.equivIoc_coe_eq hyChart]
  simpa only [Nat.cast_add, Nat.cast_one] using hy

/-- Translate a periodic mesh by a chosen half-side in each coordinate. -/
def halfShiftedTorusMeshCell (L : SideLength) {m : ℕ} (s : Fin 3 → Bool) (i : Child m) : Set (Torus L) :=
  (fun x : Torus L ↦ fun j ↦ x j - (halfGridOffset (torusMeshWidth L m) (s j) : AddCircle L.val)) ⁻¹'
    torusMeshCell L i

theorem measurableSet_halfShiftedTorusMeshCell (L : SideLength) {m : ℕ}
    (s : Fin 3 → Bool) (i : Child m) : MeasurableSet (halfShiftedTorusMeshCell L s i) :=
  (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).sub measurable_const)
    (measurableSet_torusMeshCell L i)

theorem volume_halfShiftedTorusMeshCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    (s : Fin 3 → Bool) (i : Child m) :
    (volume : Measure (Torus L)) (halfShiftedTorusMeshCell L s i) = ENNReal.ofReal (torusMeshWidth L m ^ 3) := by
  let t : Torus L := fun j ↦ (halfGridOffset (torusMeshWidth L m) (s j) : AddCircle L.val)
  change (volume : Measure (Torus L)) ((fun x : Torus L ↦ x - t) ⁻¹' torusMeshCell L i) = _
  rw [(measurePreserving_sub_right volume t).measure_preimage
    (measurableSet_torusMeshCell L i).nullMeasurableSet, volume_torusMeshCell L hm]

/-- One of the eight half-side translations of the child grid places both
points of a close torus pair in a single cell, also across the periodic seam. -/
theorem exists_halfShiftedTorusMeshCell_of_close (L : SideLength) {m : ℕ} (hm : 0 < m)
    {x y : Torus L} (hClose : torusDistance L x y < torusMeshWidth L m / 2) :
    ∃ s : Fin 3 → Bool, ∃ i : Child m, x ∈ halfShiftedTorusMeshCell L s i ∧ y ∈ halfShiftedTorusMeshCell L s i := by
  let d := torusMeshWidth L m
  have hd : 0 < d := div_pos L.property (Nat.cast_pos.mpr hm)
  have hCoordinate (j : Fin 3) : ∃ (s : Bool) (i : Fin m),
      x j - (halfGridOffset d s : AddCircle L.val) ∈ torusMeshInterval L i ∧
      y j - (halfGridOffset d s : AddCircle L.val) ∈ torusMeshInterval L i := by
    have hJ : dist (y j) (x j) ≤ torusDistance L x y := by
      rw [dist_comm, torusDistance]
      exact (Real.le_sqrt dist_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))).mpr
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (dist (x k) (y k))) (Finset.mem_univ j))
    obtain ⟨t, ht, _, hnorm⟩ := centered_representative L.val (y j - x j)
    let z := meshCoordinate L (x j)
    have hzx : (z : AddCircle L.val) = x j := meshCoordinate_projects L _
    have hzy : ((z + t : ℝ) : AddCircle L.val) = y j := by rw [AddCircle.coe_add, hzx, ht]; abel
    have ht' : |z - (z + t)| < d / 2 := by
      rw [show z - (z + t) = -t from by ring, abs_neg, ← hnorm, ← dist_eq_norm]
      exact hJ.trans_lt hClose
    obtain ⟨s, n, hx, hy⟩ := closePair_real_shiftedIntervals hd ht'
    have hX := torusMeshInterval_of_lift L hm hx
    have hY := torusMeshInterval_of_lift L hm hy
    rw [AddCircle.coe_sub, hzx] at hX
    rw [AddCircle.coe_sub, hzy] at hY
    exact ⟨s, _, hX, hY⟩
  choose s i hsx hsy using hCoordinate
  exact ⟨s, i, mem_univ_pi.mpr hsx, mem_univ_pi.mpr hsy⟩

/-- When all site regions contain a close pair, a common grid shift
captures a pair in at least one eighth of the regions. -/
theorem exists_closePair_common_childShift (b : Box) {m : ℕ} (hm : 0 < m)
    {ι : Type*} (S : Finset ι) (A : ι → Set (Torus b.side)) (x : Configuration b)
    {clearance : ℝ} (hClear : clearance < torusMeshWidth b.side m / 2)
    (hClose : ∀ i ∈ S, subperiodConfigurationClosePair b (A i) clearance x) :
    ∃ s : Fin 3 → Bool, ∃ J ⊆ S, S.card ≤ 8 * J.card ∧ ∀ i ∈ J,
      ∃ k : Child m, ∃ j j' : Fin b.particles, j ≠ j' ∧ x j ∈ A i ∧ x j' ∈ A i ∧
        x j ∈ halfShiftedTorusMeshCell b.side s k ∧ x j' ∈ halfShiftedTorusMeshCell b.side s k := by
  have hPick (i : S) : ∃ s : Fin 3 → Bool, ∃ k : Child m, ∃ j j' : Fin b.particles,
      j ≠ j' ∧ x j ∈ A i.val ∧ x j' ∈ A i.val ∧ x j ∈ halfShiftedTorusMeshCell b.side s k ∧
        x j' ∈ halfShiftedTorusMeshCell b.side s k := by
    obtain ⟨j, j', hne, hj, hj', hd⟩ := hClose i.val i.property
    obtain ⟨s, k, h₁, h₂⟩ := exists_halfShiftedTorusMeshCell_of_close b.side hm (hd.trans_lt hClear)
    exact ⟨s, k, j, j', hne, hj, hj', h₁, h₂⟩
  choose color child j j' hWitness using hPick
  obtain ⟨s, hs⟩ := exists_color_card_ge_average color (Finset.univ : Finset S)
  let equiv : S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let C := (Finset.univ : Finset S).filter (fun i ↦ color i = s)
  let J := C.map equiv
  have hTypes : Fintype.card (Fin 3 → Bool) = 8 := by simp
  rw [Finset.card_univ, Fintype.card_coe, hTypes] at hs
  change (S.card : ℝ) / 8 ≤ (C.card : ℝ) at hs
  have hSize : S.card ≤ 8 * J.card := by
    rw [Finset.card_map]
    exact_mod_cast (show (S.card : ℝ) ≤ (8 : ℝ) * C.card by linarith only [hs])
  refine ⟨s, J, ?_, hSize, ?_⟩
  · intro i hi
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hi
    exact z.property
  · intro i hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hi
    have hColor := (Finset.mem_filter.mp hz).2
    exact ⟨child z, j z, j' z, hColor ▸ hWitness z⟩

/-- A parent mesh divides the child index by its subdivision number. -/
def shiftedMeshParent {m n : ℕ} (hn : 0 < n) (i : Child (m * n)) : Child m :=
  fun k ↦ ⟨(i k).val / n, (Nat.div_lt_iff_lt_mul hn).mpr (i k).isLt⟩

/-- Translate the coarse mesh by the same half-child-side displacement
as the fine mesh, so the two partitions remain nested. -/
def halfShiftedTorusParentCell (L : SideLength) {m n : ℕ}
    (s : Fin 3 → Bool) (i : Child m) : Set (Torus L) :=
  (fun x : Torus L ↦ fun j ↦ x j - (halfGridOffset (torusMeshWidth L (m * n)) (s j) : AddCircle L.val)) ⁻¹'
    torusMeshCell L i

theorem halfShiftedTorusMeshCell_subset_parent (L : SideLength) {m n : ℕ}
    (hn : 0 < n) (s : Fin 3 → Bool) (i : Child (m * n)) :
    halfShiftedTorusMeshCell L s i ⊆ halfShiftedTorusParentCell L (n := n) s (shiftedMeshParent hn i) := by
  let d := torusMeshWidth L (m * n)
  let W := torusMeshWidth L m
  have hd : 0 ≤ d := div_nonneg L.property.le (Nat.cast_nonneg _)
  have hW : W = d * n := by
    dsimp only [W, d, torusMeshWidth]
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  intro x hx
  let y : Torus L := fun j ↦ x j - (halfGridOffset d (s j) : AddCircle L.val)
  have hChild : y ∈ torusMeshCell L i := hx
  change y ∈ torusMeshCell L (shiftedMeshParent hn i)
  apply mem_univ_pi.mpr
  intro j
  let I := (i j).val
  let P := I / n
  have h := mem_univ_pi.mp hChild j
  have hLo : P * n ≤ I := Nat.div_mul_le_self I n
  have hHi : I + 1 ≤ (P + 1) * n := Nat.succ_le_of_lt
    ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self P))
  change W * (P : ℝ) < meshCoordinate L (y j) ∧
    meshCoordinate L (y j) ≤ W * ((P + 1 : ℕ) : ℝ)
  change d * (I : ℝ) < meshCoordinate L (y j) ∧
    meshCoordinate L (y j) ≤ d * ((I + 1 : ℕ) : ℝ) at h
  rw [hW]
  constructor
  · calc
      _ = d * ((P * n : ℕ) : ℝ) := by push_cast; ring
      _ ≤ d * (I : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hLo) hd
      _ < _ := h.1
  · calc
      _ ≤ d * ((I + 1 : ℕ) : ℝ) := h.2
      _ ≤ d * (((P + 1) * n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hHi) hd
      _ = _ := by push_cast; ring

theorem torusDistance_le_of_mem_halfShiftedTorusParentCell (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (s : Fin 3 → Bool) (i : Child m) {x y : Torus L}
    (hx : x ∈ halfShiftedTorusParentCell L (n := n) s i)
    (hy : y ∈ halfShiftedTorusParentCell L (n := n) s i) :
    torusDistance L x y ≤ 3 * torusMeshWidth L m := by
  let p : Torus L := fun j ↦ (halfGridOffset (torusMeshWidth L (m * n)) (s j) : AddCircle L.val)
  change x - p ∈ torusMeshCell L i at hx
  change y - p ∈ torusMeshCell L i at hy
  have h := torusDistance_le_of_mem_torusMeshCell L hm i hx hy
  have hDist : torusDistance L (x - p) (y - p) = torusDistance L x y := by
    unfold torusDistance
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.sub_apply, dist_eq_norm, sub_sub_sub_cancel_right]
  simpa only [hDist] using h

/-- After thinning the site neighborhoods by periodic packing, the
common-shift witnesses lie in distinct parent cells. Their independent
child selections therefore contribute one factor per retained site. -/
theorem exists_closePair_common_shift_distinct_parents (b : Box) {m n k : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hk : 0 < k) (S : Finset (Child k)) (x : Configuration b)
    {R clearance : ℝ} (hClear : clearance < torusMeshWidth b.side (m * n) / 2)
    (q : ℕ) (hGeom : 2 * R + 3 * torusMeshWidth b.side m < (q : ℝ) * torusMeshWidth b.side k)
    (hHome : ∀ i ∈ S, torusMeshCenter b.side i ∈ torusMeshCell b.side i)
    (hClose : ∀ i ∈ S, subperiodConfigurationClosePair b
      (deletionTorusExclusionBall b.side (torusMeshCenter b.side i) R) clearance x) :
    ∃ s : Fin 3 → Bool, ∃ J ⊆ S, S.card ≤ ((2 * q + 1) ^ 3 * 8) * J.card ∧
      ∃ child : J → Child (m * n), Function.Injective (shiftedMeshParent hn ∘ child) ∧
      ∃ left right : J → Fin b.particles, ∀ i, left i ≠ right i ∧
        x (left i) ∈ deletionTorusExclusionBall b.side (torusMeshCenter b.side i.val) R ∧
        x (left i) ∈ halfShiftedTorusMeshCell b.side s (child i) ∧
        x (right i) ∈ halfShiftedTorusMeshCell b.side s (child i) := by
  let center := torusMeshCenter b.side (m := k)
  let A (i : Child k) := deletionTorusExclusionBall b.side (center i) R
  let R' := R + 3 * torusMeshWidth b.side m / 2
  have hSeparation : 2 * R' < (q : ℝ) * torusMeshWidth b.side k := by
    dsimp only [R']
    linarith only [hGeom]
  obtain ⟨U, hU, hSep, hCount⟩ :=
    exists_pairwise_torusMeshCenters_separated b.side hk S center hHome q hSeparation
  obtain ⟨s, J, hJU, hJ, hWitness⟩ := exists_closePair_common_childShift b (Nat.mul_pos hm hn)
    U A x hClear (fun i hi ↦ hClose i (hU hi))
  have hWitness' (i : J) := hWitness i.val i.property
  choose child left right hDiff hL hR hLa hRa using hWitness'
  refine ⟨s, J, hJU.trans hU, ?_, child, ?_, left, right, fun i ↦ ⟨hDiff i, hL i, hLa i, hRa i⟩⟩
  · exact hCount.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left ((2 * q + 1) ^ 3) hJ)
  · intro i j hEq
    by_contra hne
    have hSep' := hSep (hJU i.property) (hJU j.property) (fun h ↦ hne (Subtype.ext h))
    have hx := halfShiftedTorusMeshCell_subset_parent b.side hn s (child i) (hLa i)
    have hy := halfShiftedTorusMeshCell_subset_parent b.side hn s (child j) (hLa j)
    change shiftedMeshParent hn (child i) = shiftedMeshParent hn (child j) at hEq
    rw [← hEq] at hy
    have hDist := torusDistance_le_of_mem_halfShiftedTorusParentCell b.side hm s _ hx hy
    have hi : torusDistance b.side (center i.val) (x (left i)) ≤ R := hL i
    have hj : torusDistance b.side (x (left j)) (center j.val) ≤ R := by
      rw [torusDistance_comm]
      exact hL j
    have h₁ := torusDistance_triangle b.side (center i.val) (x (left i)) (x (left j))
    have h₂ := torusDistance_triangle b.side (center i.val) (x (left j)) (center j.val)
    dsimp only [R'] at hSep'
    linarith only [hSep', hDist, hi, hj, h₁, h₂]

/-- Shifted parent cells form a disjoint partition, since the translation
is the same for every parent. -/
theorem pairwise_disjoint_halfShiftedTorusParentCell (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (s : Fin 3 → Bool) :
    Pairwise (fun i j : Child m ↦ Disjoint (halfShiftedTorusParentCell L (n := n) s i)
      (halfShiftedTorusParentCell L (n := n) s j)) := by
  intro i j hij
  exact (pairwise_disjoint_torusMeshCell L hm hij).preimage _

end
end BoseEinstein
