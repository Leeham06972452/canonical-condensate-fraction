import BoseEinstein.TorusUniformMesh
import Mathlib.Order.Interval.Set.Union

/-!
# Terminal cubes in a trimmed torus site

Equal subdivisions in the torus coordinate chart give a disjoint cover of
each trimmed mesh cell. Their exact volumes and side lengths determine the
normalizations used in the endpoint comparison.
-/

namespace BoseEinstein

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

private def terminalMeshCoordinate (L : SideLength) (x : AddCircle L.val) : ℝ :=
  ((AddCircle.equivIoc L.val 0) x).val

private theorem measurePreserving_terminalMeshCoordinate (L : SideLength) :
    MeasurePreserving (terminalMeshCoordinate L) (volume : Measure (AddCircle L.val))
      ((volume : Measure ℝ).restrict (Ioc 0 L.val)) := by
  have h := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 0 + L.val))).comp
      (AddCircle.measurePreserving_equivIoc L.val (a := 0))
  refine ⟨h.measurable, ?_⟩
  change Measure.map (Subtype.val ∘ AddCircle.equivIoc L.val 0) _ = _
  rw [h.map_eq, zero_add]

/-- The side length of a terminal cube with (n) subdivisions per direction. -/
def torusTerminalCubeWidth (L : SideLength) (m n : ℕ) (w : ℝ) : ℝ :=
  torusMeshWidth L m * (1 - 2 * w) / (n : ℝ)

theorem torusTerminalCubeWidth_pos (L : SideLength) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {w : ℝ} (hw : w < 1 / 2) : 0 < torusTerminalCubeWidth L m n w :=
  div_pos (mul_pos (div_pos L.property (Nat.cast_pos.mpr hm)) (by linarith)) (Nat.cast_pos.mpr hn)

/-- Subdivision achieves any prescribed terminal side length up to a factor
of two, provided the prescribed length fits in the trimmed site. -/
theorem exists_torusTerminalCubeWidth_between (L : SideLength) (m : ℕ) {w z : ℝ}
    (hz : 0 < z) (hFits : z ≤ torusMeshWidth L m * (1 - 2 * w)) :
    ∃ n : ℕ, 0 < n ∧ z / 2 ≤ torusTerminalCubeWidth L m n w ∧
      torusTerminalCubeWidth L m n w ≤ z := by
  let L' : SideLength := ⟨torusMeshWidth L m * (1 - 2 * w), hz.trans_le hFits⟩
  have hFits' : 4 * z / 4 ≤ L'.val := by
    dsimp only [L']
    linarith
  obtain ⟨n, hn, hlo, hhi⟩ := exists_torusMeshWidth_between L'
    (show 0 < 4 * z by positivity) hFits'
  change 4 * z / 8 ≤ torusTerminalCubeWidth L m n w at hlo
  change torusTerminalCubeWidth L m n w ≤ 4 * z / 4 at hhi
  exact ⟨n, hn, by linarith, by linarith⟩

private def terminalBoundary (L : SideLength) {m : ℕ} (i : Fin m) (n : ℕ) (w : ℝ) (k : ℕ) : ℝ :=
  torusMeshWidth L m * ((i.val : ℝ) + w) + torusTerminalCubeWidth L m n w * (k : ℝ)

private theorem terminalBoundary_zero (L : SideLength) {m : ℕ} (i : Fin m) (n : ℕ) (w : ℝ) :
    terminalBoundary L i n w 0 = torusMeshWidth L m * ((i.val : ℝ) + w) := by
  simp [terminalBoundary]

private theorem terminalBoundary_last (L : SideLength) {m n : ℕ} (hn : 0 < n) (i : Fin m) (w : ℝ) :
    terminalBoundary L i n w n = torusMeshWidth L m * ((i.val : ℝ) + 1 - w) := by
  rw [terminalBoundary, torusTerminalCubeWidth, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne']
  ring

private theorem torusTerminalCubeWidth_nonneg (L : SideLength) {m n : ℕ} {w : ℝ} (hw : w ≤ 1 / 2) :
    0 ≤ torusTerminalCubeWidth L m n w := by
  have hw' : 0 ≤ 1 - 2 * w := by linarith
  unfold torusTerminalCubeWidth torusMeshWidth
  exact div_nonneg (mul_nonneg (div_nonneg L.property.le (Nat.cast_nonneg _)) hw') (Nat.cast_nonneg _)

private theorem monotone_terminalBoundary (L : SideLength) {m : ℕ} (i : Fin m) (n : ℕ)
    {w : ℝ} (hw : w ≤ 1 / 2) : Monotone (terminalBoundary L i n w) := by
  intro a b hab
  unfold terminalBoundary
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab)
    (torusTerminalCubeWidth_nonneg L hw)) _

private def torusTerminalInterval (L : SideLength) {m n : ℕ} (i : Fin m) (k : Fin n) (w : ℝ) :
    Set (AddCircle L.val) :=
  terminalMeshCoordinate L ⁻¹'
    Ioc (terminalBoundary L i n w k.val) (terminalBoundary L i n w (k.val + 1))

/-- The half-open terminal cube indexed within a trimmed torus cell. -/
def torusTerminalCube (L : SideLength) {m n : ℕ} (i : Fin 3 → Fin m) (w : ℝ)
    (k : Fin 3 → Fin n) : Set (Torus L) :=
  univ.pi (fun j ↦ torusTerminalInterval L (i j) (k j) w)

theorem measurableSet_torusTerminalCube (L : SideLength) {m n : ℕ} (i : Fin 3 → Fin m)
    (w : ℝ) (k : Fin 3 → Fin n) : MeasurableSet (torusTerminalCube L i w k) :=
  MeasurableSet.pi (to_countable _) (fun _ _ ↦
    (measurePreserving_terminalMeshCoordinate L).measurable measurableSet_Ioc)

/-- The terminal cubes tile their trimmed site, including all points
assigned to it by the half-open convention. -/
theorem iUnion_torusTerminalCube_eq_trimmed (L : SideLength) {m n : ℕ} (hn : 0 < n)
    (i : Fin 3 → Fin m) {w : ℝ} (hw : w ≤ 1 / 2) :
    (⋃ k : Fin 3 → Fin n, torusTerminalCube L i w k) = torusTrimmedMeshCell L i w := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    apply mem_univ_pi.mpr
    intro j
    let B := terminalBoundary L (i j) n w
    have hB : Monotone B := monotone_terminalBoundary L (i j) n hw
    have h := mem_univ_pi.mp hk j
    change terminalMeshCoordinate L (x j) ∈ Ioc (B (k j).val) (B ((k j).val + 1)) at h
    have h' : terminalMeshCoordinate L (x j) ∈ Ioc (B 0) (B n) :=
      ⟨(hB (Nat.zero_le _)).trans_lt h.1, h.2.trans (hB (Nat.succ_le_of_lt (k j).isLt))⟩
    change terminalMeshCoordinate L (x j) ∈
      Ioc (torusMeshWidth L m * (((i j).val : ℝ) + w))
        (torusMeshWidth L m * (((i j).val : ℝ) + 1 - w))
    simpa only [B, terminalBoundary_zero, terminalBoundary_last L hn] using h'
  · intro hx
    have hEach (j : Fin 3) : ∃ k : Fin n, x j ∈ torusTerminalInterval L (i j) k w := by
      let B := terminalBoundary L (i j) n w
      have h : terminalMeshCoordinate L (x j) ∈ Ioc (B 0) (B n) := by
        simp only [B, terminalBoundary_zero, terminalBoundary_last L hn]
        exact mem_univ_pi.mp hx j
      have h' := Ioc_subset_biUnion_Ioc n B h
      obtain ⟨k, hk⟩ := mem_iUnion.mp h'
      obtain ⟨hkN, hk⟩ := mem_iUnion.mp hk
      exact ⟨⟨k, Finset.mem_range.mp hkN⟩, hk⟩
    choose k hk using hEach
    exact mem_iUnion.mpr ⟨k, mem_univ_pi.mpr hk⟩

theorem pairwise_disjoint_torusTerminalCube (L : SideLength) {m n : ℕ} (i : Fin 3 → Fin m)
    {w : ℝ} (hw : w ≤ 1 / 2) :
    Pairwise (Disjoint on (torusTerminalCube L i w : (Fin 3 → Fin n) → Set (Torus L))) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro x hk hl
  apply hkl
  funext j
  let B := terminalBoundary L (i j) n w
  have hB : Monotone B := monotone_terminalBoundary L (i j) n hw
  have hK := mem_univ_pi.mp hk j
  have hL := mem_univ_pi.mp hl j
  change terminalMeshCoordinate L (x j) ∈ Ioc (B (k j).val) (B ((k j).val + 1)) at hK
  change terminalMeshCoordinate L (x j) ∈ Ioc (B (l j).val) (B ((l j).val + 1)) at hL
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with hkl | hlk
  · exact hL.1.not_ge (hK.2.trans (hB (Nat.succ_le_of_lt hkl)))
  · exact hK.1.not_ge (hL.2.trans (hB (Nat.succ_le_of_lt hlk)))

private theorem volume_torusTerminalInterval (L : SideLength) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (i : Fin m) (k : Fin n) {w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2) :
    (volume : Measure (AddCircle L.val)) (torusTerminalInterval L i k w) =
      ENNReal.ofReal (torusTerminalCubeWidth L m n w) := by
  let B := terminalBoundary L i n w
  let J := Ioc (B k.val) (B (k.val + 1))
  have hB : Monotone B := monotone_terminalBoundary L i n hw₁
  have hd : 0 ≤ torusMeshWidth L m := div_nonneg L.property.le (Nat.cast_nonneg _)
  have hSub : J ⊆ Ioc 0 L.val := by
    apply Ioc_subset_Ioc
    · calc
        0 ≤ B 0 := by
          dsimp only [B]
          rw [terminalBoundary_zero]
          exact mul_nonneg hd (add_nonneg (Nat.cast_nonneg _) hw)
        _ ≤ _ := hB (Nat.zero_le k.val)
    · calc
        _ ≤ B n := hB (Nat.succ_le_of_lt k.isLt)
        _ ≤ _ := by
          have hWidth : torusMeshWidth L m * (m : ℝ) = L.val :=
            div_mul_cancel₀ _ (Nat.cast_pos.mpr hm : 0 < (m : ℝ)).ne'
          dsimp only [B]
          rw [terminalBoundary_last L hn, ← hWidth]
          have hi := (Nat.cast_le.mpr (Nat.succ_le_of_lt i.isLt) : ((i.val + 1 : ℕ) : ℝ) ≤ (m : ℝ))
          rw [Nat.cast_add, Nat.cast_one] at hi
          exact mul_le_mul_of_nonneg_left (by linarith) hd
  let h := measurePreserving_terminalMeshCoordinate L
  change (volume : Measure (AddCircle L.val)) (terminalMeshCoordinate L ⁻¹' J) = _
  rw [← Measure.map_apply h.measurable measurableSet_Ioc, h.map_eq, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr hSub, Real.volume_Ioc]
  congr 1
  simp only [B, terminalBoundary, Nat.cast_add, Nat.cast_one]
  ring

/-- Every terminal cube has the cube of its width as its volume. -/
theorem volume_torusTerminalCube (L : SideLength) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (i : Fin 3 → Fin m) (k : Fin 3 → Fin n) {w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2) :
    (volume : Measure (Torus L)) (torusTerminalCube L i w k) =
      ENNReal.ofReal (torusTerminalCubeWidth L m n w ^ 3) := by
  change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
    (univ.pi fun j ↦ torusTerminalInterval L (i j) (k j) w) = _
  rw [Measure.pi_pi]
  simp_rw [volume_torusTerminalInterval L hm hn _ _ hw hw₁]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (torusTerminalCubeWidth_nonneg L hw₁)]

end
end BoseEinstein
