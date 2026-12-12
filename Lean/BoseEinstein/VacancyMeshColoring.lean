import BoseEinstein.VacancyMeshGeometry
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Coloring a periodic vacancy grid

A mesh whose side count is a multiple of the color period splits into
translated coarser grids. Sites of the same color are therefore spaced
farther apart by the color period, uniformly in the box size.
-/

namespace BoseEinstein

noncomputable section

/-- The coordinate remainders identifying the color of a fine-grid site. -/
def torusMeshColor {m q : ℕ} (i : Fin 3 → Fin (m * q)) : Fin 3 → Fin q :=
  fun j ↦ (finProdFinEquiv.symm (i j)).2

private def torusMeshCoarseIndex {m q : ℕ} (i : Fin 3 → Fin (m * q)) : Fin 3 → Fin m :=
  fun j ↦ (finProdFinEquiv.symm (i j)).1

private theorem torusMeshIndex_val {m q : ℕ} (i : Fin 3 → Fin (m * q)) (j : Fin 3) :
    (i j).val = (torusMeshColor i j).val + q * (torusMeshCoarseIndex i j).val :=
  (congrArg (fun k : Fin (m * q) ↦ k.val) (finProdFinEquiv.apply_symm_apply (i j))).symm

private theorem torusMeshWidth_mul_colorPeriod (L : SideLength) {m q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    torusMeshWidth L (m * q) * (q : ℝ) = torusMeshWidth L m := by
  have hm' : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hq' : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq)
  unfold torusMeshWidth
  rw [Nat.cast_mul]
  field_simp [hm', hq']

set_option maxHeartbeats 850000 in
/-- Same-color distances are exactly the distances of the coarser mesh. -/
theorem torusDistance_meshCenters_eq_coarse_of_same_color (L : SideLength) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (i j : Fin 3 → Fin (m * q)) (hColor : torusMeshColor i = torusMeshColor j) :
    torusDistance L (torusMeshCenter L i) (torusMeshCenter L j) =
      torusDistance L (torusMeshCenter L (torusMeshCoarseIndex i)) (torusMeshCenter L (torusMeshCoarseIndex j)) := by
  unfold torusDistance
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  let d := torusMeshWidth L (m * q)
  let e := torusMeshWidth L m
  have hWidth : d * (q : ℝ) = e := torusMeshWidth_mul_colorPeriod L hm hq
  have hi : ((i k).val : ℝ) = ((torusMeshColor i k).val : ℝ) + (q : ℝ) * ((torusMeshCoarseIndex i k).val : ℝ) := by
    exact_mod_cast torusMeshIndex_val i k
  have hj : ((j k).val : ℝ) = ((torusMeshColor j k).val : ℝ) + (q : ℝ) * ((torusMeshCoarseIndex j k).val : ℝ) := by
    exact_mod_cast torusMeshIndex_val j k
  have hDiff : d * ((i k).val + 1 / 2 : ℝ) - d * ((j k).val + 1 / 2 : ℝ) =
      e * ((torusMeshCoarseIndex i k).val + 1 / 2 : ℝ) - e * ((torusMeshCoarseIndex j k).val + 1 / 2 : ℝ) := by
    rw [hi, hj, hColor, ← hWidth]
    ring
  change dist ((d * ((i k).val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val)
      ((d * ((j k).val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val) =
    dist ((e * ((torusMeshCoarseIndex i k).val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val)
      ((e * ((torusMeshCoarseIndex j k).val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val)
  rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub, ← AddCircle.coe_sub, hDiff]

/-- Distinct sites of the same color have the separation of the coarse mesh. -/
theorem torusMeshWidth_le_same_color_distance (L : SideLength) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    {i j : Fin 3 → Fin (m * q)} (hij : i ≠ j) (hColor : torusMeshColor i = torusMeshColor j) :
    torusMeshWidth L m ≤ torusDistance L (torusMeshCenter L i) (torusMeshCenter L j) := by
  rw [torusDistance_meshCenters_eq_coarse_of_same_color L hm hq i j hColor]
  apply torusMeshWidth_le_dist_centers L hm
  intro hCoarse
  apply hij
  funext k
  apply (finProdFinEquiv : Fin m × Fin q ≃ Fin (m * q)).symm.injective
  exact Prod.ext (congrFun hCoarse k) (congrFun hColor k)

/-- A sufficiently large torus admits a vacancy grid with a fixed color
period and separation at least ten radii times that period within a color. -/
theorem exists_colored_vacancy_mesh (L : SideLength) {a : ℝ} (ha : 0 < a) {q : ℕ} (hq : 0 < q)
    (hL : 20 * a * q ≤ L.val) :
    ∃ m : ℕ, 0 < m ∧ 10 * a ≤ torusMeshWidth L (m * q) ∧ torusMeshWidth L (m * q) ≤ 20 * a ∧
      ∀ i j : Fin 3 → Fin (m * q), i ≠ j → torusMeshColor i = torusMeshColor j →
        10 * a * q ≤ torusDistance L (torusMeshCenter L i) (torusMeshCenter L j) := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  let S : SideLength := ⟨L.val / q, div_pos L.property hqR⟩
  have hS : 80 * a / 4 ≤ S.val := by
    apply (le_div_iff₀ hqR).mpr
    have he : 80 * a / 4 = 20 * a := by ring
    rwa [he]
  obtain ⟨m, hm, hLo, hHi⟩ := exists_torusMeshWidth_between S (mul_pos (by norm_num : 0 < (80 : ℝ)) ha) hS
  have hFine : torusMeshWidth L (m * q) = torusMeshWidth S m := by
    have hmR : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
    change L.val / ((m * q : ℕ) : ℝ) = (L.val / (q : ℝ)) / (m : ℝ)
    rw [Nat.cast_mul]
    field_simp [hmR, hqR.ne']
  have hLo' : 10 * a ≤ torusMeshWidth L (m * q) := by rw [hFine]; linarith
  have hHi' : torusMeshWidth L (m * q) ≤ 20 * a := by rw [hFine]; linarith
  refine ⟨m, hm, hLo', hHi', fun i j hij hColor ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_right hLo' hqR.le
  rw [torusMeshWidth_mul_colorPeriod L hm hq] at h
  exact h.trans (torusMeshWidth_le_same_color_distance L hm hq hij hColor)

end
end BoseEinstein
