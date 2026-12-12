import OAI.Analysis.HardSphere.Bridges.MeshLegHit

/-!
# A modulus from mesh-bin increments

Points within one mesh width belong to bins at most two indices apart.
Adjacent bins share an endpoint, so distances between the two bin starts
are bounded by at most two applications of the bin estimate.
-/

namespace BoseEinstein

open OAI.HardSphere.PathCutoff (meshTime)
open OAI.HardSphere.Wiener (Time)

private theorem meshBin_index_le {n : ℕ} (hn : 0 < n) (i j : Fin n) (u v : Time)
    (hTime : |(meshTime i u : ℝ) - (meshTime j v : ℝ)| ≤ 1 / (n : ℝ)) :
    j.val ≤ i.val + 2 := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := (abs_le.mp hTime).1
  change -(1 / (n : ℝ)) ≤ ((i.val : ℝ) + u.val) / n - ((j.val : ℝ) + v.val) / n at h
  rw [← neg_div, ← sub_div, div_le_div_iff_of_pos_right hnReal] at h
  have hIndex : (j.val : ℝ) ≤ (i.val : ℝ) + 2 := by
    linarith only [h, u.property.2, v.property.1]
  exact_mod_cast hIndex

private theorem meshTime_one_eq_zero_of_succ {n : ℕ} {i j : Fin n} (h : j.val = i.val + 1) :
    meshTime i 1 = meshTime j 0 := by
  apply Subtype.ext
  change ((i.val : ℝ) + 1) / n = ((j.val : ℝ) + 0) / n
  simp [h]

private theorem dist_meshBin_starts_le {E : Type*} [PseudoMetricSpace E]
    {n : ℕ} (path : Time → E) {δ : ℝ}
    (hBin : ∀ (i : Fin n) (u : Time), dist (path (meshTime i u)) (path (meshTime i 0)) ≤ δ)
    (i j : Fin n) (hij : i.val ≤ j.val) (hGap : j.val ≤ i.val + 2) :
    dist (path (meshTime i 0)) (path (meshTime j 0)) ≤ 2 * δ := by
  have hδ : 0 ≤ δ := dist_nonneg.trans (hBin i 0)
  have hStep {k l : Fin n} (h : l.val = k.val + 1) :
      dist (path (meshTime k 0)) (path (meshTime l 0)) ≤ δ := by
    rw [← meshTime_one_eq_zero_of_succ h, dist_comm]
    exact hBin k 1
  have hCases : j.val = i.val ∨ j.val = i.val + 1 ∨ j.val = i.val + 2 := by omega
  rcases hCases with hEq | hSucc | hTwo
  · rw [Fin.ext hEq, dist_self]
    positivity
  · exact (hStep hSucc).trans (by linarith only [hδ])
  · let k : Fin n := ⟨i.val + 1, by omega⟩
    calc
      _ ≤ dist (path (meshTime i 0)) (path (meshTime k 0)) +
          dist (path (meshTime k 0)) (path (meshTime j 0)) := dist_triangle _ _ _
      _ ≤ δ + δ := add_le_add (hStep (k := i) (l := k) rfl)
        (hStep (k := k) (l := j) (by change j.val = i.val + 1 + 1; omega))
      _ = 2 * δ := (two_mul δ).symm

/-- A uniform bound from each mesh-bin start controls every increment over
at most one mesh width. The argument applies to any path, including a
pinned bridge measured in the coordinate supremum metric. -/
theorem dist_le_four_mul_of_meshBin {E : Type*} [PseudoMetricSpace E] {n : ℕ} (hn : 0 < n)
    (path : Time → E) {δ : ℝ}
    (hBin : ∀ (i : Fin n) (u : Time), dist (path (meshTime i u)) (path (meshTime i 0)) ≤ δ)
    {s q : Time} (hTime : |(s : ℝ) - (q : ℝ)| ≤ 1 / (n : ℝ)) : dist (path s) (path q) ≤ 4 * δ := by
  obtain ⟨i, u, rfl⟩ := OAI.HardSphere.Bridge.mesh_covers hn s
  obtain ⟨j, v, rfl⟩ := OAI.HardSphere.Bridge.mesh_covers hn q
  have hStarts : dist (path (meshTime i 0)) (path (meshTime j 0)) ≤ 2 * δ := by
    rcases le_total i.val j.val with hij | hji
    · exact dist_meshBin_starts_le path hBin i j hij (meshBin_index_le hn i j u v hTime)
    · rw [dist_comm]
      exact dist_meshBin_starts_le path hBin j i hji
        (meshBin_index_le hn j i v u (by rwa [abs_sub_comm]))
  calc
    _ ≤ dist (path (meshTime i u)) (path (meshTime i 0)) +
        dist (path (meshTime i 0)) (path (meshTime j 0)) +
        dist (path (meshTime j 0)) (path (meshTime j v)) := dist_triangle4 _ _ _ _
    _ ≤ δ + 2 * δ + δ := add_le_add (add_le_add (hBin i u) hStarts)
      (by rw [dist_comm]; exact hBin j v)
    _ = 4 * δ := by ring

end BoseEinstein
