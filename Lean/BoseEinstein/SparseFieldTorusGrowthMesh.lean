import BoseEinstein.SparseFieldTorusSmoothingMesh
import BoseEinstein.SparseSiteTorusEnvelope

/-! Sparse ball counts on the translated smoothing mesh. -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem sparseField_torusDistance_add_right (L : SideLength) (x y v : Torus L) :
    torusDistance L (x + v) (y + v) = torusDistance L x y := by
  unfold torusDistance
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply, dist_eq_norm, add_sub_add_right_eq_sub]

/-- Sparse growth holds after a common translation of the list on the torus. -/
theorem SparseTorusGrowth.translate {I : Type*} [Fintype I] {L : SideLength}
    {z : I → Torus L} {r K : ℝ} {C : ℝ≥0∞} {ν : ℝ}
    (hGrowth : SparseTorusGrowth L z r K C ν) (v : Torus L) :
    SparseTorusGrowth L (fun i ↦ z i + v) r K C ν := by
  intro x R hLo hHi
  have h (i : I) : torusDistance L x (z i + v) = torusDistance L (x - v) (z i) := by
    simpa only [sub_add_cancel] using sparseField_torusDistance_add_right L (x - v) (z i) v
  simp_rw [h]
  exact hGrowth (x - v) R hLo hHi

/-- On a smoothing mesh with width between `r` and `4K`, sparse growth gives
an integer bound on the home-cell multiplicity, uniformly in a common shift. -/
theorem sparseField_torusMesh_homeMultiplicity_le_growth {I : Type*} [Fintype I]
    {L : SideLength} {m : ℕ} (hm : 0 < m) {z : I → Torus L}
    {r K : ℝ} {C : ℝ≥0∞} {ν : ℝ} (hGrowth : SparseTorusGrowth L z r K C ν)
    (hLo : r ≤ torusMeshWidth L m) (hHi : torusMeshWidth L m ≤ 4 * K)
    (v : Torus L) (home : I → Fin 3 → Fin m)
    (hHome : ∀ i, z i + v ∈ torusMeshCell L (home i)) (overlap : ℕ)
    (hOverlap : C * ENNReal.ofReal ((torusMeshWidth L m / r) ^ ν) ≤ (overlap : ℝ≥0∞))
    (c : Fin 3 → Fin m) : ((Finset.univ : Finset I).filter (fun i ↦ home i = c)).card ≤ overlap := by
  apply sparseField_torusMesh_homeMultiplicity_le L hm home (fun i ↦ z i + v) hHome overlap _ c
  intro x
  exact_mod_cast ((hGrowth.translate v) x (torusMeshWidth L m) hLo hHi).trans hOverlap

/-- The radius-`2r` probe balls have mass of order `r³` and fit in the
Gaussian bound about their home-cell centers. -/
theorem sparseField_probeBall_geometry {I : Type*} {L : SideLength} {m : ℕ} (hm : 0 < m)
    {r : ℝ} (hr : 0 ≤ r) (hrWidth : r ≤ torusMeshWidth L m)
    (z : I → Torus L) (home : I → Fin 3 → Fin m)
    (hHome : ∀ i, z i ∈ torusMeshCell L (home i)) (i : I) :
    let P := {x : Torus L | torusDistance L (z i) x ≤ 2 * r}
    MeasurableSet P ∧ volume P ≤ ENNReal.ofReal (32 * Real.pi * r ^ 3) ∧
      ∀ x ∈ P, torusDistance L (torusMeshCenter L (home i)) x ≤ 6 * torusMeshWidth L m := by
  dsimp only
  refine ⟨measurableSet_le (measurable_torusDistance_at L (z i)) measurable_const, ?_, ?_⟩
  · have h := volume_torusShell_le L (z i) (a := 0) (R := 2 * r) le_rfl (by positivity)
    have hSet : {x : Torus L | 0 ≤ torusDistance L (z i) x ∧ torusDistance L (z i) x ≤ 2 * r} =
        {x : Torus L | torusDistance L (z i) x ≤ 2 * r} := by
      ext x
      exact and_iff_right (Real.sqrt_nonneg _)
    rw [hSet, sub_zero] at h
    convert h using 2; ring
  · intro x hx
    have hI := sparseField_torusMeshCell_dist_center_le L hm _ (hHome i)
    have hTri := torusDistance_triangle L (torusMeshCenter L (home i)) (z i) x
    have hx' : torusDistance L (z i) x ≤ 2 * r := hx
    linarith only [hI, hTri, hx', hrWidth, hr]

end
end BoseEinstein

