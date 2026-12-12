import BoseEinstein.PinnedBridgeMesh

/-!
# Self-contact of two legs of a pinned bridge

Subdividing each leg gives bin pairs with a fixed positive separation
around the cycle. The small-ball and fluctuation bounds are uniform
over these pairs.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.PathCutoff OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private def subdividedMeshIndex {k m : ℕ} (i : Fin k) (a : Fin m) : Fin (k * m) :=
  ⟨i.val * m + a.val, (Nat.add_lt_add_left a.isLt _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)⟩

private theorem subdividedMeshIndex_lt {k m : ℕ} {i j : Fin k} (hij : i < j) (a : Fin m) :
    subdividedMeshIndex i a < subdividedMeshIndex j a := by
  change i.val * m + a.val < j.val * m + a.val
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hij a.pos) _

private theorem subdividedMeshTime {k m : ℕ} (i : Fin k) (a : Fin m) (q : Time) :
    meshTime (subdividedMeshIndex i a) q = meshTime i (meshTime a q) := by
  apply Subtype.ext
  have hk : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr i.pos).ne'
  have hm : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr a.pos).ne'
  simp only [meshTime, subdividedMeshIndex, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

private theorem subdividedMeshIndex_difference {k m : ℕ} (i j : Fin k) (a : Fin m) :
    ((subdividedMeshIndex j a : ℝ) - (subdividedMeshIndex i a : ℝ)) / ((k * m : ℕ) : ℝ) =
      ((j : ℝ) - (i : ℝ)) / k := by
  have hk : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr i.pos).ne'
  have hm : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr a.pos).ne'
  simp only [subdividedMeshIndex, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

/-- A finite-mesh self-contact estimate with the variance at the fixed leg separation. -/
theorem measure_pinnedBridgeLegContact_le {k m : ℕ} (hm : 0 < m) {t r s : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) (hs : 0 < s) (i j : Fin k) (hij : i < j) :
    OAI.HardSphere.Bridge.law (pinnedBridgeBinContact t r i j) ≤
      (m : ℝ≥0∞) *
        (ENNReal.ofReal ((2 * (r + 2 * s) *
          (Real.sqrt (2 * Real.pi *
            (scaledBridgeDifferenceVariance t (((j : ℝ) - (i : ℝ)) / k) : ℝ)))⁻¹) ^ 3) +
          2 * ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t / (k * m : ℕ)) ^ 4 / s ^ 8)) := by
  let μ := OAI.HardSphere.Bridge.law
  let S (a : Fin m) := pinnedBridgeBinContact t r (subdividedMeshIndex i a) (subdividedMeshIndex j a)
  let C := ENNReal.ofReal ((2 * (r + 2 * s) *
      (Real.sqrt (2 * Real.pi * (scaledBridgeDifferenceVariance t (((j : ℝ) - (i : ℝ)) / k) : ℝ)))⁻¹) ^ 3) +
    2 * ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t / (k * m : ℕ)) ^ 4 / s ^ 8)
  have hSub : pinnedBridgeBinContact t r i j ⊆ ⋃ a, S a := by
    rintro β ⟨q, hq⟩
    obtain ⟨a, u, rfl⟩ := mesh_covers hm q
    exact mem_iUnion.mpr ⟨a, u, by simpa only [subdividedMeshTime] using hq⟩
  calc
    _ ≤ μ (⋃ a, S a) := measure_mono hSub
    _ ≤ ∑ a : Fin m, μ (S a) := measure_iUnion_fintype_le μ S
    _ ≤ ∑ _a : Fin m, C := by
      apply Finset.sum_le_sum
      intro a _
      have h := measure_pinnedBridgeBinContact_le ht hr hs (subdividedMeshIndex i a) (subdividedMeshIndex j a)
        (subdividedMeshIndex_lt hij a)
      simpa only [S, C, subdividedMeshIndex_difference] using h
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end
end BoseEinstein
