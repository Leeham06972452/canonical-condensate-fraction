import BoseEinstein.SparseProbeColdQuarterBathMarginal
import BoseEinstein.SparseProbeWarmBathEvenMesh

/-! The uniform mesh of the actual subperiod clock stays within the two bridge readings. -/

namespace BoseEinstein

open MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

theorem sparseProbeColdQuarterBinMesh_width {n : ℕ} (j : Fin n) :
    (sparseProbePhaseMeshTime n j.succ : ℝ) - (sparseProbePhaseMeshTime n j.castSucc : ℝ) = 1 / (n : ℝ) := by
  change (((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) - ((j.val : ℝ) / (n : ℝ)) = _
  push_cast
  ring

theorem sparseProbeColdQuarterBinMesh_oneHalf {n : ℕ} (hEven : Even n) (j : Fin n) :
    (sparseProbePhaseMeshTime n j.succ : ℝ) ≤ 1 / 2 ∨
      1 / 2 ≤ (sparseProbePhaseMeshTime n j.castSucc : ℝ) := by
  obtain ⟨k, hk⟩ := hEven
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hN : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : n = 2 * k)
  change (((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / 2 ∨ 1 / 2 ≤ (j.val : ℝ) / n
  by_cases hj : j.val < k
  · left
    have h : ((j.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
    exact (div_le_iff₀ hn).mpr (by linarith only [h, hN])
  · right
    have h : (k : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (le_of_not_gt hj)
    exact (le_div_iff₀ hn).mpr (by linarith only [h, hN])

theorem sparseProbeColdQuarterBinMesh_geometry {u t : ℝ} (hu : 0 < u) (hMesh : 8 * u ^ 2 ≤ t)
    (j : Fin (sparseProbeWarmBathEvenMesh u t)) :
    let n := sparseProbeWarmBathEvenMesh u t
    let s₀ := sparseProbePhaseMeshTime n j.castSucc
    let s₁ := sparseProbePhaseMeshTime n j.succ
    ((s₁ : ℝ) ≤ 1 / 2 ∨ 1 / 2 ≤ (s₀ : ℝ)) ∧
      0 < (s₁ : ℝ) - (s₀ : ℝ) ∧ (s₁ : ℝ) - (s₀ : ℝ) ≤ 1 / 8 ∧ t * ((s₁ : ℝ) - (s₀ : ℝ)) ≤ u ^ 2 := by
  intro n s₀ s₁
  have hWidth : (s₁ : ℝ) - (s₀ : ℝ) = 1 / (n : ℝ) := sparseProbeColdQuarterBinMesh_width j
  have hSmall : 4 * u ^ 2 ≤ t := by nlinarith only [hMesh, sq_nonneg u]
  have hlo : t / u ^ 2 ≤ (n : ℝ) := (sparseProbeWarmBathEvenMesh_bounds hu hSmall).2.1
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hN : (8 : ℝ) ≤ (n : ℝ) := ((le_div_iff₀ (sq_pos_of_pos hu)).mpr hMesh).trans hlo
  refine ⟨sparseProbeColdQuarterBinMesh_oneHalf (sparseProbeWarmBathEvenMesh_even u t) j, ?_⟩
  rw [hWidth]
  refine ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN, ?_⟩
  rw [mul_one_div]
  exact (div_le_iff₀ hn).mpr (by
    have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp hlo
    linarith only [h])

theorem sparseProbeColdQuarterBinMesh_duration (T : Temperature) {l t : ℝ}
    (hl : 0 < l) (ht : 0 < t) (hClock : l + t = T.val⁻¹ / 2) {n : ℕ} (j : Fin n) :
    let start := suffixTime (subperiodCutTime l t hl ht) (sparseProbePhaseMeshTime n j.castSucc)
    sparseProbeBathBinDuration T start (sparseProbePhaseMeshBathSuffix j) = t / (n : ℝ) := by
  intro start
  rw [sparseProbeColdQuarterBathWindow_duration T hl ht hClock]
  let s := sparseProbePhaseMeshTime n j.castSucc
  let e := sparseProbePhaseMeshTime n j.succ
  let d := sparseProbePhaseMeshBathSuffix j
  have hEq := congrArg (fun q : Time ↦ (q : ℝ)) (sparseProbePhaseMeshBathSuffix_apply j 1)
  change (s : ℝ) + (1 - (s : ℝ)) * ((d : ℝ) * 1) = (1 - 1) * (s : ℝ) + 1 * (e : ℝ) at hEq
  rw [mul_one, sub_self, zero_mul, zero_add, one_mul] at hEq
  have hParam : (1 - (s : ℝ)) * (d : ℝ) = (e : ℝ) - (s : ℝ) := by linarith only [hEq]
  change t * (1 - (s : ℝ)) * (d : ℝ) = _
  rw [mul_assoc, hParam, sparseProbeColdQuarterBinMesh_width j, mul_one_div]

theorem sparseProbeColdQuarterBinMesh_suffix_pos {n : ℕ} (j : Fin n) :
    0 < (sparseProbePhaseMeshBathSuffix j : ℝ) := by
  let s := sparseProbePhaseMeshTime n j.castSucc
  let e := sparseProbePhaseMeshTime n j.succ
  let d := sparseProbePhaseMeshBathSuffix j
  have hEq := congrArg (fun q : Time ↦ (q : ℝ)) (sparseProbePhaseMeshBathSuffix_apply j 1)
  change (s : ℝ) + (1 - (s : ℝ)) * ((d : ℝ) * 1) = (1 - 1) * (s : ℝ) + 1 * (e : ℝ) at hEq
  rw [mul_one, sub_self, zero_mul, zero_add, one_mul] at hEq
  have hParam : (1 - (s : ℝ)) * (d : ℝ) = (e : ℝ) - (s : ℝ) := by linarith only [hEq]
  have hW : (e : ℝ) - (s : ℝ) = 1 / (n : ℝ) := sparseProbeColdQuarterBinMesh_width j
  rw [hW] at hParam
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have h : 0 < (1 - (s : ℝ)) * (d : ℝ) := hParam.symm ▸ (by positivity : (0 : ℝ) < 1 / (n : ℝ))
  exact pos_of_mul_pos_right h (sub_nonneg.mpr s.property.2)

end
end BoseEinstein
