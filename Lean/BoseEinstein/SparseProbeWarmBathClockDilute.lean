import BoseEinstein.SparseProbeWarmBathEvenMesh

/-! A uniform eighth-width bound for the microscopic physical trim. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MarkedSegment OAI.HardSphere.Wiener

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

theorem sparseWholePeriodAnchorBin_width_le_eighth (a : s.Arm) (i : Fin (s.lengths.length + 1))
    {u : ℝ} (hu : 0 < u) (hMesh : 8 * u ^ 2 ≤ s.halfTime.val)
    (j : Fin (sparseProbeWarmBathEvenMesh u s.halfTime.val)) :
    (s.sparseWholePeriodAnchorBinEnd a i j : ℝ) - (s.sparseWholePeriodAnchorBinStart a i j : ℝ) ≤ 1 / 8 := by
  let m := sparseProbeWarmBathEvenMesh u s.halfTime.val
  have hSmall : 4 * u ^ 2 ≤ s.halfTime.val := by nlinarith only [hMesh, sq_nonneg u]
  have hRatio : (8 : ℝ) ≤ s.halfTime.val / u ^ 2 := (le_div_iff₀ (sq_pos_of_pos hu)).mpr hMesh
  have hm : (8 : ℝ) ≤ (m : ℝ) := hRatio.trans (sparseProbeWarmBathEvenMesh_bounds hu hSmall).2.1
  have hN : (1 : ℝ) ≤ (halfPieces k : ℝ) := by
    unfold halfPieces
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hm₀ : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hProd : (8 : ℝ) ≤ (m : ℝ) * (halfPieces k : ℝ) :=
    hm.trans (le_mul_of_one_le_right hm₀ hN)
  rw [s.sparseWholePeriodAnchorBin_width]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hProd

end
end BoseEinstein.OpenArmWholePeriodStitch
