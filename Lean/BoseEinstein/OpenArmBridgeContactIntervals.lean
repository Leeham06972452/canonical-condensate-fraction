import BoseEinstein.OpenArmBridgeContactScales
import OAI.Analysis.HardSphere.Bridges.MeshLegHit

/-!
# Sampling overlap intervals between an arm and its bath

Split the equal-phase overlaps into interior intervals on which both
clocks are Lipschitz in a common interval parameter. A uniform mesh in
that parameter controls both clocks and gives an explicit sample count.
-/

namespace BoseEinstein

open OAI.HardSphere.PathCutoff OAI.HardSphere.Wiener

noncomputable section

variable {F I : Type*}

/-- A sample lies at the start of a bin of the shared clock on one
interior interval. -/
def openArmOverlapMesh (overlap : F → Time → Time → Prop) (pin : F → Bool → Time)
    (piece : I → F) (armClock frozenClock : I → Time → Time) (n : ℕ) :
    OpenArmBathMesh F (I × Fin n) where
  overlap := overlap
  frozenPin := pin
  piece j := piece j.1
  armTime j := armClock j.1 (meshTime j.2 0)
  frozenTime j := frozenClock j.1 (meshTime j.2 0)

/-- For any interior equal-phase point the same sample is close in
both clocks. The interval-dependent clock scale appears in the
corresponding modulus threshold. -/
theorem openArmOverlapMesh_covers (overlap : F → Time → Time → Prop) (pin : F → Bool → Time)
    (piece : I → F) (armClock frozenClock : I → Time → Time) {n : ℕ} (hn : 0 < n)
    {armScale frozenScale : ℝ} (ha : 0 ≤ armScale) (hf : 0 ≤ frozenScale)
    (hArm : ∀ i (s q : Time), |(armClock i s : ℝ) - (armClock i q : ℝ)| ≤ armScale * |(s : ℝ) - (q : ℝ)|)
    (hFrozen : ∀ i (s q : Time), |(frozenClock i s : ℝ) - (frozenClock i q : ℝ)| ≤ frozenScale * |(s : ℝ) - (q : ℝ)|)
    (i : I) (s : Time) :
    let m := openArmOverlapMesh overlap pin piece armClock frozenClock n
    ∃ j, m.piece j = piece i ∧ |(armClock i s : ℝ) - (m.armTime j : ℝ)| ≤ armScale / n ∧
      |(frozenClock i s : ℝ) - (m.frozenTime j : ℝ)| ≤ frozenScale / n := by
  obtain ⟨k, q, rfl⟩ := OAI.HardSphere.Bridge.mesh_covers hn s
  have hDiff : |(meshTime k q : ℝ) - (meshTime k 0 : ℝ)| ≤ 1 / (n : ℝ) := by
    change |((k : ℝ) + (q : ℝ)) / n - ((k : ℝ) + ((0 : Time) : ℝ)) / n| ≤ _
    have h : (((0 : Time) : ℝ)) = 0 := rfl
    rw [h, ← sub_div, add_zero, add_sub_cancel_left, abs_div, abs_of_nonneg q.property.1,
      abs_of_nonneg (Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right q.property.2 (Nat.cast_nonneg _)
  refine ⟨(i, k), rfl, ?_, ?_⟩
  · exact (hArm i (meshTime k q) (meshTime k 0)).trans
      (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hDiff ha)
  · exact (hFrozen i (meshTime k q) (meshTime k 0)).trans
      (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hDiff hf)

/-- With `ceil (u^(-7/4))` bins, the number of sampled time pairs is
at most twice the number of interior intervals times `u^(-7/4)`. -/
theorem openArmOverlapMesh_count_le [Fintype I] {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) :
    (Fintype.card (I × Fin ⌈u ^ (-(7 / 4) : ℝ)⌉₊) : ℝ) ≤
      (2 * (Fintype.card I : ℝ)) * u ^ (-(7 / 4) : ℝ) := by
  let a := u ^ (-(7 / 4) : ℝ)
  have ha : 1 ≤ a := by
    dsimp only [a]
    rw [Real.rpow_neg hu.le]
    have hPow := Real.rpow_le_rpow hu.le hu₁ (by norm_num : 0 ≤ (7 / 4 : ℝ))
    rw [Real.one_rpow] at hPow
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hu _)).mpr hPow
  have hCeil : (⌈a⌉₊ : ℝ) ≤ 2 * a := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans ha)
    linarith
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hCeil (Nat.cast_nonneg (Fintype.card I))).trans_eq (by ring)

end
end BoseEinstein
