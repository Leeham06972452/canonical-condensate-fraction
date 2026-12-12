import BoseEinstein.AdjacentFreeEnergyThermodynamic

/-!
# Adjacent partition ratios and the free-energy difference
-/

namespace BoseEinstein

noncomputable section

/-- For the two sectors m and m+1, the smaller partition mass divided by the larger one. -/
def boundedAdjacentPartitionRatio (b : Box) (w : BoundedRepulsion) (T : Temperature) (m : ℕ) : ℝ :=
  interactionPartitionFunction (b.withParticles m) (.bounded w) T /
    interactionPartitionFunction (b.withParticles (m + 1)) (.bounded w) T

theorem boundedAdjacentPartitionRatio_pos (b : Box) (w : BoundedRepulsion) (T : Temperature) (m : ℕ) :
    0 < boundedAdjacentPartitionRatio b w T m :=
  div_pos (boundedPartitionFunction_pos _ _ _) (boundedPartitionFunction_pos _ _ _)

theorem canonicalFreeEnergy_adjacent_eq_log_boundedRatio (b : Box) (w : BoundedRepulsion)
    (T : Temperature) (m : ℕ) :
    adjacentDifference (fun j ↦ canonicalFreeEnergy (b.withParticles j) (.bounded w) T) m =
      T.val * Real.log (boundedAdjacentPartitionRatio b w T m) := by
  unfold adjacentDifference canonicalFreeEnergy boundedAdjacentPartitionRatio
  have h₁ : 0 < interactionPartitionFunction (b.withParticles m) (.bounded w) T :=
    boundedPartitionFunction_pos _ _ _
  have h₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.bounded w) T :=
    boundedPartitionFunction_pos _ _ _
  rw [Real.log_div h₁.ne' h₂.ne']
  ring

/-- Transfer the ratio defect to free energies when the smaller ratio has a positive lower bound. -/
theorem boundedAdjacentFreeEnergy_defect_of_ratio_lower (b : Box) (w : BoundedRepulsion)
    (T : Temperature) (m : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hLower : c ≤ boundedAdjacentPartitionRatio b w T m)
    (hDef : boundedAdjacentPartitionRatio b w T (m + 1) ≤ boundedAdjacentPartitionRatio b w T m + C / b.volume) :
    adjacentDifference (fun j ↦ canonicalFreeEnergy (b.withParticles j) (.bounded w) T) (m + 1) ≤
      adjacentDifference (fun j ↦ canonicalFreeEnergy (b.withParticles j) (.bounded w) T) m +
        (T.val * C / c) / b.volume := by
  let x := boundedAdjacentPartitionRatio b w T m
  let y := boundedAdjacentPartitionRatio b w T (m + 1)
  let ε := C / b.volume
  have hx : 0 < x := hc.trans_le hLower
  have hy : 0 < y := boundedAdjacentPartitionRatio_pos b w T _
  have hε : 0 ≤ ε := div_nonneg hC b.volume_pos.le
  have hLog : Real.log y ≤ Real.log x + ε / c := by
    have hPos : 0 < 1 + ε / x := by positivity
    calc
      _ ≤ Real.log (x + ε) := Real.log_le_log hy hDef
      _ = Real.log x + Real.log (1 + ε / x) := by
        rw [← Real.log_mul hx.ne' hPos.ne']
        congr 1
        field_simp
      _ ≤ Real.log x + ε / x := by
        apply add_le_add le_rfl
        have := Real.log_le_sub_one_of_pos hPos
        linarith
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left hε hc hLower)
  rw [canonicalFreeEnergy_adjacent_eq_log_boundedRatio b w T (m + 1),
    canonicalFreeEnergy_adjacent_eq_log_boundedRatio b w T m]
  change T.val * Real.log y ≤ T.val * Real.log x + (T.val * C / c) / b.volume
  calc
    _ ≤ T.val * (Real.log x + ε / c) := mul_le_mul_of_nonneg_left hLog T.property.le
    _ = _ := by dsimp only [ε]; ring

end
end BoseEinstein
