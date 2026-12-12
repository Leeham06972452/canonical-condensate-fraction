import BoseEinstein.PartitionLower

/-!
# Logarithmic comparison of the canonical traces

Combining the two thermal-volume bounds controls the ratio of the
partition functions at a full period and a half period by a constant
to the power of the particle count.
-/

namespace BoseEinstein

noncomputable section

/-- Temperature corresponding to half the original inverse temperature. -/
def doubleTemperature (T : Temperature) : Temperature :=
  ⟨2*T.val, by linarith [T.property]⟩

private theorem thermalVolume_double_le (b : Box) (T : Temperature) :
    thermalVolume b (doubleTemperature T) ≤ 8 * thermalVolume b T := by
  have hS : Real.sqrt (2*T.val) ≤ 2 * Real.sqrt T.val := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by linarith [T.property]), mul_pow, Real.sq_sqrt T.property.le]
    linarith [T.property]
  have hL : thermalSide b (doubleTemperature T) ≤ 2 * thermalSide b T := by
    unfold thermalSide
    change b.side.val * Real.sqrt (2*T.val) / (2 * Real.sqrt Real.pi) ≤ _
    calc
      _ ≤ b.side.val * (2 * Real.sqrt T.val) / (2 * Real.sqrt Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS b.side.property.le) (by positivity)
      _ = _ := by ring
  unfold thermalVolume
  calc
    _ ≤ (2 * thermalSide b T)^3 :=
      pow_le_pow_left₀ (thermalSide_pos b (doubleTemperature T)).le hL _
    _ = _ := by ring

private theorem spectralPartition_pos_at_other_temperature {ι : Type*} (energy : ι → ℝ)
    (T T' : Temperature) (hs : Summable (boltzmannWeight energy T'))
    (h : 0 < partitionFunction energy T) : 0 < partitionFunction energy T' := by
  by_cases hi : Nonempty ι
  · let _ := hi
    exact partitionFunction_pos energy T' hs
  · let _ : IsEmpty ι := not_nonempty_iff.mp hi
    simp only [partitionFunction, tsum_empty, lt_self_iff_false] at h

/-- Positivity of the physical trace is a property of the particle sector
and is independent of the positive temperature. -/
theorem interactionPartitionFunction_pos_of_pos (b : Box) (v : Interaction) (T T' : Temperature)
    (h : 0 < interactionPartitionFunction b v T) : 0 < interactionPartitionFunction b v T' := by
  cases v with
  | bounded w => exact boundedPartitionFunction_pos b w T'
  | hardSphere a =>
    exact spectralPartition_pos_at_other_temperature (hardSphereEigenenergy b a)
      T T' (hardSphereBoltzmannTrace b a T').1 h

/-- A per-particle bound on the trace logarithm needed for the half-period
path entropy estimate. -/
theorem log_partitionFunction_double_sub_le (b : Box) (v : Interaction) (T : Temperature)
    (hSide : 1 ≤ thermalSide b (doubleTemperature T))
    (hN : (b.particles : ℝ) ≤ 4 * thermalVolume b (doubleTemperature T))
    (hLower : (confinementLowerConstant * thermalVolume b T)^b.particles /
      (b.particles.factorial : ℝ) ≤ interactionPartitionFunction b v T) :
    Real.log (interactionPartitionFunction b v (doubleTemperature T)) -
      Real.log (interactionPartitionFunction b v T) ≤
        (b.particles : ℝ) * Real.log (192 * Real.exp 1 / confinementLowerConstant) := by
  let W := thermalVolume b T
  let C := confinementLowerConstant
  let N := b.particles
  let U := 192 * Real.exp 1
  have hW : 0 < W := pow_pos (thermalSide_pos b T) _
  have hNfac : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hL : 0 < (C * W)^N / (N.factorial : ℝ) :=
    div_pos (pow_pos (mul_pos confinementLowerConstant_pos hW) _) hNfac
  have hZ := hL.trans_le hLower
  have hZ' := interactionPartitionFunction_pos_of_pos b v T (doubleTemperature T) hZ
  have hU : 0 < U := by dsimp only [U]; positivity
  have hTop : interactionPartitionFunction b v (doubleTemperature T) ≤ (U * W)^N / (N.factorial : ℝ) := by
    refine (interactionPartitionFunction_le_thermalVolume b v (doubleTemperature T) hSide hN).trans ?_
    apply div_le_div_of_nonneg_right _ hNfac.le
    apply pow_le_pow_left₀
    · exact mul_nonneg (by positivity) (pow_nonneg (thermalSide_pos b (doubleTemperature T)).le _)
    · calc
        _ ≤ (24 * Real.exp 1) * (8 * W) :=
          mul_le_mul_of_nonneg_left (thermalVolume_double_le b T) (by positivity)
        _ = _ := by dsimp only [U]; ring
  have hRatio : interactionPartitionFunction b v (doubleTemperature T) /
      interactionPartitionFunction b v T ≤ (U/C)^N := by
    calc
      _ ≤ ((U*W)^N / (N.factorial : ℝ)) / interactionPartitionFunction b v T :=
        div_le_div_of_nonneg_right hTop hZ.le
      _ ≤ ((U*W)^N / (N.factorial : ℝ)) / ((C*W)^N / (N.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (div_nonneg (pow_nonneg (mul_nonneg hU.le hW.le) _) hNfac.le)
          hL hLower
      _ = _ := by rw [div_div_div_cancel_right₀ hNfac.ne', ← div_pow, mul_div_mul_right _ _ hW.ne']
  rw [← Real.log_div hZ'.ne' hZ.ne', ← Real.log_pow]
  exact Real.log_le_log (div_pos hZ' hZ) hRatio

end
end BoseEinstein
