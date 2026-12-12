import BoseEinstein.IdealPartitionBound
import BoseEinstein.TraceFromEigen
import BoseEinstein.Rescaling

/-!
# Thermal-volume upper bound for the interacting partition function

The Gibbs trace is bounded by the ideal trace for both interaction classes.
The Gaussian mode sum yields the thermal-volume estimate in Section 2.
-/

namespace BoseEinstein

noncomputable section

/-- The linear size in units of the thermal wavelength. -/
def thermalSide (b : Box) (T : Temperature) : ℝ :=
  b.side.val * Real.sqrt T.val / (2 * Real.sqrt Real.pi)

/-- The volume in units of the cube of the thermal wavelength. -/
def thermalVolume (b : Box) (T : Temperature) : ℝ :=
  thermalSide b T ^ 3

theorem thermalSide_pos (b : Box) (T : Temperature) : 0 < thermalSide b T :=
  div_pos (mul_pos b.side.property (Real.sqrt_pos.mpr T.property))
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))

theorem thermalVolume_eq_scaled (b : Box) (T : Temperature) {ρ : ℝ} (hρ : 0 < ρ) :
    thermalVolume b T =
      (scaledBox hρ b).volume * scaledInverseTemperature ρ T ^ (-(3 / 2 : ℝ)) := by
  let ℓ := densityLength ρ
  have hℓ : 0 < ℓ := densityLength_pos hρ
  have hβ := scaledInverseTemperature_pos hρ T
  have hs : Real.sqrt (scaledInverseTemperature ρ T) =
      2 * Real.sqrt Real.pi / (ℓ * Real.sqrt T.val) := by
    have h : (2 * Real.sqrt Real.pi / (ℓ * Real.sqrt T.val)) ^ 2 =
        scaledInverseTemperature ρ T := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt T.property.le]
      norm_num [scaledInverseTemperature, ℓ]
    rw [← h, Real.sqrt_sq (div_nonneg (by positivity)
      (mul_nonneg hℓ.le (Real.sqrt_nonneg _)))]
  have hp : scaledInverseTemperature ρ T ^ (-(3 / 2 : ℝ)) =
      ((Real.sqrt (scaledInverseTemperature ρ T)) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hβ.le, Real.sqrt_eq_rpow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    norm_num
  rw [scaledBox_volume hρ, hp, hs]
  simp only [thermalVolume, thermalSide, Box.volume, div_pow, inv_div, mul_pow]
  have hc : ℓ ^ 3 = ρ⁻¹ := densityLength_cube hρ
  rw [hc]
  field_simp [hρ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

theorem interactionPartitionFunction_le_ideal (b : Box) (v : Interaction) (T : Temperature) :
    interactionPartitionFunction b v T ≤
      partitionFunction (occupationKineticEnergy (N := b.particles) b.side) T := by
  cases v with
  | bounded w => exact (boundedBoltzmannTrace b w T).2
  | hardSphere a => exact (hardSphereBoltzmannTrace b a T).2

theorem interactionPartitionFunction_le_factorial (b : Box) (v : Interaction) (T : Temperature) :
    interactionPartitionFunction b v T ≤
      (2 * Real.exp 1 * ((b.particles : ℝ) + (1 + thermalSide b T) ^ 3)) ^ b.particles /
        (b.particles.factorial : ℝ) := by
  refine (interactionPartitionFunction_le_ideal b v T).trans
    ((idealPartitionFunction_le_factorial b T).trans ?_)
  have hQ := oneParticleHeatTrace_pos b.side T
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add_right (oneParticleHeatTrace_le b.side T) _)
    (by positivity)

/-- The Section 2 upper bound when the thermal volume is at least one
and the particle number is at most four times the thermal volume. -/
theorem interactionPartitionFunction_le_thermalVolume (b : Box) (v : Interaction) (T : Temperature)
    (hside : 1 ≤ thermalSide b T) (hN : (b.particles : ℝ) ≤ 4 * thermalVolume b T) :
    interactionPartitionFunction b v T ≤
      (24 * Real.exp 1 * thermalVolume b T) ^ b.particles / (b.particles.factorial : ℝ) := by
  have hx := thermalSide_pos b T
  have hc : (1 + thermalSide b T) ^ 3 ≤ 8 * thermalVolume b T := by
    calc
      _ ≤ (2 * thermalSide b T) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = _ := by rw [thermalVolume, mul_pow]; norm_num
  refine (interactionPartitionFunction_le_factorial b v T).trans ?_
  have hnC : 2 * Real.exp 1 * ((b.particles : ℝ) + (1 + thermalSide b T) ^ 3) ≤
      24 * Real.exp 1 * thermalVolume b T := by
    calc
      _ ≤ 2 * Real.exp 1 * (4 * thermalVolume b T + 8 * thermalVolume b T) :=
        mul_le_mul_of_nonneg_left (add_le_add hN hc) (by positivity)
      _ = _ := by ring
  gcongr

end
end BoseEinstein
