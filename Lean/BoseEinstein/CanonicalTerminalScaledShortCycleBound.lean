import BoseEinstein.CanonicalTerminalLongCycleMass
import BoseEinstein.CanonicalTerminalScaledCycleReturns
import BoseEinstein.LongProbePartitionRatio

/-! # The scaled short-cycle deviation from the one- and two-cycle removals -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The normalized phase-zero short-cycle deviation in a physical terminal region. -/
def canonicalTerminalShortDensityError (b : Box) (v : Interaction) (T : Temperature)
    (A : Set (Torus b.side)) (P : ℕ) (ρ thermal : ℝ) : ℝ :=
  ∫ p, |canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P}) p /
    (ρ * (volume : Measure (Torus b.side)).real A) - thermal| ∂canonicalLoopMeasure b v T

/-- The upper activity of normalized short cycles from a total-removal rate. -/
def scaledTerminalShortRemovalActivity (b : Box) (T : Temperature) (P : ℕ) (ρ rate : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (min b.particles P), Real.exp (rate * (n + 1 : ℕ)) *
    ((freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal / ρ)

/-- The normalized lower activity from the accepted zero-winding insertions. -/
def scaledTerminalShortAcceptedActivity (b : Box) (v : Interaction) (T : Temperature) (P : ℕ)
    (ρ : ℝ) (q : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (min b.particles P), idealCycleCoefficient (scaledInverseTemperature ρ T) n *
    (interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T /
      interactionPartitionFunction b v T) * q n

set_option maxHeartbeats 1300000 in
/-- For the physical short-cycle count, distinct cycles cost the square
of the removal activity. Same-cycle pairs cost the cutoff times the mean.
The lower activity supplies the centered first-moment term. -/
theorem canonicalTerminalShortDensityError_le_removal (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (hVol : 0 < (volume : Measure (Torus b.side)).real A) (P : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (q : ℕ → ℝ) (rate thermal : ℝ) (hThermal : 0 ≤ thermal)
    (hq : ∀ n < min b.particles P, 0 ≤ q n)
    (hBath : ∀ n < min b.particles P,
      0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    (hAccept : ∀ n < min b.particles P, ENNReal.ofReal (q n) ≤
      cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n))
    (hRatio : ∀ k ≤ min b.particles (2 * P),
      interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
        interactionPartitionFunction b v T ≤ Real.exp (rate * k)) :
    let V := ρ * (volume : Measure (Torus b.side)).real A
    let U := scaledTerminalShortRemovalActivity b T P ρ rate
    let L := scaledTerminalShortAcceptedActivity b v T P ρ q
    canonicalTerminalShortDensityError b v T A P ρ thermal ≤
      Real.sqrt (U ^ 2 + ((P : ℝ) / V) * U - 2 * thermal * L + thermal ^ 2) := by
  intro V U L
  let vol := (volume : Measure (Torus b.side)).real A
  let a (n : ℕ) := Real.exp (rate * (n + 1 : ℕ))
  let K (n : ℕ) := (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal
  let c := canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P})
  have hTwo (n : ℕ) (hn : n < min b.particles P) (m : ℕ) (hm : m < min b.particles P)
      (hFit : m + 1 ≤ b.particles - (n + 1)) :
      interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T /
        interactionPartitionFunction b v T ≤ a n * a m := by
    have hN := hn.trans_le (min_le_left _ _)
    have hnP := hn.trans_le (min_le_right _ _)
    have hmP := hm.trans_le (min_le_right _ _)
    have hSum : (n + 1) + (m + 1) ≤ min b.particles (2 * P) := le_min (by omega) (by omega)
    dsimp only [a]
    rw [Nat.sub_sub, ← Real.exp_add, ← mul_add, ← Nat.cast_add]
    exact hRatio _ hSum
  have hPair : canonicalTerminalShortPairActivity b T P a = ρ * U := by
    unfold canonicalTerminalShortPairActivity U scaledTerminalShortRemovalActivity
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    change a n * K n = ρ * (a n * (K n / ρ))
    field_simp
  have hUpper : (∑ n ∈ Finset.range (min b.particles P), canonicalTerminalCycleActivity b v T n) ≤ ρ * U := by
    rw [← hPair]
    apply Finset.sum_le_sum
    intro n hn
    have h := Finset.mem_range.mp hn
    have hN := h.trans_le (min_le_left _ _)
    have hP := h.trans_le (min_le_right _ _)
    change K n * _ / _ ≤ a n * K n
    rw [mul_div_assoc, mul_comm (a n)]
    exact mul_le_mul_of_nonneg_left (hRatio (n + 1) (le_min (by omega) (by omega))) ENNReal.toReal_nonneg
  have hLower : canonicalTerminalShortLowerActivity b v T P q = ρ * L := by
    unfold canonicalTerminalShortLowerActivity L scaledTerminalShortAcceptedActivity
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have h := euclideanCycleReturnWeight_div_densityVolume hρ b T n
    rw [div_eq_iff (mul_pos hρ b.volume_pos).ne'] at h
    rw [h]
    field_simp [b.volume_pos.ne', hZ.ne']
  have hPhysical := integral_abs_canonicalTerminalShortDensity_sub_le b v T hZ hA hVol P a q
    (mul_nonneg hρ.le hThermal) (fun n _ ↦ Real.exp_nonneg _) hq hBath hAccept hTwo
  have hError : (∫ p, |c p / vol - ρ * thermal| ∂canonicalLoopMeasure b v T) =
      ρ * canonicalTerminalShortDensityError b v T A P ρ thermal := by
    have hPoint (p : CanonicalLoopSample b) : |c p / vol - ρ * thermal| =
        ρ * |c p / (ρ * vol) - thermal| := by
      calc
        _ = |ρ * (c p / (ρ * vol) - thermal)| := congrArg abs (by field_simp [hρ.ne', hVol.ne'])
        _ = _ := by rw [abs_mul, abs_of_pos hρ]
    simp_rw [hPoint, integral_const_mul]
    rfl
  dsimp only at hPhysical
  change (∫ p, |c p / vol - ρ * thermal| ∂canonicalLoopMeasure b v T) ≤ _ at hPhysical
  rw [hError, hPair, hLower] at hPhysical
  refine le_of_mul_le_mul_left (hPhysical.trans ?_) hρ
  let error := U ^ 2 + ((P : ℝ) / V) * U - 2 * thermal * L + thermal ^ 2
  calc
    _ ≤ Real.sqrt (ρ ^ 2 * error) := Real.sqrt_le_sqrt ?_
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
  · show _ ≤ ρ ^ 2 * (U ^ 2 + ((P : ℝ) / V) * U - 2 * thermal * L + thermal ^ 2)
    have hEq : ρ ^ 2 * (U ^ 2 + ((P : ℝ) / V) * U - 2 * thermal * L + thermal ^ 2) =
        (ρ * U) ^ 2 + ((P : ℝ) / vol) * (ρ * U) - 2 * (ρ * thermal) * (ρ * L) + (ρ * thermal) ^ 2 := by
      change ρ ^ 2 * (U ^ 2 + ((P : ℝ) / (ρ * vol)) * U - 2 * thermal * L + thermal ^ 2) = _
      field_simp
    rw [hEq]
    gcongr

end
end BoseEinstein
