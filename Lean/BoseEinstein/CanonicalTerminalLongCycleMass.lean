import BoseEinstein.CanonicalTerminalShortCycleConcentration
import BoseEinstein.CanonicalTerminalShortCycleUpper
import BoseEinstein.TerminalRetainedMarkMassLoss

/-! # Long-cycle supply in a physical terminal region -/

namespace BoseEinstein

open Classical MeasureTheory Set
open scoped ENNReal
open private canonicalTerminalCount_shortCycle_eq_sum from BoseEinstein.CanonicalTerminalShortCycleMean
open private integral_abs_le_sqrt_integral_sq from BoseEinstein.TerminalRetainedMarkMassLoss

noncomputable section

/-- Phase-zero vertices in the region on cycles longer than the required
cut window. The cutoff may include an extra buffer beyond the short-cycle cutoff. -/
def canonicalTerminalLongLabels (b : Box) (A : Set (Torus b.side)) (Q : ℕ)
    (p : CanonicalLoopSample b) : Finset (Fin b.particles) :=
  Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A ∧ Q < rootedCycleLength p.1 j

theorem canonicalTerminalLongLabels_card_eq (b : Box) (A : Set (Torus b.side)) (Q : ℕ)
    (p : CanonicalLoopSample b) :
    (canonicalTerminalLongLabels b A Q p).card =
      canonicalTerminalCount b A (fun j ↦ {σ | Q < rootedCycleLength σ j}) p := by
  unfold canonicalTerminalLongLabels canonicalTerminalCount
  rw [← Finset.sum_boole (R := ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Set.indicator, mem_inter_iff, mem_preimage, mem_ofPred_eq, Pi.one_apply]

/-- Integer indices for lengths strictly above the short cutoff and at most
the buffered cutoff. Index `n` denotes length `n + 1`. -/
def terminalCycleBand (b : Box) (P Q : ℕ) : Finset ℕ :=
  (Finset.range (min b.particles Q)).filter fun n ↦ P ≤ n

/-- The physical count lost from excluding the additional middle lengths. -/
def canonicalTerminalBandCount (b : Box) (A : Set (Torus b.side)) (P Q : ℕ)
    (p : CanonicalLoopSample b) : ℝ :=
  ∑ n ∈ terminalCycleBand b P Q, canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j = n + 1}) p

/-- The free return activity and deleted-sector partition ratio for one
cycle length on the actual torus. -/
def canonicalTerminalCycleActivity (b : Box) (v : Interaction) (T : Temperature) (n : ℕ) : ℝ :=
  (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
    interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T /
    interactionPartitionFunction b v T

theorem canonicalTerminalBandCount_integrable (b : Box) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (P Q : ℕ) (ν : Measure (CanonicalLoopSample b)) [IsFiniteMeasure ν] :
    Integrable (canonicalTerminalBandCount b A P Q) ν := by
  exact integrable_finsetSum _ fun _ _ ↦ canonicalTerminalCount_integrable b A hA _ ν

private theorem canonicalTerminalCount_nonneg (b : Box) (A : Set (Torus b.side))
    (C : Fin b.particles → Set (Equiv.Perm (Fin b.particles))) (p : CanonicalLoopSample b) :
    0 ≤ canonicalTerminalCount b A C p := by
  exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p

theorem canonicalTerminalBandCount_nonneg (b : Box) (A : Set (Torus b.side)) (P Q : ℕ)
    (p : CanonicalLoopSample b) : 0 ≤ canonicalTerminalBandCount b A P Q p :=
  Finset.sum_nonneg fun _ _ ↦ canonicalTerminalCount_nonneg b A _ p

/-- The mean loss from a longer cut window is bounded by the sum of the
actual canonical upper activities for the additional lengths. -/
theorem integral_canonicalTerminalBandCount_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (P Q : ℕ) :
    (∫ p, canonicalTerminalBandCount b A P Q p ∂canonicalLoopMeasure b v T) ≤
      (volume : Measure (Torus b.side)).real A * ∑ n ∈ terminalCycleBand b P Q,
        canonicalTerminalCycleActivity b v T n := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let f (n : ℕ) := canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j = n + 1})
  change (∫ p, ∑ n ∈ terminalCycleBand b P Q, f n p ∂canonicalLoopMeasure b v T) ≤ _
  rw [integral_finsetSum _ (fun _ _ ↦ canonicalTerminalCount_integrable b A hA _ _), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn' := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).trans_le (min_le_left _ _)
  exact integral_canonicalTerminalCount_rootedCycleLength_le b v T hA n hn' hZ

/-- The long, short, and additional buffered populations partition the
actual phase-zero vertices in the terminal region. -/
theorem canonicalTerminalLongLabels_count_partition (b : Box) (A : Set (Torus b.side))
    {P Q : ℕ} (hPQ : P ≤ Q) (p : CanonicalLoopSample b) :
    ((canonicalTerminalLongLabels b A Q p).card : ℝ) +
        canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P}) p +
        canonicalTerminalBandCount b A P Q p = canonicalTerminalCount b A (fun _ ↦ univ) p := by
  let f (k : ℕ) := canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j ≤ k}) p
  have hQ : f Q = f P + canonicalTerminalBandCount b A P Q p := by
    unfold f canonicalTerminalBandCount terminalCycleBand
    rw [canonicalTerminalCount_shortCycle_eq_sum, canonicalTerminalCount_shortCycle_eq_sum]
    have hRange : (Finset.range (min b.particles Q)).filter (fun n ↦ n < P) =
        Finset.range (min b.particles P) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      omega
    rw [← hRange, ← Finset.sum_filter_add_sum_filter_not _ (fun n ↦ n < P)]
    simp only [not_lt]
  rw [canonicalTerminalLongLabels_card_eq]
  simp_rw [← rootedCycleLength_eq_card_sameCycle]
  change canonicalTerminalCount b A (fun j ↦ {σ | Q < rootedCycleLength σ j}) p + f P +
    canonicalTerminalBandCount b A P Q p = _
  rw [add_assoc, ← hQ]
  unfold f canonicalTerminalCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hA : canonicalPhaseZeroPosition b j p ∈ A <;>
    by_cases hQ : rootedCycleLength p.1 j ≤ Q <;>
    simp [Set.indicator, hA, hQ, lt_of_not_ge]

theorem canonicalTerminalLongLabels_integrable (b : Box) {A : Set (Torus b.side)}
    (hA : MeasurableSet A) (Q : ℕ) (ν : Measure (CanonicalLoopSample b)) [IsFiniteMeasure ν] :
    Integrable (fun p ↦ ((canonicalTerminalLongLabels b A Q p).card : ℝ)) ν := by
  simp_rw [canonicalTerminalLongLabels_card_eq]
  exact canonicalTerminalCount_integrable b A hA _ ν

/-- The normalized supply before Bernoulli marking differs from the target
long-cycle density by the physical total count, short count, and buffered
middle-length errors. -/
theorem integral_abs_canonicalTerminalLongDensity_sub_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    {P Q : ℕ} (hPQ : P ≤ Q) (thermal : ℝ) :
    let μ := canonicalLoopMeasure b v T
    let V := (volume : Measure (Torus b.side)).real A
    let ρ := (b.particles : ℝ) / b.volume
    let total := canonicalTerminalCount b A (fun _ ↦ univ)
    let short := canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P})
    (∫ p, |((canonicalTerminalLongLabels b A Q p).card : ℝ) / V - (ρ - thermal)| ∂μ) ≤
      (∫ p, |total p / V - ρ| ∂μ) + (∫ p, |short p / V - thermal| ∂μ) +
        ∑ n ∈ terminalCycleBand b P Q, canonicalTerminalCycleActivity b v T n := by
  intro μ V ρ total short
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let C := canonicalTerminalBandCount b A P Q
  have hTotal : Integrable (fun p ↦ |total p / V - ρ|) μ :=
    (((canonicalTerminalCount_integrable b A hA _ μ).div_const _).sub (integrable_const _)).abs
  have hShort : Integrable (fun p ↦ |short p / V - thermal|) μ :=
    (((canonicalTerminalCount_integrable b A hA _ μ).div_const _).sub (integrable_const _)).abs
  have hLong := ((canonicalTerminalLongLabels_integrable b hA Q μ).div_const V).sub
    (integrable_const (ρ - thermal))
  have hC : Integrable (fun p ↦ C p / V) μ := (canonicalTerminalBandCount_integrable b hA P Q μ).div_const _
  have hInt : (∫ p, C p / V ∂μ) ≤ ∑ n ∈ terminalCycleBand b P Q, canonicalTerminalCycleActivity b v T n := by
    rw [integral_div, div_le_iff₀ hVol, mul_comm]
    exact integral_canonicalTerminalBandCount_le b v T hZ hA P Q
  calc
    _ ≤ ∫ p, |total p / V - ρ| + |short p / V - thermal| + C p / V ∂μ := by
      apply integral_mono hLong.abs ((hTotal.add hShort).add hC)
      intro p
      have hPart := canonicalTerminalLongLabels_count_partition b A hPQ p
      change ((canonicalTerminalLongLabels b A Q p).card : ℝ) + short p + C p = total p at hPart
      have hSub : ((canonicalTerminalLongLabels b A Q p).card : ℝ) / V - (ρ - thermal) =
          ((total p / V - ρ) - (short p / V - thermal)) - C p / V := by rw [← hPart]; ring
      simp only [Pi.sub_apply, hSub]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_of_eq
        (abs_of_nonneg (div_nonneg (canonicalTerminalBandCount_nonneg b A P Q p) hVol.le))))
    _ = (∫ p, |total p / V - ρ| ∂μ) + (∫ p, |short p / V - thermal| ∂μ) + ∫ p, C p / V ∂μ := by
      have hAdd := integral_add (hTotal.add hShort) hC
      simp only [Pi.add_apply] at hAdd
      rw [hAdd, integral_add hTotal hShort]
    _ ≤ _ := add_le_add le_rfl hInt

/-- The normalized mean long count is at most the exact canonical total
density. This gives a marking variance bound independent of the number of
labels in the box. -/
theorem integral_canonicalTerminalLongDensity_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (hVol : 0 < (volume : Measure (Torus b.side)).real A) (Q : ℕ) :
    (∫ p, ((canonicalTerminalLongLabels b A Q p).card : ℝ) / volume.real A ∂canonicalLoopMeasure b v T) ≤
      (b.particles : ℝ) / b.volume := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hBound (p : CanonicalLoopSample b) : ((canonicalTerminalLongLabels b A Q p).card : ℝ) ≤
      canonicalTerminalCount b A (fun _ ↦ univ) p := by
    have hPart := canonicalTerminalLongLabels_count_partition b A (P := Q) (Q := Q) le_rfl p
    linarith only [hPart, canonicalTerminalCount_nonneg b A
      (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ Q}) p, canonicalTerminalBandCount_nonneg b A Q Q p]
  rw [integral_div, div_le_iff₀ hVol]
  exact (integral_mono (canonicalTerminalLongLabels_integrable b hA Q μ)
    (canonicalTerminalCount_integrable b A hA _ μ) hBound).trans_eq (integral_canonicalTerminalTotalCount b v T hZ hA)

/-- The lower normalized activity from accepted zero-winding insertions. -/
def canonicalTerminalShortLowerActivity (b : Box) (v : Interaction) (T : Temperature)
    (P : ℕ) (q : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.range (min b.particles P), euclideanCycleReturnWeight b T (n + 1) *
    interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T * q n /
    interactionPartitionFunction b v T) / b.volume

/-- The pair-removal activity for one cycle, summed over the cutoff. -/
def canonicalTerminalShortPairActivity (b : Box) (T : Temperature) (P : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (min b.particles P), a n *
    (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal

/-- The actual canonical short count converges in mean absolute error
whenever the accepted lower, upper, and pair activities converge to the
same thermal density and the cutoff to terminal-volume ratio vanishes. -/
theorem integral_abs_canonicalTerminalShortDensity_sub_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    (P : ℕ) (a q : ℕ → ℝ) {thermal : ℝ} (hThermal : 0 ≤ thermal)
    (ha : ∀ n < min b.particles P, 0 ≤ a n) (hq : ∀ n < min b.particles P, 0 ≤ q n)
    (hBath : ∀ n < min b.particles P,
      0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    (hAccept : ∀ n < min b.particles P, ENNReal.ofReal (q n) ≤
      cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n))
    (hRatio : ∀ n < min b.particles P, ∀ m < min b.particles P,
      m + 1 ≤ b.particles - (n + 1) →
      interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T /
        interactionPartitionFunction b v T ≤ a n * a m) :
    let μ := canonicalLoopMeasure b v T
    let V := (volume : Measure (Torus b.side)).real A
    let c := canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P})
    (∫ p, |c p / V - thermal| ∂μ) ≤ Real.sqrt
      (canonicalTerminalShortPairActivity b T P a ^ 2 + ((P : ℝ) / V) *
        (∑ n ∈ Finset.range (min b.particles P), canonicalTerminalCycleActivity b v T n) -
        2 * thermal * canonicalTerminalShortLowerActivity b v T P q + thermal ^ 2) := by
  intro μ V c
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let mean := (∫ p, c p ∂μ) / V
  have hLower : canonicalTerminalShortLowerActivity b v T P q ≤ mean := by
    apply (le_div_iff₀ hVol).mpr
    have h := integral_canonicalTerminalShortCycleCount_ge b v T hA P q hZ hBath hq hAccept
    simp_rw [← canonicalTerminalCount_shortCycle_eq_card b A P] at h
    convert h using 1
    simp only [canonicalTerminalShortLowerActivity, Box.volume]
    ring
  have hUpper : mean ≤ ∑ n ∈ Finset.range (min b.particles P), canonicalTerminalCycleActivity b v T n := by
    apply (div_le_iff₀ hVol).mpr
    rw [mul_comm]
    have h := integral_canonicalTerminalShortCycleCount_le b v T hA P hZ
    simp_rw [← canonicalTerminalCount_shortCycle_eq_card b A P] at h
    exact h
  have hc : Integrable c μ := canonicalTerminalCount_integrable b A hA _ μ
  have hCentered : Integrable (fun p ↦ c p / V - thermal) μ :=
    (hc.div_const _).sub (integrable_const _)
  have hSq : Integrable (fun p ↦ (c p / V - thermal) ^ 2) μ := by
    refine (integrable_const (((b.particles : ℝ) / V + |thermal|) ^ 2)).mono'
      (hCentered.aestronglyMeasurable.pow 2) ?_
    filter_upwards with p
    have hCap : |c p / V| ≤ (b.particles : ℝ) / V := by
      rw [abs_of_nonneg (div_nonneg (canonicalTerminalCount_nonneg b A _ p) hVol.le)]
      apply div_le_div_of_nonneg_right _ hVol.le
      rw [canonicalTerminalCount_shortCycle_eq_card]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hCap le_rfl)) 2
  refine (integral_abs_le_sqrt_integral_sq hCentered hSq).trans (Real.sqrt_le_sqrt ?_)
  have hMom := canonicalTerminalShortCycleMass_centeredSecondMoment_le b v T hZ hA hVol P a thermal ha hRatio
  exact hMom.trans (by
    change canonicalTerminalShortPairActivity b T P a ^ 2 + (P / V) * mean - 2 * thermal * mean + thermal ^ 2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left hUpper (div_nonneg (Nat.cast_nonneg P) hVol.le),
      mul_le_mul_of_nonneg_left hLower (by positivity : 0 ≤ 2 * thermal)])

end
end BoseEinstein
