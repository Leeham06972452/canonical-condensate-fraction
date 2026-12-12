import BoseEinstein.LocalStateWeylMomentumSelection
import BoseEinstein.LocalStateIdentificationHusimi

/-!
# The one-mode Husimi marginal of a physical canonical sector
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem occupation_count_add_exterior {N : ℕ} (n : Occupation N) (k : Mode) :
    n.counts k + (n.counts.erase k).sum (fun _ t ↦ t) = N :=
  (Finsupp.add_sum_erase' n.counts k (fun _ t ↦ t) (fun _ ↦ rfl)).trans n.total

private theorem occupation_eq_of_exterior_eq {N : ℕ} {n m : Occupation N} {k : Mode}
    (h : n.counts.erase k = m.counts.erase k) : n = m := by
  have hn := occupation_count_add_exterior n k
  have hm := occupation_count_add_exterior m k
  rw [h] at hn
  have hcount : n.counts k = m.counts k := Nat.add_right_cancel (hn.trans hm.symm)
  have heq : n.counts = m.counts := by
    ext j
    by_cases hj : j = k
    · rw [hj, hcount]
    · simpa only [Finsupp.erase_ne hj] using DFunLike.congr_fun h j
  cases n
  cases m
  simp_all

variable {b : Box} {v : Interaction}

/-- Trace out all plane-wave modes except `k`, indexed by the two matrix
indices of the retained number oscillator. The exterior occupation is
the same on both sides of each summed matrix element. -/
def SectorSpectralTrial.reducedModeDensityEntry (s : SectorSpectralTrial b v) (k : Mode)
    (a d : ℕ) : ℂ := by
  classical
  exact ∑' n : Occupation b.particles, if n.counts k = a then
    ∑' m : Occupation b.particles, if n.counts.erase k = m.counts.erase k ∧ m.counts k = d then
      ⟪occupationWave b n, s.waveDensity (occupationWave b m)⟫_ℂ else 0 else 0

/-- Fixed total particle number makes the one-mode reduced density diagonal.
Its weights are obtained from the physical occupation probabilities. -/
theorem SectorSpectralTrial.reducedModeDensityEntry_eq (s : SectorSpectralTrial b v) (k : Mode)
    (a d : ℕ) : s.reducedModeDensityEntry k a d =
      if a = d then ∑' n : Occupation b.particles, if n.counts k = a then (s.modeProbability n : ℂ) else 0
      else 0 := by
  classical
  unfold SectorSpectralTrial.reducedModeDensityEntry
  by_cases h : a = d
  · subst d
    rw [ite_eq_left rfl]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · rw [tsum_eq_single n]
      · rw [ite_eq_left ⟨rfl, hn⟩, s.waveDensity_occupation_diagonal]
      · intro m hm
        rw [ite_eq_right (fun hEq ↦ hm (occupation_eq_of_exterior_eq hEq.1).symm)]
    · rfl
  · rw [ite_eq_right h]
    have hRow (n : Occupation b.particles) :
        (if n.counts k = a then ∑' m : Occupation b.particles,
          if n.counts.erase k = m.counts.erase k ∧ m.counts k = d then
            ⟪occupationWave b n, s.waveDensity (occupationWave b m)⟫_ℂ else 0 else 0) = 0 := by
      by_cases hn : n.counts k = a
      · rw [ite_eq_left hn]
        refine (tsum_congr (fun m ↦ ite_eq_right (fun hEq ↦ h (by
          have he := occupation_eq_of_exterior_eq hEq.1
          rw [← he] at hEq
          exact hn.symm.trans hEq.2)))).trans tsum_zero
      · exact ite_eq_right hn
    simp only [hRow, tsum_zero]

/-- One-mode Husimi measurement of the canonical reduced number density,
expressed using the diagonal weights from the physical mode basis. -/
def SectorSpectralTrial.modeHusimiMarginal (s : SectorSpectralTrial b v) (k : Mode) : Measure ℂ :=
  Measure.sum (fun n : Occupation b.particles ↦
    ENNReal.ofReal (s.modeProbability n) • numberStateHusimiMeasure (n.counts k))

private theorem modeProbability_ofReal_tsum (s : SectorSpectralTrial b v) :
    (∑' n, ENNReal.ofReal (s.modeProbability n)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg s.modeProbability_nonneg s.modeProbability_hasSum.summable,
    s.modeProbability_hasSum.tsum_eq, ENNReal.ofReal_one]

instance (s : SectorSpectralTrial b v) (k : Mode) : IsProbabilityMeasure (s.modeHusimiMarginal k) where
  measure_univ := by
    rw [SectorSpectralTrial.modeHusimiMarginal, Measure.sum_apply _ MeasurableSet.univ]
    simpa only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using modeProbability_ofReal_tsum s

/-- The actual one-mode canonical outcome has the physical occupation
mean plus one unit of Husimi noise. -/
theorem SectorSpectralTrial.lintegral_modeHusimiMarginal_norm_sq (s : SectorSpectralTrial b v) (k : Mode) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂s.modeHusimiMarginal k) =
      (∑' n : Occupation b.particles, ENNReal.ofReal (s.modeProbability n) * (n.counts k : ℝ≥0∞)) + 1 := by
  simp_rw [SectorSpectralTrial.modeHusimiMarginal, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_numberStateHusimiMeasure_norm_sq, smul_eq_mul, mul_add, mul_one, ENNReal.tsum_add,
    modeProbability_ofReal_tsum]

/-- The marginal second moment is finite in each fixed particle sector. -/
theorem SectorSpectralTrial.lintegral_modeHusimiMarginal_norm_sq_le (s : SectorSpectralTrial b v) (k : Mode) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂s.modeHusimiMarginal k) ≤ (b.particles : ℝ≥0∞) + 1 := by
  rw [s.lintegral_modeHusimiMarginal_norm_sq]
  apply add_le_add_left
  calc
    _ ≤ ∑' n : Occupation b.particles, ENNReal.ofReal (s.modeProbability n) * (b.particles : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro n
      apply mul_le_mul_right
      exact_mod_cast (show n.counts k ≤ b.particles from
        (Nat.le_add_right _ _).trans_eq (occupation_count_add_exterior n k))
    _ = _ := by rw [ENNReal.tsum_mul_right, modeProbability_ofReal_tsum, one_mul]

end
end BoseEinstein
