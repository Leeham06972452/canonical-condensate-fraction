import BoseEinstein.SparseProbeWarmExteriorGainReadout
import BoseEinstein.SparseProbeWarmBathChargeSum

/-! The bath loss in the local replant gain is the same bath loss used
in the canonical mean. Truncation at zero preserves the averaged bound. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical
noncomputable section

/-- The chronological exterior extracted from the old canonical sample
defines exactly the canonical bath error. -/
theorem sparseWholePeriodCenteredBathLoss_eq_canonical (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (i : Fin b.particles) (hLong : halfPieces k < rootedCycleLength old.1 i)
    (D : Set (Torus b.side)) (R : ℝ) :
    let s := sparseWholePeriodStitch b T k old.1 i hLong
    let root := sparseWholePeriodActiveRoot b T k old.1 i hLong
    let p := fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) old.1 old.2
    s.sparseWholePeriodCenteredBathLoss root R D (s.sparseRootExterior root p) =
      sparseProbeWarmCanonicalBathError b T k old i D R := by
  simp only [sparseProbeWarmCanonicalBathError, hLong, dite_true]
  rfl

theorem measurable_sparseProbeWarmCanonicalBathError (b : Box) (T : Temperature) (k : ℕ)
    (i : Fin b.particles) (D : Set (Torus b.side)) (R : ℝ) :
    Measurable (fun old ↦ sparseProbeWarmCanonicalBathError b T k old i D R) := by
  apply measurable_from_prod_countable_right
  intro σ
  by_cases hLong : halfPieces k < rootedCycleLength σ i
  · let s := sparseWholePeriodStitch b T k σ i hLong
    let root := sparseWholePeriodActiveRoot b T k σ i hLong
    have hm := (s.measurable_sparseWholePeriodCenteredBathLoss root R D).comp
      ((s.measurable_sparseRootExterior root).comp
        (measurable_fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) σ))
    convert hm using 1
    funext old
    exact (sparseWholePeriodCenteredBathLoss_eq_canonical b T k (σ, old) i hLong D R).symm
  · simpa only [sparseProbeWarmCanonicalBathError, hLong, dite_false] using
      (measurable_const : Measurable (fun _ : LoopPathSample b ↦ (0 : ℝ≥0∞)))

/-- The constant proposal mass is covered by the nonnegative gain and
the actual rejected bath mass, including the extended-valued case. -/
theorem sparseProbeWarm_ofReal_le_clippedGain_add_bath (mass : ℝ) (bath : ℝ≥0∞) :
    ENNReal.ofReal mass ≤ ENNReal.ofReal (max 0 (mass - bath.toReal)) + bath := by
  by_cases hBath : bath = ∞
  · simp [hBath]
  rw [← ENNReal.ofReal_toReal hBath, ← ENNReal.ofReal_add (le_max_left _ _) ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by
    have h := le_max_right 0 (mass - bath.toReal)
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    linarith)

/-- The finite local heat gain multiplies the clipped surviving proposal
mass. Keep the same normalization on the integrated bath error. -/
theorem sparseProbeWarm_averagedGain_add_bath {I Ω P : Type*} [Fintype I] [Fintype P]
    [MeasurableSpace Ω] (μ : Measure Ω) (q c : ℝ≥0∞) (hc : c ≠ ∞)
    (mass : ℝ) (roots : I → Ω → Finset P) (hRoots : ∀ i r, MeasurableSet {p | r ∈ roots i p})
    (bath : I → P → Ω → ℝ≥0∞) (hBath : ∀ i r, Measurable (bath i r)) :
    (c * ENNReal.ofReal mass) * (∑ i, q * ∫⁻ p, ((roots i p).card : ℝ≥0∞) ∂μ) ≤
      (∑ i, q * ∫⁻ p, ∑ r ∈ roots i p, c * ENNReal.ofReal (max 0 (mass - (bath i r p).toReal)) ∂μ) +
      c * (∑ i, q * ∫⁻ p, ∑ r ∈ roots i p, bath i r p ∂μ) := by
  let A (i : I) (p : Ω) : ℝ≥0∞ := ∑ r ∈ roots i p, c * ENNReal.ofReal (max 0 (mass - (bath i r p).toReal))
  let B (i : I) (p : Ω) : ℝ≥0∞ := ∑ r ∈ roots i p, bath i r p
  have hA (i : I) : Measurable (A i) :=
    measurable_sparseProbeFilteredRootSum (roots i) (hRoots i) _ fun r ↦
      measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_const.max
        (measurable_const.sub (ENNReal.measurable_toReal.comp (hBath i r)))))
  have hI (i : I) (p : Ω) : (c * ENNReal.ofReal mass) * ((roots i p).card : ℝ≥0∞) ≤ A i p + c * B i p := by
    classical
    change _ ≤ (∑ r ∈ roots i p, _) + c * (∑ r ∈ roots i p, _)
    have hSum : (∑ _r ∈ roots i p, c * ENNReal.ofReal mass) =
        (c * ENNReal.ofReal mass) * ((roots i p).card : ℝ≥0∞) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← hSum]
    apply Finset.sum_le_sum
    intro r _
    rw [← mul_add]
    gcongr
    exact sparseProbeWarm_ofReal_le_clippedGain_add_bath mass (bath i r p)
  calc
    _ = ∑ i, q * ∫⁻ p, (c * ENNReal.ofReal mass) * ((roots i p).card : ℝ≥0∞) ∂μ := by
      simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ac_rfl
    _ ≤ ∑ i, q * ∫⁻ p, A i p + c * B i p ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      gcongr
      exact hI i _
    _ = _ := by
      simp_rw [lintegral_add_left (hA _), lintegral_const_mul' _ _ hc, mul_add, Finset.sum_add_distrib]
      apply congrArg₂ (· + ·) rfl
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ac_rfl

end
end BoseEinstein
