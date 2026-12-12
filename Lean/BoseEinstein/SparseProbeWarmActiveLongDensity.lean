import BoseEinstein.SparseProbeWarmContactScale

/-! Read the positive warm long-root contribution in the exact active
quarter-field sector over the original half-open probe region. -/

namespace BoseEinstein

open Set MeasureTheory GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private integrable_sparseProbeLabelCount from BoseEinstein.SparseProbeAnchorCongestion

noncomputable section

/-- The real warm long-root bound supplies the exact nonnegative
half-open count budget used by the thermal pressure readout. -/
theorem sparseProbeWarm_lintegral_halfOpenLong_ge_of_realMean (b : Box) {m : ℕ} (hm : 0 < m)
    (S : Finset (Child m)) (q : ℕ) (μ : Measure (CanonicalLoopSample b)) [IsFiniteMeasure μ] (density : ℝ) :
    let D := sparseProbeRegion b.side S (1 / 4)
    density * (volume : Measure (Torus b.side)).real D ≤
      (∫ p, ((canonicalTerminalLongLabels b D q p).card : ℝ) ∂μ) →
    ENNReal.ofReal (density * (S.card : ℝ) * (torusMeshWidth b.side m / 4) ^ 3) ≤
      ∫⁻ p, ((canonicalTerminalLongLabels b D q p).card : ℝ≥0∞) ∂μ := by
  intro D hMean
  have hVol : volume.real D = (S.card : ℝ) * (torusMeshWidth b.side m / 4) ^ 3 := by
    simpa only [D, div_eq_mul_inv, one_mul, mul_comm] using
      volumeReal_sparseProbeRegion b.side hm S (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hInt := integrable_sparseProbeLabelCount (μ := μ) (canonicalTerminalLongLabels b D q)
    (fun i ↦ measurableSet_sparseProbeCanonicalEligible b (measurableSet_sparseProbeRegion _ _ _) q i)
  have h := ENNReal.ofReal_le_ofReal hMean
  rw [hVol, ← mul_assoc, ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ ↦ Nat.cast_nonneg _)] at h
  simpa only [ENNReal.ofReal_natCast] using h

set_option maxHeartbeats 1600000 in
/-- The balanced gain inequality in the maximizing sector yields the
ordinary physical long-root density on the original half-open quarter probes. -/
theorem sparseProbeWarmHardSphere_activeQuarterLong_ge_of_budget {I Q : Type*} [Fintype I] [Fintype Q]
    (full : Box) (a : SideLength) (T : Temperature) (hZ : 0 < interactionPartitionFunction full (.hardSphere a) T)
    (j : Fin (full.particles + 1)) {n : ℕ} (hn : 0 < n) (S : Finset (Child n)) {ε : ℝ} (hε : 0 ≤ ε)
    (μs : ℝ) (k : ℕ) (sites : I → Q ↪ Child n)
    (hSites : Function.Injective (fun p : I × Q ↦ sites p.1 p.2))
    (hCover : ∀ i, i ∈ S ↔ ∃ x y, sites x y = i) {c H δ dry : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hδ : 0 < δ) (hDry : 1 / 2 ≤ dry) (E : ℝ≥0∞) :
    let b := full.withParticles j
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField full.side S ε
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μs j)
    let V := (Fintype.card Q : ℝ) * (torusMeshWidth b.side n / 4) ^ 3
    let D (i : I) := ⋃ y, torusTrimmedMeshCell b.side (sites i y) (3 / 8)
    staticFieldMaxSectorRatio full v T w (-1) μs = staticFieldSectorRatio full v T w (-1) μs j →
    ∀ (roots : I → CanonicalLoopSample b → Finset (Fin b.particles)),
    ENNReal.ofReal (δ / 6 * (Fintype.card I : ℝ) * H ^ 3) ≤ ∑ i, ∫⁻ p, ((roots i p).card : ℝ≥0∞) ∂μ →
    E ≤ ENNReal.ofReal (δ / 24 * (Fintype.card I : ℝ) * H ^ 3) →
    (ENNReal.ofReal (c / H ^ 3) * ENNReal.ofReal (dry * V)) * (∑ i, q * ∫⁻ p, ((roots i p).card : ℝ≥0∞) ∂μ) ≤
      q * (∫⁻ p, ((canonicalTerminalLongLabels b (⋃ i, D i) (halfPieces k) p).card : ℝ≥0∞) ∂μ) +
        ENNReal.ofReal (c / H ^ 3) * (E * ENNReal.ofReal V) →
    let region := sparseProbeRegion b.side S (1 / 4)
    (c * δ / 24) * (volume : Measure (Torus b.side)).real region ≤
      ∫ p, ((canonicalTerminalLongLabels b region (halfPieces k) p).card : ℝ) ∂μ := by
  intro b v w μ q V D hActive roots hSupply hE hGain region
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwC (x : Torus full.side) : |w x| ≤ ε / (torusMeshWidth full.side n) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)).trans_le
      (sparseProbeQuarterField_le full.side S hε x)
  have hq : q = 1 := by
    unfold q
    rw [staticFieldSectorWeight_eq_one_of_active full v T hw hwC _ μs j hZ hActive, ENNReal.ofReal_one]
  have hTarget : (⋃ i, D i) = region := sparseProbeWarm_balancedTarget_eq_quarterRegion b.side sites S hCover
  have hVol : volume.real region = (Fintype.card I : ℝ) * V := by
    rw [← hTarget]
    exact sparseProbeWarm_balancedTarget_totalVolume b.side hn sites hSites
  have hV : 0 ≤ V := by
    dsimp only [V, torusMeshWidth]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg
      (div_nonneg b.side.property.le (Nat.cast_nonneg _)) (by norm_num)) _)
  simp only [hq, hTarget, one_mul] at hGain
  have hBound := sparseProbeWarm_longDensity_ge_of_gain hc hH (Nat.cast_nonneg _) hV hδ.le hDry hSupply hE hGain
  rw [← hVol] at hBound
  have hZj : 0 < interactionPartitionFunction b v T := wholePeriod_partition_pos_withParticles_le full v T hZ
    (Nat.le_of_lt_succ j.isLt)
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZj
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hw) (abs_canonicalStaticFieldOccupation_le b T hwC) _
  have hInt := integrable_sparseProbeLabelCount (μ := μ) (canonicalTerminalLongLabels b region (halfPieces k))
    (fun i ↦ measurableSet_sparseProbeCanonicalEligible b (measurableSet_sparseProbeRegion _ _ _) (halfPieces k) i)
  have hEq := ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
  simp only [ENNReal.ofReal_natCast] at hEq
  rw [← hEq] at hBound
  have hTargetNonneg : 0 ≤ (c * δ / 24) * (volume : Measure (Torus b.side)).real region :=
    mul_nonneg (by positivity) measureReal_nonneg
  have hCountNonneg : 0 ≤ ∫ p, ((canonicalTerminalLongLabels b region (halfPieces k) p).card : ℝ) ∂μ :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  simpa only [ENNReal.toReal_ofReal hTargetNonneg, ENNReal.toReal_ofReal hCountNonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound

end
end BoseEinstein
