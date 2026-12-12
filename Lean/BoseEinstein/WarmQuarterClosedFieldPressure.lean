import BoseEinstein.WarmQuarterThermalRestoration
import BoseEinstein.SparseFieldHardSphereQuarterBathCap

/-! Negative pressure on the closed quarter probes from half-open replant counts. -/

namespace BoseEinstein

open Classical MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

set_option maxHeartbeats 1700000 in
/-- The retained long quota can be read on the disjoint half-open quarter
cells, under the same physical field used by the replant construction.
The resulting pressure is on the full closed quarter probe. -/
theorem warmQuarter_canonicalStaticFieldPressure_le_of_physicalQuarterInsertions
    (b : Box) (v : Interaction) (T : Temperature) {m : ℕ} (hmMesh : 0 < m) (S : Finset (Child m))
    {ε mass μ δ thermal margin long : ℝ}
    (hε : 0 ≤ ε) (hm : 0 < mass) (hμ : 0 ≤ μ)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1)) (P Q : ℕ) (hPQ : P ≤ Q)
    (hSupport : ∀ k ≤ b.particles, canonicalFreeEnergy b v T - μ * k ≤
      canonicalFreeEnergy (b.withParticles (b.particles - k)) v T)
    (hMass : mass * P ≤ δ)
    (hMargin : thermal + margin ≤ long + (1 - δ) ^ 2 * (1 - 3 * δ) * warmQuarterThermalReturnDensity b T P) :
    let r := torusMeshWidth b.side m
    let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
    let s := ε / r ^ 2
    let w := sparseProbeQuarterField b.side S ε
    let B := b.withParticles j
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    s * ((P : ℝ) * T.val⁻¹) ≤ δ →
    (∀ n < P, Real.exp
      (warmQuarterThermalNormalization b v T D s mass n -
        (δ ^ 2 / 4) * warmQuarterThermalPoissonMean b T mass n) ≤ δ) →
    (∀ n < P, warmQuarterCycleProposalLaw B v T D s n (warmQuarterCycleInsertionLoss B v T D n) ≤
      ENNReal.ofReal (((S.card : ℝ) * (r / 4) ^ 3 / b.volume) * δ)) →
    ENNReal.ofReal (long * (S.card : ℝ) * (r / 4) ^ 3) ≤
      (∫⁻ p, ((canonicalTerminalLongLabels B (sparseProbeRegion b.side S (1 / 4)) Q p).card : ℝ≥0∞)
        ∂canonicalStaticFieldTiltedLaw B v T w (-1)) →
    canonicalStaticFieldPressure b v T (D.indicator 1) (-s) ≤
      -s * ((thermal + margin) * ((S.card : ℝ) * (r / 4) ^ 3)) := by
  intro r D s w B hActive hField hPoisson hContact hLong
  let f : Torus b.side → ℝ := D.indicator 1
  let A := sparseProbeRegion b.side S (1 / 4)
  let law := canonicalStaticFieldTiltedLaw B v T f (-s)
  have hD : MeasurableSet D := measurableSet_coldProbeHalfRegion _ _ _ _
  have hVol : (volume : Measure (Torus b.side)).real D = (S.card : ℝ) * (r / 4) ^ 3 :=
    volume_real_coldProbeQuarterCells b.side hmMesh S
  have hf : Measurable f := measurable_const.indicator hD
  have hF (x : Torus b.side) : |f x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [f, hx]
  have hw : w = fun x ↦ s * f x := sparseProbeQuarterField_eq_mul_indicator b.side S ε
  have hRatio (i : ℕ) : staticFieldSectorRatio b v T w (-1) μ i = staticFieldSectorRatio b v T f (-s) μ i := by
    unfold staticFieldSectorRatio
    rw [hw, show (fun x ↦ s * f x) = (fun x ↦ -(-s) * f x) by simp, canonicalStaticFieldLoopMeasure_scale]
  have hMax : staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldMaxSectorRatio b v T f (-s) μ := by
    simp only [staticFieldMaxSectorRatio, hRatio]
  have hZB := wholePeriod_partition_pos_withParticles_le b v T hZ (Nat.le_of_lt_succ j.isLt)
  have hLaw : canonicalStaticFieldTiltedLaw B v T w (-1) = law := by
    rw [hw]
    exact canonicalStaticFieldTiltedLaw_repulsive_scale B v T hZB hf hF s
  let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hZB
  let _ : IsProbabilityMeasure law := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation B T hf) (abs_canonicalStaticFieldOccupation_le B T hF) _
  have hAD : A ⊆ D := sparseProbeQuarterRegion_subset_coldProbeHalfRegion b.side hmMesh S
  let C (p : CanonicalLoopSample B) := ((canonicalTerminalLongLabels B D Q p).card : ℝ)
  have hMono (p : CanonicalLoopSample B) :
      ((canonicalTerminalLongLabels B A Q p).card : ℝ≥0∞) ≤ ENNReal.ofReal (C p) := by
    rw [show C p = ((canonicalTerminalLongLabels B D Q p).card : ℝ) from rfl, ENNReal.ofReal_natCast]
    exact_mod_cast Finset.card_le_card (show canonicalTerminalLongLabels B A Q p ⊆
      canonicalTerminalLongLabels B D Q p from by
        intro i hi
        simp only [canonicalTerminalLongLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hAD hi.1, hi.2⟩)
  rw [hLaw] at hLong
  have hLong' := hLong.trans (lintegral_mono hMono)
  have hInt : Integrable C law := by
    simp only [C, canonicalTerminalLongLabels_card_eq]
    exact canonicalTerminalCount_integrable B D hD _ law
  have hC (p : CanonicalLoopSample B) : 0 ≤ C p := Nat.cast_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall hC),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hC), mul_assoc, ← hVol] at hLong'
  rw [← hVol]
  refine warmQuarter_canonicalStaticFieldPressure_le_of_insertions b v T hD
    (div_nonneg hε (sq_nonneg r)) hm hμ hδ hδmax hZ j P Q hPQ
    (hMax.symm.trans (hActive.trans (hRatio j))) hSupport hField hMass hPoisson ?_ hLong' hMargin
  simpa only [hVol] using hContact

end
end BoseEinstein
