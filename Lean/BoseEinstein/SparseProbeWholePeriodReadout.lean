import BoseEinstein.SparseProbeWholePeriodDirect
import BoseEinstein.SparseProbeOccupation
import BoseEinstein.SparseProbeRetainedDensity

/-! A separated family of warm reinsertion gains contributes to the physical long-root population. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The chronological indicator for a physical target root on a retained cycle. -/
def sparseWholePeriodTerminalIndicator (b : Box) (k : ℕ) (D : Set (Torus b.side))
    (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (p : LabelledEndpoints b × WholePeriodPathArray b) : ℝ≥0∞ :=
  if halfPieces k < rootedCycleLength σ i then D.indicator (fun _ ↦ 1) (p.1.2 i) else 0

theorem measurable_sparseWholePeriodTerminalIndicator (b : Box) (k : ℕ) {D : Set (Torus b.side)}
    (hD : MeasurableSet D) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (sparseWholePeriodTerminalIndicator b k D i σ) := by
  unfold sparseWholePeriodTerminalIndicator
  split
  · exact (measurable_const.indicator hD).comp ((measurable_pi_apply i).comp measurable_fst.snd)
  · exact measurable_const

private theorem sparseWholePeriodTerminalIndicator_of_long (b : Box) (T : Temperature) (k : ℕ)
    (D : Set (Torus b.side)) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (hσ : halfPieces k < rootedCycleLength σ i) :
    let s := sparseWholePeriodStitch b T k σ i hσ
    let root := sparseWholePeriodActiveRoot b T k σ i hσ
    sparseWholePeriodTerminalIndicator b k D i σ = s.sparseWholePeriodRootIn root D := by
  funext p
  rw [sparseWholePeriodTerminalIndicator, ite_eq_left hσ]
  rfl

private theorem sparseWholePeriodTerminalIndicator_sum (b : Box) (T : Temperature) (k : ℕ)
    (D : Set (Torus b.side)) (p : CanonicalLoopSample b) :
    let d := sparseWholePeriodHalfTime T
    (∑ i : Fin b.particles, sparseWholePeriodTerminalIndicator b k D i p.1
      (fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2)) =
      ((canonicalTerminalLongLabels b D (halfPieces k) p).card : ℝ≥0∞) := by
  classical
  intro d
  rw [canonicalTerminalLongLabels, ← Finset.sum_boole (R := ℝ≥0∞)]
  apply Finset.sum_congr rfl
  intro i _
  change (if halfPieces k < rootedCycleLength p.1 i then D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1.2 i) else 0) =
    if p.2.1.2 i ∈ D ∧ halfPieces k < rootedCycleLength p.1 i then 1 else 0
  by_cases hi : p.2.1.2 i ∈ D <;> by_cases hk : halfPieces k < rootedCycleLength p.1 i <;> simp [hi, hk]

set_option maxHeartbeats 1500000 in
/-- Sum the actual tilted warm replant comparisons over labels. The
observable on the right is the true phase-zero retained-cycle population. -/
theorem lintegral_sparseWholePeriodTiltedLaw_rootGains_le (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (k : ℕ) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    (old : Fin b.particles → Equiv.Perm (Fin b.particles) → LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (hOld : ∀ i σ, Measurable (old i σ))
    (hShort : ∀ i σ, rootedCycleLength σ i ≤ halfPieces k → ∀ p, old i σ p = 0)
    (hLocal : ∀ i σ (hσ : halfPieces k < rootedCycleLength σ i),
      let s := sparseWholePeriodStitch b T k σ i hσ
      let root := sparseWholePeriodActiveRoot b T k σ i hσ
      ∀ z ξ, s.sparseWholePeriodRootMass root v (sparseWholePeriodTiltedTest b T w (old i σ)) z ξ ≤
        s.sparseWholePeriodRootMass root v (sparseWholePeriodTiltedTest b T w (s.sparseWholePeriodRootIn root D)) z ξ) :
    let d := sparseWholePeriodHalfTime T
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    (∑ i : Fin b.particles, ∫⁻ p, old i p.1 (fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2) ∂μ) ≤
      ∫⁻ p, ((canonicalTerminalLongLabels b D (halfPieces k) p).card : ℝ≥0∞) ∂μ := by
  intro d μ
  let f (i : Fin b.particles) (p : CanonicalLoopSample b) :=
    sparseWholePeriodTerminalIndicator b k D i p.1 (fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2)
  have hf (i : Fin b.particles) : Measurable (f i) := measurable_from_prod_countable_right fun σ ↦
    (measurable_sparseWholePeriodTerminalIndicator b k hD i σ).comp
      (measurable_fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ)
  calc
    _ ≤ ∑ i : Fin b.particles, ∫⁻ p, f i p ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      apply lintegral_sparseWholePeriodFieldTiltedLaw_root_compare b v T hZ hw hC k i (hOld i)
        (measurable_sparseWholePeriodTerminalIndicator b k hD i) (hShort i)
      intro σ hσ s root z ξ
      rw [sparseWholePeriodTerminalIndicator_of_long b T k D i σ hσ]
      exact hLocal i σ hσ z ξ
    _ = ∫⁻ p, ∑ i : Fin b.particles, f i p ∂μ := (lintegral_finsetSum _ (fun i _ ↦ hf i)).symm
    _ = _ := lintegral_congr (sparseWholePeriodTerminalIndicator_sum b T k D)

/-- Disjoint physical probes count each long root at most once. -/
theorem canonicalTerminalLongLabels_card_sparseProbeRegion_eq_sum (b : Box) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1) (Q : ℕ)
    (p : CanonicalLoopSample b) :
    ((canonicalTerminalLongLabels b (sparseProbeRegion b.side S relativeSide) Q p).card : ℝ≥0∞) =
      ∑ i ∈ S, ((canonicalTerminalLongLabels b (sparseProbeCell b.side i relativeSide) Q p).card : ℝ≥0∞) := by
  classical
  simp only [canonicalTerminalLongLabels, ← Finset.sum_boole (R := ℝ≥0∞)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hq : Q < rootedCycleLength p.1 j
  · simp only [hq, and_true]
    exact indicator_sparseProbeRegion_eq_sum b.side hm S hSide (fun _ ↦ (1 : ℝ≥0∞))
      (canonicalPhaseZeroPosition b j p)
  · simp [hq]

set_option maxHeartbeats 1300000 in
/-- The physical target for all local warm comparisons is the original
retained-root count on the union of the disjoint probe regions. -/
theorem lintegral_sparseWholePeriodTiltedLaw_sparseGains_le (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (k : ℕ)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1)
    (old : (Fin 3 → Fin m) → Fin b.particles → Equiv.Perm (Fin b.particles) →
      LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (hOld : ∀ q ∈ S, ∀ i σ, Measurable (old q i σ))
    (hShort : ∀ q ∈ S, ∀ i σ, rootedCycleLength σ i ≤ halfPieces k → ∀ p, old q i σ p = 0)
    (hLocal : ∀ q ∈ S, ∀ i σ (hσ : halfPieces k < rootedCycleLength σ i),
      let s := sparseWholePeriodStitch b T k σ i hσ
      let root := sparseWholePeriodActiveRoot b T k σ i hσ
      ∀ z ξ, s.sparseWholePeriodRootMass root v (sparseWholePeriodTiltedTest b T w (old q i σ)) z ξ ≤
        s.sparseWholePeriodRootMass root v
          (sparseWholePeriodTiltedTest b T w (s.sparseWholePeriodRootIn root (sparseProbeCell b.side q relativeSide))) z ξ) :
    let d := sparseWholePeriodHalfTime T
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    (∑ q ∈ S, ∑ i : Fin b.particles, ∫⁻ p,
      old q i p.1 (fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2) ∂μ) ≤
      ∫⁻ p, ((canonicalTerminalLongLabels b (sparseProbeRegion b.side S relativeSide)
        (halfPieces k) p).card : ℝ≥0∞) ∂μ := by
  intro d μ
  let f (q : Fin 3 → Fin m) (p : CanonicalLoopSample b) :=
    ((canonicalTerminalLongLabels b (sparseProbeCell b.side q relativeSide) (halfPieces k) p).card : ℝ≥0∞)
  have hf (q : Fin 3 → Fin m) : Measurable (f q) := by
    rw [show f q = fun p ↦ ∑ i : Fin b.particles,
      sparseWholePeriodTerminalIndicator b k (sparseProbeCell b.side q relativeSide) i p.1
        (fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2) from
      funext fun p ↦ (sparseWholePeriodTerminalIndicator_sum b T k _ p).symm]
    apply Finset.measurable_sum
    intro i _
    apply measurable_from_prod_countable_right
    intro σ
    exact (measurable_sparseWholePeriodTerminalIndicator b k (measurableSet_sparseProbeCell b.side q relativeSide)
      i σ).comp (measurable_fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ)
  calc
    _ ≤ ∑ q ∈ S, ∫⁻ p, f q p ∂μ := Finset.sum_le_sum fun q hq ↦
      lintegral_sparseWholePeriodTiltedLaw_rootGains_le b v T hZ hw hC k
        (measurableSet_sparseProbeCell b.side q relativeSide) (old q) (hOld q hq) (hShort q hq) (hLocal q hq)
    _ = ∫⁻ p, ∑ q ∈ S, f q p ∂μ := (lintegral_finsetSum _ (fun q _ ↦ hf q)).symm
    _ = _ := lintegral_congr fun p ↦ (canonicalTerminalLongLabels_card_sparseProbeRegion_eq_sum b hm S
      hSide (halfPieces k) p).symm

end
end BoseEinstein
