import BoseEinstein.CanonicalMarkedEndpointSeparation
import BoseEinstein.MarkedSegmentCanonicalDomination
import BoseEinstein.SingletonPathLocalization

/-! # Visitor caps for the marked canonical half-period -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

/-- The distinct labels whose first-half paths satisfy a one-path test. -/
def canonicalHalfTestedLabels (b : Box) (E : Set (ConfigurationPath 1 b.side))
    (ω : ConfigurationPath b.particles b.side) : Finset (Fin b.particles) :=
  Finset.univ.filter (fun i ↦ MarkedSegment.singleSegment ω i ∈ E)

theorem measurable_card_canonicalHalfTestedLabels (b : Box) {E : Set (ConfigurationPath 1 b.side)}
    (hE : MeasurableSet E) : Measurable (fun ω ↦ (canonicalHalfTestedLabels b E ω).card) := by
  simp only [canonicalHalfTestedLabels, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.ite
    (hE.preimage (continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable) measurable_const

/-- Counting distinct labels allows the unordered coefficient to retain
the factorial denominator in the probability bound. -/
theorem canonicalMarkedLoop_testedLabelsTail_le (b : Box) (v : Interaction) (T : Temperature)
    (α : Icc (0 : ℝ) 1) {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E) (k : ℕ) (C : ℝ≥0∞)
    (hDom : canonicalHalfFactorialPathMeasure b v T k ≤ C ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) :
    canonicalMarkedLoopMeasure b v T α {p | k ≤ (canonicalHalfTestedLabels b E (canonicalMarkedFirstHalf b T p)).card} ≤
      (C * freePathLaw 1 b.side (T.val⁻¹ / 2) E) ^ k / (k.factorial : ℝ≥0∞) := by
  let A : Set (ConfigurationPath b.particles b.side) := {ω | k ≤ (canonicalHalfTestedLabels b E ω).card}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_card_canonicalHalfTestedLabels b hE)
  change canonicalMarkedLoopMeasure b v T α ((canonicalMarkedFirstHalf b T) ⁻¹' A) ≤ _
  rw [← Measure.map_apply (measurable_canonicalMarkedFirstHalf b T) hA, map_canonicalMarkedLoopMeasure_firstHalf]
  let w : ConfigurationPath 1 b.side → ℝ≥0∞ := E.indicator 1
  have hw : Measurable w := measurable_const.indicator hE
  have hBound (ω : ConfigurationPath b.particles b.side) : A.indicator 1 ω ≤
      ∑ s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k, ∏ i ∈ s, w (MarkedSegment.singleSegment ω i) := by
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h, Pi.one_apply]
      obtain ⟨s, hs, hk⟩ := Finset.exists_subset_card_eq (show k ≤ (canonicalHalfTestedLabels b E ω).card from h)
      have hsP : s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hk⟩
      have hW : (∏ i ∈ s, w (MarkedSegment.singleSegment ω i)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        exact indicator_of_mem ((Finset.mem_filter.mp (hs hi)).2) 1
      rw [← hW]
      exact Finset.single_le_sum (f := fun t ↦ ∏ i ∈ t, w (MarkedSegment.singleSegment ω i))
        (fun _ _ ↦ zero_le) hsP
    · rw [indicator_of_notMem h]
      exact zero_le
  have h := (lintegral_mono hBound :
    (∫⁻ ω, A.indicator 1 ω ∂canonicalHalfPathMeasure b v T) ≤ _).trans
      (MarkedSegment.lintegral_unorderedCanonicalHalfSegmentWeight_le b v T k hw hDom)
  rw [lintegral_indicator_one hA] at h
  simpa only [w, lintegral_indicator_one hE] using h

/-- At fixed positive temperature, the first-half visitor count in a
physical ball has a uniform factorial tail under the marked canonical law.
Its parameter grows at most cubically with the ball radius. -/
theorem exists_uniform_canonicalMarkedHardSphere_visitorCap_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ (α : Icc (0 : ℝ) 1) (z : Torus b.side) {R : ℝ},
      0 ≤ R → ∀ (k : ℕ), canonicalMarkedLoopMeasure b (.hardSphere a) T α
        {p | k ≤ (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side R z 0 ω}
          (canonicalMarkedFirstHalf b T p)).card} ≤
        (K * ENNReal.ofReal ((1 + R) ^ 3)) ^ k / (k.factorial : ℝ≥0∞) := by
  obtain ⟨C, _, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  obtain ⟨M, hM, hLocal⟩ := exists_freeSingletonPathLaw_localEvent_le_rpow (T.val⁻¹ / 2)
  refine ⟨ENNReal.ofReal C * M, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM, ?_⟩
  intro b hSide hL hN α z R hR k
  let E : Set (ConfigurationPath 1 b.side) := {ω | pathVisitsBall b.side R z 0 ω}
  have hE : MeasurableSet E := (pathVisitsBall_isClosed b.side R z 0).measurableSet
  have hFree : freePathLaw 1 b.side (T.val⁻¹ / 2) E ≤ M * ENNReal.ofReal ((1 + R) ^ 3) := by
    have h := hLocal b.side z hR hE (S := Set.univ) MeasurableSet.univ (fun w X hVisit ↦ by
      obtain ⟨u, hu⟩ := hVisit
      refine ⟨mem_univ _, u, ?_⟩
      change OAI.HardSphere.torusDistance b.side z (freeTrajectory 1 b.side (T.val⁻¹ / 2) w X u 0) ≤ R
      rwa [OAI.HardSphere.torusDistance_comm])
    simpa only [measure_univ, ENNReal.one_rpow, mul_one] using h
  refine (canonicalMarkedLoop_testedLabelsTail_le b (.hardSphere a) T α hE k _ (hDom b hSide hL hN k)).trans ?_
  rw [mul_assoc]
  exact ENNReal.div_le_div (pow_le_pow_left' (mul_le_mul' le_rfl hFree) k) le_rfl

end
end BoseEinstein
