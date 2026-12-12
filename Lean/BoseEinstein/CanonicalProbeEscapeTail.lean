import BoseEinstein.CanonicalGoodSiteEligibleSupply
import BoseEinstein.CanonicalMarkedVisitorCap
import BoseEinstein.SingletonLocalDiameter

/-! Factorial bounds for local long moves between the occupation probe and the terminal cut. -/

namespace BoseEinstein

open Classical MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

noncomputable section

/-- The one-path escape test whose factorial count is controlled in a canonical half. -/
def canonicalProbeEscapeEvent (L : SideLength) (D A : Set (Torus L)) : Set (ConfigurationPath 1 L) :=
  {ω | 0 < branchProbeOccupation (⟨1, L⟩ : Box) D ω 0 ∧ ω 1 0 ∉ A}

theorem measurableSet_canonicalProbeEscapeEvent (L : SideLength) {D A : Set (Torus L)}
    (hD : MeasurableSet D) (hA : MeasurableSet A) : MeasurableSet (canonicalProbeEscapeEvent L D A) :=
  (measurableSet_lt measurable_const (measurable_branchProbeOccupation (⟨1, L⟩ : Box) hD 0)).inter
    (((measurable_pi_apply (0 : Fin 1)).comp (continuous_eval_const (1 : Time)).measurable) hA).compl

theorem canonicalProbeEscapingLabels_eq_testedLabels (b : Box) (D A : Set (Torus b.side))
    (ω : ConfigurationPath b.particles b.side) :
    canonicalProbeEscapingLabels b D A ω = canonicalHalfTestedLabels b (canonicalProbeEscapeEvent b.side D A) ω := by
  ext i
  simp only [canonicalProbeEscapingLabels, canonicalHalfTestedLabels, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rfl

/-- The escape tail under the unmarked canonical law is the unmarked
version of the one-half canonical factorial bound. -/
theorem canonicalLoop_measure_probeEscapes_ge_le (b : Box) (v : Interaction) (T : Temperature)
    {D A : Set (Torus b.side)} (hD : MeasurableSet D) (hA : MeasurableSet A) (i : Bool)
    (k : ℕ) (C : ℝ≥0∞)
    (hDom : canonicalHalfFactorialPathMeasure b v T k ≤ C ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) :
    canonicalLoopMeasure b v T {p | k ≤ (canonicalProbeEscapingLabels b D A (canonicalLoopHalfPath b T i p)).card} ≤
      (C * freePathLaw 1 b.side (T.val⁻¹ / 2) (canonicalProbeEscapeEvent b.side D A)) ^ k / (k.factorial : ℝ≥0∞) := by
  let E := canonicalProbeEscapeEvent b.side D A
  let B : Set (ConfigurationPath b.particles b.side) := {ω | k ≤ (canonicalHalfTestedLabels b E ω).card}
  let α : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let μ := canonicalLoopMeasure b v T
  have hE : MeasurableSet E := measurableSet_canonicalProbeEscapeEvent b.side hD hA
  have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_card_canonicalHalfTestedLabels b hE)
  have hp := measurePreserving_canonicalLoopHalfPath b v T i
  simp_rw [canonicalProbeEscapingLabels_eq_testedLabels]
  change μ (canonicalLoopHalfPath b T i ⁻¹' B) ≤ _
  rw [hp.measure_preimage hB.nullMeasurableSet]
  rw [← map_canonicalMarkedLoopMeasure_firstHalf b v T α,
    Measure.map_apply (measurable_canonicalMarkedFirstHalf b T) hB]
  exact canonicalMarkedLoop_testedLabelsTail_le b v T α hE k C hDom

private theorem intervalTime_zero_one_probe (u : Time) : intervalTime (0 : Time) 1 u = u := by
  apply Subtype.ext
  simp [intervalTime]

/-- For a probe contained in a union of balls, an escaping path visits one
of those balls and exceeds the one-half diameter cutoff. -/
theorem canonicalProbeEscapeEvent_subset_localDiameter {I : Type*} (L : SideLength)
    {D A : Set (Torus L)} (S : Finset I) (z : I → Torus L) (r R : ℝ)
    (hProbe : ∀ x ∈ D, ∃ i ∈ S, torusDistance L (z i) x ≤ r)
    (hClearance : ∀ x ∈ D, ∀ y ∉ A, R < torusDistance L x y) :
    canonicalProbeEscapeEvent L D A ⊆ ⋃ i ∈ S,
      {ω | pathVisitsBall L r (z i) 0 ω} ∩ {ω | R < intervalDiameter 0 1 ω} := by
  intro ω hω
  have hEscape : (0 : Fin 1) ∈ canonicalProbeEscapingLabels (⟨1, L⟩ : Box) D A ω := by
    simp only [canonicalProbeEscapingLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hω
  obtain ⟨u, hu, hMove⟩ := canonicalProbeEscapingLabel_has_longMove (⟨1, L⟩ : Box) hClearance ω hEscape
  obtain ⟨i, hi, hNear⟩ := hProbe _ hu
  apply Set.mem_iUnion₂.mpr
  refine ⟨i, hi, ⟨⟨u, ?_⟩, ?_⟩⟩
  · change torusDistance L (ω u 0) (z i) ≤ r
    rwa [torusDistance_comm]
  have hDist := intervalDistance_le 0 1 u 1 ω
  rw [intervalTime_zero_one_probe, intervalTime_one] at hDist
  exact hMove.trans_le hDist

/-- A uniform one-path local diameter bound scales linearly in the number
of tested balls, without requiring their neighborhoods to be disjoint. -/
theorem freePathLaw_probeEscapeEvent_le_of_localDiameter {I : Type*} (L : SideLength) (t : ℝ)
    {D A : Set (Torus L)} (S : Finset I) (z : I → Torus L) (r R : ℝ)
    (hProbe : ∀ x ∈ D, ∃ i ∈ S, torusDistance L (z i) x ≤ r)
    (hClearance : ∀ x ∈ D, ∀ y ∉ A, R < torusDistance L x y)
    (M : ℝ≥0∞) (hLocal : ∀ i ∈ S, freePathLaw 1 L t
      ({ω | pathVisitsBall L r (z i) 0 ω} ∩ {ω | R < intervalDiameter 0 1 ω}) ≤ M) :
    freePathLaw 1 L t (canonicalProbeEscapeEvent L D A) ≤ (S.card : ℝ≥0∞) * M := by
  refine (measure_mono (canonicalProbeEscapeEvent_subset_localDiameter L S z r R hProbe hClearance)).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hLocal

/-- A quantitative, box-uniform escape tail for either physical half of
the dilute hard-sphere canonical law. Every test region contributes at
most its cubic size times a Gaussian buffer penalty to the factorial parameter. -/
theorem exists_uniform_canonicalProbeEscapeTail {I : Type*} (a : {a : ℝ // 0 < a})
    (T : Temperature) {density : ℝ} (hDensity : 0 < density)
    (hDilute : 8 * density * (20 * a.val) ^ 3 ≤ 1) :
    ∃ (C M : ℝ≥0∞) (c : ℝ), C ≠ ∞ ∧ M ≠ ∞ ∧ 0 < c ∧
      ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ density * b.volume →
      ∀ {D A : Set (Torus b.side)}, MeasurableSet D → MeasurableSet A →
      ∀ (S : Finset I) (z : I → Torus b.side) {r R : ℝ}, 0 ≤ r → 0 ≤ R →
      (∀ x ∈ D, ∃ i ∈ S, torusDistance b.side (z i) x ≤ r) →
      (∀ x ∈ D, ∀ y ∉ A, R < torusDistance b.side x y) → ∀ (i : Bool) (k : ℕ),
        canonicalLoopMeasure b (.hardSphere a) T
          {p | k ≤ (canonicalProbeEscapingLabels b D A (canonicalLoopHalfPath b T i p)).card} ≤
          (C * ((S.card : ℝ≥0∞) * (ENNReal.ofReal ((1 + r) ^ 3) *
            (3 * M * ENNReal.ofReal (Real.exp (-c * ((R / Real.sqrt (T.val⁻¹ / 2)) / 36) ^ 2))) ^
              (1 / 2 : ℝ)))) ^ k / (k.factorial : ℝ≥0∞) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  obtain ⟨K, M, c, hK, hM, hc, hLocal⟩ := exists_freeSingletonPathLaw_localMeshOscillation_le ht
  obtain ⟨F, _, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hDensity hDilute
  refine ⟨ENNReal.ofReal F * K, M, c, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK, hM, hc, ?_⟩
  intro b hSide hL hN D A hD hA S z r R hr hR hProbe hClearance i k
  let L := b.side
  let V := ENNReal.ofReal ((1 + r) ^ 3) *
    (3 * M * ENNReal.ofReal (Real.exp (-c * ((R / Real.sqrt t) / 36) ^ 2))) ^ (1 / 2 : ℝ)
  have hEach (j : I) (_hj : j ∈ S) : freePathLaw 1 L t
      ({ω | pathVisitsBall L r (z j) 0 ω} ∩ {ω | R < intervalDiameter 0 1 ω}) ≤ K * V := by
    have hScale : t / (1 : ℕ) ≤ (Real.sqrt t) ^ 2 := by rw [Nat.cast_one, div_one, Real.sq_sqrt ht.le]
    have h := hLocal L (z j) hr hR (Real.sqrt_pos.2 ht) 1 Nat.one_pos hScale
    rw [singletonMeshOscillation_one] at h
    simpa only [V, Nat.cast_one, one_mul, mul_assoc] using h
  have hFree := freePathLaw_probeEscapeEvent_le_of_localDiameter L t S z r R hProbe hClearance (K * V) hEach
  have hLe := canonicalLoop_measure_probeEscapes_ge_le b (.hardSphere a) T hD hA i k
    (ENNReal.ofReal F) (hDom b hSide hL hN k)
  refine hLe.trans (ENNReal.div_le_div_right (pow_le_pow_left' (mul_le_mul' le_rfl hFree) k) _ |>.trans_eq ?_)
  congr 2
  change ENNReal.ofReal F * ((S.card : ℝ≥0∞) * (K * V)) =
    (ENNReal.ofReal F * K) * ((S.card : ℝ≥0∞) * V)
  ac_rfl

end
end BoseEinstein
