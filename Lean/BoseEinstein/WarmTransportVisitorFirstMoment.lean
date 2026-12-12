import BoseEinstein.WarmTransportCanonicalSiteProbability
import BoseEinstein.SingletonPathLocalization

/-! First-moment reduction for the physical warm visitor test. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

/-- Both physical half-path counts have the same canonical first moment.
A single factorial path estimate controls failure of the total cap. -/
theorem canonicalLoopMeasure_warmTransportHalfVisitorFail_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (r : ℝ) (visitors : ℕ) (x : Torus b.side) :
    let E := {ω : ConfigurationPath 1 b.side | pathVisitsBall b.side (200 * r) x 0 ω}
    ENNReal.ofReal ((canonicalLoopMeasure b v T).real
      {p | WarmTransportHalfVisitorFail b T r visitors x p}) ≤
      2 * canonicalHalfFactorialPathMeasure b v T 1 E / ((visitors + 1 : ℕ) : ℝ≥0∞) := by
  intro E
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let F := {p | WarmTransportHalfVisitorFail b T r visitors x p}
  let N (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ := (canonicalHalfTestedLabels b E ω).card
  let g := E.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let N' (p : CanonicalLoopSample b) := N (canonicalLoopHalfPath b T false p) + N (canonicalLoopHalfPath b T true p)
  let cap := ((visitors + 1 : ℕ) : ℝ≥0∞)
  have hE : MeasurableSet E := (pathVisitsBall_isClosed b.side (200 * r) x 0).measurableSet
  have hg : Measurable g := measurable_const.indicator hE
  have hN : Measurable N := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
    (measurable_card_canonicalHalfTestedLabels b hE)
  have hCount (ω : ConfigurationPath b.particles b.side) :
      N ω = ∑ i : Fin b.particles, g (singleSegment ω i) := by
    simp only [N, canonicalHalfTestedLabels, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_zero, Nat.cast_one, g, indicator_apply]
  have hN' : Measurable N' := (hN.comp (measurable_canonicalLoopHalfPath b T false)).add
    (hN.comp (measurable_canonicalLoopHalfPath b T true))
  have hF₀ : F = {p | cap ≤ N' p} := by
    ext p
    change visitors < (canonicalHalfTestedLabels b E (canonicalLoopHalfPath b T false p)).card +
      (canonicalHalfTestedLabels b E (canonicalLoopHalfPath b T true p)).card ↔ _
    change _ ↔ ((visitors + 1 : ℕ) : ℝ≥0∞) ≤
      ((canonicalHalfTestedLabels b E (canonicalLoopHalfPath b T false p)).card : ℝ≥0∞) +
      ((canonicalHalfTestedLabels b E (canonicalLoopHalfPath b T true p)).card : ℝ≥0∞)
    rw [← Nat.cast_add, Nat.cast_le]
    exact Nat.succ_le_iff.symm
  have hF : MeasurableSet F := hF₀ ▸ measurableSet_le measurable_const hN'
  have hDom (p : CanonicalLoopSample b) : F.indicator (fun _ ↦ cap) p ≤ N' p := by
    by_cases hp : p ∈ F
    · rw [indicator_of_mem hp]
      rwa [hF₀] at hp
    · rw [indicator_of_notMem hp]
      exact zero_le
  have hFactor : (∫⁻ ω, N ω ∂canonicalHalfPathMeasure b v T) =
      canonicalHalfFactorialPathMeasure b v T 1 E := by
    have h := lintegral_canonicalHalfFactorialPathMeasure_segmentWeightProduct b v T 1 hg
    simp only [Fin.prod_univ_one] at h
    have hL (ω : ConfigurationPath 1 b.side) : singleSegment ω 0 = ω := by
      ext u j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    simp_rw [hL] at h
    let e : (Fin 1 ↪ Fin b.particles) ≃ Fin b.particles :=
      ⟨fun e ↦ e 0, fun i ↦ ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
       fun e ↦ Function.Embedding.ext fun j ↦ congrArg e (Subsingleton.elim 0 j), fun _ ↦ rfl⟩
    have hR (ω : ConfigurationPath b.particles b.side) :
        (∑ a : Fin 1 ↪ Fin b.particles, g (singleSegment ω (a 0))) = N ω := by
      rw [hCount]
      exact Equiv.sum_comp e (fun i ↦ g (singleSegment ω i))
    simp_rw [hR] at h
    exact h.symm.trans (lintegral_indicator_one hE)
  have hInt : (∫⁻ p, N' p ∂μ) = 2 * canonicalHalfFactorialPathMeasure b v T 1 E := by
    have hI (j : Bool) : (∫⁻ p, N (canonicalLoopHalfPath b T j p) ∂μ) =
        ∫⁻ ω, N ω ∂canonicalHalfPathMeasure b v T :=
      (measurePreserving_canonicalLoopHalfPath b v T j).lintegral_comp hN
    unfold N'
    have hNF : Measurable (fun p ↦ N (canonicalLoopHalfPath b T false p)) :=
      hN.comp (measurable_canonicalLoopHalfPath b T false)
    rw [lintegral_add_left hNF, hI false, hI true,
      hFactor, two_mul]
  have hMean := lintegral_mono (μ := μ) hDom
  rw [lintegral_indicator_const hF cap, hInt] at hMean
  change ENNReal.ofReal (μ F).toReal ≤ _ / cap
  rw [ENNReal.ofReal_toReal (measure_ne_top μ F)]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by dsimp [cap]; positivity))
    (Or.inl (ENNReal.natCast_ne_top _))).mpr (by rwa [mul_comm])

end
end BoseEinstein
