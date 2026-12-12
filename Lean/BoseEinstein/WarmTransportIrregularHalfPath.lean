import BoseEinstein.WarmTransportCanonicalSiteProbability
import BoseEinstein.CanonicalMarkedColdPrefix
import BoseEinstein.CanonicalMarkedIrregularityLimit

/-! The closed warm irregular visitor event and its free-path comparison. -/

namespace BoseEinstein

open MeasureTheory Filter Set MarkedSegment
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped Classical ENNReal Topology

noncomputable section

/-- A half path visits the test ball and fails the exact projected modulus. -/
def warmTransportIrregularVisitorEvent (L : SideLength) (t R reg : ℝ) (x : Torus L) :
    Set (ConfigurationPath 1 L) :=
  {ω | pathVisitsBall L R x 0 ω} ∩ goodSiteExactProjectedIrregular L t reg

theorem measurableSet_warmTransportIrregularVisitorEvent (L : SideLength) (t R reg : ℝ) (x : Torus L) :
    MeasurableSet (warmTransportIrregularVisitorEvent L t R reg x) :=
  (pathVisitsBall_isClosed L R x (0 : Fin 1)).measurableSet.inter
    (measurableSet_goodSiteExactProjectedIrregular L t reg)

private theorem intervalDiameter_configurationPrefix (L : SideLength) (u a b : Time)
    (ω : ConfigurationPath 1 L) :
    intervalDiameter a b (configurationPrefix 1 L u ω) =
      intervalDiameter (prefixTime u a) (prefixTime u b) ω := by
  have hTime (s : Time) :
      prefixTime u (intervalTime a b s) = intervalTime (prefixTime u a) (prefixTime u b) s := by
    apply Subtype.ext
    change (u : ℝ) * ((1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ)) =
      (1 - (s : ℝ)) * ((u : ℝ) * (a : ℝ)) + (s : ℝ) * ((u : ℝ) * (b : ℝ))
    ring
  unfold intervalDiameter
  congr 1
  apply ContinuousMap.ext
  intro p
  change torusDistance L (ω (prefixTime u (intervalTime a b p.1)) 0)
      (ω (prefixTime u (intervalTime a b p.2)) 0) = _
  rw [hTime, hTime]
  rfl

/-- Restricting to a prefix can only remove irregular visiting events
when both paths use their physical time clocks. -/
theorem freePathLaw_warmTransportIrregularVisitorEvent_mono_duration
    (L : SideLength) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (R reg : ℝ) (x : Torus L) :
    freePathLaw 1 L s (warmTransportIrregularVisitorEvent L s R reg x) ≤
      freePathLaw 1 L t (warmTransportIrregularVisitorEvent L t R reg x) := by
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  let u := splitTime s (t - s) hs (sub_pos.mpr hst)
  let P := configurationPrefix 1 L u
  have hP : MeasurePreserving P (freePathLaw 1 L t) (freePathLaw 1 L s) := by
    have h := measurePreserving_configurationPrefix_freePathLaw 1 L hs (sub_pos.mpr hst)
    rw [show s + (t - s) = t by ring] at h
    exact h
  rw [← hP.measure_preimage (measurableSet_warmTransportIrregularVisitorEvent L s R reg x).nullMeasurableSet]
  apply measure_mono
  intro ω h
  change pathVisitsBall L R x 0 (P ω) ∧ P ω ∈ goodSiteExactProjectedIrregular L s reg at h
  change pathVisitsBall L R x 0 ω ∧ ω ∈ goodSiteExactProjectedIrregular L t reg
  obtain ⟨⟨a₀, hVisit⟩, hIrr⟩ := h
  refine ⟨⟨prefixTime u a₀, hVisit⟩, ?_⟩
  simp only [goodSiteExactProjectedIrregular, mem_iUnion, mem_ofPred_eq] at hIrr ⊢
  obtain ⟨j, a, b, hGap, hBad⟩ := hIrr
  refine ⟨j, prefixTime u a, prefixTime u b, ?_, ?_⟩
  · have hu : t * (u : ℝ) = s := by
      change t * (s / (s + (t - s))) = s
      rw [show s + (t - s) = t by ring, ← mul_div_assoc, mul_div_cancel_left₀ _ (hs.trans hst).ne']
    change t * |(u : ℝ) * (a : ℝ) - (u : ℝ) * (b : ℝ)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg u.property.1, ← mul_assoc, hu]
    exact hGap
  · rwa [intervalDiameter_configurationPrefix] at hBad

set_option maxHeartbeats 1800000 in
/-- A first factorial domination estimate controls the exact canonical
visiting irregularity. The two half branches need no independence. -/
theorem canonicalLoopMeasure_warmTransportHalfRegularFail_le_of_factorial
    (b : Box) (v : Interaction) (T : Temperature) (r reg : ℝ) (x : Torus b.side) (C : ℝ≥0∞)
    (hDom : canonicalHalfFactorialPathMeasure b v T 1 ≤ C • freePathLaw 1 b.side (T.val⁻¹ / 2)) :
    canonicalLoopMeasure b v T {p | WarmTransportHalfRegularFail b T r reg x p} ≤
      2 * (C * freePathLaw 1 b.side (T.val⁻¹ / 2)
        (warmTransportIrregularVisitorEvent b.side (T.val⁻¹ / 2) (200 * r) reg x)) := by
  let E := warmTransportIrregularVisitorEvent b.side (T.val⁻¹ / 2) (200 * r) reg x
  let D : Set (ConfigurationPath b.particles b.side) := {ω | ∃ i, singleSegment ω i ∈ E}
  let w : ConfigurationPath 1 b.side → ℝ≥0∞ := E.indicator 1
  let μ := canonicalLoopMeasure b v T
  let ν := canonicalHalfPathMeasure b v T
  let t := T.val⁻¹ / 2
  have hE := measurableSet_warmTransportIrregularVisitorEvent b.side t (200 * r) reg x
  have hw : Measurable w := measurable_const.indicator hE
  have hD : MeasurableSet D := by
    simp only [D, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i ↦
      (continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable hE
  have hPoint (ω : ConfigurationPath b.particles b.side) :
      D.indicator (1 : ConfigurationPath b.particles b.side → ℝ≥0∞) ω ≤ ∑ i, w (singleSegment ω i) := by
    by_cases h : ω ∈ D
    · rw [indicator_of_mem h]
      obtain ⟨i, hi⟩ := h
      change 1 ≤ _
      have hOne : w (singleSegment ω i) = 1 := by unfold w; rw [indicator_of_mem hi]; rfl
      rw [← hOne]
      exact Finset.single_le_sum (f := fun a : Fin b.particles ↦ w (singleSegment ω a))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    · rw [indicator_of_notMem h]
      exact zero_le
  have hMean := lintegral_unorderedCanonicalHalfSegmentWeight_le b v T
    (C := C) 1 hw (by simpa only [pow_one] using hDom)
  simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
    Finset.prod_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hMean
  change (∫⁻ ω, ∑ i, w (singleSegment ω i) ∂ν) ≤
    C * ∫⁻ ω, E.indicator 1 ω ∂freePathLaw 1 b.side t at hMean
  rw [lintegral_indicator_one hE] at hMean
  have hHalf : ν D ≤ C * freePathLaw 1 b.side t E := by
    rw [← lintegral_indicator_one hD]
    exact (lintegral_mono hPoint).trans hMean
  have hRel (j : Bool) : μ (canonicalLoopHalfPath b T j ⁻¹' D) = ν D :=
    (measurePreserving_canonicalLoopHalfPath b v T j).measure_preimage hD.nullMeasurableSet
  have hUnion : {p | WarmTransportHalfRegularFail b T r reg x p} =
      canonicalLoopHalfPath b T false ⁻¹' D ∪ canonicalLoopHalfPath b T true ⁻¹' D := by
    ext p
    simp only [WarmTransportHalfRegularFail, mem_ofPred_eq, Bool.exists_bool, mem_union,
      mem_preimage, D, E, warmTransportIrregularVisitorEvent, mem_inter_iff]
  rw [hUnion, two_mul]
  exact (measure_union_le _ _).trans (by rw [hRel false, hRel true]; exact add_le_add hHalf hHalf)

end
end BoseEinstein
