import BoseEinstein.CanonicalMarkedWholePeriodVisitorCap
import BoseEinstein.CanonicalMarkedIrregularLift

/-! # Exact centered subperiod arms in the marked canonical sample -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

noncomputable section

/-- Free Brownian path measure on a shorter initial interval, with its
original uniform initial point, is exactly the free law of that duration. -/
theorem measurePreserving_configurationPrefix_freePathLaw (N : ℕ) (L : SideLength) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) : MeasurePreserving (configurationPrefix N L (splitTime s t hs ht))
      (freePathLaw N L (s + t)) (freePathLaw N L s) := by
  let u := splitTime s t hs ht
  let W := coordinateWiener N
  let μ := (volume : Measure (Configuration ⟨N, L⟩))
  let G := fun w : CoordinatePaths N ↦ fun p ↦ normalizedPrefix u (w p)
  let split := fun w : CoordinatePaths N ↦ (G w, fun p ↦ normalizedSuffix u (w p))
  have hSplit : MeasurePreserving split W (W.prod W) := coordinateSplit_preserving N u
    (splitTime_pos s t hs ht) (splitTime_lt_one s t hs ht)
  have hW : IsProbabilityMeasure W := by dsimp only [W]; infer_instance
  have hFst : MeasurePreserving (Prod.fst : CoordinatePaths N × CoordinatePaths N → CoordinatePaths N)
      (W.prod W) W := by
    refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hG : MeasurePreserving G W W := hFst.comp hSplit
  have hProd := hG.prod (MeasurePreserving.id μ)
  have hPrefix := (configurationPrefix_continuous N L u).measurable
  have hTrajectory (d : ℝ) := (freeTrajectory_continuous N L d).measurable
  refine ⟨hPrefix, ?_⟩
  change (((W.prod μ).map (fun p ↦ freeTrajectory N L (s + t) p.1 p.2)).map (configurationPrefix N L u)) =
    (W.prod μ).map (fun p ↦ freeTrajectory N L s p.1 p.2)
  rw [Measure.map_map hPrefix (hTrajectory _)]
  conv_rhs => rw [← hProd.map_eq, Measure.map_map (hTrajectory _) hProd.measurable]
  congr 1
  funext p
  exact prefix_freeTrajectory N L s t hs ht p.1 p.2

/-- Clock at which to stop each outward half path. The time recorded by
this clock is the prescribed physical arm duration. -/
def canonicalColdArmClock (T : Temperature) (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) : Time :=
  splitTime s (T.val⁻¹ / 2 - s) hs (sub_pos.mpr hShort)

theorem canonicalColdArmClock_physicalTime (T : Temperature) (s : ℝ) (hs : 0 < s)
    (hShort : s < T.val⁻¹ / 2) : (T.val⁻¹ / 2) * (canonicalColdArmClock T s hs hShort : ℝ) = s := by
  change (T.val⁻¹ / 2) * (s / (s + (T.val⁻¹ / 2 - s))) = s
  rw [show s + (T.val⁻¹ / 2 - s) = T.val⁻¹ / 2 from by ring,
    ← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt (hs.trans hShort))]

theorem measurePreserving_canonicalColdPrefix_freePathLaw (N : ℕ) (L : SideLength) (T : Temperature)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) :
    MeasurePreserving (configurationPrefix N L (canonicalColdArmClock T s hs hShort))
      (freePathLaw N L (T.val⁻¹ / 2)) (freePathLaw N L s) := by
  have h := measurePreserving_configurationPrefix_freePathLaw N L hs (sub_pos.mpr hShort)
  have hDuration : s + (T.val⁻¹ / 2 - s) = T.val⁻¹ / 2 := by ring
  rw [hDuration] at h
  exact h

/-- The short arm on either side of the marked cut. The incoming arm
uses the outward orientation, which preserves its visits and modulus. -/
def canonicalMarkedColdArm (b : Box) (T : Temperature) (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    (j : Bool) (p : CanonicalLoopSample b × (Fin b.particles → Bool)) : ConfigurationPath b.particles b.side :=
  configurationPrefix b.particles b.side (canonicalColdArmClock T s hs hShort) (canonicalLoopHalfPath b T j p.1)

/-- Restrict the actual continuous half-path lift to the same short clock. -/
def canonicalMarkedColdArmLift (b : Box) (T : Temperature) (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    (j : Bool) (p : CanonicalLoopSample b × (Fin b.particles → Bool)) (i : Fin b.particles) : EuclideanPath :=
  fun d ↦ (canonicalLoopHalfLift b T j p.1 i d).comp (prefixTime (canonicalColdArmClock T s hs hShort))

theorem isPathLift_canonicalMarkedColdArmLift (b : Box) (T : Temperature) (s : ℝ)
    (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) (j : Bool) (p : CanonicalLoopSample b × (Fin b.particles → Bool))
    (i : Fin b.particles) :
    IsPathLift (MarkedSegment.singleSegment (canonicalMarkedColdArm b T s hs hShort j p) i)
      (canonicalMarkedColdArmLift b T s hs hShort j p i) := by
  intro d u
  exact isPathLift_canonicalLoopHalfLift b T j p.1 i d (prefixTime (canonicalColdArmClock T s hs hShort) u)

theorem measurable_canonicalMarkedColdArm (b : Box) (T : Temperature) (s : ℝ) (hs : 0 < s)
    (hShort : s < T.val⁻¹ / 2) (j : Bool) : Measurable (canonicalMarkedColdArm b T s hs hShort j) :=
  (configurationPrefix_continuous b.particles b.side _).measurable.comp
    ((measurable_canonicalLoopHalfPath b T j).comp measurable_fst)

theorem canonicalMarkedColdArm_swap (b : Box) (T : Temperature) (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    (p : CanonicalLoopSample b × (Fin b.particles → Bool)) :
    canonicalMarkedColdArm b T s hs hShort false (canonicalMarkedSwapBranches b p) =
      canonicalMarkedColdArm b T s hs hShort true p := rfl

theorem isProbabilityMeasure_canonicalMarkedHardSphere_of_dilute (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (α : Set.Icc (0 : ℝ) 1) {D : ℝ}
    (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) (hSide : 20 * a.val ≤ b.side.val)
    (hDensity : (b.particles : ℝ) ≤ D * b.volume) :
    IsProbabilityMeasure (canonicalMarkedLoopMeasure b (.hardSphere a) T α) := by
  have hZ := hardSpherePartitionFunction_pos_of_dilute_density b a T hDilute hSide hDensity
  let _ := isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
  let _ : IsProbabilityMeasure (MarkedSegment.markLaw α : Measure (Fin b.particles → Bool)) := by
    unfold MarkedSegment.markLaw
    infer_instance
  unfold canonicalMarkedLoopMeasure
  infer_instance

/-- The cut reference for ordered tuples of distinct labels. -/
def canonicalColdArmFactorialPathMeasure (b : Box) (v : Interaction) (T : Temperature) (s : ℝ)
    (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) (k : ℕ) : Measure (ConfigurationPath k b.side) :=
  (canonicalHalfFactorialPathMeasure b v T k).map (configurationPrefix k b.side (canonicalColdArmClock T s hs hShort))

theorem canonicalColdArmFactorialPathMeasure_le_free (b : Box) (v : Interaction) (T : Temperature)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) (k : ℕ) (C : ℝ≥0∞)
    (hDom : canonicalHalfFactorialPathMeasure b v T k ≤ C ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) :
    canonicalColdArmFactorialPathMeasure b v T s hs hShort k ≤ C ^ k • freePathLaw k b.side s := by
  have hPres := measurePreserving_canonicalColdPrefix_freePathLaw k b.side T s hs hShort
  refine (Measure.map_mono hDom hPres.measurable).trans_eq ?_
  rw [Measure.map_smul _ hPres.measurable.aemeasurable, hPres.map_eq]

/-- The exponential Markov estimate on one actual short centered arm.
The free integral is at the arm duration, while the prefactor is inherited
from factorial domination at the parent inverse temperature. -/
theorem canonicalMarkedColdArm_sumTail_le (b : Box) (v : Interaction) (T : Temperature) (α : Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) (C : ℝ≥0∞)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω)
    (hDom : ∀ k, canonicalHalfFactorialPathMeasure b v T k ≤ C ^ k • freePathLaw k b.side (T.val⁻¹ / 2))
    {A : ℝ} (hA : 0 ≤ A)
    (hMoment : C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side s) ≤ ENNReal.ofReal A)
    (x : ℝ) : canonicalMarkedLoopMeasure b v T α
      {p | x ≤ ∑ i, F (MarkedSegment.singleSegment (canonicalMarkedColdArm b T s hs hShort false p) i)} ≤
        ENNReal.ofReal (Real.exp (A - x)) := by
  let P := configurationPrefix 1 b.side (canonicalColdArmClock T s hs hShort)
  have hP := measurePreserving_canonicalColdPrefix_freePathLaw 1 b.side T s hs hShort
  have hW : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) :=
    ((Real.continuous_exp.measurable.comp hF).sub_const 1).ennreal_ofReal
  have hEquality : (∫⁻ ω, ENNReal.ofReal (Real.exp ((F ∘ P) ω) - 1) ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side s := hP.lintegral_comp hW
  exact canonicalMarkedHalfPath_sumTail_le b v T α C (hF.comp hP.measurable)
    (fun ω ↦ hF₀ _) hDom hA (by rwa [hEquality]) x

end
end BoseEinstein
