import BoseEinstein.CanonicalMarkedVisitorCap

/-! # Exponential Markov bounds from the marked half-path factorial law -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private measurable_singleSegment tsum_segmentWeightFactorial from BoseEinstein.MarkedSegmentCanonicalDomination

noncomputable section

/-- The exponential moment of a sum over actual marked half paths is
controlled by the free integral of the single-path generating weight. -/
theorem lintegral_canonicalMarkedHalfPath_expSum_le (b : Box) (v : Interaction) (T : Temperature)
    (α : Set.Icc (0 : ℝ) 1) (C : ℝ≥0∞) {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F)
    (hF₀ : ∀ ω, 0 ≤ F ω)
    (hDom : ∀ k, canonicalHalfFactorialPathMeasure b v T k ≤ C ^ k • freePathLaw k b.side (T.val⁻¹ / 2))
    (hFin : C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) ≠ ∞) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (∑ i, F (MarkedSegment.singleSegment (canonicalMarkedFirstHalf b T p) i)))
      ∂canonicalMarkedLoopMeasure b v T α) ≤
      ENNReal.ofReal (Real.exp
        (C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side (T.val⁻¹ / 2))).toReal) := by
  let μ := canonicalHalfPathMeasure b v T
  let w := fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)
  let A := C * ∫⁻ ω, w ω ∂freePathLaw 1 b.side (T.val⁻¹ / 2)
  have hw : Measurable w := ((Real.continuous_exp.measurable.comp hF).sub_const _).ennreal_ofReal
  have hSum : Measurable (fun ω : ConfigurationPath b.particles b.side ↦ ∑ i, F (MarkedSegment.singleSegment ω i)) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hF.comp (measurable_singleSegment i)
  have hExp := (Real.continuous_exp.measurable.comp hSum).ennreal_ofReal
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, F (MarkedSegment.singleSegment ω i))) ∂μ := by
      dsimp only [μ]
      rw [← map_canonicalMarkedLoopMeasure_firstHalf b v T α]
      exact (lintegral_map hExp (measurable_canonicalMarkedFirstHalf b T)).symm
    _ = ∫⁻ ω, ∑ k ∈ Finset.range (b.particles + 1),
        ∑ s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k,
          ∏ i ∈ s, w (MarkedSegment.singleSegment ω i) ∂μ := by
      apply lintegral_congr
      intro ω
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
      calc
        _ = ∏ i, (1 + w (MarkedSegment.singleSegment ω i)) := by
          apply Finset.prod_congr rfl
          intro i _
          dsimp only [w]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr (Real.one_le_exp (hF₀ _)))]
          congr 1
          ring
        _ = _ := by
          simpa only [Fintype.card_fin] using
            (MarkedSegment.sum_unorderedWeight_eq_prod (fun i : Fin b.particles ↦ w (MarkedSegment.singleSegment ω i))).symm
    _ ≤ ∑ k ∈ Finset.range (b.particles + 1), A ^ k / (k.factorial : ℝ≥0∞) := by
      have hCoefficient (k : ℕ) : Measurable (fun ω : ConfigurationPath b.particles b.side ↦
          ∑ s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k,
            ∏ i ∈ s, w (MarkedSegment.singleSegment ω i)) :=
        Finset.measurable_fun_sum _ fun _ _ ↦ Finset.measurable_fun_prod _
          fun i _ ↦ hw.comp (measurable_singleSegment i)
      rw [lintegral_finsetSum _ (fun k _ ↦ hCoefficient k)]
      exact Finset.sum_le_sum fun k _ ↦
        MarkedSegment.lintegral_unorderedCanonicalHalfSegmentWeight_le b v T k hw (hDom k)
    _ ≤ _ := by
      change _ ≤ ENNReal.ofReal (Real.exp A.toReal)
      rw [← tsum_segmentWeightFactorial A hFin]
      exact ENNReal.sum_le_tsum _

/-- The corresponding upper-tail estimate has the free one-path moment
in its exponent and the physical threshold subtracted from that exponent. -/
theorem canonicalMarkedHalfPath_sumTail_le (b : Box) (v : Interaction) (T : Temperature)
    (α : Set.Icc (0 : ℝ) 1) (C : ℝ≥0∞) {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F)
    (hF₀ : ∀ ω, 0 ≤ F ω)
    (hDom : ∀ k, canonicalHalfFactorialPathMeasure b v T k ≤ C ^ k • freePathLaw k b.side (T.val⁻¹ / 2))
    {A : ℝ} (hA : 0 ≤ A)
    (hMoment : C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) ≤
      ENNReal.ofReal A) (x : ℝ) :
    canonicalMarkedLoopMeasure b v T α {p | x ≤ ∑ i, F (MarkedSegment.singleSegment (canonicalMarkedFirstHalf b T p) i)} ≤
      ENNReal.ofReal (Real.exp (A - x)) := by
  let μ := canonicalMarkedLoopMeasure b v T α
  let G := fun p ↦ ∑ i, F (MarkedSegment.singleSegment (canonicalMarkedFirstHalf b T p) i)
  let E := {p | x ≤ G p}
  let H := fun p ↦ ENNReal.ofReal (Real.exp (G p))
  have hG : Measurable G := Finset.measurable_fun_sum _ fun i _ ↦
    hF.comp ((measurable_singleSegment i).comp (measurable_canonicalMarkedFirstHalf b T))
  have hE : MeasurableSet E := measurableSet_le measurable_const hG
  have hCompare (p) : E.indicator (fun _ ↦ ENNReal.ofReal (Real.exp x)) p ≤ H p := by
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hp)
    · rw [Set.indicator_of_notMem hp]
      exact zero_le
  have hFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMoment
  have hExp := lintegral_canonicalMarkedHalfPath_expSum_le b v T α C hF hF₀ hDom hFinite
  have hInt : (∫⁻ p, H p ∂μ) ≤ ENNReal.ofReal (Real.exp A) := hExp.trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ((ENNReal.toReal_le_of_le_ofReal hA hMoment))))
  have h := (lintegral_mono hCompare : (∫⁻ p, E.indicator (fun _ ↦ ENNReal.ofReal (Real.exp x)) p ∂μ) ≤ _).trans hInt
  rw [lintegral_indicator_const hE] at h
  have hx₀ : ENNReal.ofReal (Real.exp x) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos x)).ne'
  change μ E ≤ _
  calc
    _ ≤ ENNReal.ofReal (Real.exp A) / ENNReal.ofReal (Real.exp x) :=
      (ENNReal.le_div_iff_mul_le (.inl hx₀) (.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos x), Real.exp_sub]

end
end BoseEinstein
