import BoseEinstein.SparseProbeColdQuarterNativeCharts
import BoseEinstein.SparseProbeWarmFixedFineBudget
import BoseEinstein.SparseProbeWarmRelativeFineBudget
import BoseEinstein.SparseProbeWarmRelativeTailCover

/-! The two actual fine multiple counts pay for the clipped cold anchor gate. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private sparseProbe_localNumber_mono sparseProbe_numberTail_mono from BoseEinstein.SparseProbeWarmRelativeTailCover

noncomputable section

private theorem integrable_sparseProbeCold_numberTail (b : Box) (ν : Measure (Configuration b)) [IsFiniteMeasure ν]
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (M : ℕ) :
    Integrable (fun X : Configuration b ↦ numberTail M (localNumber D X)) ν := by
  simpa only [mul_one] using integrable_numberTail_localNumber_mul hD (integrable_const (μ := ν) (1 : ℝ)) M

private theorem integrable_sparseProbeCold_multiple (b : Box) (ν : Measure (Configuration b)) [IsFiniteMeasure ν]
    {D : Set (Torus b.side)} (hD : MeasurableSet D) :
    Integrable (fun X : Configuration b ↦ (localMultipleCount D X : ℝ)) ν := by
  simpa only [mul_one] using integrable_localMultipleCount_mul hD (integrable_const (μ := ν) (1 : ℝ))

set_option maxHeartbeats 2400000 in
/-- A uniform microscopic occupancy threshold works for the physical cold
anchor cells, with the second, shifted fine count paying for clearance. -/
theorem exists_sparseProbeColdQuarter_clippedCutLoss_of_fineCounts {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M₀ : ℕ, ∀ (b : Box) (v : Interaction) (T : Temperature) {p : ℕ} (coarse : Finset (Child p)),
      0 < interactionPartitionFunction b v T →
      ∀ {w : Torus b.side → ℝ}, Measurable w → ∀ {C clearance δ : ℝ}, (∀ x, |w x| ≤ C) →
      let H := torusMeshWidth b.side p
      let origin (i : coarse) := sparseProbeWarmCoarseOrigin b.side i.val
      let V := (coarse.card : ℝ) * H ^ 3
      let law := canonicalStaticFieldTiltedLaw b v T w (-1)
      let ν := law.map (fun q ↦ q.2.1.1)
      1 ≤ H →
      (Pairwise fun i j : coarse ↦ 30 * H ≤
        torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) →
      SparseProbeWarmFineCountBudgets b.side coarse ν r₀ clearance δ →
      ∀ M ≥ M₀, ∃ fine : ℕ, 0 < fine ∧ 4 * clearance < torusMeshWidth b.side fine / 2 ∧
        let cell := sparseProbeColdQuarterAnchorCell b.side H origin
        let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) :=
          halfShiftedTorusMeshCell b.side i.val.1 i.val.2
        2 * (∫⁻ q, ENNReal.ofReal (quarterAnchorCutLoss b cell F M q.2.1.1) ∂law) ≤ ENNReal.ofReal (δ / 6 * V) := by
  obtain ⟨M₀, hOccupancy⟩ := exists_sparseProbeWarmRelative_occupancyBudget_of_fineCounts hr₀
  refine ⟨M₀, ?_⟩
  intro b v T p coarse hZ w hw C clearance δ hwC H origin V law ν hH hSep hBounds M hM
  obtain ⟨ordinary, fine, hOrdinary, hFine, hWidth, hClear, hCount, hShift⟩ := hBounds
  refine ⟨fine, hFine, hClear, ?_⟩
  intro cell F
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure law := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation b T hw) (abs_canonicalStaticFieldOccupation_le b T hwC) _
  have hConfig : Measurable (fun q : CanonicalLoopSample b ↦ q.2.1.1) := measurable_snd.fst.fst
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hConfig.aemeasurable).mpr inferInstance
  let U (g : coarse × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell b.side H (origin g.1) g.2
  have hCell (g : coarse × SparseProbeAnchorOffset H) : MeasurableSet (cell g) :=
    measurableSet_sparseProbeColdQuarterAnchorCell b.side H origin g
  have hU (g : coarse × SparseProbeAnchorOffset H) : MeasurableSet (U g) :=
    measurableSet_sparseProbeRelativeAnchorCell b.side H (origin g.1) g.2
  have hF (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) : MeasurableSet (F i) :=
    measurableSet_halfShiftedTorusMeshCell b.side i.val.1 i.val.2
  have hClip : exchangeNumberTailMean ν cell M ≤ exchangeNumberTailMean ν U M := by
    apply Finset.sum_le_sum
    intro g _
    exact integral_mono (integrable_sparseProbeCold_numberTail b ν (hCell g) M)
      (integrable_sparseProbeCold_numberTail b ν (hU g) M) fun X ↦
        sparseProbe_numberTail_mono (sparseProbe_localNumber_mono (fun _ hx ↦ hx.1) X)
  have hFull := hOccupancy b.side hOrdinary coarse ν origin hH hWidth hSep M hM hCount hShift
  have hClipBound : 2 * (exchangeNumberTailMean ν cell M + ∑ i, ∫ X, (localMultipleCount (F i) X : ℝ) ∂ν) ≤ δ / 6 * V :=
    (mul_le_mul_of_nonneg_left (add_le_add hClip le_rfl) (by norm_num)).trans hFull
  have hInt₁ (g : coarse × SparseProbeAnchorOffset H) := integrable_sparseProbeCold_numberTail b ν (hCell g) M
  have hInt₂ (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) := integrable_sparseProbeCold_multiple b ν (hF i)
  have hA : Integrable (fun X ↦ ∑ g, numberTail M (localNumber (cell g) X)) ν :=
    integrable_finsetSum _ (fun g _ ↦ hInt₁ g)
  have hB : Integrable (fun X ↦ ∑ i, (localMultipleCount (F i) X : ℝ)) ν :=
    integrable_finsetSum _ (fun i _ ↦ hInt₂ i)
  have hInt : Integrable (quarterAnchorCutLoss b cell F M) ν := hA.add hB
  have hNonneg (X : Configuration b) : 0 ≤ quarterAnchorCutLoss b cell F M X :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ numberTail_nonneg _ _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hMeas : Measurable (quarterAnchorCutLoss b cell F M) := by
    unfold quarterAnchorCutLoss
    exact (Finset.measurable_fun_sum _ (fun g _ ↦ (measurable_numberTail M).comp (measurable_localNumber (hCell g)))).add
      (Finset.measurable_fun_sum _ (fun i _ ↦ measurable_localMultipleCount_real (hF i)))
  have hRead : (∫⁻ q, ENNReal.ofReal (quarterAnchorCutLoss b cell F M q.2.1.1) ∂law) =
      ENNReal.ofReal (exchangeNumberTailMean ν cell M + ∑ i, ∫ X, (localMultipleCount (F i) X : ℝ) ∂ν) := by
    rw [← lintegral_map hMeas.ennreal_ofReal hConfig, ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNonneg)]
    congr 1
    unfold quarterAnchorCutLoss exchangeNumberTailMean
    rw [integral_add hA hB, integral_finsetSum _ (fun g _ ↦ hInt₁ g), integral_finsetSum _ (fun i _ ↦ hInt₂ i)]
  rw [hRead, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hClipBound

end
end BoseEinstein
