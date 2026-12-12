import BoseEinstein.SparseProbeWarmBathSplitMeasurable

/-! Average the exact initial/bulk split over independent direct noise. -/

namespace BoseEinstein

open Set MarkedSegment MeasureTheory OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private SparseWarmPiece sparseWarmPieceSlot sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmSelfContactUnion
open private measurePreserving_sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmDirectBathUnion

noncomputable section

/-- The failure probability at a fixed old sample and new root is at
most the expected cost of the two prefixes and the bulk bin charges. -/
theorem sparseWholePeriodDirectBathBad_measure_le_prefix_add_bulk (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) {u buffer : ℝ} (hu : 0 < u)
    (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ)) (R : ℝ) :
    let s := sparseWholePeriodStitch b T k old.1 root hLong
    let a := sparseWholePeriodActiveRoot b T k old.1 root hLong
    let m := sparseProbeWarmBathEvenMesh u s.halfTime.val
    4 * u ^ 2 ≤ s.halfTime.val → buffer < s.halfTime.val →
    buffer + u ^ 2 ≤ s.halfTime.val * (cutoff : ℝ) →
    ∀ (z : s.RootRemovedExposed a → Torus b.side) (x : Torus b.side) (y : Fin 2 → Point),
    let ξ := (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
      (Equiv.refl _) old.1 old.2).2).2
    (Bridge.law.prod Bridge.law) {β | s.sparseWholePeriodDirectSample a z ξ
      (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈ s.sparseWholePeriodBathBad R} ≤
      (∑ d : Fin 2, ∫⁻ β, s.sparseWholePeriodDirectBathPrefixCost a T old z y R cutoff d β ∂Bridge.law) +
      ∑ p : SparseWarmPiece s, ∑ j : Fin m,
        ∫⁻ β, s.sparseWholePeriodDirectBathBulkCost a T old z y R buffer p j β ∂Bridge.law := by
  intro s a m hMesh hBuffer hCutTime z x y ξ
  let μ := Bridge.law.prod Bridge.law
  let P (β : Bridge.Noise × Bridge.Noise) := s.sparseWholePeriodDirectSample a z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β)
  let Bad := P ⁻¹' s.sparseWholePeriodBathBad R
  let C := s.sparseWholePeriodDirectBathPrefixCost a T old z y R cutoff
  let D (p : SparseWarmPiece s) (j : Fin m) := s.sparseWholePeriodDirectBathBulkCost a T old z y R buffer p j
  let F (d : Fin 2) (β : Bridge.Noise × Bridge.Noise) := C d (sparseWarmDirectNoise β d)
  let G (p : SparseWarmPiece s) (j : Fin m) (β : Bridge.Noise × Bridge.Noise) := D p j (sparseWarmDirectNoise β p.1)
  have hP : Measurable P := (s.measurable_sparseWholePeriodDirectSample a z ξ measurable_const measurable_const).comp
    (measurable_const.prodMk measurable_id)
  have hBad : MeasurableSet Bad := hP (s.measurableSet_sparseWholePeriodBathBad R)
  have hC (d : Fin 2) : Measurable (C d) := s.measurable_sparseWholePeriodDirectBathPrefixCost a T old z y R cutoff d
  have hD (p : SparseWarmPiece s) (j : Fin m) : Measurable (D p j) :=
    s.measurable_sparseWholePeriodDirectBathBulkCost a T old z y R buffer p j
  have hF (d : Fin 2) : Measurable (F d) := (hC d).comp (measurePreserving_sparseWarmDirectNoise d).measurable
  have hG (p : SparseWarmPiece s) (j : Fin m) : Measurable (G p j) :=
    (hD p j).comp (measurePreserving_sparseWarmDirectNoise p.1).measurable
  have hBulk (p : SparseWarmPiece s) : Measurable (fun β ↦ ∑ j, G p j β) :=
    Finset.measurable_sum _ fun j _ ↦ hG p j
  have hTotalBulk : Measurable (fun β ↦ ∑ p, ∑ j, G p j β) :=
    Finset.measurable_sum _ fun p _ ↦ hBulk p
  have hIndicator (β : Bridge.Noise × Bridge.Noise) : Bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) β ≤
      (∑ d, F d β) + ∑ p, ∑ j, G p j β := by
    have h := sparseWholePeriodDirectBathBad_indicator_le_prefix_add_bulk b T k old root hLong hu cutoff hCutoff R
      hMesh hBuffer hCutTime z x y β
    by_cases hMem : β ∈ Bad
    · rw [indicator_of_mem hMem]
      change P β ∈ s.sparseWholePeriodBathBad R at hMem
      change (s.sparseWholePeriodBathBad R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (P β) ≤ _ at h
      rwa [indicator_of_mem hMem] at h
    · rw [indicator_of_notMem hMem]
      exact bot_le
  change μ Bad ≤ (∑ d, ∫⁻ β, C d β ∂Bridge.law) + ∑ p, ∑ j, ∫⁻ β, D p j β ∂Bridge.law
  rw [← lintegral_indicator_one hBad]
  refine (lintegral_mono hIndicator).trans_eq ?_
  rw [lintegral_add_right (fun β ↦ ∑ d, F d β) hTotalBulk,
    lintegral_finsetSum _ (fun d _ ↦ hF d), lintegral_finsetSum _ (fun p _ ↦ hBulk p)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun d _ ↦ ?_) (Finset.sum_congr rfl fun p _ ↦ ?_)
  · exact (measurePreserving_sparseWarmDirectNoise d).lintegral_comp (hC d)
  · rw [lintegral_finsetSum _ (fun j _ ↦ hG p j)]
    exact Finset.sum_congr rfl fun j _ ↦ (measurePreserving_sparseWarmDirectNoise p.1).lintegral_comp (hD p j)

/-- The exact bath loss in the uniform-root proposal is at most the
root average of the expected initial and bulk charges. -/
theorem sparseWholePeriodDirectBathBad_integrated_le_prefix_add_bulk (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) {u buffer : ℝ} (hu : 0 < u)
    (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ)) (R : ℝ) :
    let s := sparseWholePeriodStitch b T k old.1 root hLong
    let a := sparseWholePeriodActiveRoot b T k old.1 root hLong
    let m := sparseProbeWarmBathEvenMesh u s.halfTime.val
    4 * u ^ 2 ≤ s.halfTime.val → buffer < s.halfTime.val →
    buffer + u ^ 2 ≤ s.halfTime.val * (cutoff : ℝ) →
    ∀ (z : s.RootRemovedExposed a → Torus b.side) (D : Set (Torus b.side)),
    let y (x : Torus b.side) (d : Fin 2) := s.sparseWholePeriodCenteredEnd a z d x
    let ξ := (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
      (Equiv.refl _) old.1 old.2).2).2
    let P := s.sparseWholePeriodDirectSample a z ξ (fun x ↦ y x 0) (fun x ↦ y x 1)
    staticProbeRootDirectProposal b D (P ⁻¹' s.sparseWholePeriodBathBad R) ≤
      ∫⁻ x in D, (∑ d : Fin 2, ∫⁻ β, s.sparseWholePeriodDirectBathPrefixCost a T old z (y x) R cutoff d β ∂Bridge.law) +
        ∑ p : SparseWarmPiece s, ∑ j : Fin m,
          ∫⁻ β, s.sparseWholePeriodDirectBathBulkCost a T old z (y x) R buffer p j β ∂Bridge.law := by
  intro s a m hMesh hBuffer hCutTime z D y ξ P
  have hP : Measurable P := s.measurable_sparseWholePeriodDirectSample a z ξ
    (s.measurable_sparseWholePeriodCenteredEnd a z 0) (s.measurable_sparseWholePeriodCenteredEnd a z 1)
  change (((volume : Measure (Torus b.side)).restrict D).prod (Bridge.law.prod Bridge.law))
    (P ⁻¹' s.sparseWholePeriodBathBad R) ≤ _
  rw [Measure.prod_apply (hP (s.measurableSet_sparseWholePeriodBathBad R))]
  refine lintegral_mono fun x ↦ ?_
  exact sparseWholePeriodDirectBathBad_measure_le_prefix_add_bulk b T k old root hLong hu cutoff hCutoff R
    hMesh hBuffer hCutTime z x (y x)

end
end BoseEinstein
