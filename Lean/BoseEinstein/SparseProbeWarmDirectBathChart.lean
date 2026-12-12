import BoseEinstein.SparseProbeDirectChart

/-! Exact chart and endpoint reversal identities for the sampled bath bin. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

theorem sparseProbeBridgeBinTime_reverse (s t : Time) (hst : s ≤ t) (hrev : reverseTime t ≤ reverseTime s)
    (q : Time) :
    sparseProbeBridgeBinTime s t hst (reverseTime q) =
      reverseTime (sparseProbeBridgeBinTime (reverseTime t) (reverseTime s) hrev q) := by
  apply Subtype.ext
  change (1 - (1 - (q : ℝ))) * (s : ℝ) + (1 - (q : ℝ)) * (t : ℝ) =
    1 - ((1 - (q : ℝ)) * (1 - (t : ℝ)) + (q : ℝ) * (1 - (s : ℝ)))
  ring

/-- On any fixed bin, reverse the coordinate clock by switching to the
same pinned bridge read from its opposite pin. -/
theorem sparseProbePinnedBin_reverse (L : SideLength) (τ : ℝ) (u v : Point) (β : Bridge.Noise)
    (s t : Time) (hst : s ≤ t) (hrev : reverseTime t ≤ reverseTime s) :
    reverseConfigurationPath 1 L ((openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime s t hst)) =
    (openArmPinnedSamplePath L τ (v, u, sparseProbeReverseBridge β)).comp
      (sparseProbeBridgeBinTime (reverseTime t) (reverseTime s) hrev) := by
  ext q i
  rw [reverseConfigurationPath_apply, ContinuousMap.comp_apply, sparseProbeBridgeBinTime_reverse s t hst hrev]
  rw [← reverseConfigurationPath_apply, sparseProbe_openArmPinnedSamplePath_reverse, ContinuousMap.comp_apply]

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- In a common coarse chart, the actual centered direct proposal is
the ordinary pinned bridge trim with the physical bath orientation. -/
theorem sparseWholePeriodDirectBathBinPath_chart [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side)
    (h : SparseWarmPiece s) {m : ℕ} (j : Fin m) (β : Bridge.Noise) (u v : Point)
    (hu : localTorusPositionProject b.side u = s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root h.1).2)
    (hv : localTorusPositionProject b.side v = x)
    (hSmall : ∀ l, |v l - u l| < b.side.val / 2) :
    let a := sparseRootArmIndex s root h.1
    let phase := (sparseWarmPieceSlot s root h).1
    let j' := if phase then j.rev else j
    let path := (openArmPinnedSamplePath b.side s.armDuration.val (u, v, β)).comp
      (sparseProbeBridgeBinTime (s.sparseWholePeriodAnchorBinStart a h.2 j')
        (s.sparseWholePeriodAnchorBinEnd a h.2 j') (s.sparseWholePeriodAnchorBin_le a h.2 j'))
    s.sparseWholePeriodDirectBathBinPath root z (fun d ↦ s.sparseWholePeriodCenteredEnd root z d x) h j β =
      if a.2 = phase then reverseConfigurationPath 1 b.side path else path := by
  dsimp only [sparseWholePeriodDirectBathBinPath, sparseWholePeriodCenteredEnd]
  rw [sparseProbe_openArmPinnedSamplePath_centeredChart b.side s.armDuration.val _ x u v β hu hv hSmall]

end OpenArmWholePeriodStitch
end
end BoseEinstein
