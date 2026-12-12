import BoseEinstein.SparseProbeWarmDirectBathChart

/-! Transfer a pinned Gaussian bin majorant to the actual centered
warm replant in physical bath time. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

/-- The normalized pin-to-pin trajectory restricted to one exact bin. -/
def sparseProbePinnedBin (L : SideLength) (τ : ℝ) (u v : Point)
    (a d : Time) (had : a ≤ d) (β : Bridge.Noise) : ConfigurationPath 1 L :=
  (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime a d had)

theorem measurable_sparseProbePinnedBin (L : SideLength) (τ : ℝ) (u v : Point)
    (a d : Time) (had : a ≤ d) : Measurable (sparseProbePinnedBin L τ u v a d had) := by
  let t := sparseProbeBridgeBinTime a d had
  let Q (p : ConfigurationPath 1 L) := p.comp t
  have hQ : Continuous Q := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp (continuous_fst.prodMk (t.continuous.comp continuous_snd))
  exact hQ.measurable.comp ((measurable_openArmPinnedSamplePath L τ).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- Read the proposal in the direction of the physical bath clock. -/
def sparseProbeOrientBin (L : SideLength) (reverse : Bool) (p : ConfigurationPath 1 L) : ConfigurationPath 1 L :=
  if reverse then reverseConfigurationPath 1 L p else p

theorem measurable_sparseProbeOrientBin (L : SideLength) (reverse : Bool) :
    Measurable (sparseProbeOrientBin L reverse) := by
  cases reverse
  · exact measurable_id
  · exact (reverseConfigurationPath_continuous 1 L).measurable

private theorem sparseProbe_map_oriented_le (L : SideLength) (reverse : Bool)
    {μ ν : Measure (ConfigurationPath 1 L)} (P : ℝ≥0∞) (h : μ ≤ P • ν) :
    μ.map (sparseProbeOrientBin L reverse) ≤ P • ν.map (sparseProbeOrientBin L reverse) := by
  have hF := measurable_sparseProbeOrientBin L reverse
  simpa only [Measure.map_smul _ hF.aemeasurable] using (Measure.map_mono h hF)

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- A reference law for the anchor-read pin geometry bounds the actual
aligned proposal distribution, including volume-wrap shifts. -/
theorem sparseWholePeriodDirectBathBin_le_of_anchor_read [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side)
    (h : SparseWarmPiece s) {m : ℕ} (j : Fin m) (u v : Point)
    (hu : localTorusPositionProject b.side u = s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root h.1).2)
    (hv : localTorusPositionProject b.side v = x)
    (hSmall : ∀ l, |v l - u l| < b.side.val / 2)
    (P : ℝ≥0∞) (ρ : Measure (ConfigurationPath 1 b.side)) :
    let a := sparseRootArmIndex s root h.1
    let phase := (sparseWarmPieceSlot s root h).1
    let j' := if phase then j.rev else j
    let t₀ := s.sparseWholePeriodAnchorBinStart a h.2 j'
    let t₁ := s.sparseWholePeriodAnchorBinEnd a h.2 j'
    let F := sparseProbePinnedBin b.side s.armDuration.val u v t₀ t₁ (s.sparseWholePeriodAnchorBin_le a h.2 j')
    Bridge.law.map F ≤ P • ρ →
    Bridge.law.map (s.sparseWholePeriodDirectBathBinPath root z
        (fun d ↦ s.sparseWholePeriodCenteredEnd root z d x) h j) ≤
      P • ρ.map (sparseProbeOrientBin b.side (decide (a.2 = phase))) := by
  intro a phase j' t₀ t₁ F hDom
  let read := sparseProbeOrientBin b.side (decide (a.2 = phase))
  have hF : Measurable F := measurable_sparseProbePinnedBin _ _ _ _ _ _ _
  have hRead : Measurable read := measurable_sparseProbeOrientBin _ _
  have hEq : s.sparseWholePeriodDirectBathBinPath root z
      (fun d ↦ s.sparseWholePeriodCenteredEnd root z d x) h j = read ∘ F := by
    funext β
    rw [s.sparseWholePeriodDirectBathBinPath_chart root z x h j β u v hu hv hSmall]
    change (if a.2 = phase then reverseConfigurationPath 1 b.side (F β) else F β) = read (F β)
    by_cases hP : a.2 = phase <;> simp only [read, sparseProbeOrientBin, decide_eq_true_eq, hP, ite_false, ite_true]
  rw [hEq, ← Measure.map_map hRead hF]
  exact sparseProbe_map_oriented_le _ _ P hDom

/-- A reference law for the root-read half of the arm bounds the
aligned actual proposal with the opposite orientation. -/
theorem sparseWholePeriodDirectBathBin_le_of_root_read [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side)
    (h : SparseWarmPiece s) {m : ℕ} (j : Fin m) (u v : Point)
    (hu : localTorusPositionProject b.side u = s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root h.1).2)
    (hv : localTorusPositionProject b.side v = x)
    (hSmall : ∀ l, |v l - u l| < b.side.val / 2)
    (P : ℝ≥0∞) (ρ : Measure (ConfigurationPath 1 b.side)) :
    let a := sparseRootArmIndex s root h.1
    let phase := (sparseWarmPieceSlot s root h).1
    let j' := if phase then j.rev else j
    let t₀ := s.sparseWholePeriodAnchorBinStart a h.2 j'
    let t₁ := s.sparseWholePeriodAnchorBinEnd a h.2 j'
    ∀ hRev : reverseTime t₁ ≤ reverseTime t₀,
    let F := sparseProbePinnedBin b.side s.armDuration.val v u (reverseTime t₁) (reverseTime t₀) hRev
    Bridge.law.map F ≤ P • ρ →
    Bridge.law.map (s.sparseWholePeriodDirectBathBinPath root z
        (fun d ↦ s.sparseWholePeriodCenteredEnd root z d x) h j) ≤
      P • ρ.map (sparseProbeOrientBin b.side (!(decide (a.2 = phase)))) := by
  intro a phase j' t₀ t₁ hRev F hDom
  let G := sparseProbePinnedBin b.side s.armDuration.val u v t₀ t₁ (s.sparseWholePeriodAnchorBin_le a h.2 j')
  let rev := decide (a.2 = phase)
  let read := sparseProbeOrientBin b.side (!rev)
  have hF : Measurable F := measurable_sparseProbePinnedBin _ _ _ _ _ _ _
  have hRead : Measurable read := measurable_sparseProbeOrientBin _ _
  have hFlip (β : Bridge.Noise) : reverseConfigurationPath 1 b.side (G β) = F (sparseProbeReverseBridge β) :=
    sparseProbePinnedBin_reverse b.side s.armDuration.val u v β t₀ t₁
      (s.sparseWholePeriodAnchorBin_le a h.2 j') hRev
  have hEq : s.sparseWholePeriodDirectBathBinPath root z
      (fun d ↦ s.sparseWholePeriodCenteredEnd root z d x) h j = (read ∘ F) ∘ sparseProbeReverseBridge := by
    funext β
    rw [s.sparseWholePeriodDirectBathBinPath_chart root z x h j β u v hu hv hSmall]
    change (if a.2 = phase then reverseConfigurationPath 1 b.side (G β) else G β) = read (F (sparseProbeReverseBridge β))
    rw [← hFlip]
    by_cases hP : a.2 = phase
    · simp only [hP, ite_true, read, rev, decide_true, Bool.not_true, sparseProbeOrientBin, Bool.false_eq_true,
        ite_false]
    · simp only [hP, ite_false, read, rev, decide_false, Bool.not_false, sparseProbeOrientBin, ite_true,
        reverseConfigurationPath_reverse]
  rw [hEq, ← Measure.map_map (hRead.comp hF) sparseProbeReverseBridge_preserving.measurable,
    sparseProbeReverseBridge_preserving.map_eq, ← Measure.map_map hRead hF]
  exact sparseProbe_map_oriented_le _ _ P hDom

end OpenArmWholePeriodStitch
end
end BoseEinstein
