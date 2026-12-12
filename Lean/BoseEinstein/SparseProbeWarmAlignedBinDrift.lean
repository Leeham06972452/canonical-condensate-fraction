import BoseEinstein.SparseProbeWarmUniformBinDrift

/-! The actual chronological warm bin inherits the microscopic
in-bin drift Gaussian majorant on either read. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

set_option maxHeartbeats 1800000 in
/-- An actual direct bin read in canonical bath time has the uniform
reference pinned at the cell center and the fixed new root location.
The center is independent of the precise physical old anchor. -/
theorem exists_sparseWholePeriodDirectBathBin_le_uniformReference_of_binDrift {W M buffer : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hBuffer : 0 < buffer) :
    ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active]
    (root : s.Active) (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side)
    (h : SparseWarmPiece s) {m : ℕ} (j : Fin m) (u v center : Point),
    localTorusPositionProject b.side u = s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root h.1).2 →
    localTorusPositionProject b.side v = x → (∀ l, |v l - u l| < b.side.val / 2) →
    (∀ l, |u l - center l| ≤ M) →
    1 / 2 ≤ s.armDuration.val →
    let a := sparseRootArmIndex s root h.1
    let phase := (sparseWarmPieceSlot s root h).1
    let j' := if phase then j.rev else j
    let s₀ := s.sparseWholePeriodAnchorBinStart a h.2 j'
    let s₁ := s.sparseWholePeriodAnchorBinEnd a h.2 j'
    ((s₁ : ℝ) ≤ 1 / 2 ∨ 1 / 2 ≤ (s₀ : ℝ)) →
    0 < (s₁ : ℝ) - (s₀ : ℝ) → (s₁ : ℝ) - (s₀ : ℝ) ≤ 1 / 8 →
    ((s₁ : ℝ) ≤ 1 / 2 → buffer ≤ s.armDuration.val * (s₀ : ℝ)) →
    (∀ l, ((s₁ : ℝ) - (s₀ : ℝ)) * (v l - u l) ^ 2 ≤ (2 * s.armDuration.val) * W) →
    let readAnchor := decide ((s₁ : ℝ) ≤ 1 / 2)
    let t₀ := if readAnchor then s₀ else reverseTime s₁
    let t₁ := if readAnchor then s₁ else reverseTime s₀
    let rev := if readAnchor then decide (a.2 = phase) else !(decide (a.2 = phase))
    let σ := Real.sqrt (2 * s.armDuration.val)
    let d := (t₁ : ℝ) - (t₀ : ℝ)
    let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((t₀ : ℝ) * (1 - (t₁ : ℝ)) / (1 - d))
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    let ref := if readAnchor then Bridge.mean center v t₀ else Bridge.mean v center t₀
    Bridge.law.map (s.sparseWholePeriodDirectBathBinPath root z
        (fun e ↦ s.sparseWholePeriodCenteredEnd root z e x) h j) ≤
      P • (sparseProbeReferenceBinRecord ref V D (σ * Real.sqrt d)).map
        (fun f ↦ sparseProbeOrientBin b.side rev (sparseProbeReadBinRecord b.side f)) := by
  obtain ⟨P, hP₀, hMajor⟩ := exists_sparseProbePinnedBin_le_uniformReference_of_binDrift hW hM hBuffer
  refine ⟨P, hP₀, ?_⟩
  intro b k s _ root z x h m j u v center hu hv hSmall hCell hArm a phase j' s₀ s₁ hHalf hWidth hWidth' hDelay hDrift
    readAnchor t₀ t₁ rev σ d V D ref
  let ρ := (sparseProbeReferenceBinRecord ref V D (σ * Real.sqrt d)).map (sparseProbeReadBinRecord b.side)
  have hClock : s₀ ≤ s₁ := s.sparseWholePeriodAnchorBin_le a h.2 j'
  have hRead : Measurable (sparseProbeOrientBin b.side rev) := measurable_sparseProbeOrientBin _ _
  change _ ≤ P • (sparseProbeReferenceBinRecord ref V D (σ * Real.sqrt d)).map
    (sparseProbeOrientBin b.side rev ∘ sparseProbeReadBinRecord b.side)
  rw [← Measure.map_map hRead (measurable_sparseProbeReadBinRecord b.side)]
  change Bridge.law.map (s.sparseWholePeriodDirectBathBinPath root z
      (fun e ↦ s.sparseWholePeriodCenteredEnd root z e x) h j) ≤ P • ρ.map (sparseProbeOrientBin b.side rev)
  by_cases h₁ : (s₁ : ℝ) ≤ 1 / 2
  · have hPin : Bridge.law.map (sparseProbePinnedBin b.side s.armDuration.val u v s₀ s₁ hClock) ≤ P • ρ := by
      have hRef := hMajor b.side hArm u v center s₀ s₁ hClock true h₁ hWidth hWidth'
        (fun _ ↦ hDelay h₁) hDrift hCell
      simpa only [ρ, ref, t₀, t₁, V, D, d, readAnchor, decide_eq_true_eq, h₁, ite_true] using hRef
    simpa only [rev, readAnchor, decide_eq_true_eq, h₁, ite_true] using
      s.sparseWholePeriodDirectBathBin_le_of_anchor_read root z x h j u v hu hv hSmall P ρ hPin
  · have h₂ : 1 / 2 ≤ (s₀ : ℝ) := hHalf.resolve_left h₁
    have hRevClock : reverseTime s₁ ≤ reverseTime s₀ := by
      change 1 - (s₁ : ℝ) ≤ 1 - (s₀ : ℝ)
      exact sub_le_sub_left (show (s₀ : ℝ) ≤ (s₁ : ℝ) from hClock) (1 : ℝ)
    have hRevHalf : (reverseTime s₀ : ℝ) ≤ 1 / 2 := by
      change 1 - (s₀ : ℝ) ≤ 1 / 2
      linarith only [h₂]
    have hRevWidth : (reverseTime s₀ : ℝ) - (reverseTime s₁ : ℝ) = (s₁ : ℝ) - (s₀ : ℝ) := by
      change (1 - (s₀ : ℝ)) - (1 - (s₁ : ℝ)) = _
      ring
    have hPin : Bridge.law.map (sparseProbePinnedBin b.side s.armDuration.val v u
        (reverseTime s₁) (reverseTime s₀) hRevClock) ≤ P • ρ := by
      have hRef := hMajor b.side hArm v u center (reverseTime s₁) (reverseTime s₀) hRevClock false hRevHalf
        (hRevWidth ▸ hWidth) (hRevWidth ▸ hWidth') (fun hFalse ↦ Bool.noConfusion hFalse)
        (fun l ↦ by rw [hRevWidth, show (u l - v l) ^ 2 = (v l - u l) ^ 2 by ring]; exact hDrift l) hCell
      simpa only [ρ, ref, t₀, t₁, V, D, d, σ, readAnchor, decide_eq_true_eq, h₁, Bool.false_eq_true, ite_false] using hRef
    simpa only [rev, readAnchor, decide_eq_true_eq, h₁, ite_false] using
      s.sparseWholePeriodDirectBathBin_le_of_root_read root z x h j u v hu hv hSmall P ρ hRevClock hPin

end
end BoseEinstein.OpenArmWholePeriodStitch
