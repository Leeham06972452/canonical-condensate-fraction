import BoseEinstein.SparseProbeWarmEarlyBinPrefix

/-! Split physical rejection into two initial prefixes and the remaining
microscopic bath bins. -/

namespace BoseEinstein

open Set MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking

open private SparseWarmPiece sparseWarmPieceSlot sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The pinned proposal on the one macro prefix read from this anchor. -/
def sparseWholePeriodDirectBathPrefix [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point) (d : Fin 2)
    (cutoff : Time) (β : Bridge.Noise) : ConfigurationPath 1 b.side :=
  configurationPrefix 1 b.side (sparseProbeWarmAnchorPrefixTime k cutoff)
    (openArmPinnedSamplePath b.side s.armDuration.val
      (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z (d = 0)), y d, β))

/-- Elapsed time at the beginning of a microscopic bin, read from the
outer pin in the direction of the new root. -/
def sparseWholePeriodDirectBathBinStart [Subsingleton s.Active] (root : s.Active)
    (a : SparseWarmPiece s) {m : ℕ} (j : Fin m) : ℝ :=
  let phase := (sparseWarmPieceSlot s root a).1
  let j' := if phase then j.rev else j
  s.armDuration.val * (s.sparseWholePeriodAnchorBinStart (sparseRootArmIndex s root a.1) a.2 j' : ℝ)

end OpenArmWholePeriodStitch

/-- A true bath failure is either an eligible macro-prefix contact or
a remaining microscopic contact in the canonical bath clock. -/
theorem sparseWholePeriodDirectBathBad_prefix_or_bulk (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) {u buffer : ℝ} (hu : 0 < u)
    (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ)) (R : ℝ) :
    let s := sparseWholePeriodStitch b T k old.1 root hLong
    let a := sparseWholePeriodActiveRoot b T k old.1 root hLong
    let m := sparseProbeWarmBathEvenMesh u s.halfTime.val
    4 * u ^ 2 ≤ s.halfTime.val → buffer < s.halfTime.val →
    buffer + u ^ 2 ≤ s.halfTime.val * (cutoff : ℝ) →
    ∀ (z : s.RootRemovedExposed a → Torus b.side) (x : Torus b.side)
      (y : Fin 2 → Point) (β : Bridge.Noise × Bridge.Noise),
    let ξ := (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
      (Equiv.refl _) old.1 old.2).2).2
    s.sparseWholePeriodDirectSample a z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈ s.sparseWholePeriodBathBad R →
    (∃ d : Fin 2, ∃ i : Fin b.particles, (decide (d = 1), i) ∈ s.Exterior ∧
      (s.sparseWholePeriodDirectBathPrefix a z y d cutoff (sparseWarmDirectNoise β d),
        sparseProbeBathBin b T (!(decide (d = 1))) 0 cutoff i old) ∈ sparseProbeBinContact b.side R) ∨
    ∃ p : SparseWarmPiece s, ∃ j : Fin m, ∃ i : Fin b.particles,
      let phase := (sparseWarmPieceSlot s a p).1
      buffer < s.sparseWholePeriodDirectBathBinStart a p j ∧
      (s.sparseWholePeriodDirectBathBinPath a z y p j (sparseWarmDirectNoise β p.1),
        sparseProbeBathBin b T (!phase) (sparseProbePhaseMeshTime m j.castSucc)
          (sparseProbePhaseMeshBathSuffix j) i old) ∈ sparseProbeBinContact b.side R := by
  intro s a m hMesh hBuffer hCutTime z x y β ξ hBad
  have hm : 0 < m := by
    have hm := (sparseProbeWarmBathEvenMesh_bounds hu hMesh).1
    change 4 ≤ m at hm
    omega
  obtain ⟨p, j, i, hOldSlot, hHit⟩ :=
    (s.sparseWholePeriodDirectBathBad_iff_exists_contact a T old z ξ rfl x y β R hm).mp hBad
  by_cases hEarly : s.sparseWholePeriodDirectBathBinStart a p j ≤ buffer
  · left
    refine ⟨p.1, i, ?_, ?_⟩
    · let phase := (sparseWarmPieceSlot s a p).1
      let j' := if phase then j.rev else j
      have hPiece : p = s.sparseWholePeriodAnchorPiece p.1 :=
        s.sparseWholePeriodAnchorBin_early_piece a p.1 p.2 j' hBuffer hEarly
      have hPhase : (sparseWarmPieceSlot s a p).1 = decide (p.1 = 1) := by
        rw [hPiece, sparseWholePeriod_anchorPiece_slot b T k old root hLong p.1]
        rfl
      change ((sparseWarmPieceSlot s a p).1, i) ∈ s.Exterior at hOldSlot
      rwa [hPhase] at hOldSlot
    · exact sparseWholePeriodDirectEarlyBathBin_contact_prefix b T k old root hLong hu cutoff hCutoff R
        hMesh hBuffer hCutTime z y β p j i hEarly hHit
  · exact Or.inr ⟨p, j, i, lt_of_not_ge hEarly, hHit⟩

end
end BoseEinstein
