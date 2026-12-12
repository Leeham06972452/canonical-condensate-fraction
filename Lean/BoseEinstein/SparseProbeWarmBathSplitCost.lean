import BoseEinstein.SparseProbeWarmBathSplit
import BoseEinstein.SparseProbeInitialRetainedBathMean
import BoseEinstein.SparseProbeWarmIntegratedBathUnion

/-! Charge each actual bath rejection to one initial or bulk contact. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private SparseWarmPiece sparseWarmPieceSlot sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Charge an anchor prefix once if it touches any eligible exterior path. -/
def sparseWholePeriodDirectBathPrefixCost [Subsingleton s.Active] (a : s.Active)
    (T : Temperature) (old : CanonicalLoopSample b) (z : s.RootRemovedExposed a → Torus b.side)
    (y : Fin 2 → Point) (R : ℝ) (cutoff : Time) (d : Fin 2) (β : Bridge.Noise) : ℝ≥0∞ :=
  sparseProbeInitialRetainedBathCost b.side R (s.sparseWholePeriodDirectBathPrefix a z y d cutoff β)
    (fun i : Fin b.particles ↦ sparseProbeBathBin b T (!(decide (d = 1))) 0 cutoff i old)
    (fun i ↦ (decide (d = 1), i) ∈ s.Exterior)

/-- Count all old contacts in an eligible microscopic bulk bin. -/
def sparseWholePeriodDirectBathBulkCost [Subsingleton s.Active] (a : s.Active)
    (T : Temperature) (old : CanonicalLoopSample b) (z : s.RootRemovedExposed a → Torus b.side)
    (y : Fin 2 → Point) (R buffer : ℝ) (p : SparseWarmPiece s) {m : ℕ} (j : Fin m) (β : Bridge.Noise) : ℝ≥0∞ :=
  if buffer < s.sparseWholePeriodDirectBathBinStart a p j then
    ∑ i : Fin b.particles, (sparseProbeBinContact b.side R).indicator 1
      (s.sparseWholePeriodDirectBathBinPath a z y p j β,
        sparseProbeBathBin b T (!(sparseWarmPieceSlot s a p).1) (sparseProbePhaseMeshTime m j.castSucc)
          (sparseProbePhaseMeshBathSuffix j) i old)
  else 0

end
end BoseEinstein.OpenArmWholePeriodStitch

namespace BoseEinstein

open Set MarkedSegment MeasureTheory OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking
open scoped ENNReal
open private SparseWarmPiece sparseWarmPieceSlot sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

/-- The rejection indicator is bounded by the two initial indicators
and the sum of microscopic bulk contact counts. -/
theorem sparseWholePeriodDirectBathBad_indicator_le_prefix_add_bulk (b : Box) (T : Temperature) (k : ℕ)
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
    (s.sparseWholePeriodBathBad R).indicator (fun _ ↦ (1 : ℝ≥0∞))
      (s.sparseWholePeriodDirectSample a z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β)) ≤
      (∑ d : Fin 2, s.sparseWholePeriodDirectBathPrefixCost a T old z y R cutoff d (sparseWarmDirectNoise β d)) +
      ∑ p : SparseWarmPiece s, ∑ j : Fin m,
        s.sparseWholePeriodDirectBathBulkCost a T old z y R buffer p j (sparseWarmDirectNoise β p.1) := by
  intro s a m hMesh hBuffer hCutTime z x y β ξ
  classical
  by_cases hBad : s.sparseWholePeriodDirectSample a z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈
    s.sparseWholePeriodBathBad R
  · rw [indicator_of_mem hBad]
    rcases sparseWholePeriodDirectBathBad_prefix_or_bulk b T k old root hLong hu cutoff hCutoff R
      hMesh hBuffer hCutTime z x y β hBad with hPrefix | hBulk
    · obtain ⟨d, i, hi, hHit⟩ := hPrefix
      have hOne : s.sparseWholePeriodDirectBathPrefixCost a T old z y R cutoff d (sparseWarmDirectNoise β d) = 1 := by
        unfold sparseWholePeriodDirectBathPrefixCost sparseProbeInitialRetainedBathCost
        exact ite_eq_left ⟨i, hi, hHit⟩
      apply le_add_of_le_left
      rw [← hOne]
      exact Finset.single_le_sum (f := fun d ↦ s.sparseWholePeriodDirectBathPrefixCost a T old z y R cutoff d
        (sparseWarmDirectNoise β d)) (fun _ _ ↦ bot_le) (Finset.mem_univ d)
    · obtain ⟨p, j, i, hTime, hHit⟩ := hBulk
      have hOne : 1 ≤ s.sparseWholePeriodDirectBathBulkCost a T old z y R buffer p j (sparseWarmDirectNoise β p.1) := by
        unfold sparseWholePeriodDirectBathBulkCost
        rw [ite_eq_left hTime]
        let F (h : Fin b.particles) : ℝ≥0∞ := (sparseProbeBinContact b.side R).indicator 1
          (s.sparseWholePeriodDirectBathBinPath a z y p j (sparseWarmDirectNoise β p.1),
            sparseProbeBathBin b T (!(sparseWarmPieceSlot s a p).1) (sparseProbePhaseMeshTime m j.castSucc)
              (sparseProbePhaseMeshBathSuffix j) h old)
        have hF : F i = 1 := indicator_of_mem hHit _
        change 1 ≤ ∑ h, F h
        rw [← hF]
        exact Finset.single_le_sum (f := F) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      apply le_add_of_le_right
      refine hOne.trans ((Finset.single_le_sum (f := fun j : Fin m ↦
        s.sparseWholePeriodDirectBathBulkCost a T old z y R buffer p j (sparseWarmDirectNoise β p.1))
        (fun _ _ ↦ bot_le) (Finset.mem_univ j)).trans ?_)
      exact Finset.single_le_sum (f := fun p : SparseWarmPiece s ↦ ∑ j : Fin m,
        s.sparseWholePeriodDirectBathBulkCost a T old z y R buffer p j (sparseWarmDirectNoise β p.1))
        (fun _ _ ↦ bot_le) (Finset.mem_univ p)
  · rw [indicator_of_notMem hBad]
    exact bot_le

end
end BoseEinstein
