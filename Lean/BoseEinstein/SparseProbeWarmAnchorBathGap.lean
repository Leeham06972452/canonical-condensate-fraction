import BoseEinstein.SparseProbeWarmAnchorBathIsolation

/-! The anchor filtering test gives the physical initial bath gap. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

/-- Either physical bath half starts at the old midpoint configuration. -/
theorem sparseProbeBathBin_midpoint_zero (b : Box) (T : Temperature) (branch : Bool)
    (d : Time) (old : CanonicalLoopSample b) (i : Fin b.particles)
    (hMid : (pathEndpoints b (canonicalLoopHalfPath b T branch old)).1 = old.2.1.1) :
    sparseProbeBathBin b T branch 0 d i old 0 0 = old.2.1.1 i := by
  change canonicalLoopHalfPath b T branch old (suffixTime 0 (prefixTime d 0)) i = _
  have hTime : suffixTime 0 (prefixTime d 0) = 0 := by
    apply Subtype.ext
    change (0 : ℝ) + (1 - 0) * ((d : ℝ) * 0) = 0
    ring
  rw [hTime]
  exact congrFun hMid i

/-- On the initial bin in the old bath phase adjacent to a retained
anchor, every remaining old trajectory starts beyond the isolation radius. -/
theorem sparseWholePeriod_anchorBath_start_gap {C : Type*} (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) (d : Fin 2) (duration : Time)
    (R : ℝ) (cell : C → Set (Torus b.side)) (M : ℕ) (roots : Finset (Fin b.particles))
    (hRetained : root ∈ sparseProbeGoodRoots roots (fun _ ↦ old.2.1.1)
      (fun e ↦ sparseProbeWarmAnchorLabel b k e old) cell
      {p | torusDistance b.side p.1 p.2 ≤ R} M)
    (hMid : (pathEndpoints b (canonicalLoopHalfPath b T (!(decide (d = 1))) old)).1 = old.2.1.1)
    (i : Fin b.particles)
    (hExterior : (decide (d = 1), i) ∈ (sparseWholePeriodStitch b T k old.1 root hLong).Exterior) :
    R < torusDistance b.side (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old root))
      (sparseProbeBathBin b T (!(decide (d = 1))) 0 duration i old 0 0) := by
  rw [sparseProbeBathBin_midpoint_zero _ _ _ _ _ _ hMid]
  have hPass := (mem_sparseProbeGoodRoots.mp hRetained).2 d
  have hNe := sparseWholePeriod_anchorBath_label_ne b T k old root hLong d i hExterior
  exact lt_of_not_ge (hPass.2 i hNe)

end
end BoseEinstein
