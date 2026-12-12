import BoseEinstein.CanonicalWholePeriodMarkDiameterTail
import OAI.Analysis.HardSphere.Cutoffs.PathLift

/-! The projected whole-period test detects the lifted cutoff below half a side. -/

namespace BoseEinstein

open Classical Filter MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open MarkedSegment

/- Each elementary closed interval maps to its place on the full segment.
The fibers of this quotient identify only neighboring ends. -/
private theorem exists_wholePeriodChronologicalPath (L : SideLength) (k : ℕ)
    (pieces : Fin (2 * halfPieces k) → ConfigurationPath 1 L)
    (hAdjacent : ∀ (n : ℕ) (h : n + 1 < 2 * halfPieces k),
      pieces ⟨n, by omega⟩ 1 = pieces ⟨n + 1, h⟩ 0) :
    ∃ γ : ConfigurationPath 1 L, ∀ n s, γ (wholePeriodSegmentPieceTime k n s) = pieces n s := by
  let N := 2 * halfPieces k
  let _ : TopologicalSpace (Fin N) := ⊥
  let _ : DiscreteTopology (Fin N) := ⟨rfl⟩
  let clock (q : Fin N × Time) : Time := wholePeriodSegmentPieceTime k q.1 q.2
  have hClock : Continuous clock := continuous_prod_of_discrete_left.mpr fun n ↦ by
    apply Continuous.subtype_mk
    change Continuous (fun x : Time ↦ ((n.val : ℝ) + (x : ℝ)) / (2 * (halfPieces k : ℝ)))
    exact (continuous_const.add continuous_subtype_val).div_const _
  have hSurj : Function.Surjective clock := by
    intro s
    obtain ⟨n, u, hu⟩ := wholePeriodSegmentPieceTime_surjective k s
    exact ⟨(n, u), hu⟩
  let g : C(Fin N × Time, Configuration (⟨1, L⟩ : Box)) := ⟨fun q ↦ pieces q.1 q.2,
    continuous_prod_of_discrete_left.mpr fun n ↦ (pieces n).continuous⟩
  have hClockDenom : 0 < 2 * (halfPieces k : ℝ) := by unfold halfPieces; positivity
  have hOrdered (n m : Fin N) (s u : Time) (hle : n.val ≤ m.val)
      (ht : clock (n, s) = clock (m, u)) : pieces n s = pieces m u := by
    have ht' := congrArg (fun v : Time ↦ (v : ℝ)) ht
    change ((n.val : ℝ) + (s : ℝ)) / (2 * (halfPieces k : ℝ)) =
      ((m.val : ℝ) + (u : ℝ)) / (2 * (halfPieces k : ℝ)) at ht'
    have hTime : (n.val : ℝ) + (s : ℝ) = (m.val : ℝ) + (u : ℝ) :=
      (div_left_inj' hClockDenom.ne').mp ht'
    by_cases he : n.val = m.val
    · obtain rfl : n = m := Fin.ext he
      obtain rfl : s = u := Subtype.ext (by linarith)
      rfl
    have h := m.isLt
    have hlt : (n.val : ℝ) + 1 ≤ (m.val : ℝ) := by
      exact_mod_cast (show n.val + 1 ≤ m.val by omega)
    have hn : m.val = n.val + 1 := by
      exact_mod_cast (show (m.val : ℝ) = (n.val : ℝ) + 1 by linarith [s.property.2, u.property.1])
    have hOne : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith [s.property.2, u.property.1])
    have hZero : u = 0 := Subtype.ext (by change (u : ℝ) = 0; linarith [s.property.2, u.property.1])
    rw [hOne, hZero]
    have hNext : n.val + 1 < 2 * halfPieces k := hn ▸ h
    have hm : m = ⟨n.val + 1, hNext⟩ := Fin.ext hn
    exact (hAdjacent n.val hNext).trans (by rw [hm])
  have hFactors : Function.FactorsThrough g clock := by
    intro x y hxy
    rcases x with ⟨n, s⟩
    rcases y with ⟨m, u⟩
    rcases le_total n.val m.val with h | h
    · exact hOrdered n m s u h hxy
    · exact (hOrdered m n u s h hxy.symm).symm
  let clockMap : C(Fin N × Time, Time) := ⟨clock, hClock⟩
  have quotient : Topology.IsQuotientMap clockMap := hClock.isClosedMap.isQuotientMap hClock hSurj
  refine ⟨quotient.lift g hFactors, fun n s ↦ ?_⟩
  exact congrArg (fun f : C(Fin N × Time, Configuration (⟨1, L⟩ : Box)) ↦ f (n, s))
    (quotient.lift_comp g hFactors)

/-- The canonical endpoints join in chronological order, so the original
elementary half paths form one continuous segment on the full clock. -/
theorem exists_canonicalWholePeriodChronologicalPath_ae (b : Box) (v : Interaction)
    (T : Temperature) (k : ℕ) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T, ∀ i : Fin b.particles,
      ∃ γ : ConfigurationPath 1 b.side, ∀ n s, γ (wholePeriodSegmentPieceTime k n s) 0 =
        canonicalWholePeriodChronologicalPiece b T k i p n s := by
  filter_upwards [canonicalLoopHalfPath_endpoints_ae b v T false,
    canonicalLoopHalfPath_endpoints_ae b v T true] with p hFalse hTrue i
  have hF₀ (j : Fin b.particles) : canonicalLoopHalfPath b T false p 0 j = p.2.1.1 j :=
    congrFun (congrArg Prod.fst hFalse) j
  have hF₁ (j : Fin b.particles) : canonicalLoopHalfPath b T false p 1 j = p.2.1.2 j :=
    congrFun (congrArg Prod.snd hFalse) j
  have hT₀ (j : Fin b.particles) : canonicalLoopHalfPath b T true p 0 j = p.2.1.1 j :=
    congrFun (congrArg Prod.fst hTrue) j
  have hT₁ (j : Fin b.particles) : canonicalLoopHalfPath b T true p 1 j = p.2.1.2 (p.1 j) := by
    simpa [pathEndpoints] using congrFun (congrArg Prod.snd hTrue) j
  have hAdjacent (n : ℕ) (hn : n + 1 < 2 * halfPieces k) :
      canonicalWholePeriodMarkPieces b T k i p ⟨n, by omega⟩ 1 =
        canonicalWholePeriodMarkPieces b T k i p ⟨n + 1, hn⟩ 0 := by
    have hEdge := congrArg Prod.snd (originalWholePeriodEdge_wholePeriodPieceSlot p.1 k i n)
    rcases hSlot : wholePeriodPieceSlot p.1 k i n with ⟨phase, j⟩
    funext a
    change canonicalWholePeriodChronologicalPiece b T k i p ⟨n, by omega⟩ 1 =
      canonicalWholePeriodChronologicalPiece b T k i p ⟨n + 1, hn⟩ 0
    cases phase
    · have hNext : wholePeriodPieceSlot p.1 k i (n + 1) = (true, p.1 j) := by
        simpa [hSlot, originalWholePeriodEdge, wholePeriodHalfStep] using hEdge.symm
      simpa [canonicalWholePeriodChronologicalPiece, hSlot, hNext] using
        (hT₁ j).trans (hF₁ (p.1 j)).symm
    · have hNext : wholePeriodPieceSlot p.1 k i (n + 1) = (false, j) := by
        simpa [hSlot, originalWholePeriodEdge, wholePeriodHalfStep] using hEdge.symm
      simpa [canonicalWholePeriodChronologicalPiece, hSlot, hNext] using
        (hF₀ j).trans (hT₀ j).symm
  obtain ⟨γ, hγ⟩ := exists_wholePeriodChronologicalPath b.side k
    (canonicalWholePeriodMarkPieces b T k i p) hAdjacent
  exact ⟨γ, fun n s ↦ congrFun (hγ n s) 0⟩

/-- Every continuous lift of the full chronological window passes the
same short-diameter test as the recorded canonical window when the
cutoff is below half of the box side. -/
theorem canonicalWholePeriodDiameterFail_iff_lifted_of_chronological (b : Box) (T : Temperature)
    (k : ℕ) {R : ℝ} (hR₀ : 0 ≤ R) (hR : R < b.side.val / 2)
    (i : Fin b.particles) (p : CanonicalLoopSample b) (γ : ConfigurationPath 1 b.side)
    (hRead : ∀ n s, γ (wholePeriodSegmentPieceTime k n s) 0 =
      canonicalWholePeriodChronologicalPiece b T k i p n s)
    {ζ : EuclideanPath} (hLift : IsPathLift γ ζ) :
    canonicalWholePeriodDiameterFail b T k R i p ↔ R < liftedDiameter 0 1 ζ := by
  have hTime (s : Time) : intervalTime 0 1 s = s := by
    apply Subtype.ext
    simp [intervalTime]
  have hSmall := interval_small_iff_lifted_small hLift (0 : Time) 1 hR
  rw [canonicalWholePeriodDiameterFail_iff_chronological]
  simp only [← hRead]
  constructor
  · rintro ⟨n, m, s, u, h⟩
    apply lt_of_not_ge
    intro hLifted
    have hProj := hSmall.mpr hLifted
    have hBound := intervalDistance_le 0 1 (wholePeriodSegmentPieceTime k n s)
      (wholePeriodSegmentPieceTime k m u) γ
    rw [hTime, hTime] at hBound
    exact (hBound.trans hProj).not_gt h
  · intro hLifted
    by_contra hProj
    have hBound : intervalDiameter 0 1 γ ≤ R := by
      apply intervalDiameter_le 0 1 γ hR₀
      intro s u
      rw [hTime, hTime]
      obtain ⟨n, s', rfl⟩ := wholePeriodSegmentPieceTime_surjective k s
      obtain ⟨m, u', rfl⟩ := wholePeriodSegmentPieceTime_surjective k u
      exact le_of_not_gt (fun h ↦ hProj ⟨n, m, s', u', h⟩)
    exact (hSmall.mp hBound).not_gt hLifted

/-- The lift need not be included in the observed canonical data. Any
continuous chronological realization has a lift that verifies the test. -/
theorem exists_liftedCanonicalWholePeriodDiameterFail_iff (b : Box) (T : Temperature)
    (k : ℕ) {R : ℝ} (hR₀ : 0 ≤ R) (hR : R < b.side.val / 2)
    (i : Fin b.particles) (p : CanonicalLoopSample b) (γ : ConfigurationPath 1 b.side)
    (hRead : ∀ n s, γ (wholePeriodSegmentPieceTime k n s) 0 =
      canonicalWholePeriodChronologicalPiece b T k i p n s) :
    ∃ ζ : EuclideanPath, IsPathLift γ ζ ∧
      (canonicalWholePeriodDiameterFail b T k R i p ↔ R < liftedDiameter 0 1 ζ) := by
  obtain ⟨ζ, hζ⟩ := exists_pathLift γ
  exact ⟨ζ, hζ, canonicalWholePeriodDiameterFail_iff_lifted_of_chronological b T k hR₀ hR i p γ hRead hζ⟩

/-- For almost every physical loop the diameter filter at every mark
is exactly the cutoff on a continuous lift of its chronological window. -/
theorem exists_liftedCanonicalWholePeriodDiameterFail_iff_ae (b : Box) (v : Interaction)
    (T : Temperature) (k : ℕ) {R : ℝ} (hR₀ : 0 ≤ R) (hR : R < b.side.val / 2) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T, ∀ i : Fin b.particles,
      ∃ (γ : ConfigurationPath 1 b.side) (ζ : EuclideanPath),
        (∀ n s, γ (wholePeriodSegmentPieceTime k n s) 0 =
          canonicalWholePeriodChronologicalPiece b T k i p n s) ∧ IsPathLift γ ζ ∧
        (canonicalWholePeriodDiameterFail b T k R i p ↔ R < liftedDiameter 0 1 ζ) := by
  filter_upwards [exists_canonicalWholePeriodChronologicalPath_ae b v T k] with p hp i
  obtain ⟨γ, hγ⟩ := hp i
  obtain ⟨ζ, hζ, hEq⟩ := exists_liftedCanonicalWholePeriodDiameterFail_iff b T k hR₀ hR i p γ hγ
  exact ⟨γ, ζ, hγ, hζ, hEq⟩

end BoseEinstein
