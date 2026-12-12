import BoseEinstein.SparseProbeWarmDirectBathUnion
import BoseEinstein.SparseProbeWarmSurvivalBathOnly

/-! Integrate the warm bath union bound over the actual uniform new root. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

theorem measurableSet_sparseWholePeriodBathBad (R : ℝ) : MeasurableSet (s.sparseWholePeriodBathBad R) := by
  classical
  let Z := Bool × Fin b.particles
  let A (q w : Z) : Set s.PriorSample :=
    if q.1 = w.1 ∧ q ∉ s.Exterior ∧ w ∈ s.Exterior then
      (fun p ↦ ((s.reconstruct p).2 q, (s.reconstruct p).2 w)) ⁻¹' sparseProbeBinContact b.side R
    else ∅
  have hA (q w : Z) : MeasurableSet (A q w) := by
    unfold A
    split
    · exact (((measurable_pi_apply q).comp s.measurable_reconstruct.snd).prodMk
      ((measurable_pi_apply w).comp s.measurable_reconstruct.snd)) (measurableSet_sparseProbeBinContact b.side R)
    · exact MeasurableSet.empty
  have hEq : s.sparseWholePeriodBathBad R = ⋃ q, ⋃ w, A q w := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, w, hPhase, hq, hw, t, ht⟩
      refine ⟨q, w, ?_⟩
      have hA' : A q w = _ := ite_eq_left (show q.1 = w.1 ∧ q ∉ s.Exterior ∧ w ∈ s.Exterior from ⟨hPhase, hq, hw⟩)
      rw [hA']
      exact ⟨t, ht⟩
    · rintro ⟨q, w, hHit⟩
      by_cases h : q.1 = w.1 ∧ q ∉ s.Exterior ∧ w ∈ s.Exterior
      · have hA' : A q w = _ := ite_eq_left h
        rw [hA'] at hHit
        exact ⟨q, w, h.1, h.2.1, h.2.2, hHit⟩
      · have hA' : A q w = ∅ := ite_eq_right h
        rw [hA'] at hHit
        exact (Set.notMem_empty p hHit).elim
  rw [hEq]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion (hA q)

/-- The bath loss in the actual uniform-root direct proposal is bounded
by the root average of its exact physical bin contact sum. -/
theorem sparseWholePeriodDirectBathBad_le_integrated_binContactSum [Subsingleton s.Active] (root : s.Active)
    (T : Temperature) (old : CanonicalLoopSample b)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
    (hOld : ξ = (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
      (Equiv.refl _) old.1 old.2).2).2)
    (D : Set (Torus b.side)) (R : ℝ) {m : ℕ} (hm : 0 < m) :
    let y (x : Torus b.side) (d : Fin 2) := s.sparseWholePeriodCenteredEnd root z d x
    let P := s.sparseWholePeriodDirectSample root z ξ (fun x ↦ y x 0) (fun x ↦ y x 1)
    staticProbeRootDirectProposal b D (P ⁻¹' s.sparseWholePeriodBathBad R) ≤
      ∫⁻ x in D, ∑ a : SparseWarmPiece s, ∑ j : Fin m, ∫⁻ γ, ∑ i : Fin b.particles,
        (sparseProbeBinContact b.side R).indicator 1
          (γ, sparseProbeBathBin b T (!(sparseWarmPieceSlot s root a).1) (sparseProbePhaseMeshTime m j.castSucc)
            (sparseProbePhaseMeshBathSuffix j) i old)
        ∂Bridge.law.map (s.sparseWholePeriodDirectBathBinPath root z (y x) a j) := by
  intro y P
  have hP : Measurable P := s.measurable_sparseWholePeriodDirectSample root z ξ
    (s.measurable_sparseWholePeriodCenteredEnd root z 0) (s.measurable_sparseWholePeriodCenteredEnd root z 1)
  change (((volume : Measure (Torus b.side)).restrict D).prod (Bridge.law.prod Bridge.law))
    (P ⁻¹' s.sparseWholePeriodBathBad R) ≤ _
  rw [Measure.prod_apply (hP (s.measurableSet_sparseWholePeriodBathBad R))]
  refine lintegral_mono fun x ↦ ?_
  exact s.sparseWholePeriodDirectBathBad_le_binContactSum root T old z ξ hOld x (y x) R hm

end
end BoseEinstein.OpenArmWholePeriodStitch
