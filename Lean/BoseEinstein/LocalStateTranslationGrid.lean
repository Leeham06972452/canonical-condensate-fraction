import BoseEinstein.LocalStateTranslation
import BoseEinstein.LocalNumberTailFockGrid

/-!
# Stationary multiple-occupation expectations in translated cells
-/

namespace BoseEinstein

open Set MeasureTheory

noncomputable section

theorem SectorSpectralTrial.localGridMultipleCountMean_eq_of_translation {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (h : s.translationInvariantSpatialMeans)
    (a a' : Fin 3 → ℝ) (l : ℝ)
    (ha : localHalfOpenCube a l ⊆ localHalfOpenCube 0 b.side.val)
    (ha' : localHalfOpenCube a' l ⊆ localHalfOpenCube 0 b.side.val) :
    s.localGridMultipleCountMean a l {0} = s.localGridMultipleCountMean a' l {0} := by
  let Q := localTorusPositionLift b.side ⁻¹' localHalfOpenCube a l
  let R := localTorusPositionLift b.side ⁻¹' localHalfOpenCube a' l
  let z := localTorusPositionProject b.side (a' - a)
  let f (X : Configuration b) : ℝ := localMultipleCount R X
  have hR : MeasurableSet R := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube _ _)
  have hBound : ∀ X, f X ≤ (b.particles : ℝ) := by
    intro X
    change (localMultipleCount R X : ℝ) ≤ _
    exact_mod_cast (localMultipleCount_le_labels R X).trans_eq (Fintype.card_fin b.particles)
  have hInv := h.1 z f (measurable_localMultipleCount_real hR)
    (fun X ↦ (Nat.cast_nonneg (localMultipleCount R X) : 0 ≤ f X)) ⟨b.particles, hBound⟩
  let e : Torus b.side ≃ᵐ Torus b.side := MeasurableEquiv.addRight z
  have hShift (X : Configuration b) : f (localStateConfigurationShift b z X) = localMultipleCount Q X := by
    have hImg : e.toEquiv '' Q = R := image_add_right_localTorusCell b.side a a' l ha ha'
    have hC := localMultipleCount_image_equiv e.toEquiv Q X
    rw [hImg] at hC
    exact congrArg (fun n : ℕ ↦ (n : ℝ)) hC
  have hOrigin (x : Fin 3 → ℝ) : localGridOrigin x l 0 = x := by
    funext j
    simp [localGridOrigin]
  simp only [SectorSpectralTrial.localGridMultipleCountMean, localTorusGridMultipleCountMean,
    Finset.sum_singleton, hOrigin]
  simp_rw [hShift] at hInv
  exact hInv

/-- Stationarity of the Fock position and gradient law supplies the cell-count identity
used in the local number-tail estimate. -/
theorem FockSpectralTrial.translationInvariantCellCounts_of_spatialMeans {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (h : s.translationInvariantSpatialMeans) :
    s.translationInvariantCellCounts := by
  intro a a' l ha ha'
  unfold FockSpectralTrial.localGridMultipleCountMean
  refine tsum_congr (fun n ↦ ?_)
  by_cases hn : 0 < s.numberWeight n
  · simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn,
      (s.sector n hn).localGridMultipleCountMean_eq_of_translation (h n hn) a a' l ha ha']
  · simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_right hn]

end
end BoseEinstein
