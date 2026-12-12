import BoseEinstein.CanonicalTerminalEligibleLowerTail
import BoseEinstein.CanonicalVacancyHalves
import BoseEinstein.ShortCycleOccupationIntegral

/-! Local number conservation from long-cycle occupation to phase-zero labels. -/

namespace BoseEinstein

open Classical MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

/-- Long-cycle occupation in a region, in units of one full time period. -/
def canonicalLongCycleProbeCount (b : Box) (T : Temperature) (D : Set (Torus b.side))
    (Q : ℕ) (p : CanonicalLoopSample b) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i ↦ Q < rootedCycleLength p.1 i),
    (branchProbeOccupation b D (canonicalLoopHalfPath b T false p) i +
      branchProbeOccupation b D (canonicalLoopHalfPath b T true p) i)) / 2

/-- A half branch spends positive time in `D` and ends outside `A`. -/
def canonicalProbeEscapingLabels (b : Box) (D A : Set (Torus b.side))
    (ω : ConfigurationPath b.particles b.side) : Finset (Fin b.particles) :=
  Finset.univ.filter fun i ↦ 0 < branchProbeOccupation b D ω i ∧ ω 1 i ∉ A

theorem measurableSet_canonicalProbeEscapingLabel (b : Box) {D A : Set (Torus b.side)}
    (hD : MeasurableSet D) (hA : MeasurableSet A) (i : Fin b.particles) :
    MeasurableSet {ω | i ∈ canonicalProbeEscapingLabels b D A ω} := by
  simp only [canonicalProbeEscapingLabels, Finset.mem_filter, Finset.mem_univ, true_and, ofPred_and]
  exact (measurableSet_lt measurable_const (measurable_branchProbeOccupation b hD i)).inter
    (((measurable_pi_apply i).comp (continuous_eval_const (1 : Time)).measurable) hA).compl

theorem branchProbeOccupation_le_one (b : Box) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    (ω : ConfigurationPath b.particles b.side) (i : Fin b.particles) :
    branchProbeOccupation b D ω i ≤ 1 := by
  let f (s : Time) := D.indicator (fun _ ↦ (1 : ℝ)) (ω s i)
  have hF : Measurable f := (measurable_const.indicator hD).comp
    ((continuous_apply i).comp ω.continuous).measurable
  have hBound (s : Time) : ‖f s‖ ≤ 1 := by by_cases h : ω s i ∈ D <;> simp [f, h]
  have hInt : Integrable f (volume : Measure Time) :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable (.of_forall hBound)
  refine (integral_mono hInt (integrable_const (1 : ℝ)) fun s ↦ ?_).trans_eq ?_
  · by_cases h : ω s i ∈ D <;> simp [f, h]
  · simp

private theorem rootedCycleLength_apply_eq (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (i : Fin b.particles) : rootedCycleLength σ (σ i) = rootedCycleLength σ i := by
  simp only [rootedCycleLength_eq_card_sameCycle, Equiv.Perm.sameCycle_apply_left]

private theorem sum_branchProbeOccupation_long_le_terminal_add_escape (b : Box)
    {D A : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) (p : CanonicalLoopSample b)
    (ω : ConfigurationPath b.particles b.side) (e : Equiv.Perm (Fin b.particles))
    (he : ∀ i, rootedCycleLength p.1 (e i) = rootedCycleLength p.1 i)
    (hEnd : ∀ i, ω 1 i = canonicalPhaseZeroPosition b (e i) p) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ Q < rootedCycleLength p.1 i), branchProbeOccupation b D ω i) ≤
      (canonicalTerminalLongLabels b A Q p).card + (canonicalProbeEscapingLabels b D A ω).card := by
  let L (i : Fin b.particles) := Q < rootedCycleLength p.1 i
  let S := canonicalTerminalLongLabels b A Q p
  let B := canonicalProbeEscapingLabels b D A ω
  let f (i : Fin b.particles) : ℝ := if i ∈ S then 1 else 0
  let g (i : Fin b.particles) : ℝ := if i ∈ B then 1 else 0
  have hSum (i : Fin b.particles) :
      (if L i then branchProbeOccupation b D ω i else 0) ≤ f (e i) + g i := by
    by_cases hL : L i
    · by_cases hA : ω 1 i ∈ A
      · have hS : e i ∈ S := by
          simpa [S, canonicalTerminalLongLabels, he i, ← hEnd i, L] using And.intro hA hL
        rw [ite_eq_left hL]
        exact (branchProbeOccupation_le_one b hD ω i).trans (by simp [f, g, hS, ite_nonneg])
      · by_cases hPos : 0 < branchProbeOccupation b D ω i
        · have hB : i ∈ B := by simp [B, canonicalProbeEscapingLabels, hPos, hA]
          rw [ite_eq_left hL]
          exact (branchProbeOccupation_le_one b hD ω i).trans (by simp [f, g, hB, ite_nonneg])
        · exact (by simp [hL, le_of_not_gt hPos] : (if L i then branchProbeOccupation b D ω i else 0) ≤ 0).trans
            (add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl))
    · simp only [ite_eq_right hL]
      exact add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl)
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ i, (f (e i) + g i) := Finset.sum_le_sum fun i _ ↦ hSum i
    _ = _ := by rw [Finset.sum_add_distrib, Equiv.sum_comp e f]; simp [f, g, S, B]

/-- Each of the two halves charges one terminal label for an occupied
long-cycle leg, unless that half escapes the outer region. The permutation
at the second terminal cut is accounted for by reindexing. -/
theorem canonicalLongCycleProbeCount_le_terminal_add_escape_ae (b : Box) (v : Interaction)
    (T : Temperature) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    (A : Set (Torus b.side)) (Q : ℕ) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T,
      canonicalLongCycleProbeCount b T D Q p ≤ (canonicalTerminalLongLabels b A Q p).card +
        (((canonicalProbeEscapingLabels b D A (canonicalLoopHalfPath b T false p)).card : ℝ) +
          (canonicalProbeEscapingLabels b D A (canonicalLoopHalfPath b T true p)).card) / 2 := by
  filter_upwards [canonicalLoopHalfPath_endpoints_ae b v T false,
    canonicalLoopHalfPath_endpoints_ae b v T true] with p hFirst hSecond
  have hFirst' (i : Fin b.particles) :
      canonicalLoopHalfPath b T false p 1 i = canonicalPhaseZeroPosition b i p := by
    exact congrFun (congrArg Prod.snd hFirst) i
  have hSecond' (i : Fin b.particles) :
      canonicalLoopHalfPath b T true p 1 i = canonicalPhaseZeroPosition b (p.1 i) p := by
    change (pathEndpoints b (canonicalLoopHalfPath b T true p)).2 i = _
    rw [hSecond]
    simp only [ite_true, relabelConfiguration_apply]
    rfl
  have h₁ := sum_branchProbeOccupation_long_le_terminal_add_escape b (A := A) hD Q p
    (canonicalLoopHalfPath b T false p) (Equiv.refl _) (fun _ ↦ rfl) hFirst'
  have h₂ := sum_branchProbeOccupation_long_le_terminal_add_escape b (A := A) hD Q p
    (canonicalLoopHalfPath b T true p) p.1 (rootedCycleLength_apply_eq b p.1) hSecond'
  unfold canonicalLongCycleProbeCount
  rw [Finset.sum_add_distrib]
  linarith

/-- Escaping a larger region after visiting its buffered interior requires
a half-path displacement exceeding the clearance. -/
theorem canonicalProbeEscapingLabel_has_longMove (b : Box) {D A : Set (Torus b.side)}
    {R : ℝ}
    (hClearance : ∀ x ∈ D, ∀ y ∉ A, R < torusDistance b.side x y)
    (ω : ConfigurationPath b.particles b.side) {i : Fin b.particles}
    (hi : i ∈ canonicalProbeEscapingLabels b D A ω) :
    ∃ u : Time, ω u i ∈ D ∧ R < torusDistance b.side (ω u i) (ω 1 i) := by
  obtain ⟨hPos, hEnd⟩ := (Finset.mem_filter.mp hi).2
  by_contra hNo
  have hEmpty (u : Time) : ω u i ∉ D := fun hu ↦ hNo ⟨u, hu, hClearance _ hu _ hEnd⟩
  have hZero : branchProbeOccupation b D ω i = 0 := by
    unfold branchProbeOccupation
    simp [hEmpty]
  exact hPos.ne' hZero

end
end BoseEinstein
