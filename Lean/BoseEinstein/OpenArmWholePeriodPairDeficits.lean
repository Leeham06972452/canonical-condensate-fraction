import BoseEinstein.OpenArmWholePeriodSurvivorClocks
import BoseEinstein.OpenArmOrientedPairAggregation

/-! # Exact mutual deficits of the canonical whole-period slice -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal BigOperators Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)

abbrev PhysicalComparison (b : Box) := Bool × OpenArmCutComparison (b := b) (fun _ ↦ Unit)

abbrev MutualEdge := Sym2 (RemainingArm F)

private def comparisonLeft (c : PhysicalComparison b) : Bool × Fin b.particles := (c.1, c.2.1)
private def comparisonRight (c : PhysicalComparison b) : Bool × Fin b.particles := (c.1, c.2.2.1.val)

private def comparisonClass (c : PhysicalComparison b) : Unit ⊕ (RemainingArm F ⊕ s.MutualEdge F) :=
  (s.physicalFreezeHalfPieces F c.1).comparisonOwner c.2

/-- All actual elementary comparisons assigned to the pair, including
the distinct contributions from the two physical half-periods. -/
def freezeMutualComparisons (e : s.MutualEdge F) : Finset (PhysicalComparison b) :=
  Finset.univ.filter fun c ↦ s.comparisonClass F c = .inr (.inr e)

private theorem comparison_owners_of_mem (e : s.MutualEdge F) (c : PhysicalComparison b)
    (hc : c ∈ s.freezeMutualComparisons F e) :
    ∃ j l : RemainingArm F,
      (s.physicalFreezeHalfPieces F c.1).owner c.2.1 () = some j ∧
      (s.physicalFreezeHalfPieces F c.1).owner c.2.2.1.val () = some l ∧ j ≠ l ∧ s(j,l) = e := by
  have h : (s.physicalFreezeHalfPieces F c.1).comparisonOwner c.2 = .inr (.inr e) := (Finset.mem_filter.mp hc).2
  unfold PhysicalPieces.comparisonOwner at h
  rw [show c.2.2.2.1 = () from Subsingleton.elim _ _, show c.2.2.2.2 = () from Subsingleton.elim _ _] at h
  generalize (s.physicalFreezeHalfPieces F c.1).owner c.2.1 () = a at h ⊢
  generalize (s.physicalFreezeHalfPieces F c.1).owner c.2.2.1.val () = b at h ⊢
  rcases a with _ | j <;> rcases b with _ | l
  · cases h
  · cases h
  · cases h
  · by_cases he : j = l
    · simp only [openArmCutComparisonOwner, he, ite_true, Sum.inr.injEq] at h
      cases h
    · exact ⟨j, l, rfl, rfl, he, by simpa only [openArmCutComparisonOwner, he, ite_false, Sum.inr.injEq] using h⟩

private def wholeInterval : OpenArmCutInterval := ⟨0, 1, zero_lt_one⟩

def freezeOrientedComparison (first : RemainingArm F) (c : PhysicalComparison b) : OpenArmOrientedComparison where
  times := wholeInterval.comparisonTimes wholeInterval s.halfTime.val
  firstClock := s.freezeSlotClock (comparisonLeft c)
  secondClock := s.freezeSlotClock (comparisonRight c)
  swapped := decide ((s.physicalFreezeHalfPieces F c.1).owner c.2.1 () ≠ some first)
  finite_phase := inferInstanceAs (IsFiniteMeasure (wholeInterval.phase wholeInterval s.halfTime.val))

/-- The exact combined clock measure and closed contact slices for one
pair of surviving anchor-to-mark lifts. -/
def freezeMutualTimes (e : s.MutualEdge F) : OpenArmComparisonTimes :=
  openArmAggregateComparisonTimes (s.freezeMutualComparisons F e) (s.freezeOrientedComparison F e.out.1)

theorem freezeMutualTimes_phase_ae_overlap_zero (e : s.MutualEdge F) :
    ∀ᵐ p ∂(s.freezeMutualTimes F e).phase, p ∈ (s.freezeMutualTimes F e).overlap 0 := by
  let C := s.freezeMutualComparisons F e
  let clock := s.freezeOrientedComparison F e.out.1
  change ∀ᵐ p ∂∑ c ∈ C, (clock c).mappedPhase, p ∈ ⋃ c ∈ C, (clock c).imageOverlap 0
  rw [ae_finsetSum_measure_iff]
  intro c hc
  have hLocal : ∀ᵐ p ∂(clock c).mappedPhase, p ∈ (clock c).imageOverlap 0 :=
    (ae_map_iff (clock c).continuous_clockPair.measurable.aemeasurable ((clock c).isClosed_imageOverlap 0).measurableSet).mpr
      ((wholeInterval.phase_ae_overlap_zero wholeInterval s.halfTime.val).mono (fun _ hp ↦ mem_image_of_mem _ hp))
  exact hLocal.mono fun p hp ↦ mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, hp⟩⟩

private def freezeMutualFirst (e : s.MutualEdge F) : e.toFinset :=
  ⟨e.out.1, Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)⟩

private def freezeMutualSecond (e : s.MutualEdge F) : e.toFinset :=
  ⟨e.out.2, Sym2.mem_toFinset.mpr (Sym2.out_snd_mem e)⟩

/-- The genuine deficit of the canonical whole-period pair, on exactly
the two lifted coordinates needed to evaluate it. -/
def freezeMutualDeficit (v : Interaction) (e : s.MutualEdge F) (u : e.toFinset → s.FreezeArm) : ℝ :=
  let T := s.freezeMutualTimes F e
  openArmCanonicalPairDeficit b.side v T.overlap T.phase
    (openArmPinnedSamplePath b.side s.armDuration.val (u (s.freezeMutualFirst F e)).2,
      openArmPinnedSamplePath b.side s.armDuration.val (u (s.freezeMutualSecond F e)).2)

theorem measurable_freezeMutualDeficit (v : Interaction) (e : s.MutualEdge F) : Measurable (s.freezeMutualDeficit F v e) := by
  let T := s.freezeMutualTimes F e
  have := T.sfinite_phase
  have hPath := measurable_openArmPinnedSamplePath b.side s.armDuration.val
  exact (measurable_openArmCanonicalPairDeficit b.side v T.closed_overlap T.phase).comp
    ((hPath.comp (measurable_pi_apply (s.freezeMutualFirst F e)).snd).prodMk
      (hPath.comp (measurable_pi_apply (s.freezeMutualSecond F e)).snd))

theorem freezeMutualDeficit_mem_Icc (v : Interaction) (e : s.MutualEdge F) (u : e.toFinset → s.FreezeArm) :
    s.freezeMutualDeficit F v e u ∈ Icc (0 : ℝ) 1 := openArmCanonicalPairDeficit_mem_Icc ..

set_option maxHeartbeats 1000000 in
theorem freezeHalfFactors_mutual_eq_complement (v : Interaction) (e : s.MutualEdge F)
    (z : s.FreezeExterior × (FrozenArm F → s.FreezeArm)) (u : RemainingArm F → s.FreezeArm) :
    s.freezeHalfFactor F true v (.inr (.inr e)) z u * s.freezeHalfFactor F false v (.inr (.inr e)) z u =
      ENNReal.ofReal (1 - s.freezeMutualDeficit F v e (fun j ↦ u j.val)) := by
  let C := s.freezeMutualComparisons F e
  let clock := s.freezeOrientedComparison F e.out.1
  let γ (j : RemainingArm F) := openArmPinnedSamplePath b.side s.armDuration.val (u j).2
  let T := s.freezeMutualTimes F e
  let w (c : PhysicalComparison b) :=
    (s.physicalFreezeHalfPieces F c.1).comparison subperiodArmInterval v s.halfTime.val c.2 z u
  have hProd : s.freezeHalfFactor F true v (.inr (.inr e)) z u * s.freezeHalfFactor F false v (.inr (.inr e)) z u =
      ∏ c ∈ C, w c := by
    unfold C freezeMutualComparisons
    rw [Finset.prod_filter, Fintype.prod_prod_type, Fintype.prod_bool]
    simp only [freezeHalfFactor, PhysicalPieces.factor, comparisonClass, w]
    congr 1 <;> congr 1
    all_goals first
      | exact congrArg (@Finset.univ (OpenArmCutComparison (b := b) (fun _ ↦ Unit))) (Subsingleton.elim _ _)
      | funext c; split_ifs <;> simp_all
  rw [hProd]
  change (∏ c ∈ C, w c) = ENNReal.ofReal (1 - (1 - openArmCanonicalPairWeight b.side v T.overlap T.phase
    (γ e.out.1, γ e.out.2)))
  rw [sub_sub_cancel]
  change (∏ c ∈ C, w c) = ENNReal.ofReal (openArmCanonicalPairWeight b.side v
    (openArmAggregateComparisonTimes C clock).overlap (openArmAggregateComparisonTimes C clock).phase (γ e.out.1, γ e.out.2))
  rw [openArmAggregateComparisonTimes_pairWeight_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (openArmCanonicalPairWeight_mem_Icc ..).1)]
  apply Finset.prod_congr rfl
  intro c hc
  obtain ⟨j, l, hj, hl, hNe, hPair⟩ := s.comparison_owners_of_mem F e c hc
  have hOut : s(e.out.1, e.out.2) = e := Quot.out_eq e
  have hPath₁ : (s.physicalFreezeHalfPieces F c.1).path c.2.1 () z u =
      (γ j).comp (clock c).firstClock := s.physicalFreezeHalfPieces_path_of_owner F c.1 c.2.1 j hj z u
  have hPath₂ : (s.physicalFreezeHalfPieces F c.1).path c.2.2.1.val () z u =
      (γ l).comp (clock c).secondClock := s.physicalFreezeHalfPieces_path_of_owner F c.1 c.2.2.1.val l hl z u
  change ENNReal.ofReal (openArmCanonicalPairWeight b.side v (wholeInterval.overlap wholeInterval)
    (wholeInterval.phase wholeInterval s.halfTime.val)
    ((s.physicalFreezeHalfPieces F c.1).path c.2.1 () z u, (s.physicalFreezeHalfPieces F c.1).path c.2.2.1.val () z u)) = _
  rw [hPath₁, hPath₂]
  rcases Sym2.eq_iff.mp (hPair.trans hOut.symm) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hs : (clock c).swapped = false := by
      change decide ((s.physicalFreezeHalfPieces F c.1).owner c.2.1 () ≠ some e.out.1) = false
      simp [hj, h₁]
    simp only [OpenArmOrientedComparison.firstPath, OpenArmOrientedComparison.secondPath, hs, Bool.false_eq_true,
      ite_false, h₁, h₂]
    rfl
  · have hs : (clock c).swapped = true := by
      change decide ((s.physicalFreezeHalfPieces F c.1).owner c.2.1 () ≠ some e.out.1) = true
      rw [hj, ← h₂]
      exact decide_eq_true (fun h ↦ hNe (Option.some.inj h))
    simp only [OpenArmOrientedComparison.firstPath, OpenArmOrientedComparison.secondPath, hs, ite_true, h₁, h₂]
    rfl

theorem freezeMutualComparisons_eq_empty_of_isDiag (e : s.MutualEdge F) (he : e.IsDiag) :
    s.freezeMutualComparisons F e = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨j, l, _, _, hNe, hEq⟩ := s.comparison_owners_of_mem F e c hc
  exact hNe (Sym2.mk_isDiag_iff.mp (hEq.symm ▸ he))

/-- The full mutual density in the actual whole-period slice is exactly
the product of the canonical deficits on the whole surviving lifts. -/
theorem freezePairDensity_eq_complements (v : Interaction)
    (q : (s.FreezeExterior × (FrozenArm F → s.FreezeArm)) × (RemainingArm F → s.FreezeArm)) :
    s.freezePairDensity F v q = ∏ e : s.MutualEdge F, ENNReal.ofReal (1 - s.freezeMutualDeficit F v e (fun j ↦ q.2 j.val)) := by
  unfold freezePairDensity
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ s.freezeHalfFactors_mutual_eq_complement F v e q.1 q.2

end
end BoseEinstein.OpenArmWholePeriodStitch
