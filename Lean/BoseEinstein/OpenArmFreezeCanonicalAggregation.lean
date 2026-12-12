import BoseEinstein.OpenArmFreezePhysicalFactors
import BoseEinstein.OpenArmOrientedPairAggregation

/-! # Whole-path comparison weights on an exposed freezing branch -/

namespace BoseEinstein.OpenArmFreezeContext.PhysicalPieces

open Classical Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {I B Ω : Type*} [MeasurableSpace Ω] {F : Finset I}
  {P : Fin b.particles → Type*}


/-- At a fixed frozen record, each elementary piece is a restriction of
one whole surviving or frozen path. The clock is read in the oriented
whole path and may be decreasing, e.g. for an outgoing lift. The owner
identity ties these clocks to the actual freezing branch partition. -/
structure WholePathReadout (pieces : PhysicalPieces F (ConfigurationPath 1 b.side) Ω P) (z : Ω × (FrozenArm F → (ConfigurationPath 1 b.side))) (B : Type*) where
  tag : (i : Fin b.particles) → P i → (RemainingArm F) ⊕ B
  clock : (i : Fin b.particles) → P i → C(Time, Time)
  frozen : B → (ConfigurationPath 1 b.side)
  owner_eq : ∀ i k, pieces.owner i k = (tag i k).elim some (fun _ ↦ none)
  read_eq : ∀ i k (y : (RemainingArm F) → (ConfigurationPath 1 b.side)), pieces.path i k z y = ((tag i k).elim y frozen).comp (clock i k)

namespace WholePathReadout

variable {pieces : PhysicalPieces F (ConfigurationPath 1 b.side) Ω P} {z : Ω × (FrozenArm F → (ConfigurationPath 1 b.side))}
  (D : WholePathReadout pieces z B)

def firstTag (e : OpenArmCutComparison P) : (RemainingArm F) ⊕ B := D.tag e.1 e.2.2.1

def secondTag (e : OpenArmCutComparison P) : (RemainingArm F) ⊕ B := D.tag e.2.1.val e.2.2.2

variable [∀ i, Fintype (P i)]

/-- The original comparisons assigned to this unordered pair of whole paths. -/
def pairComparisons (x y : (RemainingArm F) ⊕ B) : Finset (OpenArmCutComparison P) :=
  Finset.univ.filter fun e ↦ s(D.firstTag e, D.secondTag e) = s(x, y)

variable (cut : (i : Fin b.particles) → P i → OpenArmCutInterval) (t : ℝ)

/-- Read the original comparison in the requested orientation of the
final whole-path pair, swapping its two local clocks where required. -/
def orientedComparison (first : (RemainingArm F) ⊕ B) (e : OpenArmCutComparison P) : OpenArmOrientedComparison where
  times := (cut e.1 e.2.2.1).comparisonTimes (cut e.2.1.val e.2.2.2) t
  firstClock := D.clock e.1 e.2.2.1
  secondClock := D.clock e.2.1.val e.2.2.2
  swapped := decide (D.firstTag e ≠ first)
  finite_phase := inferInstanceAs (IsFiniteMeasure ((cut e.1 e.2.2.1).phase (cut e.2.1.val e.2.2.2) t))

/-- The whole-path comparison carries the exact finite sum of physical
clock measures and union of hard slices from its original factors. -/
def comparisonTimes (first second : (RemainingArm F) ⊕ B) : OpenArmComparisonTimes :=
  openArmAggregateComparisonTimes (D.pairComparisons first second) (D.orientedComparison cut t first)

set_option maxHeartbeats 1200000 in
/-- The actual factors on the frozen branch multiply to the canonical pair
weight on the requested whole paths, including two legs of one path. -/
theorem ofReal_pairWeight_eq_prod_comparisons (interaction : Interaction)
    (first second : (RemainingArm F) ⊕ B) (y : (RemainingArm F) → (ConfigurationPath 1 b.side)) :
    let T := D.comparisonTimes cut t first second
    ENNReal.ofReal (openArmCanonicalPairWeight b.side interaction T.overlap T.phase
      (first.elim y D.frozen, second.elim y D.frozen)) =
      ∏ e ∈ D.pairComparisons first second, pieces.comparison cut interaction t e z y := by
  intro T
  change ENNReal.ofReal (openArmCanonicalPairWeight b.side interaction
      (openArmAggregateComparisonTimes (D.pairComparisons first second) (D.orientedComparison cut t first)).overlap
      (openArmAggregateComparisonTimes (D.pairComparisons first second) (D.orientedComparison cut t first)).phase
      (first.elim y D.frozen, second.elim y D.frozen)) = _
  rw [openArmAggregateComparisonTimes_pairWeight_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ (openArmCanonicalPairWeight_mem_Icc _ _ _ _ _).1)]
  apply Finset.prod_congr rfl
  intro e he
  have hTags := Sym2.eq_iff.mp (Finset.mem_filter.mp he).2
  have hFirst : pieces.path e.1 e.2.2.1 z y = ((D.firstTag e).elim y D.frozen).comp (D.clock e.1 e.2.2.1) :=
    D.read_eq e.1 e.2.2.1 y
  have hSecond : pieces.path e.2.1.val e.2.2.2 z y =
      ((D.secondTag e).elim y D.frozen).comp (D.clock e.2.1.val e.2.2.2) := D.read_eq _ _ y
  unfold comparison
  rw [hFirst, hSecond]
  by_cases hLeft : D.firstTag e = first
  · have hRight : D.secondTag e = second := by
      rcases hTags with h | h
      · exact h.2
      · exact h.2.trans (hLeft.symm.trans h.1)
    simp only [orientedComparison, OpenArmOrientedComparison.firstPath, OpenArmOrientedComparison.secondPath,
      OpenArmCutInterval.comparisonTimes, hLeft, hRight, ne_self_iff_false, decide_false, Bool.false_eq_true, ite_false]
  · obtain ⟨hOpposite, hRight⟩ := hTags.resolve_left (fun h ↦ hLeft h.1)
    have hSwap : (D.orientedComparison cut t first e).swapped = true := decide_eq_true hLeft
    simp only [OpenArmOrientedComparison.firstPath, OpenArmOrientedComparison.secondPath, hSwap, ite_true]
    simp only [orientedComparison, OpenArmCutInterval.comparisonTimes, hOpposite, hRight]

/-- The soft comparison clocks stay on the aggregate hard overlap slices. -/
theorem comparisonTimes_phase_ae_overlap_zero (first second : (RemainingArm F) ⊕ B) :
    ∀ᵐ p ∂(D.comparisonTimes cut t first second).phase, p ∈ (D.comparisonTimes cut t first second).overlap 0 := by
  let S := D.pairComparisons first second
  let c := D.orientedComparison cut t first
  change ∀ᵐ p ∂∑ e ∈ S, (c e).mappedPhase, p ∈ ⋃ e ∈ S, (c e).imageOverlap 0
  rw [ae_finsetSum_measure_iff]
  intro e he
  have hMap : Measurable (c e).clockPair := (c e).continuous_clockPair.measurable
  have hSlice : MeasurableSet ((c e).imageOverlap 0) := ((c e).isClosed_imageOverlap 0).measurableSet
  have hMapped : ∀ᵐ p ∂(c e).mappedPhase, p ∈ (c e).imageOverlap 0 :=
    (ae_map_iff hMap.aemeasurable hSlice).mpr
      (((cut e.1 e.2.2.1).phase_ae_overlap_zero (cut e.2.1.val e.2.2.2) t).mono
        (fun _ hp ↦ mem_image_of_mem _ hp))
  exact hMapped.mono fun p hp ↦ mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, hp⟩⟩

/-- If the reindexed self comparisons are between distinct whole-arm
parameters, aggregating them never introduces a diagonal self comparison.
The premise is a geometry check on the two original elementary legs. -/
theorem selfComparisonTimes_ne (v : (RemainingArm F))
    (hDistinct : ∀ e ∈ D.pairComparisons (.inl v) (.inl v), ∀ n p,
      p ∈ (D.orientedComparison cut t (.inl v) e).times.overlap n →
        ((D.orientedComparison cut t (.inl v) e).clockPair p).1 ≠
          ((D.orientedComparison cut t (.inl v) e).clockPair p).2)
    (n : ℤ) {p : Time × Time} (hp : p ∈ (D.comparisonTimes cut t (.inl v) (.inl v)).overlap n) :
    p.1 ≠ p.2 := by
  change p ∈ ⋃ e ∈ D.pairComparisons (.inl v) (.inl v), (D.orientedComparison cut t (.inl v) e).imageOverlap n at hp
  obtain ⟨e, he⟩ := mem_iUnion.mp hp
  obtain ⟨heMem, hImage⟩ := mem_iUnion.mp he
  obtain ⟨q, hq, rfl⟩ := hImage
  exact hDistinct e heMem n q hq

end WholePathReadout
end
end BoseEinstein.OpenArmFreezeContext.PhysicalPieces
