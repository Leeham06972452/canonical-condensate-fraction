import BoseEinstein.OpenArmFreezeCanonicalEndpointFactors
import BoseEinstein.OpenArmPhysicalClocks
import BoseEinstein.DeletionTransportArmWindingComparison

/-! # Physical phase offsets of the aggregated comparison clocks -/

namespace BoseEinstein.OpenArmFreezeContext.PhysicalPieces.WholePathReadout

open Classical Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

variable {b : Box} {I B Ω : Type*} [MeasurableSpace Ω] {F : Finset I}
  {P : Fin b.particles → Type*}
  {pieces : PhysicalPieces F (ConfigurationPath 1 b.side) Ω P}
  {z : Ω × (FrozenArm F → ConfigurationPath 1 b.side)}
  (D : WholePathReadout pieces z B)

/-- The local-to-whole clocks record which period each elementary leg
belongs to. A comparison of two legs of the same surviving arm can occur
at equal phase only with distinct period offsets. `forward` describes
whether the normalized whole-path parameter increases with absolute time. -/
structure PhysicalPhaseGeometry (cut : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (t period : ℝ) where
  clock : RemainingArm F ⊕ B → OpenArmPhysicalClock
  forward : RemainingArm F ⊕ B → Bool
  offset : (i : Fin b.particles) → P i → ℤ
  clock_eq : ∀ i k s,
    (clock (D.tag i k)).absoluteTime (deletionArmAnchorTime (forward (D.tag i k)) (D.clock i k s)) =
      t * ((cut i k).globalTime s : ℝ) + (offset i k : ℝ) * period
  self_offset_ne : ∀ (e : OpenArmCutComparison P) v,
    D.firstTag e = .inl v → D.secondTag e = .inl v →
    (∃ q, q ∈ (cut e.1 e.2.2.1).overlap (cut e.2.1.val e.2.2.2) 0) →
    offset e.1 e.2.2.1 ≠ offset e.2.1.val e.2.2.2

namespace PhysicalPhaseGeometry

variable {D} {cut : (i : Fin b.particles) → P i → OpenArmCutInterval} {t period : ℝ}
  (G : D.PhysicalPhaseGeometry cut t period)

def absoluteTime (a : RemainingArm F ⊕ B) (s : Time) : ℝ :=
  (G.clock a).absoluteTime (deletionArmAnchorTime (G.forward a) s)

theorem abs_absoluteTime_sub (a : RemainingArm F ⊕ B) (s q : Time) :
    |G.absoluteTime a s - G.absoluteTime a q| = (G.clock a).duration * |(s : ℝ) - (q : ℝ)| := by
  have h (u v : Time) : (G.clock a).absoluteTime u - (G.clock a).absoluteTime v =
      (G.clock a).duration * ((u : ℝ) - (v : ℝ)) := by
    unfold OpenArmPhysicalClock.absoluteTime
    ring
  rw [absoluteTime, absoluteTime, h, abs_mul, abs_of_pos (G.clock a).duration_pos]
  congr 1
  cases G.forward a with
  | false =>
    change |1 - (s : ℝ) - (1 - (q : ℝ))| = _
    rw [show 1 - (s : ℝ) - (1 - (q : ℝ)) = (q : ℝ) - (s : ℝ) by ring, abs_sub_comm]
  | true => rfl

variable [∀ i, Fintype (P i)]

set_option maxHeartbeats 1200000 in
/-- The witness period shift of a whole-path contact is the difference of
the two original leg offsets. Reorienting the comparison reverses the
sign. The shift is nonzero for an aggregate self comparison. -/
theorem periodShift_of_mem_comparisonTimes (first second : RemainingArm F ⊕ B) (n : ℤ) {p : Time × Time}
    (hp : p ∈ (D.comparisonTimes cut t first second).overlap n) :
    ∃ k : ℤ, G.absoluteTime first p.1 - G.absoluteTime second p.2 = (k : ℝ) * period ∧
      (∀ v, first = .inl v → second = .inl v → k ≠ 0) := by
  change p ∈ ⋃ e ∈ D.pairComparisons first second, (D.orientedComparison cut t first e).imageOverlap n at hp
  obtain ⟨e, he⟩ := mem_iUnion.mp hp
  obtain ⟨heMem, hImage⟩ := mem_iUnion.mp he
  obtain ⟨q, hq, rfl⟩ := hImage
  have hTags := Sym2.eq_iff.mp (Finset.mem_filter.mp heMem).2
  have hq' : q ∈ (cut e.1 e.2.2.1).overlap (cut e.2.1.val e.2.2.2) n := hq
  have hn : n = 0 := by
    by_contra h
    simp [OpenArmCutInterval.overlap, h] at hq'
  rw [hn] at hq'
  have hLocal : (cut e.1 e.2.2.1).globalTime q.1 = (cut e.2.1.val e.2.2.2).globalTime q.2 := by
    simpa only [OpenArmCutInterval.overlap, ite_true, mem_ofPred_eq] using hq'
  have hLeft : G.absoluteTime (D.firstTag e) (D.clock e.1 e.2.2.1 q.1) =
      t * ((cut e.1 e.2.2.1).globalTime q.1 : ℝ) + (G.offset e.1 e.2.2.1 : ℝ) * period :=
    G.clock_eq e.1 e.2.2.1 q.1
  have hRight : G.absoluteTime (D.secondTag e) (D.clock e.2.1.val e.2.2.2 q.2) =
      t * ((cut e.2.1.val e.2.2.2).globalTime q.2 : ℝ) + (G.offset e.2.1.val e.2.2.2 : ℝ) * period :=
    G.clock_eq e.2.1.val e.2.2.2 q.2
  let c := D.orientedComparison cut t first e
  by_cases hFirst : D.firstTag e = first
  · have hSecond : D.secondTag e = second := by
      rcases hTags with h | h
      · exact h.2
      · exact h.2.trans (hFirst.symm.trans h.1)
    have hSwap : c.swapped = false := decide_eq_false (not_not.mpr hFirst)
    have hClock : c.clockPair q = (D.clock e.1 e.2.2.1 q.1, D.clock e.2.1.val e.2.2.2 q.2) := by
      rw [OpenArmOrientedComparison.clockPair, hSwap]
      rfl
    change ∃ k : ℤ, G.absoluteTime first (c.clockPair q).1 - G.absoluteTime second (c.clockPair q).2 =
      (k : ℝ) * period ∧ (∀ v, first = .inl v → second = .inl v → k ≠ 0)
    rw [hClock]
    refine ⟨G.offset e.1 e.2.2.1 - G.offset e.2.1.val e.2.2.2, ?_, ?_⟩
    · change G.absoluteTime first (D.clock e.1 e.2.2.1 q.1) -
        G.absoluteTime second (D.clock e.2.1.val e.2.2.2 q.2) = _
      rw [← hFirst, ← hSecond, hLeft, hRight, hLocal, Int.cast_sub]
      ring
    · intro v hv hw hzero
      exact G.self_offset_ne e v (hFirst.trans hv) (hSecond.trans hw) ⟨q, hq'⟩ (sub_eq_zero.mp hzero)
  · obtain ⟨hOther, hSecond⟩ := hTags.resolve_left (fun h ↦ hFirst h.1)
    have hSwap : c.swapped = true := decide_eq_true hFirst
    have hClock : c.clockPair q = (D.clock e.2.1.val e.2.2.2 q.2, D.clock e.1 e.2.2.1 q.1) := by
      rw [OpenArmOrientedComparison.clockPair, hSwap]
      rfl
    change ∃ k : ℤ, G.absoluteTime first (c.clockPair q).1 - G.absoluteTime second (c.clockPair q).2 =
      (k : ℝ) * period ∧ (∀ v, first = .inl v → second = .inl v → k ≠ 0)
    rw [hClock]
    refine ⟨G.offset e.2.1.val e.2.2.2 - G.offset e.1 e.2.2.1, ?_, ?_⟩
    · change G.absoluteTime first (D.clock e.2.1.val e.2.2.2 q.2) -
        G.absoluteTime second (D.clock e.1 e.2.2.1 q.1) = _
      rw [← hSecond, ← hOther, hRight, hLeft, hLocal, Int.cast_sub]
      ring
    · intro v hv hw hzero
      exact G.self_offset_ne e v (hOther.trans hw) (hSecond.trans hv) ⟨q, hq'⟩ (sub_eq_zero.mp hzero).symm

/-- The aggregate self factor satisfies the positive-period separation
required by the retained arm's physical self-contact estimate. -/
theorem selfComparisonTimes_positive_period (hPeriod : 0 < period) (v : RemainingArm F)
    (n : ℤ) {q : Time × Time} (h : q ∈ (D.comparisonTimes cut t (.inl v) (.inl v)).overlap n) :
    ∃ k : ℕ, 0 < k ∧ (G.clock (.inl v)).duration * |(q.1 : ℝ) - (q.2 : ℝ)| = (k : ℝ) * period := by
  obtain ⟨k, hShift, hNe⟩ := G.periodShift_of_mem_comparisonTimes (.inl v) (.inl v) n h
  have hCast : (k.natAbs : ℝ) = |(k : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun j : ℤ ↦ (j : ℝ)) (Int.natCast_natAbs k)
  have hAbs := congrArg abs hShift
  rw [G.abs_absoluteTime_sub, abs_mul, abs_of_pos hPeriod, ← hCast] at hAbs
  exact ⟨k.natAbs, Int.natAbs_pos.mpr (hNe v rfl rfl), hAbs⟩

/-- The aggregated model supplies both actual self-clock premises for the
retained lift comparison, including support of the soft phase measure. -/
theorem canonicalInteractionData_selfPhase (hPeriod : 0 < period)
    (edges : Finset (Sym2 (RemainingArm F)))
    (good : RemainingArm F → Set (LabelledEndpoints ⟨1, b.side⟩ × ConfigurationPath 1 b.side))
    (hGood : ∀ j, MeasurableSet (good j)) (v : RemainingArm F)
    (duration : ℝ) (hDuration : (G.clock (.inl v)).duration = duration) :
    let T := (D.canonicalInteractionData cut t edges good hGood).selfTimes v
    (∀ n q, q ∈ T.overlap n →
        ∃ k : ℕ, 0 < k ∧ duration * |(q.1 : ℝ) - (q.2 : ℝ)| = (k : ℝ) * period) ∧
      (∀ᵐ q ∂T.phase, ∃ n, q ∈ T.overlap n) := by
  intro T
  constructor
  · intro n q hq
    simpa only [hDuration] using G.selfComparisonTimes_positive_period hPeriod v n hq
  · exact (D.comparisonTimes_phase_ae_overlap_zero cut t (.inl v) (.inl v)).mono
      (fun q hq ↦ ⟨0, hq⟩)

end PhysicalPhaseGeometry
end
end BoseEinstein.OpenArmFreezeContext.PhysicalPieces.WholePathReadout
