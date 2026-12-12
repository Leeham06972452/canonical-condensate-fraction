import BoseEinstein.DeletionTransportSubperiodArmCertified
import BoseEinstein.SubperiodPhysicalBathClocks

/-! # The physical clock for each frozen subperiod partner -/

namespace BoseEinstein

open Filter MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

open private subperiodBathReadout from BoseEinstein.DeletionTransportSubperiodBathReadout

private def diagonalCut : OpenArmCutInterval := ⟨0, 1, zero_lt_one⟩

private theorem diagonalCut_localTime : diagonalCut.localTime = id := by
  funext s
  have h := diagonalCut.globalTime_localTime (s := s) (show s ∈ diagonalCut.whole from s.property)
  have hId (q : Time) : diagonalCut.globalTime q = q := by
    apply Subtype.ext
    change 0 + (1 - 0) * (q : ℝ) = _
    simp
  exact (hId _).symm.trans h

private theorem diagonalCut_elapsed (t : ℝ) :
    diagonalCut.phase diagonalCut t = ENNReal.ofReal t • (volume : Measure Time).map (fun s ↦ (s, s)) := by
  have hOwned : diagonalCut.owned = univ := by
    ext s
    simp only [diagonalCut, OpenArmCutInterval.owned, OpenArmCutInterval.whole, ite_true,
      mem_Icc, mem_univ, iff_true]
    exact ⟨s.property.1, s.property.2⟩
  rw [OpenArmCutInterval.phase, hOwned, inter_self, Measure.restrict_univ, diagonalCut_localTime,
    Measure.map_smul _ (measurable_id.prodMk measurable_id).aemeasurable]
  rfl

private theorem diagonalCut_overlap (n : ℤ) :
    diagonalCut.overlap diagonalCut n = if n = 0 then {q : Time × Time | q.1 = q.2} else ∅ := by
  have hGlobal (q : Time) : diagonalCut.globalTime q = q := by
    apply Subtype.ext
    change 0 + (1 - 0) * (q : ℝ) = _
    simp
  simp only [OpenArmCutInterval.overlap, hGlobal]

variable {b : Box} (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (t : ℝ) (z : FrozenArm F → CanonicalSubperiodLift b) (j : RemainingArm F) (f : FrozenArm F)

local notation "d" => Prod.snd (Subtype.val j)
local notation "P" => subperiodBathReadout τ σ F d (fun i ↦ openArmPinnedSamplePath b.side t (Prod.snd (z i)))
local notation "Comparisons" => OpenArmCutComparison (b := b) (fun _ ↦ Unit)

private theorem subperiodBathReadout_tag_inl (i : Fin b.particles) :
    (P).tag i () = .inl j ↔ (subperiodCanonicalAssignment τ σ d) i = j.val.1 := by
  unfold subperiodBathReadout
  dsimp only
  split_ifs with hi
  · exact ⟨False.elim, fun h ↦ (j.property (h ▸ hi)).elim⟩
  · rw [Sum.inl.injEq, Subtype.ext_iff, Prod.mk.injEq]
    exact ⟨And.left, fun h ↦ ⟨h, rfl⟩⟩

private theorem subperiodBathReadout_tag_inr (i : Fin b.particles) :
    (P).tag i () = .inr f ↔ (subperiodCanonicalAssignment τ σ d) i = f.val.1 ∧ d = f.val.2 := by
  unfold subperiodBathReadout
  dsimp only
  split_ifs with hi
  · rw [Sum.inr.injEq, Subtype.ext_iff, Prod.mk.injEq]
  · exact ⟨False.elim, fun h ↦ (hi (h.1.symm ▸ f.property)).elim⟩

private theorem subperiodBathReadout_mem_comparisons (e : Comparisons) :
    e ∈ (P).pairComparisons (.inl j) (.inr f) ↔
      (((subperiodCanonicalAssignment τ σ d) e.1 = j.val.1 ∧
          (subperiodCanonicalAssignment τ σ d) e.2.1.val = f.val.1) ∨
        ((subperiodCanonicalAssignment τ σ d) e.1 = f.val.1 ∧
          (subperiodCanonicalAssignment τ σ d) e.2.1.val = j.val.1)) ∧ d = f.val.2 := by
  rw [PhysicalPieces.WholePathReadout.pairComparisons]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff]
  rcases e with ⟨i, ⟨k, hi⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  simp only [PhysicalPieces.WholePathReadout.firstTag, PhysicalPieces.WholePathReadout.secondTag,
    subperiodBathReadout_tag_inl, subperiodBathReadout_tag_inr]
  tauto

private theorem subperiodBathReadout_eq_empty (h : d ≠ f.val.2) :
    (P).pairComparisons (.inl j) (.inr f) = ∅ := by
  exact Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
    h ((subperiodBathReadout_mem_comparisons τ σ F t z j f e).mp he).2

private theorem subperiodBathReadout_eq_singleton (h : d = f.val.2) :
    ∃ e : Comparisons, (P).pairComparisons (.inl j) (.inr f) = {e} := by
  let assign := subperiodCanonicalAssignment τ σ d
  let i := assign.symm j.val.1
  let k := assign.symm f.val.1
  have hi : assign i = j.val.1 := assign.apply_symm_apply _
  have hk : assign k = f.val.1 := assign.apply_symm_apply _
  have hNe : i ≠ k := by
    intro hEq
    have H : j.val.1 = f.val.1 := hi.symm.trans (hEq ▸ hk)
    exact j.property (H.symm ▸ f.property)
  have hCh (e : Comparisons) :
      e ∈ (P).pairComparisons (.inl j) (.inr f) ↔
        (e.1 = i ∧ e.2.1.val = k) ∨ (e.1 = k ∧ e.2.1.val = i) := by
    rw [subperiodBathReadout_mem_comparisons]
    change (((assign e.1 = j.val.1 ∧ assign e.2.1.val = f.val.1) ∨
      (assign e.1 = f.val.1 ∧ assign e.2.1.val = j.val.1)) ∧ d = f.val.2) ↔ _
    rw [← hi, ← hk]
    simp only [assign.injective.eq_iff, h, and_true]
  have hExt (e g : Comparisons) (h₁ : e.1 = g.1) (h₂ : e.2.1.val = g.2.1.val) : e = g := by
    rcases e with ⟨i, ⟨k, hik⟩, ⟨⟨⟩, ⟨⟩⟩⟩
    rcases g with ⟨i', ⟨k', hik'⟩, ⟨⟨⟩, ⟨⟩⟩⟩
    dsimp only at h₁ h₂
    subst i'
    subst k'
    rfl
  rcases lt_or_gt_of_ne hNe with hIK | hKI
  · let e : Comparisons := ⟨i, ⟨k, hIK⟩, (), ()⟩
    refine ⟨e, ?_⟩
    ext g
    rw [Finset.mem_singleton, hCh]
    constructor
    · rintro (⟨hi, hk⟩ | ⟨hi, hk⟩)
      · exact hExt _ _ hi hk
      · exact (not_lt_of_ge hIK.le (by simpa only [hi, hk] using g.2.1.property)).elim
    · rintro rfl
      exact Or.inl ⟨rfl, rfl⟩
  · let e : Comparisons := ⟨k, ⟨i, hKI⟩, (), ()⟩
    refine ⟨e, ?_⟩
    ext g
    rw [Finset.mem_singleton, hCh]
    constructor
    · rintro (⟨hi, hk⟩ | ⟨hi, hk⟩)
      · exact (not_lt_of_ge hKI.le (by simpa only [hi, hk] using g.2.1.property)).elim
      · exact hExt _ _ hi hk
    · rintro rfl
      exact Or.inr ⟨rfl, rfl⟩

private theorem subperiodBathReadout_clock_pair (e : Comparisons) :
    ((P).orientedComparison subperiodArmInterval t (.inl j) e).clockPair =
      if (P).firstTag e ≠ .inl j then Prod.swap else id := by
  let R := openArmReindexClockPair (ContinuousMap.id Time) (ContinuousMap.id Time)
  let C := (P).orientedComparison subperiodArmInterval t (.inl j) e
  have hClock : openArmReindexClockPair C.firstClock C.secondClock = R := rfl
  have hR : R = id := by
    funext s
    exact Prod.ext rfl rfl
  change C.clockPair = _
  rw [OpenArmOrientedComparison.clockPair, hClock, hR, Function.comp_id]
  by_cases h : (P).firstTag e ≠ .inl j
  · have hs : C.swapped = true := by
      have hh (δ : Decidable ((P).firstTag e ≠ .inl j)) : @decide _ δ = true :=
        @decide_eq_true _ δ h
      exact hh _
    simp [hs, h]
  · have hs : C.swapped = false := by
      have hh (δ : Decidable ((P).firstTag e ≠ .inl j)) : @decide _ δ = false :=
        @decide_eq_false _ δ h
      exact hh _
    simp [hs, h]

private theorem subperiodBathReadout_oriented_phase (e : Comparisons) :
    ((P).orientedComparison subperiodArmInterval t (.inl j) e).mappedPhase =
      ENNReal.ofReal t • (volume : Measure Time).map (fun s ↦ (s, s)) := by
  let C := (P).orientedComparison subperiodArmInterval t (.inl j) e
  have hPhase : C.times.phase = diagonalCut.phase diagonalCut t := rfl
  rw [show C.mappedPhase = C.times.phase.map C.clockPair from rfl, hPhase, subperiodBathReadout_clock_pair]
  by_cases h : (P).firstTag e = .inl j
  · simp only [h, ne_self_iff_false, ite_false, Measure.map_id, diagonalCut_elapsed]
  · have hDiag : Measurable (fun s : Time ↦ (s, s)) := measurable_id.prodMk measurable_id
    rw [ite_eq_left h, diagonalCut_elapsed, Measure.map_smul _ measurable_swap.aemeasurable,
      Measure.map_map measurable_swap hDiag]
    rfl

private theorem subperiodBathReadout_oriented_overlap (e : Comparisons) (n : ℤ) :
    ((P).orientedComparison subperiodArmInterval t (.inl j) e).imageOverlap n =
      if n = 0 then {q : Time × Time | q.1 = q.2} else ∅ := by
  let C := (P).orientedComparison subperiodArmInterval t (.inl j) e
  have hO : C.times.overlap n = diagonalCut.overlap diagonalCut n := rfl
  rw [show C.imageOverlap n = C.clockPair '' C.times.overlap n from rfl, hO,
    subperiodBathReadout_clock_pair, diagonalCut_overlap]
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    by_cases h : (P).firstTag e = .inl j
    · simp [h]
    · rw [ite_eq_left h]
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp.symm
      · intro hy
        exact ⟨y.swap, hy.symm, Prod.swap_swap y⟩
  · simp [hn]

/-- Only frozen partners from the same half carry a soft comparison
measure, and this is the elapsed-time measure of the physical diagonal. -/
theorem canonicalSubperiodBathTimes_phase_eq :
    (canonicalSubperiodBathTimes τ σ F t z j f).phase =
      if j.val.2 = f.val.2 then ENNReal.ofReal t • (volume : Measure Time).map (fun s ↦ (s, s)) else 0 := by
  change (∑ e ∈ (P).pairComparisons (.inl j) (.inr f),
    ((P).orientedComparison subperiodArmInterval t (.inl j) e).mappedPhase) = _
  split_ifs with h
  · obtain ⟨e, he⟩ := subperiodBathReadout_eq_singleton τ σ F t z j f h
    rw [he, Finset.sum_singleton, subperiodBathReadout_oriented_phase]
  · rw [subperiodBathReadout_eq_empty τ σ F t z j f h, Finset.sum_empty]

/-- The only hard comparisons in the recorded arm factor are simultaneous
positions of distinct original labels in its own half. -/
theorem canonicalSubperiodBathTimes_overlap_iff (n : ℤ) (s q : Time) :
    (s, q) ∈ (canonicalSubperiodBathTimes τ σ F t z j f).overlap n ↔ d = f.val.2 ∧ n = 0 ∧ s = q := by
  change (s, q) ∈ ⋃ e ∈ (P).pairComparisons (.inl j) (.inr f),
    ((P).orientedComparison subperiodArmInterval t (.inl j) e).imageOverlap n ↔ _
  by_cases h : d = f.val.2
  · obtain ⟨e, he⟩ := subperiodBathReadout_eq_singleton τ σ F t z j f h
    rw [he]
    simp only [subperiodBathReadout_oriented_overlap]
    by_cases hn : n = 0 <;> simp [h, hn]
  · rw [subperiodBathReadout_eq_empty τ σ F t z j f h]
    simp [h]


theorem canonicalSubperiodBathTimes_phase_ae_overlap :
    ∀ᵐ s ∂(canonicalSubperiodBathTimes τ σ F t z j f).phase,
      ∃ n, s ∈ (canonicalSubperiodBathTimes τ σ F t z j f).overlap n :=
  ((P).comparisonTimes_phase_ae_overlap_zero subperiodArmInterval t (.inl j) (.inr f)).mono
    (fun _ h ↦ ⟨0, h⟩)

/-- The actual same-half bath clock agrees with the checked physical
fragment clock, in either anchor-to-mark orientation. -/
theorem canonicalSubperiodBathTimes_eq_physicalFragment
    (fragment : MarkedSegment.SubperiodFragment) (hFragment : fragment ≠ .exterior)
    {period : ℝ} (ht : 0 < t) (hShort : 2 * t < period) (hHalf : j.val.2 = f.val.2) :
    let assign := subperiodCanonicalAssignment τ σ j.val.2
    let i₁ := assign.symm j.val.1
    let i₂ := assign.symm f.val.1
    let C := fragment.comparisonTimes fragment σ ht hShort i₁ i₂
    (canonicalSubperiodBathTimes τ σ F t z j f).phase = C.phase ∧
      ∀ s q, (∃ n, (s, q) ∈ (canonicalSubperiodBathTimes τ σ F t z j f).overlap n) ↔
        ∃ n, (s, q) ∈ C.overlap n := by
  intro assign i₁ i₂ C
  have hNe : i₁ ≠ i₂ := by
    intro he
    have h := congrArg assign he
    change assign (assign.symm j.val.1) = assign (assign.symm f.val.1) at h
    simp only [Equiv.apply_symm_apply] at h
    exact j.property (h.symm ▸ f.property)
  constructor
  · rw [canonicalSubperiodBathTimes_phase_eq, ite_eq_left hHalf]
    change _ = fragment.phaseLaw fragment period t i₁ i₂
    simp only [MarkedSegment.SubperiodFragment.phaseLaw, true_and]
    rw [ite_eq_left hNe]
    cases fragment <;> simp_all [MarkedSegment.SubperiodFragment.duration]
  · intro s q
    change _ ↔ ∃ n, (s, q) ∈ (fragment.comparisonTimes fragment σ ht hShort i₁ i₂).overlap n
    rw [MarkedSegment.SubperiodFragment.exists_mem_comparisonTimes_overlap_iff,
      MarkedSegment.SubperiodFragment.overlap_same_iff fragment σ ht hShort]
    simp only [canonicalSubperiodBathTimes_overlap_iff, hHalf, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨h.2, hNe⟩, fun h ↦ ⟨0, rfl, h.1⟩⟩

end
end BoseEinstein
