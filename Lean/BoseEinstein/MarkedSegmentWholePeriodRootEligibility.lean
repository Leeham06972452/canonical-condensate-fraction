import BoseEinstein.CanonicalOpenMarkedCuts
import BoseEinstein.CanonicalClosedTwoCutLaw
import BoseEinstein.OpenArmWholePeriodStitchFibres
import BoseEinstein.OpenArmCanonicalFreeAssignments
import BoseEinstein.OpenArmWholePeriodOpenRootLaw

/-! # Eligibility at the split phase-zero root of a whole-period segment -/

namespace BoseEinstein.MarkedSegment

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {ι : Type*}

/-- The two-cut permutation can be represented either on physical leg
labels or on the original phase-zero mark names. -/
theorem eligible_twoCut_legLabel_iff (first second : Equiv.Perm ι)
    (periods : ℕ) (mark : ι → Bool) (x : ι) :
    Eligible (first.symm * second) periods (mark ∘ first) (first.symm x) ↔
      Eligible (second * first.symm) periods mark x := by
  let e : Equiv.Perm ι := first.permCongr (first.symm * second)
  have he : e = second * first.symm := by
    ext y
    simp [e, Equiv.Perm.mul_apply]
  have hPow (a : Equiv.Perm ι) (n : ℕ) :
      ((first.permCongr a) ^ n) x = first ((a ^ n) (first.symm x)) := by
    induction n generalizing x with
    | zero => simp
    | succ n => simp [pow_succ', Equiv.Perm.mul_apply]
  have hInv : first.permCongr ((first.symm * second : Equiv.Perm ι)⁻¹) = (second * first.symm)⁻¹ := by
    rw [← he]
    rfl
  have hFwd (n : ℕ) : ((second * first.symm) ^ n) x =
      first (((first.symm * second) ^ n) (first.symm x)) := by
    rw [← he]
    exact hPow _ n
  have hBack (n : ℕ) : ((second * first.symm)⁻¹ ^ n) x =
      first (((first.symm * second)⁻¹ ^ n) (first.symm x)) := by
    rw [← hInv]
    exact hPow _ n
  simp only [Eligible, Function.comp_apply, Equiv.apply_symm_apply, hFwd, hBack]

/-- A marked vertex sees neither copy of an eligible split root within
its original positive exclusion horizon. This includes the case where
the marked starting vertex is the root itself. -/
theorem marked_orbit_avoids_eligible_root {σ : Equiv.Perm ι} {periods : ℕ} {mark : ι → Bool}
    {root x : ι} (hRoot : Eligible σ periods mark root) (hx : mark x = true)
    {j : ℕ} (hj : 0 < j) (hP : j ≤ periods) :
    (σ ^ j) x ≠ root ∧ (σ⁻¹ ^ j) x ≠ root := by
  have h := hRoot.2 j hj hP
  constructor
  · intro he
    have hx' : (σ⁻¹ ^ j) root = x := by
      rw [← he, inv_pow]
      exact (σ ^ j).symm_apply_apply x
    rw [hx', hx] at h
    exact Bool.noConfusion h.2
  · intro he
    have hx' : (σ ^ j) root = x := by
      rw [← he, inv_pow]
      exact (σ ^ j).apply_symm_apply x
    rw [hx', hx] at h
    exact Bool.noConfusion h.1

/-- Follow one direction of the split orbit. Reaching the root returns its
opposite endpoint. Any further step is undefined across the split. -/
def wholePeriodRootWalk [DecidableEq ι] (σ : Equiv.Perm ι) (root x : ι) : ℕ → Option ι
  | 0 => some x
  | 1 => some (σ x)
  | j + 2 => (wholePeriodRootWalk σ root x (j + 1)).bind
      (fun y ↦ if y = root then none else some (σ y))

private theorem wholePeriodRootWalk_eq_of_avoidance [DecidableEq ι] (σ : Equiv.Perm ι) (root x : ι)
    (n : ℕ) (h : ∀ j, 0 < j → j < n → (σ ^ j) x ≠ root) :
    wholePeriodRootWalk σ root x n = some ((σ ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [wholePeriodRootWalk]
    | succ n =>
      rw [wholePeriodRootWalk, ih (fun j hj hLt ↦ h j hj (hLt.trans (Nat.lt_succ_self _)))]
      simp only [Option.bind_some]
      rw [ite_eq_right (h (n + 1) (by omega) (by omega))]
      simp only [pow_succ', Equiv.Perm.mul_apply]

/-- Starting at either side of a marked vertex, the whole exclusion
horizon reads exactly the same labels after the root is split. -/
theorem wholePeriodRootWalk_eq_of_eligible_root [DecidableEq ι]
    {σ : Equiv.Perm ι} {periods : ℕ} {mark : ι → Bool} {root x : ι}
    (hRoot : Eligible σ periods mark root) (hx : mark x = true) (j : ℕ) (hj : j ≤ periods) :
    wholePeriodRootWalk σ root x j = some ((σ ^ j) x) ∧
      wholePeriodRootWalk σ⁻¹ root x j = some ((σ⁻¹ ^ j) x) := by
  exact ⟨wholePeriodRootWalk_eq_of_avoidance σ root x j fun n hn hn' ↦
    (marked_orbit_avoids_eligible_root hRoot hx hn (hn'.le.trans hj)).1,
    wholePeriodRootWalk_eq_of_avoidance σ⁻¹ root x j fun n hn hn' ↦
      (marked_orbit_avoids_eligible_root hRoot hx hn (hn'.le.trans hj)).2⟩

/-- Test both sides of a mark in the split graph. The two copies of the
root still read the original single mark bit. -/
def SplitRootEligible [DecidableEq ι] (σ : Equiv.Perm ι) (root : ι)
    (periods : ℕ) (mark : ι → Bool) (x : ι) : Prop :=
  mark x = true ∧ ∀ j : ℕ, 0 < j → j ≤ periods →
    (wholePeriodRootWalk σ root x j).all (fun y ↦ !mark y) = true ∧
    (wholePeriodRootWalk σ⁻¹ root x j).all (fun y ↦ !mark y) = true

/-- Reopening an eligible root keeps the eligibility of every name,
including the distinguished root and all ineligible marks. -/
theorem splitRootEligible_iff_of_eligible_root [DecidableEq ι]
    {σ : Equiv.Perm ι} {periods : ℕ} {mark : ι → Bool} {root : ι}
    (hRoot : Eligible σ periods mark root) (x : ι) :
    SplitRootEligible σ root periods mark x ↔ Eligible σ periods mark x := by
  have hTest (hx : mark x = true) (j : ℕ) (hj : j ≤ periods) :=
    wholePeriodRootWalk_eq_of_eligible_root hRoot hx j hj
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun j hj hP ↦ ?_⟩
    simpa only [(hTest hx j hP).1, (hTest hx j hP).2,
      Option.all_some, Bool.not_eq_true_eq_eq_false] using h j hj hP
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun j hj hP ↦ ?_⟩
    simpa only [(hTest hx j hP).1, (hTest hx j hP).2,
      Option.all_some, Bool.not_eq_true_eq_eq_false] using h j hj hP

/-- Every positive test step in the neighborhood of the root reads the
appropriate side's original mark window after independent arm relinking. -/
theorem splitRootEligible_reassignWholePeriodPerm_iff [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (mark : ι → Bool) (selected : Set {x // mark x = true})
    [DecidablePred (· ∈ selected)] (incoming outgoing : Equiv.Perm selected)
    {periods : ℕ} (hSelected : ∀ x ∈ selected, Eligible σ periods mark x.val)
    {root : ι} (hRoot : Eligible σ periods mark root) (x : ι) :
    SplitRootEligible (reassignWholePeriodPerm σ mark selected incoming outgoing) root periods mark x ↔
      Eligible σ periods mark x :=
  (splitRootEligible_iff_of_eligible_root
    ((eligible_reassignWholePeriodPerm_iff σ mark selected incoming outgoing hSelected root).mpr hRoot) x).trans
      (eligible_reassignWholePeriodPerm_iff σ mark selected incoming outgoing hSelected x)

/-- Independently relinking the original two cut assignments gives
exactly the phase-zero permutation of the reassigned whole-period arms. -/
theorem reassignWholePeriodPerm_eq_twoCut [Fintype ι]
    (first second : Equiv.Perm ι) (mark : ι → Bool) (selected : Set {x // mark x = true})
    [DecidablePred (· ∈ selected)] (incoming outgoing : Equiv.Perm selected) :
    reassignWholePeriodPerm (second * first.symm) mark selected incoming outgoing =
      (wholePeriodLiftAssignment mark selected incoming.symm * second) *
        (wholePeriodLiftAssignment mark selected outgoing.symm * first).symm := by
  ext x
  have hInv : (Equiv.Perm.ofSubtype incoming).symm = Equiv.Perm.ofSubtype incoming.symm := by
    simp only [← Equiv.Perm.inv_def, map_inv]
  change (Equiv.Perm.ofSubtype ((Equiv.Perm.ofSubtype incoming).symm))
      (second (first.symm ((wholePeriodLiftAssignment mark selected outgoing) x))) =
    (wholePeriodLiftAssignment mark selected incoming.symm)
      (second (first.symm ((wholePeriodLiftAssignment mark selected outgoing.symm).symm x)))
  rw [wholePeriodLiftAssignment_symm, Equiv.symm_symm, hInv]
  rfl

section AssignmentFibres

variable [Fintype ι] [DecidableEq ι]

private def eligibleFreeNamesEquiv (D : Finset ι) (mark : ι → Bool)
    (hFree : ∀ x ∉ D, mark x = true) :
    {x : ι // x ∉ D} ≃ (↑({x : {y // mark y = true} | x.val ∉ D} : Set {y // mark y = true})) where
  toFun x := ⟨⟨x.val, hFree x.val x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] in
private theorem wholePeriodLiftAssignment_eligibleFreeNames (D : Finset ι) (mark : ι → Bool)
    (hFree : ∀ x ∉ D, mark x = true) (a : Equiv.Perm {x : ι // x ∉ D}) :
    wholePeriodLiftAssignment mark ({x : {y // mark y = true} | x.val ∉ D} : Set {y // mark y = true})
        ((eligibleFreeNamesEquiv D mark hFree).permCongr a) = Equiv.Perm.ofSubtype a := by
  ext x
  by_cases hx : x ∈ D
  · rw [wholePeriodLiftAssignment_apply_of_notMem, Equiv.Perm.ofSubtype_apply_of_not_mem a (not_not_intro hx)]
    rintro ⟨y, hy, rfl⟩
    exact hy hx
  · have hm : mark x = true := hFree x hx
    let p := (eligibleFreeNamesEquiv D mark hFree).permCongr a
    have hs : (⟨x, hm⟩ : {y // mark y = true}) ∈ {y : {y // mark y = true} | y.val ∉ D} := hx
    change (Equiv.Perm.ofSubtype (Equiv.Perm.ofSubtype p)) x = Equiv.Perm.ofSubtype a x
    rw [Equiv.Perm.ofSubtype_apply_of_mem (Equiv.Perm.ofSubtype p) hm,
      Equiv.Perm.ofSubtype_apply_of_mem p hs, Equiv.Perm.ofSubtype_apply_of_mem a hx]
    rfl

/-- Crossing the two independent canonical assignment fibres preserves the
entire eligible set in the split graph. The original label at the split
root is the same for both cutoff tests. -/
theorem splitRootEligible_canonicalAssignmentFibres_iff
    (D : Finset ι) (first second : Equiv.Perm ι) (mark : ι → Bool) {periods : ℕ}
    (hFree : ∀ x ∉ D, Eligible (second * first.symm) periods mark x)
    {root : ι} (hRoot : Eligible (second * first.symm) periods mark root)
    (a : CanonicalAssignmentFibre D first) (c : CanonicalAssignmentFibre D second) (x : ι) :
    SplitRootEligible (c.val * a.val.symm) root periods mark x ↔
      Eligible (second * first.symm) periods mark x := by
  obtain ⟨p, rfl⟩ := (canonicalFreeAssignmentEquiv D first).surjective a
  obtain ⟨q, rfl⟩ := (canonicalFreeAssignmentEquiv D second).surjective c
  let M : Set {y // mark y = true} := {y | y.val ∉ D}
  let hMarked : ∀ x ∉ D, mark x = true := fun x hx ↦ (hFree x hx).1
  let e := eligibleFreeNamesEquiv D mark hMarked
  let inPerm : Equiv.Perm M := (e.permCongr q).symm
  let outPerm : Equiv.Perm M := (e.permCongr p).symm
  have hFirst : (canonicalFreeAssignmentEquiv D first p).val =
      wholePeriodLiftAssignment mark M outPerm.symm * first := by
    rw [show outPerm.symm = e.permCongr p from Equiv.symm_symm _,
      wholePeriodLiftAssignment_eligibleFreeNames D mark hMarked]
    rfl
  have hSecond : (canonicalFreeAssignmentEquiv D second q).val =
      wholePeriodLiftAssignment mark M inPerm.symm * second := by
    rw [show inPerm.symm = e.permCongr q from Equiv.symm_symm _,
      wholePeriodLiftAssignment_eligibleFreeNames D mark hMarked]
    rfl
  rw [hFirst, hSecond, ← reassignWholePeriodPerm_eq_twoCut]
  exact splitRootEligible_reassignWholePeriodPerm_iff (second * first.symm) mark M inPerm outPerm
    (fun y hy ↦ hFree y.val hy) hRoot x

/-- The restriction to an eligible split root retains every pair of free
assignments, each with its original unit counting multiplicity. -/
def eligibleSplitRootCanonicalAssignmentEquiv
    (D : Finset ι) (first second : Equiv.Perm ι) (mark : ι → Bool) (periods : ℕ)
    (hFree : ∀ x ∉ D, Eligible (second * first.symm) periods mark x)
    (root : ι) (hRoot : Eligible (second * first.symm) periods mark root) :
    {p : CanonicalAssignmentFibre D first × CanonicalAssignmentFibre D second //
      SplitRootEligible (p.2.val * p.1.val.symm) root periods mark root} ≃
      Equiv.Perm {x : ι // x ∉ D} × Equiv.Perm {x : ι // x ∉ D} :=
  (show {p : CanonicalAssignmentFibre D first × CanonicalAssignmentFibre D second //
      SplitRootEligible (p.2.val * p.1.val.symm) root periods mark root} ≃
      CanonicalAssignmentFibre D first × CanonicalAssignmentFibre D second from
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, (splitRootEligible_canonicalAssignmentFibres_iff D first second mark
        hFree hRoot p.1 p.2 root).mpr hRoot⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).trans
    ((canonicalFreeAssignmentEquiv D first).symm.prodCongr (canonicalFreeAssignmentEquiv D second).symm)

end AssignmentFibres

section MarkMass

variable [DecidableEq ι]

/-- The distinct labels tested by the two positive exclusion horizons. -/
def rootEligibilityNeighbors (σ : Equiv.Perm ι) (periods : ℕ) (root : ι) : Finset ι :=
  ((Finset.range periods).image fun j ↦ (σ ^ (j + 1)) root) ∪
    ((Finset.range periods).image fun j ↦ (σ⁻¹ ^ (j + 1)) root)

theorem eligible_iff_rootEligibilityNeighbors (σ : Equiv.Perm ι) (periods : ℕ)
    (mark : ι → Bool) (root : ι) :
    Eligible σ periods mark root ↔ mark root = true ∧
      ∀ x ∈ rootEligibilityNeighbors σ periods root, mark x = false := by
  constructor
  · rintro ⟨hRoot, hMark⟩
    refine ⟨hRoot, fun x hx ↦ ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (hMark (j + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (hMark (j + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).2
  · rintro ⟨hRoot, hMark⟩
    refine ⟨hRoot, fun j hj hn ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hj' : j ∈ Finset.range periods := Finset.mem_range.mpr (by omega)
    exact ⟨hMark _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj', rfl⟩)),
      hMark _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj', rfl⟩))⟩

/-- The exact Bernoulli mass of the eligible-root constraint, taking
account of overlap between the two exclusion horizons and of short returns. -/
theorem markLaw_eligibleRoot [Fintype ι] (α : Icc (0 : ℝ) 1) (σ : Equiv.Perm ι)
    (periods : ℕ) (root : ι) :
    markLaw α {m | Eligible σ periods m root} =
      if root ∈ rootEligibilityNeighbors σ periods root then 0 else
        (unitInterval.toNNReal α : ℝ≥0∞) *
          (unitInterval.toNNReal (unitInterval.symm α) : ℝ≥0∞) ^ (rootEligibilityNeighbors σ periods root).card := by
  let W := rootEligibilityNeighbors σ periods root
  have hE : {m | Eligible σ periods m root} =
      {m | m root = true ∧ ∀ x ∈ W, m x = false} := by
    ext m
    exact eligible_iff_rootEligibilityNeighbors σ periods m root
  rw [hE]
  by_cases h : root ∈ W
  · rw [ite_eq_left h]
    have hEmpty : {m : ι → Bool | m root = true ∧ ∀ x ∈ W, m x = false} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro m ⟨hM, hW⟩
      exact Bool.noConfusion (hM.symm.trans (hW root h))
    rw [hEmpty, measure_empty]
  · rw [ite_eq_right h]
    simpa only [Finset.erase_insert h, Finset.card_insert_of_notMem h, Nat.add_sub_cancel] using
      (markLaw_single_mark α (s := insert root W) (Finset.mem_insert_self root W))

/-- The actual two-cut Bernoulli sum after forcing the root mark and
dividing by its probability. Only the distinct tested neighbors contribute
to the remaining mark factor. -/
theorem sum_forcedMarkWeights_eligibleRoot [Fintype ι] (α : Icc (0 : ℝ) 1)
    (hα : 0 < (α : ℝ)) (σ : Equiv.Perm ι) (periods : ℕ) (root : ι) :
    (∑ m : ι → Bool, (ENNReal.ofReal (α : ℝ))⁻¹ *
      ENNReal.ofReal (if Eligible σ periods m root then cuttingLabelProbability (fun _ ↦ (α : ℝ)) m else 0)) =
      if root ∈ rootEligibilityNeighbors σ periods root then 0 else
        (unitInterval.toNNReal (unitInterval.symm α) : ℝ≥0∞) ^ (rootEligibilityNeighbors σ periods root).card := by
  let C := (Finset.univ : Finset (ι → Bool)).filter (fun m ↦ Eligible σ periods m root)
  have hE : {m : ι → Bool | Eligible σ periods m root} = ⋃ m ∈ C, ({m} : Set (ι → Bool)) := by
    ext m
    simp [C]
  have hDis : (C : Set (ι → Bool)).PairwiseDisjoint (fun m ↦ ({m} : Set (ι → Bool))) := by
    intro a _ c _ hne
    exact Set.disjoint_singleton.mpr hne
  have hMass :
      (∑ m : ι → Bool, ENNReal.ofReal
        (if Eligible σ periods m root then cuttingLabelProbability (fun _ ↦ (α : ℝ)) m else 0)) =
        markLaw α {m | Eligible σ periods m root} := by
    rw [hE, measure_biUnion_finset hDis (fun m _ ↦ measurableSet_singleton m)]
    simp only [C, Finset.sum_filter, markLaw_singleton_eq_cuttingLabelProbability]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : Eligible σ periods m root <;> simp [h]
  rw [← Finset.mul_sum, hMass, markLaw_eligibleRoot]
  by_cases h : root ∈ rootEligibilityNeighbors σ periods root <;> simp only [h, ite_true, ite_false, mul_zero]
  have hMark : (unitInterval.toNNReal α : ℝ≥0∞) = ENNReal.ofReal (α : ℝ) := by
    rw [← unitInterval.coe_toNNReal α, ENNReal.ofReal_coe_nnreal]
  rw [hMark, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top, one_mul]

end MarkMass
end
end BoseEinstein.MarkedSegment

namespace BoseEinstein.OpenArmWholePeriodStitch

open OAI.HardSphere MarkedSegment

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The eligible physical leg label at the first cut, in the stitched
coordinate system. -/
def rootLeg (root : Fin b.particles) (hRoot : s.first.symm root ∈ s.active) : s.Active :=
  ⟨s.first.symm root, hRoot⟩

/-- First chronological piece of the outgoing root arm. -/
def rootOutgoingPiece (root : Fin b.particles) (hRoot : s.first.symm root ∈ s.active) :
    s.Arm × Fin (s.lengths.length + 1) :=
  ((s.rootLeg root hRoot, false), ⟨0, Nat.zero_lt_succ _⟩)

/-- Last chronological piece of the incoming root arm. -/
def rootIncomingPiece (root : Fin b.particles) (hRoot : s.first.symm root ∈ s.active) :
    s.Arm × Fin (s.lengths.length + 1) :=
  ((s.rootLeg root hRoot, true), Fin.last s.lengths.length)

@[simp] theorem edgeIndex_rootOutgoingPiece (root : Fin b.particles)
    (hRoot : s.first.symm root ∈ s.active) :
    s.edgeIndex (.inl (s.rootOutgoingPiece root hRoot)) = (true, s.first.symm root) := by
  simp [rootOutgoingPiece, wholePeriodChronologicalArmSlot, rootLeg]

@[simp] theorem edgeIndex_rootIncomingPiece (root : Fin b.particles)
    (hRoot : s.first.symm root ∈ s.active) :
    s.edgeIndex (.inl (s.rootIncomingPiece root hRoot)) = (false, s.second.symm root) := by
  simp only [rootIncomingPiece, edgeIndex_arm, wholePeriodChronologicalArmSlot, ite_true,
    Fin.val_cast, Fin.val_last, rootLeg, lengths_length, wholePeriodPieceSlot_before_center]
  congr 1
  simp [Equiv.Perm.mul_def]

/-- The prescribed open positions occur on the correct two stitched
arm pieces of the same original eligible mark. -/
theorem openRootSlotEndpoints_stitched_root (root : Fin b.particles)
    (hRoot : s.first.symm root ∈ s.active) (outgoing incoming : Torus b.side)
    (z : WholePeriodOpenRootData b root) :
    (wholePeriodOpenRootSlotEndpoints b root s.first s.second outgoing incoming z
      (s.edgeIndex (.inl (s.rootOutgoingPiece root hRoot)))).1 0 = outgoing ∧
    (wholePeriodOpenRootSlotEndpoints b root s.first s.second outgoing incoming z
      (s.edgeIndex (.inl (s.rootIncomingPiece root hRoot)))).2 0 = incoming := by
  simpa only [edgeIndex_rootOutgoingPiece, edgeIndex_rootIncomingPiece] using
    wholePeriodOpenRootSlotEndpoints_root b root s.first s.second outgoing incoming z

/-- The actual split-root pinned endpoint pairs coincide with the
diagonal pins on every stitched piece away from the two root attachments. -/
theorem openRootSlotEndpoints_stitched_eq_diagonal (root : Fin b.particles)
    (hRoot : s.first.symm root ∈ s.active) (outgoing incoming x : Torus b.side)
    (z : WholePeriodOpenRootData b root) (q : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior)
    (hOut : q ≠ .inl (s.rootOutgoingPiece root hRoot))
    (hIn : q ≠ .inl (s.rootIncomingPiece root hRoot)) :
    wholePeriodOpenRootSlotEndpoints b root s.first s.second outgoing incoming z (s.edgeIndex q) =
      wholePeriodSlotEndpoints b s.first s.second ((subperiodDiagonalEndpointEquiv b root).symm (x, z))
        (s.edgeIndex q) := by
  rw [← wholePeriodOpenRootSlotEndpoints_diag]
  apply wholePeriodOpenRootSlotEndpoints_eq_of_not_root
  rcases hq : s.edgeIndex q with ⟨c, i⟩
  cases c
  · change s.second i ≠ root
    intro hi
    have he : s.edgeIndex q = (false, s.second.symm root) := by
      rw [hq, ← hi, Equiv.symm_apply_apply]
    exact hIn (s.edgeIndex.injective (he.trans (s.edgeIndex_rootIncomingPiece root hRoot).symm))
  · change s.first i ≠ root
    intro hi
    have he : s.edgeIndex q = (true, s.first.symm root) := by
      rw [hq, ← hi, Equiv.symm_apply_apply]
    exact hOut (s.edgeIndex.injective (he.trans (s.edgeIndex_rootOutgoingPiece root hRoot).symm))

/-- Every exterior fibre of an eligible-root opening retains its original
stitched endpoint pair without any dependence on the root positions. -/
theorem openRootSlotEndpoints_stitched_exterior (root : Fin b.particles)
    (hRoot : s.first.symm root ∈ s.active) (outgoing incoming x : Torus b.side)
    (z : WholePeriodOpenRootData b root) (q : s.Exterior) :
    wholePeriodOpenRootSlotEndpoints b root s.first s.second outgoing incoming z q.val =
      s.exteriorEndpoints (s.vertexRecords ((subperiodDiagonalEndpointEquiv b root).symm (x, z))).2 q := by
  have h := s.openRootSlotEndpoints_stitched_eq_diagonal root hRoot outgoing incoming x z (.inr q)
    Sum.inr_ne_inl Sum.inr_ne_inl
  let e := (subperiodDiagonalEndpointEquiv b root).symm (x, z)
  have he : s.vertexRecords.symm ((s.vertexRecords e).1, (s.vertexRecords e).2) = e :=
    s.vertexRecords.symm_apply_apply e
  have hE := s.slotEndpoints_exterior (s.vertexRecords e).1 (s.vertexRecords e).2 q
  rw [he] at hE
  exact h.trans hE

private theorem rootLeg_notMem_armJointRange (root : Fin b.particles) (hRoot : s.first.symm root ∈ s.active) :
    (true, s.first.symm root) ∉ Set.range (wholePeriodArmJointAddress s.closure k s.Active) := by
  simpa only [wholePeriodPieceSlot_center, rootLeg] using
    (wholePeriodBoundary_not_mem_armJointRange s.eligible (s.rootLeg root hRoot) (Or.inr (Or.inl rfl)))

private theorem wholePeriodVertexPosition_diagonal_eq_of_ne_root (root : Fin b.particles)
    (x y : Torus b.side) (z : WholePeriodOpenRootData b root) (q : Bool × Fin b.particles)
    (h : q ≠ (true, s.first.symm root)) :
    wholePeriodVertexPosition b s.first ((subperiodDiagonalEndpointEquiv b root).symm (x, z)) q =
      wholePeriodVertexPosition b s.first ((subperiodDiagonalEndpointEquiv b root).symm (y, z)) q := by
  rcases q with ⟨c, i⟩
  cases c
  · rfl
  · have hi : s.first i ≠ root := fun he ↦ h (by rw [← he, Equiv.symm_apply_apply])
    change relabelConfiguration b s.first ((splitRootConfiguration b root).symm (x, z.2)) i =
      relabelConfiguration b s.first ((splitRootConfiguration b root).symm (y, z.2)) i
    rw [relabelConfiguration_apply, relabelConfiguration_apply]
    exact (mergeRootConfiguration_bath b root x z.2 ⟨s.first i, hi⟩).trans
      (mergeRootConfiguration_bath b root y z.2 ⟨s.first i, hi⟩).symm

/-- All strict joints in the stitched coordinates are shared by the two
root choices, even when their prescribed positions differ. -/
theorem vertexRecords_joint_diagonal_eq (root : Fin b.particles)
    (hRoot : s.first.symm root ∈ s.active) (x y : Torus b.side) (z : WholePeriodOpenRootData b root) :
    (s.vertexRecords ((subperiodDiagonalEndpointEquiv b root).symm (x, z))).1 =
      (s.vertexRecords ((subperiodDiagonalEndpointEquiv b root).symm (y, z))).1 := by
  funext a i j
  rw [Subsingleton.elim j 0, s.vertexRecords_joint, s.vertexRecords_joint]
  apply s.wholePeriodVertexPosition_diagonal_eq_of_ne_root
  intro h
  exact s.rootLeg_notMem_armJointRange root hRoot ⟨_, h⟩

/-- The fixed-root law uses the same chronological elementary pins as
the stitched full-arm chain with its own split endpoint. Its internal
joints come from one common joint array for the two arms. -/
theorem openRootSlotEndpoints_stitched_arm (root : Fin b.particles)
    (hRoot : s.first.symm root ∈ s.active) (outgoing incoming w : Torus b.side)
    (z : WholePeriodOpenRootData b root) (a : s.Arm) (i : Fin (s.lengths.length + 1)) :
    let x := if a.2 then incoming else outgoing
    let e := (subperiodDiagonalEndpointEquiv b root).symm (x, z)
    let pins := s.armEndpoints (s.vertexRecords e).2 a
    let joint := (s.vertexRecords ((subperiodDiagonalEndpointEquiv b root).symm (w, z))).1 a
    wholePeriodOpenRootSlotEndpoints b root s.first s.second outgoing incoming z (s.edgeIndex (.inl (a, i))) =
      (openArmFlatVertex ⟨1, b.side⟩ pins joint i.castSucc,
        openArmFlatVertex ⟨1, b.side⟩ pins joint i.succ) := by
  intro x e pins joint
  have hJoint := s.vertexRecords_joint_diagonal_eq root hRoot w x z
  have hSlots : wholePeriodOpenRootSlotEndpoints b root s.first s.second outgoing incoming z
      (s.edgeIndex (.inl (a, i))) = wholePeriodSlotEndpoints b s.first s.second e
        (s.edgeIndex (.inl (a, i))) := by
    by_cases hOut : (a, i) = s.rootOutgoingPiece root hRoot
    · have ha : a.2 = false := congrArg (fun p : s.Arm × Fin (s.lengths.length + 1) ↦ p.1.2) hOut
      have hx : x = outgoing := by simp [x, ha]
      simp only [e, hx, hOut, edgeIndex_rootOutgoingPiece, ← wholePeriodOpenRootSlotEndpoints_diag]
      rfl
    · by_cases hIn : (a, i) = s.rootIncomingPiece root hRoot
      · have ha : a.2 = true := congrArg (fun p : s.Arm × Fin (s.lengths.length + 1) ↦ p.1.2) hIn
        have hx : x = incoming := by simp [x, ha]
        simp only [e, hx, hIn, edgeIndex_rootIncomingPiece, ← wholePeriodOpenRootSlotEndpoints_diag]
        rfl
      · exact s.openRootSlotEndpoints_stitched_eq_diagonal root hRoot outgoing incoming x z (.inl (a, i))
          (fun h ↦ hOut (Sum.inl.inj h)) (fun h ↦ hIn (Sum.inl.inj h))
  have hStitch := s.slotEndpoints_arm (s.vertexRecords e).1 (s.vertexRecords e).2 a i
  rw [s.vertexRecords.symm_apply_apply] at hStitch
  exact hSlots.trans (by simpa only [pins, joint, hJoint] using hStitch)

end
end BoseEinstein.OpenArmWholePeriodStitch
