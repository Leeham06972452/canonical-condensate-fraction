import BoseEinstein.MarkedSegmentCutBuffers

/-!
# Whole-period arm reassignment and eligibility

Compress each directed path between consecutive marked vertices to its
length in legs. An incoming and an outgoing arm assignment specify the
two ends of each unchanged directed path.
-/

namespace BoseEinstein.MarkedSegment

open Set

/-- The successor permutation and directed distances on the marked vertices. -/
structure MarkedGapModel (M : Type*) where
  next : Equiv.Perm M
  outgoingLegs : M → ℕ
  positive : ∀ x, 0 < outgoingLegs x

namespace MarkedGapModel

variable {M : Type*} (G : MarkedGapModel M)

private theorem eq_of_next_outgoingLegs {G H : MarkedGapModel M}
    (hNext : G.next = H.next) (hLegs : G.outgoingLegs = H.outgoingLegs) : G = H := by
  cases G
  cases H
  cases hNext
  cases hLegs
  rfl

/-- The length of the path arriving from the preceding marked vertex. -/
def incomingLegs (x : M) : ℕ := G.outgoingLegs (G.next.symm x)

/-- Both adjacent marked gaps must exceed the number of periods removed at the mark. -/
def GapEligible (periods : ℕ) (x : M) : Prop :=
  periods < G.outgoingLegs x ∧ periods < G.incomingLegs x

/-- Assignments send each new mark name to its old arm name. Following the
old path from the assigned outgoing arm determines the assigned incoming arm. -/
def reassign (incoming outgoing : Equiv.Perm M) : MarkedGapModel M where
  next := (outgoing.trans G.next).trans incoming.symm
  outgoingLegs := G.outgoingLegs ∘ outgoing
  positive x := G.positive (outgoing x)

@[simp] theorem reassign_outgoingLegs (incoming outgoing : Equiv.Perm M) (x : M) :
    (G.reassign incoming outgoing).outgoingLegs x = G.outgoingLegs (outgoing x) := rfl

@[simp] theorem reassign_incomingLegs (incoming outgoing : Equiv.Perm M) (x : M) :
    (G.reassign incoming outgoing).incomingLegs x = G.incomingLegs (incoming x) := by
  change G.outgoingLegs (outgoing (((outgoing.trans G.next).trans incoming.symm).symm x)) = _
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, incomingLegs]

/-- Arbitrary assignments of arms to selected marks extend by identity on the exterior. -/
def reassignOn (selected : Set M) [DecidablePred (· ∈ selected)]
    (incoming outgoing : Equiv.Perm selected) : MarkedGapModel M :=
  G.reassign (Equiv.Perm.ofSubtype incoming) (Equiv.Perm.ofSubtype outgoing)

/-- Each exterior mark keeps both individual gap tests. -/
theorem reassignOn_exterior_gaps (selected : Set M) [DecidablePred (· ∈ selected)]
    (incoming outgoing : Equiv.Perm selected) {x : M} (hx : x ∉ selected) :
    (G.reassignOn selected incoming outgoing).outgoingLegs x = G.outgoingLegs x ∧
    (G.reassignOn selected incoming outgoing).incomingLegs x = G.incomingLegs x := by
  simp only [reassignOn, reassign_outgoingLegs, reassign_incomingLegs,
    Equiv.Perm.ofSubtype_apply_of_not_mem _ hx, and_self]

/-- Every pair of bijections on the eligible names leaves their eligibility
intact and leaves the eligibility of every exterior mark unchanged. -/
theorem reassignOn_gapEligible_iff (selected : Set M) [DecidablePred (· ∈ selected)]
    (incoming outgoing : Equiv.Perm selected) {periods : ℕ}
    (hSelected : ∀ x ∈ selected, G.GapEligible periods x) (x : M) :
    (G.reassignOn selected incoming outgoing).GapEligible periods x ↔ G.GapEligible periods x := by
  by_cases hx : x ∈ selected
  · have hOut := (hSelected _ (outgoing ⟨x, hx⟩).property).1
    have hIn := (hSelected _ (incoming ⟨x, hx⟩).property).2
    apply iff_of_true _ (hSelected x hx)
    simpa only [GapEligible, reassignOn, reassign_outgoingLegs, reassign_incomingLegs,
      Equiv.Perm.ofSubtype_apply_of_mem _ hx] using And.intro hOut hIn
  · obtain ⟨hOut, hIn⟩ := G.reassignOn_exterior_gaps selected incoming outgoing hx
    rw [GapEligible, GapEligible, hOut, hIn]

/-- Reassignment preserves the complete multiset of consecutive marked gap lengths. -/
theorem reassign_gap_multiset [Fintype M] (incoming outgoing : Equiv.Perm M) :
    (Finset.univ : Finset M).val.map (G.reassign incoming outgoing).outgoingLegs =
      (Finset.univ : Finset M).val.map G.outgoingLegs := by
  classical
  have hPerm : (Finset.univ : Finset M).map outgoing.toEmbedding = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact Finset.mem_map.mpr ⟨outgoing.symm x, Finset.mem_univ _, outgoing.apply_symm_apply x⟩
  have hMultiset : (Finset.univ : Finset M).val.map outgoing = (Finset.univ : Finset M).val :=
    congrArg Finset.val hPerm
  change (Finset.univ : Finset M).val.map (G.outgoingLegs ∘ outgoing) = _
  rw [← Multiset.map_map, hMultiset]

end MarkedGapModel

variable {ι : Type*}

private theorem inverse_pow_apply_pow (σ : Equiv.Perm ι) {j n : ℕ} (h : j ≤ n) (x : ι) :
    (σ⁻¹ ^ j) ((σ ^ n) x) = (σ ^ (n - j)) x := by
  calc
    _ = (σ⁻¹ ^ j) ((σ ^ (j + (n - j))) x) := by rw [Nat.add_sub_of_le h]
    _ = _ := by
      simp only [pow_add, ← Equiv.Perm.mul_apply, inv_pow, ← mul_assoc, inv_mul_cancel, one_mul]

private def IsFirstMarkedReturn (σ : Equiv.Perm ι) (mark : ι → Bool) (x : ι) (n : ℕ) : Prop :=
  0 < n ∧ mark ((σ ^ n) x) = true ∧ ∀ j : ℕ, 0 < j → j < n → mark ((σ ^ j) x) = false

private theorem isFirstMarkedReturn_reverse {σ : Equiv.Perm ι} {mark : ι → Bool} {x : ι} {n : ℕ}
    (hx : mark x = true) (hFirst : IsFirstMarkedReturn σ mark x n) :
    IsFirstMarkedReturn σ⁻¹ mark ((σ ^ n) x) n := by
  refine ⟨hFirst.1, ?_, ?_⟩
  · rw [inverse_pow_apply_pow σ le_rfl, Nat.sub_self, pow_zero, Equiv.Perm.one_apply]
    exact hx
  · intro j hj hLong
    rw [inverse_pow_apply_pow σ hLong.le]
    exact hFirst.2.2 _ (by omega) (by omega)

private theorem no_marked_before_iff_lt_of_first {σ : Equiv.Perm ι} {mark : ι → Bool}
    {x : ι} {n periods : ℕ} (hFirst : IsFirstMarkedReturn σ mark x n) :
    (∀ j : ℕ, 0 < j → j ≤ periods → mark ((σ ^ j) x) = false) ↔ periods < n := by
  constructor
  · intro h
    apply lt_of_not_ge
    intro hn
    have he := h n hFirst.1 hn
    rw [hFirst.2.1] at he
    contradiction
  · exact fun h j hj hj' ↦ hFirst.2.2 j hj (hj'.trans_lt h)

/-- If the edges of a gap model trace the first marked returns of a permutation,
its two adjacent gap tests are exactly the whole-period eligibility predicate. -/
theorem MarkedGapModel.gapEligible_iff_eligible {M : Type*} (G : MarkedGapModel M)
    (σ : Equiv.Perm ι) (mark : ι → Bool) (label : M → ι) (periods : ℕ)
    (hMarked : ∀ x, mark (label x) = true)
    (hNext : ∀ x, (σ ^ G.outgoingLegs x) (label x) = label (G.next x))
    (hClear : ∀ x j, 0 < j → j < G.outgoingLegs x → mark ((σ ^ j) (label x)) = false)
    (x : M) : G.GapEligible periods x ↔ Eligible σ periods mark (label x) := by
  have hForward (y : M) : IsFirstMarkedReturn σ mark (label y) (G.outgoingLegs y) :=
    ⟨G.positive y, (hNext y).symm ▸ hMarked (G.next y), hClear y⟩
  have hBackward : IsFirstMarkedReturn σ⁻¹ mark (label x) (G.incomingLegs x) := by
    have h := isFirstMarkedReturn_reverse (hMarked (G.next.symm x)) (hForward (G.next.symm x))
    rw [hNext, Equiv.apply_symm_apply] at h
    exact h
  rw [GapEligible, ← no_marked_before_iff_lt_of_first (hForward x),
    ← no_marked_before_iff_lt_of_first hBackward]
  exact ⟨fun h ↦ ⟨hMarked x, fun j hj₁ hj₂ ↦ ⟨h.1 j hj₁ hj₂, h.2 j hj₁ hj₂⟩⟩,
    fun h ↦ ⟨fun j hj₁ hj₂ ↦ (h.2 j hj₁ hj₂).1, fun j hj₁ hj₂ ↦ (h.2 j hj₁ hj₂).2⟩⟩

/-- Relink the raw phase-zero permutation. The outgoing assignment acts at
departure and the inverse incoming assignment acts at arrival, both fixing
unmarked vertices. -/
def reassignMarkedPerm (σ : Equiv.Perm ι) (mark : ι → Bool)
    (incoming outgoing : Equiv.Perm {x // mark x = true}) : Equiv.Perm ι :=
  ((Equiv.Perm.ofSubtype outgoing).trans σ).trans (Equiv.Perm.ofSubtype incoming.symm)

private theorem reassignMarkedPerm_pow_apply_of_noIntermediate
    (σ : Equiv.Perm ι) (mark : ι → Bool) (incoming outgoing : Equiv.Perm {x // mark x = true})
    (x : {x // mark x = true}) {n : ℕ} (hn : 0 < n)
    (hClear : ∀ j, 0 < j → j < n → mark ((σ ^ j) (outgoing x).val) = false) :
    (reassignMarkedPerm σ mark incoming outgoing ^ n) x.val =
      Equiv.Perm.ofSubtype incoming.symm ((σ ^ n) (outgoing x).val) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply]
    by_cases h : n = 0
    · subst n
      simp only [pow_zero, Equiv.Perm.one_apply, reassignMarkedPerm, Equiv.trans_apply,
        Equiv.Perm.ofSubtype_apply_of_mem outgoing x.property]
    · have hn' : 0 < n := Nat.pos_of_ne_zero h
      rw [ih hn' (fun j hj hLt ↦ hClear j hj (hLt.trans (Nat.lt_succ_self n)))]
      have hUnmarked : ¬ mark ((σ ^ n) (outgoing x).val) = true := by
        simp [hClear n hn' (Nat.lt_succ_self n)]
      simp only [reassignMarkedPerm, Equiv.trans_apply,
        Equiv.Perm.ofSubtype_apply_of_not_mem incoming.symm hUnmarked,
        Equiv.Perm.ofSubtype_apply_of_not_mem outgoing hUnmarked]

section Finite

variable [Fintype ι] (σ : Equiv.Perm ι) (mark : ι → Bool)

private theorem exists_marked_return (x : {x // mark x = true}) :
    ∃ n : ℕ, 0 < n ∧ mark ((σ ^ n) x.val) = true := by
  classical
  exact ⟨orderOf σ, orderOf_pos σ, by simpa only [pow_orderOf_eq_one, Equiv.Perm.one_apply] using x.property⟩

private noncomputable def firstMarkedReturn (x : {x // mark x = true}) : ℕ := by
  classical
  exact Nat.find (exists_marked_return σ mark x)

private theorem firstMarkedReturn_spec (x : {x // mark x = true}) :
    IsFirstMarkedReturn σ mark x.val (firstMarkedReturn σ mark x) := by
  classical
  have hFound := Nat.find_spec (exists_marked_return σ mark x)
  refine ⟨hFound.1, hFound.2, ?_⟩
  intro j hj hLt
  have hMin := Nat.find_min (exists_marked_return σ mark x) hLt
  cases he : mark ((σ ^ j) x.val)
  · rfl
  · exact (hMin ⟨hj, he⟩).elim

private theorem firstMarkedReturn_eq_of_first (x : {x // mark x = true}) {n : ℕ}
    (h : IsFirstMarkedReturn σ mark x.val n) : firstMarkedReturn σ mark x = n := by
  classical
  unfold firstMarkedReturn
  refine (Nat.find_eq_iff (exists_marked_return σ mark x)).mpr ⟨⟨h.1, h.2.1⟩, ?_⟩
  intro j hj he
  have hFalse := h.2.2 j he.1 hj
  rw [he.2] at hFalse
  contradiction

private noncomputable def firstMarkedNext (x : {x // mark x = true}) : {x // mark x = true} :=
  ⟨(σ ^ firstMarkedReturn σ mark x) x.val, (firstMarkedReturn_spec σ mark x).2.1⟩

private theorem firstMarkedNext_inv (x : {x // mark x = true}) :
    firstMarkedNext σ⁻¹ mark (firstMarkedNext σ mark x) = x := by
  let y := firstMarkedNext σ mark x
  have hReverse := isFirstMarkedReturn_reverse x.property (firstMarkedReturn_spec σ mark x)
  have hReturn := firstMarkedReturn_eq_of_first σ⁻¹ mark y hReverse
  apply Subtype.ext
  change (σ⁻¹ ^ firstMarkedReturn σ⁻¹ mark y) y.val = x.val
  rw [hReturn]
  change (σ⁻¹ ^ firstMarkedReturn σ mark x) ((σ ^ firstMarkedReturn σ mark x) x.val) = x.val
  rw [inverse_pow_apply_pow σ le_rfl, Nat.sub_self, pow_zero, Equiv.Perm.one_apply]

/-- Compress an actual finite permutation to its marked vertices, including
cycles that return to their only marked vertex. -/
noncomputable def markedGapModelOfPerm : MarkedGapModel {x // mark x = true} where
  next :=
    { toFun := firstMarkedNext σ mark
      invFun := firstMarkedNext σ⁻¹ mark
      left_inv := firstMarkedNext_inv σ mark
      right_inv := fun x ↦ by simpa only [inv_inv] using firstMarkedNext_inv σ⁻¹ mark x }
  outgoingLegs := firstMarkedReturn σ mark
  positive x := (firstMarkedReturn_spec σ mark x).1

theorem markedGapModelOfPerm_gapEligible_iff (periods : ℕ) (x : {x // mark x = true}) :
    (markedGapModelOfPerm σ mark).GapEligible periods x ↔ Eligible σ periods mark x.val :=
  (markedGapModelOfPerm σ mark).gapEligible_iff_eligible σ mark Subtype.val periods
    (fun x ↦ x.property) (fun _ ↦ rfl) (fun x ↦ (firstMarkedReturn_spec σ mark x).2.2) x

private theorem reassignMarkedPerm_isFirstMarkedReturn
    (incoming outgoing : Equiv.Perm {x // mark x = true}) (x : {x // mark x = true}) :
    IsFirstMarkedReturn (reassignMarkedPerm σ mark incoming outgoing) mark x.val
      (firstMarkedReturn σ mark (outgoing x)) := by
  have hFirst := firstMarkedReturn_spec σ mark (outgoing x)
  refine ⟨hFirst.1, ?_, ?_⟩
  · rw [reassignMarkedPerm_pow_apply_of_noIntermediate σ mark incoming outgoing x hFirst.1 hFirst.2.2,
      Equiv.Perm.ofSubtype_apply_of_mem incoming.symm hFirst.2.1]
    exact (incoming.symm ⟨_, hFirst.2.1⟩).property
  · intro j hj hLt
    rw [reassignMarkedPerm_pow_apply_of_noIntermediate σ mark incoming outgoing x hj
      (fun q hq hqj ↦ hFirst.2.2 q hq (hqj.trans hLt))]
    have hFalse := hFirst.2.2 j hj hLt
    have hNot : ¬ mark ((σ ^ j) (outgoing x).val) = true := by simp [hFalse]
    rwa [Equiv.Perm.ofSubtype_apply_of_not_mem incoming.symm hNot]

/-- Compressing the raw relinked permutation gives precisely the reassigned
gap model. This includes paths whose only marked vertex is their original start. -/
theorem markedGapModelOfPerm_reassignMarkedPerm
    (incoming outgoing : Equiv.Perm {x // mark x = true}) :
    markedGapModelOfPerm (reassignMarkedPerm σ mark incoming outgoing) mark =
      (markedGapModelOfPerm σ mark).reassign incoming outgoing := by
  let σ' := reassignMarkedPerm σ mark incoming outgoing
  have hLegs (x : {x // mark x = true}) :
      firstMarkedReturn σ' mark x = firstMarkedReturn σ mark (outgoing x) :=
    firstMarkedReturn_eq_of_first σ' mark x (reassignMarkedPerm_isFirstMarkedReturn σ mark incoming outgoing x)
  have hNext : (markedGapModelOfPerm σ' mark).next =
      ((markedGapModelOfPerm σ mark).reassign incoming outgoing).next := by
    ext x
    change (σ' ^ firstMarkedReturn σ' mark x) x.val =
      (incoming.symm (firstMarkedNext σ mark (outgoing x))).val
    rw [hLegs]
    have hFirst := firstMarkedReturn_spec σ mark (outgoing x)
    rw [reassignMarkedPerm_pow_apply_of_noIntermediate σ mark incoming outgoing x hFirst.1 hFirst.2.2]
    exact Equiv.Perm.ofSubtype_apply_of_mem incoming.symm hFirst.2.1
  have hOutgoing : (markedGapModelOfPerm σ' mark).outgoingLegs =
      ((markedGapModelOfPerm σ mark).reassign incoming outgoing).outgoingLegs := funext hLegs
  exact MarkedGapModel.eq_of_next_outgoingLegs hNext hOutgoing

/-- For any pair of assignments of eligible arms in a finite permutation,
the reassigned marked-gap model carries exactly the original eligibility set. -/
theorem markedGapModelOfPerm_reassignOn_gapEligible_iff
    (selected : Set {x // mark x = true}) [DecidablePred (· ∈ selected)]
    (incoming outgoing : Equiv.Perm selected) {periods : ℕ}
    (hSelected : ∀ x ∈ selected, Eligible σ periods mark x.val) (x : {x // mark x = true}) :
    ((markedGapModelOfPerm σ mark).reassignOn selected incoming outgoing).GapEligible periods x ↔
      Eligible σ periods mark x.val :=
  ((markedGapModelOfPerm σ mark).reassignOn_gapEligible_iff selected incoming outgoing
    (fun y hy ↦ (markedGapModelOfPerm_gapEligible_iff σ mark periods y).mpr (hSelected y hy)) x).trans
    (markedGapModelOfPerm_gapEligible_iff σ mark periods x)

/-- Reassign only the chosen eligible names, fixing all other arm assignments. -/
def reassignWholePeriodPerm (selected : Set {x // mark x = true}) [DecidablePred (· ∈ selected)]
    (incoming outgoing : Equiv.Perm selected) : Equiv.Perm ι :=
  reassignMarkedPerm σ mark (Equiv.Perm.ofSubtype incoming) (Equiv.Perm.ofSubtype outgoing)

/-- The raw relinked permutation has the same eligibility predicate on every vertex. -/
theorem eligible_reassignWholePeriodPerm_iff
    (selected : Set {x // mark x = true}) [DecidablePred (· ∈ selected)]
    (incoming outgoing : Equiv.Perm selected) {periods : ℕ}
    (hSelected : ∀ x ∈ selected, Eligible σ periods mark x.val) (x : ι) :
    Eligible (reassignWholePeriodPerm σ mark selected incoming outgoing) periods mark x ↔
      Eligible σ periods mark x := by
  by_cases hx : mark x = true
  · let y : {x // mark x = true} := ⟨x, hx⟩
    have hModel := markedGapModelOfPerm_reassignMarkedPerm σ mark
      (Equiv.Perm.ofSubtype incoming) (Equiv.Perm.ofSubtype outgoing)
    change markedGapModelOfPerm (reassignWholePeriodPerm σ mark selected incoming outgoing) mark =
      (markedGapModelOfPerm σ mark).reassignOn selected incoming outgoing at hModel
    rw [← markedGapModelOfPerm_gapEligible_iff _ mark periods y, hModel]
    exact markedGapModelOfPerm_reassignOn_gapEligible_iff σ mark selected incoming outgoing hSelected y
  · exact ⟨fun h ↦ (hx h.1).elim, fun h ↦ (hx h.1).elim⟩

end Finite

end BoseEinstein.MarkedSegment
