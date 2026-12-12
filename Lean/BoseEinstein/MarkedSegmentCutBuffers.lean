import BoseEinstein.MarkedSegmentCounting
import Mathlib

/-!
# The cuts and arms of an eligible segment

In the whole-period construction, the cut indexed by zero is the incoming
anchor. Its orbit label is that of the preceding phase-zero vertex. An even
cut is at phase `β / 2`, and an odd cut is at phase zero. The subperiod
construction uses the terminal and initial parts of consecutive legs.
-/

namespace BoseEinstein.MarkedSegment

variable {ι : Type*}

/-- The full segment lasts an odd number of periods. Each arm contains that
many elementary half-periods. -/
def halfPieces (k : ℕ) : ℕ := 2 * k + 1

/-- Phase tag and orbit label of the `n`th cut, counted from the incoming anchor. -/
def wholeCut (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) : ℕ × ι :=
  (n % 2, (σ⁻¹ ^ (k + 1)) ((σ ^ ((n + 1) / 2)) x))

@[simp] theorem wholeCut_center (σ : Equiv.Perm ι) (k : ℕ) (x : ι) :
    wholeCut σ k x (halfPieces k) = (1, x) := by
  have hi : (halfPieces k + 1) / 2 = k + 1 := by unfold halfPieces; omega
  have hp : halfPieces k % 2 = 1 := by unfold halfPieces; omega
  simp [wholeCut, hi, hp, ← Equiv.Perm.mul_apply, inv_pow]

/-- Starting an elementary piece at a half-period cut leads to phase zero on
the next leg. Starting at phase zero leads to the half-period on that leg. -/
def nextHalfCut (σ : Equiv.Perm ι) (q : ℕ × ι) : ℕ × ι :=
  if q.1 = 0 then (1, σ q.2) else (0, q.2)

theorem nextHalfCut_wholeCut (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) :
    nextHalfCut σ (wholeCut σ k x n) = wholeCut σ k x (n + 1) := by
  by_cases h : n % 2 = 0
  · have hp : (n + 1) % 2 = 1 := by omega
    have hi : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
    have hc : Commute σ (σ⁻¹ ^ (k + 1)) := (Commute.inv_right (Commute.refl σ)).pow_right _
    simp only [nextHalfCut, wholeCut, h, hp, hi, ite_true]
    rw [pow_succ' σ ((n + 1) / 2)]
    simp only [← Equiv.Perm.mul_apply]
    rw [← mul_assoc, hc.eq, mul_assoc]
  · have hp : (n + 1) % 2 = 0 := by omega
    have hi : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
    simp [nextHalfCut, wholeCut, h, hp, hi]

/-- No two places in the family of eligible segments name the same cut
vertex. In particular, an eligible segment cannot wrap onto itself. -/
theorem eq_of_wholeCut_eq {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {x y : ι} {n m : ℕ} (hx : Eligible σ (halfPieces k) mark x)
    (hy : Eligible σ (halfPieces k) mark y) (hn : n ≤ 2 * halfPieces k)
    (hm : m ≤ 2 * halfPieces k) (he : wholeCut σ k x n = wholeCut σ k y m) :
    x = y ∧ n = m := by
  have hphase : n % 2 = m % 2 := congrArg Prod.fst he
  obtain ⟨hxy, hleg⟩ := eq_of_eligible_window_eq hx hy
    (i := (n + 1) / 2) (j := (m + 1) / 2) (offset := k + 1)
    (by omega) (by omega) (congrArg Prod.snd he)
  exact ⟨hxy, by omega⟩

/-- Time of a cut relative to the central mark. -/
noncomputable def wholeCutTime (β : ℝ) (k n : ℕ) : ℝ :=
  ((n : ℝ) - halfPieces k) * (β / 2)

theorem wholeCutTime_anchors (β : ℝ) (k : ℕ) :
    wholeCutTime β k 0 = -((halfPieces k : ℝ) * β / 2) ∧
    wholeCutTime β k (halfPieces k) = 0 ∧
    wholeCutTime β k (2 * halfPieces k) = (halfPieces k : ℝ) * β / 2 := by
  simp only [wholeCutTime, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · ring
  constructor <;> ring

/-- The incoming arm is read from its incoming anchor toward the mark. -/
def incomingWholeCut (σ : Equiv.Perm ι) (k : ℕ) (x : ι)
    (n : Fin (halfPieces k + 1)) : ℕ × ι :=
  wholeCut σ k x n

/-- The outgoing arm is likewise read from its anchor toward the mark. -/
def outgoingWholeCut (σ : Equiv.Perm ι) (k : ℕ) (x : ι)
    (n : Fin (halfPieces k + 1)) : ℕ × ι :=
  wholeCut σ k x (2 * halfPieces k - n)

theorem incomingWholeCut_eq_outgoingWholeCut_iff {σ : Equiv.Perm ι} {k : ℕ}
    {mark : ι → Bool} {x y : ι} (hx : Eligible σ (halfPieces k) mark x)
    (hy : Eligible σ (halfPieces k) mark y) (n m : Fin (halfPieces k + 1)) :
    incomingWholeCut σ k x n = outgoingWholeCut σ k y m ↔
      x = y ∧ n.val = halfPieces k ∧ m.val = halfPieces k := by
  have hn : n.val ≤ halfPieces k := by have := n.isLt; omega
  have hm : m.val ≤ halfPieces k := by have := m.isLt; omega
  change wholeCut σ k x n.val = wholeCut σ k y (2 * halfPieces k - m.val) ↔ _
  constructor
  · intro h
    obtain ⟨hxy, hnm⟩ := eq_of_wholeCut_eq hx hy (by omega) (by omega) h
    exact ⟨hxy, by omega, by omega⟩
  · rintro ⟨rfl, hn', hm'⟩
    rw [hn', hm', show 2 * halfPieces k - halfPieces k = halfPieces k by omega]

/-- The disjoint interiors of the incoming and outgoing arms exhaust the
elementary half-periods of the full segment. -/
theorem wholeArm_piece_partition (k n : ℕ) (hn : n < 2 * halfPieces k) :
    (n < halfPieces k ∧ ¬ halfPieces k ≤ n) ∨
      (halfPieces k ≤ n ∧ n - halfPieces k < halfPieces k) := by
  omega

/-- A single indicated mark in an enlarged block constructs two arm
windows with exactly one shared cut, namely the indicated mark. -/
theorem cut_windows_of_single_mark [DecidableEq ι] {σ : Equiv.Perm ι} {k : ℕ}
    {mark : ι → Bool} {block : Finset ι} {x : ι} (hx : mark x = true)
    (hfalse : ∀ y ∈ block.erase x, mark y = false)
    (hwindow : ∀ j : ℕ, 0 < j → j ≤ halfPieces k →
      (σ ^ j) x ∈ block.erase x ∧ (σ⁻¹ ^ j) x ∈ block.erase x)
    (n m : Fin (halfPieces k + 1)) :
    incomingWholeCut σ k x n = outgoingWholeCut σ k x m ↔
      n.val = halfPieces k ∧ m.val = halfPieces k := by
  have he := eligible_of_single_mark hx hfalse hwindow
  simpa only [true_and, eq_self] using incomingWholeCut_eq_outgoingWholeCut_iff he he n m

/-- The physical position at a cut, expressed using an original leg and
its initial or middle phase. -/
noncomputable def wholeCutPosition {X : Type*}
    (γ : ι → ℝ → X) (β : ℝ) (q : ℕ × ι) : X :=
  γ q.2 (if q.1 = 0 then β / 2 else 0)

/-- An elementary path on the selected leg, evaluated at time elapsed
since the cut. -/
noncomputable def wholePiecePath {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) (t : ℝ) : X :=
  let q := wholeCut σ k x n
  γ q.2 ((if q.1 = 0 then β / 2 else 0) + t)

/-- The elementary paths concatenate at their cut positions using the
original permutation boundary condition on the full legs. -/
theorem wholePiecePath_endpoints {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (σ : Equiv.Perm ι) (hjoin : ∀ x, γ x β = γ (σ x) 0)
    (k : ℕ) (x : ι) (n : ℕ) :
    wholePiecePath γ β σ k x n 0 = wholeCutPosition γ β (wholeCut σ k x n) ∧
    wholePiecePath γ β σ k x n (β / 2) =
      wholeCutPosition γ β (wholeCut σ k x (n + 1)) := by
  constructor
  · simp [wholePiecePath, wholeCutPosition]
  · rw [← nextHalfCut_wholeCut]
    by_cases h : (wholeCut σ k x n).1 = 0
    · simp [wholePiecePath, wholeCutPosition, nextHalfCut, h, hjoin,
        show β / 2 + β / 2 = β by ring]
    · simp [wholePiecePath, wholeCutPosition, nextHalfCut, h]

/-- Equal time modulo the physical period. -/
def EqualPhase (β t s : ℝ) : Prop :=
  ∃ j : ℤ, t - s = (j : ℝ) * β

/-- The elapsed time and the phase encoded in the cut tag agree
modulo one physical period. -/
theorem wholeCutTime_equalPhase (β : ℝ) (k n : ℕ) :
    EqualPhase β (wholeCutTime β k n) (if n % 2 = 0 then β / 2 else 0) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, n / 2 = q := ⟨n / 2, rfl⟩
  by_cases h : n % 2 = 0
  · have hn : (n : ℝ) = 2 * (q : ℝ) := by
      exact_mod_cast (show n = 2 * q by omega)
    refine ⟨(q : ℤ) - (k : ℤ) - 1, ?_⟩
    simp only [h, ite_true, wholeCutTime, halfPieces]
    push_cast
    rw [hn]
    ring
  · have hn : (n : ℝ) = 2 * (q : ℝ) + 1 := by
      exact_mod_cast (show n = 2 * q + 1 by omega)
    refine ⟨(q : ℤ) - (k : ℤ), ?_⟩
    simp [h, wholeCutTime, halfPieces, hn]
    ring

theorem eq_of_equalPhase_of_abs_sub_lt {β s t : ℝ} (hβ : 0 < β)
    (hphase : EqualPhase β t s) (hsmall : |t - s| < β) : t = s := by
  obtain ⟨j, hj⟩ := hphase
  rw [hj, abs_mul, abs_of_pos hβ] at hsmall
  have hreal : |(j : ℝ)| < 1 := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right h hβ.le
    linarith
  have hint : |j| < 1 := by exact_mod_cast hreal
  obtain ⟨hjlo, hjhi⟩ := abs_lt.mp hint
  have hzero : j = 0 := by omega
  simpa [hzero, sub_eq_zero] using hj

/-- The incoming and outgoing parts of a subperiod segment adjacent to mark
`x` belong to the predecessor and successor leg, respectively. -/
def subperiodLeg (σ : Equiv.Perm ι) (x : ι) (incoming : Bool) : ι :=
  if incoming then σ.symm x else x

@[simp] theorem subperiodLeg_incoming_end (σ : Equiv.Perm ι) (x : ι) :
    σ (subperiodLeg σ x true) = subperiodLeg σ x false := by
  simp [subperiodLeg]

theorem subperiodLeg_injective (σ : Equiv.Perm ι) (incoming : Bool) :
    Function.Injective (fun x ↦ subperiodLeg σ x incoming) := by
  cases incoming
  · exact fun _ _ h ↦ h
  · exact σ.symm.injective

/-- A subperiod arm on its original leg, read from the anchor toward
the common mark. -/
noncomputable def subperiodArmPath {X : Type*} (γ : ι → ℝ → X) (β T : ℝ)
    (σ : Equiv.Perm ι) (x : ι) (incoming : Bool) (t : ℝ) : X :=
  γ (subperiodLeg σ x incoming) (if incoming then β - T + t else T - t)

theorem subperiodArmPath_endpoints {X : Type*} (γ : ι → ℝ → X) (β T : ℝ)
    (σ : Equiv.Perm ι) (hjoin : ∀ x, γ x β = γ (σ x) 0) (x : ι) :
    subperiodArmPath γ β T σ x true 0 = γ (σ.symm x) (β - T) ∧
    subperiodArmPath γ β T σ x false 0 = γ x T ∧
    ∀ incoming, subperiodArmPath γ β T σ x incoming T = γ x 0 := by
  refine ⟨by simp [subperiodArmPath, subperiodLeg],
    by simp [subperiodArmPath, subperiodLeg], ?_⟩
  intro incoming
  cases incoming
  · simp [subperiodArmPath, subperiodLeg]
  · simp [subperiodArmPath, subperiodLeg, hjoin, show β - T + T = β by ring]

/-- A leg's initial part `[0, T]` and terminal part `[β - T, β]`
belong to distinct cut windows. -/
theorem subperiodLeg_windows_disjoint {β T : ℝ} (hT : 2 * T < β) :
    Disjoint (Set.Icc 0 T) (Set.Icc (β - T) β) := by
  rw [Set.disjoint_left]
  rintro t ⟨_, ht⟩ ⟨ht', _⟩
  linarith

/-- A subperiod segment has only one time at each phase. -/
theorem subperiod_eq_of_equalPhase {β T t s : ℝ} (hshort : 2 * T < β)
    (ht : t ∈ Set.Icc (-T) T) (hs : s ∈ Set.Icc (-T) T)
    (hp : EqualPhase β t s) : t = s := by
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  apply eq_of_equalPhase_of_abs_sub_lt (by linarith) hp
  exact abs_lt.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩

/-- The exterior has no equal-phase overlap with either arm interior
in the subperiod construction. -/
theorem subperiodExterior_not_equalPhase {β T t s : ℝ} (hT : 0 < T)
    (hshort : 2 * T < β) (ht : t ∈ Set.Ioo (-T) T)
    (hs : s ∈ Set.Icc T (β - T)) : ¬ EqualPhase β t s := by
  intro h
  have habs : |t - s| < β := abs_lt.mpr ⟨by linarith [ht.1, hs.2],
    by linarith [ht.2, hs.1]⟩
  have hts := eq_of_equalPhase_of_abs_sub_lt (by linarith) h habs
  linarith [ht.2, hs.1]

/-- Pieces on opposite sides of a cut have no equal-phase overlap, provided
the sum of their buffer lengths is strictly less than one period. Cuts
shared with an exterior piece and marks shared by two arms use this fact. -/
theorem oppositeCutBuffers_not_equalPhase {β cut left right t s : ℝ}
    (hleft : 0 ≤ left) (hright : 0 ≤ right) (hshort : left + right < β)
    (ht : t ∈ Set.Ico (cut - left) cut) (hs : s ∈ Set.Ioc cut (cut + right)) :
    ¬ EqualPhase β t s := by
  intro h
  have habs : |t - s| < β := abs_lt.mpr ⟨by linarith [ht.1, hs.2],
    by linarith [ht.2, hs.1]⟩
  have hts := eq_of_equalPhase_of_abs_sub_lt (by linarith) h habs
  linarith [ht.2, hs.1]

/-- The opposite-side buffer test is independent of which period is
used to represent the common phase of the two cuts. -/
theorem oppositeEqualPhaseCutBuffers_not_equalPhase {β a b left right t s : ℝ}
    (hleft : 0 ≤ left) (hright : 0 ≤ right) (hshort : left + right < β)
    (hcuts : EqualPhase β a b)
    (ht : t ∈ Set.Ico (a - left) a) (hs : s ∈ Set.Ioc b (b + right)) :
    ¬ EqualPhase β t s := by
  rintro ⟨j, hj⟩
  obtain ⟨k, hk⟩ := hcuts
  have ht' : t - a ∈ Set.Ico (0 - left) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs' : s - b ∈ Set.Ioc 0 (0 + right) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  apply oppositeCutBuffers_not_equalPhase hleft hright hshort ht' hs'
  refine ⟨j - k, ?_⟩
  push_cast
  rw [sub_mul]
  linarith

end BoseEinstein.MarkedSegment
