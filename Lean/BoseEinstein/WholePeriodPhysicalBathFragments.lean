import BoseEinstein.OpenArmPinnedChain

/-! # Equal-phase fragments of the whole-period arm cut -/

namespace BoseEinstein.MarkedSegment

open Set
open OAI.HardSphere.Wiener (Time)

noncomputable section

/-- Within one half-phase class two pieces have equal phase exactly at
the same elapsed parameter. Opposite half-phase classes can meet only
at opposite endpoints of their elementary pieces. -/
theorem wholePiece_equalPhase_iff {β : ℝ} (hβ : 0 < β) (k n m : ℕ)
    {u v : ℝ} (hu : u ∈ Icc 0 (β / 2)) (hv : v ∈ Icc 0 (β / 2)) :
    EqualPhase β (wholeCutTime β k n + u) (wholeCutTime β k m + v) ↔
      (n % 2 = m % 2 ∧ u = v) ∨
        (n % 2 ≠ m % 2 ∧ ((u = 0 ∧ v = β / 2) ∨ (u = β / 2 ∧ v = 0))) := by
  constructor
  · rintro ⟨j, hj⟩
    let d : ℤ := (n : ℤ) - (m : ℤ) - 2 * j
    have hd : (d : ℝ) * (β / 2) = v - u := by
      dsimp only [d]
      push_cast
      unfold wholeCutTime at hj
      nlinarith only [hj]
    have hLo : -1 ≤ (d : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right (show 0 < β / 2 by positivity)).mp
      rw [hd]
      linarith [hv.1, hu.2]
    have hHi : (d : ℝ) ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_right (show 0 < β / 2 by positivity)).mp
      rw [hd]
      linarith [hu.1, hv.2]
    have hIntLo : -1 ≤ d := by exact_mod_cast hLo
    have hIntHi : d ≤ 1 := by exact_mod_cast hHi
    have hParity : n % 2 = m % 2 ↔ d % 2 = 0 := by
      dsimp only [d]
      omega
    rcases (show d = 0 ∨ d = 1 ∨ d = -1 by omega) with h0 | h1 | hneg
    · left
      refine ⟨hParity.mpr (by omega), ?_⟩
      rw [h0] at hd
      norm_num at hd
      linarith only [hd]
    · right
      refine ⟨fun he ↦ by have := hParity.mp he; omega, Or.inl ?_⟩
      rw [h1] at hd
      norm_num at hd
      exact ⟨by linarith [hu.1, hv.2], by linarith [hu.1, hv.2]⟩
    · right
      refine ⟨fun he ↦ by have := hParity.mp he; omega, Or.inr ?_⟩
      rw [hneg] at hd
      norm_num at hd
      exact ⟨by linarith [hu.2, hv.1], by linarith [hu.2, hv.1]⟩
  · intro hp
    have construct (d : ℤ) (hInt : ((n : ℤ) - (m : ℤ) - d) % 2 = 0)
        (hd : (d : ℝ) * (β / 2) = v - u) :
        EqualPhase β (wholeCutTime β k n + u) (wholeCutTime β k m + v) := by
      let j : ℤ := ((n : ℤ) - (m : ℤ) - d) / 2
      have hJ : (n : ℤ) - (m : ℤ) = 2 * j + d := by dsimp only [j]; omega
      have hJ' : (n : ℝ) - (m : ℝ) = 2 * (j : ℝ) + (d : ℝ) := by exact_mod_cast hJ
      have hScale := congrArg (fun w : ℝ ↦ w * (β / 2)) hJ'
      refine ⟨j, ?_⟩
      unfold wholeCutTime
      nlinarith only [hd, hScale]
    rcases hp with ⟨hp, rfl⟩ | ⟨hp, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
    · exact construct 0 (by omega) (by simp)
    · refine construct 1 (by omega) ?_
      rw [h0, h1]
      norm_num
    · refine construct (-1) (by omega) ?_
      rw [h1, h0]
      norm_num

/-- In opposite endpoint buffers the only equal-phase time is the
endpoint joint itself. Displacement into either piece rules it out. -/
theorem wholePiece_oppositeBuffers_equalPhase_iff {β : ℝ} (hβ : 0 < β) (k n m : ℕ)
    {u v left right : ℝ} (hu : u ∈ Icc 0 (β / 2)) (hv : v ∈ Icc 0 (β / 2))
    (hRight : 0 ≤ right) (hShort : left + right < β / 2)
    (huBuffer : u ≤ left) (hvBuffer : β / 2 - right ≤ v) :
    EqualPhase β (wholeCutTime β k n + u) (wholeCutTime β k m + v) ↔
      n % 2 ≠ m % 2 ∧ u = 0 ∧ v = β / 2 := by
  rw [wholePiece_equalPhase_iff hβ k n m hu hv]
  constructor
  · rintro (⟨_, he⟩ | ⟨hp, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩)
    · linarith only [huBuffer, hvBuffer, hShort, he]
    · exact ⟨hp, hu, hv⟩
    · linarith only [hu, huBuffer, hRight, hShort]
  · rintro ⟨hp, hu, hv⟩
    exact Or.inr ⟨hp, Or.inl ⟨hu, hv⟩⟩

/-- Cut address of the original left or right endpoint of an
elementary half-period, in its original forward orientation. -/
def wholePiecePinAddress {ι : Type*} (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) (b : Bool) :
    ℕ × ι := wholeCut σ k x (n + if b then 1 else 0)

theorem wholePiecePath_pin {ι X : Type*} (γ : ι → ℝ → X) (β : ℝ) (σ : Equiv.Perm ι)
    (hJoin : ∀ x, γ x β = γ (σ x) 0) (k : ℕ) (x : ι) (n : ℕ) (b : Bool) :
    wholePiecePath γ β σ k x n (if b then β / 2 else 0) =
      wholeCutPosition γ β (wholePiecePinAddress σ k x n b) := by
  cases b
  · simpa only [wholePiecePinAddress, Bool.false_eq_true, ite_false, Nat.add_zero] using
      (wholePiecePath_endpoints γ β σ hJoin k x n).1
  · exact (wholePiecePath_endpoints γ β σ hJoin k x n).2

/-- At the same side of a cut, distinct eligible segment pieces have
distinct pin addresses. The separation test can use these addresses. -/
theorem wholePiecePinAddress_sameSide_iff {ι : Type*} {σ : Equiv.Perm ι} {k : ℕ}
    {mark : ι → Bool} {x y : ι} {n m : ℕ} (hx : Eligible σ (halfPieces k) mark x)
    (hy : Eligible σ (halfPieces k) mark y) (hn : n < 2 * halfPieces k) (hm : m < 2 * halfPieces k)
    (b : Bool) :
    wholePiecePinAddress σ k x n b = wholePiecePinAddress σ k y m b ↔ x = y ∧ n = m := by
  unfold wholePiecePinAddress
  have hn' : n + (if b then 1 else 0) ≤ 2 * halfPieces k := by split <;> omega
  have hm' : m + (if b then 1 else 0) ≤ 2 * halfPieces k := by split <;> omega
  constructor
  · intro he
    obtain ⟨hxy, hnm⟩ := eq_of_wholeCut_eq hx hy hn' hm' he
    exact ⟨hxy, Nat.add_right_cancel hnm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A shared opposite-side pin is exactly the same original cut between
consecutive slots of one eligible segment. -/
theorem wholePiecePinAddress_oppositeSide_iff {ι : Type*} {σ : Equiv.Perm ι} {k : ℕ}
    {mark : ι → Bool} {x y : ι} {n m : ℕ} (hx : Eligible σ (halfPieces k) mark x)
    (hy : Eligible σ (halfPieces k) mark y) (hn : n < 2 * halfPieces k) (hm : m < 2 * halfPieces k) :
    wholePiecePinAddress σ k x n true = wholePiecePinAddress σ k y m false ↔ x = y ∧ n + 1 = m := by
  change wholeCut σ k x (n + 1) = wholeCut σ k y m ↔ _
  exact ⟨eq_of_wholeCut_eq hx hy (by omega) hm.le, fun ⟨hxy, hnm⟩ ↦ by rw [hxy, hnm]⟩

/-- For different half-phase classes the whole-period contact test
keeps only the two possible endpoint pairs with different cut addresses.
Within the same class it also removes the diagonal of a piece with itself. -/
def wholePiecePhysicalOverlap {ι : Type*} (β : ℝ) (σ : Equiv.Perm ι) (k : ℕ)
    (x y : ι) (n m : ℕ) (u v : ℝ) : Prop :=
  EqualPhase β (wholeCutTime β k n + u) (wholeCutTime β k m + v) ∧
    ¬ (x = y ∧ n = m ∧ u = v) ∧
    ¬ (∃ (b c : Bool), u = (if b then β / 2 else 0) ∧ v = (if c then β / 2 else 0) ∧
      wholePiecePinAddress σ k x n b = wholePiecePinAddress σ k y m c)

theorem wholePiecePhysicalOverlap_samePhase_iff {ι : Type*} {β : ℝ} (hβ : 0 < β) {σ : Equiv.Perm ι}
    {k : ℕ} {mark : ι → Bool} {x y : ι} {n m : ℕ} {u v : ℝ}
    (hx : Eligible σ (halfPieces k) mark x) (hy : Eligible σ (halfPieces k) mark y)
    (hn : n < 2 * halfPieces k) (hm : m < 2 * halfPieces k)
    (hu : u ∈ Icc 0 (β / 2)) (hv : v ∈ Icc 0 (β / 2)) (hp : n % 2 = m % 2) :
    wholePiecePhysicalOverlap β σ k x y n m u v ↔ u = v ∧ ¬ (x = y ∧ n = m) := by
  rw [wholePiecePhysicalOverlap, wholePiece_equalPhase_iff hβ k n m hu hv]
  constructor
  · rintro ⟨⟨_, rfl⟩ | ⟨hParity, _⟩, hDistinct, _⟩
    · exact ⟨rfl, fun h ↦ hDistinct ⟨h.1, h.2, rfl⟩⟩
    · exact (hParity hp).elim
  · rintro ⟨rfl, hDistinct⟩
    refine ⟨Or.inl ⟨hp, rfl⟩, fun h ↦ hDistinct ⟨h.1, h.2.1⟩, ?_⟩
    rintro ⟨b, c, hb, hc, hEq⟩
    have hSide : b = c := by
      cases b <;> cases c <;> simp_all
      all_goals linarith
    subst c
    exact hDistinct ((wholePiecePinAddress_sameSide_iff hx hy hn hm b).mp hEq)

theorem wholePiecePhysicalOverlap_oppositePhase {ι : Type*} {β : ℝ} (hβ : 0 < β)
    {σ : Equiv.Perm ι} {k : ℕ} {x y : ι} {n m : ℕ} {u v : ℝ}
    (hu : u ∈ Icc 0 (β / 2)) (hv : v ∈ Icc 0 (β / 2)) (hp : n % 2 ≠ m % 2)
    (h : wholePiecePhysicalOverlap β σ k x y n m u v) :
    ∃ b : Bool, u = (if b then β / 2 else 0) ∧ v = (if !b then β / 2 else 0) ∧
      wholePiecePinAddress σ k x n b ≠ wholePiecePinAddress σ k y m (!b) := by
  rcases (wholePiece_equalPhase_iff hβ k n m hu hv).mp h.1 with he | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · exact (hp he.1).elim
  · exact ⟨false, hu, hv, fun he ↦ h.2.2 ⟨false, true, hu, hv, he⟩⟩
  · exact ⟨true, hu, hv, fun he ↦ h.2.2 ⟨true, false, hu, hv, he⟩⟩

/-- Exact equal-phase comparison of a normalized whole-period arm piece
with a frozen elementary piece at its forward local time. -/
theorem wholeArmPinnedPieceTime_equalPhase_iff {β : ℝ} (hβ : 0 < β) (k m : ℕ) (incoming : Bool)
    (i : Fin (halfPieces k)) (s : Time) {v : ℝ} (hv : v ∈ Icc 0 (β / 2)) :
    let d : {t : ℝ // 0 < t} := ⟨β / 2, by positivity⟩
    let i' := i.cast (wholeArmPinnedLengths_length hβ k).symm
    let duration := (halfPieces k : ℝ) * (β / 2)
    let elapsed := duration * (openArmChainPieceTime d (wholeArmPinnedLengths hβ k) i' s : ℝ)
    let n := (wholeArmPieceIndex k (incoming, i)).val
    let u := (if incoming then (s : ℝ) else 1 - (s : ℝ)) * (β / 2)
    EqualPhase β (if incoming then -duration + elapsed else duration - elapsed)
      (wholeCutTime β k m + v) ↔
      (n % 2 = m % 2 ∧ u = v) ∨
        (n % 2 ≠ m % 2 ∧ ((u = 0 ∧ v = β / 2) ∨ (u = β / 2 ∧ v = 0))) := by
  intro d i' duration elapsed n u
  have hSlot : (if incoming then -duration + elapsed else duration - elapsed) =
      wholeCutTime β k n + u := wholeArmPinnedPieceTime_eq_slotClock hβ k incoming i s
  have hu : u ∈ Icc 0 (β / 2) := by
    have h : 0 ≤ β / 2 := by positivity
    cases incoming
    · exact ⟨mul_nonneg (sub_nonneg.mpr s.property.2) h,
        mul_le_of_le_one_left h (sub_le_self _ s.property.1)⟩
    · exact ⟨mul_nonneg s.property.1 h, mul_le_of_le_one_left h s.property.2⟩
  rw [hSlot]
  exact wholePiece_equalPhase_iff hβ k n m hu hv

end
end BoseEinstein.MarkedSegment
