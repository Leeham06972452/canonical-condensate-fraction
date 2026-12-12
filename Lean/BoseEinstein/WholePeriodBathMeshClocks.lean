import BoseEinstein.WholePeriodPhysicalBathFragments
import BoseEinstein.OpenArmCanonicalTimePartition
import OAI.Analysis.HardSphere.Bridges.MeshLegHit

/-! # Interior synchronized clocks on a whole-period moving arm -/

namespace BoseEinstein.MarkedSegment.WholePeriodBath

open Set
open OAI.HardSphere.PathCutoff
open OAI.HardSphere.Wiener (Time reverseTime)

noncomputable section

theorem halfPieces_pos (k : ℕ) : 0 < halfPieces k := by
  unfold halfPieces
  omega

theorem halfPieces_cast_pos (k : ℕ) : 0 < (halfPieces k : ℝ) :=
  Nat.cast_pos.mpr (halfPieces_pos k)

/-- Moving from the anchor to the mark follows the original forward
clock on an incoming piece and its reverse on an outgoing piece. -/
def forward (incoming : Bool) (q : Time) : Time := if incoming then q else reverseTime q

def pinTime (b : Bool) : Time := if b then 1 else 0

def forwardPin (incoming b : Bool) : Bool := if incoming then b else !b

theorem forward_pinTime (incoming b : Bool) :
    forward incoming (pinTime b) = pinTime (forwardPin incoming b) := by
  cases incoming <;> cases b <;> simp [forward, pinTime, forwardPin]

theorem forward_injective (incoming : Bool) : Function.Injective (forward incoming) := by
  cases incoming
  · intro s q e
    have h := congrArg reverseTime e
    simpa only [forward, Bool.false_eq_true, ite_false, OAI.HardSphere.Wiener.reverseTime_reverse] using h
  · exact fun _ _ e ↦ e

theorem forward_abs_sub (incoming : Bool) (s q : Time) :
    |(forward incoming s : ℝ) - (forward incoming q : ℝ)| = |(s : ℝ) - (q : ℝ)| := by
  cases incoming
  · change |1 - (s : ℝ) - (1 - (q : ℝ))| = _
    rw [show 1 - (s : ℝ) - (1 - (q : ℝ)) = (q : ℝ) - (s : ℝ) by ring, abs_sub_comm]
  · rfl

/-- Trim only the first and last elementary pieces. A subperiod-sized
buffer leaves a positive common interval even for a one-piece arm. -/
def localLeft {k : ℕ} (b : ℝ) (i : Fin (halfPieces k)) : ℝ := if i.val = 0 then b else 0

def localRight {k : ℕ} (b : ℝ) (i : Fin (halfPieces k)) : ℝ := if i.val + 1 = halfPieces k then 1 - b else 1

def localInterior {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (hHalf : b < 1 / 2)
    (i : Fin (halfPieces k)) : OpenArmCutInterval where
  left := ⟨localLeft b i, by unfold localLeft; split <;> linarith, by unfold localLeft; split <;> linarith⟩
  right := ⟨localRight b i, by unfold localRight; split <;> linarith, by unfold localRight; split <;> linarith⟩
  left_lt_right := by
    change localLeft b i < localRight b i
    unfold localLeft localRight
    split <;> split <;> linarith

/-- The two normalized full-arm buffer inequalities are exactly the
local trimmed-window test on any elementary piece. -/
theorem wholeClock_interior_iff {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (hHalf : b < 1 / 2)
    (i : Fin (halfPieces k)) (q : Time) :
    (b / (halfPieces k : ℝ) ≤ (meshTime i q : ℝ) ∧
      b / (halfPieces k : ℝ) ≤ 1 - (meshTime i q : ℝ)) ↔ q ∈ (localInterior hb hHalf i).whole := by
  have hN := halfPieces_cast_pos k
  have hLeft (q : Time) :
      b ≤ (i.val : ℝ) + (q : ℝ) ↔ localLeft b i ≤ (q : ℝ) := by
    by_cases hi : i.val = 0
    · simp [localLeft, hi]
    · have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
      simp only [localLeft, ite_eq_right hi]
      exact ⟨fun _ ↦ q.property.1, fun h ↦ by linarith [h, hi']⟩
  have hRight (q : Time) :
      (i.val : ℝ) + (q : ℝ) ≤ (halfPieces k : ℝ) - b ↔ (q : ℝ) ≤ localRight b i := by
    by_cases hi : i.val + 1 = halfPieces k
    · have hi' : (i.val : ℝ) + 1 = (halfPieces k : ℝ) := by exact_mod_cast hi
      simp only [localRight, ite_eq_left hi]
      constructor <;> intro h <;> linarith
    · have hi' : (i.val : ℝ) + 2 ≤ (halfPieces k : ℝ) := by
        exact_mod_cast (show i.val + 2 ≤ halfPieces k by have := i.isLt; omega)
      simp only [localRight, ite_eq_right hi]
      exact ⟨fun _ ↦ q.property.2, fun h ↦ by linarith [h, hi']⟩
  change (b / (halfPieces k : ℝ) ≤ ((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ) ∧
    b / (halfPieces k : ℝ) ≤ 1 - ((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ)) ↔
      localLeft b i ≤ (q : ℝ) ∧ (q : ℝ) ≤ localRight b i
  rw [div_le_div_iff_of_pos_right hN, hLeft]
  have adjust : b / (halfPieces k : ℝ) ≤ 1 - ((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ) ↔
      (i.val : ℝ) + (q : ℝ) ≤ (halfPieces k : ℝ) - b := by
    calc
      _ ↔ b / (halfPieces k : ℝ) + ((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ) ≤ 1 := by
        constructor <;> intro h <;> linarith
      _ ↔ _ := by
        rw [← add_div, div_le_one₀ hN]
        constructor <;> intro h <;> linarith
  rw [adjust, hRight]

theorem meshTime_abs_sub_le {k : ℕ} (i : Fin (halfPieces k)) (s q : Time) :
    |(meshTime i s : ℝ) - (meshTime i q : ℝ)| ≤ |(s : ℝ) - (q : ℝ)| := by
  have hN : (1 : ℝ) ≤ halfPieces k := by exact_mod_cast (halfPieces_pos k)
  change |((i.val : ℝ) + (s : ℝ)) / (halfPieces k : ℝ) -
    ((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ)| ≤ _
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_nonneg (zero_le_one.trans hN)]
  exact div_le_self (abs_nonneg _) hN

theorem interval_abs_sub_le (c : OpenArmCutInterval) (s q : Time) :
    |(c.globalTime s : ℝ) - (c.globalTime q : ℝ)| ≤ |(s : ℝ) - (q : ℝ)| := by
  let w := (c.right : ℝ) - (c.left : ℝ)
  have hw₀ : 0 ≤ w := c.width_pos.le
  have hw₁ : w ≤ 1 := by dsimp only [w]; linarith [c.left.property.1, c.right.property.2]
  change |(c.left : ℝ) + w * (s : ℝ) - ((c.left : ℝ) + w * (q : ℝ))| ≤ _
  rw [show (c.left : ℝ) + w * (s : ℝ) - ((c.left : ℝ) + w * (q : ℝ)) =
    w * ((s : ℝ) - (q : ℝ)) by ring, abs_mul, abs_of_nonneg hw₀]
  exact mul_le_of_le_one_left (abs_nonneg _) hw₁

/-- The equally spaced normalized mesh clock is the physical clock of
the actual pinned chain disintegration. -/
theorem meshTime_eq_wholeArmPinnedPieceTime {β : ℝ} (hβ : 0 < β)
    (k : ℕ) (i : Fin (halfPieces k)) (q : Time) :
    meshTime i q = openArmChainPieceTime ⟨β / 2, by positivity⟩ (wholeArmPinnedLengths hβ k)
      (i.cast (wholeArmPinnedLengths_length hβ k).symm) q := by
  have hN := halfPieces_cast_pos k
  have hT : 0 < (halfPieces k : ℝ) * (β / 2) := by positivity
  apply Subtype.ext
  apply mul_left_cancel₀ hT.ne'
  have h := wholeArmPinnedPieceTime_physical hβ k (i.cast (wholeArmPinnedLengths_length hβ k).symm) q
  rw [h]
  change (halfPieces k : ℝ) * (β / 2) * (((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ)) =
    ((i.val : ℝ) + (q : ℝ)) * (β / 2)
  field_simp

/-- The only elementary piece contributing to the initial buffer is
the first moving piece. The last buffer is owned by the last piece. -/
theorem wholeClock_buffer_slots {k : ℕ} {b : ℝ} (hHalf : b < 1) (i : Fin (halfPieces k)) (q : Time) :
    ((meshTime i q : ℝ) ≤ b / (halfPieces k : ℝ) → i.val = 0 ∧ (q : ℝ) ≤ b) ∧
    (1 - b / (halfPieces k : ℝ) ≤ (meshTime i q : ℝ) →
      i.val + 1 = halfPieces k ∧ 1 - b ≤ (q : ℝ)) := by
  have hN := halfPieces_cast_pos k
  constructor
  · intro h
    have hSum : (i.val : ℝ) + (q : ℝ) ≤ b := (div_le_div_iff_of_pos_right hN).mp h
    have hi : i.val = 0 := by
      by_contra hi
      have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
      linarith [hi', q.property.1]
    exact ⟨hi, by simpa [hi] using hSum⟩
  · intro h
    have hSum : (halfPieces k : ℝ) - b ≤ (i.val : ℝ) + (q : ℝ) := by
      change 1 - b / (halfPieces k : ℝ) ≤ ((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ) at h
      rw [← div_self hN.ne', ← sub_div, div_le_div_iff_of_pos_right hN] at h
      exact h
    have hi : i.val + 1 = halfPieces k := by
      by_contra hi
      have h' : (i.val : ℝ) + 2 ≤ (halfPieces k : ℝ) := by
        exact_mod_cast (show i.val + 2 ≤ halfPieces k by have := i.isLt; omega)
      linarith [h', q.property.2]
    have hi' : (i.val : ℝ) + 1 = (halfPieces k : ℝ) := by exact_mod_cast hi
    exact ⟨hi, by linarith [hi', hSum]⟩

end
end BoseEinstein.MarkedSegment.WholePeriodBath
