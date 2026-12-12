import BoseEinstein.DeletionTransportArmBathFromGeometry
import BoseEinstein.OpenArmCanonicalTimePartition

/-!
# The synchronized frozen bath on a subperiod cut

The initial piece is read backward from its anchor, the middle piece
forward, and the terminal piece forward toward the next mark. Equal
phases give either the common interval of two pieces of the same kind,
or the unique joint between different kinds of pieces.
-/

namespace BoseEinstein.MarkedSegment

open Set
open OAI.HardSphere.GaussianPacking
open OAI.HardSphere.Wiener (Time)

noncomputable section

inductive SubperiodFragment
  | initial | exterior | terminal
  deriving DecidableEq

inductive SubperiodCutPhase
  | initialAnchor | mark | terminalAnchor
  deriving DecidableEq

namespace SubperiodFragment

/-- The three pieces of a subperiod cut, using the anchor-to-mark
orientation of both arms. -/
def phase (p : SubperiodFragment) (β a : ℝ) (s : Time) : ℝ :=
  match p with
  | .initial => a * (1 - (s : ℝ))
  | .exterior => a + (β - 2 * a) * (s : ℝ)
  | .terminal => β - a + a * (s : ℝ)

def arm (incoming : Bool) : SubperiodFragment := if incoming then .terminal else .initial

def duration (p : SubperiodFragment) (β a : ℝ) : ℝ :=
  match p with
  | .exterior => β - 2 * a
  | _ => a

def cutPhase (p : SubperiodFragment) (b : Bool) : SubperiodCutPhase :=
  match p, b with
  | .initial, false | .exterior, false => .initialAnchor
  | .terminal, false | .exterior, true => .terminalAnchor
  | .initial, true | .terminal, true => .mark

/-- An original cut vertex, with the period seam identified by the
original permutation. -/
def cutAddress {ι : Type*} (p : SubperiodFragment) (σ : Equiv.Perm ι) (i : ι) (b : Bool) :
    SubperiodCutPhase × ι :=
  (p.cutPhase b, if p = .terminal ∧ b = true then σ i else i)

def pinTime (b : Bool) : Time := if b then 1 else 0

/-- Phase fragments compare on the full diagonal within a class. Across
classes there is only one common endpoint, including the period seam. -/
def phaseMatch (p q : SubperiodFragment) (s v : Time) : Prop :=
  match p, q with
  | .initial, .initial | .exterior, .exterior | .terminal, .terminal => s = v
  | .initial, .exterior | .exterior, .initial => s = 0 ∧ v = 0
  | .initial, .terminal | .terminal, .initial => s = 1 ∧ v = 1
  | .exterior, .terminal => s = 1 ∧ v = 0
  | .terminal, .exterior => s = 0 ∧ v = 1

private theorem phase_initial_mem {β a : ℝ} (ha : 0 < a) (s : Time) :
    phase .initial β a s ∈ Icc 0 a :=
  ⟨mul_nonneg ha.le (sub_nonneg.mpr s.property.2),
    mul_le_of_le_one_right ha.le (by linarith [s.property.1])⟩

private theorem phase_exterior_mem {β a : ℝ} (h : 2 * a < β) (s : Time) :
    phase .exterior β a s ∈ Icc a (β - a) := by
  have h₀ := mul_nonneg (sub_nonneg.mpr h.le) s.property.1
  have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr h.le) s.property.2
  exact ⟨by change a ≤ a + (β - 2 * a) * (s : ℝ); linarith only [h₀],
    by change a + (β - 2 * a) * (s : ℝ) ≤ β - a; linarith only [h₁]⟩

private theorem phase_terminal_mem {β a : ℝ} (ha : 0 < a) (s : Time) :
    phase .terminal β a s ∈ Icc (β - a) β := by
  have h₀ := mul_nonneg ha.le s.property.1
  have h₁ := mul_le_of_le_one_right ha.le s.property.2
  exact ⟨by change β - a ≤ β - a + a * (s : ℝ); linarith only [h₀],
    by change β - a + a * (s : ℝ) ≤ β; linarith only [h₁]⟩

private theorem phase_injective (p : SubperiodFragment) {β a : ℝ}
    (ha : 0 < a) (h : 2 * a < β) : Function.Injective (p.phase β a) := by
  intro s v e
  apply Subtype.ext
  cases p
  · simp only [phase] at e
    have he := mul_left_cancel₀ ha.ne' e
    linarith only [he]
  · simp only [phase] at e
    exact mul_left_cancel₀ (sub_pos.mpr h).ne' (add_left_cancel e)
  · simp only [phase] at e
    exact mul_left_cancel₀ ha.ne' (add_left_cancel e)

private theorem equalPhase_cases {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Icc 0 β) (hy : y ∈ Icc 0 β) (hp : EqualPhase β x y) :
    x = y ∨ (x = 0 ∧ y = β) ∨ (x = β ∧ y = 0) := by
  obtain ⟨n, hn⟩ := hp
  have hLo : -1 ≤ (n : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hβ).mp
    rw [← hn]
    linarith [hx.1, hy.2]
  have hHi : (n : ℝ) ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right hβ).mp
    rw [← hn]
    linarith [hx.2, hy.1]
  have hnLo : -1 ≤ n := by exact_mod_cast hLo
  have hnHi : n ≤ 1 := by exact_mod_cast hHi
  rcases (show n = 0 ∨ n = -1 ∨ n = 1 by omega) with rfl | rfl | rfl
  · left
    norm_num at hn
    linarith
  · right
    left
    norm_num at hn
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.1, hy.2]⟩
  · right
    right
    norm_num at hn
    exact ⟨by linarith [hx.2, hy.1], by linarith [hx.2, hy.1]⟩

private theorem phase_same_of_equalPhase (p : SubperiodFragment) {β a : ℝ}
    (ha : 0 < a) (h : 2 * a < β) (s v : Time)
    (hp : EqualPhase β (p.phase β a s) (p.phase β a v)) : s = v := by
  apply phase_injective p ha h
  apply eq_of_equalPhase_of_abs_sub_lt (by linarith) hp
  cases p
  · have hs := phase_initial_mem (β := β) ha s
    have hv := phase_initial_mem (β := β) ha v
    exact abs_lt.mpr ⟨by linarith [hs.1, hv.2], by linarith [hs.2, hv.1]⟩
  · have hs := phase_exterior_mem h s
    have hv := phase_exterior_mem h v
    exact abs_lt.mpr ⟨by linarith [hs.1, hv.2], by linarith [hs.2, hv.1]⟩
  · have hs := phase_terminal_mem (β := β) ha s
    have hv := phase_terminal_mem (β := β) ha v
    exact abs_lt.mpr ⟨by linarith [hs.1, hv.2], by linarith [hs.2, hv.1]⟩

private theorem equalPhase_symm {β x y : ℝ} (h : EqualPhase β x y) : EqualPhase β y x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨-n, by push_cast; linarith⟩

private theorem initial_exterior_phaseMatch {β a : ℝ} (ha : 0 < a) (h : 2 * a < β)
    (s v : Time) (hp : EqualPhase β (phase .initial β a s) (phase .exterior β a v)) :
    s = 0 ∧ v = 0 := by
  have hs := phase_initial_mem (β := β) ha s
  have hv := phase_exterior_mem h v
  have hEq := eq_of_equalPhase_of_abs_sub_lt (by linarith) hp
    (abs_lt.mpr ⟨by linarith [hs.1, hv.2], by linarith [hs.2, hv.1]⟩)
  have hS : phase .initial β a s = a := by linarith [hs.2, hv.1]
  have hV : phase .exterior β a v = a := hEq.symm.trans hS
  exact ⟨phase_injective .initial ha h (hS.trans (by simp [phase])),
    phase_injective .exterior ha h (hV.trans (by simp [phase]))⟩

private theorem exterior_terminal_phaseMatch {β a : ℝ} (ha : 0 < a) (h : 2 * a < β)
    (s v : Time) (hp : EqualPhase β (phase .exterior β a s) (phase .terminal β a v)) :
    s = 1 ∧ v = 0 := by
  have hs := phase_exterior_mem h s
  have hv := phase_terminal_mem (β := β) ha v
  have hEq := eq_of_equalPhase_of_abs_sub_lt (by linarith) hp
    (abs_lt.mpr ⟨by linarith [hs.1, hv.2], by linarith [hs.2, hv.1]⟩)
  have hS : phase .exterior β a s = β - a := by linarith [hs.2, hv.1]
  have hV : phase .terminal β a v = β - a := hEq.symm.trans hS
  exact ⟨phase_injective .exterior ha h (hS.trans (by simp [phase]; ring)),
    phase_injective .terminal ha h (hV.trans (by simp [phase]))⟩

private theorem initial_terminal_phaseMatch {β a : ℝ} (ha : 0 < a) (h : 2 * a < β)
    (s v : Time) (hp : EqualPhase β (phase .initial β a s) (phase .terminal β a v)) :
    s = 1 ∧ v = 1 := by
  have hs := phase_initial_mem (β := β) ha s
  have hv := phase_terminal_mem (β := β) ha v
  have hCases := equalPhase_cases (by linarith)
    ⟨hs.1, hs.2.trans (by linarith)⟩ ⟨by linarith [hv.1], hv.2⟩ hp
  have he : phase .initial β a s = 0 ∧ phase .terminal β a v = β := by
    rcases hCases with he | he | he
    · linarith [hs.2, hv.1]
    · exact he
    · linarith [hs.2, he.1]
  exact ⟨phase_injective .initial ha h (he.1.trans (by simp [phase])),
    phase_injective .terminal ha h (he.2.trans (by simp [phase]))⟩

/-- Exact physical equal-phase fragments of a subperiod cut. -/
theorem equalPhase_iff_phaseMatch (p q : SubperiodFragment) {β a : ℝ}
    (ha : 0 < a) (h : 2 * a < β) (s v : Time) :
    EqualPhase β (p.phase β a s) (q.phase β a v) ↔ p.phaseMatch q s v := by
  cases p <;> cases q
  · exact ⟨phase_same_of_equalPhase .initial ha h s v, fun e ↦ ⟨0, by simp [phaseMatch] at e; simp [e]⟩⟩
  · exact ⟨initial_exterior_phaseMatch ha h s v, by rintro ⟨rfl, rfl⟩; exact ⟨0, by simp [phase]⟩⟩
  · exact ⟨initial_terminal_phaseMatch ha h s v, by rintro ⟨rfl, rfl⟩; exact ⟨-1, by simp [phase]⟩⟩
  · exact ⟨fun hp ↦ (initial_exterior_phaseMatch ha h v s (equalPhase_symm hp)).symm,
      by rintro ⟨rfl, rfl⟩; exact ⟨0, by simp [phase]⟩⟩
  · exact ⟨phase_same_of_equalPhase .exterior ha h s v, fun e ↦ ⟨0, by simp [phaseMatch] at e; simp [e]⟩⟩
  · exact ⟨exterior_terminal_phaseMatch ha h s v,
      by rintro ⟨rfl, rfl⟩; exact ⟨0, by simp [phase]; ring⟩⟩
  · exact ⟨fun hp ↦ (initial_terminal_phaseMatch ha h v s (equalPhase_symm hp)).symm,
      by rintro ⟨rfl, rfl⟩; exact ⟨1, by simp [phase]⟩⟩
  · exact ⟨fun hp ↦ (exterior_terminal_phaseMatch ha h v s (equalPhase_symm hp)).symm,
      by rintro ⟨rfl, rfl⟩; exact ⟨0, by simp [phase]; ring⟩⟩
  · exact ⟨phase_same_of_equalPhase .terminal ha h s v, fun e ↦ ⟨0, by simp [phaseMatch] at e; simp [e]⟩⟩

/-- The normalized subperiod arm clock is the original leg clock in the
orientation used by the canonical bridge cut. -/
theorem arm_phase_path {ι X : Type*} (γ : ι → ℝ → X) (β a : ℝ)
    (σ : Equiv.Perm ι) (x : ι) (incoming : Bool) (s : Time) :
    subperiodArmPath γ β a σ x incoming (a * (s : ℝ)) =
      γ (subperiodLeg σ x incoming) ((arm incoming).phase β a s) := by
  cases incoming
  · simp [subperiodArmPath, arm, phase, mul_sub]
  · rfl

theorem cutAddress_injective {ι : Type*} (p : SubperiodFragment) (σ : Equiv.Perm ι) (b : Bool) :
    Function.Injective (fun i ↦ p.cutAddress σ i b) := by
  intro i j h
  have hLabel := congrArg Prod.snd h
  by_cases hEnd : p = .terminal ∧ b = true
  · exact σ.injective (by simpa only [cutAddress, ite_eq_left hEnd] using hLabel)
  · simpa only [cutAddress, ite_eq_right hEnd] using hLabel

/-- Original positions are identified within a piece and along a shared
cut vertex, including the seam where the permutation changes the label. -/
def sameOccurrence {ι : Type*} (p q : SubperiodFragment) (σ : Equiv.Perm ι)
    (i j : ι) (s v : Time) : Prop :=
  (p = q ∧ i = j ∧ s = v) ∨
    ∃ b c, s = pinTime b ∧ v = pinTime c ∧ p.cutAddress σ i b = q.cutAddress σ j c

/-- Physical equal-phase comparisons, with the identical particle-time
occurrence excluded even when it is written on both sides of a cut. -/
def overlap {ι : Type*} (p q : SubperiodFragment) (σ : Equiv.Perm ι)
    (β a : ℝ) (i j : ι) (s v : Time) : Prop :=
  EqualPhase β (p.phase β a s) (q.phase β a v) ∧ ¬ p.sameOccurrence q σ i j s v

theorem not_overlap_of_shared_pin {ι : Type*} (p q : SubperiodFragment) (σ : Equiv.Perm ι)
    (β a : ℝ) (i j : ι) (b c : Bool)
    (hPin : p.cutAddress σ i b = q.cutAddress σ j c) :
    ¬ p.overlap q σ β a i j (pinTime b) (pinTime c) :=
  fun h ↦ h.2 (Or.inr ⟨b, c, rfl, rfl, hPin⟩)

/-- Overlap between different fragment types occurs only at a pair of
endpoint addresses of the same phase. Such addresses must be distinct
in any physical comparison. -/
theorem overlap_different_pin_addresses {ι : Type*} {p q : SubperiodFragment}
    (σ : Equiv.Perm ι) {β a : ℝ} (ha : 0 < a) (h : 2 * a < β) {i j : ι} {s v : Time}
    (hpq : p ≠ q) (hp : p.overlap q σ β a i j s v) :
    ∃ b c, s = pinTime b ∧ v = pinTime c ∧ p.cutPhase b = q.cutPhase c ∧
      p.cutAddress σ i b ≠ q.cutAddress σ j c := by
  have hm := (equalPhase_iff_phaseMatch p q ha h s v).mp hp.1
  have distinct (b c : Bool) (hs : s = pinTime b) (hv : v = pinTime c) :
      p.cutAddress σ i b ≠ q.cutAddress σ j c :=
    fun hEq ↦ hp.2 (Or.inr ⟨b, c, hs, hv, hEq⟩)
  cases p <;> cases q
  · exact (hpq rfl).elim
  · exact ⟨false, false, hm.1, hm.2, rfl, distinct false false hm.1 hm.2⟩
  · exact ⟨true, true, hm.1, hm.2, rfl, distinct true true hm.1 hm.2⟩
  · exact ⟨false, false, hm.1, hm.2, rfl, distinct false false hm.1 hm.2⟩
  · exact (hpq rfl).elim
  · exact ⟨true, false, hm.1, hm.2, rfl, distinct true false hm.1 hm.2⟩
  · exact ⟨true, true, hm.1, hm.2, rfl, distinct true true hm.1 hm.2⟩
  · exact ⟨false, true, hm.1, hm.2, rfl, distinct false true hm.1 hm.2⟩
  · exact (hpq rfl).elim

private theorem bufferRatio_nonneg {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    0 ≤ u ^ (1 / 4 : ℝ) / a := div_nonneg (Real.rpow_nonneg hu _) ha.le

/-- Trim the two physical buffers from the full arm. -/
def bufferInterval (a u : ℝ) (ha : 0 < a) (hu : 0 ≤ u)
    (hWidth : 2 * u ^ (1 / 4 : ℝ) < a) : OpenArmCutInterval where
  left := ⟨u ^ (1 / 4 : ℝ) / a, bufferRatio_nonneg ha hu,
    (div_le_one₀ ha).mpr (by nlinarith [Real.rpow_nonneg hu (1 / 4 : ℝ)])⟩
  right := ⟨1 - u ^ (1 / 4 : ℝ) / a,
    sub_nonneg.mpr ((div_le_one₀ ha).mpr (by nlinarith [Real.rpow_nonneg hu (1 / 4 : ℝ)])),
    sub_le_self _ (bufferRatio_nonneg ha hu)⟩
  left_lt_right := by
    change u ^ (1 / 4 : ℝ) / a < 1 - u ^ (1 / 4 : ℝ) / a
    have hHalf : u ^ (1 / 4 : ℝ) / a < 1 / 2 :=
      (div_lt_iff₀ ha).mpr (by linarith)
    linarith only [hHalf]

private theorem globalTime_clock_le (c : OpenArmCutInterval) (s v : Time) :
    |(c.globalTime s : ℝ) - (c.globalTime v : ℝ)| ≤ |(s : ℝ) - (v : ℝ)| := by
  let d := (c.right : ℝ) - (c.left : ℝ)
  have hd : 0 ≤ d := c.width_pos.le
  have hd₁ : d ≤ 1 := by dsimp only [d]; linarith [c.right.property.2, c.left.property.1]
  change |(c.left : ℝ) + d * (s : ℝ) - ((c.left : ℝ) + d * (v : ℝ))| ≤ _
  rw [show (c.left : ℝ) + d * (s : ℝ) - ((c.left : ℝ) + d * (v : ℝ)) =
    d * ((s : ℝ) - (v : ℝ)) by ring, abs_mul, abs_of_nonneg hd]
  exact mul_le_of_le_one_left (abs_nonneg _) hd₁

abbrev BathInterval {F ι : Type*} (σ : Equiv.Perm ι) (x : ι) (incoming : Bool)
    (fragment : F → SubperiodFragment) (label : F → ι) :=
  {i : F // fragment i = arm incoming ∧ label i ≠ subperiodLeg σ x incoming}

/-- The frozen pin corresponding to a particular end of the moving arm.
At the terminal anchor the exterior reaches the pin at its right end. -/
def frozenPinFor (p q : SubperiodFragment) (b : Bool) : Time :=
  if p = .terminal ∧ q = .exterior ∧ b = false then 1 else pinTime b

private theorem frozenPinFor_eq (incoming : Bool) (q : SubperiodFragment) (b c : Bool)
    (h : (arm incoming).cutPhase b = q.cutPhase c) :
    frozenPinFor (arm incoming) q b = pinTime c := by
  cases incoming <;> cases q <;> cases b <;> cases c <;>
    simp_all [arm, cutPhase, frozenPinFor, pinTime]

/-- Physical frozen pieces give synchronized overlap clocks for every
distinct frozen fragment of the same phase class as the moving arm. -/
def frozenBath {F ι : Type*} (σ : Equiv.Perm ι) (x : ι) (incoming : Bool) (β a u : ℝ)
    (ha : 0 < a) (hu : 0 ≤ u) (hWidth : 2 * u ^ (1 / 4 : ℝ) < a)
    (fragment : F → SubperiodFragment) (label : F → ι) (frozen : F → ℝ → Point) :
    DeletionArmBathGeometry F (BathInterval σ x incoming fragment label) where
  overlap i s v := (arm incoming).overlap (fragment i) σ β a (subperiodLeg σ x incoming) (label i) s v
  pin i b := frozenPinFor (arm incoming) (fragment i) b
  duration i := (fragment i).duration β a
  frozen := frozen
  piece i := i.val
  armClock _ := (bufferInterval a u ha hu hWidth).globalTime
  frozenClock _ := (bufferInterval a u ha hu hWidth).globalTime

/-- Both sample clocks are contractive, and the moving clock stays
outside the two endpoint buffers. -/
theorem frozenBath_clock_bounds {F ι : Type*} (σ : Equiv.Perm ι) (x : ι) (incoming : Bool)
    (β a u : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hWidth : 2 * u ^ (1 / 4 : ℝ) < a)
    (fragment : F → SubperiodFragment) (label : F → ι) (frozen : F → ℝ → Point) :
    let G := frozenBath σ x incoming β a u ha hu hWidth fragment label frozen
    (∀ i (s v : Time), |(G.armClock i s : ℝ) - (G.armClock i v : ℝ)| ≤ |(s : ℝ) - (v : ℝ)|) ∧
    (∀ i (s v : Time), |(G.frozenClock i s : ℝ) - (G.frozenClock i v : ℝ)| ≤ |(s : ℝ) - (v : ℝ)|) ∧
    ∀ i s, u ^ (1 / 4 : ℝ) / a ≤ (G.armClock i s : ℝ) ∧
      u ^ (1 / 4 : ℝ) / a ≤ 1 - (G.armClock i s : ℝ) := by
  intro G
  let c := bufferInterval a u ha hu hWidth
  refine ⟨fun _ ↦ globalTime_clock_le c, fun _ ↦ globalTime_clock_le c, ?_⟩
  intro i s
  have h := c.globalTime_mem_whole s
  change u ^ (1 / 4 : ℝ) / a ≤ (c.globalTime s : ℝ) ∧
    u ^ (1 / 4 : ℝ) / a ≤ 1 - (c.globalTime s : ℝ)
  have hRight : (c.globalTime s : ℝ) ≤ 1 - u ^ (1 / 4 : ℝ) / a := h.2
  exact ⟨h.1, by linarith only [hRight]⟩

/-- The actual phase fragments supply the frozen-bath cover. The only
spatial input is the separation test on distinct vertices at a cut. -/
theorem frozenBath_covers {F ι : Type*} (σ : Equiv.Perm ι) (x : ι) (incoming : Bool)
    {β a u gap : ℝ} (ha : 0 < a) (hShort : 2 * a < β)
    (hu : 0 ≤ u) (hWidth : 2 * u ^ (1 / 4 : ℝ) < a)
    (fragment : F → SubperiodFragment) (label : F → ι) (frozen : F → ℝ → Point) (anchor mark : Point) :
    let G := frozenBath σ x incoming β a u ha hu hWidth fragment label frozen
    (∀ i b c, (arm incoming).cutPhase b = (fragment i).cutPhase c →
      (arm incoming).cutAddress σ (subperiodLeg σ x incoming) b ≠ (fragment i).cutAddress σ (label i) c →
      gap ≤ dist (if b then mark else anchor) (G.lift i (pinTime c))) →
    G.Covers a u gap anchor mark := by
  intro G hGap i s v hOverlap
  let p := arm incoming
  let j := subperiodLeg σ x incoming
  change p.overlap (fragment i) σ β a j (label i) s v at hOverlap
  have hδ : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg hu _
  have hRatio : 0 ≤ u ^ (1 / 4 : ℝ) / a := bufferRatio_nonneg ha hu
  have hPin (b c : Bool) (hPhase : p.cutPhase b = (fragment i).cutPhase c) :
      G.pin i b = pinTime c := frozenPinFor_eq incoming _ b c hPhase
  by_cases he : fragment i = p
  · have hSame : s = v :=
      phase_same_of_equalPhase p ha hShort s v (by simpa only [he] using hOverlap.1)
    subst v
    have hLabel : j ≠ label i := fun hl ↦ hOverlap.2 (Or.inl ⟨he.symm, hl, rfl⟩)
    have hPhase (b : Bool) : p.cutPhase b = (fragment i).cutPhase b := by rw [he]
    have hDistinct (b : Bool) : p.cutAddress σ j b ≠ (fragment i).cutAddress σ (label i) b := by
      rw [he]
      exact fun h ↦ hLabel (cutAddress_injective p σ b h)
    have hDuration : G.duration i = a := by
      change (fragment i).duration β a = a
      rw [he]
      cases incoming <;> rfl
    have hElapsed (b : Bool) :
        |G.elapsed i s - G.elapsed i (G.pin i b)| = a * |(s : ℝ) - ((pinTime b : Time) : ℝ)| := by
      rw [hPin b b (hPhase b), DeletionArmBathGeometry.elapsed, DeletionArmBathGeometry.elapsed, hDuration,
        ← mul_sub, abs_mul, abs_of_pos ha]
    by_cases hLeft : (s : ℝ) ≤ u ^ (1 / 4 : ℝ) / a
    · refine Or.inl ⟨hLeft, ?_, ?_⟩
      · rw [hElapsed]
        change a * |(s : ℝ) - 0| ≤ _
        rw [sub_zero, abs_of_nonneg s.property.1, mul_comm]
        exact (le_div_iff₀ ha).mp hLeft
      · rw [hPin false false (hPhase false)]
        exact hGap i false false (hPhase false) (hDistinct false)
    by_cases hRight : 1 - u ^ (1 / 4 : ℝ) / a ≤ (s : ℝ)
    · refine Or.inr (Or.inl ⟨hRight, ?_, ?_⟩)
      · rw [hElapsed]
        change a * |(s : ℝ) - 1| ≤ _
        rw [abs_of_nonpos (sub_nonpos.mpr s.property.2), mul_comm]
        apply (le_div_iff₀ ha).mp
        linarith only [hRight]
      · rw [hPin true true (hPhase true)]
        exact hGap i true true (hPhase true) (hDistinct true)
    let c := bufferInterval a u ha hu hWidth
    have hs : s ∈ c.whole := ⟨le_of_not_ge hLeft, le_of_not_ge hRight⟩
    refine Or.inr (Or.inr ⟨⟨i, he, hLabel.symm⟩, c.localTime s, rfl, ?_, ?_⟩)
    · exact c.globalTime_localTime hs
    · exact c.globalTime_localTime hs
  · obtain ⟨b, c, hs, hv, hPhase, hDistinct⟩ :=
      overlap_different_pin_addresses σ ha hShort (Ne.symm he) hOverlap
    rw [hs, hv]
    have hNear : |G.elapsed i (pinTime c) - G.elapsed i (G.pin i b)| ≤ u ^ (1 / 4 : ℝ) := by
      rw [hPin b c hPhase, sub_self, abs_zero]
      exact hδ
    have hFar := hGap i b c hPhase hDistinct
    rw [← hPin b c hPhase] at hFar
    cases b
    · exact Or.inl ⟨hRatio, hNear, hFar⟩
    · exact Or.inr (Or.inl ⟨by change 1 - u ^ (1 / 4 : ℝ) / a ≤ 1; linarith only [hRatio], hNear, hFar⟩)

end SubperiodFragment
end
end BoseEinstein.MarkedSegment
