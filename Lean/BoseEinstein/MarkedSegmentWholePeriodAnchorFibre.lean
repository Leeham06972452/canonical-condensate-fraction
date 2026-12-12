import BoseEinstein.MarkedSegmentWholePeriodRootEligibility
import BoseEinstein.MarkedSegmentWholePeriodExteriorRecords

/-! Physical side-indexed arm coordinates through a whole-period relinking. -/

namespace BoseEinstein.MarkedSegment

open Set
open scoped Classical

open private chronologicalArmIndex from BoseEinstein.OpenArmWholePeriodStitchCoordinates

noncomputable section

variable {ι : Type*} {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
variable (hActive : ∀ i ∈ active, Eligible σ (halfPieces k) mark i)
variable (ρ : Equiv.Perm ι) (hFix : ∀ i ∉ active, ρ i = i)

private theorem relink_range_comp {X Y Z : Type*} (f : Y → Z) (e : X ≃ Y) :
    Set.range f = Set.range (f ∘ e) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e.symm y, congrArg f (e.apply_symm_apply y)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e x, rfl⟩

include hActive hFix in
private theorem wholePeriodRelinkIncoming_step (x : active) (n : ℕ) (hn : n < 2 * halfPieces k) :
    wholePeriodHalfStep (ρ * σ) (Equiv.refl _) (Equiv.refl _) (wholePeriodPieceSlot σ k x.val n) =
      if n + 1 = halfPieces k then (true, ρ x.val) else wholePeriodPieceSlot σ k x.val (n + 1) := by
  have hFixSymm (i : ι) (hi : i ∉ active) : ρ.symm i = i :=
    (Equiv.symm_apply_eq ρ).mpr (hFix i hi).symm
  have hEdge := relinkedWholePeriodEdge_wholePeriodPieceSlot hActive ρ.symm (Equiv.refl _) hFixSymm
    (fun _ _ ↦ rfl) (hActive x.val x.property) hn
  have hSource : (relinkedWholePeriodEdge σ ρ.symm (Equiv.refl _) (wholePeriodPieceSlot σ k x.val n)).1 =
      wholePeriodPieceSlot σ k x.val n := by
    rcases wholePeriodPieceSlot σ k x.val n with ⟨c, i⟩
    cases c <;> rfl
  have hRead (p : Bool × ι) : wholePeriodHalfStep σ ρ.symm (Equiv.refl _) p =
      wholePeriodHalfStep (ρ * σ) (Equiv.refl _) (Equiv.refl _) p := by
    rcases p with ⟨c, i⟩
    cases c <;> rfl
  have h := relinkedWholePeriodEdge_eq_halfStep σ ρ.symm (Equiv.refl _) (wholePeriodPieceSlot σ k x.val n)
  rw [hSource, hRead, hEdge] at h
  by_cases hc : n = halfPieces k
  · subst n
    have hOld := congrArg Prod.snd (originalWholePeriodEdge_wholePeriodPieceSlot σ k x.val (halfPieces k))
    rw [wholePeriodPieceSlot_center] at hOld
    change (false, x.val) = _ at hOld
    rw [ite_eq_left (rfl : halfPieces k = halfPieces k)] at h
    simpa only [Nat.succ_ne_self, ite_false] using h.trans hOld
  · by_cases hEnd : n + 1 = halfPieces k
    · simpa only [hc, hEnd, ite_false, ite_true, Equiv.symm_symm] using h
    · simpa only [hc, hEnd, ite_false, originalWholePeriodEdge_wholePeriodPieceSlot] using h

include hActive hFix in
/-- In leg coordinates a change of the incoming assignment changes the
center of this arm but keeps each individual elementary piece's slot. -/
theorem wholePeriodPieceSlot_relinkIncoming (x : active) {n : ℕ} (hn : n < halfPieces k) :
    wholePeriodPieceSlot (ρ * σ) k (ρ x.val) n = wholePeriodPieceSlot σ k x.val n := by
  let S := wholePeriodHalfStep (ρ * σ) (Equiv.refl _) (Equiv.refl _)
  have hDown (m : ℕ) (hm : m ≤ halfPieces k) : wholePeriodPieceSlot (ρ * σ) k (ρ x.val) (halfPieces k - m) =
      if m = 0 then (true, ρ x.val) else wholePeriodPieceSlot σ k x.val (halfPieces k - m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      let j := halfPieces k - (m + 1)
      have hj : j + 1 = halfPieces k - m := by omega
      have hLt : j < 2 * halfPieces k := by omega
      have hNew := congrArg Prod.snd (originalWholePeriodEdge_wholePeriodPieceSlot (ρ * σ) k (ρ x.val) j)
      change S (wholePeriodPieceSlot (ρ * σ) k (ρ x.val) j) = wholePeriodPieceSlot (ρ * σ) k (ρ x.val) (j + 1) at hNew
      have hStep := wholePeriodRelinkIncoming_step hActive ρ hFix x j hLt
      change S (wholePeriodPieceSlot σ k x.val j) = _ at hStep
      have hEnd : j + 1 = halfPieces k ↔ m = 0 := by omega
      have hStep' : S (wholePeriodPieceSlot σ k x.val j) =
          if m = 0 then (true, ρ x.val) else wholePeriodPieceSlot σ k x.val (halfPieces k - m) := by
        have hStep'' : S (wholePeriodPieceSlot σ k x.val j) =
            if m = 0 then (true, ρ x.val) else wholePeriodPieceSlot σ k x.val (j + 1) := by simpa only [hEnd] using hStep
        simpa only [hj] using hStep''
      rw [ite_eq_right (Nat.succ_ne_zero m)]
      rw [hj] at hNew
      exact S.injective (hNew.trans ((ih (by omega : m ≤ halfPieces k)).trans hStep'.symm))
  have hRead := hDown (halfPieces k - n) (by omega)
  have hn' : halfPieces k - (halfPieces k - n) = n := by omega
  rw [hn', ite_eq_right (by omega : halfPieces k - n ≠ 0)] at hRead
  exact hRead

include hActive hFix in
/-- The outgoing arm keeps its center in leg coordinates and keeps all
its slots, including its outer anchor. -/
theorem wholePeriodPieceSlot_relinkOutgoing (x : active) {n : ℕ} (hlo : halfPieces k ≤ n) (hhi : n ≤ 2 * halfPieces k) :
    wholePeriodPieceSlot (ρ * σ) k x.val n = wholePeriodPieceSlot σ k x.val n := by
  have hUp (m : ℕ) (hm : m ≤ halfPieces k) :
      wholePeriodPieceSlot (ρ * σ) k x.val (halfPieces k + m) = wholePeriodPieceSlot σ k x.val (halfPieces k + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      let j := halfPieces k + m
      have hNew := congrArg Prod.snd (originalWholePeriodEdge_wholePeriodPieceSlot (ρ * σ) k x.val j)
      change wholePeriodHalfStep (ρ * σ) (Equiv.refl _) (Equiv.refl _) (wholePeriodPieceSlot (ρ * σ) k x.val j) =
        wholePeriodPieceSlot (ρ * σ) k x.val (j + 1) at hNew
      rw [show wholePeriodPieceSlot (ρ * σ) k x.val j = _ from ih (by omega)] at hNew
      have hOld := wholePeriodRelinkIncoming_step hActive ρ hFix x j (by omega)
      rw [ite_eq_right (by omega : j + 1 ≠ halfPieces k)] at hOld
      exact hNew.symm.trans hOld
  have h := hUp (n - halfPieces k) (by omega)
  rw [show halfPieces k + (n - halfPieces k) = n by omega] at h
  exact h

include hFix in
private theorem mem_active_relink_iff (i : ι) : ρ i ∈ active ↔ i ∈ active := by
  by_cases hi : i ∈ active
  · have hm : ρ i ∈ active := by
      by_contra hn
      exact hn (show ρ i ∈ active from ρ.injective (hFix _ hn).symm ▸ hi)
    simp only [hi, hm]
  · rw [hFix i hi]

/-- Match incoming arms by their unchanged exterior anchor and outgoing
arms by their unchanged leg label. -/
def wholePeriodPhysicalArmRelink : active × Bool ≃ active × Bool where
  toFun a := if a.2 then (⟨ρ a.1.val, (mem_active_relink_iff ρ hFix _).mpr a.1.property⟩, true) else a
  invFun a := if a.2 then (⟨ρ.symm a.1.val, (mem_active_relink_iff ρ hFix _).mp (by simp only [Equiv.apply_symm_apply]; exact a.1.property)⟩, true) else a
  left_inv := by rintro ⟨a, d⟩; cases d <;> simp
  right_inv := by rintro ⟨a, d⟩; cases d <;> simp

include hActive in
/-- The anchor-indexed transport preserves every chronological arm slot. -/
theorem wholePeriodChronologicalArmSlot_physicalRelink (a : active × Bool) (i : Fin (halfPieces k)) :
    wholePeriodChronologicalArmSlot (ρ * σ) k active (wholePeriodPhysicalArmRelink ρ hFix a) i =
      wholePeriodChronologicalArmSlot σ k active a i := by
  rcases a with ⟨a, d⟩
  cases d
  · change wholePeriodPieceSlot (ρ * σ) k a.val (halfPieces k + i.val) = _
    exact wholePeriodPieceSlot_relinkOutgoing hActive ρ hFix a (by omega) (by have := i.isLt; omega)
  · exact wholePeriodPieceSlot_relinkIncoming hActive ρ hFix a i.isLt

include hActive hFix in
/-- The common physical exterior has the same slot list in every such
whole-period assignment. -/
theorem wholePeriodExteriorSlots_physicalRelink :
    wholePeriodExteriorSlots (ρ * σ) k active = wholePeriodExteriorSlots σ k active := by
  have hRange (π : Equiv.Perm ι) : Set.range (wholePeriodArmSlot π k active) =
      Set.range (fun a : (active × Bool) × Fin (halfPieces k) ↦ wholePeriodChronologicalArmSlot π k active a.1 a.2) := by
    let e := (Equiv.prodAssoc active Bool (Fin (halfPieces k))).trans
      ((Equiv.refl active).prodCongr (chronologicalArmIndex (halfPieces k)))
    have h (a : (active × Bool) × Fin (halfPieces k)) := wholePeriodChronologicalArmSlot_eq π k active a.1 a.2
    exact (relink_range_comp _ e).trans (congrArg Set.range (funext h))
  unfold wholePeriodExteriorSlots
  rw [hRange, hRange]
  congr 1
  let e := (wholePeriodPhysicalArmRelink ρ hFix).prodCongr (Equiv.refl (Fin (halfPieces k)))
  exact (relink_range_comp _ e).trans (congrArg Set.range (funext fun a ↦
    wholePeriodChronologicalArmSlot_physicalRelink hActive ρ hFix a.1 a.2))

include hActive hFix in
/-- Strict arm joints are matched by the same unchanged physical
coordinate. Thus the free and fixed exposed vertices have a common index. -/
theorem wholePeriodArmJointComplement_physicalRelink :
    wholePeriodArmJointComplement (ρ * σ) k active = wholePeriodArmJointComplement σ k active := by
  unfold wholePeriodArmJointComplement
  congr 1
  let e := (Equiv.prodAssoc active Bool (Fin (halfPieces k - 1))).symm.trans
    (((wholePeriodPhysicalArmRelink ρ hFix).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc active Bool (Fin (halfPieces k - 1))))
  refine (relink_range_comp _ e).trans (congrArg Set.range (funext ?_))
  rintro ⟨a, c, j⟩
  have hj := j.isLt
  cases c
  · change wholePeriodPieceSlot (ρ * σ) k a.val (halfPieces k + j.val + 1) = _
    exact wholePeriodPieceSlot_relinkOutgoing hActive ρ hFix a (by omega) (by omega)
  · change wholePeriodPieceSlot (ρ * σ) k (ρ a.val) (j.val + 1) = _
    exact wholePeriodPieceSlot_relinkIncoming hActive ρ hFix a (by omega)

end
end BoseEinstein.MarkedSegment
