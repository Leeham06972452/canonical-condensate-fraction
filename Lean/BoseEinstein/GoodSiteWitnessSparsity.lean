import BoseEinstein.BadBlock
import BoseEinstein.GoodSiteRoutingPortals

/-!
# Counts in aligned cubes for binary witnesses

Fine coordinates read child indices from the root down. The coordinates
of an aligned block of side `b ^ m` are obtained by division by `b ^ m`.
-/

namespace BoseEinstein.GoodSiteWitness

open BadBlock GoodSiteRouting

abbrev Position := Axis → ℕ

/-- Fine coordinates of an address inside the block at `base`. -/
def place {b : ℕ} (base : Position) : {d : ℕ} → Address (Child b) d → Position
  | 0, _ => base
  | _ + 1, a => place (fun i ↦ base i * b + (a 0 i).val) (Fin.tail a)

theorem place_div {b d : ℕ} (base : Position)
    (a : Address (Child b) d) (i : Axis) : place base a i / b ^ d = base i := by
  induction d generalizing base with
  | zero => simp [place]
  | succ d ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    change (place (fun k ↦ base k * b + (a 0 k).val) (Fin.tail a) i / b ^ d) / b = _
    rw [ih]
    exact Nat.div_eq_of_lt_le (by omega) (by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left (a 0 i).isLt _)

theorem place_injective {b d : ℕ} (base : Position) :
    Function.Injective (place (b := b) (d := d) base) := by
  induction d generalizing base with
  | zero =>
    intro a c _
    ext i
    exact Fin.elim0 i
  | succ d ih =>
    intro a c h
    have he (i : Axis) : base i * b + (a 0 i).val = base i * b + (c 0 i).val := by
      simpa only [place, place_div] using congrArg (fun f : Position ↦ f i / b ^ d) h
    have hhead : a 0 = c 0 := by
      funext i
      exact Fin.ext (Nat.add_left_cancel (he i))
    change place (fun i ↦ base i * b + (a 0 i).val) (Fin.tail a) =
      place (fun i ↦ base i * b + (c 0 i).val) (Fin.tail c) at h
    rw [← hhead] at h
    have htail := ih _ h
    exact (Fin.cons_self_tail a).symm.trans (by rw [hhead, htail, Fin.cons_self_tail])

theorem separated_ne {b : ℕ} {x y : Child b} (h : Separated x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, hi⟩ := h
  simp [Nat.dist] at hi

/-- The coordinates of a site at the scale with block side `side`. -/
def blockAt (side : ℕ) (x : Position) : Position := fun i ↦ x i / side

private theorem place_div_of_blockAt {b d m : ℕ} (hm : m ≤ d)
    (base : Position) (a : Address (Child b) d) (q : Position)
    (h : blockAt (b ^ m) (place base a) = q) (i : Axis) :
    place base a i / b ^ d = q i / b ^ (d - m) := by
  have hd : b ^ d = b ^ m * b ^ (d - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hd, ← Nat.div_div_eq_div_mul]
  exact congrArg (fun x : Position ↦ x i / b ^ (d - m)) h

/-- Each aligned level-`m` block contains at most `2 ^ m` leaves of a
witness. Below its root such a block can meet only one child subtree. -/
theorem card_branches_blockAt_le {b d : ℕ} (w : Witness (Child b) d)
    (hw : w.Valid Separated) (base q : Position) (m : ℕ) :
    {p | blockAt (b ^ m) (place base (w.address p)) = q}.ncard ≤ 2 ^ m := by
  induction d generalizing base with
  | zero =>
    apply le_trans (Set.ncard_le_ncard (Set.subset_univ _))
    simp
    have : 0 < (2 : ℕ) ^ m := by positivity
    omega
  | succ d ih =>
    by_cases hm : m ≤ d
    · rcases w with ⟨⟨x, y⟩, f, g⟩
      obtain ⟨hxy, hf, hg⟩ := hw
      let w : Witness (Child b) (d + 1) := ((x, y), f, g)
      let S := {p | blockAt (b ^ m) (place base (w.address p)) = q}
      change S.ncard ≤ _
      have hhead (p p' : Address Bool (d + 1)) (hp : p ∈ S) (hp' : p' ∈ S) : p 0 = p' 0 := by
        have he (i : Axis) :
            place base (w.address p) i / b ^ d = place base (w.address p') i / b ^ d :=
          (place_div_of_blockAt hm _ _ _ hp i).trans (place_div_of_blockAt hm _ _ _ hp' i).symm
        cases hp₀ : p 0 <;> cases hp'₀ : p' 0 <;> try rfl
        · exact (separated_ne hxy (funext fun i ↦ Fin.ext (Nat.add_left_cancel (by
            simpa only [w, Witness.address, hp₀, hp'₀, Bool.false_eq_true, ↓reduceIte,
              place, Fin.cons_zero, place_div] using he i)))).elim
        · exact (separated_ne hxy (funext fun i ↦ Fin.ext (Nat.add_left_cancel (by
            simpa only [w, Witness.address, hp₀, hp'₀, Bool.false_eq_true, ↓reduceIte,
              place, Fin.cons_zero, place_div] using (he i).symm)))).elim
      by_cases hS : S.Nonempty
      · obtain ⟨p₀, hp₀⟩ := hS
        have hinj : Set.InjOn (fun p : Address Bool (d + 1) ↦ Fin.tail p) S := by
          intro p hp p' hp' he
          change Fin.tail p = Fin.tail p' at he
          exact (Fin.cons_self_tail p).symm.trans
            (by rw [hhead p p' hp hp', he, Fin.cons_self_tail])
        cases h : p₀ 0
        · let base' : Position := fun i ↦ base i * b + (x i).val
          refine (Set.ncard_le_ncard_of_injOn _ ?_ hinj).trans (ih f hf base')
          intro p hp
          have hp' := (hhead p p₀ hp hp₀).trans h
          simpa only [S, w, Set.mem_ofPred_eq, Witness.address, hp', Bool.false_eq_true,
            ↓reduceIte, place, Fin.cons_zero, Fin.tail_cons, base'] using hp
        · let base' : Position := fun i ↦ base i * b + (y i).val
          refine (Set.ncard_le_ncard_of_injOn _ ?_ hinj).trans (ih g hg base')
          intro p hp
          have hp' := (hhead p p₀ hp hp₀).trans h
          simpa only [S, w, Set.mem_ofPred_eq, Witness.address, hp', ↓reduceIte, place,
            Fin.cons_zero, Fin.tail_cons, base'] using hp
      · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
        exact Nat.zero_le _
    · apply le_trans (Set.ncard_le_ncard (Set.subset_univ _))
      simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool] using
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d + 1 ≤ m))

end BoseEinstein.GoodSiteWitness
