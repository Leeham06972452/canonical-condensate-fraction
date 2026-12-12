import BoseEinstein.GoodSiteRoutingTorus

/-!
# Periodic encounter neighborhoods

A periodic neighborhood has at most the cardinality of the corresponding
box in the unwrapped lattice. For radii smaller than the branching base,
encountering children have adjacent or equal parents in each coordinate.
-/

namespace BoseEinstein.GoodSiteRouting

def CoordinateNear {n : ℕ} (r : ℕ) (x y : Fin n) : Prop :=
  let d := Nat.dist x.val y.val
  d ≤ r ∨ n - d ≤ r

theorem CoordinateNear.symm {n r : ℕ} {x y : Fin n} (h : CoordinateNear r x y) :
    CoordinateNear r y x := by
  have hd : Nat.dist x.val y.val = Nat.dist y.val x.val := by rw [Nat.dist, Nat.dist, add_comm]
  simpa [CoordinateNear, hd] using h

def PeriodicNear {n : ℕ} (r : ℕ) (x y : Child n) : Prop :=
  ∀ i, CoordinateNear r (x i) (y i)

theorem PeriodicNear.symm {n r : ℕ} {x y : Child n} (h : PeriodicNear r x y) : PeriodicNear r y x :=
  fun i ↦ (h i).symm

private def offset {n : ℕ} (p x : Fin n) : ℕ :=
  if p.val ≤ x.val then x.val - p.val else n - (p.val - x.val)

private theorem offset_lt {n : ℕ} (p x : Fin n) : offset p x < n := by
  have := p.isLt
  have := x.isLt
  unfold offset
  split <;> omega

private theorem offset_injective {n : ℕ} (p : Fin n) : Function.Injective (offset p) := by
  intro x y h
  apply Fin.ext
  have := p.isLt
  have := x.isLt
  have := y.isLt
  unfold offset at h
  split at h <;> split at h <;> omega

private theorem offset_near {n r : ℕ} {p x : Fin n} (h : CoordinateNear r p x) :
    offset p x ≤ r ∨ n - offset p x ≤ r := by
  have := p.isLt
  have := x.isLt
  unfold CoordinateNear Nat.dist at h
  unfold offset
  split <;> omega

private def nearIndex {n r : ℕ} (p x : Fin n) (h : CoordinateNear r p x) : Fin (2 * r + 1) :=
  ⟨if offset p x ≤ r then offset p x else r + (n - offset p x), by
    have := offset_near h
    split <;> omega⟩

private theorem nearIndex_injective {n r : ℕ} (p x y : Fin n)
    (hx : CoordinateNear r p x) (hy : CoordinateNear r p y)
    (h : nearIndex p x hx = nearIndex p y hy) : x = y := by
  apply offset_injective p
  have hx' := offset_lt p x
  have hy' := offset_lt p y
  have hh := congrArg Fin.val h
  unfold nearIndex at hh
  dsimp at hh
  split at hh <;> split at hh <;> omega

/-- There are at most `(2*r+1)^3` vertices within periodic sup distance `r`
of any fixed vertex. -/
theorem periodicNear_card {n : ℕ} (r : ℕ) (p : Child n) :
    {x : Child n | PeriodicNear r p x}.ncard ≤ (2 * r + 1) ^ 3 := by
  classical
  let D := {x : Child n | PeriodicNear r p x}
  let f (x : D) : Child (2 * r + 1) := fun i ↦ nearIndex (p i) (x.val i) (x.property i)
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    exact nearIndex_injective (p i) _ _ _ _ (congrFun h i)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [Fintype.card_pi, D] using Fintype.card_le_of_injective f hinj

/-- Within any fixed parent, at most `(2*r+1)^3` children can encounter a
fixed child in the global periodic grid. -/
theorem periodicNear_in_parent_card {n b : ℕ} (r : ℕ) (p : Child n) (y : Child (n * b)) :
    {x : Child b | PeriodicNear r y (finePoint (p, x))}.ncard ≤ (2 * r + 1) ^ 3 := by
  let D := {x : Child b | PeriodicNear r y (finePoint (p, x))}
  let E := {x : Child (n * b) | PeriodicNear r y x}
  have hinj : Function.Injective (fun x : Child b ↦ finePoint (p, x)) := fun x z h ↦
    congrArg Prod.snd (finePoint_injective h)
  exact (Set.ncard_le_ncard_of_injOn (s := D) (t := E) _ (fun _ hx ↦ hx) hinj.injOn).trans
    (periodicNear_card r y)

private theorem projects_of_order {n b r : ℕ} (hr : r < b) {p q : Fin n} {u v : Fin b}
    (hle : p.val ≤ q.val) (hc : CoordinateNear r (fineCoord p u) (fineCoord q v)) :
    CoordinateNear 1 p q := by
  by_contra h
  have hp := p.isLt
  have hq := q.isLt
  have hu := u.isLt
  have hv := v.isLt
  have hfar : p.val + 2 ≤ q.val := by
    have hm : ¬ Nat.dist p.val q.val ≤ 1 := fun he ↦ h (Or.inl he)
    rw [Nat.dist] at hm
    omega
  have hwrap : q.val + 2 ≤ n + p.val := by
    have hm : ¬ n - Nat.dist p.val q.val ≤ 1 := fun he ↦ h (Or.inr he)
    rw [Nat.dist] at hm
    omega
  have hf := Nat.mul_le_mul_right b hfar
  have hw := Nat.mul_le_mul_right b hwrap
  rw [Nat.add_mul] at hf
  rw [Nat.add_mul, Nat.add_mul] at hw
  simp only [CoordinateNear, fineCoord, Nat.dist] at hc
  omega

theorem coordinateNear_parent {n b r : ℕ} (hr : r < b) {p q : Fin n} {u v : Fin b}
    (h : CoordinateNear r (fineCoord p u) (fineCoord q v)) : CoordinateNear 1 p q := by
  by_cases hle : p.val ≤ q.val
  · exact projects_of_order hr hle h
  · exact (projects_of_order hr (by omega : q.val ≤ p.val) h.symm).symm

/-- Two children encountered within radius strictly smaller than a parent's
side must come from parents at periodic distance at most one. -/
theorem periodicNear_parent {n b r : ℕ} (hr : r < b) {x y : Child n × Child b}
    (h : PeriodicNear r (finePoint x) (finePoint y)) : PeriodicNear 1 x.1 y.1 :=
  fun i ↦ coordinateNear_parent hr (h i)

end BoseEinstein.GoodSiteRouting
