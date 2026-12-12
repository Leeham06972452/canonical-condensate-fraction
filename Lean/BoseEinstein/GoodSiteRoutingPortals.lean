import BoseEinstein.GoodSiteRouting

/-!
# Safe portals and routed child paths

A good parent removes a width-two rectangular box, if it has any bad
children. At most four portals are removed on any face of a parent.
-/

namespace BoseEinstein.GoodSiteRouting

open SimpleGraph

variable {b : ℕ}

def Separated (x y : Child b) : Prop := ∃ i, 2 ≤ Nat.dist (x i).val (y i).val

def Safe (B : Option (Obstacle b)) (x : Child b) : Prop := B.elim True (fun O ↦ x ∉ O.cells)

/-- The coordinate minima and maxima of the bad children define the removed box. -/
theorem exists_removed_box (bad : Finset (Child b))
    (hgood : ∀ x ∈ bad, ∀ y ∈ bad, ¬ Separated x y) :
    ∃ O : Option (Obstacle b), ∀ x ∈ bad, ¬ Safe O x := by
  classical
  by_cases hn : bad.Nonempty
  · let S (i : Axis) := bad.image (fun c ↦ (c i).val)
    have hS (i : Axis) : (S i).Nonempty := hn.image _
    let lo (i : Axis) := (S i).min' (hS i)
    let hi (i : Axis) := (S i).max' (hS i)
    have hlo (i : Axis) : lo i ∈ S i := Finset.min'_mem _ _
    have hhi (i : Axis) : hi i ∈ S i := Finset.max'_mem _ _
    have hmin {x : Child b} (hx : x ∈ bad) (i : Axis) : lo i ≤ (x i).val :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
    have hmax {x : Child b} (hx : x ∈ bad) (i : Axis) : (x i).val ≤ hi i :=
      Finset.le_max' (S i) (x i).val (Finset.mem_image_of_mem (fun c ↦ (c i).val) hx)
    let O : Obstacle b := {
      lo := lo
      hi := hi
      lo_le_hi := fun i ↦ Finset.min'_le _ _ (hhi i)
      hi_lt := fun i ↦ by
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (hhi i)
        exact hc ▸ (c i).isLt
      width := fun i ↦ by
        obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp (hlo i)
        obtain ⟨y, hy, hyi⟩ := Finset.mem_image.mp (hhi i)
        by_contra hwidth
        apply hgood x hx y hy
        refine ⟨i, ?_⟩
        rw [Nat.dist, hxi, hyi]
        omega }
    exact ⟨some O, fun x hx hs ↦ hs (fun i ↦ ⟨hmin hx i, hmax hx i⟩)⟩
  · exact ⟨none, fun x hx ↦ (hn ⟨x, hx⟩).elim⟩

private theorem perm_ne (e : Equiv.Perm Axis) {i j : Axis} (h : i ≠ j) : e i ≠ e j :=
  fun h' ↦ h (e.injective h')

/-- The two transverse coordinates specify a child on a face. -/
def faceChild (e : Equiv.Perm Axis) (side : Fin b) (u : Fin b × Fin b) : Child b := fun i ↦
  if i = e 0 then side else if i = e 1 then u.1 else u.2

@[simp] theorem faceChild_normal (e : Equiv.Perm Axis) (side : Fin b) (u : Fin b × Fin b) :
    faceChild e side u (e 0) = side := by simp [faceChild]

@[simp] theorem faceChild_first (e : Equiv.Perm Axis) (side : Fin b) (u : Fin b × Fin b) :
    faceChild e side u (e 1) = u.1 := by
  simp [faceChild, perm_ne e (by decide : (1 : Axis) ≠ 0)]

@[simp] theorem faceChild_second (e : Equiv.Perm Axis) (side : Fin b) (u : Fin b × Fin b) :
    faceChild e side u (e 2) = u.2 := by
  simp [faceChild, perm_ne e (by decide : (2 : Axis) ≠ 0), perm_ne e (by decide : (2 : Axis) ≠ 1)]

private theorem obstacle_card_le (O : Obstacle b) : O.cells.ncard ≤ 8 := by
  classical
  let f (c : O.cells) (i : Axis) : Fin 2 :=
    ⟨(c.val i).val - O.lo i, by have := c.property i; have := O.width i; omega⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := congrArg (fun g : Axis → Fin 2 ↦ (g i).val) h
    change (x.val i).val - O.lo i = (y.val i).val - O.lo i at hi
    have := x.property i
    have := y.property i
    omega
  have h := Fintype.card_le_of_injective f hf
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [Fintype.card_pi] using h

private theorem unsafe_face_card_le (O : Option (Obstacle b)) (e : Equiv.Perm Axis) (side : Fin b) :
    {u : Fin b × Fin b | ¬ Safe O (faceChild e side u)}.ncard ≤ 4 := by
  classical
  cases O with
  | none => simp [Safe]
  | some O =>
    have heq : {u : Fin b × Fin b | ¬ Safe (some O) (faceChild e side u)} =
        {u : Fin b × Fin b | faceChild e side u ∈ O.cells} := by ext u; simp [Safe]
    rw [heq]
    let D := {u : Fin b × Fin b | faceChild e side u ∈ O.cells}
    have h₁ (u : D) := u.property (e 1)
    have h₂ (u : D) := u.property (e 2)
    simp only [faceChild_first] at h₁
    simp only [faceChild_second] at h₂
    let f (u : D) : Fin 2 × Fin 2 :=
      (⟨u.val.1.val - O.lo (e 1), by have := h₁ u; have := O.width (e 1); omega⟩,
       ⟨u.val.2.val - O.lo (e 2), by have := h₂ u; have := O.width (e 2); omega⟩)
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · have he := congrArg (fun z : Fin 2 × Fin 2 ↦ z.1.val) h
        change x.val.1.val - O.lo (e 1) = y.val.1.val - O.lo (e 1) at he
        have := h₁ x
        have := h₁ y
        omega
      · have he := congrArg (fun z : Fin 2 × Fin 2 ↦ z.2.val) h
        change x.val.2.val - O.lo (e 2) = y.val.2.val - O.lo (e 2) at he
        have := h₂ x
        have := h₂ y
        omega
    have h := Fintype.card_le_of_injective f hf
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simpa [Fintype.card_prod, D] using h

/-- At most eight of a parent's children are removed. -/
theorem safe_children_card (O : Option (Obstacle b)) :
    b ^ 3 - 8 ≤ {x : Child b | Safe O x}.ncard := by
  classical
  cases O with
  | none => simp [Safe, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
  | some O =>
    change b ^ 3 - 8 ≤ O.cellsᶜ.ncard
    have hc := obstacle_card_le O
    rw [Set.ncard_compl, Nat.card_eq_fintype_card]
    simpa [Fintype.card_pi] using Nat.sub_le_sub_left hc (b ^ 3)

/-- For two abutting faces, matching their transverse coordinates loses at
most eight of the candidate pairs. -/
theorem safe_portals_card (O₁ O₂ : Option (Obstacle b)) (e : Equiv.Perm Axis) (s₁ s₂ : Fin b) :
    b ^ 2 - 8 ≤ {p : Fin b × Fin b | Safe O₁ (faceChild e s₁ p) ∧ Safe O₂ (faceChild e s₂ p)}.ncard := by
  classical
  let U₁ := {p : Fin b × Fin b | ¬ Safe O₁ (faceChild e s₁ p)}
  let U₂ := {p : Fin b × Fin b | ¬ Safe O₂ (faceChild e s₂ p)}
  have h := (Set.ncard_union_le U₁ U₂).trans (Nat.add_le_add (unsafe_face_card_le O₁ e s₁)
    (unsafe_face_card_le O₂ e s₂))
  have heq : {p : Fin b × Fin b | Safe O₁ (faceChild e s₁ p) ∧ Safe O₂ (faceChild e s₂ p)} =
      (U₁ ∪ U₂)ᶜ := by ext p; simp [U₁, U₂]
  rw [heq, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ← pow_two]
  exact Nat.sub_le_sub_left h _

/-- A point reached after the detours is within two of a raw segment's
fixed transverse coordinates. -/
def NearAxisTrace (e : Equiv.Perm Axis) (x y c : Child b) : Prop :=
  ∃ d : Child b, AxisTrace e x y d ∧ ∀ i, Nat.dist (c i).val (d i).val ≤ 2

/-- A bounded simple route through a given safe waypoint, up to the loop
erasure, with support controlled by the two prescribed coordinate walks. -/
theorem exists_safe_path (O : Option (Obstacle b)) (hb : 3 ≤ b) {u v w : Child b}
    (hu : Safe O u) (hv : Safe O v) (hw : Safe O w) (e₁ e₂ : Equiv.Perm Axis) :
    ∃ p : (grid b).Path u v, (p : (grid b).Walk u v).length ≤ 378 * b ∧
      ∀ c ∈ (p : (grid b).Walk u v).support,
        Safe O c ∧ (NearAxisTrace e₁ u w c ∨ NearAxisTrace e₂ v w c) := by
  classical
  have hbounds (x : Child b) (i : Axis) : 0 ≤ (x i).val ∧ (x i).val ≤ b :=
    ⟨Nat.zero_le _, (x i).isLt.le⟩
  obtain ⟨p, hp, hpS⟩ := exists_box_walk_with_trace _ _ u w (hbounds u) (hbounds w) e₁
  obtain ⟨q, hq, hqS⟩ := exists_box_walk_with_trace _ _ v w (hbounds v) (hbounds w) e₂
  let r := p.append q.reverse
  have hr : r.length ≤ 6 * b := by simp [r]; omega
  have hrS {c : Child b} (hc : c ∈ r.support) : AxisTrace e₁ u w c ∨ AxisTrace e₂ v w c := by
    rcases (SimpleGraph.Walk.mem_support_append_iff p q.reverse).mp hc with hc | hc
    · exact Or.inl (hpS c hc).2
    · exact Or.inr (hqS c (by simpa using hc)).2
  have hlift {c d : Child b} (hc : d ∈ r.support) (hd : ∀ i, Nat.dist (c i).val (d i).val ≤ 2) :
      NearAxisTrace e₁ u w c ∨ NearAxisTrace e₂ v w c := by
    rcases hrS hc with h | h
    · exact Or.inl ⟨d, h, hd⟩
    · exact Or.inr ⟨d, h, hd⟩
  have hself (c : Child b) (i : Axis) : Nat.dist (c i).val (c i).val ≤ 2 := by simp
  have hrepair : ∃ s : (grid b).Walk u v, s.length ≤ 378 * b ∧
      ∀ c ∈ s.support, Safe O c ∧ (NearAxisTrace e₁ u w c ∨ NearAxisTrace e₂ v w c) := by
    cases O with
    | none => exact ⟨r, by omega, fun c hc ↦ ⟨trivial, hlift hc (hself c)⟩⟩
    | some O =>
      obtain ⟨s, hs, hsS⟩ := O.exists_detoured_walk hb r hu hv
      have : s.length ≤ 63 * (6 * b) := hs.trans (Nat.mul_le_mul_left _ hr)
      refine ⟨s, by simpa [← Nat.mul_assoc] using this, fun c hc ↦ ?_⟩
      obtain ⟨hsafe, hc | ⟨hlayer, d, hd₁, hd₂⟩⟩ := hsS c hc
      · exact ⟨hsafe, hlift hc (hself c)⟩
      · exact ⟨hsafe, hlift hd₁ (O.layer_dist_le_two hlayer hd₂)⟩
  obtain ⟨s, hsN, hsS⟩ := hrepair
  refine ⟨s.toPath, ?_, fun c hc ↦ hsS c (s.support_toPath_subset_support hc)⟩
  have hsL := s.support_bypass_sublist_support.length_le
  simp only [SimpleGraph.Walk.length_support] at hsL
  exact (Nat.le_of_add_le_add_right hsL).trans hsN

end BoseEinstein.GoodSiteRouting
