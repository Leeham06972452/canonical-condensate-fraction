import BoseEinstein.GoodSiteRoutingRefinement

/-!
# Refinement on the periodic grid

The coarse coordinate followed by the child coordinate gives a fine
coordinate. Matching transverse portal indices makes the crossing a fine
edge even across the periodic seam.
-/

namespace BoseEinstein.GoodSiteRouting

open SimpleGraph

private def forward {n : ℕ} (u v : Fin n) : Prop :=
  u.val + 1 = v.val ∨ (u.val + 1 = n ∧ v.val = 0)

def periodicGrid (n : ℕ) : SimpleGraph (Child n) where
  Adj x y := x ≠ y ∧ ∃ i, (forward (x i) (y i) ∨ forward (y i) (x i)) ∧ ∀ j, j ≠ i → x j = y j
  symm := by
    constructor
    rintro x y ⟨h, i, hi, hother⟩
    exact ⟨h.symm, i, hi.symm, fun j hj ↦ (hother j hj).symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def fineCoord {n b : ℕ} (p : Fin n) (c : Fin b) : Fin (n * b) :=
  ⟨p.val * b + c.val, by
    calc
      _ < p.val * b + b := Nat.add_lt_add_left c.isLt _
      _ = (p.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * b := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt p.isLt)⟩

def finePoint {n b : ℕ} (x : Child n × Child b) : Child (n * b) :=
  fun i ↦ fineCoord (x.1 i) (x.2 i)

theorem finePoint_injective {n b : ℕ} : Function.Injective (finePoint (n := n) (b := b)) := by
  have hcoord (p : Fin n) (u : Fin b) : fineCoord p u = finProdFinEquiv (p, u) := by
    apply Fin.ext
    change p.val * b + u.val = u.val + b * p.val
    ac_rfl
  intro x y h
  have hcoord_eq (i : Axis) : (x.1 i, x.2 i) = (y.1 i, y.2 i) := by
    apply finProdFinEquiv.injective
    have he := congrFun h i
    change fineCoord (x.1 i) (x.2 i) = fineCoord (y.1 i) (y.2 i) at he
    simpa only [← hcoord] using he
  exact Prod.ext (funext fun i ↦ congrArg Prod.fst (hcoord_eq i))
    (funext fun i ↦ congrArg Prod.snd (hcoord_eq i))

def fineGrid (n b : ℕ) : SimpleGraph (Child n × Child b) :=
  (periodicGrid (n * b)).comap finePoint

private theorem internal_edge {n b : ℕ} (p : Child n) {u v : Child b} (h : (grid b).Adj u v) :
    (fineGrid n b).Adj (p, u) (p, v) := by
  obtain ⟨i, hi, hother⟩ := h
  change (periodicGrid _).Adj (finePoint (p, u)) (finePoint (p, v))
  have hdiff (huv : finePoint (p, u) = finePoint (p, v)) : False := by
    have he := congrArg (fun c : Child (n * b) ↦ (c i).val) huv
    change (p i).val * b + (u i).val = (p i).val * b + (v i).val at he
    omega
  refine ⟨hdiff, i, ?_, fun j hj ↦ ?_⟩
  · change forward (fineCoord (p i) (u i)) (fineCoord (p i) (v i)) ∨
      forward (fineCoord (p i) (v i)) (fineCoord (p i) (u i))
    rcases hi with hi | hi
    · exact Or.inl (Or.inl (by dsimp [fineCoord]; omega))
    · exact Or.inr (Or.inl (by dsimp [fineCoord]; omega))
  · simp [finePoint, hother j hj]

/-- Embed a parent's local child grid in the fine periodic graph. -/
def inParentHom {n b : ℕ} (p : Child n) : grid b →g fineGrid n b :=
  ⟨fun c ↦ (p, c), fun h ↦ internal_edge p h⟩

def inParentPath {n b : ℕ} (p : Child n) {u v : Child b} (path : (grid b).Path u v) :
    (fineGrid n b).Path (p, u) (p, v) :=
  ⟨path.val.map (inParentHom p), path.property.map (fun _ _ h ↦ congrArg Prod.snd h)⟩

theorem mem_inParentPath_iff {n b : ℕ} (p : Child n) {u v : Child b} (path : (grid b).Path u v)
    (c : Child n × Child b) : c ∈ (inParentPath p path).val.support ↔ c.1 = p ∧ c.2 ∈ path.val.support := by
  change c ∈ (path.val.map (inParentHom p)).support ↔ _
  rw [SimpleGraph.Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨rfl, hd⟩
  · rintro ⟨he, hd⟩
    exact ⟨c.2, hd, Prod.ext he.symm rfl⟩

private theorem forward_portals {n b : ℕ} (hb : 4 ≤ b) {p q : Child n} {i : Axis}
    (hstep : forward (p i) (q i)) (hother : ∀ j, j ≠ i → p j = q j) :
    ∃ e s t, ∀ x : Fin b × Fin b,
      (fineGrid n b).Adj (p, faceChild e s x) (q, faceChild e t x) := by
  let e := Equiv.swap 0 i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  let last : Fin b := ⟨b - 1, by omega⟩
  let zero : Fin b := ⟨0, by omega⟩
  refine ⟨e, last, zero, fun x ↦ ?_⟩
  let u := faceChild e last x
  let v := faceChild e zero x
  have hnormal₁ : u i = last := by rw [← he]; exact faceChild_normal e last x
  have hnormal₂ : v i = zero := by rw [← he]; exact faceChild_normal e zero x
  have hforw : forward (fineCoord (p i) (u i)) (fineCoord (q i) (v i)) := by
    rw [hnormal₁, hnormal₂]
    have hmul : (p i).val * b + (b - 1) + 1 = ((p i).val + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rcases hstep with h | ⟨h, hz⟩
    · left
      change (p i).val * b + (b - 1) + 1 = (q i).val * b + 0
      rw [hmul, h, Nat.add_zero]
    · right
      change (p i).val * b + (b - 1) + 1 = n * b ∧ (q i).val * b + 0 = 0
      simp [hmul, h, hz]
  have hfin : 2 ≤ n * b := by
    have hn' : 1 ≤ n := Nat.one_le_of_lt ((p i).isLt.trans_le (le_rfl))
    have hr := Nat.mul_le_mul_right b hn'
    simp only [Nat.one_mul] at hr
    omega
  have hne : finePoint (p, u) ≠ finePoint (q, v) := by
    intro h
    have hi := congrArg (fun a : Child (n * b) ↦ (a i).val) h
    change (fineCoord (p i) (u i)).val = (fineCoord (q i) (v i)).val at hi
    rcases hforw with hx | ⟨hx, hy⟩ <;> omega
  refine ⟨hne, i, Or.inl hforw, fun j hj ↦ ?_⟩
  simp [finePoint, hother j hj, faceChild, he, hj]

/-- The transverse indices parametrize all portal choices across a periodic
parent edge. Every matched pair is adjacent in the fine grid. -/
theorem exists_periodic_portals {n b : ℕ} (hb : 4 ≤ b) {p q : Child n}
    (h : (periodicGrid n).Adj p q) : ∃ e s t, ∀ x : Fin b × Fin b,
      (fineGrid n b).Adj (p, faceChild e s x) (q, faceChild e t x) := by
  obtain ⟨_, i, hi | hi, hother⟩ := h
  · exact forward_portals hb hi hother
  · obtain ⟨e, t, s, hs⟩ := forward_portals hb hi (fun j hj ↦ (hother j hj).symm)
    exact ⟨e, s, t, fun x ↦ (hs x).symm⟩

/-- A simple path of periodic parent blocks with safe terminal children
refines to a simple face-adjacent path of safe children. -/
theorem exists_periodic_refinement {n b : ℕ} (hb : 4 ≤ b)
    (O : Child n → Option (Obstacle b)) {p q : Child n}
    (r : (periodicGrid n).Walk p q) (hr : r.IsPath) {a z : Child b}
    (ha : Safe (O p) a) (hz : Safe (O q) z)
    (w : Child n → Child b) (hw : ∀ p, Safe (O p) (w p)) :
    ∃ t : (fineGrid n b).Path (p, a) (q, z),
      (∀ c ∈ (t : (fineGrid n b).Walk (p, a) (q, z)).support,
        c.1 ∈ r.support ∧ Safe (O c.1) c.2) ∧
      ∀ y : Child n, {c | c ∈ (t : (fineGrid n b).Walk (p, a) (q, z)).support ∧ c.1 = y}.ncard ≤
        378 * b + 1 := by
  apply exists_refined_path _ _ (by omega) O internal_edge ?_ w hw r hr ha hz
  intro x y hxy
  obtain ⟨e, s, t, he⟩ := exists_periodic_portals hb hxy
  let D := {u : Fin b × Fin b | Safe (O x) (faceChild e s u) ∧ Safe (O y) (faceChild e t u)}
  have hD : b ^ 2 - 8 ≤ D.ncard := safe_portals_card (O x) (O y) e s t
  have hn : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty] at hD
    have : 16 ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
    omega
  obtain ⟨u, hu, hv⟩ := hn
  exact ⟨_, _, hu, hv, he u⟩

end BoseEinstein.GoodSiteRouting
