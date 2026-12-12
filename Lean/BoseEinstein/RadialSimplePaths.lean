import BoseEinstein.RadialPathDisplacement
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Simple paths in the vacancy deformation

Erasing loops preserves the two endpoints and does not increase a
nonnegative path cost. Thus the radial increases are realized by
a finite family of lists of distinct particle labels.
-/

namespace BoseEinstein

open Set SimpleGraph
open scoped BigOperators

noncomputable section

variable {ι : Type*}

private theorem clearancePathCost_uncons (c : ι → ι → ℝ) {n : ℕ} (p : Fin (n + 2) → ι) :
    clearancePathCost c p = c (p 0) (p 1) + clearancePathCost c (p ∘ Fin.succ) := by
  unfold clearancePathCost
  rw [Fin.sum_univ_succ]
  rfl

private def walkClearanceCost (c : ι → ι → ℝ) {u v : ι} (w : (⊤ : SimpleGraph ι).Walk u v) : ℝ :=
  (w.darts.map fun d ↦ c d.fst d.snd).sum

private theorem walkClearanceCost_cons (c : ι → ι → ℝ) {u v z : ι}
    (h : (⊤ : SimpleGraph ι).Adj u v) (w : (⊤ : SimpleGraph ι).Walk v z) :
    walkClearanceCost c (.cons h w) = c u v + walkClearanceCost c w := rfl

private theorem exists_walk_le_clearancePathCost (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    {n : ℕ} (p : Fin (n + 1) → ι) :
    ∃ w : (⊤ : SimpleGraph ι).Walk (p 0) (p (Fin.last n)), walkClearanceCost c w ≤ clearancePathCost c p := by
  induction n with
  | zero =>
    have h : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h]
    refine ⟨.nil, ?_⟩
    simp [walkClearanceCost, clearancePathCost]
  | succ n ih =>
    have hLast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    obtain ⟨w₀, hw₀⟩ := ih (p ∘ Fin.succ)
    let w : (⊤ : SimpleGraph ι).Walk (p 1) (p (Fin.last (n + 1))) :=
      w₀.copy (by simp only [Function.comp_apply, Fin.succ_zero_eq_one]) (by
        simp only [Function.comp_apply, hLast])
    have hw' : walkClearanceCost c w ≤ clearancePathCost c (p ∘ Fin.succ) := by
      simp only [walkClearanceCost, w]
      exact hw₀
    rw [clearancePathCost_uncons]
    by_cases h : p 0 = p 1
    · refine ⟨w.copy h.symm rfl, ?_⟩
      have hCopy : walkClearanceCost c (w.copy h.symm rfl) = walkClearanceCost c w := by
        rw [walkClearanceCost, Walk.darts_copy]
        rfl
      rw [hCopy]
      exact hw'.trans (le_add_of_nonneg_left (hc _ _))
    · refine ⟨.cons ((top_adj _ _).2 h) w, ?_⟩
      rw [walkClearanceCost_cons]
      exact add_le_add le_rfl hw'

private theorem clearancePathCost_getVert (c : ι → ι → ℝ) {u v : ι} (w : (⊤ : SimpleGraph ι).Walk u v) :
    clearancePathCost c (fun i : Fin (w.length + 1) ↦ w.getVert i) = walkClearanceCost c w := by
  induction w with
  | nil => rfl
  | @cons u v z h p ih =>
    rw [walkClearanceCost_cons]
    change clearancePathCost c (fun i : Fin (p.length + 2) ↦ (p.cons h).getVert i) = _
    rw [clearancePathCost_uncons]
    have hZero : (p.cons h).getVert 0 = u := Walk.getVert_zero _
    have hOne : (p.cons h).getVert 1 = v := by rw [Walk.getVert_cons_succ, Walk.getVert_zero]
    change c ((p.cons h).getVert 0) ((p.cons h).getVert 1) +
      clearancePathCost c (fun i : Fin (p.length + 1) ↦ p.getVert i) = _
    rw [hZero, hOne, ih]

private theorem walkClearanceCost_bypass_le [DecidableEq ι]
    (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j) {u v : ι} (w : (⊤ : SimpleGraph ι).Walk u v) :
    walkClearanceCost c w.bypass ≤ walkClearanceCost c w := by
  unfold walkClearanceCost
  apply (w.darts_bypass_sublist_darts.map _).sum_le_sum
  intro r hr
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
  exact hc d.fst d.snd

/-- Removing cycles from a list preserves its endpoints and does not increase its cost. -/
theorem exists_injective_clearancePath_le (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    {n : ℕ} (p : Fin (n + 1) → ι) :
    ∃ (m : ℕ) (q : Fin (m + 1) → ι), Function.Injective q ∧
      q 0 = p 0 ∧ q (Fin.last m) = p (Fin.last n) ∧ clearancePathCost c q ≤ clearancePathCost c p := by
  classical
  obtain ⟨w, hw⟩ := exists_walk_le_clearancePathCost c hc p
  let r := w.bypass
  let q (i : Fin (r.length + 1)) := r.getVert i
  refine ⟨r.length, q, ?_, r.getVert_zero, r.getVert_length, ?_⟩
  · intro i j hij
    exact Fin.ext (w.bypass_isPath.getVert_injOn (Nat.lt_succ_iff.mp i.isLt)
      (Nat.lt_succ_iff.mp j.isLt) hij)
  · rw [show clearancePathCost c q = walkClearanceCost c r from clearancePathCost_getVert c r]
    exact (walkClearanceCost_bypass_le c hc w).trans hw

/-- The offers at a label whose paths have distinct vertices. -/
def simpleRadialIncreaseOffers (a : ι → ℝ) (c : ι → ι → ℝ) (j : ι) : Set ℝ :=
  {r | r = 0 ∨ ∃ (n : ℕ) (p : Fin (n + 1) → ι), Function.Injective p ∧
    p (Fin.last n) = j ∧ r = a (p 0) - clearancePathCost c p}

private theorem simpleRadialIncreaseOffers_finite [Fintype ι]
    (a : ι → ℝ) (c : ι → ι → ℝ) (j : ι) : (simpleRadialIncreaseOffers a c j).Finite := by
  let Ω := (n : Fin (Fintype.card ι)) × (Fin (n.val + 1) → ι)
  let g (p : Ω) := a (p.2 0) - clearancePathCost c p.2
  have hFin : ({0} ∪ range g).Finite := (finite_singleton _).union (finite_range _)
  refine hFin.subset ?_
  rintro r (h | ⟨n, p, hp, _, rfl⟩)
  · exact Or.inl h
  · have hn : n < Fintype.card ι := by
      have hCard := Fintype.card_le_of_injective p hp
      rw [Fintype.card_fin] at hCard
      omega
    exact Or.inr ⟨⟨⟨n, hn⟩, p⟩, rfl⟩

set_option maxHeartbeats 550000 in
/-- The radial increase is the maximum of the finitely many simple-path offers. -/
theorem radialIncrease_eq_sSup_simpleOffers [Fintype ι] (a : ι → ℝ) (c : ι → ι → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (j : ι) :
    radialIncrease a c j = sSup (simpleRadialIncreaseOffers a c j) := by
  have hFin := simpleRadialIncreaseOffers_finite a c j
  have hSimple : (simpleRadialIncreaseOffers a c j).Nonempty := ⟨0, Or.inl rfl⟩
  have hIncl : simpleRadialIncreaseOffers a c j ⊆ radialIncreaseOffers a c j := by
    rintro r (h | ⟨n, p, _, hEnd, hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨n, p, hEnd, hr⟩
  have hUpper : ∀ r ∈ radialIncreaseOffers a c j, r ≤ sSup (simpleRadialIncreaseOffers a c j) := by
    rintro r (h | ⟨n, p, hEnd, hr⟩)
    · rw [h]
      exact le_csSup hFin.bddAbove (Or.inl rfl)
    · obtain ⟨m, q, hq, hStart, hLast, hCost⟩ := exists_injective_clearancePath_le c hc p
      have hQ : a (q 0) - clearancePathCost c q ∈ simpleRadialIncreaseOffers a c j :=
        Or.inr ⟨m, q, hq, hLast.trans hEnd, rfl⟩
      have hComp : r ≤ a (q 0) - clearancePathCost c q := by
        rw [hr, hStart]
        exact sub_le_sub_left hCost _
      exact hComp.trans (le_csSup hFin.bddAbove hQ)
  have hBound : BddAbove (radialIncreaseOffers a c j) := ⟨_, hUpper⟩
  unfold radialIncrease
  exact le_antisymm (csSup_le (hSimple.mono hIncl) hUpper)
    (csSup_le hSimple (fun r hr ↦ le_csSup hBound (hIncl hr)))

/-- A positive radial increase is attained by a path with distinct particle labels. -/
theorem exists_simple_radialIncrease_witness [Fintype ι] (a : ι → ℝ) (c : ι → ι → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (j : ι) (hpos : 0 < radialIncrease a c j) :
    ∃ (n : ℕ) (p : Fin (n + 1) → ι), Function.Injective p ∧
      p (Fin.last n) = j ∧ radialIncrease a c j = a (p 0) - clearancePathCost c p := by
  have hZero : (simpleRadialIncreaseOffers a c j).Nonempty := ⟨0, Or.inl rfl⟩
  have hMem := hZero.csSup_mem (simpleRadialIncreaseOffers_finite a c j)
  rw [← radialIncrease_eq_sSup_simpleOffers a c hc j] at hMem
  exact hMem.resolve_left hpos.ne'

/-- A prefix has no larger cost when all edge costs are nonnegative. -/
theorem clearancePathCost_prefix_le (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    {m n : ℕ} (hm : m ≤ n) (p : Fin (n + 1) → ι) :
    clearancePathCost c (fun i : Fin (m + 1) ↦ p (Fin.castLE (Nat.succ_le_succ hm) i)) ≤
      clearancePathCost c p := by
  let e : Fin m ↪ Fin n := ⟨Fin.castLE hm, fun _ _ h ↦ Fin.ext (congrArg (fun j : Fin n ↦ j.val) h)⟩
  let w (i : Fin n) := c (p i.castSucc) (p i.succ)
  change (∑ i : Fin m, w (e i)) ≤ ∑ i : Fin n, w i
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hc _ _)

/-- A bound on the increase of radius along one edge sums over a path. -/
theorem radius_le_add_clearancePathCost (r : ι → ℝ) (c : ι → ι → ℝ) (a : ℝ)
    (hEdge : ∀ i j, r j ≤ r i + a + 2 * c i j) {n : ℕ} (p : Fin (n + 1) → ι) :
    r (p (Fin.last n)) ≤ r (p 0) + (n : ℝ) * a + 2 * clearancePathCost c p := by
  induction n with
  | zero =>
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    simp only [h0, Nat.cast_zero, zero_mul, add_zero, clearancePathCost, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, le_rfl]
  | succ n ih =>
    have hLast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    have hTail := ih (p ∘ Fin.succ)
    simp only [Function.comp_apply, hLast, Fin.succ_zero_eq_one] at hTail
    rw [clearancePathCost_uncons]
    simp only [Nat.cast_succ]
    linarith [hEdge (p 0) (p 1)]

end
end BoseEinstein
