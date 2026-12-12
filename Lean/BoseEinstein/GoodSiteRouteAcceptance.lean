import BoseEinstein.GoodSiteRoutingHierarchy
import BoseEinstein.RouteRejection

/-!
# Acceptance of the prescribed endpoints

A good top block and safe ancestors at the two endpoints give a simple
good-site path. A rejected environment is covered by the top-block event
and two finite series of bad-sibling events, one on each side of the
coarse scale.
-/

namespace BoseEinstein.GoodSiteRouting

open MeasureTheory
open scoped ENNReal

/-- The acceptance rule uses the actual safe terminal children of the two
endpoint chains. The top block is the unique block at depth zero. -/
def Accepted {b : ℕ} (depth : ℕ) (Good : (l : ℕ) → Child (b ^ l) → Prop)
    (O : (l : ℕ) → Child (b ^ l) → Option (Obstacle b)) (x y : ℕ → Child b) : Prop :=
  Good 0 (ancestor x 0) ∧ (∀ l < depth, Safe (O l (ancestor x l)) (x l)) ∧
    (∀ l < depth, Safe (O l (ancestor y l)) (y l))

theorem Accepted.exists_path {b depth : ℕ} (hb : 4 ≤ b)
    {Good : (l : ℕ) → Child (b ^ l) → Prop}
    {O : (l : ℕ) → Child (b ^ l) → Option (Obstacle b)} {x y : ℕ → Child b}
    (hGoodChild : ∀ l < depth, ∀ (p : Child (b ^ l)) (u : Child b),
      Good l p → Safe (O l p) u → Good (l + 1) (nextPoint b l (p, u)))
    (h : Accepted depth Good O x y) :
    ∃ p : (periodicGrid (b ^ depth)).Path (ancestor x depth) (ancestor y depth),
      ∀ u ∈ p.val.support, Good depth u :=
  exists_hierarchy_path hb O Good x y h.1 hGoodChild h.2.1 h.2.2

/-- The complete local bad-child pattern of a parent. -/
noncomputable def badChildren {b : ℕ} (Good : (l : ℕ) → Child (b ^ l) → Prop)
    (l : ℕ) (p : Child (b ^ l)) : Finset (Child b) := by
  classical
  exact Finset.univ.filter (fun u ↦ ¬ Good (l + 1) (nextPoint b l (p, u)))

@[simp] theorem mem_badChildren {b : ℕ} (Good : (l : ℕ) → Child (b ^ l) → Prop)
    (l : ℕ) (p : Child (b ^ l)) (u : Child b) :
    u ∈ badChildren Good l p ↔ ¬ Good (l + 1) (nextPoint b l (p, u)) := by
  simp [badChildren]

private theorem measurableSet_safe_of_local_obstacle {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (Good : Ω → (l : ℕ) → Child (b ^ l) → Prop)
    (hGood : ∀ l (v : Child (b ^ l)), MeasurableSet {ω | Good ω l v})
    (obstacle : Finset (Child b) → Option (Obstacle b)) (l : ℕ) (p : Child (b ^ l)) (u : Child b) :
    MeasurableSet {ω | Safe (obstacle (badChildren (Good ω) l p)) u} := by
  classical
  have hPattern (D : Finset (Child b)) : MeasurableSet {ω | badChildren (Good ω) l p = D} := by
    have hSet : {ω | badChildren (Good ω) l p = D} =
        ⋂ v : Child b, {ω | (¬ Good ω (l + 1) (nextPoint b l (p, v))) ↔ v ∈ D} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_badChildren]
    rw [hSet]
    refine MeasurableSet.iInter fun v ↦ ?_
    by_cases h : v ∈ D
    · have he : {ω | ¬ Good ω (l + 1) (nextPoint b l (p, v))} =
          {ω | Good ω (l + 1) (nextPoint b l (p, v))}ᶜ := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      simpa only [h, iff_true, he] using (hGood (l + 1) (nextPoint b l (p, v))).compl
    · simpa [h] using hGood (l + 1) (nextPoint b l (p, v))
  have hSet : {ω | Safe (obstacle (badChildren (Good ω) l p)) u} =
      ⋃ D : Finset (Child b), {ω | Safe (obstacle D) u ∧ badChildren (Good ω) l p = D} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨D, hs, hD⟩ ↦ hD.symm ▸ hs⟩
  rw [hSet]
  refine MeasurableSet.iUnion fun D ↦ ?_
  by_cases h : Safe (obstacle D) u
  · simpa [h] using hPattern D
  · simp [h]

/-- The acceptance event is measurable when each obstacle is chosen from the
finite local bad-child pattern. -/
theorem measurableSet_accepted_of_local_obstacle {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (Good : Ω → (l : ℕ) → Child (b ^ l) → Prop)
    (hGood : ∀ l (v : Child (b ^ l)), MeasurableSet {ω | Good ω l v})
    (obstacle : Finset (Child b) → Option (Obstacle b)) (depth : ℕ) (x y : ℕ → Child b) :
    MeasurableSet {ω | Accepted depth (Good ω) (fun l p ↦ obstacle (badChildren (Good ω) l p)) x y} := by
  let T (z : ℕ → Child b) (l : ℕ) :=
    {ω | Safe (obstacle (badChildren (Good ω) l (ancestor z l))) (z l)}
  have hT (z : ℕ → Child b) (l : ℕ) : MeasurableSet (T z l) :=
    measurableSet_safe_of_local_obstacle Good hGood obstacle l (ancestor z l) (z l)
  have hSet : {ω | Accepted depth (Good ω) (fun l p ↦ obstacle (badChildren (Good ω) l p)) x y} =
      {ω | Good ω 0 (ancestor x 0)} ∩ ((⋂ l : Fin depth, T x l) ∩ ⋂ l : Fin depth, T y l) := by
    ext ω
    simp only [Accepted, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, T]
    exact ⟨fun ⟨ht, hx, hy⟩ ↦ ⟨ht, fun l ↦ hx l l.isLt, fun l ↦ hy l l.isLt⟩,
      fun ⟨ht, hx, hy⟩ ↦ ⟨ht, fun l hl ↦ hx ⟨l, hl⟩, fun l hl ↦ hy ⟨l, hl⟩⟩⟩
  rw [hSet]
  exact (hGood 0 (ancestor x 0)).inter
    ((MeasurableSet.iInter fun l : Fin depth ↦ hT x l).inter
      (MeasurableSet.iInter fun l : Fin depth ↦ hT y l))

private def badSibling {Ω : Type*} {b : ℕ}
    (Good : Ω → (l : ℕ) → Child (b ^ l) → Prop) (x : ℕ → Child b) (l : ℕ) : Set Ω :=
  ⋃ u : Child b, {ω | ¬ Good ω (l + 1) (nextPoint b l (ancestor x l, u))}

private theorem measure_badSibling_le {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Good : Ω → (l : ℕ) → Child (b ^ l) → Prop) (x : ℕ → Child b) (l : ℕ) (a : ℝ)
    (hBad : ∀ p : Child (b ^ (l + 1)), μ.real {ω | ¬ Good ω (l + 1) p} ≤ a) :
    μ.real (badSibling Good x l) ≤ (b : ℝ) ^ 3 * a := by
  let E (u : Child b) : Set Ω := {ω | ¬ Good ω (l + 1) (nextPoint b l (ancestor x l, u))}
  have hSub : μ (⋃ u, E u) ≤ ∑ u, μ (E u) := by
    simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ) (s := E))
  have hFin : (∑ u, μ (E u)) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _
  calc
    _ ≤ (∑ u, μ (E u)).toReal := ENNReal.toReal_mono hFin hSub
    _ = ∑ u, μ.real (E u) := ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)
    _ ≤ ∑ _ : Child b, a := Finset.sum_le_sum fun u _ ↦ hBad (nextPoint b l (ancestor x l, u))
    _ = _ := by simp [Child, Fintype.card_pi]

/-- The rejection estimate is uniform in both endpoints and the total number
of levels. Depth `H` is the coarse grid and depths `0` through `H + J` run
from the full torus to the fine grid. -/
theorem measure_rejected_le {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (H J : ℕ)
    (Good : Ω → (l : ℕ) → Child (b ^ l) → Prop)
    (O : Ω → (l : ℕ) → Child (b ^ l) → Option (Obstacle b)) (x y : ℕ → Child b)
    (hEmpty : ∀ ω l p, (∀ u, Good ω (l + 1) (nextPoint b l (p, u))) → O ω l p = none)
    {p q : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hBelow : ∀ j < J, ∀ l, l + j = H + J → ∀ v : Child (b ^ l),
      μ.real {ω | ¬ Good ω l v} ≤ p ^ (2 ^ j : ℕ))
    (hAbove : ∀ k ≤ H, ∀ l, l + k = H → ∀ v : Child (b ^ l),
      μ.real {ω | ¬ Good ω l v} ≤ q ^ (2 ^ k : ℕ)) :
    μ.real {ω | ¬ Accepted (H + J) (Good ω) (O ω) x y} ≤
      2 * (b : ℝ) ^ 3 * (p / (1 - p)) +
      2 * (b : ℝ) ^ 3 * (q / (1 - q)) + q := by
  classical
  let B (l : ℕ) := badSibling Good x l ∪ badSibling Good y l
  let below (j : ℕ) := B (H + J - (j + 1))
  let above (k : ℕ) := B (H - (k + 1))
  let top : Set Ω := {ω | ¬ Good ω 0 (ancestor x 0)}
  let L := ⋃ j : Fin J, below j
  let U := ⋃ k : Fin H, above k
  have hUnion : {ω | ¬ Accepted (H + J) (Good ω) (O ω) x y} ⊆ (L ∪ U) ∪ top := by
    intro ω hω
    by_contra hOutside
    have hGood : Good ω 0 (ancestor x 0) := by
      by_contra hBad
      exact hOutside (Or.inr hBad)
    have hB (l : ℕ) (hl : l < H + J) : ω ∉ B l := by
      intro hBad
      apply hOutside
      apply Or.inl
      by_cases hAbove : l < H
      · right
        have hIndex : H - (H - (l + 1) + 1) = l := by omega
        exact Set.mem_iUnion.mpr ⟨⟨H - (l + 1), by omega⟩, by simpa [above, hIndex] using hBad⟩
      · left
        have hIndex : H + J - (H + J - (l + 1) + 1) = l := by omega
        exact Set.mem_iUnion.mpr ⟨⟨H + J - (l + 1), by omega⟩,
          by simpa [below, hIndex] using hBad⟩
    have hSafe (z : ℕ → Child b) (l : ℕ) (h : ω ∉ badSibling Good z l) :
        Safe (O ω l (ancestor z l)) (z l) := by
      have hAll (u : Child b) : Good ω (l + 1) (nextPoint b l (ancestor z l, u)) := by
        by_contra hBad
        exact h (Set.mem_iUnion.mpr ⟨u, hBad⟩)
      rw [hEmpty _ _ _ hAll]
      trivial
    exact hω ⟨hGood, fun l hl ↦ hSafe x l (fun h ↦ hB l hl (Or.inl h)),
      fun l hl ↦ hSafe y l (fun h ↦ hB l hl (Or.inr h))⟩
  have hBMeasure (l : ℕ) (a : ℝ)
      (h : ∀ v : Child (b ^ (l + 1)), μ.real {ω | ¬ Good ω (l + 1) v} ≤ a) :
      μ.real (B l) ≤ 2 * (b : ℝ) ^ 3 * a := by
    refine (measureReal_union_le _ _).trans ?_
    calc
      _ ≤ (b : ℝ) ^ 3 * a + (b : ℝ) ^ 3 * a :=
        add_le_add (measure_badSibling_le μ Good x l a h) (measure_badSibling_le μ Good y l a h)
      _ = _ := by ring
  have hL : μ.real L ≤ 2 * (b : ℝ) ^ 3 * (p / (1 - p)) := by
    apply routeChain_rejection_le μ J below hp hp₁ (by positivity)
    intro j hj
    exact hBMeasure _ _ (hBelow j hj _ (by omega))
  have hU : μ.real U ≤ 2 * (b : ℝ) ^ 3 * (q / (1 - q)) := by
    apply routeChain_rejection_le μ H above hq hq₁ (by positivity)
    intro k hk
    exact hBMeasure _ _ (hAbove k hk.le _ (by omega))
  have hTop : μ.real top ≤ q := by
    refine (hAbove H le_rfl 0 (by simp) _).trans ?_
    have hExp : 1 ≤ 2 ^ H := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hExp
    rw [hk, pow_add, pow_one]
    exact mul_le_of_le_one_right hq (pow_le_one₀ hq hq₁.le)
  calc
    _ ≤ μ.real ((L ∪ U) ∪ top) := measureReal_mono hUnion
    _ ≤ μ.real (L ∪ U) + μ.real top := measureReal_union_le _ _
    _ ≤ (μ.real L + μ.real U) + μ.real top := add_le_add (measureReal_union_le L U) le_rfl
    _ ≤ _ := add_le_add (add_le_add hL hU) hTop

end BoseEinstein.GoodSiteRouting
