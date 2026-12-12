import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Coloring route encounters by their random draws

A finite family whose members depend on bounded sets of independent draws
has a uniform bound on the number of colors needed to separate overlapping
supports. The product law factors the expectations within any such color.
-/

namespace BoseEinstein

open Finset
open scoped BigOperators

/-- If each member uses at most `k` draws and each draw is used by at most `m`
members, each class of this coloring uses pairwise disjoint draw supports. -/
theorem routeEncounter_exists_coloring {ι D : Type*} [DecidableEq D]
    (R : Finset ι) (S : ι → Finset D) {k m : ℕ}
    (hSmall : ∀ i ∈ R, (S i).card ≤ k)
    (hUse : ∀ d, (R.filter fun i ↦ d ∈ S i).card ≤ m) :
    ∃ c : ι → Fin (k * (m - 1) + 1),
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → c i = c j → Disjoint (S i) (S j) := by
  classical
  suffices ∀ T ⊆ R, ∃ c : ι → Fin (k * (m - 1) + 1),
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c i = c j → Disjoint (S i) (S j) from this R Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨fun _ ↦ 0, by simp⟩
  | @insert i T hi ih =>
    intro hR
    have hiR := hR (mem_insert_self i T)
    have hTR : T ⊆ R := (subset_insert i T).trans hR
    obtain ⟨c, hc⟩ := ih hTR
    let N := T.filter fun j ↦ ¬ Disjoint (S i) (S j)
    let U (d : D) := (R.filter fun j ↦ d ∈ S j).erase i
    have hNU : N ⊆ (S i).biUnion U := by
      intro j hj
      obtain ⟨hjT, hjD⟩ := mem_filter.mp hj
      rw [not_disjoint_iff] at hjD
      obtain ⟨d, hd, hd'⟩ := hjD
      exact mem_biUnion.mpr ⟨d, hd, mem_erase.mpr
        ⟨fun h ↦ hi (h ▸ hjT), mem_filter.mpr ⟨hTR hjT, hd'⟩⟩⟩
    have hU (d : D) (hd : d ∈ S i) : (U d).card ≤ m - 1 := by
      dsimp only [U]
      rw [card_erase_of_mem (mem_filter.mpr ⟨hiR, hd⟩)]
      exact Nat.sub_le_sub_right (hUse d) 1
    have hN : N.card ≤ k * (m - 1) := calc
      _ ≤ ((S i).biUnion U).card := card_le_card hNU
      _ ≤ ∑ d ∈ S i, (U d).card := card_biUnion_le
      _ ≤ ∑ _d ∈ S i, (m - 1) := sum_le_sum hU
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (hSmall i hiR)
    have hLt : (N.image c).card < (univ : Finset (Fin (k * (m - 1) + 1))).card := by
      simpa using Nat.lt_succ_of_le ((card_image_le : (N.image c).card ≤ N.card).trans hN)
    obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card hLt
    have hSafe (j : ι) (hj : j ∈ T) (h : t = c j) : Disjoint (S i) (S j) := by
      by_contra hD
      exact ht (mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hD⟩, h.symm⟩)
    refine ⟨Function.update c i t, fun a ha b hb hab h ↦ ?_⟩
    rcases mem_insert.mp ha with rfl | haT
    · rcases mem_insert.mp hb with rfl | hbT
      · exact (hab rfl).elim
      · apply hSafe b hbT
        simpa [Function.update_of_ne hab.symm] using h
    · have hai : a ≠ i := fun h ↦ hi (h ▸ haT)
      rcases mem_insert.mp hb with rfl | hbT
      · have hEq : t = c a := by simpa [Function.update_of_ne hai] using h.symm
        exact (hSafe a haT hEq).symm
      · have hbi : b ≠ i := fun h ↦ hi (h ▸ hbT)
        exact hc a haT b hbT hab (by simpa [Function.update_of_ne hai, Function.update_of_ne hbi] using h)

section Product

variable {D : Type*} {Draw : D → Type*}

/-- The joint mass of independent finite draws. -/
noncomputable def routeDrawMass [Fintype D] (p : (d : D) → Draw d → ℝ) (ω : (d : D) → Draw d) : ℝ :=
  ∏ d, p d (ω d)

theorem routeDrawMass_nonneg [Fintype D] (p : (d : D) → Draw d → ℝ)
    (hp : ∀ d x, 0 ≤ p d x) (ω : (d : D) → Draw d) : 0 ≤ routeDrawMass p ω :=
  prod_nonneg fun d _ ↦ hp d (ω d)

private def swapRouteDraws [DecidableEq D] (S : Finset D) :
    (((d : D) → Draw d) × ((d : D) → Draw d)) ≃ (((d : D) → Draw d) × ((d : D) → Draw d)) := by
  let Ω := (d : D) → Draw d
  let swap (u : Ω × Ω) : Ω × Ω :=
    (fun d ↦ if d ∈ S then u.2 d else u.1 d,
      fun d ↦ if d ∈ S then u.1 d else u.2 d)
  have hSwap : Function.Involutive swap := by
    intro u
    apply Prod.ext <;> funext d <;> by_cases h : d ∈ S <;> simp [swap, h]
  exact ⟨swap, swap, hSwap, hSwap⟩

variable [DecidableEq D] [Fintype D] [∀ d, Fintype (Draw d)]

theorem routeDrawMass_sum (p : (d : D) → Draw d → ℝ) (hp : ∀ d, ∑ x, p d x = 1) :
    ∑ ω, routeDrawMass p ω = 1 := by
  have hUniv : (Fintype.piFinset fun d : D ↦ (univ : Finset (Draw d))) = univ := by
    ext ω
    simp
  simpa only [hUniv, hp, prod_const_one, routeDrawMass] using
    (Finset.prod_univ_sum (fun d ↦ (univ : Finset (Draw d))) p).symm

private theorem routeDraw_factor_pair (S : Finset D)
    (p : (d : D) → Draw d → ℝ) (hp : ∀ d, ∑ x, p d x = 1)
    (f g : ((d : D) → Draw d) → ℝ)
    (hf : ∀ ω ω', (∀ d ∈ S, ω d = ω' d) → f ω = f ω')
    (hg : ∀ ω ω', (∀ d ∉ S, ω d = ω' d) → g ω = g ω') :
    (∑ ω, routeDrawMass p ω * (f ω * g ω)) =
      (∑ ω, routeDrawMass p ω * f ω) * (∑ ω, routeDrawMass p ω * g ω) := by
  classical
  let Ω := (d : D) → Draw d
  let Q (u : Ω × Ω) := routeDrawMass p u.1 * routeDrawMass p u.2 * (f u.1 * g u.1)
  let e : Ω × Ω ≃ Ω × Ω := swapRouteDraws S
  have hMass (u : Ω × Ω) : routeDrawMass p (e u).1 * routeDrawMass p (e u).2 =
      routeDrawMass p u.1 * routeDrawMass p u.2 := by
    simp only [routeDrawMass, ← prod_mul_distrib]
    refine prod_congr rfl fun d _ ↦ ?_
    change p d (if d ∈ S then u.2 d else u.1 d) * p d (if d ∈ S then u.1 d else u.2 d) = _
    by_cases hd : d ∈ S <;> simp [hd, mul_comm]
  have hOn (u : Ω × Ω) (d : D) (hd : d ∈ S) : (e u).1 d = u.2 d := by
    change (if d ∈ S then u.2 d else u.1 d) = u.2 d
    simp [hd]
  have hOff (u : Ω × Ω) (d : D) (hd : d ∉ S) : (e u).1 d = u.1 d := by
    change (if d ∈ S then u.2 d else u.1 d) = u.1 d
    simp [hd]
  calc
    _ = ∑ u : Ω × Ω, Q u := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun ω _ ↦ ?_
      dsimp only [Q]
      calc
        _ = (routeDrawMass p ω * (f ω * g ω)) * (∑ η, routeDrawMass p η) := by
          rw [routeDrawMass_sum p hp, mul_one]
        _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl (fun η _ ↦ mul_right_comm _ _ (routeDrawMass p η))
    _ = ∑ u : Ω × Ω, Q (e u) := (e.sum_comp Q).symm
    _ = ∑ u : Ω × Ω, (routeDrawMass p u.1 * g u.1) * (routeDrawMass p u.2 * f u.2) := by
      refine sum_congr rfl fun u _ ↦ ?_
      dsimp only [Q]
      rw [hMass, hf (e u).1 u.2 (hOn u), hg (e u).1 u.1 (hOff u)]
      ac_rfl
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, ← sum_mul]; exact mul_comm _ _

/-- The expected product of finitely many functions of pairwise disjoint
draw supports equals the product of their expectations. -/
theorem routeDraw_factor {ι : Type*} (R : Finset ι) (S : ι → Finset D)
    (p : (d : D) → Draw d → ℝ) (hp : ∀ d, ∑ x, p d x = 1)
    (f : ι → ((d : D) → Draw d) → ℝ)
    (hDep : ∀ i ω ω', (∀ d ∈ S i, ω d = ω' d) → f i ω = f i ω')
    (hDis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (S i) (S j)) :
    (∑ ω, routeDrawMass p ω * ∏ i ∈ R, f i ω) =
      ∏ i ∈ R, ∑ ω, routeDrawMass p ω * f i ω := by
  classical
  induction R using Finset.induction_on with
  | empty => simpa using routeDrawMass_sum p hp
  | @insert i R hi ih =>
    simp only [prod_insert hi]
    have hOff (ω ω' : (d : D) → Draw d) (h : ∀ d ∉ S i, ω d = ω' d) :
        (∏ j ∈ R, f j ω) = ∏ j ∈ R, f j ω' := by
      refine prod_congr rfl (fun j hj ↦ hDep j ω ω' fun d hd ↦ h d fun hd' ↦ ?_)
      exact disjoint_left.mp (hDis i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun he ↦ hi (he ▸ hj))) hd' hd
    rw [routeDraw_factor_pair (S i) p hp (f i) _ (hDep i) hOff,
      ih (fun a ha b hb ↦ hDis a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))]

end Product

end BoseEinstein
