import Mathlib

/-!
# Disjoint edges in a finite interaction graph

A maximal collection of disjoint edges covers all other vertices
through the two endpoint neighborhoods. The degree bound gives
the matching size used for the arm interaction moments.
-/

namespace BoseEinstein

noncomputable section

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

private theorem exists_armMatching (ends : E → Finset V) (edges : Finset E)
    (hEnds : ∀ e ∈ edges, (ends e).Nonempty) :
    ∃ M : Finset E, M ⊆ edges ∧ (M : Set E).Pairwise (fun e f ↦ Disjoint (ends e) (ends f)) ∧
      ∀ e ∈ edges, ∃ f ∈ M, ¬Disjoint (ends e) (ends f) := by
  classical
  induction edges using Finset.strongInductionOn
  rename_i E₀ ih
  rcases E₀.eq_empty_or_nonempty with h₀ | ⟨e, he⟩
  · subst E₀
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  let R := E₀.filter (fun f ↦ Disjoint (ends e) (ends f))
  have hR : R ⊂ E₀ := by
    refine Finset.ssubset_iff_exists_subset_erase.2 ⟨e, he, ?_⟩
    intro f hf
    have hF := Finset.mem_filter.mp hf
    refine Finset.mem_erase.mpr ⟨?_, hF.1⟩
    intro h
    subst f
    obtain ⟨i, hi⟩ := hEnds e he
    exact (Finset.disjoint_left.mp hF.2 hi) hi
  obtain ⟨M, hM, hPair, hCover⟩ := ih R hR (fun f hf ↦ hEnds f (hR.le hf))
  refine ⟨insert e M, Finset.insert_subset he (hM.trans hR.le), ?_, ?_⟩
  · intro f hf g hg hfg
    change f ∈ insert e M at hf
    change g ∈ insert e M at hg
    rcases Finset.mem_insert.mp hf with rfl | hfM
    · have hgM := (Finset.mem_insert.mp hg).resolve_left hfg.symm
      exact (Finset.mem_filter.mp (hM hgM)).2
    · rcases Finset.mem_insert.mp hg with rfl | hgM
      · exact ((Finset.mem_filter.mp (hM hfM)).2).symm
      · exact hPair hfM hgM hfg
  · intro f hf
    by_cases h : Disjoint (ends e) (ends f)
    · obtain ⟨g, hg, hfg⟩ := hCover f (Finset.mem_filter.mpr ⟨hf, h⟩)
      exact ⟨g, Finset.mem_insert_of_mem hg, hfg⟩
    · exact ⟨e, Finset.mem_insert_self _ _, fun heF ↦ h heF.symm⟩

private def armNeighborhood (ends : E → Finset V) (edges : Finset E) (v : V) : Finset V :=
  insert v ((edges.filter fun e ↦ v ∈ ends e).biUnion (fun e ↦ (ends e).erase v))

omit [DecidableEq E] in
private theorem card_armNeighborhood_le (ends : E → Finset V) (edges : Finset E)
    (hEnds : ∀ e ∈ edges, (ends e).card = 2) (Δ : ℕ)
    (hDegree : ∀ v, (edges.filter fun e ↦ v ∈ ends e).card ≤ Δ) (v : V) :
    (armNeighborhood ends edges v).card ≤ Δ + 1 := by
  let Eᵥ := edges.filter fun e ↦ v ∈ ends e
  have hC (e : E) (he : e ∈ Eᵥ) : ((ends e).erase v).card = 1 := by
    obtain ⟨heE, heV⟩ := Finset.mem_filter.mp he
    rw [Finset.card_erase_of_mem heV, hEnds e heE]
  have hV : (Eᵥ.biUnion (fun e ↦ (ends e).erase v)).card ≤ Δ := by
    calc
      _ ≤ ∑ e ∈ Eᵥ, ((ends e).erase v).card := Finset.card_biUnion_le
      _ = Eᵥ.card := by
        rw [Finset.sum_congr rfl (fun e he ↦ hC e he), Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      _ ≤ _ := hDegree v
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hV 1)

set_option maxHeartbeats 500000 in
/-- An edge family of maximum degree `Δ` has a matching covering the
endpoints through neighborhoods of at most `2 * (Δ + 1)` vertices per edge. -/
theorem exists_armMatching_card_bound (ends : E → Finset V) (edges : Finset E)
    (hEnds : ∀ e ∈ edges, (ends e).card = 2) (Δ : ℕ)
    (hDegree : ∀ v, (edges.filter fun e ↦ v ∈ ends e).card ≤ Δ) :
    ∃ M : Finset E, M ⊆ edges ∧ (M : Set E).Pairwise (fun e f ↦ Disjoint (ends e) (ends f)) ∧
      (edges.biUnion ends).card ≤ (2 * (Δ + 1)) * M.card := by
  have hNonempty (e : E) (he : e ∈ edges) : (ends e).Nonempty :=
    Finset.card_pos.mp (by rw [hEnds e he]; decide)
  obtain ⟨M, hM, hPair, hCover⟩ := exists_armMatching ends edges hNonempty
  refine ⟨M, hM, hPair, ?_⟩
  let N := M.biUnion ends
  have hSub : edges.biUnion ends ⊆ N.biUnion (armNeighborhood ends edges) := by
    intro v hv
    obtain ⟨e, he, heV⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨f, hf, hEF⟩ := hCover e he
    obtain ⟨u, huE, huF⟩ := Finset.not_disjoint_iff.mp hEF
    have hNu : u ∈ N := Finset.mem_biUnion.mpr ⟨f, hf, huF⟩
    refine Finset.mem_biUnion.mpr ⟨u, hNu, ?_⟩
    unfold armNeighborhood
    by_cases hEq : v = u
    · exact Finset.mem_insert.mpr (Or.inl hEq)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_filter.mpr ⟨he, huE⟩, Finset.mem_erase.mpr ⟨hEq, heV⟩⟩))
  have hN : N.card ≤ M.card * 2 := by
    calc
      _ ≤ ∑ f ∈ M, (ends f).card := Finset.card_biUnion_le
      _ = _ := by
        rw [Finset.sum_congr rfl (fun f hf ↦ hEnds f (hM hf)), Finset.sum_const, nsmul_eq_mul]
        rfl
  calc
    _ ≤ (N.biUnion (armNeighborhood ends edges)).card := Finset.card_le_card hSub
    _ ≤ ∑ u ∈ N, (armNeighborhood ends edges u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ N, (Δ + 1) := Finset.sum_le_sum (fun u _ ↦ card_armNeighborhood_le ends edges hEnds Δ hDegree u)
    _ = N.card * (Δ + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ (M.card * 2) * (Δ + 1) := Nat.mul_le_mul_right _ hN
    _ = _ := by ac_rfl

end
end BoseEinstein
