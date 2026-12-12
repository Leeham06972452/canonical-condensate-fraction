import BoseEinstein.CanonicalShortProbeFreeProfileActivity

/-! Split off one full cycle from a free closing permutation. -/

namespace BoseEinstein

open Classical Set
open private image_loopSelectedLabelsSplit_inr not_selected_iff_exists_inl from BoseEinstein.LongPathLowerBoundCycleSelection

noncomputable section

private theorem fullCycleUnion_eq_univ {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (canonicalShortCycleSets σ N).biUnion id = Finset.univ := by
  rw [canonicalShortCycleSets_biUnion]
  exact Finset.filter_true_of_mem (fun i _ ↦ rootedCycleLength_le σ i)

private theorem fullCycleUnion_erase_eq {N : ℕ} (σ : Equiv.Perm (Fin N))
    {s : Finset (Fin N)} (hs : s ∈ canonicalShortCycleSets σ N) :
    ((canonicalShortCycleSets σ N).erase s).biUnion id = Finset.univ \ s := by
  ext i
  constructor
  · intro hi
    obtain ⟨u, hu, hui⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun his ↦
      Finset.disjoint_left.mp (canonicalShortCycleSets_pairwiseDisjoint σ N hu hs hne) hui his⟩
  · intro hi
    obtain ⟨u, hu, hui⟩ := Finset.mem_biUnion.mp ((fullCycleUnion_eq_univ σ).symm ▸ Finset.mem_univ i)
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr
      ⟨fun he ↦ (Finset.mem_sdiff.mp hi).2 (he ▸ hui), hu⟩, hui⟩

private theorem canonicalShortCycleSets_eq_full_of_cut_ge {N Q : ℕ} (h : N ≤ Q)
    (σ : Equiv.Perm (Fin N)) : canonicalShortCycleSets σ Q = canonicalShortCycleSets σ N := by
  unfold canonicalShortCycleSets
  have hAll (R : ℕ) (hR : N ≤ R) : Finset.univ.filter (fun i ↦ rootedCycleLength σ i ≤ R) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ ↦ (rootedCycleLength_le σ i).trans hR)
  rw [hAll Q h, hAll N le_rfl]

/-- The free cycle containing a specified label is removed in full. The
restricted permutation on the removed block has one cycle, and the other
restricted permutation has exactly the remaining cycles. -/
theorem exists_freeCycleSplit {N : ℕ} (σ : Equiv.Perm (Fin N))
    {s : Finset (Fin N)} (hs : s ∈ canonicalShortCycleSets σ N) :
    let d := s.card
    let m := N - d
    ∃ e : Fin m ⊕ Fin d ≃ Fin N, ∃ τ : Equiv.Perm (Fin m), ∃ κ : Equiv.Perm (Fin d),
      (∀ i, σ (e (.inl i)) = e (.inl (τ i))) ∧ (∀ i, σ (e (.inr i)) = e (.inr (κ i))) ∧
      (canonicalShortCycleSets τ m).image (Finset.map (bathLabelEmbedding e)) =
        (canonicalShortCycleSets σ N).erase s ∧
      Finset.univ.map (probeSelectedEmbedding e) = s ∧
      canonicalShortCycleSets κ d = {Finset.univ} := by
  intro d m
  let a : loopSelectedLabels N d := ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  let e := loopSelectedLabelsSplit a
  have hPres (i : Fin N) : σ i ∈ a.val ↔ i ∈ a.val := by
    have h := mem_canonicalShortCycleUnion_apply_iff σ N (Finset.singleton_subset_iff.mpr hs) i
    simpa using h
  let p := (loopInvariantPermutationEquiv a).symm ⟨σ, hPres⟩
  let κ := p.1
  let τ := p.2
  have hPerm : loopPermutationOfBlocks e τ κ = σ := by
    exact congrArg Subtype.val ((loopInvariantPermutationEquiv a).apply_symm_apply ⟨σ, hPres⟩)
  have hb (i : Fin m) : σ (e (.inl i)) = e (.inl (τ i)) := by rw [← hPerm, loopPermutationOfBlocks_apply_inl]
  have hc (i : Fin d) : σ (e (.inr i)) = e (.inr (κ i)) := by rw [← hPerm, loopPermutationOfBlocks_apply_inr]
  have hS : Finset.univ.map (probeSelectedEmbedding e) = s := by
    rw [Finset.map_eq_image]
    exact image_loopSelectedLabelsSplit_inr a
  have hU : (Finset.univ : Finset (Fin N)) \ s = Finset.univ.map (bathLabelEmbedding e) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map]
    have h := not_selected_iff_exists_inl a i
    change (i ∉ a.val ↔ _)
    rw [h]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  have hRest := canonicalShortCycleSets_image_eq_of_union σ τ (bathLabelEmbedding e) hb N
    (Finset.erase_subset s _) ((fullCycleUnion_erase_eq σ hs).trans hU)
  rw [canonicalShortCycleSets_eq_full_of_cut_ge (Nat.sub_le _ _) τ] at hRest
  have hCycle := canonicalShortCycleSets_image_eq_of_union σ κ (probeSelectedEmbedding e) hc N
    (Finset.singleton_subset_iff.mpr hs) (by simpa only [Finset.singleton_biUnion, id_eq] using hS.symm)
  rw [canonicalShortCycleSets_eq_full_of_cut_ge (Finset.card_le_univ s |>.trans_eq (Fintype.card_fin N)) κ] at hCycle
  have hOne : canonicalShortCycleSets κ d = {Finset.univ} := by
    have hImage := hCycle.trans (congrArg (fun u : Finset (Fin N) ↦ ({u} : Finset (Finset (Fin N)))) hS.symm)
    have hMapped : ({Finset.univ} : Finset (Finset (Fin d))).image (Finset.map (probeSelectedEmbedding e)) =
        {Finset.univ.map (probeSelectedEmbedding e)} := Finset.image_singleton _ _
    exact Finset.image_injective (Finset.map_injective (probeSelectedEmbedding e)) (hImage.trans hMapped.symm)
  exact ⟨e, τ, κ, hb, hc, hRest, hS, hOne⟩

end
end BoseEinstein
