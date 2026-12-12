import BoseEinstein.CanonicalShortProbeCycleDeletion

/-! The chosen short cycles are recovered from their union and the restricted permutation. -/

namespace BoseEinstein

open Classical
open private canonicalCycleLabels_eq_of_sameCycle from BoseEinstein.CanonicalShortProbeCycleExpansion

noncomputable section

private theorem canonicalCycleLabels_map_of_intertwining {N n : ℕ}
    (σ : Equiv.Perm (Fin N)) (κ : Equiv.Perm (Fin n)) (e : Fin n ↪ Fin N)
    (he : ∀ i, σ (e i) = e (κ i)) (i : Fin n) :
    (canonicalCycleLabels κ i).map e = canonicalCycleLabels σ (e i) := by
  have hPow (j : ℕ) : (σ ^ j) (e i) = e ((κ ^ j) i) := by
    induction j with
    | zero => simp
    | succ j hj => rw [pow_succ', Equiv.Perm.mul_apply, hj, he, pow_succ', Equiv.Perm.mul_apply]
  ext j
  simp only [Finset.mem_map, mem_canonicalCycleLabels]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := hx.exists_nat_pow_eq
    exact ⟨r, by simp only [zpow_natCast, hPow r, hr]⟩
  · intro h
    obtain ⟨r, hr⟩ := h.exists_nat_pow_eq
    exact ⟨(κ ^ r) i, ⟨r, by simp only [zpow_natCast]⟩, (hPow r).symm.trans hr⟩

/-- The union of any selected cycle family is invariant under the closing
permutation, even if it consists of only fixed-point cycles. -/
theorem mem_canonicalShortCycleUnion_apply_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ℕ)
    {S : Finset (Finset (Fin N))} (hS : S ⊆ canonicalShortCycleSets σ Q) (i : Fin N) :
    σ i ∈ S.biUnion id ↔ i ∈ S.biUnion id := by
  have hCycle (s : Finset (Fin N)) (hs : s ∈ S) : σ i ∈ s ↔ i ∈ s := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hS hs)
    simp only [mem_canonicalCycleLabels, Equiv.Perm.sameCycle_apply_right]
  simp only [Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, (hCycle s hs).mp h⟩,
    fun ⟨s, hs, h⟩ ↦ ⟨s, hs, (hCycle s hs).mpr h⟩⟩

/-- One obtains exactly the chosen cycles from the restricted permutation
on their union. This identifies the collection by its label set. -/
theorem canonicalShortCycleSets_image_eq_of_union {N n : ℕ}
    (σ : Equiv.Perm (Fin N)) (κ : Equiv.Perm (Fin n)) (e : Fin n ↪ Fin N)
    (he : ∀ i, σ (e i) = e (κ i)) (Q : ℕ) {S : Finset (Finset (Fin N))}
    (hS : S ⊆ canonicalShortCycleSets σ Q) (hU : S.biUnion id = Finset.univ.map e) :
    (canonicalShortCycleSets κ Q).image (Finset.map e) = S := by
  have hLength (i : Fin n) : rootedCycleLength κ i = rootedCycleLength σ (e i) := by
    have h := congrArg Finset.card (canonicalCycleLabels_map_of_intertwining σ κ e he i)
    simpa only [rootedCycleLength_eq_card_sameCycle, canonicalCycleLabels, Finset.card_map] using h
  have hAbove (i : Fin n) : ∃ s ∈ S, s = canonicalCycleLabels σ (e i) := by
    have h : e i ∈ S.biUnion id := hU ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hS hs)
    exact ⟨_, hs, canonicalCycleLabels_eq_of_sameCycle (mem_canonicalCycleLabels.mp his)⟩
  ext s
  constructor
  · intro hs
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨u, hu, hEq⟩ := hAbove i
    rw [canonicalCycleLabels_map_of_intertwining σ κ e he i, ← hEq]
    exact hu
  · intro hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hS hs)
    have hjU : j ∈ Finset.univ.map e := hU ▸ Finset.mem_biUnion.mpr
      ⟨_, hs, mem_canonicalCycleLabels.mpr Equiv.Perm.SameCycle.rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hjU
    have hi : rootedCycleLength κ i ≤ Q := (hLength i).le.trans (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩,
      canonicalCycleLabels_map_of_intertwining σ κ e he i⟩

/-- The selected closing permutation preserves each cycle length and the
multiplicity at that length. -/
theorem canonicalShortCycleMultiplicity_image_map {N n : ℕ} (e : Fin n ↪ Fin N)
    (Q : ℕ) (S : Finset (Finset (Fin n))) (j : Fin Q) :
    (canonicalShortCycleMultiplicity Q (S.image (Finset.map e)) j).val =
      (canonicalShortCycleMultiplicity Q S j).val := by
  change ((S.image (Finset.map e)).filter (fun s ↦ s.card = j.val + 1)).card =
    (S.filter (fun s ↦ s.card = j.val + 1)).card
  have hMap : (S.image (Finset.map e)).filter (fun s ↦ s.card = j.val + 1) =
      (S.filter (fun s ↦ s.card = j.val + 1)).image (Finset.map e) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hCard⟩
      exact ⟨_, ⟨hs, by simpa only [Finset.card_map] using hCard⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hCard⟩, rfl⟩
      exact ⟨⟨_, hs, rfl⟩, by simpa only [Finset.card_map] using hCard⟩
  rw [hMap, Finset.card_image_of_injective _ (Finset.map_injective _)]

end
end BoseEinstein
