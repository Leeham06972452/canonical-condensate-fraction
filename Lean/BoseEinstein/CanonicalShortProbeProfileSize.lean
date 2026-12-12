import BoseEinstein.CanonicalShortProbeCycleCoordinates

/-! The particle number removed by a short-cycle profile. -/

namespace BoseEinstein

open Classical

noncomputable section

/-- The total number of particles in a cycle-length multiplicity profile. -/
def canonicalShortCycleProfileSize {Q M : ℕ} (q : Fin Q → Fin (M + 1)) : ℕ :=
  ∑ j, (j.val + 1) * (q j).val

/-- A selected collection removes exactly the particle number given by
its profile, with no multiplicity from roots within a cycle. -/
theorem canonicalShortCycleUnion_card_eq_profileSize {N Q : ℕ} (σ : Equiv.Perm (Fin N))
    {S : Finset (Finset (Fin N))} (hS : S ⊆ canonicalShortCycleSets σ Q) :
    (S.biUnion id).card = canonicalShortCycleProfileSize (canonicalShortCycleMultiplicity Q S) := by
  have hCard (s : Finset (Fin N)) (hs : s ∈ S) : 0 < s.card ∧ s.card ≤ Q := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS hs)
    exact ⟨Finset.card_pos.mpr ⟨i, mem_canonicalCycleLabels.mpr Equiv.Perm.SameCycle.rfl⟩,
      by simpa only [canonicalCycleLabels, ← rootedCycleLength_eq_card_sameCycle] using (Finset.mem_filter.mp hi).2⟩
  have hDis : (S : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro s hs t ht hst
    exact canonicalShortCycleSets_pairwiseDisjoint σ Q (hS hs) (hS ht) hst
  rw [Finset.card_biUnion hDis]
  unfold canonicalShortCycleProfileSize
  have hTerm (j : Fin Q) : (j.val + 1) * (canonicalShortCycleMultiplicity Q S j).val =
      ∑ s ∈ S, if s.card = j.val + 1 then s.card else 0 := by
    rw [← Finset.sum_filter]
    unfold canonicalShortCycleMultiplicity
    calc
      _ = ∑ _s ∈ S.filter (fun s ↦ s.card = j.val + 1), (j.val + 1) := by
        simp [Nat.mul_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        exact (Finset.mem_filter.mp hs).2.symm
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have h := hCard s hs
  let j : Fin Q := ⟨s.card - 1, by omega⟩
  have hj : s.card = j.val + 1 := by dsimp only [j]; omega
  have hSum : (∑ i : Fin Q, if s.card = i.val + 1 then s.card else 0) = s.card := by
    rw [Finset.sum_eq_single j]
    · simp only [hj, ite_true]
    · intro i _ hij
      have hne : s.card ≠ i.val + 1 := by
        intro he
        exact hij (Fin.ext (by omega))
      simp only [ite_eq_right hne]
    · simp
  exact hSum.symm

end
end BoseEinstein
