import BoseEinstein.ScatteringTrialJastrow

/-!
# Deleting all lists that contain marked particles

The product on a subset of particles agrees with the deletion factor in
the original configuration. This connects the Poisson marked-list
estimate to the pointwise pair and triple bounds.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

variable {ι κ E : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  [NormedAddCommGroup E]

/-- Restricting a configuration to the image of an embedding removes
exactly the factors incident to the labels outside that image. -/
theorem scatteringTrialFactor_comp_embedding_eq_deletedFactor {f : E → ℝ}
    (heven : ∀ x, f (-x) = f x) (X : ι → E) (e : κ ↪ ι) :
    scatteringTrialFactor f (X ∘ e) =
      scatteringTrialDeletedFactor f X (Finset.univ.image e)ᶜ := by
  classical
  let pMap (p : κ × κ) : ι × ι := if e p.1 < e p.2 then (e p.1, e p.2) else (e p.2, e p.1)
  have hImage : (scatteringTrialPairs ι).filter
      (fun p ↦ p.1 ∉ (Finset.univ.image e)ᶜ ∧ p.2 ∉ (Finset.univ.image e)ᶜ) =
      (scatteringTrialPairs ι).filter (fun p ↦ p.1 ∈ Set.range e ∧ p.2 ∈ Set.range e) := by
    ext p
    simp [Set.mem_range]
  unfold scatteringTrialFactor scatteringTrialDeletedFactor
  simp only [Finset.notMem_empty, and_self]
  rw [hImage]
  refine Finset.prod_bij (fun p _ ↦ pMap p) ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := by simpa [scatteringTrialPairs] using hp
    have hne := e.injective.ne hlt.ne
    by_cases h : e p.1 < e p.2
    · simp [pMap, scatteringTrialPairs, h]
    · have h' : e p.2 < e p.1 := lt_of_le_of_ne (le_of_not_gt h) hne.symm
      simp [pMap, scatteringTrialPairs, h, h']
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    have hp' : a < b := by simpa [scatteringTrialPairs] using hp
    have hq' : c < d := by simpa [scatteringTrialPairs] using hq
    by_cases hab : e a < e b <;> by_cases hcd : e c < e d
    all_goals simp [pMap, hab, hcd, e.injective.eq_iff] at h
    · exact Prod.ext h.1 h.2
    · rcases h with ⟨rfl, rfl⟩
      exact (lt_asymm hp' hq').elim
    · rcases h with ⟨rfl, rfl⟩
      exact (lt_asymm hp' hq').elim
    · exact Prod.ext h.2 h.1
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ : a < b ∧ a ∈ Set.range e ∧ b ∈ Set.range e := by
      simpa [scatteringTrialPairs] using hp
    by_cases h : c < d
    · exact ⟨(c, d), by simp [scatteringTrialPairs, h], by simp [pMap, hab]⟩
    · have h' : d < c := lt_of_le_of_ne (le_of_not_gt h) (fun heq ↦ hab.ne (congrArg e heq.symm))
      exact ⟨(d, c), by simp [scatteringTrialPairs, h'], by simp [pMap, hab.not_gt]⟩
  · intro p _
    by_cases h : e p.1 < e p.2
    · simp [pMap, h]
    · simpa [pMap, h, neg_sub] using (heven (X (e p.1) - X (e p.2))).symm

/-- If the selected lists contain all marked particles, the scattering
product after deleting the marks is bounded by the product on the
complement of the selected lists. -/
theorem scatteringTrialDeletedFactor_le_of_drop_markedLists {L : Type*}
    {f : E → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    (X : ι → E) (listLabel : ι → L) (selected : Set L) (marked : Finset ι) (e : κ ↪ ι)
    (hRange : Set.range e = {i | listLabel i ∉ selected})
    (hMarked : ∀ i ∈ marked, listLabel i ∈ selected) :
    scatteringTrialDeletedFactor f X marked ≤ scatteringTrialFactor f (X ∘ e) := by
  rw [scatteringTrialFactor_comp_embedding_eq_deletedFactor heven]
  apply scatteringTrialDeletedFactor_mono hf X
  intro i hi
  apply Finset.mem_compl.mpr
  intro he
  have hKeep : i ∈ Set.range e := by simpa [Set.mem_range] using he
  rw [hRange] at hKeep
  exact hKeep (hMarked i hi)

end
end BoseEinstein
