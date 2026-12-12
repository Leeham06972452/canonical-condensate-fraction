import BoseEinstein.OpenArmConditionalMarginals
import BoseEinstein.OpenArmConditionalPositive

/-! # Relabeling the selected-arm expansion -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {V V' E E' : Type*} [DecidableEq V] [DecidableEq V']
variable (A : V ≃ V') (B : E ≃ E')
variable (ends : E → Finset V) (ends' : E' → Finset V')
variable (hEnds : ∀ e, ends' (B e) = (ends e).map A.toEmbedding)

include hEnds in
/-- Relabeling all edges relabels precisely their incident arms. -/
theorem openArmSupport_map_edges (H : Finset E) :
    openArmSupport ends' (H.map B.toEmbedding) = (openArmSupport ends H).map A.toEmbedding := by
  ext j'
  obtain ⟨j, rfl⟩ := A.surjective j'
  rw [Finset.mem_map_equiv, A.symm_apply_apply]
  simp only [openArmSupport, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hj⟩
    rw [show ends' (B.toEmbedding e) = (ends e).map A.toEmbedding from hEnds e,
      Finset.mem_map_equiv, A.symm_apply_apply] at hj
    exact ⟨e, he, hj⟩
  · rintro ⟨e, he, hj⟩
    refine ⟨B e, ⟨e, he, rfl⟩, ?_⟩
    rw [hEnds, Finset.mem_map_equiv, A.symm_apply_apply]
    exact hj

include hEnds in
theorem openArmSupport_map_selected_iff (H : Finset E) (s : V → Bool) :
    (∀ j ∈ openArmSupport ends' (H.map B.toEmbedding), (s ∘ A.symm) j = true) ↔
      ∀ j ∈ openArmSupport ends H, s j = true := by
  rw [openArmSupport_map_edges A B ends ends' hEnds]
  constructor
  · intro h j hj
    simpa only [Function.comp_apply, A.symm_apply_apply] using h (A j) (Finset.mem_map_of_mem _ hj)
  · intro h j hj
    exact h (A.symm j) (Finset.mem_map_equiv.mp hj)

omit [DecidableEq V] [DecidableEq V'] in
theorem cuttingLabelProbability_relabel [Fintype V] [Fintype V'] (q : ℝ) (s : V → Bool) :
    cuttingLabelProbability (fun _ ↦ q) (s ∘ A.symm) = cuttingLabelProbability (fun _ ↦ q) s := by
  unfold cuttingLabelProbability
  exact A.symm.prod_comp (fun j ↦ if s j then q else 1 - q)

omit [DecidableEq V] [DecidableEq V'] in
theorem selectedArmLabels_map [Fintype V] [Fintype V'] (s : V → Bool) :
    selectedArmLabels (s ∘ A.symm) = (selectedArmLabels s).map A.toEmbedding := by
  ext j
  rw [Finset.mem_map_equiv]
  simp [selectedArmLabels, Function.comp_apply]

private theorem expansionPowerset_map [DecidableEq E] [DecidableEq E'] (edges : Finset E) :
    (edges.map B.toEmbedding).powerset = edges.powerset.map (Finset.mapEmbedding B.toEmbedding).toEmbedding := by
  ext G
  simp only [Finset.mem_powerset, Finset.mem_map]
  change G ⊆ edges.map B.toEmbedding ↔ ∃ H : Finset E, H ⊆ edges ∧ H.map B.toEmbedding = G
  constructor
  · intro h
    refine ⟨G.map B.symm.toEmbedding, ?_, ?_⟩
    · intro e he
      have hGe : B e ∈ G := Finset.mem_map_equiv.mp (by simpa only [Equiv.symm_symm] using he)
      simpa only [Finset.mem_map_equiv, B.symm_apply_apply] using h hGe
    · apply Finset.ext
      intro e
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, B.apply_symm_apply]
  · rintro ⟨H, hH, rfl⟩ e he
    exact Finset.mem_map_equiv.mpr (hH (Finset.mem_map_equiv.mp he))

include hEnds in
/-- Every alternating term only uses the same selected incident support.
Thus the entire coefficient is invariant under the edge and arm
equivalences as soon as the corresponding supported moments agree. -/
theorem armInteractionExpansion_relabel [Fintype V] [Fintype V'] [DecidableEq E] [DecidableEq E']
    (edges : Finset E) (q : ℝ) (s : V → Bool) (moment : Finset E → ℝ) (moment' : Finset E' → ℝ)
    (hMoment : ∀ H ⊆ edges, (∀ j ∈ openArmSupport ends H, s j = true) →
      moment' (H.map B.toEmbedding) = moment H) :
    armInteractionExpansion (edges.map B.toEmbedding) (openArmSupport ends') q moment' (s ∘ A.symm) =
      armInteractionExpansion edges (openArmSupport ends) q moment s := by
  unfold armInteractionExpansion
  rw [expansionPowerset_map B edges, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro H hH
  change (if ∀ j ∈ openArmSupport ends' (H.map B.toEmbedding), (s ∘ A.symm) j = true then
    (-1 : ℝ) ^ (H.map B.toEmbedding).card * (q ^ (openArmSupport ends' (H.map B.toEmbedding)).card)⁻¹ *
      moment' (H.map B.toEmbedding) else 0) = _
  have hSel' := openArmSupport_map_selected_iff A B ends ends' hEnds H s
  by_cases hSel : ∀ j ∈ openArmSupport ends H, s j = true
  · rw [ite_eq_left (hSel'.mpr hSel), ite_eq_left hSel,
      openArmSupport_map_edges A B ends ends' hEnds H, Finset.card_map, Finset.card_map,
      hMoment H (Finset.mem_powerset.mp hH) hSel]
  · rw [ite_eq_right (fun h ↦ hSel (hSel'.mp h)), ite_eq_right hSel]

end
end BoseEinstein
