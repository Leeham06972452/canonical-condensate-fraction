import BoseEinstein.DeletionTransportGibbsPartitionBounds

/-! # Positivity of conditional Gibbs partitions -/

namespace BoseEinstein

open MeasureTheory

noncomputable section

/-- Adding the edges to the product of normalized site laws preserves
positive section mass when the fixed site factors are positive and all
edges between fixed sites are satisfied. -/
theorem deletionPositionGibbsSectionPartition_pos
    {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset I) (u : I → X)
    (E : Finset (I × I)) (f : I → X → ℝ) (bad : X → X → Prop) [DecidableRel bad]
    (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hf : ∀ a, Integrable (f a) μ) (hNorm : ∀ a, (∫ x, f a x ∂μ) = 1)
    (hf₀ : ∀ a x, 0 ≤ f a x) {M v ε : ℝ} {d : ℕ}
    (hM₀ : 0 ≤ M) (hM : ∀ a, ∀ᵐ x ∂μ, f a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a ∈ S, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε)
    (hε₁ : ε < 1)
    (hExterior : ∀ e ∈ E, e.1 ∉ S → e.2 ∉ S → ¬ bad (u e.1) (u e.2))
    (hOutside : ∀ a ∉ S, 0 < f a (u a)) :
    0 < deletionSectionPartition (fun _ : I ↦ μ) S
      (deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1)) u := by
  let H : X → X → ℝ := fun x y ↦ if bad x y then 0 else 1
  have hEmpty : deletionPositionGibbsWeight ∅ f H = fun u ↦ ∏ a, f a (u a) := by
    funext w
    simp [deletionPositionGibbsWeight]
  have hProd : 0 < deletionSectionPartition (fun _ : I ↦ μ) S
      (deletionPositionGibbsWeight ∅ f H) u := by
    rw [hEmpty, deletionSectionPartition_prod]
    simp only [hNorm, Finset.prod_const_one, mul_one]
    exact Finset.prod_pos fun a ha ↦ hOutside a (Finset.mem_sdiff.mp ha).2
  have hLoss := deletionPositionGibbsSectionPartition_ge_of_edgeRemoval μ S u E ∅
    (Finset.empty_subset E) f bad hNoLoop hBad hSym hf hNorm hf₀ hM₀ hM hv hVol hD
    hSmall hε hε₁.le (fun e he ↦ hExterior e (Finset.mem_sdiff.mp he).1)
  exact (mul_pos (pow_pos (sub_pos.mpr hε₁) _) hProd).trans_le hLoss

variable {J X : Type*} {V : J → Type*} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (V j)] [DecidableEq (Σ j, V j)] [MeasurableSpace X]

/-- Positivity passes to a conditional partition in block coordinates. -/
theorem deletionGibbsSectionPartition_pos
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset J) (u : (j : J) → V j → X)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hf : ∀ j a, Integrable (f j a) μ) (hNorm : ∀ j a, (∫ x, f j a x ∂μ) = 1)
    (hf₀ : ∀ j a x, 0 ≤ f j a x) {M v ε : ℝ} {d : ℕ}
    (hM₀ : 0 ≤ M) (hM : ∀ j a, ∀ᵐ x ∂μ, f j a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a : Σ j, V j, a.1 ∈ S → (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε)
    (hε₁ : ε < 1)
    (hExterior : ∀ e ∈ E, e.1.1 ∉ S → e.2.1 ∉ S → ¬ bad (u e.1.1 e.1.2) (u e.2.1 e.2.2))
    (hOutside : ∀ j ∉ S, ∀ a, 0 < f j a (u j a)) :
    0 < deletionSectionPartition (fun j ↦ Measure.pi (fun _ : V j ↦ μ)) S
      (deletionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1)) u := by
  rw [deletionGibbsSectionPartition_eq_position]
  apply deletionPositionGibbsSectionPartition_pos μ (deletionPositionsInBlocks S) (fun a ↦ u a.1 a.2)
    E (fun a ↦ f a.1 a.2) bad hNoLoop hBad hSym (fun a ↦ hf a.1 a.2) (fun a ↦ hNorm a.1 a.2)
    (fun a ↦ hf₀ a.1 a.2) hM₀ (fun a ↦ hM a.1 a.2) hv hVol
    (fun a ha ↦ hD a ((mem_deletionPositionsInBlocks S a).1 ha)) hSmall hε hε₁
  · exact fun e he h₁ h₂ ↦ hExterior e he
      (fun h ↦ h₁ ((mem_deletionPositionsInBlocks S e.1).2 h))
      (fun h ↦ h₂ ((mem_deletionPositionsInBlocks S e.2).2 h))
  · exact fun a ha ↦ hOutside a.1 (fun h ↦ ha ((mem_deletionPositionsInBlocks S a).2 h)) a.2

/-- At a configuration in the original support, a tilt that leaves the
fixed sites unchanged has a positive section partition in either graph. -/
theorem deletionGibbsTiltSectionPartitions_pos
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset J) (u : (j : J) → V j → X)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g : (j : J) → V j → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hg : ∀ j a, Integrable (g j a) μ) (hNorm : ∀ j a, (∫ x, g j a x ∂μ) = 1)
    (hf₀ : ∀ j a x, 0 ≤ f j a x) (hg₀ : ∀ j a x, 0 ≤ g j a x) {M v ε : ℝ} {d : ℕ}
    (hM₀ : 0 ≤ M) (hM : ∀ j a, ∀ᵐ x ∂μ, g j a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a : Σ j, V j, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε)
    (hε₁ : ε < 1) (hOutside : ∀ j ∉ S, ∀ a, g j a = f j a)
    (hu : deletionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1) u ≠ 0) :
    let μB := fun j ↦ Measure.pi (fun _ : V j ↦ μ)
    let H : X → X → ℝ := fun x y ↦ if bad x y then 0 else 1
    0 < deletionSectionPartition μB S (deletionGibbsWeight E g H) u ∧
      0 < deletionSectionPartition μB S (deletionSeparatedGibbsWeight E g H) u := by
  intro μB H
  have hUnary : (∏ a : Σ j, V j, f a.1 a.2 (u a.1 a.2)) ≠ 0 := left_ne_zero_of_mul hu
  have hFixed (j : J) (hj : j ∉ S) (a : V j) : 0 < g j a (u j a) := by
    rw [hOutside j hj a]
    exact lt_of_le_of_ne (hf₀ j a _) ((Finset.prod_ne_zero_iff.mp hUnary) ⟨j, a⟩
      (Finset.mem_univ _)).symm
  have hPositive (T : Finset ((Σ j, V j) × (Σ j, V j))) (hTE : T ⊆ E) :
      0 < deletionSectionPartition μB S (deletionGibbsWeight T g H) u := by
    apply deletionGibbsSectionPartition_pos μ S u T g bad
      (fun e he ↦ hNoLoop e (hTE he)) hBad hSym hg hNorm hg₀ hM₀ hM hv hVol ?_
      hSmall hε hε₁ ?_ hFixed
    · exact fun a _ ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hTE)).trans (hD a)
    · intro e he _ _ hAt
      apply hu
      unfold deletionGibbsWeight
      have hZero : (if bad (u e.1.1 e.1.2) (u e.2.1 e.2.2) then (0 : ℝ) else 1) = 0 :=
        ite_eq_left hAt
      rw [Finset.prod_eq_zero (hTE he) hZero, mul_zero]
  have hSep : deletionSeparatedEdges E ⊆ E := by
    unfold deletionSeparatedEdges
    exact @Finset.filter_subset _ _ (fun _ ↦ Classical.propDecidable _) E
  exact ⟨hPositive E (Finset.Subset.refl _),
    hPositive (deletionSeparatedEdges E) hSep⟩

end
end BoseEinstein
