import BoseEinstein.DeletionTransportGibbsSectionLoss
import BoseEinstein.DeletionTransportGibbsFlatSections

/-! # Conditional Gibbs partitions after removing a finite set of edges -/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- A degree cap for the original graph controls every intermediate graph
in the conditional partition estimate. -/
theorem deletionPositionGibbsSectionPartition_ge_of_edgeRemoval
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset I) (u : I → X)
    (E R : Finset (I × I)) (hR : R ⊆ E) (f : I → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hf : ∀ a, Integrable (f a) μ) (hNorm : ∀ a, (∫ x, f a x ∂μ) = 1)
    (hf₀ : ∀ a x, 0 ≤ f a x) {M v ε : ℝ} {d : ℕ}
    (hM₀ : 0 ≤ M) (hM : ∀ a, ∀ᵐ x ∂μ, f a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a ∈ S, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε)
    (hε₁ : ε ≤ 1)
    (hExterior : ∀ e ∈ E \ R, e.1 ∉ S → e.2 ∉ S → ¬ bad (u e.1) (u e.2)) :
    let Z := fun T ↦ deletionSectionPartition (fun _ : I ↦ μ) S
      (deletionPositionGibbsWeight T f (fun x y ↦ if bad x y then 0 else 1)) u
    (1 - ε) ^ (E \ R).card * Z R ≤ Z E := by
  intro Z
  have hUnion : R ∪ (E \ R) = E := Finset.union_sdiff_of_subset hR
  have hStep (T : Finset (I × I)) (hT : T ⊆ E \ R) (e : I × I) (he : e ∈ T) :
      (1 - ε) * Z (R ∪ T.erase e) ≤ Z (R ∪ T) := by
    have heR : e ∉ R := (Finset.mem_sdiff.mp (hT he)).2
    have he' : e ∉ R ∪ T.erase e := by simpa [Finset.mem_union, Finset.mem_erase] using heR
    have hTE : R ∪ T ⊆ E := Finset.union_subset hR (hT.trans Finset.sdiff_subset)
    have hEq : insert e (R ∪ T.erase e) = R ∪ T := by
      rw [← Finset.union_insert, Finset.insert_erase he]
    have hSub : R ∪ T.erase e ⊆ E :=
      (Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans hTE
    have hDeg (a : I) (ha : a ∈ S) : (deletionIncidentEdges (R ∪ T.erase e) a).card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans (hD a ha)
    have hL := deletionPositionGibbsSectionPartition_insert_ge μ S u (R ∪ T.erase e) f bad he'
      (fun t ht ↦ hNoLoop t (hTE (hEq ▸ ht))) hBad hSym hf hNorm hf₀
      hM₀ hM hv hVol hDeg hSmall hε (hExterior e (hT he))
    rw [hEq] at hL
    exact hL
  have h := deletionPartition_ge_of_local_edge_losses Z R (E \ R) hε₁ hStep
  rwa [hUnion] at h

/-- Taking every position as selected recovers the joint partition integral. -/
theorem deletionSectionPartition_univ (μ : Measure X) [SigmaFinite μ] (u : I → X)
    (F : (I → X) → ℝ) :
    deletionSectionPartition (fun _ : I ↦ μ) Finset.univ F u =
      ∫ v, F v ∂Measure.pi (fun _ : I ↦ μ) := by
  let e : ↥(Finset.univ : Finset I) ≃ I :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let lift := MeasurableEquiv.piCongrLeft (fun _ : I ↦ X) e
  have h : MeasurePreserving lift (Measure.pi fun _ : ↥(Finset.univ : Finset I) ↦ μ)
      (Measure.pi fun _ : I ↦ μ) := measurePreserving_piCongrLeft (fun _ : I ↦ μ) e
  unfold deletionSectionPartition
  rw [← h.integral_comp' F]
  apply integral_congr_ae
  filter_upwards with v
  congr 1
  funext i
  exact deletionSectionUpdate_selected Finset.univ u v ⟨i, Finset.mem_univ i⟩

variable {J : Type*} {V : J → Type*} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (V j)] [DecidableEq (Σ j, V j)]

omit [Fintype J] [DecidableEq J] [DecidableEq (Σ j, V j)] [∀ j, Fintype (V j)] in
private theorem deletionSeparatedEdges_subset (E : Finset ((Σ j, V j) × (Σ j, V j))) :
    deletionSeparatedEdges E ⊆ E := by
  classical
  unfold deletionSeparatedEdges
  exact Finset.filter_subset _ _

omit [DecidableEq J] [DecidableEq (Σ j, V j)] [MeasurableSpace X] in
/-- Original Gibbs support certifies that every enforced edge is allowed. -/
theorem deletionGibbsWeight_not_bad_of_ne_zero
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (u : (j : J) → V j → X)
    (hu : deletionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1) u ≠ 0)
    (e : (Σ j, V j) × (Σ j, V j)) (he : e ∈ E) :
    ¬ bad (u e.1.1 e.1.2) (u e.2.1 e.2.2) := by
  intro h
  apply hu
  unfold deletionGibbsWeight
  have hZero : (∏ a ∈ E, if bad (u a.1.1 a.1.2) (u a.2.1 a.2.2) then (0 : ℝ) else 1) = 0 :=
    Finset.prod_eq_zero he (ite_eq_left h)
  exact mul_eq_zero_of_right _ hZero

/-- Removing cross-block edges controls each conditional partition for
the Gibbs overlap. The weights in these partitions may be tilted. The
support of the original law supplies the fixed-position conditions. -/
theorem deletionGibbsSectionPartition_ge_of_crossBlockRemoval
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset J) (u : (j : J) → V j → X)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hf : ∀ j a, Integrable (f j a) μ) (hNorm : ∀ j a, (∫ x, f j a x ∂μ) = 1)
    (hf₀ : ∀ j a x, 0 ≤ f j a x) {M v ε : ℝ} {d : ℕ}
    (hM₀ : 0 ≤ M) (hM : ∀ j a, ∀ᵐ x ∂μ, f j a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a : Σ j, V j, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε) (hε₁ : ε ≤ 1)
    (hExterior : ∀ e ∈ E, e.1.1 ∉ S → e.2.1 ∉ S → ¬ bad (u e.1.1 e.1.2) (u e.2.1 e.2.2)) :
    let H : X → X → ℝ := fun x y ↦ if bad x y then 0 else 1
    let μB := fun j ↦ Measure.pi (fun _ : V j ↦ μ)
    (1 - ε) ^ (deletionCrossBlockEdges E).card *
        deletionSectionPartition μB S (deletionSeparatedGibbsWeight E f H) u ≤
      deletionSectionPartition μB S (deletionGibbsWeight E f H) u := by
  intro H μB
  have hSep : deletionSeparatedGibbsWeight E f H =
      deletionGibbsWeight (deletionSeparatedEdges E) f H := rfl
  have hR : deletionSeparatedEdges E ⊆ E := deletionSeparatedEdges_subset E
  rw [hSep, deletionGibbsSectionPartition_eq_position, deletionGibbsSectionPartition_eq_position,
    deletionCrossBlockEdges_eq_sdiff]
  apply deletionPositionGibbsSectionPartition_ge_of_edgeRemoval μ (deletionPositionsInBlocks S)
    (fun a ↦ u a.1 a.2) E (deletionSeparatedEdges E) hR
    (fun a ↦ f a.1 a.2) bad hNoLoop hBad hSym (fun a ↦ hf a.1 a.2) (fun a ↦ hNorm a.1 a.2)
    (fun a ↦ hf₀ a.1 a.2) hM₀ (fun a ↦ hM a.1 a.2) hv hVol (fun a _ ↦ hD a) hSmall hε hε₁
  intro e he h₁ h₂
  exact hExterior e (Finset.mem_sdiff.mp he).1
    (fun h ↦ h₁ ((mem_deletionPositionsInBlocks S e.1).2 h))
    (fun h ↦ h₂ ((mem_deletionPositionsInBlocks S e.2).2 h))

omit [DecidableEq J] in
/-- The joint partition obeys the same cross-block estimate as the two
partitions conditional on the unselected positions. -/
theorem deletionGibbsPartition_ge_of_crossBlockRemoval
    (μ : Measure X) [IsFiniteMeasure μ] (u : (j : J) → V j → X)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hf : ∀ j a, Integrable (f j a) μ) (hNorm : ∀ j a, (∫ x, f j a x ∂μ) = 1)
    (hf₀ : ∀ j a x, 0 ≤ f j a x) {M v ε : ℝ} {d : ℕ}
    (hM₀ : 0 ≤ M) (hM : ∀ j a, ∀ᵐ x ∂μ, f j a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a : Σ j, V j, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε) (hε₁ : ε ≤ 1) :
    let H : X → X → ℝ := fun x y ↦ if bad x y then 0 else 1
    let μB := fun j ↦ Measure.pi (fun _ : V j ↦ μ)
    (1 - ε) ^ (deletionCrossBlockEdges E).card *
        (∫ u, deletionSeparatedGibbsWeight E f H u ∂Measure.pi μB) ≤
      ∫ u, deletionGibbsWeight E f H u ∂Measure.pi μB := by
  intro H μB
  have hSep : deletionSeparatedGibbsWeight E f H =
      deletionGibbsWeight (deletionSeparatedEdges E) f H := rfl
  have hR : deletionSeparatedEdges E ⊆ E := deletionSeparatedEdges_subset E
  rw [hSep, integral_deletionGibbsWeight_eq_position, integral_deletionGibbsWeight_eq_position,
    deletionCrossBlockEdges_eq_sdiff]
  have h := deletionPositionGibbsSectionPartition_ge_of_edgeRemoval μ Finset.univ
    (fun a ↦ u a.1 a.2) E (deletionSeparatedEdges E) hR
    (fun a ↦ f a.1 a.2) bad hNoLoop hBad hSym (fun a ↦ hf a.1 a.2) (fun a ↦ hNorm a.1 a.2)
    (fun a ↦ hf₀ a.1 a.2) hM₀ (fun a ↦ hM a.1 a.2) hv hVol (fun a _ ↦ hD a) hSmall hε hε₁
    (fun _ _ h _ ↦ (h (Finset.mem_univ _)).elim)
  simpa only [deletionSectionPartition_univ] using h

end
end BoseEinstein
