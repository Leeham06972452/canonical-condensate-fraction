import BoseEinstein.OpenArmCanonicalSubperiodDeletionProjection
import BoseEinstein.OpenArmSplitSubperiodRecordedSelection

/-! # The closed cutoff selection follows the original recorded anchors -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext CanonicalSubperiodPair

open private selection_eq_of_relabel_fixed from BoseEinstein.OpenArmSplitSubperiodRecordedSelection

noncomputable section

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ τ' σ' : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "V" => RemainingArm F
local notation "Arm" => CanonicalSubperiodLift b
local notation "accepted" => canonicalSubperiodAcceptedArmKernel b v hr
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "cut" => fun a c ↦ canonicalSubperiodCutoffEndpointModel b v hr a c F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "pair" => canonicalSubperiodRemainingPair b F

variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)

local notation "renameArm" => subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
local notation "renameEdge" => relinkEdge τ σ τ' σ' F hFrozen

set_option maxHeartbeats 1400000 in
/-- The normalized physical closed arm, including its zero-mass fallback,
is unchanged when its original tag and endpoint are read at its new name. -/
theorem canonicalSubperiodAcceptedArmKernel_relink (e : Obs) (x : Pos) (j : V) :
    accepted τ σ Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill j (e, x) =
      accepted τ' σ' Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill (renameArm j) (e, x) := by
  let root := j.val.1
  let hRoot : root ∉ F := j.property
  let k := renameArm j
  let Bath := UnfrozenBathPositions b root F
  let bath := splitSubperiodSplitFrozenMarks b root F hRoot
  let z := bath.symm (e, fun _ ↦ x)
  let split := splitCanonicalSubperiodRootBath b root F hRoot
  let c := splitCanonicalSubperiodFrozenMarks b F (subperiodDiagonalClosedRecord b root x z.1, z.2)
  have hBath : bath z = (e, fun _ ↦ x) := bath.apply_symm_apply _
  have hc : c = (e, fun _ ↦ x) := by
    apply split.injective
    change split c = split (e, fun _ ↦ x)
    rw [show split c = (bath z, x) from splitCanonicalSubperiodRootBath_diagonal b root F hRoot x z, hBath]
    rfl
  have hPos (i : {i : Fin b.particles // i ∉ F ∧ i ≠ root}) : z.1.1.2 ⟨i.val, i.property.2⟩ = x :=
    congrArg (fun p : Obs × Bath ↦ p.2 i) hBath
  have hRead : subperiodSplitObservedEndpoints b root F x x z =
      (fun _ : SubperiodSplitEndpointIndex root F ↦ x) := by
    funext a
    cases a with
    | inl i => exact hPos i
    | inr d => fin_cases d <;> rfl
  have hObs := subperiodSplitEndpointObservation_observed b root F x x z
  rw [hRead] at hObs
  have hSplit := subperiodSplitRecordedArmKernel_relink b root v hr τ σ τ' σ' F hRoot hFrozen
    radius regularity clearance anchorCap visitorCap baseline fill z j x
  simp only [subperiodSplitRecordedArmKernel, Kernel.comap_apply, hObs] at hSplit
  have hA := subperiodSplitAcceptedArmKernel_diagonal_eq b root v hr τ σ Finset.univ F radius regularity
    clearance anchorCap visitorCap baseline fill z x hRoot j
  have hB := subperiodSplitAcceptedArmKernel_diagonal_eq b root v hr τ' σ' Finset.univ F radius regularity
    clearance anchorCap visitorCap baseline fill z x hRoot k
  change _ = accepted τ σ Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill j
    (c.1, c.2 (pair j)) at hA
  change _ = accepted τ' σ' Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill k
    (c.1, c.2 (pair k)) at hB
  rw [hc] at hA hB
  exact hA.symm.trans (hSplit.trans hB)

set_option maxHeartbeats 1200000 in
/-- The physical closed cutoff coefficient agrees under arbitrary
relinking of the unfrozen names as soon as the selected pins match.
The two half assignments may be relinked independently. -/
theorem canonicalSubperiodCutoffSelectionWeight_relink (e : Obs) (u u' : U)
    (q : ℝ) (s : V → Bool)
    (hPin : ∀ j, s j = true → u (pair j) = u' (pair (renameArm j))) :
    ((cut τ' σ') e).selectionWeight q (s ∘ (renameArm).symm) u' =
      ((cut τ σ) e).selectionWeight q s u := by
  let m := (cut τ σ) e
  let m' := (cut τ' σ') e
  let z := (canonicalSubperiodArmRecord b F (e, 0)).1
  have hCut : m'.edges = m.edges.map (renameEdge).toEmbedding :=
    (cutoffEdges_map_relink τ σ τ' σ' F hFrozen D D z z (fun _ ↦ rfl) rfl rfl).symm
  have hMarginal (j : V) (hj : s j = true) : (m.sample u).map (fun a : V → Arm ↦ a j) =
      (m'.sample u').map (fun a : V → Arm ↦ a (renameArm j)) := by
    change ((openArmProductKernel (A := fun _ : V ↦ Arm) _) u).map (fun a ↦ a j) =
      ((openArmProductKernel (A := fun _ : V ↦ Arm) _) u').map (fun a ↦ a (renameArm j))
    rw [openArmProductKernel_map_eval, openArmProductKernel_map_eval]
    simp only [Kernel.comap_apply]
    rw [← hPin j hj]
    exact canonicalSubperiodAcceptedArmKernel_relink b v hr τ σ τ' σ' F radius regularity
      clearance anchorCap visitorCap baseline fill hFrozen e _ j
  have h := CanonicalSubperiodPair.selectionWeight_relink τ σ τ' σ' F hFrozen v r (m.sample u) (m'.sample u')
    m.edges q s (m.independent u) (m'.independent u') hMarginal
  change m'.selectionWeight q (s ∘ (renameArm).symm) u' = m.selectionWeight q s u
  unfold OpenArmEndpointModel.selectionWeight
  rw [hCut]
  exact h

set_option maxHeartbeats 1000000 in
/-- Once the assignments on the frozen and selected marks are recorded,
the closed cutoff coefficient needs only the selected mark positions. -/
theorem canonicalSubperiodCutoffSelectionWeight_eq_of_recorded (R : Finset (Fin b.particles))
    (hFR : F ⊆ R) (e : Obs) (u u' : U) (q : ℝ) (s : V → Bool)
    (hRecorded : ∀ d i, i ∈ R →
      (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)
    (hIn : ∀ j, s j = true → j.val.1 ∈ R)
    (hPin : ∀ j, s j = true → u (pair j) = u' (pair j)) :
    ((cut τ' σ') e).selectionWeight q s u' = ((cut τ σ) e).selectionWeight q s u := by
  have hF (d : Fin 2) (i : Fin b.particles) (hi : i ∈ F) := hRecorded d i (hFR hi)
  let ρ := subperiodRelinkRemainingArm τ σ τ' σ' F hF
  have hFixed (j : V) (hj : s j = true) : ρ j = j := by
    apply Subtype.ext
    apply Prod.ext
    · change subperiodCanonicalAssignment τ' σ' j.val.2 ((subperiodCanonicalAssignment τ σ j.val.2).symm
        j.val.1) = j.val.1
      rw [hRecorded j.val.2 j.val.1 (hIn j hj), Equiv.apply_symm_apply]
    · rfl
  have hu (j : V) (hj : s j = true) : u (pair j) = u' (pair (ρ j)) := by
    rw [hFixed j hj]
    exact hPin j hj
  have h := canonicalSubperiodCutoffSelectionWeight_relink b v hr τ σ τ' σ' F radius regularity
    clearance anchorCap visitorCap baseline fill hF e u u' q s hu
  change ((cut τ' σ') e).selectionWeight q (s ∘ ρ.symm) u' = _ at h
  rw [selection_eq_of_relabel_fixed ρ s hFixed] at h
  exact h

/-- The free-pair names of the closed model are exactly the unrecorded
names of the actual tagged remainder. -/
theorem mem_canonicalSubperiodCutoffFreePairs_iff (e : Obs) (s : V → Bool)
    (i : {i : Fin b.particles // i ∉ F}) :
    i ∈ ((cut τ σ) e).freePairs s ↔ i.val ∉ subperiodSplitRecordedMarkSet b F s := by
  change i ∈ Finset.univ.filter (fun i ↦ ∀ j, pair j = i → s j = false) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, subperiodSplitRecordedMarkSet,
    Finset.mem_union, i.property, false_or, Finset.mem_image]
  constructor
  · rintro h ⟨j, hj, hji⟩
    have he : pair j = i := Subtype.ext hji
    rw [h j he] at hj
    cases hj
  · intro h j hji
    apply Bool.eq_false_iff.mpr
    intro hj
    exact h ⟨j, hj, congrArg Subtype.val hji⟩

/-- The actual recorded anchor representatives compute the same closed
cutoff coefficient throughout the full free-assignment fibre. -/
theorem canonicalSubperiodCutoffSelectionWeight_eq_recordedRepresentative
    (s : V → Bool) (q : ℝ) (e : Obs) (u u' : U)
    (k k' : CanonicalRecordedAnchors (subperiodSplitRecordedMarkSet b F s))
    (α β : Equiv.Perm {i : Fin b.particles // i ∉ subperiodSplitRecordedMarkSet b F s})
    (hPin : ∀ j, s j = true → u (pair j) = u' (pair j)) :
    let R := subperiodSplitRecordedMarkSet b F s
    let a := canonicalAssignmentRecordedFreeEquiv R (k, α)
    let c := canonicalAssignmentRecordedFreeEquiv R (k', β)
    let a₀ := canonicalRecordedAnchorRepresentative R k
    let c₀ := canonicalRecordedAnchorRepresentative R k'
    ((cut a c) e).selectionWeight q s u = ((cut a₀ c₀) e).selectionWeight q s u' := by
  intro R a c a₀ c₀
  have hRecorded (d : Fin 2) (i : Fin b.particles) (hi : i ∈ R) :
      (subperiodCanonicalAssignment a c d).symm i =
        (subperiodCanonicalAssignment a₀ c₀ d).symm i := by
    fin_cases d
    · exact (relinkCanonicalAssignment R a₀ α).property i hi
    · exact (relinkCanonicalAssignment R c₀ β).property i hi
  exact (canonicalSubperiodCutoffSelectionWeight_eq_of_recorded b v hr a c a₀ c₀ F radius
    regularity clearance anchorCap visitorCap baseline fill R (subset_subperiodSplitRecordedMarkSet b F s)
    e u u' q s hRecorded (mem_subperiodSplitRecordedMarkSet_of_selected b F s) hPin).symm

end
end BoseEinstein
