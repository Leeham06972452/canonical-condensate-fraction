import BoseEinstein.CanonicalSubperiodTerminalCommonUnary

/-! # Measurable outer slices of the physical terminal label sum -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles))
  (s : RemainingArm F → Bool) (τ σ : Equiv.Perm (Fin b.particles))

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "G" => Obs × (I → Pos)
local notation "E[" R "]" => Obs × ({j : I // j ∉ R} → Pos)
local notation "Ω" => SubperiodRemainder b
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "outside[" R "]" => (Prod.fst ∘ (splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R))
local notation "fullOutside" => fun width (e : Obs) ↦ canonicalSubperiodRouteRetained b τ σ F width e
  (Finset.univ.filter fun k : I ↦ Subtype.val k ∉ D)

/-- The compact retained set can be recorded before choosing a root or
drawing any of its positions. -/
def canonicalSubperiodCommonRetainedSlice (width : ℝ) (R : Finset I) : Set E[R] :=
  {e | fullOutside width e.1 = R}

private theorem measurableSet_canonicalSubperiodCommonRetainedSlice (width : ℝ) (R : Finset I) :
    MeasurableSet (canonicalSubperiodCommonRetainedSlice b F s τ σ width R) := by
  have hEq : canonicalSubperiodCommonRetainedSlice b F s τ σ width R =
      ⋂ j : I, {e | j ∈ fullOutside width e.1 ↔ j ∈ R} := by
    ext e
    exact ⟨fun h ↦ Set.mem_iInter.mpr fun j ↦ by change j ∈ fullOutside width e.1 ↔ j ∈ R; rw [h],
      fun h ↦ Finset.ext fun j ↦ Set.mem_iInter.mp h j⟩
  rw [hEq]
  refine MeasurableSet.iInter fun j ↦ ?_
  have hJ : MeasurableSet {e : E[R] | j ∈ fullOutside width e.1} := by
    change MeasurableSet (Prod.fst ⁻¹' {e : Obs | j ∈ fullOutside width e})
    exact measurable_fst (measurableSet_mem_canonicalSubperiodRouteRetained b τ σ F width _ j)
  by_cases hj : j ∈ R
  · simpa only [hj, iff_true] using hJ
  · simp only [hj, iff_false]
    exact hJ.compl

/-- Read the common exterior from a deleted bath. The inserted placeholder
is at a retained label and never enters the exterior. -/
def subperiodCommonLabelOutside (R : Finset I) (i : R) :
    (Obs × UnfrozenBathPositions b i.val.val F) → E[R] :=
  fun z ↦ outside[R] ((splitCanonicalSubperiodRootBath b i.val.val F i.val.property).symm (z, 0))

private theorem measurable_subperiodCommonLabelOutside (R : Finset I) (i : R) :
    Measurable (subperiodCommonLabelOutside b F R i) :=
  (measurable_fst.comp (splitOpenArmRecordedPositions R).measurable).comp
    ((splitCanonicalSubperiodRootBath b i.val.val F i.val.property).symm.measurable.comp
      (measurable_id.prodMk measurable_const))

private theorem subperiodCommonLabelOutside_delete (R : Finset I) (i : R) (p : G) :
    subperiodCommonLabelOutside b F R i (splitCanonicalSubperiodRootBath b i.val.val F i.val.property p).1 =
      outside[R] p := by
  let S := splitCanonicalSubperiodRootBath b i.val.val F i.val.property
  let p' := S.symm ((S p).1, (0 : Pos))
  have h : (S p').1 = (S p).1 := congrArg (fun y ↦ y.1) (S.apply_symm_apply ((S p).1, (0 : Pos)))
  have hObs := congrArg (fun y ↦ y.1) h
  refine Prod.ext hObs ?_
  funext j
  have hj : j.val.val ≠ i.val.val :=
    fun he ↦ j.property ((Subtype.ext he).symm ▸ i.property)
  exact congrArg (fun y ↦ y.2 ⟨j.val.val, j.val.property, hj⟩) h

/-- A physical bath slice records the cells of the exposed marks and all
additional measured environment constraints for the nominated label. -/
def subperiodCommonLabelBathSlice (cells : I → Set Pos) (R : Finset I) (i : R)
    (B : Set E[R]) (width : ℝ) : Set (Obs × UnfrozenBathPositions b i.val.val F) :=
  subperiodCommonLabelOutside b F R i ⁻¹'
    ({e | ∀ j : {j : I // j ∉ R}, e.2 j ∈ cells j.val} ∩
      (B ∩ canonicalSubperiodCommonRetainedSlice b F s τ σ width R))

private theorem measurableSet_subperiodCommonLabelBathSlice
    (cells : I → Set Pos) (hCell : ∀ j, MeasurableSet (cells j)) (R : Finset I) (i : R)
    (B : Set E[R]) (hB : MeasurableSet B) (width : ℝ) :
    MeasurableSet (subperiodCommonLabelBathSlice b F s τ σ cells R i B width) := by
  refine measurable_subperiodCommonLabelOutside b F R i (MeasurableSet.inter ?_
    (hB.inter (measurableSet_canonicalSubperiodCommonRetainedSlice b F s τ σ width R)))
  have hEq : {e : E[R] | ∀ j : {j : I // j ∉ R}, e.2 j ∈ cells j.val} =
      ⋂ j : {j : I // j ∉ R}, {e : E[R] | e.2 j ∈ cells j.val} := by ext; simp
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦ ((measurable_pi_apply j).comp measurable_snd) (hCell j.val)

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

set_option maxHeartbeats 1900000 in
/-- On a fixed physical retained set and exposed-mark cell record, the
canonical sum of terminal assignment deletion laws is exactly a Markov
endpoint sampler under one pre-deletion environment law. -/
theorem canonicalSubperiodCommonCellLaw_terminalLabelSum
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q width : ℝ)
    (cells : I → Set Pos) (hCell : ∀ j, MeasurableSet (cells j)) (R : Finset I)
    (hRetCell : ∀ i : R, cells i.val = univ)
    (hFree : R ⊆ Finset.univ.filter (fun i ↦ ∀ j : RemainingArm F,
      canonicalSubperiodRemainingPair b F j = i → s j = false))
    (B : R → Set E[R]) (hB : ∀ i, MeasurableSet (B i))
    (Q : Set Pos) {denom : ℝ} (hDenom : 0 < denom) (fallback : Ω) :
    let P := canonicalSubperiodCommonCellLaw b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s cells
    let ν := P.map outside[R]
    let B' := fun i ↦ B i ∩ canonicalSubperiodCommonRetainedSlice b F s τ σ width R
    let w := canonicalSubperiodCommonLabelWeight b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill cells R B' denom Q
    let free (i : R) := subperiodCommonLabel_not_recorded b F s i.val
      (Finset.mem_filter.mp (hFree i.property)).2
    let t (i : R) := subperiodCommonLabelTag b F s τ σ i.val (free i)
    let a (i : R) := subperiodCommonLabelAssignment b F s τ σ i.val (free i)
    ∃ K : Kernel E[R] Ω, IsMarkovKernel K ∧
      K ∘ₘ ν.withDensity (fun e ↦ ENNReal.ofReal (deletionLabelWeight w e)) =
        ∑ i : R, (canonicalSubperiodTerminalAssignmentUnaryDeletion v l hr radius regularity clearance
          anchorCap visitorCap baseline fill (t i) (a i) q width Q
          (subperiodCommonLabelBathSlice b F s τ σ cells R i (B i) width)
          (ENNReal.ofReal denom)⁻¹).map (Sigma.mk (t i)) := by
  intro P ν B' w free t a
  have hB' (i : R) : MeasurableSet (B' i) := (hB i).inter
    (measurableSet_canonicalSubperiodCommonRetainedSlice b F s τ σ width R)
  obtain ⟨K, hK, hLaw⟩ := canonicalSubperiodCommonCellLaw_taggedEndpointSampler b F s τ σ v l hr radius
    regularity clearance anchorCap visitorCap baseline fill hl hSide q cells hCell R hFree B' hB' hDenom.le
    Q fallback
  refine ⟨K, hK, hLaw.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  let A := subperiodCommonLabelBathSlice b F s τ σ cells R i (B i) width
  have hA : MeasurableSet A :=
    measurableSet_subperiodCommonLabelBathSlice b F s τ σ cells hCell R i (B i) (hB i) width
  let bath (p : G) := (splitCanonicalSubperiodRootBath b i.val.val F i.val.property p).1
  have hRead (p : G) : bath p ∈ A ↔
      (∀ j, p.2 j ∈ cells j) ∧ outside[R] p ∈ B' i := by
    change subperiodCommonLabelOutside b F R i (bath p) ∈
      {e | ∀ j : {j : I // j ∉ R}, e.2 j ∈ cells j.val} ∩ B' i ↔ _
    rw [subperiodCommonLabelOutside_delete]
    refine and_congr_left fun _ ↦ ?_
    change (∀ j : {j : I // j ∉ R}, p.2 j.val ∈ cells j.val) ↔ _
    refine ⟨fun h j ↦ ?_, fun h j ↦ h j.val⟩
    by_cases hj : j ∈ R
    · rw [hRetCell ⟨j, hj⟩]
      exact mem_univ _
    · exact h ⟨j, hj⟩
  have hClass (p : G) (hp : bath p ∈ A) : fullOutside width p.1 = R := ((hRead p).mp hp).2.2
  apply canonicalSubperiodCommonLabel_eq_terminalAssignmentUnaryDeletion b F s τ σ v hr radius regularity
    clearance anchorCap visitorCap baseline fill l q width cells hCell R i (free i) (hRetCell i)
    B' Q hDenom A hA hRead
  intro p hp j
  rw [subperiodCommonLabel_otherRetained_iff b F s τ σ i.val (free i) p width j]
  have he := hClass p hp
  exact ⟨fun ⟨hj, hm⟩ ↦ ⟨hj, he ▸ hm⟩, fun ⟨hj, hm⟩ ↦ ⟨hj, he.symm ▸ hm⟩⟩

end
end BoseEinstein
