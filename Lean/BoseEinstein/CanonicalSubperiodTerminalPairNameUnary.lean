import BoseEinstein.CanonicalSubperiodTerminalPairNameOrbit
import BoseEinstein.DeletionTransportCanonicalRemainderReadout
import BoseEinstein.OpenArmCanonicalSubperiodArmRelink

/-! # Physical unary endpoint weights do not depend on free names -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles)) (s : RemainingArm F → Bool)
  (τ σ : Equiv.Perm (Fin b.particles))

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "Left" => CanonicalAvailableAnchors D τ
local notation "Right" => CanonicalAvailableAnchors D σ
local notation "Names" => (CanonicalFreeMarks D ≃ Left)
local notation "G" => Obs × (I → Pos)
local notation "Paired" => Obs × ((CanonicalSubperiodRecordedLiveMark b F s → Pos) × (Left → Pos))
local notation "Ω" => SubperiodRemainder b
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ
local notation "original" π n => (Equiv.symm Assignments (π, n))
local notation "root[" n "," j "]" => canonicalSubperiodPairNamedRoot b F s τ n j

/-- The original named tag obtained by nominating one physical pair. -/
def canonicalSubperiodPairNamedTag (π : Left ≃ Right) (n : Names) (j : Left) :
    SubperiodRemainderTag b :=
  let a := (Assignments).symm (π, n)
  subperiodCommonLabelTag b F s a.1.val a.2.val root[n, j] (n.symm j).property

/-- The full assignment extending the recorded keys of the nominated root. -/
def canonicalSubperiodPairNamedAssignment (π : Left ≃ Right) (n : Names) (j : Left) :
    SubperiodTerminalAssignment (canonicalSubperiodPairNamedTag b F s τ σ π n j) :=
  let a := (Assignments).symm (π, n)
  subperiodCommonLabelAssignment b F s a.1.val a.2.val root[n, j] (n.symm j).property

/-- The bath keeps the physical positions, relabeled by their assigned names. -/
def canonicalSubperiodPairNamedBath (π : Left ≃ Right) (n : Names) (j : Left) (p : Paired) :
    SubperiodRemainderFibre b (canonicalSubperiodPairNamedTag b F s τ σ π n j) :=
  (splitCanonicalSubperiodRootBath b (n.symm j).val F (root[n, j]).property
    (canonicalSubperiodPairInsertNames b F s τ ((Assignments).symm (π, n)).1 p)).1

theorem measurable_canonicalSubperiodPairNamedBath (π : Left ≃ Right) (n : Names) (j : Left) :
    Measurable (canonicalSubperiodPairNamedBath b F s τ σ π n j) :=
  (measurable_fst.comp (splitCanonicalSubperiodRootBath b (n.symm j).val F (root[n, j]).property).measurable).comp
    (measurable_canonicalSubperiodPairInsertNames b F s τ ((Assignments).symm (π, n)).1)

set_option maxHeartbeats 1300000 in
/-- On a fixed pairing, the permutation of free marks follows the same
incoming anchor and preserves both physical arms and every position. -/
private theorem exists_canonicalSubperiodPairNamedRelink (π : Left ≃ Right) (n n' : Names) (p : Paired) :
    let a := (Assignments).symm (π, n)
    let a' := (Assignments).symm (π, n')
    ∃ ρ : Equiv.Perm (Fin b.particles),
      (∀ k ∈ D, ρ k = k) ∧
      (∀ d k, (subperiodCanonicalAssignment a'.1.val a'.2.val d).symm (ρ k) =
        (subperiodCanonicalAssignment a.1.val a.2.val d).symm k) ∧
      (∀ j : Left, ρ (n.symm j).val = (n'.symm j).val) ∧
      ∀ i : I, ∀ h : ρ i.val ∉ F,
        (canonicalSubperiodPairInsertNames b F s τ a'.1 p).2 ⟨ρ i.val, h⟩ =
        (canonicalSubperiodPairInsertNames b F s τ a.1 p).2 i := by
  intro a a'
  have hE : (Assignments) a = (π, n) := (Assignments).apply_symm_apply _
  have hE' : (Assignments) a' = (π, n') := (Assignments).apply_symm_apply _
  have hN (k : CanonicalFreeMarks D) : (n k).val = a.1.val.symm k.val := by
    exact (congrArg (fun x : (Left ≃ Right) × Names ↦ (x.2 k).val) hE).symm.trans
      (canonicalFreeAssignmentPairNames_incoming D τ σ a.1 a.2 k)
  have hN' (k : CanonicalFreeMarks D) : (n' k).val = a'.1.val.symm k.val := by
    exact (congrArg (fun x : (Left ≃ Right) × Names ↦ (x.2 k).val) hE').symm.trans
      (canonicalFreeAssignmentPairNames_incoming D τ σ a'.1 a'.2 k)
  obtain ⟨ρ, hD, hArm⟩ := exists_canonicalFreeAssignment_relink_at_fixed_pairing b D τ σ a.1 a'.1 a.2 a'.2
    ((congrArg Prod.fst hE).trans (congrArg Prod.fst hE').symm)
  have hAnch d k : (subperiodCanonicalAssignment a'.1.val a'.2.val d).symm (ρ k) =
      (subperiodCanonicalAssignment a.1.val a.2.val d).symm k := by
    have he := congrArg Prod.fst (hArm (k, d))
    change (subperiodCanonicalAssignment a'.1.val a'.2.val d)
      ((subperiodCanonicalAssignment a.1.val a.2.val d).symm k) = ρ k at he
    rw [← he, Equiv.symm_apply_apply]
  have hName (k : CanonicalFreeMarks D) (hk : ρ k.val ∉ D) : n' ⟨ρ k.val, hk⟩ = n k := by
    apply Subtype.ext
    rw [hN', hN]
    exact hAnch 0 k.val
  have hRoot (j : Left) : ρ (n.symm j).val = (n'.symm j).val := by
    let k := n.symm j
    have hk : ρ k.val ∉ D := fun h ↦ k.property (ρ.injective (hD _ h) ▸ h)
    have hN₀ : n' ⟨ρ k.val, hk⟩ = j := (hName k hk).trans (n.apply_symm_apply j)
    exact congrArg Subtype.val (n'.eq_symm_apply.mpr hN₀)
  refine ⟨ρ, hD, hAnch, hRoot, fun i h ↦ ?_⟩
  by_cases hi : i.val ∈ D
  · have he := hD _ hi
    have hρi : ρ i.val ∈ D := he.symm ▸ hi
    simp only [canonicalSubperiodPairInsertNames, dite_eq_left hi, dite_eq_left hρi]
    exact congrArg p.2.1 (Subtype.ext (Subtype.ext he))
  · have hρi : ρ i.val ∉ D := fun he ↦ hi (ρ.injective (hD _ he) ▸ he)
    simp only [canonicalSubperiodPairInsertNames, dite_eq_right hi, dite_eq_right hρi]
    apply congrArg p.2.2
    have heN (k : CanonicalFreeMarks D) : canonicalFreeAssignmentAnchorNames D τ a.1 k = n k := by
      apply Subtype.ext
      exact (canonicalFreeAssignmentAnchorNames_val D τ a.1 k).trans (hN k).symm
    have heN' (k : CanonicalFreeMarks D) : canonicalFreeAssignmentAnchorNames D τ a'.1 k = n' k := by
      apply Subtype.ext
      exact (canonicalFreeAssignmentAnchorNames_val D τ a'.1 k).trans (hN' k).symm
    rw [heN, heN']
    exact hName ⟨i.val, hi⟩ hρi


local notation "tag[" π "," n "," j "]" => canonicalSubperiodPairNamedTag b F s τ σ π n j
local notation "named[" π "," n "," j "]" => canonicalSubperiodPairNamedAssignment b F s τ σ π n j
local notation "bath[" π "," n "," j "," p "]" => canonicalSubperiodPairNamedBath b F s τ σ π n j p

private theorem namedBath_anchorArray (π : Left ≃ Right) (n : Names) (j : Left) (p : Paired) :
    (subperiodTerminalSplitRecord tag[π, n, j] bath[π, n, j, p]).1.2 = p.1.1.1.2 := by
  let S := splitSubperiodSplitFrozenMarks b (n.symm j).val F (root[n, j]).property
  exact congrArg (fun y ↦ y.1.1.1.2) (S.apply_symm_apply bath[π, n, j, p])

private theorem namedBath_center (π : Left ≃ Right) (n : Names) (j : Left) (p : Paired)
    (k : {k : Fin b.particles // k ≠ (n.symm j).val}) :
    subperiodTerminalBathCenter tag[π, n, j] bath[π, n, j, p] k =
      if h : k.val ∈ F then p.1.1.2 ⟨k.val, h⟩ else
        (canonicalSubperiodPairInsertNames b F s τ ((Assignments).symm (π, n)).1 p).2 ⟨k.val, h⟩ := by
  let S := splitSubperiodSplitFrozenMarks b (n.symm j).val F (root[n, j]).property
  split
  · rename_i h
    exact congrArg (fun y ↦ y.1.1.2 ⟨k.val, h⟩) (S.apply_symm_apply bath[π, n, j, p])
  · rename_i h
    exact congrArg (fun y ↦ y.2 ⟨k.val, h, k.property⟩) (S.apply_symm_apply bath[π, n, j, p])

/-- The nominated root has the same physical anchors when its original
name is changed within the canonical pairing orbit. -/
theorem canonicalSubperiodPairNamedAnchor_eq (π : Left ≃ Right) (n n' : Names)
    (j : Left) (p : Paired) (d : Fin 2) :
    subperiodTerminalPairAnchor tag[π, n, j] bath[π, n, j, p] named[π, n, j] d =
      subperiodTerminalPairAnchor tag[π, n', j] bath[π, n', j, p] named[π, n', j] d := by
  obtain ⟨ρ, _, hAnch, hRoot, _⟩ :=
    exists_canonicalSubperiodPairNamedRelink b F s τ σ π n n' p
  let a := (Assignments).symm (π, n)
  let a' := (Assignments).symm (π, n')
  change (subperiodHalfAt (subperiodTerminalSplitRecord tag[π, n, j] bath[π, n, j, p]).1.2 d).1
      ((subperiodCanonicalAssignment a.1.val a.2.val d).symm (n.symm j).val) =
    (subperiodHalfAt (subperiodTerminalSplitRecord tag[π, n', j] bath[π, n', j, p]).1.2 d).1
      ((subperiodCanonicalAssignment a'.1.val a'.2.val d).symm (n'.symm j).val)
  rw [namedBath_anchorArray b F s τ σ π n j p, namedBath_anchorArray b F s τ σ π n' j p,
    ← hRoot j, hAnch]

/-- Home-site selection is a test in physical pair coordinates. -/
theorem canonicalSubperiodPairNamedAtSite_iff (π : Left ≃ Right) (n n' : Names)
    (j : Left) (p : Paired) {m : ℕ} (site : Fin 3 → Fin m) :
    subperiodTerminalAssignmentAtSite tag[π, n, j] site bath[π, n, j, p] named[π, n, j] ↔
      subperiodTerminalAssignmentAtSite tag[π, n', j] site bath[π, n', j, p] named[π, n', j] := by
  unfold subperiodTerminalAssignmentAtSite
  rw [canonicalSubperiodPairNamedAnchor_eq b F s τ σ π n n' j p 0,
    canonicalSubperiodPairNamedAnchor_eq b F s τ σ π n n' j p 1]


open private subperiodCommonLabel_pairedFactor_eq from BoseEinstein.CanonicalSubperiodTerminalCommonUnary

variable (v : Interaction) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "raw" => subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "K" => subperiodTerminalPairKernel v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 2100000 in
private theorem namedUnary_fixedMask_eq (π : Left ≃ Right) (n n' : Names)
    (j : Left) (p : Paired) (width : ℝ) :
    let t := tag[π, n, j]
    let t' := tag[π, n', j]
    let y := bath[π, n, j, p]
    let y' := bath[π, n', j, p]
    let J := subperiodTerminalOtherRetained t y named[π, n, j] width
    let J' := subperiodTerminalOtherRetained t' y' named[π, n', j] width
    deletionRetainedFixedAllowed b.side (Finset.univ \ J) (subperiodTerminalBathCenter t y) clearance =
      deletionRetainedFixedAllowed b.side (Finset.univ \ J') (subperiodTerminalBathCenter t' y') clearance := by
  intro t t' y y' J J'
  obtain ⟨ρ, hD, hAnch, hRoot, hPos⟩ :=
    exists_canonicalSubperiodPairNamedRelink b F s τ σ π n n' p
  have hRec (k : Fin b.particles) : ρ k ∈ D ↔ k ∈ D :=
    ⟨fun h ↦ ρ.injective (hD _ h) ▸ h, fun h ↦ (hD _ h).symm ▸ h⟩
  have hF (k : Fin b.particles) : ρ k ∈ F ↔ k ∈ F := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact ρ.injective (hD _ (subset_subperiodSplitRecordedMarkSet b F s h)) ▸ h
    · exact (hD _ (subset_subperiodSplitRecordedMarkSet b F s h)).symm ▸ h
  let E : {k : Fin b.particles // k ≠ (n.symm j).val} ≃ {k : Fin b.particles // k ≠ (n'.symm j).val} :=
    ρ.subtypeEquiv (fun k ↦ by rw [← hRoot j, ρ.injective.ne_iff])
  have hCenter (k : {k : Fin b.particles // k ≠ (n.symm j).val}) :
      subperiodTerminalBathCenter t y k = subperiodTerminalBathCenter t' y' (E k) := by
    rw [namedBath_center b F s τ σ π n j p k, namedBath_center b F s τ σ π n' j p (E k)]
    by_cases hk : k.val ∈ F
    · have hk' : (E k).val ∈ F := (hF k.val).mpr hk
      rw [dite_eq_left hk, dite_eq_left hk']
      exact congrArg p.1.1.2 (Subtype.ext (hD _ (subset_subperiodSplitRecordedMarkSet b F s hk)).symm)
    · have hk' : (E k).val ∉ F := fun h ↦ hk ((hF k.val).mp h)
      rw [dite_eq_right hk, dite_eq_right hk']
      exact (hPos ⟨k.val, hk⟩ hk').symm
  have hRet (k : {k : Fin b.particles // k ≠ (n.symm j).val}) : k ∈ J ↔ E k ∈ J' := by
    let a := (Assignments).symm (π, n)
    let a' := (Assignments).symm (π, n')
    let g := (subperiodTerminalSplitRecord t y).1.2
    let g' := (subperiodTerminalSplitRecord t' y').1.2
    let A (d : Fin 2) := (subperiodHalfAt g d).1 ((subperiodCanonicalAssignment a.1.val a.2.val d).symm k.val)
    let A' (d : Fin 2) := (subperiodHalfAt g' d).1
      ((subperiodCanonicalAssignment a'.1.val a'.2.val d).symm (ρ k.val))
    have hA (d : Fin 2) : A d = A' d := by
      unfold A A' g g' t t' y y'
      rw [namedBath_anchorArray, namedBath_anchorArray, hAnch]
    change k ∈ (Finset.univ : Finset {k : Fin b.particles // k ≠ (n.symm j).val}).filter
      (fun k' ↦ k'.val ∉ D ∧ torusDistance b.side
        ((subperiodHalfAt g 0).1 ((subperiodCanonicalAssignment a.1.val a.2.val 0).symm k'.val))
        ((subperiodHalfAt g 1).1 ((subperiodCanonicalAssignment a.1.val a.2.val 1).symm k'.val)) ≤ width) ↔
      E k ∈ (Finset.univ : Finset {k : Fin b.particles // k ≠ (n'.symm j).val}).filter
      (fun k' ↦ k'.val ∉ D ∧ torusDistance b.side
        ((subperiodHalfAt g' 0).1 ((subperiodCanonicalAssignment a'.1.val a'.2.val 0).symm k'.val))
        ((subperiodHalfAt g' 1).1 ((subperiodCanonicalAssignment a'.1.val a'.2.val 1).symm k'.val)) ≤ width)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change k.val ∉ D ∧ torusDistance b.side (A 0) (A 1) ≤ width ↔
      ρ k.val ∉ D ∧ torusDistance b.side (A' 0) (A' 1) ≤ width
    rw [hA 0, hA 1, hRec]
  ext x
  simp only [deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, not_exists, Finset.mem_sdiff,
    Finset.mem_univ, true_and, deletionTorusExclusionBall, mem_ofPred_eq, not_le]
  constructor
  · intro h k hk
    rw [← E.apply_symm_apply k] at hk ⊢
    rw [← hCenter]
    exact h (E.symm k) (fun he ↦ hk ((hRet _).mp he))
  · intro h k hk
    exact (congrArg (fun z ↦ clearance < torusDistance b.side z x) (hCenter k)).mpr
      (h (E k) (fun he ↦ hk ((hRet _).mpr he)))


set_option maxHeartbeats 2100000 in
private theorem namedUnary_pairProduct_eq (π : Left ≃ Right) (n n' : Names)
    (j : Left) (p : Paired) (x : Pos) :
    (∏ d : Fin 2, (K tag[π, n, j] bath[π, n, j, p] named[π, n, j] d x).toReal) =
      ∏ d : Fin 2, (K tag[π, n', j] bath[π, n', j, p] named[π, n', j] d x).toReal := by
  let a := (Assignments).symm (π, n)
  let a' := (Assignments).symm (π, n')
  let P := canonicalSubperiodPairInsertNames b F s τ a.1 p
  let P' := canonicalSubperiodPairInsertNames b F s τ a'.1 p
  refine (subperiodCommonLabel_pairedFactor_eq b F s a.1.val a.2.val v hr radius regularity clearance
    anchorCap visitorCap baseline fill root[n, j] (n.symm j).property P x).symm.trans (Eq.trans ?_
      (subperiodCommonLabel_pairedFactor_eq b F s a'.1.val a'.2.val v hr radius regularity clearance
        anchorCap visitorCap baseline fill root[n', j] (n'.symm j).property P' x))
  obtain ⟨ρ, hD, hAnch, hRoot, _⟩ :=
    exists_canonicalSubperiodPairNamedRelink b F s τ σ π n n' p
  have hFrozen d k (hk : k ∈ F) :
      (subperiodCanonicalAssignment a.1.val a.2.val d).symm k =
      (subperiodCanonicalAssignment a'.1.val a'.2.val d).symm k := by
    have h := hAnch d k
    rw [hD k (subset_subperiodSplitRecordedMarkSet b F s hk)] at h
    exact h.symm
  apply congrArg ENNReal.toReal
  unfold canonicalSubperiodPairedArmFactor
  apply Finset.prod_congr rfl
  intro d _
  let i : RemainingArm F := ⟨((n.symm j).val, d), (root[n, j]).property⟩
  let i' : RemainingArm F := ⟨((n'.symm j).val, d), (root[n', j]).property⟩
  have hMove : subperiodRelinkRemainingArm a.1.val a.2.val a'.1.val a'.2.val F hFrozen i = i' := by
    apply Subtype.ext
    apply Prod.ext
    · change (subperiodCanonicalAssignment a'.1.val a'.2.val d)
        ((subperiodCanonicalAssignment a.1.val a.2.val d).symm (n.symm j).val) = (n'.symm j).val
      rw [← hAnch d (n.symm j).val, Equiv.apply_symm_apply, hRoot]
    · rfl
  have he := canonicalSubperiodRecordedArmDensity_relink b v hr F radius regularity clearance anchorCap
    visitorCap baseline fill a.1.val a.2.val a'.1.val a'.2.val hFrozen p.1 x i
  dsimp only at he
  rw [hMove] at he
  exact he

set_option maxHeartbeats 1500000 in
/-- The actual paired unary, including exclusions from every fixed,
recorded and unretained mark, is independent of original free names. -/
theorem canonicalSubperiodPairNamedUnaryRaw_eq (π : Left ≃ Right) (n n' : Names)
    (j : Left) (p : Paired) (width : ℝ) :
    raw tag[π, n, j] bath[π, n, j, p] named[π, n, j] width =
      raw tag[π, n', j] bath[π, n', j, p] named[π, n', j] width := by
  exact congrArg₂ (fun (A : Set Pos) (f : Pos → ℝ) ↦ A.indicator f)
    (namedUnary_fixedMask_eq b F s τ σ clearance π n n' j p width)
    (funext (namedUnary_pairProduct_eq b F s τ σ v hr radius regularity clearance anchorCap visitorCap baseline
      fill π n n' j p))

end
end BoseEinstein
