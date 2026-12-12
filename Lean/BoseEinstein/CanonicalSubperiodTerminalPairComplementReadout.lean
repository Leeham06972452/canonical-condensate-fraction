import BoseEinstein.CanonicalSubperiodTerminalPairNameMeasure
import BoseEinstein.OpenArmDeletedFreeName

/-! # Separate the uniform deleted name and the surviving names -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles)) (s : RemainingArm F → Bool)
  (τ σ : Equiv.Perm (Fin b.particles))

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "Free" => CanonicalFreeMarks D
local notation "Fixed" => CanonicalSubperiodRecordedLiveMark b F s
local notation "Left" => CanonicalAvailableAnchors D τ
local notation "Right" => CanonicalAvailableAnchors D σ
local notation "Names" => (Free ≃ Left)
local notation "Paired" => Obs × ((Fixed → Pos) × (Left → Pos))
local notation "Ω" => SubperiodRemainder b
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ

/-- At fixed recorded anchors the remainder tag depends on the drawn
original root name, independently of the deleted physical pair. -/
def canonicalSubperiodPairOriginalRootTag (m : Free) : SubperiodRemainderTag b :=
  subperiodCommonLabelTag b F s τ σ
    ⟨m.val, fun h ↦ m.property (subset_subperiodSplitRecordedMarkSet b F s h)⟩ m.property

private theorem pairNamedTag_eq_originalRootTag (π : Left ≃ Right) (n : Names) (j : Left) :
    canonicalSubperiodPairNamedTag b F s τ σ π n j =
      canonicalSubperiodPairOriginalRootTag b F s τ σ (n.symm j) := by
  let ac := (Assignments).symm (π, n)
  have hk : (⟨_, ⟨ac.1.val, rfl⟩⟩ : CanonicalRecordedAnchors D) = ⟨_, ⟨τ, rfl⟩⟩ := by
    apply Subtype.ext
    funext i
    exact ac.1.property i.val i.property
  have hm : (⟨_, ⟨ac.2.val, rfl⟩⟩ : CanonicalRecordedAnchors D) = ⟨_, ⟨σ, rfl⟩⟩ := by
    apply Subtype.ext
    funext i
    exact ac.2.property i.val i.property
  change (⟨(n.symm j).val, ⟨_, ⟨_, ⟨⟨_, ⟨ac.1.val, rfl⟩⟩, ⟨_, ⟨ac.2.val, rfl⟩⟩⟩⟩⟩⟩ :
    SubperiodRemainderTag b) =
    (⟨(n.symm j).val, ⟨_, ⟨_, ⟨⟨_, ⟨τ, rfl⟩⟩, ⟨_, ⟨σ, rfl⟩⟩⟩⟩⟩⟩ : SubperiodRemainderTag b)
  rw [hk, hm]
  rfl

/-- Assign only the surviving names to the surviving physical positions,
and attach the predetermined original root tag. -/
def canonicalSubperiodPairComplementReadout (j : Left) (m : Free)
    (n : {k : Free // k ≠ m} ≃ {a : Left // a ≠ j})
    (p : Obs × ((Fixed → Pos) × ({a : Left // a ≠ j} → Pos))) : Ω :=
  ⟨canonicalSubperiodPairOriginalRootTag b F s τ σ m, p.1,
    fun k : {k : Fin b.particles // k ∉ F ∧ k ≠ m.val} ↦
      if h : k.val ∈ D then p.2.1 ⟨⟨k.val, k.property.1⟩, h⟩ else
        p.2.2 (n ⟨⟨k.val, h⟩, fun he ↦ k.property.2 (congrArg Subtype.val he)⟩)⟩

set_option maxHeartbeats 1200000 in
/-- Erasing the chosen physical pair and then assigning names to the
surviving pairs has the same tagged readout as assigning all names first. -/
theorem canonicalSubperiodPairNamedErase_eq_complement (π : Left ≃ Right) (n : Names)
    (j : Left) (p : Paired) :
    canonicalSubperiodPairNamedErase b F s τ σ π n j p =
      canonicalSubperiodPairComplementReadout b F s τ σ j (n.symm j) (openArmExposeDeletedName j n).2
        (p.1, p.2.1, deletionRetainedRemainder j p.2.2) := by
  let ac := (Assignments).symm (π, n)
  let P := canonicalSubperiodPairInsertNames b F s τ ac.1 p
  let T := splitCanonicalSubperiodRootBath b (n.symm j).val F
    (canonicalSubperiodPairNamedRoot b F s τ n j).property
  refine Sigma.ext (pairNamedTag_eq_originalRootTag b F s τ σ π n j) (heq_of_eq ?_)
  change (T P).1 = (p.1, _)
  refine Prod.ext rfl ?_
  funext k
  change P.2 ⟨k.val, k.property.1⟩ = _
  have hName (i : Free) : canonicalFreeAssignmentAnchorNames D τ ac.1 i = n i := by
    have he : (Assignments) ac = (π, n) := (Assignments).apply_symm_apply _
    exact congrArg (fun p : (Left ≃ Right) × Names ↦ p.2 i) he
  by_cases hk : k.val ∈ D
  · simp only [P, canonicalSubperiodPairInsertNames, dite_eq_left hk]
  · simp only [P, canonicalSubperiodPairInsertNames, dite_eq_right hk, deletionRetainedRemainder, hName]
    rfl

/-- The averaged tagged readout separates a uniform deleted original name
from an independent uniform bijection on the remaining physical positions. -/
theorem sum_canonicalSubperiodPairNamedErase_uniform_complement (π : Left ≃ Right) (n₀ : Names)
    (j : Left) (p : Paired) (f : Ω → ℝ≥0∞) :
    (Fintype.card Names : ℝ≥0∞)⁻¹ * ∑ n : Names,
      f (canonicalSubperiodPairNamedErase b F s τ σ π n j p) =
      (Fintype.card Free : ℝ≥0∞)⁻¹ * ∑ m : Free,
        (Fintype.card ({k : Free // k ≠ m} ≃ {a : Left // a ≠ j}) : ℝ≥0∞)⁻¹ *
        ∑ n : {k : Free // k ≠ m} ≃ {a : Left // a ≠ j},
          f (canonicalSubperiodPairComplementReadout b F s τ σ j m n
            (p.1, p.2.1, deletionRetainedRemainder j p.2.2)) := by
  simp_rw [canonicalSubperiodPairNamedErase_eq_complement b F s τ σ π]
  exact sum_openArmExposeDeletedName_uniform n₀ j fun ne ↦
    f (canonicalSubperiodPairComplementReadout b F s τ σ j ne.1 ne.2
      (p.1, p.2.1, deletionRetainedRemainder j p.2.2))


/-- The anchors available relative to the recorded representative on
the original-root tag are the same physical incoming anchors. -/
def canonicalSubperiodPairRootIncomingEquiv (m : Free) :
    Left ≃ CanonicalAvailableAnchors (canonicalSubperiodPairOriginalRootTag b F s τ σ m).recorded
      (canonicalSubperiodPairOriginalRootTag b F s τ σ m).leftAssignment := by
  let t := canonicalSubperiodPairOriginalRootTag b F s τ σ m
  have hInverse (i : D) : t.leftAssignment.symm i.val = τ.symm i.val :=
    canonicalRecordedAnchorRepresentative_apply D ⟨_, ⟨τ, rfl⟩⟩ i
  refine (Equiv.refl (Fin b.particles)).subtypeEquiv fun a ↦ not_congr ?_
  change τ a ∈ D ↔ t.leftAssignment a ∈ D
  constructor
  · intro ha
    have he := hInverse ⟨τ a, ha⟩
    have hEq : t.leftAssignment a = τ a := t.leftAssignment.symm.injective (by
      simpa only [Equiv.symm_apply_apply] using he.symm)
    exact hEq.symm ▸ ha
  · intro ha
    have he := hInverse ⟨t.leftAssignment a, ha⟩
    have hEq : τ a = t.leftAssignment a := τ.symm.injective (by
      simpa only [Equiv.symm_apply_apply] using he)
    exact hEq.symm ▸ ha

/-- The corresponding reindexing after removing the same physical anchor. -/
def canonicalSubperiodPairRootIncomingComplement (j : Left) (m : Free) :
    {a : Left // a ≠ j} ≃
      {a : CanonicalAvailableAnchors (canonicalSubperiodPairOriginalRootTag b F s τ σ m).recorded
          (canonicalSubperiodPairOriginalRootTag b F s τ σ m).leftAssignment //
        a ≠ canonicalSubperiodPairRootIncomingEquiv b F s τ σ m j} :=
  let e := canonicalSubperiodPairRootIncomingEquiv b F s τ σ m
  e.subtypeEquiv (fun _ ↦ e.injective.ne_iff.symm)

set_option maxHeartbeats 1050000 in
/-- On each fixed original-root tag the complementary name readout is the
existing canonical deleted-pair readout, after reindexing the same anchors. -/
theorem canonicalSubperiodPairComplementReadout_eq_canonical (j : Left) (m : Free)
    (n : {k : Free // k ≠ m} ≃ {a : Left // a ≠ j})
    (p : Obs × ((Fixed → Pos) × ({a : Left // a ≠ j} → Pos))) :
    let t := canonicalSubperiodPairOriginalRootTag b F s τ σ m
    let e := canonicalSubperiodPairRootIncomingEquiv b F s τ σ m
    let d := canonicalSubperiodPairRootIncomingComplement b F s τ σ j m
    canonicalSubperiodPairComplementReadout b F s τ σ j m n p =
      canonicalSubperiodReadoutDeletedPair b t (e j) (n.trans d) (p.1, p.2.1, p.2.2 ∘ d.symm) := by
  intro t e d
  apply congrArg (Sigma.mk t)
  refine Prod.ext rfl ?_
  funext k
  by_cases hk : k.val ∈ D
  · have hk' : k.val ∈ subperiodSplitRecordedMarkSet b t.frozen t.selection := hk
    simp only [dite_eq_left hk, dite_eq_left hk']
    rfl
  · have hk' : k.val ∉ subperiodSplitRecordedMarkSet b t.frozen t.selection := hk
    simp only [dite_eq_right hk, dite_eq_right hk']
    exact congrArg p.2.2 (d.symm_apply_apply _).symm

end
end BoseEinstein
