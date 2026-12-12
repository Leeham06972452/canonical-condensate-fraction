import BoseEinstein.CanonicalSubperiodTerminalCommonRoutes

/-! # Exact root-free indexing of the global canonical label sum -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box)

local notation "J" => Fin b.particles
local notation "FrozenSets" => Finset.powerset (Finset.univ : Finset J)

/-- An assignment and its selected closed record, before choosing a
deleted label. -/
abbrev SubperiodRootFreeAssignment :=
  Σ F : FrozenSets, Σ _ : RemainingArm F.val → Bool, Equiv.Perm J × Equiv.Perm J

/-- Any label outside the recorded tags is eligible for deletion. -/
abbrev SubperiodRootFreeLabel (p : SubperiodRootFreeAssignment b) :=
  {i : J // i ∉ subperiodSplitRecordedMarkSet b p.1.val p.2.1}

/-- The original canonical terminal indices, before integration. -/
abbrev SubperiodTaggedTerminalAssignment :=
  Σ t : SubperiodRemainderTag b, SubperiodTerminalAssignment t

/-- Add a nominated label to the root-free assignment and read the same
recorded anchor keys used in the canonical terminal sum. -/
def subperiodRootFreeAssignment_tag
    (p : SubperiodRootFreeAssignment b) (i : SubperiodRootFreeLabel b p) :
    SubperiodRemainderTag b :=
  let hi : i.val ∉ p.1.val :=
    fun h ↦ i.property (subset_subperiodSplitRecordedMarkSet b p.1.val p.2.1 h)
  subperiodCommonLabelTag b p.1.val p.2.1 p.2.2.1 p.2.2.2 ⟨i.val, hi⟩ i.property

def subperiodRootFreeAssignment_assign
    (p : SubperiodRootFreeAssignment b) (i : SubperiodRootFreeLabel b p) :
    SubperiodTerminalAssignment (subperiodRootFreeAssignment_tag b p i) :=
  let hi : i.val ∉ p.1.val :=
    fun h ↦ i.property (subset_subperiodSplitRecordedMarkSet b p.1.val p.2.1 h)
  subperiodCommonLabelAssignment b p.1.val p.2.1 p.2.2.1 p.2.2.2 ⟨i.val, hi⟩ i.property

private def subperiodTaggedTerminalAssignment_forget (p : SubperiodTaggedTerminalAssignment b) :
    Σ d : SubperiodRootFreeAssignment b, SubperiodRootFreeLabel b d :=
  ⟨⟨p.1.2.1.val, p.1.selection, p.2.1.val, p.2.2.val⟩,
    ⟨p.1.1, (Finset.mem_filter.mp p.1.2.2.1.property).2⟩⟩

set_option maxHeartbeats 2000000 in
/-- The two orders of indexing the global canonical label sum are exactly
equivalent, including the recorded anchor keys and the full assignments. -/
def subperiodRootFreeAssignment_equiv :
    (Σ p : SubperiodRootFreeAssignment b, SubperiodRootFreeLabel b p) ≃
      SubperiodTaggedTerminalAssignment b where
  toFun := fun ⟨p, i⟩ ↦ ⟨subperiodRootFreeAssignment_tag b p i, subperiodRootFreeAssignment_assign b p i⟩
  invFun := subperiodTaggedTerminalAssignment_forget b
  left_inv := by
    rintro ⟨⟨⟨F, hF⟩, s, τ, σ⟩, i, hi⟩
    rfl
  right_inv := by
    rintro ⟨⟨i, ⟨⟨F, hF⟩, hNotF⟩, ⟨s, hFree⟩, k, m⟩, ⟨τ, hτ⟩, ⟨σ, hσ⟩⟩
    let D := subperiodSplitRecordedMarkSet b F s
    have hk : (⟨_, ⟨τ, rfl⟩⟩ : CanonicalRecordedAnchors D) = k := by
      apply Subtype.ext
      funext j
      exact (hτ j.val j.property).trans (canonicalRecordedAnchorRepresentative_apply D k j)
    have hm : (⟨_, ⟨σ, rfl⟩⟩ : CanonicalRecordedAnchors D) = m := by
      apply Subtype.ext
      funext j
      exact (hσ j.val j.property).trans (canonicalRecordedAnchorRepresentative_apply D m j)
    subst k
    subst m
    rfl

/-- The canonical sum over all physical terminal tags and the extensions
of their recorded assignments can be grouped by the root-free assignment
with the same unit counting multiplicities. -/
theorem sum_subperiodTaggedTerminalAssignment_eq_rootFree
    {M : Type*} [AddCommMonoid M]
    (f : (t : SubperiodRemainderTag b) → SubperiodTerminalAssignment t → M) :
    (∑ t, ∑ a, f t a) =
      ∑ p : SubperiodRootFreeAssignment b, ∑ i : SubperiodRootFreeLabel b p,
        f (subperiodRootFreeAssignment_tag b p i) (subperiodRootFreeAssignment_assign b p i) := by
  rw [← Fintype.sum_sigma' f, ← Fintype.sum_sigma' (fun (p : SubperiodRootFreeAssignment b)
    (i : SubperiodRootFreeLabel b p) ↦
    f (subperiodRootFreeAssignment_tag b p i) (subperiodRootFreeAssignment_assign b p i))]
  exact ((subperiodRootFreeAssignment_equiv b).sum_comp
    (fun p : SubperiodTaggedTerminalAssignment b ↦ f p.1 p.2)).symm

end
end BoseEinstein
