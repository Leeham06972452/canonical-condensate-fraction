import BoseEinstein.WarmTransportGraphEditLocality

/-! Separating all moving coordinates from the actual exposed product volume. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OAI.HardSphere
open scoped Classical ENNReal

open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (G : Finset s.Active) (hRoot : t.root ∉ G)

local notation "I" => s.RootRemovedExposed t.root
local notation "X" => Torus b.side

/-- Each moving mark determines a distinct exposed coordinate of the
measured remainder. -/
def warmTransportMovingIndex : G ↪ I where
  toFun i := ⟨s.rootExposedVertex i.val, fun h ↦ hRoot (rootExposedVertex_injective s h ▸ i.property)⟩
  inj' _ _ h := Subtype.ext (rootExposedVertex_injective s (congrArg Subtype.val h))

local notation "index" => s.warmTransportMovingIndex t G hRoot

abbrev WarmTransportFixedExposed := {j : I // j ∉ Set.range index}
abbrev WarmTransportMovingExposed := {j : I // ¬ (j ∉ Set.range index)}

local notation "A" => s.WarmTransportFixedExposed t G hRoot
local notation "B" => s.WarmTransportMovingExposed t G hRoot

/-- The original torus coordinates split into fixed and moving positions. -/
def warmTransportSplitExposed : (I → X) ≃ᵐ ((A → X) × (B → X)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ X) (fun j ↦ j ∉ Set.range index)

local notation "split" => s.warmTransportSplitExposed t G hRoot

theorem warmTransportSplitExposed_symm_fixed (a : A → X) (u : B → X) (j : A) :
    (split).symm (a, u) j.val = a j := by
  have h := congrArg (fun p : (A → X) × (B → X) ↦ p.1 j) ((split).apply_symm_apply (a, u))
  exact h

theorem warmTransportSplitExposed_symm_moving (a : A → X) (u : B → X) (j : B) :
    (split).symm (a, u) j.val = u j := by
  have h := congrArg (fun p : (A → X) × (B → X) ↦ p.2 j) ((split).apply_symm_apply (a, u))
  exact h

theorem measurePreserving_warmTransportSplitExposed [Fintype s.Exposed] :
    MeasurePreserving split (s.rootRemovedExposedVolume t.root)
      ((Measure.pi fun _ : A ↦ (volume : Measure X)).prod (Measure.pi fun _ : B ↦ (volume : Measure X))) :=
  measurePreserving_piEquivPiSubtypeProd (fun _ : I ↦ (volume : Measure X)) (fun j ↦ j ∉ Set.range index)

/-- Reading the moving factors by original phase-zero marks preserves
their exact physical volume. -/
def warmTransportMovingExposedEquiv : G ≃ B := by
  refine Equiv.ofBijective (fun i ↦ ⟨index i, not_not.mpr ⟨i, rfl⟩⟩) ⟨?_, ?_⟩
  · intro i j hij
    exact (index).injective (congrArg Subtype.val hij)
  · intro j
    obtain ⟨i, hi⟩ := not_not.mp j.property
    exact ⟨i, Subtype.ext hi⟩

theorem warmTransportMovingExposedEquiv_val (i : G) :
    (s.warmTransportMovingExposedEquiv t G hRoot i).val = index i := rfl

set_option maxHeartbeats 650000 in
theorem insertRootExposed_warmTransportSplitExposed_edit
    (a : A → X) (u : B → X) (ξ : X) :
    (s.splitRootExposed t.root).symm (ξ, (split).symm (a, u)) =
      s.warmSeamEditExposed G (fun i ↦ u (s.warmTransportMovingExposedEquiv t G hRoot i))
        ((s.splitRootExposed t.root).symm (ξ, (split).symm (a, fun _ ↦ 0))) := by
  funext j
  by_cases hG : ∃ i : G, s.rootExposedVertex i.val = j
  · obtain ⟨i, rfl⟩ := hG
    rw [s.warmSeamEditExposed_at_mark]
    change (s.splitRootExposed t.root).symm (ξ, (split).symm (a, u)) (index i).val = _
    rw [s.insertRootExposed_other]
    exact s.warmTransportSplitExposed_symm_moving t G hRoot a u (s.warmTransportMovingExposedEquiv t G hRoot i)
  · rw [s.warmSeamEditExposed_off_marks G _ _ j (fun i hi ↦ hG ⟨i, hi⟩)]
    by_cases hj : j = s.rootExposedVertex t.root
    · subst j
      rw [s.insertRootExposed_root, s.insertRootExposed_root]
    · let i : I := ⟨j, hj⟩
      have h : i ∉ Set.range index := by
        rintro ⟨g, hg⟩
        exact hG ⟨g, congrArg Subtype.val hg⟩
      change (s.splitRootExposed t.root).symm (ξ, (split).symm (a, u)) i.val =
        (s.splitRootExposed t.root).symm (ξ, (split).symm (a, fun _ ↦ 0)) i.val
      rw [s.insertRootExposed_other, s.insertRootExposed_other,
        s.warmTransportSplitExposed_symm_fixed t G hRoot a u ⟨i, h⟩,
        s.warmTransportSplitExposed_symm_fixed t G hRoot a (fun _ ↦ 0) ⟨i, h⟩]

end
end BoseEinstein.OpenArmWholePeriodStitch
