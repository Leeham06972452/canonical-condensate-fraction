import BoseEinstein.OpenArmWholePeriodCanonicalBranches

/-! Physical labels and eligibility in the whole-period assignment fibres. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere MarkedSegment
open scoped ENNReal Classical BigOperators

open private MarkedSegment.eligible_mul_of_fixedOutside from BoseEinstein.OpenArmWholePeriodCanonicalAnchorFibre

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
variable (a c : Equiv.Perm (Fin b.particles)) (m : Fin b.particles → Bool)

local notation "s" => wholePeriodCanonicalStitch b T k a c m
local notation "S" => wholePeriodCanonicalStitch b T k

variable (D : Finset (Fin b.particles))
variable (hFree : ∀ j ∉ D, a.symm j ∈ (wholePeriodCanonicalStitch b T k a c m).active)
variable (a' : CanonicalAssignmentFibre D a) (c' : CanonicalAssignmentFibre D c)

private theorem mem_outside_of_crossed_mark_ne (j : Fin b.particles) (hj : a j ∉ D) : a'.val j ∉ D := by
  intro hd
  have h := a'.property (a'.val j) hd
  rw [Equiv.symm_apply_apply] at h
  have heq : a j = a'.val j := (congrArg a h).trans (a.apply_symm_apply _)
  exact hj (heq.symm ▸ hd)

include hFree in
/-- The assigned original marked bits remain the same on leg addresses:
recorded names stay fixed, and every relinked name is an eligible mark. -/
theorem wholePeriodCanonicalStitch_mark_comp_eq : m ∘ a'.val = m ∘ a := by
  funext j
  by_cases hj : a j ∈ D
  · have h := a'.property (a j) hj
    rw [Equiv.symm_apply_apply] at h
    exact congrArg m ((Equiv.symm_apply_eq a'.val).mp h).symm
  · have hM (i : Fin b.particles) (hi : i ∉ D) : m i = true := by
      have h := ((wholePeriodCanonicalStitch b T k a c m).eligible (a.symm i) (hFree i hi)).1
      simpa only [wholePeriodCanonicalStitch, Function.comp_apply, Equiv.apply_symm_apply] using h
    change m (a'.val j) = m (a j)
    rw [hM _ (mem_outside_of_crossed_mark_ne a D a' j hj), hM _ hj]

set_option maxHeartbeats 1100000 in
/-- The crossed stitch is exactly the canonical stitch for the two new
assignments, including the entire active eligible set. -/
theorem canonicalFibreStitch_eq_wholePeriodCanonicalStitch :
    (s).canonicalFibreStitch D a' c' hFree = S a'.val c'.val m := by
  have hMark := wholePeriodCanonicalStitch_mark_comp_eq (T := T) (k := k) a c m D hFree a'
  have hActive : (S a'.val c'.val m).active = (s).active := by
    ext j
    simp only [wholePeriodCanonicalStitch, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hMark, ← (s).fibreClosingRelink_mul_closure D a' c']
    exact MarkedSegment.eligible_mul_of_fixedOutside (s).closure ((s).fibreClosingRelink D a' c') (s).mark
      (halfPieces k) (s).active (s).eligible ((s).fibreClosingRelink_eq_of_inactive D a' c' hFree) j
  change (OpenArmWholePeriodStitch.mk a'.val c'.val (m ∘ a) (s).active _ (wholePeriodCanonicalHalfTime T)) =
    OpenArmWholePeriodStitch.mk a'.val c'.val (m ∘ a'.val) (S a'.val c'.val m).active _ (wholePeriodCanonicalHalfTime T)
  congr 1
  · exact hMark.symm
  · exact hActive.symm

namespace OpenArmWholePeriodStitch

variable (S₀ : OpenArmWholePeriodStitch b k) (t : S₀.FreeRootTag)

/-- The leg addresses whose attached names are kept in the record:
ineligible legs, frozen marks, and marks incident to selected arms. -/
def recordedLegs : Finset (Fin b.particles) :=
  (Finset.univ \ S₀.active) ∪ t.frozen.image Subtype.val ∪
    (Finset.univ.filter (fun j : RemainingArm t.frozen ↦ t.selection j = true)).image (fun j ↦ j.val.1.val)

/-- The actual original names that remain attached to their recorded anchors. -/
def recordedNames : Finset (Fin b.particles) := (S₀.recordedLegs t).image S₀.first

theorem mem_recordedNames_iff (i : Fin b.particles) :
    i ∈ S₀.recordedNames t ↔ S₀.first.symm i ∈ S₀.recordedLegs t := by
  simp only [recordedNames, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · intro hi
    exact ⟨_, hi, S₀.first.apply_symm_apply i⟩

theorem active_of_not_mem_recordedNames (i : Fin b.particles) (hi : i ∉ S₀.recordedNames t) :
    S₀.first.symm i ∈ S₀.active := by
  by_contra h
  exact hi ((S₀.mem_recordedNames_iff t i).mpr (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))))

theorem mem_recordedNames_of_frozen (i : S₀.Active) (hi : i ∈ t.frozen) : S₀.first i.val ∈ S₀.recordedNames t :=
  Finset.mem_image.mpr ⟨_, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)), rfl⟩

theorem mem_recordedNames_of_selected (j : RemainingArm t.frozen) (hj : t.selection j = true) :
    S₀.first j.val.1.val ∈ S₀.recordedNames t :=
  Finset.mem_image.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)), rfl⟩

theorem rootName_not_mem_recordedNames : S₀.RootName t.root ∉ S₀.recordedNames t := by
  rw [S₀.mem_recordedNames_iff]
  change S₀.first.symm (S₀.first t.root.val) ∉ S₀.recordedLegs t
  rw [Equiv.symm_apply_apply]
  simp only [recordedLegs, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
  refine ⟨⟨not_not_intro t.root.property, ?_⟩, ?_⟩
  · rintro h
    obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp h
    exact t.root_unfrozen ((Subtype.ext hEq : i = t.root) ▸ hi)
  · rintro h
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp h
    have h : j = ⟨(t.root, j.val.2), t.root_unfrozen⟩ := Subtype.ext (Prod.ext (Subtype.ext hEq) rfl)
    have hSel := (Finset.mem_filter.mp hj).2
    rw [h, t.root_unselected] at hSel
    contradiction

end OpenArmWholePeriodStitch

end
end BoseEinstein
