import BoseEinstein.WarmTransportMovingGibbsProduct

/-! Retained positions are selected by fixed physical anchors, so their
set is measurable on the common held environment. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "A" => s.ExposedArray

/-- A free retained label has its incoming anchor in the known site
region and both anchors within the retention radius. The auxiliary
root is already part of the held record. -/
def warmTransportRetainedMovingSet (r : ℝ) (sites : Set X) (z : A) : Finset s.Active :=
  Finset.univ.filter fun i ↦ ∃ h : i ∉ F, i ≠ t.root ∧
    (∀ d : Fin 2, t.selection ⟨(i, d), h⟩ = false) ∧
    s.observedFreezeAnchor F z ⟨(i, 0), h⟩ ∈ sites ∧
    torusDistance b.side (s.observedFreezeAnchor F z ⟨(i, 0), h⟩)
      (s.observedFreezeAnchor F z ⟨(i, 1), h⟩) ≤ r

local notation "G" => s.warmTransportRetainedMovingSet t

theorem warmTransportRetainedMovingSet_root_notMem (r : ℝ) (sites : Set X) (z : A) :
    t.root ∉ G r sites z := by
  intro h
  exact ((Finset.mem_filter.mp h).2.choose_spec).1 rfl

theorem warmTransportRetainedMovingSet_disjoint_frozen (r : ℝ) (sites : Set X) (z : A) :
    Disjoint (G r sites z) F := by
  rw [Finset.disjoint_left]
  exact fun i h ↦ (Finset.mem_filter.mp h).2.choose

theorem warmTransportRetainedMovingSet_notMem_of_selected (r : ℝ) (sites : Set X) (z : A)
    (j : RemainingArm F) (hj : t.selection j = true) : j.val.1 ∉ G r sites z := by
  intro h
  obtain ⟨hF, _, hSel, _⟩ := (Finset.mem_filter.mp h).2
  exact Bool.noConfusion (hj.symm.trans (hSel j.val.2))

theorem measurableSet_mem_warmTransportRetainedMovingSet (r : ℝ) (sites : Set X)
    (hSites : MeasurableSet sites) (i : s.Active) :
    MeasurableSet {z : A | i ∈ G r sites z} := by
  by_cases h : ∃ hi : i ∉ F, i ≠ t.root ∧ ∀ d : Fin 2, t.selection ⟨(i, d), hi⟩ = false
  · obtain ⟨hi, hRoot, hSel⟩ := h
    let a₀ : RemainingArm F := ⟨(i, 0), hi⟩
    let a₁ : RemainingArm F := ⟨(i, 1), hi⟩
    have he : {z : A | i ∈ G r sites z} =
        {z | s.observedFreezeAnchor F z a₀ ∈ sites ∧
          torusDistance b.side (s.observedFreezeAnchor F z a₀) (s.observedFreezeAnchor F z a₁) ≤ r} := by
      ext z
      constructor
      · rintro hz
        obtain ⟨_, _, _, hHome, hNear⟩ := (Finset.mem_filter.mp hz).2
        exact ⟨hHome, hNear⟩
      · rintro ⟨hHome, hNear⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hRoot, hSel, hHome, hNear⟩
    rw [he]
    exact (s.measurable_observedFreezeAnchor F a₀ hSites).inter
      (measurableSet_le ((continuous_torusDistance b.side).measurable.comp
        ((s.measurable_observedFreezeAnchor F a₀).prodMk (s.measurable_observedFreezeAnchor F a₁))) measurable_const)
  · have he : {z : A | i ∈ G r sites z} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hi, hRoot, hSel, _⟩ := (Finset.mem_filter.mp hz).2
      exact h ⟨hi, hRoot, hSel⟩
    rw [he]
    exact MeasurableSet.empty

/-- The retained-set strata form a finite measurable partition. -/
theorem measurableSet_warmTransportRetainedMovingSet_eq (r : ℝ) (sites : Set X)
    (hSites : MeasurableSet sites) (J : Finset s.Active) :
    MeasurableSet {z : A | G r sites z = J} := by
  have hForm : {z : A | G r sites z = J} =
      ⋂ i : s.Active, if i ∈ J then {z : A | i ∈ G r sites z} else {z : A | i ∈ G r sites z}ᶜ := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hz i
      by_cases hi : i ∈ J <;> simp [hi, hz]
    · intro hz
      ext i
      by_cases hi : i ∈ J <;> simpa [hi] using hz i
  rw [hForm]
  exact MeasurableSet.iInter fun i ↦ by
    split_ifs
    · exact s.measurableSet_mem_warmTransportRetainedMovingSet t r sites hSites i
    · exact (s.measurableSet_mem_warmTransportRetainedMovingSet t r sites hSites i).compl

/-- Moving any phase-zero seam leaves the actual retained set
unchanged because its two observed anchor pins stay fixed. -/
theorem warmTransportRetainedMovingSet_warmSeamEditExposed (r : ℝ) (sites : Set X)
    (H : Finset s.Active) (x : H → X) (z : A) :
    G r sites (s.warmSeamEditExposed H x z) = G r sites z := by
  ext i
  simp [warmTransportRetainedMovingSet, observedFreezeAnchor, s.freezePins_anchor_warmSeamEditExposed]

end
end BoseEinstein.OpenArmWholePeriodStitch
