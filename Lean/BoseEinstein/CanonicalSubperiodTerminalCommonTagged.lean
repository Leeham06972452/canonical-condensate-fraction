import BoseEinstein.CanonicalSubperiodTerminalCommonEnvironment
import BoseEinstein.CanonicalSubperiodTerminalUnaryProjection

/-! # Tagged physical erasure from a common pre-deletion environment -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private measurable_subperiodRemainder_mk from BoseEinstein.OpenArmCanonicalSubperiodRemainderMeasure

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles))
  (s : RemainingArm F → Bool) (τ σ : Equiv.Perm (Fin b.particles))

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "G" => SubperiodFrozenMarkExterior b F × (I → Pos)
local notation "Ω" => SubperiodRemainder b
local notation "D" => subperiodSplitRecordedMarkSet b F s

/-- A retained, unselected label can be the root of the terminal remainder. -/
theorem subperiodCommonLabel_not_recorded (i : I)
    (hi : ∀ j : RemainingArm F, canonicalSubperiodRemainingPair b F j = i → s j = false) :
    i.val ∉ D := by
  intro h
  rcases Finset.mem_union.mp h with hF | hS
  · exact i.property hF
  · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hS
    exact Bool.noConfusion ((Finset.mem_filter.mp hj).2.symm.trans (hi j (Subtype.ext hji)))

/-- Add the deleted label to a root-free record of the frozen set, selection,
and recorded anchor lists. -/
def subperiodCommonLabelTag (i : I) (hi : i.val ∉ D) : SubperiodRemainderTag b :=
  ⟨i.val, ⟨⟨⟨F, Finset.mem_powerset.mpr (Finset.subset_univ F)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩,
    ⟨⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩,
      ⟨⟨_, ⟨τ, rfl⟩⟩, ⟨_, ⟨σ, rfl⟩⟩⟩⟩⟩⟩

/-- The original full assignments extend the recorded anchor lists. -/
def subperiodCommonLabelAssignment (i : I) (hi : i.val ∉ D) :
    SubperiodTerminalAssignment (subperiodCommonLabelTag b F s τ σ i hi) := by
  refine ⟨⟨τ, ?_⟩, ⟨σ, ?_⟩⟩
  · intro j hj
    exact (canonicalRecordedAnchorRepresentative_apply D ⟨_, ⟨τ, rfl⟩⟩ ⟨j, hj⟩).symm
  · intro j hj
    exact (canonicalRecordedAnchorRepresentative_apply D ⟨_, ⟨σ, rfl⟩⟩ ⟨j, hj⟩).symm

/-- Erase the chosen physical position and keep the actual canonical tag. -/
def subperiodCommonLabelErase (i : I) (hi : i.val ∉ D) (p : G) : Ω :=
  ⟨subperiodCommonLabelTag b F s τ σ i hi,
    (splitCanonicalSubperiodRootBath b i.val F i.property p).1⟩

theorem measurable_subperiodCommonLabelErase (i : I) (hi : i.val ∉ D) :
    Measurable (subperiodCommonLabelErase b F s τ σ i hi) :=
  (measurable_subperiodRemainder_mk b (subperiodCommonLabelTag b F s τ σ i hi)).comp
    (measurable_fst.comp (splitCanonicalSubperiodRootBath b i.val F i.property).measurable)

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

set_option maxHeartbeats 1600000 in
/-- The weighted common-environment sampler produces the physical tagged
remainder by removing the chosen retained mark after drawing its common
conditional Gibbs configuration. -/
theorem canonicalSubperiodCommonCellLaw_taggedEndpointSampler
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q : ℝ)
    (cells : I → Set Pos) (hCell : ∀ i, MeasurableSet (cells i)) (R : Finset I)
    (hFree : R ⊆ Finset.univ.filter (fun i ↦ ∀ j : RemainingArm F,
      canonicalSubperiodRemainingPair b F j = i → s j = false))
    (B : R → Set (SubperiodFrozenMarkExterior b F × ({i : I // i ∉ R} → Pos)))
    (hB : ∀ i, MeasurableSet (B i)) {denom : ℝ} (hDenom : 0 ≤ denom) (Q : Set Pos)
    (fallback : Ω) :
    let T := splitOpenArmRecordedPositions (Z := SubperiodFrozenMarkExterior b F) (X := Pos) R
    let P := canonicalSubperiodCommonCellLaw b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s cells
    let ν := P.map (Prod.fst ∘ T)
    let w := canonicalSubperiodCommonLabelWeight b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill cells R B denom Q
    let erase (i : R) := subperiodCommonLabelErase b F s τ σ i.val
      (subperiodCommonLabel_not_recorded b F s i.val (Finset.mem_filter.mp (hFree i.property)).2)
    ∃ K : Kernel _ Ω, IsMarkovKernel K ∧
      K ∘ₘ ν.withDensity (fun e ↦ ENNReal.ofReal (deletionLabelWeight w e)) =
        ∑ i : R, (P.withDensity (fun p ↦ ENNReal.ofReal (w i (T p).1))).map (erase i) := by
  intro T P ν w erase
  exact canonicalSubperiodCommonCellLaw_endpointSampler b v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hl hSide q s cells hCell R hFree B hB hDenom Q fallback erase
    (fun i ↦ measurable_subperiodCommonLabelErase b F s τ σ i.val _)

end
end BoseEinstein
