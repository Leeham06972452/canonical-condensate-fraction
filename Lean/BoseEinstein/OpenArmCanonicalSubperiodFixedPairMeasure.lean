import BoseEinstein.OpenArmCanonicalSubperiodPairedBase
import BoseEinstein.OpenArmCanonicalSubperiodSelectedMeasureRelink

/-! # The actual selected law in fixed-pair coordinates -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal

open private canonicalSubperiodRelinkPositions_apply from BoseEinstein.OpenArmCanonicalSubperiodPositionRelink
open private selection_eq_of_relabel_fixed from BoseEinstein.OpenArmSplitSubperiodRecordedSelection

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles))
variable (τ σ : Equiv.Perm (Fin b.particles))
variable (s : RemainingArm F → Bool)

local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Left" => CanonicalAvailableAnchors D τ

/-- Unfrozen marks whose anchor assignments were recorded. -/
abbrev CanonicalSubperiodRecordedLiveMark := {i : Live // i.val ∈ D}

local notation "Fixed" => CanonicalSubperiodRecordedLiveMark b F s

/-- The selected marks keep their recorded names. Every free position is
indexed by the original incoming anchor of its physical pair. -/
def canonicalSubperiodPairedPositionReadout (a : CanonicalAssignmentFibre D τ) :
    Obs × U → Obs × ((Fixed → Pos) × (Left → Pos)) :=
  let label (j : Left) := (canonicalFreeAssignmentAnchorNames D τ a).symm j
  fun p ↦ (p.1, (fun i ↦ p.2 i.val), fun j ↦ p.2
    ⟨(label j).val, fun h ↦ (label j).property (subset_subperiodSplitRecordedMarkSet b F s h)⟩)

theorem measurable_canonicalSubperiodPairedPositionReadout (a : CanonicalAssignmentFibre D τ) :
    Measurable (canonicalSubperiodPairedPositionReadout b F τ s a) := by
  have h (i : Live) : Measurable (fun p : Obs × U ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact measurable_fst.prodMk
    ((Measurable.of_eval fun i : Fixed ↦ h i.val).prodMk (Measurable.of_eval fun _ : Left ↦ h _))

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "summand" => fun a c ↦ canonicalSubperiodClosedSelectionSummand b v l hr a c F
  radius regularity clearance anchorCap visitorCap baseline fill
local notation "paired" => canonicalFreeAssignmentPairNames D τ σ
local notation "readout" => canonicalSubperiodPairedPositionReadout b F τ s

set_option maxHeartbeats 1000000 in
/-- At fixed recorded assignments and physical pairing, the full
selected endpoint measure in pair coordinates is independent of the
free-name assignment. -/
theorem map_canonicalSubperiodClosedSelectionSummand_eq_of_fixedPairing
    (hl : 0 < l) (q : ℝ)
    (a a' : CanonicalAssignmentFibre D τ) (c c' : CanonicalAssignmentFibre D σ)
    (hPair : (paired (a, c)).1 = (paired (a', c')).1) :
    (((summand a.val c.val) q s).map (readout a)) =
      (((summand a'.val c'.val) q s).map (readout a')) := by
  obtain ⟨ρ, hρ, hArm⟩ :=
    exists_canonicalFreeAssignment_relink_at_fixed_pairing b D τ σ a a' c c' hPair
  have hD (i : Fin b.particles) (hi : i ∈ F) : ρ i = i :=
    hρ i (subset_subperiodSplitRecordedMarkSet b F s hi)
  have hF (d : Fin 2) (i : Fin b.particles) (hi : i ∈ F) :
      (subperiodCanonicalAssignment a.val c.val d).symm i =
        (subperiodCanonicalAssignment a'.val c'.val d).symm i := by
    have hR := subset_subperiodSplitRecordedMarkSet b F s hi
    fin_cases d
    · exact (a.property i hR).trans (a'.property i hR).symm
    · exact (c.property i hR).trans (c'.property i hR).symm
  let E := subperiodRelinkRemainingArm a.val c.val a'.val c'.val F hF
  let T := (MeasurableEquiv.refl Obs).prodCongr (canonicalSubperiodRelinkPositions b F ρ hD)
  have hSel (j : RemainingArm F) (hj : s j = true) : E j = j := by
    apply Subtype.ext
    change subperiodRelinkArm a.val c.val a'.val c'.val j.val = j.val
    rw [hArm j.val, hρ _ (mem_subperiodSplitRecordedMarkSet_of_selected b F s j hj)]
  have hMove := map_canonicalSubperiodClosedSelectionSummand_relink b F v l hr a.val c.val a'.val c'.val
    radius regularity clearance anchorCap visitorCap baseline fill hl ρ hD hF
    (fun j ↦ congrArg Prod.fst (hArm j.val)) q s
  change (((summand a.val c.val) q s).map T) = (summand a'.val c'.val) q (s ∘ E.symm) at hMove
  rw [selection_eq_of_relabel_fixed E s hSel] at hMove
  have h0 (i : Fin b.particles) : a'.val.symm (ρ i) = a.val.symm i := by
    have h := congrArg Prod.fst (hArm (i, 0))
    change a'.val (a.val.symm i) = ρ i at h
    rw [← h, a'.val.symm_apply_apply]
  have hRead : readout a' ∘ T = readout a := by
    funext p
    let u' := canonicalSubperiodRelinkPositions b F ρ hD p.2
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      have hi : ρ i.val.val = i.val.val := hρ _ i.property
      change u' i.val = p.2 i.val
      exact canonicalSubperiodRelinkPositions_apply b F ρ hD p.2 i.val.val i.val.property
        (hi.symm ▸ i.val.property)
        |> fun h ↦ (congrArg u' (Subtype.ext hi)).symm.trans h
    · funext x
      let names := canonicalFreeAssignmentAnchorNames D τ a
      let names' := canonicalFreeAssignmentAnchorNames D τ a'
      let j := names.symm x
      let j' := names'.symm x
      have hJ : ρ j.val ∉ D := fun h ↦ j.property (ρ.injective (hρ _ h) ▸ h)
      have hE : names' ⟨ρ j.val, hJ⟩ = names j := by
        apply Subtype.ext
        exact (canonicalFreeAssignmentAnchorNames_val D τ a' ⟨ρ j.val, hJ⟩).trans
          ((h0 j.val).trans (canonicalFreeAssignmentAnchorNames_val D τ a j).symm)
      have hR : ρ j.val = j'.val := by
        have h := names'.injective (hE.trans ((names.apply_symm_apply x).trans (names'.apply_symm_apply x).symm))
        exact congrArg Subtype.val h
      have hOld : j.val ∉ F := fun h ↦ j.property (subset_subperiodSplitRecordedMarkSet b F s h)
      have hNew : j'.val ∉ F := fun h ↦ j'.property (subset_subperiodSplitRecordedMarkSet b F s h)
      change u' ⟨j'.val, hNew⟩ = p.2 ⟨j.val, hOld⟩
      rw [show (⟨j'.val, hNew⟩ : Live) = ⟨ρ j.val, hR.symm ▸ hNew⟩ from Subtype.ext hR.symm]
      exact canonicalSubperiodRelinkPositions_apply b F ρ hD p.2 j.val hOld (hR.symm ▸ hNew)
  rw [← hMove, Measure.map_map (measurable_canonicalSubperiodPairedPositionReadout b F τ s a') T.measurable, hRead]

end
end BoseEinstein
