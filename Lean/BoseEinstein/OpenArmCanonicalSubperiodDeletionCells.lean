import BoseEinstein.OpenArmCanonicalSubperiodDeletionProjection

/-! # Cell records of physical deleted diagonal marks -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (root : Fin b.particles) (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Bath" => UnfrozenBathPositions b root F
local notation "split" => splitCanonicalSubperiodRootBath b root F hRoot

set_option maxHeartbeats 1000000 in
/-- Recording the cells of all labelled marks commutes with physical
deletion: the root cell bounds the integral, and each other cell and
exterior restriction survives as the same event in the remainder. -/
theorem map_canonicalSubperiodClosedSelectionSummand_deleteRoot_cells
    (hl : 0 < l) (q : ℝ) (s : RemainingArm F → Bool)
    (cells : I → Set Pos) (hCell : ∀ i, MeasurableSet (cells i))
    (A : Set Obs) (hA : MeasurableSet A) :
    let P := canonicalSubperiodClosedSelectionSummand b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s
    let J : Set (Obs × (I → Pos)) := {p | p.1 ∈ A ∧ ∀ i, p.2 i ∈ cells i}
    let B : Set (Obs × Bath) := {p | p.1 ∈ A ∧
      ∀ i : {i : Fin b.particles // i ∉ F ∧ i ≠ root}, p.2 i ∈ cells ⟨i.val, i.property.1⟩}
    let Q := cells ⟨root, hRoot⟩
    let κ := (canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod (volume : Measure Bath)
    (P.restrict J).map (Prod.fst ∘ split) =
      (κ.withDensity (fun p ↦ ∫⁻ x in Q,
        subperiodSplitPositiveBranchWeight b root v l hr τ σ F radius regularity clearance
          anchorCap visitorCap baseline fill hRoot q s x x
          ((splitSubperiodSplitFrozenMarks b root F hRoot).symm p))).restrict B := by
  intro P J B Q κ
  let erase : Obs × (I → Pos) → Obs × Bath := Prod.fst ∘ split
  have hm : Measurable erase := measurable_fst.comp (split).measurable
  let C : Set (Obs × (I → Pos)) := {p | p.2 ⟨root, hRoot⟩ ∈ Q}
  have hB : MeasurableSet B := by
    let M (p : Obs × Bath) := ∀ i : {i : Fin b.particles // i ∉ F ∧ i ≠ root},
      p.2 i ∈ cells ⟨i.val, i.property.1⟩
    have hM : {p : Obs × Bath | M p} =
        ⋂ i : {i : Fin b.particles // i ∉ F ∧ i ≠ root}, {p : Obs × Bath | p.2 i ∈ cells ⟨i.val, i.property.1⟩} := by
      ext p
      simp only [M, mem_iInter, mem_ofPred_eq]
    refine (measurable_fst hA).inter ?_
    change MeasurableSet {p : Obs × Bath | M p}
    rw [hM]
    exact MeasurableSet.iInter fun i ↦ ((measurable_pi_apply i).comp measurable_snd) (hCell _)
  have hEq : J = erase ⁻¹' B ∩ C := by
    ext p
    change (p.1 ∈ A ∧ ∀ i, p.2 i ∈ cells i) ↔
      (p.1 ∈ A ∧ ∀ i : {i : Fin b.particles // i ∉ F ∧ i ≠ root},
        p.2 ⟨i.val, i.property.1⟩ ∈ cells ⟨i.val, i.property.1⟩) ∧ p.2 ⟨root, hRoot⟩ ∈ Q
    constructor
    · rintro ⟨hA', h⟩
      exact ⟨⟨hA', fun i ↦ h ⟨i.val, i.property.1⟩⟩, h ⟨root, hRoot⟩⟩
    · rintro ⟨⟨hA', h⟩, hQ⟩
      refine ⟨hA', fun i ↦ ?_⟩
      by_cases hi : i.val = root
      · exact (Subtype.ext hi : i = ⟨root, hRoot⟩) ▸ hQ
      · exact h ⟨i.val, i.property, hi⟩
  change (P.restrict J).map erase = _
  rw [hEq, ← Measure.restrict_restrict (hm hB), ← Measure.restrict_map hm hB]
  exact congrArg (fun μ : Measure (Obs × Bath) ↦ μ.restrict B)
    (map_canonicalSubperiodClosedSelectionSummand_deleteRoot b root F hRoot v l hr τ σ radius regularity
      clearance anchorCap visitorCap baseline fill hl q s Q (hCell ⟨root, hRoot⟩))

end
end BoseEinstein
